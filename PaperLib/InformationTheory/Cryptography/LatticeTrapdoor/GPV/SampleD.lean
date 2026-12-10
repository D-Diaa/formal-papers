module

public import CslibFrontier.Algorithms.LatticeReduction.NearestPlane
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Foundations.Probability.Gaussian.Int
public import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Klein–GPV Randomized Nearest-Plane Sampler (`SampleD`)

This module formalizes the randomized nearest-plane discrete Gaussian lattice sampler `SampleD`
of Gentry–Peikert–Vaikuntanathan (STOC 2008, Section 4.1, Theorem 4.1), generalizing Klein's
randomized rounding algorithm (SODA 2000).

Given a linearly independent family `B : Fin n → E` in a finite-dimensional real inner product
space `E`, width `s > 0`, and arbitrary center `c : E`, `gpvSampleD B hB s hs c` sweeps from
coordinate `n - 1` down to `0`, sampling integer coordinates from one-dimensional discrete
Gaussians `gpvDiscreteGaussianInt` with widths `sᵢ = s / ‖gramSchmidt ℝ B i‖` and updated
Gram–Schmidt centers.

## Main definitions

* `PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.gpvDiscreteGaussianInt`:
  one-dimensional discrete Gaussian `PMF ℤ` wrapping `ZLattice.discreteGaussianInt`.
* `PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.gpvGramSchmidtProj`:
  orthogonal projection onto `span ℝ (Set.range B)` in Gram–Schmidt coordinates.
* `PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.gpvSampleDCenter`:
  descending Gram–Schmidt center `c'ᵢ(v)` seen at step `i` on path `v`.
* `PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.gpvSampleD`:
  descending randomized nearest-plane sampler returning `PMF (Submodule.span ℤ (Set.range B))`.

## Main results

* `PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.gpvSpanInt_discreteTopology`:
  the integer span of any `ℝ`-linearly independent finite family is discrete.
* `PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.gpvSampleD_apply_toReal_proj` and
  `PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.gpvSampleD_apply_toReal`:
  exact pointwise product mass formula.
* `PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.gpvSampleD_closeTo_discreteGaussian`
  and `PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.gpvSampleD_tvDist_le`:
  GPV '08 Theorem 4.1 closeness bound `((1 + ε) / (1 - ε)) ^ n - 1` via the zero-covolume
  per-coordinate smoothing argument.
* `PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.witness_gpv_sampleD_1d`:
  exact equality `gpvSampleD = ZLattice.discreteGaussian` in dimension `n = 1` and concrete
  non-vacuity witness on `ℤ ⊂ ℝ`.

## References

* C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*, STOC 2008, Section 4.1, Theorem 4.1.
* P. N. Klein, *Finding the Closest Lattice Vector When It's Unusually Close*, SODA 2000.
-/

public section

noncomputable section

open scoped ENNReal RealInnerProductSpace
open InnerProductSpace ProbabilityTheory MeasureTheory Cslib.Probability

namespace PaperLib.InformationTheory.Cryptography.LatticeTrapdoor

/-! ### One-dimensional discrete Gaussian helpers -/

/-- One-dimensional discrete Gaussian distribution on `ℤ` with width `s > 0` and center `c`,
defined as `ZLattice.discreteGaussianInt`. -/
@[expose] def gpvDiscreteGaussianInt (s : ℝ) (hs : 0 < s) (c : ℝ) : PMF ℤ :=
  ZLattice.discreteGaussianInt s hs c

/-- Real-valued pointwise probability mass of `gpvDiscreteGaussianInt`. -/
theorem gpvDiscreteGaussianInt_apply_toReal (s : ℝ) (hs : 0 < s) (c : ℝ) (z : ℤ) :
    (gpvDiscreteGaussianInt s hs c z).toReal =
      gaussianWeight s ((z : ℝ) - c) / ZLattice.gaussianMass ZLattice.intLatticeReal s c := by
  rw [gpvDiscreteGaussianInt, ZLattice.discreteGaussianInt_apply, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (gaussianWeight_pos _ _).le,
    ENNReal.toReal_ofReal (ZLattice.gaussianMass_pos _ s hs c).le]

/-- Every integer lies in the support of `gpvDiscreteGaussianInt`. -/
@[simp] theorem gpvDiscreteGaussianInt_support (s : ℝ) (hs : 0 < s) (c : ℝ) :
    (gpvDiscreteGaussianInt s hs c).support = Set.univ := by
  ext z
  simp only [PMF.mem_support_iff, Set.mem_univ, iff_true, gpvDiscreteGaussianInt,
    ZLattice.discreteGaussianInt_apply, ne_eq, ENNReal.div_eq_zero_iff, not_or]
  exact ⟨(ENNReal.ofReal_pos.mpr (gaussianWeight_pos s _)).ne', ENNReal.ofReal_ne_top⟩

/-- One-dimensional shifted-mass interval for `ℤ ⊂ ℝ` above `η_ε(ℤ)`. -/
theorem gpvGaussianMass_intLatticeReal_mem_Icc {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hη : ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s) (c : ℝ) :
    ZLattice.gaussianMass ZLattice.intLatticeReal s c ∈
      Set.Icc (s * (1 - ε)) (s * (1 + ε)) := by
  have h := ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le
    ZLattice.intLatticeReal s hs ε hε hη c
  simpa only [Module.finrank_self, pow_one, ZLattice.covolume_intLatticeReal, div_one] using h

/-! ### Gram–Schmidt projection and lattice coordinate equivalence -/

section LatticeSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Orthogonal projection of `z` onto `span ℝ (Set.range B)` in the Gram–Schmidt basis. -/
@[expose] def gpvGramSchmidtProj (B : Fin n → E) (z : E) : E :=
  ∑ j : Fin n, (⟪gramSchmidt ℝ B j, z⟫ / ‖gramSchmidt ℝ B j‖ ^ 2) • gramSchmidt ℝ B j

/-- Every Gram–Schmidt vector of a linearly independent family has strictly positive norm. -/
theorem gpvNorm_gramSchmidt_pos {B : Fin n → E} (hB : LinearIndependent ℝ B) (i : Fin n) :
    0 < ‖gramSchmidt ℝ B i‖ :=
  norm_pos_iff.mpr (gramSchmidt_ne_zero i hB)

/-- Every Gram–Schmidt inner product of `gpvGramSchmidtProj B z` equals that of `z`. -/
theorem gpvInner_gramSchmidt_proj (B : Fin n → E) (z : E) (i : Fin n) :
    ⟪gramSchmidt ℝ B i, gpvGramSchmidtProj B z⟫ = ⟪gramSchmidt ℝ B i, z⟫ := by
  rw [gpvGramSchmidtProj, inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq]
    rcases eq_or_ne (gramSchmidt ℝ B i) 0 with h | h
    · simp [h]
    · field_simp [norm_ne_zero_iff.2 h]
  · intro j _ hji
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ B hji.symm, mul_zero]

/-- Squared norm of `gpvGramSchmidtProj B z` in Gram–Schmidt coordinates. -/
theorem gpvNorm_sq_gramSchmidtProj (B : Fin n → E) (z : E) :
    ‖gpvGramSchmidtProj B z‖ ^ 2 =
      ∑ j : Fin n, ⟪gramSchmidt ℝ B j, z⟫ ^ 2 / ‖gramSchmidt ℝ B j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => arg 2; rw [gpvGramSchmidtProj]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_comm, gpvInner_gramSchmidt_proj, real_inner_comm]
  ring

/-- `gpvGramSchmidtProj B` is additive. -/
theorem gpvGramSchmidtProj_sub (B : Fin n → E) (x y : E) :
    gpvGramSchmidtProj B (x - y) = gpvGramSchmidtProj B x - gpvGramSchmidtProj B y := by
  simp only [gpvGramSchmidtProj, inner_sub_right, sub_div, sub_smul, Finset.sum_sub_distrib]

/-- `gpvGramSchmidtProj B` fixes every vector in `span ℝ (Set.range B)`. -/
theorem gpvGramSchmidtProj_eq_self_of_mem_span {B : Fin n → E} {w : E}
    (hw : w ∈ Submodule.span ℝ (Set.range B)) :
    gpvGramSchmidtProj B w = w := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (span_gramSchmidt ℝ B ▸ hw)
  rw [gpvGramSchmidtProj]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne (gramSchmidt ℝ B j) 0 with h | h
  · simp [h]
  congr 1
  rw [inner_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 h]
  · intro i _ hij
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ B hij.symm, mul_zero]

/-- Pythagoras decomposition of `v - c` along `gpvGramSchmidtProj B`: for `v` in `span ℝ B`,
`‖v - c‖² = ‖v - P c‖² + ‖c - P c‖²`. -/
theorem gpvNorm_sq_sub_eq_proj_add {B : Fin n → E} {v : E}
    (hv : v ∈ Submodule.span ℝ (Set.range B)) (c : E) :
    ‖v - c‖ ^ 2 = ‖v - gpvGramSchmidtProj B c‖ ^ 2 + ‖c - gpvGramSchmidtProj B c‖ ^ 2 := by
  have hP : ⟪v - gpvGramSchmidtProj B c, c - gpvGramSchmidtProj B c⟫ = 0 := by
    have hmem : v - gpvGramSchmidtProj B c ∈ Submodule.span ℝ (Set.range B) :=
      Submodule.sub_mem _ hv (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (span_gramSchmidt ℝ B ▸ Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (span_gramSchmidt ℝ B ▸ hmem)
    rw [← ha, sum_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [real_inner_smul_left, inner_sub_right, gpvInner_gramSchmidt_proj, sub_self, mul_zero]
  have hsub : v - c = (v - gpvGramSchmidtProj B c) - (c - gpvGramSchmidtProj B c) := by abel
  rw [hsub, norm_sub_sq_real, hP]
  ring

/-- The integer span of any `ℝ`-linearly independent finite family is discrete. -/
theorem gpvSpanInt_discreteTopology {B : Fin n → E} (hB : LinearIndependent ℝ B) :
    DiscreteTopology (Submodule.span ℤ (Set.range B)) := by
  cases n with
  | zero =>
    have : Subsingleton (Submodule.span ℤ (Set.range B)) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hspan : Submodule.span ℤ (Set.range B) = ⊥ := by
        rw [Set.range_eq_empty, Submodule.span_empty]
      have hx : (x : E) = 0 := (Submodule.mem_bot ℤ).mp (hspan ▸ x.2)
      have hy : (y : E) = 0 := (Submodule.mem_bot ℤ).mp (hspan ▸ y.2)
      rw [hx, hy]
    infer_instance
  | succ m =>
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i => ‖gramSchmidt ℝ B i‖
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun i _ => gpvNorm_gramSchmidt_pos hB i
    refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
    have hball : Metric.ball x δ = {x} := by
      ext y
      simp only [Metric.mem_ball, Set.mem_singleton_iff]
      refine ⟨fun hlt => ?_, fun h => h ▸ by simpa using hδ⟩
      by_contra hne
      have hsub_ne : (y : E) - (x : E) ≠ 0 := fun h0 => hne (Subtype.ext (sub_eq_zero.mp h0))
      obtain ⟨i, hi⟩ := exists_norm_gramSchmidt_le_of_mem_span_int (𝕜 := ℝ)
        (Submodule.sub_mem _ y.2 x.2) hsub_ne
      have hle : δ ≤ ‖gramSchmidt ℝ B i‖ := Finset.inf'_le _ (Finset.mem_univ i)
      have hdist : dist y x = ‖(y : E) - (x : E)‖ := by
        rw [Subtype.dist_eq, dist_eq_norm]
      linarith
    rw [← hball]
    exact Metric.isOpen_ball

/-- Integer-combination map from `Fin n → ℤ` to `Submodule.span ℤ (Set.range B)`. -/
@[expose] def gpvIntComb (B : Fin n → E) (z : Fin n → ℤ) :
    Submodule.span ℤ (Set.range B) :=
  ⟨∑ i : Fin n, z i • B i,
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩

/-- `gpvIntComb B` is bijective whenever `B` is `ℝ`-linearly independent. -/
theorem gpvIntComb_bijective {B : Fin n → E} (hB : LinearIndependent ℝ B) :
    Function.Bijective (gpvIntComb B) := by
  refine ⟨fun z₁ z₂ h => ?_, fun v => ?_⟩
  · have hval : ∑ i : Fin n, ((z₁ i : ℝ) • B i) = ∑ i : Fin n, ((z₂ i : ℝ) • B i) := by
      simpa only [gpvIntComb, Subtype.mk.injEq, Int.cast_smul_eq_zsmul ℝ] using h
    have heq := Fintype.linearIndependent_iff.mp hB (fun i => (z₁ i : ℝ) - z₂ i) (by
      simp only [sub_smul, Finset.sum_sub_distrib, hval, sub_self])
    funext i
    exact_mod_cast sub_eq_zero.mp (heq i)
  · obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 v.2
    exact ⟨z, Subtype.ext hz⟩

/-- Equivalence identifying `Fin n → ℤ` with `Submodule.span ℤ (Set.range B)`. -/
@[expose] def gpvIntCombEquiv (B : Fin n → E) (hB : LinearIndependent ℝ B) :
    (Fin n → ℤ) ≃ Submodule.span ℤ (Set.range B) :=
  Equiv.ofBijective (gpvIntComb B) (gpvIntComb_bijective hB)

@[simp] theorem gpvIntCombEquiv_apply {B : Fin n → E} (hB : LinearIndependent ℝ B)
    (z : Fin n → ℤ) :
    ((gpvIntCombEquiv B hB z : Submodule.span ℤ (Set.range B)) : E) =
      ∑ i : Fin n, z i • B i := rfl

@[simp] theorem gpvIntCombEquiv_symm_sum {B : Fin n → E} (hB : LinearIndependent ℝ B)
    (v : Submodule.span ℤ (Set.range B)) :
    (∑ i : Fin n, (gpvIntCombEquiv B hB).symm v i • B i) = (v : E) := by
  simpa only [gpvIntCombEquiv_apply] using
    congrArg Subtype.val ((gpvIntCombEquiv B hB).apply_symm_apply v)

end LatticeSetup

/-! ### Descending Klein–GPV `SampleD` recursion -/

section SampleDDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Descending coordinate sampler for `SampleD`: given prefix length `k ≤ n` and residual center
`c : E`, samples `z_{k-1}` from `gpvDiscreteGaussianInt` with width `s / ‖b*_{k-1}‖` and center
`⟪b*_{k-1}, c⟫ / ‖b*_{k-1}‖²`, updates `c ↦ c - z_{k-1} • b_{k-1}`, and recurses on `k - 1`. -/
@[expose] def gpvSampleDCoords (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) : (k : ℕ) → (k ≤ n) → E → PMF (Fin k → ℤ)
  | 0, _, _ => PMF.pure Fin.elim0
  | k + 1, hk, c =>
    let idx : Fin n := ⟨k, hk⟩
    let s_k : ℝ := s / ‖gramSchmidt ℝ B idx‖
    let hs_k : 0 < s_k := div_pos hs (gpvNorm_gramSchmidt_pos hB idx)
    let c'_k : ℝ := ⟪gramSchmidt ℝ B idx, c⟫ / ‖gramSchmidt ℝ B idx‖ ^ 2
    (gpvDiscreteGaussianInt s_k hs_k c'_k).bind fun a =>
      (gpvSampleDCoords B hB s hs k (Nat.le_of_succ_le hk) (c - a • B idx)).map
        (fun rest => Fin.snoc rest a)

/-- Klein–GPV randomized nearest-plane sampler `SampleD(B, s, c)` returning a `PMF` on the
lattice `Submodule.span ℤ (Set.range B)`. -/
@[expose] def gpvSampleD (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) : PMF (Submodule.span ℤ (Set.range B)) :=
  (gpvSampleDCoords B hB s hs n le_rfl c).map (gpvIntCombEquiv B hB)

/-- Gram–Schmidt center seen at coordinate `i` during descending `SampleD` for coordinate vector
`z : Fin k → ℤ`. -/
@[expose] def gpvSampleDCoordsCenter (B : Fin n → E) {k : ℕ} (hk : k ≤ n) (c : E)
    (z : Fin k → ℤ) (i : Fin k) : ℝ :=
  let idx : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  ⟪gramSchmidt ℝ B idx,
    c - ∑ j : Fin k, if i < j then z j • B ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ else 0⟫ /
    ‖gramSchmidt ℝ B idx‖ ^ 2

/-- Gram–Schmidt center `c'ᵢ(v)` seen at step `i` on lattice point `v` during `SampleD`. -/
@[expose] def gpvSampleDCenter (B : Fin n → E) (hB : LinearIndependent ℝ B) (c : E)
    (v : Submodule.span ℤ (Set.range B)) (i : Fin n) : ℝ :=
  gpvSampleDCoordsCenter B le_rfl c ((gpvIntCombEquiv B hB).symm v) i

private theorem gpvSampleDCoords_apply_succ (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : k + 1 ≤ n) (c : E) (z : Fin (k + 1) → ℤ) :
    gpvSampleDCoords B hB s hs (k + 1) hk c z =
      gpvDiscreteGaussianInt (s / ‖gramSchmidt ℝ B ⟨k, hk⟩‖)
        (div_pos hs (gpvNorm_gramSchmidt_pos hB ⟨k, hk⟩))
        (⟪gramSchmidt ℝ B ⟨k, hk⟩, c⟫ / ‖gramSchmidt ℝ B ⟨k, hk⟩‖ ^ 2) (z (Fin.last k)) *
      gpvSampleDCoords B hB s hs k (Nat.le_of_succ_le hk)
        (c - z (Fin.last k) • B ⟨k, hk⟩) (Fin.init z) := by
  classical
  rw [gpvSampleDCoords, PMF.bind_apply, tsum_eq_single (z (Fin.last k))]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (Fin.init z)]
    · simp [Fin.snoc_init_self]
    · intro rest hne
      exact ite_eq_right fun heq =>
        hne (by simpa [Fin.init_snoc] using (congrArg Fin.init heq).symm)
  · intro a ha
    have hzero : ((gpvSampleDCoords B hB s hs k (Nat.le_of_succ_le hk)
        (c - a • B ⟨k, hk⟩)).map (fun rest => Fin.snoc rest a)) z = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun rest => ?_
      exact ite_eq_right fun heq =>
        ha (by simpa [Fin.snoc_last] using (congrFun heq (Fin.last k)).symm)
    rw [hzero, mul_zero]

private theorem gpvSampleDCoordsCenter_last (B : Fin n → E) {k : ℕ} (hk : k + 1 ≤ n) (c : E)
    (z : Fin (k + 1) → ℤ) :
    gpvSampleDCoordsCenter B hk c z (Fin.last k) =
      ⟪gramSchmidt ℝ B ⟨k, hk⟩, c⟫ / ‖gramSchmidt ℝ B ⟨k, hk⟩‖ ^ 2 := by
  unfold gpvSampleDCoordsCenter
  have hsum : (∑ j : Fin (k + 1),
      if Fin.last k < j then z j • B ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right (not_lt.mpr (Fin.le_last j))
  rw [hsum, sub_zero]
  rfl

private theorem gpvSampleDCoordsCenter_castSucc (B : Fin n → E) {k : ℕ} (hk : k + 1 ≤ n) (c : E)
    (z : Fin (k + 1) → ℤ) (i : Fin k) :
    gpvSampleDCoordsCenter B hk c z i.castSucc =
      gpvSampleDCoordsCenter B (Nat.le_of_succ_le hk)
        (c - z (Fin.last k) • B ⟨k, hk⟩) (Fin.init z) i := by
  unfold gpvSampleDCoordsCenter
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ↓reduceIte, Fin.val_castSucc,
    Fin.val_last, Fin.init_def]
  congr 2
  abel

/-- Exact product formula for `gpvSampleDCoords` in `ℝ≥0∞`. -/
theorem gpvSampleDCoords_apply (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : k ≤ n) (c : E) (z : Fin k → ℤ) :
    gpvSampleDCoords B hB s hs k hk c z =
      ∏ i : Fin k,
        gpvDiscreteGaussianInt (s / ‖gramSchmidt ℝ B ⟨i.val, lt_of_lt_of_le i.isLt hk⟩‖)
          (div_pos hs (gpvNorm_gramSchmidt_pos hB ⟨i.val, lt_of_lt_of_le i.isLt hk⟩))
          (gpvSampleDCoordsCenter B hk c z i) (z i) := by
  induction k generalizing c with
  | zero =>
    have hz : z = Fin.elim0 := funext fun i => i.elim0
    subst hz
    simp [gpvSampleDCoords]
  | succ k ih =>
    rw [gpvSampleDCoords_apply_succ, Fin.prod_univ_castSucc, mul_comm,
      gpvSampleDCoordsCenter_last, ih (Nat.le_of_succ_le hk)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gpvSampleDCoordsCenter_castSucc]
    rfl

/-- Coordinatewise Gram–Schmidt identity: `zᵢ - c'ᵢ(v) = ⟪b*ᵢ, v - c⟫ / ‖b*ᵢ‖²`. -/
theorem gpvSub_sampleDCenter_eq (B : Fin n → E) (hB : LinearIndependent ℝ B) (c : E)
    (v : Submodule.span ℤ (Set.range B)) (i : Fin n) :
    ((gpvIntCombEquiv B hB).symm v i : ℝ) - gpvSampleDCenter B hB c v i =
      ⟪gramSchmidt ℝ B i, (v : E) - c⟫ / ‖gramSchmidt ℝ B i‖ ^ 2 := by
  let z := (gpvIntCombEquiv B hB).symm v
  have hnorm : ‖gramSchmidt ℝ B i‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (gpvNorm_gramSchmidt_pos hB i)).ne'
  have hv : (v : E) = ∑ j : Fin n, z j • B j := (gpvIntCombEquiv_symm_sum hB v).symm
  have hsplit : ⟪gramSchmidt ℝ B i, (v : E)⟫ =
      (z i : ℝ) * ‖gramSchmidt ℝ B i‖ ^ 2 +
        ⟪gramSchmidt ℝ B i, ∑ j : Fin n, if i < j then z j • B j else 0⟫ := by
    rw [hv, inner_sum, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [lt_irrefl, ↓reduceIte, inner_zero_right, zero_add]
    rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, inner_gramSchmidt_self_right]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le), ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right,
        gramSchmidt_inv_triangular ℝ B hlt, mul_zero, inner_zero_right]
    · rw [ite_eq_left hgt]
  unfold gpvSampleDCenter gpvSampleDCoordsCenter
  dsimp only [Fin.eta]
  rw [inner_sub_right, inner_sub_right, hsplit]
  dsimp only [z]
  have hn0 : ‖gramSchmidt ℝ B i‖ ≠ 0 := (gpvNorm_gramSchmidt_pos hB i).ne'
  field_simp [hn0]
  ring

/-- Product of step Gaussian weights equals the ambient Gaussian weight of `v - P c`. -/
theorem gpvProd_gaussianWeight_eq (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) (v : Submodule.span ℤ (Set.range B)) :
    (∏ i : Fin n, gaussianWeight (s / ‖gramSchmidt ℝ B i‖)
        (((gpvIntCombEquiv B hB).symm v i : ℝ) - gpvSampleDCenter B hB c v i)) =
      gaussianWeight s ((v : E) - gpvGramSchmidtProj B c) := by
  have hv_mem : (v : E) ∈ Submodule.span ℝ (Set.range B) :=
    Submodule.span_le_restrictScalars ℤ ℝ (Set.range B) v.2
  have hproj : (v : E) - gpvGramSchmidtProj B c = gpvGramSchmidtProj B ((v : E) - c) := by
    rw [gpvGramSchmidtProj_sub, gpvGramSchmidtProj_eq_self_of_mem_span hv_mem]
  simp only [gaussianWeight, ← Real.exp_sum, hproj, gpvNorm_sq_gramSchmidtProj, Real.norm_eq_abs,
    sq_abs]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gpvSub_sampleDCenter_eq B hB c v i]
  have hni : ‖gramSchmidt ℝ B i‖ ≠ 0 := (gpvNorm_gramSchmidt_pos hB i).ne'
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hni, hs0]

/-- Exact pointwise product probability formula for `gpvSampleD` at arbitrary center `c : E`. -/
theorem gpvSampleD_apply_toReal_proj (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) (v : Submodule.span ℤ (Set.range B)) :
    (gpvSampleD B hB s hs c v).toReal =
      gaussianWeight s ((v : E) - gpvGramSchmidtProj B c) /
        ∏ i : Fin n, ZLattice.gaussianMass ZLattice.intLatticeReal
          (s / ‖gramSchmidt ℝ B i‖) (gpvSampleDCenter B hB c v i) := by
  classical
  have heval : gpvSampleD B hB s hs c v =
      gpvSampleDCoords B hB s hs n le_rfl c ((gpvIntCombEquiv B hB).symm v) := by
    rw [gpvSampleD, PMF.map_apply, tsum_eq_single ((gpvIntCombEquiv B hB).symm v)]
    · simp
    · intro z hz
      exact ite_eq_right fun h => hz ((gpvIntCombEquiv B hB).injective (by simpa using h.symm))
  rw [heval, gpvSampleDCoords_apply, ENNReal.toReal_prod]
  have hterm (i : Fin n) :
      (gpvDiscreteGaussianInt (s / ‖gramSchmidt ℝ B i‖)
        (div_pos hs (gpvNorm_gramSchmidt_pos hB i))
        (gpvSampleDCenter B hB c v i) ((gpvIntCombEquiv B hB).symm v i)).toReal =
      gaussianWeight (s / ‖gramSchmidt ℝ B i‖)
        (((gpvIntCombEquiv B hB).symm v i : ℝ) - gpvSampleDCenter B hB c v i) /
      ZLattice.gaussianMass ZLattice.intLatticeReal
        (s / ‖gramSchmidt ℝ B i‖) (gpvSampleDCenter B hB c v i) :=
    gpvDiscreteGaussianInt_apply_toReal _ _ _ _
  simp_rw [show ∀ i : Fin n, gpvSampleDCoordsCenter B le_rfl c ((gpvIntCombEquiv B hB).symm v) i =
    gpvSampleDCenter B hB c v i from fun _ => rfl, hterm, Finset.prod_div_distrib,
    gpvProd_gaussianWeight_eq B hB s hs c v]

/-- Exact pointwise product probability formula for `gpvSampleD` when `c ∈ span ℝ (Set.range B)`. -/
theorem gpvSampleD_apply_toReal (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) {c : E} (hc : c ∈ Submodule.span ℝ (Set.range B))
    (v : Submodule.span ℤ (Set.range B)) :
    (gpvSampleD B hB s hs c v).toReal =
      gaussianWeight s ((v : E) - c) /
        ∏ i : Fin n, ZLattice.gaussianMass ZLattice.intLatticeReal
          (s / ‖gramSchmidt ℝ B i‖) (gpvSampleDCenter B hB c v i) := by
  rw [gpvSampleD_apply_toReal_proj, gpvGramSchmidtProj_eq_self_of_mem_span hc]

/-- Every lattice point lies in the support of `gpvSampleD`. -/
@[simp] theorem gpvSampleD_support (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) :
    (gpvSampleD B hB s hs c).support = Set.univ := by
  ext v
  simp only [PMF.mem_support_iff, Set.mem_univ, iff_true]
  intro h0
  have hpos : 0 < (gpvSampleD B hB s hs c v).toReal := by
    rw [gpvSampleD_apply_toReal_proj]
    exact div_pos (gaussianWeight_pos _ _) (Finset.prod_pos fun i _ =>
      ZLattice.gaussianMass_pos _ _ (div_pos hs (gpvNorm_gramSchmidt_pos hB i)) _)
  rw [h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

end SampleDDef

/-! ### GPV '08 Theorem 4.1: Zero-covolume statistical closeness of `SampleD` -/

section SampleDCloseness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

private theorem gpvDiscreteGaussian_eq_proj (B : Fin n → E)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))] (s : ℝ) (hs : 0 < s) (c : E) :
    ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c =
      ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs (gpvGramSchmidtProj B c) := by
  let L := Submodule.span ℤ (Set.range B)
  have hfactor (v : L) :
      gaussianWeight s ((v : E) - c) =
        gaussianWeight s (c - gpvGramSchmidtProj B c) *
          gaussianWeight s ((v : E) - gpvGramSchmidtProj B c) := by
    have hv : (v : E) ∈ Submodule.span ℝ (Set.range B) :=
      Submodule.span_le_restrictScalars ℤ ℝ (Set.range B) v.2
    simp only [gaussianWeight, ← Real.exp_add, gpvNorm_sq_sub_eq_proj_add hv c]
    congr 1
    ring
  have hmass : ZLattice.gaussianMass L s c =
      gaussianWeight s (c - gpvGramSchmidtProj B c) *
        ZLattice.gaussianMass L s (gpvGramSchmidtProj B c) := by
    simp only [ZLattice.gaussianMass, hfactor, tsum_mul_left]
  ext v
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [ZLattice.discreteGaussian_apply_toReal, ZLattice.discreteGaussian_apply_toReal,
    hfactor v, hmass, mul_div_mul_left _ _ (gaussianWeight_pos _ _).ne']

omit [FiniteDimensional ℝ E] in
private theorem gpvSampleD_denom_mem_Icc (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) (v : Submodule.span ℤ (Set.range B)) :
    (∏ i : Fin n, ZLattice.gaussianMass ZLattice.intLatticeReal
        (s / ‖gramSchmidt ℝ B i‖) (gpvSampleDCenter B hB c v i)) ∈
      Set.Icc
        ((∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖) * (1 - ε) ^ n)
        ((∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖) * (1 + ε) ^ n) := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have hstep (i : Fin n) := gpvGaussianMass_intLatticeReal_mem_Icc
    (div_pos hs (gpvNorm_gramSchmidt_pos hB i)) hε0 (hη i) (gpvSampleDCenter B hB c v i)
  refine ⟨?_, ?_⟩
  · calc (∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖) * (1 - ε) ^ n
        = ∏ i : Fin n, (s / ‖gramSchmidt ℝ B i‖) * (1 - ε) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := by
          gcongr with i _
          exact (hstep i).1
  · calc _ ≤ ∏ i : Fin n, (s / ‖gramSchmidt ℝ B i‖) * (1 + ε) := by
          refine Finset.prod_le_prod₀ (fun i _ => (ZLattice.gaussianMass_pos _ _
              (div_pos hs (gpvNorm_gramSchmidt_pos hB i)) _).le)
            (fun i _ => (hstep i).2)
      _ = (∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖) * (1 + ε) ^ n := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem gpvGaussianMass_proj_mem_Icc (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) :
    ZLattice.gaussianMass (Submodule.span ℤ (Set.range B)) s (gpvGramSchmidtProj B c) ∈
      Set.Icc
        ((∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖) * (1 - ε) ^ n)
        ((∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖) * (1 + ε) ^ n) := by
  let L := Submodule.span ℤ (Set.range B)
  let P := gpvSampleD B hB s hs c
  let A := ∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖
  let ZP (v : L) := ∏ i : Fin n, ZLattice.gaussianMass ZLattice.intLatticeReal
    (s / ‖gramSchmidt ℝ B i‖) (gpvSampleDCenter B hB c v i)
  have hPsum : Summable (fun v : L => (P v).toReal) :=
    ENNReal.summable_toReal (by rw [P.tsum_coe]; exact ENNReal.one_ne_top)
  have hPone : ∑' v : L, (P v).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun v => P.apply_ne_top v), P.tsum_coe, ENNReal.toReal_one]
  have hZP_pos (v : L) : 0 < ZP v := Finset.prod_pos fun i _ =>
    ZLattice.gaussianMass_pos _ _ (div_pos hs (gpvNorm_gramSchmidt_pos hB i)) _
  have hw_eq (v : L) :
      gaussianWeight s ((v : E) - gpvGramSchmidtProj B c) = (P v).toReal * ZP v := by
    rw [gpvSampleD_apply_toReal_proj B hB s hs c v, div_mul_cancel₀ _ (hZP_pos v).ne']
  have hsumW : Summable (fun v : L => (P v).toReal * ZP v) := by
    simpa only [← hw_eq] using ZLattice.summable_gaussianWeight L s hs (gpvGramSchmidtProj B c)
  have hmass :
      ZLattice.gaussianMass L s (gpvGramSchmidtProj B c) = ∑' v : L, (P v).toReal * ZP v :=
    tsum_congr hw_eq
  rw [hmass]
  refine ⟨?_, ?_⟩
  · calc A * (1 - ε) ^ n = ∑' v : L, (P v).toReal * (A * (1 - ε) ^ n) := by
          rw [tsum_mul_right, hPone, one_mul]
      _ ≤ ∑' v : L, (P v).toReal * ZP v :=
          (hPsum.mul_right _).tsum_le_tsum (fun v => mul_le_mul_of_nonneg_left
            (gpvSampleD_denom_mem_Icc B hB s hs ε hε0 hε1 hη c v).1 ENNReal.toReal_nonneg) hsumW
  · calc ∑' v : L, (P v).toReal * ZP v
        ≤ ∑' v : L, (P v).toReal * (A * (1 + ε) ^ n) :=
          hsumW.tsum_le_tsum (fun v => mul_le_mul_of_nonneg_left
            (gpvSampleD_denom_mem_Icc B hB s hs ε hε0 hε1 hη c v).2 ENNReal.toReal_nonneg)
            (hPsum.mul_right _)
      _ = A * (1 + ε) ^ n := by rw [tsum_mul_right, hPone, one_mul]

/-- Sharp pointwise ratio lower bound for `SampleD` against `ZLattice.discreteGaussian`. -/
theorem gpvSampleD_ge_ratio_mul_discreteGaussian (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) (v : Submodule.span ℤ (Set.range B)) :
    ENNReal.ofReal (((1 - ε) / (1 + ε)) ^ n) *
        ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c v ≤
      gpvSampleD B hB s hs c v := by
  let L := Submodule.span ℤ (Set.range B)
  let A := ∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖
  let ZP := ∏ i : Fin n, ZLattice.gaussianMass ZLattice.intLatticeReal
    (s / ‖gramSchmidt ℝ B i‖) (gpvSampleDCenter B hB c v i)
  let ZQ := ZLattice.gaussianMass L s (gpvGramSchmidtProj B c)
  have hA : 0 < A := Finset.prod_pos fun i _ => div_pos hs (gpvNorm_gramSchmidt_pos hB i)
  have hZP_mem := gpvSampleD_denom_mem_Icc B hB s hs ε hε0 hε1 hη c v
  have hZQ_mem := gpvGaussianMass_proj_mem_Icc B hB s hs ε hε0 hε1 hη c
  have hZP_pos : 0 < ZP := Finset.prod_pos fun i _ =>
    ZLattice.gaussianMass_pos _ _ (div_pos hs (gpvNorm_gramSchmidt_pos hB i)) _
  have hZQ_pos : 0 < ZQ := ZLattice.gaussianMass_pos L s hs (gpvGramSchmidtProj B c)
  have hratio : ((1 - ε) / (1 + ε)) ^ n ≤ ZQ / ZP := by
    rw [div_pow, div_le_div_iff₀ (pow_pos (by linarith) n) hZP_pos]
    have hmul : (1 - ε) ^ n * ZP ≤ (1 - ε) ^ n * (A * (1 + ε) ^ n) :=
      mul_le_mul_of_nonneg_left hZP_mem.2 (pow_nonneg (by linarith) n)
    have hmul2 : A * (1 - ε) ^ n * (1 + ε) ^ n ≤ ZQ * (1 + ε) ^ n :=
      mul_le_mul_of_nonneg_right hZQ_mem.1 (pow_nonneg (by linarith) n)
    linarith
  have hreal : ((1 - ε) / (1 + ε)) ^ n *
      (ZLattice.discreteGaussian L s hs c v).toReal ≤
      (gpvSampleD B hB s hs c v).toReal := by
    rw [gpvDiscreteGaussian_eq_proj B s hs c, ZLattice.discreteGaussian_apply_toReal,
      gpvSampleD_apply_toReal_proj]
    have hw : 0 < gaussianWeight s ((v : E) - gpvGramSchmidtProj B c) := gaussianWeight_pos _ _
    have hstep := mul_le_mul_of_nonneg_right hratio (div_pos hw hZQ_pos).le
    calc ((1 - ε) / (1 + ε)) ^ n * (gaussianWeight s ((v : E) - gpvGramSchmidtProj B c) / ZQ)
        ≤ ZQ / ZP * (gaussianWeight s ((v : E) - gpvGramSchmidtProj B c) / ZQ) := hstep
      _ = gaussianWeight s ((v : E) - gpvGramSchmidtProj B c) / ZP := by
          field_simp [hZP_pos.ne', hZQ_pos.ne']
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (ZLattice.discreteGaussian L s hs c) v),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (gpvSampleD B hB s hs c) v),
    ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg (by linarith) (by linarith)) n)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Tight GPV '08 Theorem 4.1 closeness bound: `SampleD` is within statistical distance
`1 - ((1 - ε) / (1 + ε)) ^ n` of `ZLattice.discreteGaussian`. -/
theorem gpvSampleD_closeTo_discreteGaussian_tight (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) :
    CloseTo (gpvSampleD B hB s hs c)
      (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c)
      (ENNReal.ofReal (1 - ((1 - ε) / (1 + ε)) ^ n)) := by
  have hle1 : ((1 - ε) / (1 + ε)) ^ n ≤ 1 :=
    pow_le_one₀ (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith))
  refine CloseTo.of_le_apply (sub_nonneg.mpr hle1) fun v => ?_
  simpa only [sub_sub_cancel] using
    gpvSampleD_ge_ratio_mul_discreteGaussian B hB s hs ε hε0 hε1 hη c v

/-- **GPV '08 Theorem 4.1**: whenever `0 < ε < 1` and `s / ‖gramSchmidt ℝ B i‖ ≥ η_ε(ℤ)` for
every `i`, `gpvSampleD B hB s hs c` is within statistical distance `((1 + ε) / (1 - ε)) ^ n - 1`
of `ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c`. -/
theorem gpvSampleD_closeTo_discreteGaussian (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) :
    CloseTo (gpvSampleD B hB s hs c)
      (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c)
      (ENNReal.ofReal (((1 + ε) / (1 - ε)) ^ n - 1)) := by
  refine (gpvSampleD_closeTo_discreteGaussian_tight B hB s hs ε hε0 hε1 hη c).mono ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hr : 1 ≤ ((1 + ε) / (1 - ε)) ^ n :=
    one_le_pow₀ ((one_le_div (by linarith)).mpr (by linarith))
  have hinv : ((1 - ε) / (1 + ε)) ^ n * ((1 + ε) / (1 - ε)) ^ n = 1 := by
    rw [← mul_pow]
    have h1 : (1 - ε) / (1 + ε) * ((1 + ε) / (1 - ε)) = 1 := by
      field_simp [show (1 + ε) ≠ 0 by linarith, show (1 - ε) ≠ 0 by linarith]
    rw [h1, one_pow]
  have hpos : 0 < ((1 - ε) / (1 + ε)) ^ n := pow_pos (div_pos (by linarith) (by linarith)) n
  nlinarith

/-- Total-variation form of GPV '08 Theorem 4.1 (`tvDist / 2 ≤ ((1 + ε) / (1 - ε)) ^ n - 1`). -/
theorem gpvSampleD_tvDist_le (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    [MeasurableSpace (Submodule.span ℤ (Set.range B))]
    [MeasurableSingletonClass (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) :
    tvDist (gpvSampleD B hB s hs c).toMeasure
        (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c).toMeasure / 2 ≤
      ((1 + ε) / (1 - ε)) ^ n - 1 := by
  have hnonneg : 0 ≤ ((1 + ε) / (1 - ε)) ^ n - 1 :=
    sub_nonneg.mpr (one_le_pow₀ ((one_le_div (by linarith)).mpr (by linarith)))
  have htv := (closeTo_ofReal_iff_tvDist_le hnonneg).mp
    (gpvSampleD_closeTo_discreteGaussian B hB s hs ε hε0 hε1 hη c)
  linarith

end SampleDCloseness

/-! ### Exact 1-D non-vacuity witness -/

section Witness1D

/-- In dimension `n = 1`, `gpvSampleD` coincides identically with `ZLattice.discreteGaussian`
at every positive width `s > 0` and every center `c` (with zero smoothing error). -/
theorem gpvSampleD_eq_discreteGaussian_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : Fin 1 → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (c : E) :
    gpvSampleD B hB s hs c =
      ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c := by
  let L := Submodule.span ℤ (Set.range B)
  have hconst (v : L) :
      gpvSampleDCenter B hB c v 0 = ⟪gramSchmidt ℝ B 0, c⟫ / ‖gramSchmidt ℝ B 0‖ ^ 2 := by
    simpa [gpvSampleDCenter] using gpvSampleDCoordsCenter_last B (le_rfl : 1 ≤ 1) c
      ((gpvIntCombEquiv B hB).symm v)
  let Z₀ := ZLattice.gaussianMass ZLattice.intLatticeReal
    (s / ‖gramSchmidt ℝ B 0‖) (⟪gramSchmidt ℝ B 0, c⟫ / ‖gramSchmidt ℝ B 0‖ ^ 2)
  have hZ₀ : 0 < Z₀ :=
    ZLattice.gaussianMass_pos _ _ (div_pos hs (gpvNorm_gramSchmidt_pos hB 0)) _
  have hP (v : L) :
      (gpvSampleD B hB s hs c v).toReal =
        gaussianWeight s ((v : E) - gpvGramSchmidtProj B c) / Z₀ := by
    rw [gpvSampleD_apply_toReal_proj, Fin.prod_univ_one, hconst v]
  have hZQ : ZLattice.gaussianMass L s (gpvGramSchmidtProj B c) = Z₀ := by
    have hPone : ∑' v : L, (gpvSampleD B hB s hs c v).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun v => PMF.apply_ne_top _ v), PMF.tsum_coe,
        ENNReal.toReal_one]
    have hsum : ZLattice.gaussianMass L s (gpvGramSchmidtProj B c) =
        ∑' v : L, (gpvSampleD B hB s hs c v).toReal * Z₀ :=
      tsum_congr fun v => by rw [hP v, div_mul_cancel₀ _ hZ₀.ne']
    rw [hsum, tsum_mul_right, hPone, one_mul]
  ext v
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [gpvDiscreteGaussian_eq_proj B s hs c, ZLattice.discreteGaussian_apply_toReal, hP v, hZQ]

/-- Concrete non-vacuity witness for `n = 1`: on the standard basis `B = (1) : Fin 1 → ℝ` of
`ℤ ⊂ ℝ`, `gpvSampleD` equals `ZLattice.discreteGaussian` at every positive width and center. -/
theorem witness_gpv_sampleD_1d (s : ℝ) (hs : 0 < s) (c : ℝ) :
    let B : Fin 1 → ℝ := fun _ => 1
    let hB : LinearIndependent ℝ B :=
      Fintype.linearIndependent_iff.mpr fun g hg i => by
        fin_cases i
        simpa [B] using hg
    letI : DiscreteTopology (Submodule.span ℤ (Set.range B)) :=
      gpvSpanInt_discreteTopology hB
    gpvSampleD B hB s hs c =
      ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c := by
  intro B hB
  let : DiscreteTopology (Submodule.span ℤ (Set.range B)) :=
    gpvSpanInt_discreteTopology hB
  exact gpvSampleD_eq_discreteGaussian_one B hB s hs c

end Witness1D

end PaperLib.InformationTheory.Cryptography.LatticeTrapdoor
