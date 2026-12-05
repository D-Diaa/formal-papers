module

public import PaperLib.Geometry.SpherePacking.DensestLattice
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Covolume

import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Four-Dimensional Lattice Sphere-Packing Optimality and the $D_4$ Root Lattice

This module constructs the four-dimensional checkerboard root lattice $D_4 \le \mathbb{R}^4$,
computes its covolume ($2$), minimal nonzero norm ($\sqrt{2}$), and canonical sphere-packing
density ($\pi^2 / 16$), proves the sharp Hermite inequalities in dimensions $2$ (Gauss), $3$
(Seeber), and $4$ (Korkine--Zolotareff) via Mordell's hyperplane-section inequality, and deduces
the optimality of $D_4$ among all four-dimensional lattices.

## Main declarations

- **Checkerboard lattice $D_4$** (`\label{def:sp-d4-lattice}`, `\label{prop:sp-d4-invariants}`):
  `PaperLib.ZLattice.d4Lattice`, `PaperLib.ZLattice.mem_d4Lattice_iff`,
  `PaperLib.ZLattice.instDiscreteTopologyD4Lattice`,
  `PaperLib.ZLattice.instIsZLatticeD4Lattice`, `PaperLib.ZLattice.isEven_d4Lattice`,
  `PaperLib.ZLattice.isIntegral_d4Lattice`, `PaperLib.ZLattice.covolume_d4Lattice`,
  `PaperLib.ZLattice.minNorm_d4Lattice`, `PaperLib.ZLattice.isSpherePacking_d4Lattice`,
  `PaperLib.ZLattice.canonicalPackingDensity_d4Lattice`.
- **Hermite, Seeber, Mordell, and Korkine--Zolotareff bounds** (`\label{thm:sp-hermite-two}`,
  `\label{thm:sp-hermite-three}`, `\label{thm:sp-mordell-inequality}`,
  `\label{thm:sp-hermite-four}`): `PaperLib.ZLattice.hermite_bound_two`,
  `PaperLib.ZLattice.hermite_bound_three`, `PaperLib.ZLattice.mordell_inequality`,
  `PaperLib.ZLattice.hermite_bound_four`,
  `PaperLib.ZLattice.minNorm_le_sqrt_two_of_covolume_eq_one`.
- **Four-dimensional optimality** (`\label{thm:sp-d4-optimality}`,
  `\label{prop:sp-d4-comparison-witnesses}`):
  `PaperLib.ZLattice.canonicalPackingDensity_le_pi_sq_div_sixteen`,
  `PaperLib.ZLattice.packingDensity_le_pi_sq_div_sixteen`,
  `PaperLib.ZLattice.isDensestLattice_d4Lattice`,
  `PaperLib.ZLattice.canonicalPackingDensity_span_basisFun_four`,
  `PaperLib.ZLattice.canonicalPackingDensity_span_basisFun_four_lt_d4`,
  `PaperLib.ZLattice.not_isDensestLattice_span_basisFun_four`,
  `PaperLib.ZLattice.not_areSimilar_span_basisFun_four_d4`,
  `PaperLib.ZLattice.exists_isZLattice_four_not_minNorm_le_sqrt_two`.
-/

public section

noncomputable section
open EuclideanGeometry MeasureTheory Metric Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace
namespace PaperLib.ZLattice
open _root_.ZLattice
private theorem nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h; simp at h0⟩
/-! ### The Checkerboard Root Lattice $D_4 \le \mathbb{R}^4$ -/
section D4Lattice
/-- The four-dimensional checkerboard root lattice
$D_4 = \{x \in \mathbb{Z}^4 \mid \sum_{i=0}^3 x_i \equiv 0 \pmod 2\}$ in
`EuclideanSpace ℝ (Fin 4)`. -/
@[expose]
def d4Lattice : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x | ∃ z : Fin 4 → ℤ, (∀ i, x.ofLp i = (z i : ℝ)) ∧ Even (∑ i, z i)}
  add_mem' := by
    rintro x y ⟨zx, hzx, hex⟩ ⟨zy, hzy, hey⟩
    exact ⟨zx + zy, fun i ↦ by
      simp [hzx i, hzy i],
      by simpa [Finset.sum_add_distrib] using hex.add hey⟩
  zero_mem' := ⟨0, fun _ ↦ by simp, by simp⟩
  smul_mem' := by
    rintro c x ⟨zx, hzx, hex⟩; refine ⟨c • zx, fun i ↦ by simp [hzx i], ?_⟩
    rw [show (∑ i : Fin 4, (c • zx) i) = c * ∑ i : Fin 4, zx i by
      simp [Pi.smul_apply, Finset.mul_sum]]
    exact Even.mul_left hex c

/-- Membership characterization for `PaperLib.ZLattice.d4Lattice`. -/
@[grind =]
theorem mem_d4Lattice_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ d4Lattice ↔ ∃ z : Fin 4 → ℤ, (∀ i, x.ofLp i = (z i : ℝ)) ∧ Even (∑ i, z i) := Iff.rfl

private lemma d4Lattice_le_span_basisFun :
    d4Lattice ≤ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ)) := by
  rintro x ⟨z, hz, _⟩
  rw [show x = ∑ i : Fin 4, z i • EuclideanSpace.basisFun (Fin 4) ℝ i by
    ext i; rw [Fin.sum_univ_four]; fin_cases i <;> simp [hz, EuclideanSpace.basisFun_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `PaperLib.ZLattice.d4Lattice` is a discrete subgroup of `EuclideanSpace ℝ (Fin 4)`. -/
instance instDiscreteTopologyD4Lattice : DiscreteTopology d4Lattice := by
  have : DiscreteTopology (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ))) :=
    instDiscreteTopologySpanOrthonormalBasis (EuclideanSpace.basisFun (Fin 4) ℝ)
  exact DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion d4Lattice_le_span_basisFun) (continuous_subtype_val.subtype_mk _)
    (Submodule.inclusion_injective d4Lattice_le_span_basisFun)

private def d4GenFun (j i : Fin 4) : ℝ := match j, i with
  | 0, 0 => 1 | 0, 1 => -1 | 0, _ => 0
  | 1, 1 => 1 | 1, 2 => -1 | 1, _ => 0
  | 2, 2 => 1 | 2, 3 => -1 | 2, _ => 0
  | 3, 2 => 1 | 3, 3 => 1 | 3, _ => 0

private def d4GenVec (j : Fin 4) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (d4GenFun j)

private lemma d4GenVec_mem (j : Fin 4) : d4GenVec j ∈ d4Lattice := by
  fin_cases j
  · exact ⟨![1, -1, 0, 0], fun i ↦ by fin_cases i <;> simp [d4GenVec, d4GenFun], ⟨0, by decide⟩⟩
  · exact ⟨![0, 1, -1, 0], fun i ↦ by fin_cases i <;> simp [d4GenVec, d4GenFun], ⟨0, by decide⟩⟩
  · exact ⟨![0, 0, 1, -1], fun i ↦ by fin_cases i <;> simp [d4GenVec, d4GenFun], ⟨0, by decide⟩⟩
  · exact ⟨![0, 0, 1, 1], fun i ↦ by fin_cases i <;> simp [d4GenVec, d4GenFun], ⟨1, by decide⟩⟩

private def d4Gen (j : Fin 4) : d4Lattice := ⟨d4GenVec j, d4GenVec_mem j⟩

private lemma linearIndependent_d4GenVec : LinearIndependent ℝ d4GenVec := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h := fun k : Fin 4 ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp k) hc
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d4GenVec, d4GenFun,
    PiLp.zero_apply] at h0 h1 h2 h3
  intro j; fin_cases j <;> dsimp <;> linarith

/-- `PaperLib.ZLattice.d4Lattice` is a full-rank $\mathbb{Z}$-lattice in
`EuclideanSpace ℝ (Fin 4)`. -/
instance instIsZLatticeD4Lattice : IsZLattice ℝ d4Lattice where
  span_top := by
    rw [eq_top_iff, ← linearIndependent_d4GenVec.span_eq_top_of_card_eq_finrank' (by simp)]
    exact Submodule.span_mono fun _ ⟨j, hj⟩ ↦ hj ▸ d4GenVec_mem j

private def d4Basis : Basis (Fin 4) ℤ d4Lattice :=
  Basis.mk (v := d4Gen)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' : ∑ j : Fin 4, (c j : ℝ) • d4GenVec j = 0 := by
        simpa [d4Gen, Int.cast_smul_eq_zsmul] using congrArg Subtype.val hc
      exact fun j ↦ Int.cast_injective (α := ℝ) (by
        simpa using Fintype.linearIndependent_iff.mp linearIndependent_d4GenVec
          (fun i ↦ (c i : ℝ)) hc' j))
    (by
      rintro ⟨x, hx⟩ _; rcases mem_d4Lattice_iff.mp hx with ⟨z, hz, k, hk⟩
      have hsum : z 0 + z 1 + z 2 + z 3 = k + k := by
        simpa [Fin.sum_univ_four, add_assoc] using hk
      let c : Fin 4 → ℤ := ![z 0, z 0 + z 1, z 0 + z 1 + z 2 - k, k]
      have hval : ∑ j : Fin 4, c j • d4GenVec j = x := by
        ext i; have hsumR : (z 0 : ℝ) + z 1 + z 2 + z 3 = k + k := by exact_mod_cast hsum
        fin_cases i <;> simp [Fin.sum_univ_four, d4GenVec, d4GenFun, c, hz] <;> linarith
      rw [← (Subtype.ext (by simpa [d4Gen] using hval) : ∑ j : Fin 4, c j • d4Gen j = ⟨x, hx⟩)]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

/-- Every vector in `PaperLib.ZLattice.d4Lattice` has even squared Euclidean norm. -/
theorem isEven_d4Lattice : ZLattice.IsEven d4Lattice := by
  rw [ZLattice.isEven_iff]; rintro x hx; rcases mem_d4Lattice_iff.mp hx with ⟨z, hz, k, hk⟩
  have hsum : z 0 + z 1 + z 2 + z 3 = k + k := by simpa [Fin.sum_univ_four, add_assoc] using hk
  refine ⟨2 * k ^ 2 - (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3), ?_⟩
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs, sq_abs, hz]
  exact_mod_cast (show z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 =
    2 * (2 * k ^ 2 - (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3)) by
    linear_combination (z 0 + z 1 + z 2 + z 3 + k + k) * hsum)

/-- `PaperLib.ZLattice.d4Lattice` is an integral $\mathbb{Z}$-lattice. -/
theorem isIntegral_d4Lattice : ZLattice.IsIntegral d4Lattice := isEven_d4Lattice.isIntegral

private def d4Gram : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = j then (2 : ℝ)
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1 else 0

private lemma inner_d4GenVec (i j : Fin 4) : ⟪d4GenVec i, d4GenVec j⟫ = d4Gram i j := by
  have hsum : ⟪d4GenVec i, d4GenVec j⟫ = ∑ k : Fin 4, d4GenFun i k * d4GenFun j k := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [d4GenVec, RCLike.inner_apply, conj_trivial, mul_comm, Fin.sum_univ_four]
  rw [hsum]; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, d4GenFun, d4Gram] <;> norm_num

private lemma det_d4Gram : d4Gram.det = 4 := by
  simp [d4Gram, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]
  norm_num

/-- **Covolume of $D_4$**: `covolume d4Lattice = 2`. -/
@[simp, grind =]
theorem covolume_d4Lattice : covolume d4Lattice = 2 := by
  have hG : (Matrix.gram ℝ fun j ↦ (d4Basis j : EuclideanSpace ℝ (Fin 4))) = d4Gram := by
    ext i j; simp only [Matrix.gram_apply, d4Basis, Basis.coe_mk, d4Gen]; exact inner_d4GenVec i j
  have hsq : covolume d4Lattice ^ 2 = 2 ^ 2 := by
    rw [covolume_sq_eq_det_gram d4Lattice d4Basis, hG, det_d4Gram]; norm_num
  exact (sq_eq_sq₀ (covolume_pos d4Lattice volume).le zero_le_two).mp hsq

/-- **Minimal nonzero norm of $D_4$**: `minNorm d4Lattice = Real.sqrt 2`. -/
@[simp, grind =]
theorem minNorm_d4Lattice : minNorm d4Lattice = Real.sqrt 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 4)) := nontrivial_euclideanSpace_of_pos (by decide)
  refine le_antisymm ?_ ((le_minNorm_iff d4Lattice).mpr fun x hx hx0 ↦ ?_)
  · have h0_sq : ‖d4GenVec 0‖ ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.sq_sqrt zero_le_two]
      simp [d4GenVec, d4GenFun]; norm_num
    have h0_norm : ‖d4GenVec 0‖ = Real.sqrt 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp h0_sq
    exact h0_norm ▸ minNorm_le_norm (d4GenVec_mem 0) fun h0 ↦ by
      rw [h0, norm_zero] at h0_norm; exact (Real.sqrt_pos.mpr zero_lt_two).ne' h0_norm.symm
  · obtain ⟨m, hm⟩ := (ZLattice.isEven_iff.mp isEven_d4Lattice) x hx
    have hnorm_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2; have hm1 : (1 : ℤ) ≤ m := by
      have : (0 : ℝ) < m := by linarith [show (0 : ℝ) < 2 * (m : ℝ) from hm ▸ hnorm_pos]
      exact_mod_cast this
    have hsq : Real.sqrt 2 ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [Real.sq_sqrt zero_le_two, hm]; exact_mod_cast (show (2 : ℤ) ≤ 2 * m by linarith)
    exact (sq_le_sq₀ (Real.sqrt_nonneg 2) (norm_nonneg x)).mp hsq

/-- `PaperLib.ZLattice.d4Lattice` forms a sphere packing of radius $\sqrt{2}/2$ in
$\mathbb{R}^4$. -/
theorem isSpherePacking_d4Lattice :
    IsSpherePacking (Real.sqrt 2 / 2) (d4Lattice : Set (EuclideanSpace ℝ (Fin 4))) := by
  have h := isSpherePacking_minNorm_div_two d4Lattice; rwa [minNorm_d4Lattice] at h

/-- Lebesgue volume of the open unit ball in $\mathbb{R}^4$: $\pi^2 / 2$. -/
private theorem volume_real_unitBall_four :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) = Real.pi ^ 2 / 2 := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp) 0 1]
  rw [show finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 by
    simp, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]; norm_num

/-- **Canonical packing density of $D_4$**: $\pi^2 / 16$. -/
@[simp, grind =]
theorem canonicalPackingDensity_d4Lattice :
    canonicalPackingDensity d4Lattice = Real.pi ^ 2 / 16 := by
  rw [canonicalPackingDensity_eq_mul_volume_unitBall (by decide) d4Lattice,
    minNorm_d4Lattice, volume_real_unitBall_four, covolume_d4Lattice]
  have hsq4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
  calc (Real.sqrt 2 / 2) ^ 4 * (Real.pi ^ 2 / 2) / 2
      = (Real.sqrt 2 ^ 4 / 16) * (Real.pi ^ 2 / 2) / 2 := by ring
    _ = Real.pi ^ 2 / 16 := by rw [hsq4]; ring
end D4Lattice
/-! ### Hermite's Inequality in Dimension $2$ (Gauss Reduction) -/
section DimensionTwo
private def twoDimReducedBasis {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    (b : Basis (Fin 2) ℤ L) {a c u v : ℤ} (hbez : a * u + c * v = 1) (q : ℤ) :
    Basis (Fin 2) ℤ L :=
  let w₀ : L := a • b 0 + c • b 1; let w₂ : L := (-v) • b 0 + u • b 1 - q • w₀
  Basis.mk (v := ![w₀, w₂])
    (by
      rw [Fintype.linearIndependent_iff]; intro r hr; rw [Fin.sum_univ_two] at hr
      have hcomb : (r 0 * a + r 1 * (-v - q * a)) • b 0 +
          (r 0 * c + r 1 * (u - q * c)) • b 1 = 0 := by
        have h1 : r 0 • w₀ + r 1 • w₂ =
            (r 0 * a + r 1 * (-v - q * a)) • b 0 + (r 0 * c + r 1 * (u - q * c)) • b 1 := by
          dsimp [w₀, w₂]; simp only [smul_add, smul_sub, ← mul_smul]; module
        rwa [← h1]
      have hli := Fintype.linearIndependent_iff.mp b.linearIndependent
        ![r 0 * a + r 1 * (-v - q * a), r 0 * c + r 1 * (u - q * c)]
        (by simpa [Fin.sum_univ_two] using hcomb)
      have hc0 := hli 0; have hc1 := hli 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
      have hr1 : r 1 = 0 := by linear_combination (-c) * hc0 + a * hc1 - r 1 * hbez
      have hr0 : r 0 = 0 := by
        linear_combination u * hc0 + v * hc1 - (r 0 - r 1 * q) * hbez + q * hr1
      intro i; fin_cases i <;> assumption)
    (by
      intro x _
      let y₀ : ℤ := u * b.repr x 0 + v * b.repr x 1 + q * (-c * b.repr x 0 + a * b.repr x 1)
      let y₁ : ℤ := -c * b.repr x 0 + a * b.repr x 1
      have hcomb : y₀ • w₀ + y₁ • w₂ =
          (y₀ * a + y₁ * (-v - q * a)) • b 0 + (y₀ * c + y₁ * (u - q * c)) • b 1 := by
        dsimp [w₀, w₂]; simp only [smul_add, smul_sub, ← mul_smul]; module
      have h0 : y₀ * a + y₁ * (-v - q * a) = b.repr x 0 := by
        dsimp [y₀, y₁]; linear_combination b.repr x 0 * hbez
      have h1 : y₀ * c + y₁ * (u - q * c) = b.repr x 1 := by
        dsimp [y₀, y₁]; linear_combination b.repr x 1 * hbez
      have hsum : y₀ • w₀ + y₁ • w₂ = x := by
        rw [hcomb, h0, h1]; have hb := b.sum_repr x; rw [Fin.sum_univ_two] at hb; exact hb
      rw [← hsum]
      exact Submodule.add_mem _ (Submodule.smul_mem _ y₀ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ y₁ (Submodule.subset_span ⟨1, rfl⟩)))

/-- **Hermite's inequality in dimension $2$ ($\gamma_2 = 2 / \sqrt{3}$)**: every discrete
full-rank $\mathbb{Z}$-lattice $L \le \mathbb{R}^2$ satisfies
$\mathrm{minNorm}(L)^2 \le (2 / \sqrt{3})\,\mathrm{covolume}(L)$. -/
theorem hermite_bound_two
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology L] [IsZLattice ℝ L] :
    minNorm L ^ 2 ≤ (2 / Real.sqrt 3) * covolume L := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_euclideanSpace_of_pos (by decide)
  have hrank : finrank ℤ L = 2 := by rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  let b : Basis (Fin 2) ℤ L := (Module.finBasis ℤ L).reindex (finCongr hrank)
  let w₀ : L := ⟨minVector L, minVector_mem L⟩; let a : ℤ := b.repr w₀ 0; let c : ℤ := b.repr w₀ 1
  have hw₀_eq : w₀ = a • b 0 + c • b 1 := by
    have hsum := b.sum_repr w₀; rw [Fin.sum_univ_two] at hsum; exact hsum.symm
  have hac_ne : a ≠ 0 ∨ c ≠ 0 := by
    by_contra h0; push Not at h0
    exact minVector_ne_zero L (congrArg Subtype.val (show w₀ = 0 by rw [hw₀_eq, h0.1, h0.2]; simp))
  let g : ℕ := Int.gcd a c; have hg_pos : 0 < g := by
    rcases hac_ne with ha | hc
    · exact Int.gcd_pos_of_ne_zero_left c ha
    · exact Int.gcd_pos_of_ne_zero_right a hc
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a c; obtain ⟨c', hc'⟩ := Int.gcd_dvd_right a c
  let w₀' : L := a' • b 0 + c' • b 1; have hgw₀' : (g : ℤ) • w₀' = w₀ := by
    have ha'' : a = (g : ℤ) * a' := ha'; have hc'' : c = (g : ℤ) * c' := hc'
    rw [hw₀_eq, ha'', hc'']; dsimp [w₀']; simp only [smul_add, mul_smul]
  have hw₀'_ne : (w₀' : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
    have hval := congrArg Subtype.val hgw₀'
    rw [Submodule.coe_smul_of_tower, h0, smul_zero] at hval; exact minVector_ne_zero L hval.symm
  have hnorm_g : minNorm L = (g : ℝ) * ‖(w₀' : EuclideanSpace ℝ (Fin 2))‖ := by
    have hval := congrArg Subtype.val hgw₀'; rw [← norm_minVector L]
    change ‖(w₀ : EuclideanSpace ℝ (Fin 2))‖ = (g : ℝ) * ‖(w₀' : EuclideanSpace ℝ (Fin 2))‖
    rw [← hval, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ, norm_smul,
      Int.cast_natCast, Real.norm_natCast]
  have hg_eq_one : g = 1 := le_antisymm (by
    have hmin_le := minNorm_le_norm w₀'.2 hw₀'_ne
    have hpos : 0 < ‖(w₀' : EuclideanSpace ℝ (Fin 2))‖ := norm_pos_iff.mpr hw₀'_ne
    exact_mod_cast (by nlinarith : (g : ℝ) ≤ 1)) hg_pos
  have hbez : a * Int.gcdA a c + c * Int.gcdB a c = 1 := by
    have h := Int.gcd_eq_gcd_ab a c
    rw [show Int.gcd a c = g from rfl, hg_eq_one, Nat.cast_one] at h; exact h.symm
  let w₁ : L := (-Int.gcdB a c) • b 0 + Int.gcdA a c • b 1
  let v₀ : EuclideanSpace ℝ (Fin 2) := minVector L
  let v₁ : EuclideanSpace ℝ (Fin 2) := (w₁ : EuclideanSpace ℝ (Fin 2))
  let q : ℤ := round (⟪v₁, v₀⟫ / ‖v₀‖ ^ 2)
  let b₂ : Basis (Fin 2) ℤ L := twoDimReducedBasis b hbez q
  have hb₂_zero : (b₂ 0 : EuclideanSpace ℝ (Fin 2)) = v₀ := by
    simp only [b₂, twoDimReducedBasis, Basis.coe_mk, Matrix.cons_val_zero]
    exact congrArg Subtype.val hw₀_eq.symm
  let w₂ : EuclideanSpace ℝ (Fin 2) := (b₂ 1 : EuclideanSpace ℝ (Fin 2))
  have hw₂_eq : w₂ = v₁ - (q : ℝ) • v₀ := by
    simp only [w₂, b₂, twoDimReducedBasis, Basis.coe_mk, Matrix.cons_val_one, ← hw₀_eq]
    simp [w₁, v₁, v₀, w₀, ← Int.cast_smul_eq_zsmul ℝ]
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ b₂.ne_zero 1 (Subtype.ext h0)
  have hv₀_ne : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr (minVector_ne_zero L)
  have hv₀_sq_pos : 0 < ‖v₀‖ ^ 2 := by
    dsimp [v₀]; rw [norm_minVector L]; exact pow_pos (minNorm_pos L) 2
  have hw₂_norm_sq : minNorm L ^ 2 ≤ ‖w₂‖ ^ 2 :=
    pow_le_pow_left₀ (minNorm_nonneg L) (minNorm_le_norm (b₂ 1).2 hw₂_ne) 2
  have hinner_bound : |⟪w₂, v₀⟫| ≤ (1 / 2) * ‖v₀‖ ^ 2 := by
    have hinner_eq : ⟪w₂, v₀⟫ = (⟪v₁, v₀⟫ / ‖v₀‖ ^ 2 - (q : ℝ)) * ‖v₀‖ ^ 2 := by
      rw [hw₂_eq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hv₀_ne]
    rw [hinner_eq, abs_mul, abs_of_pos hv₀_sq_pos]
    exact mul_le_mul_of_nonneg_right (abs_sub_round _) hv₀_sq_pos.le
  have hinner_sq : ⟪v₀, w₂⟫ ^ 2 ≤ (1 / 4) * minNorm L ^ 4 := by
    rw [real_inner_comm, ← sq_abs ⟪w₂, v₀⟫]; rw [norm_minVector L] at hinner_bound
    nlinarith [abs_nonneg ⟪w₂, v₀⟫]
  have hcov_sq : (3 / 4) * minNorm L ^ 4 ≤ covolume L ^ 2 := by
    rw [covolume_sq_eq_det_gram L b₂, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, hb₂_zero, show (b₂ 1 : EuclideanSpace ℝ (Fin 2)) = w₂ from rfl,
      real_inner_self_eq_norm_sq, real_inner_comm v₀ w₂, ← sq]
    rw [norm_minVector L]
    have hprod : minNorm L ^ 4 ≤ minNorm L ^ 2 * ‖w₂‖ ^ 2 := by
      nlinarith [pow_nonneg (minNorm_nonneg L) 2]
    linarith
  have hsq_le : ((Real.sqrt 3 / 2) * minNorm L ^ 2) ^ 2 ≤ covolume L ^ 2 := by
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  linarith [(sq_le_sq₀ (by positivity) (covolume_pos L volume).le).mp hsq_le]
end DimensionTwo
/-! ### Seeber's Inequality in Dimension $3$ (Minkowski Basis Reduction) -/
section DimensionThree
private theorem exists_min_norm_outside {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] (S : Submodule ℤ E) (hS : ∃ x ∈ L, x ∉ S) :
    ∃ v ∈ L, v ∉ S ∧ ∀ w ∈ L, w ∉ S → ‖v‖ ≤ ‖w‖ := by
  obtain ⟨x₀, hx₀L, hx₀S⟩ := hS
  let F : Set E := (closedBall (0 : E) ‖x₀‖ ∩ (L : Set E)) \ (S : Set E)
  obtain ⟨v, hvF, hvmin⟩ := F.exists_min_image (‖·‖)
    (L.toAddSubgroup.finite_inter (isBounded_closedBall (x := (0 : E)) (r := ‖x₀‖))).sdiff
    ⟨x₀, ⟨by simp, hx₀L⟩, hx₀S⟩
  refine ⟨v, hvF.1.2, hvF.2, fun w hwL hwS ↦ ?_⟩; by_cases hw : ‖w‖ ≤ ‖x₀‖
  · exact hvmin w ⟨⟨by simpa [mem_closedBall_zero_iff] using hw, hwL⟩, hwS⟩
  · exact (hvmin x₀ ⟨⟨by simp, hx₀L⟩, hx₀S⟩).trans (le_of_not_ge hw)

private lemma inner_le_half_norm_sq_of_add_sub_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hadd : ‖v‖ ^ 2 ≤ ‖v + u‖ ^ 2)
    (hsub : ‖v‖ ^ 2 ≤ ‖v - u‖ ^ 2) : |⟪u, v⟫| ≤ ‖u‖ ^ 2 / 2 := by
  rw [norm_add_sq_real, real_inner_comm u v] at hadd
  rw [norm_sub_sq_real, real_inner_comm u v] at hsub; rw [abs_le]; constructor <;> linarith

private lemma threeDim_shift_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u₀ u₁ u₂ : E) (s₀ s₁ s₂ : ℝ) : (1 - s₀) * ‖s₀ • u₀ + s₁ • u₁ + s₂ • u₂‖ ^ 2 +
      s₀ * ‖(s₀ - 1) • u₀ + s₁ • u₁ + s₂ • u₂‖ ^ 2 =
      s₀ * (1 - s₀) * ‖u₀‖ ^ 2 + ‖s₁ • u₁ + s₂ • u₂‖ ^ 2 := by
  rw [show s₀ • u₀ + s₁ • u₁ + s₂ • u₂ = s₀ • u₀ + (s₁ • u₁ + s₂ • u₂) by module,
    show (s₀ - 1) • u₀ + s₁ • u₁ + s₂ • u₂ = (s₀ - 1) • u₀ + (s₁ • u₁ + s₂ • u₂) by module]
  generalize s₁ • u₁ + s₂ • u₂ = w; rw [norm_add_sq_real, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]; ring

private lemma threeDim_half_corner_contradiction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} {u₀ u₁ u₂ : E}
    (hu₀L : u₀ ∈ L) (hu₁L : u₁ ∈ L) (hu₂_not_span : u₂ ∉ Submodule.span ℤ {u₀, u₁})
    (hspan12 : ∀ w ∈ L, w ∉ Submodule.span ℤ {u₀, u₁} → ‖u₂‖ ^ 2 ≤ ‖w‖ ^ 2)
    (hmin0 : ∀ w ∈ L, w ≠ 0 → ‖u₀‖ ^ 2 ≤ ‖w‖ ^ 2)
    (ha_pos : 0 < ‖u₀‖ ^ 2) (hab : ‖u₀‖ ^ 2 ≤ ‖u₁‖ ^ 2) (hbc : ‖u₁‖ ^ 2 ≤ ‖u₂‖ ^ 2)
    (hd : ⟪u₀, u₁⟫ ≤ ‖u₀‖ ^ 2 / 2)
    {y : E} (hyL : y ∈ L) (hy_not_span : y ∉ Submodule.span ℤ {u₀, u₁})
    (hy_eq : y = (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) : False := by
  have hy2 : (2 : ℤ) • y = u₀ + u₁ + u₂ := by
    rw [← Int.cast_smul_eq_zsmul ℝ, hy_eq]; norm_num; module
  have hu₂L : u₂ ∈ L := by
    have hsub := L.sub_mem (L.sub_mem (L.smul_mem 2 hyL) hu₀L) hu₁L
    rwa [show (2 : ℤ) • y - u₀ - u₁ = u₂ by rw [hy2]; module] at hsub
  have hy_sub2_not_span : y - u₂ ∉ Submodule.span ℤ {u₀, u₁} := fun hmem ↦ hu₂_not_span (by
    rw [show u₂ = u₀ + u₁ - (2 : ℤ) • (y - u₂) by rw [smul_sub, hy2]; module]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert u₀ {u₁}))
      (Submodule.subset_span (Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁))))
      (Submodule.smul_mem _ 2 hmem))
  have hc1 : ‖u₂‖ ^ 2 ≤ ‖y‖ ^ 2 := hspan12 y hyL hy_not_span
  have hc2 : ‖u₂‖ ^ 2 ≤ ‖y - u₂‖ ^ 2 := hspan12 (y - u₂) (L.sub_mem hyL hu₂L) hy_sub2_not_span
  have hpara : ‖y‖ ^ 2 + ‖y - u₂‖ ^ 2 =
      (1 / 2) * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + 2 * ⟪u₀, u₁⟫) + (1 / 2) * ‖u₂‖ ^ 2 := by
    rw [show y = ((1 / 2 : ℝ) • (u₀ + u₁)) + (1 / 2 : ℝ) • u₂ by rw [hy_eq]; module,
      show ((1 / 2 : ℝ) • (u₀ + u₁) + (1 / 2 : ℝ) • u₂) - u₂ =
        ((1 / 2 : ℝ) • (u₀ + u₁)) - (1 / 2 : ℝ) • u₂ by module]
    simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hab_eq : ‖u₀‖ ^ 2 = ‖u₁‖ ^ 2 := by nlinarith
  have hbc_eq : ‖u₁‖ ^ 2 = ‖u₂‖ ^ 2 := by nlinarith
  have hd_eq : ⟪u₀, u₁⟫ = ‖u₀‖ ^ 2 / 2 := by nlinarith
  have hsq1 : ‖u₀‖ ^ 2 ≤ ‖y - u₁‖ ^ 2 := hmin0 (y - u₁) (L.sub_mem hyL hu₁L) fun h0 ↦
    hy_not_span (by
      rw [show y = (y - u₁) + u₁ by abel, h0, zero_add]
      exact Submodule.subset_span (Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁)))
  have hsq0 : ‖u₀‖ ^ 2 ≤ ‖y - u₀‖ ^ 2 := hmin0 (y - u₀) (L.sub_mem hyL hu₀L) fun h0 ↦
    hy_not_span (by
      rw [show y = (y - u₀) + u₀ by abel, h0, zero_add]
      exact Submodule.subset_span (Set.mem_insert u₀ {u₁}))
  have hsum_sq : ‖y - u₁‖ ^ 2 + ‖y - u₀‖ ^ 2 = ‖u₀‖ ^ 2 := by
    rw [show y - u₁ = (1 / 2 : ℝ) • u₀ + (-1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ by rw [hy_eq]; module,
      show y - u₀ = (-1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ by rw [hy_eq]; module]
    simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right, inner_add_left]; linarith
  linarith

private lemma det_gram_three_ge_half_mul_of_nonneg_de {a b d e f : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hd0 : 0 ≤ d) (hd : d ≤ a / 2) (he0 : 0 ≤ e) (he : e ≤ a / 2)
    (hf_abs : |f| ≤ b / 2) (hneg : -(a + b) / 2 ≤ -d - e + f) :
    0 ≤ (1 / 2) * a * b ^ 2 + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - b * d ^ 2 := by
  let Q := (1 / 2) * a * b ^ 2 + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - b * d ^ 2; change 0 ≤ Q
  have hf_le : f ≤ b / 2 := (abs_le.mp hf_abs).2; have hf_ge : -(b / 2) ≤ f := (abs_le.mp hf_abs).1
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := le_antisymm (hb0 ▸ hab) ha
    simp [Q, ha0, hb0, le_antisymm (by linarith) hd0, le_antisymm (by linarith) he0,
      show f = 0 by linarith]
  have hb_pos : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb0)
  have hba4 : 0 ≤ (1 / 4) * a * b * (b - a) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb_pos.le) (sub_nonneg.mpr hab)
  have hP0 : 0 ≤ (1 / 2) * a * b ^ 2 - b * (d ^ 2 + e ^ 2) := by
    have h1 : b * (d ^ 2 + e ^ 2) ≤ b * (a ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hb_pos.le; linarith
  by_cases hf0 : 0 ≤ f
  · have hP_top : 0 ≤ (1 / 4) * a * b ^ 2 + b * d * e - b * (d ^ 2 + e ^ 2) := by
      have hquad : d ^ 2 + e ^ 2 - d * e ≤ a ^ 2 / 4 := by by_cases hde_cmp : d ≤ e <;> nlinarith
      linarith [mul_le_mul_of_nonneg_left hquad hb_pos.le]
    let R := (b - 2 * f) * ((1 / 2) * a * b ^ 2 - b * (d ^ 2 + e ^ 2)) +
      (2 * f) * ((1 / 4) * a * b ^ 2 + b * d * e - b * (d ^ 2 + e ^ 2)) + b * a * f * (b / 2 - f)
    have hrhs : 0 ≤ R := add_nonneg (add_nonneg (mul_nonneg (by linarith) hP0)
      (mul_nonneg (by linarith) hP_top))
      (mul_nonneg (mul_nonneg (mul_nonneg hb_pos.le ha) hf0) (by linarith))
    nlinarith [show b * Q = R by dsimp [Q, R]; ring]
  · push Not at hf0; let g : ℝ := -f; have hg_pos : 0 < g := by dsimp [g]; linarith
    have hg_le_half : g ≤ b / 2 := by dsimp [g]; linarith
    by_cases hde_sum : d + e ≤ a / 2
    · have hP_top : 0 ≤ (1 / 4) * a * b ^ 2 - b * (d + e) ^ 2 + b * d * e := by
        have h1 : b * (d + e) ^ 2 ≤ b * (a / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hde_sum 2) hb_pos.le
        have h3 : 0 ≤ b * d * e := mul_nonneg (mul_nonneg hb_pos.le hd0) he0; linarith
      let R := (b - 2 * g) * ((1 / 2) * a * b ^ 2 - b * (d ^ 2 + e ^ 2)) +
        (2 * g) * ((1 / 4) * a * b ^ 2 - b * (d + e) ^ 2 + b * d * e) + b * a * g * (b / 2 - g)
      have hrhs : 0 ≤ R := add_nonneg (add_nonneg (mul_nonneg (by linarith) hP0)
        (mul_nonneg (by linarith) hP_top))
        (mul_nonneg (mul_nonneg (mul_nonneg hb_pos.le ha) hg_pos.le) (by linarith))
      nlinarith [show b * Q = R by dsimp [Q, R, g]; ring]
    · push Not at hde_sum; let s : ℝ := d + e; let u : ℝ := (a + b) / 2 - s
      have hgu : g ≤ u := by dsimp [g, u, s]; linarith
      have hu_pos : 0 < u := lt_of_lt_of_le hg_pos hgu
      have hde_min : 0 ≤ d * e - a * (2 * s - a) / 4 := by
        rw [show d * e - a * (2 * s - a) / 4 = (a / 2 - d) * (a / 2 - e) by dsimp [s]; ring]
        exact mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr he)
      have hPu : 0 ≤ (1 / 2) * a * b ^ 2 - 2 * d * e * u - a * u ^ 2 - b * e ^ 2 - b * d ^ 2 := by
        rw [show (1 / 2) * a * b ^ 2 - 2 * d * e * u - a * u ^ 2 - b * e ^ 2 - b * d ^ 2 =
            (b - a + 2 * s) * (d * e - a * (2 * s - a) / 4) +
            (b / 4) * (a * (b - a) + 4 * (s - a / 2) * (a - s)) by dsimp [u, s]; ring]
        exact add_nonneg (mul_nonneg (by dsimp [s]; linarith) hde_min)
          (mul_nonneg (by positivity) (add_nonneg (mul_nonneg ha (sub_nonneg.mpr hab))
            (mul_nonneg (mul_nonneg (by norm_num) (by dsimp [s]; linarith))
              (by dsimp [s]; linarith))))
      let R := (u - g) * ((1 / 2) * a * b ^ 2 - b * (d ^ 2 + e ^ 2)) +
        g * ((1 / 2) * a * b ^ 2 - 2 * d * e * u - a * u ^ 2 - b * e ^ 2 - b * d ^ 2) +
        u * a * g * (u - g)
      have hrhs : 0 ≤ R := add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hgu) hP0)
        (mul_nonneg hg_pos.le hPu))
        (mul_nonneg (mul_nonneg (mul_nonneg hu_pos.le ha) hg_pos.le) (sub_nonneg.mpr hgu))
      nlinarith [show u * Q = R by dsimp [Q, R, g]; ring]

private lemma det_gram_three_ge_half_mul {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hd : |d| ≤ a / 2) (he : |e| ≤ a / 2) (hf : |f| ≤ b / 2)
    (hsigns : ∀ ε₀ ε₁ : ℝ, ε₀ ^ 2 = 1 → ε₁ ^ 2 = 1 → -(a + b) / 2 ≤ ε₀ * ε₁ * d + ε₀ * e + ε₁ * f) :
    (1 / 2) * a * b * c ≤ a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 := by
  have hd_sq : d ^ 2 ≤ (1 / 2) * a * b := by
    have h1 : d ^ 2 ≤ (a / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg d]
    nlinarith
  have hc_elim : (1 / 2) * a * b ^ 2 + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - b * d ^ 2 ≤
      (1 / 2) * a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hbc (sub_nonneg.mpr hd_sq)]
  let ε₀ : ℝ := if 0 ≤ e then 1 else -1; let ε₁ : ℝ := if 0 ≤ ε₀ * d then 1 else -1
  have hε₀_sq : ε₀ ^ 2 = 1 := by dsimp [ε₀]; split_ifs <;> norm_num
  have hε₁_sq : ε₁ ^ 2 = 1 := by dsimp [ε₁]; split_ifs <;> norm_num
  have he'0 : 0 ≤ ε₀ * e := by dsimp [ε₀]; split_ifs with h <;> linarith
  have hd'0 : 0 ≤ ε₀ * ε₁ * d := by
    have hmul : 0 ≤ ε₁ * (ε₀ * d) := by dsimp [ε₁]; split_ifs with h <;> linarith
    linarith
  let d' : ℝ := ε₀ * ε₁ * d; let e' : ℝ := ε₀ * e; let f' : ℝ := ε₁ * f
  have h0_abs : |ε₀| = 1 := by dsimp [ε₀]; split_ifs <;> norm_num
  have h1_abs : |ε₁| = 1 := by dsimp [ε₁]; split_ifs <;> norm_num
  have hd'_abs : d' ≤ a / 2 := by
    have : |d'| = |d| := by dsimp [d']; rw [abs_mul, abs_mul, h0_abs, h1_abs]; ring
    linarith [abs_of_nonneg hd'0]
  have he'_abs : e' ≤ a / 2 := by
    have : |e'| = |e| := by dsimp [e']; rw [abs_mul, h0_abs, one_mul]
    linarith [abs_of_nonneg he'0]
  have hf'_abs : |f'| ≤ b / 2 := by
    rwa [show |f'| = |f| by dsimp [f']; rw [abs_mul, h1_abs, one_mul]]
  have hneg : -(a + b) / 2 ≤ -d' - e' + f' := by
    have h := hsigns (-ε₀) ε₁ (by linear_combination hε₀_sq) hε₁_sq; dsimp [d', e', f']; linarith
  have hmain :=
    det_gram_three_ge_half_mul_of_nonneg_de ha hab hd'0 hd'_abs he'0 he'_abs hf'_abs hneg
  have hpoly_eq : (1 / 2) * a * b ^ 2 + 2 * d' * e' * f' - a * f' ^ 2 - b * e' ^ 2 - b * d' ^ 2 =
      (1 / 2) * a * b ^ 2 + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - b * d ^ 2 := by
    dsimp [d', e', f']
    linear_combination (2 * d * e * f * ε₁ ^ 2 - b * d ^ 2 * ε₁ ^ 2 - b * e ^ 2) * hε₀_sq +
      (2 * d * e * f - b * d ^ 2 - a * f ^ 2) * hε₁_sq
  linarith

private lemma threeDim_reduced_linearIndependent
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))} {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (hv₀L : v₀ ∈ L) (hv₀_ne : v₀ ≠ 0) (hv₁L : v₁ ∈ L) (hv₁_not_S₁ : v₁ ∉ Submodule.span ℤ {v₀})
    (hv₁_min : ∀ w ∈ L, w ∉ Submodule.span ℤ {v₀} → ‖v₁‖ ≤ ‖w‖)
    (hv₂L : v₂ ∈ L) (hv₂_not_S₂ : v₂ ∉ Submodule.span ℤ {v₀, v₁})
    (hv₂_min : ∀ w ∈ L, w ∉ Submodule.span ℤ {v₀, v₁} → ‖v₂‖ ≤ ‖w‖)
    (h01_sq : ‖v₀‖ ^ 2 ≤ ‖v₁‖ ^ 2) (h12_sq : ‖v₁‖ ^ 2 ≤ ‖v₂‖ ^ 2)
    (hd_abs : |⟪v₀, v₁⟫| ≤ ‖v₀‖ ^ 2 / 2) : LinearIndependent ℝ ![v₀, v₁, v₂] := by
  have hv₁_pm : ∀ ε : ℤ, v₁ + ε • v₀ ∉ Submodule.span ℤ {v₀} := fun ε hmem ↦ hv₁_not_S₁ (by
    simpa [add_sub_cancel_right] using Submodule.sub_mem _ hmem
      (Submodule.smul_mem _ ε (Submodule.subset_span (Set.mem_singleton v₀))))
  have hv₂_pm : ∀ ε₀ ε₁ : ℤ, v₂ + ε₀ • v₀ + ε₁ • v₁ ∉ Submodule.span ℤ {v₀, v₁} :=
    fun ε₀ ε₁ hmem ↦ hv₂_not_S₂ (by
      simpa [add_sub_cancel_right] using Submodule.sub_mem _ (Submodule.sub_mem _ hmem
        (Submodule.smul_mem _ ε₁ (Submodule.subset_span
          (Set.mem_insert_of_mem v₀ (Set.mem_singleton v₁)))))
        (Submodule.smul_mem _ ε₀ (Submodule.subset_span (Set.mem_insert v₀ {v₁}))))
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  have hv₁_pos : 0 < ‖v₁‖ :=
    lt_of_lt_of_le hv₀_pos ((sq_le_sq₀ hv₀_pos.le (norm_nonneg v₁)).mp h01_sq)
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd] at hc
  have hc2 : c 2 = 0 := by
    by_contra h2; let r₀ : ℝ := -c 0 / c 2; let r₁ : ℝ := -c 1 / c 2
    let q₀ : ℤ := round r₀; let q₁ : ℤ := round r₁
    let w : EuclideanSpace ℝ (Fin 3) := v₂ - q₀ • v₀ - q₁ • v₁
    have hscale : c 2 • v₂ = (-c 0) • v₀ + (-c 1) • v₁ := by
      rw [neg_smul, neg_smul, ← neg_add]; exact eq_neg_of_add_eq_zero_left (by
        calc c 2 • v₂ + (c 0 • v₀ + c 1 • v₁) = c 0 • v₀ + c 1 • v₁ + c 2 • v₂ := by module
        _ = 0 := hc)
    have hw_eq : w = (r₀ - (q₀ : ℝ)) • v₀ + (r₁ - (q₁ : ℝ)) • v₁ := by
      have hv₂_eq : v₂ = r₀ • v₀ + r₁ • v₁ := by
        calc v₂ = (c 2)⁻¹ • (c 2 • v₂) := by rw [inv_smul_smul₀ h2]
          _ = r₀ • v₀ + r₁ • v₁ := by
            rw [hscale]; simp only [r₀, r₁, smul_add, smul_smul, div_eq_inv_mul, mul_comm]
      dsimp [w]; rw [hv₂_eq, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]; module
    have hw_ge : ‖v₂‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (hv₂_min w (L.sub_mem (L.sub_mem hv₂L (L.smul_mem q₀ hv₀L)) (L.smul_mem q₁ hv₁L)) (by
        have h := hv₂_pm (-q₀) (-q₁); simp only [neg_zsmul] at h
        simpa [w, sub_eq_add_neg] using h)) 2
    have hδ₀ : (r₀ - (q₀ : ℝ)) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; have := abs_sub_round r₀; nlinarith [abs_nonneg (r₀ - (q₀ : ℝ))]
    have hδ₁ : (r₁ - (q₁ : ℝ)) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; have := abs_sub_round r₁; nlinarith [abs_nonneg (r₁ - (q₁ : ℝ))]
    have hcross : |2 * (r₀ - (q₀ : ℝ)) * (r₁ - (q₁ : ℝ)) * ⟪v₀, v₁⟫| ≤ 1 / 4 * ‖v₀‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
      have h01 : |r₀ - (q₀ : ℝ)| * |r₁ - (q₁ : ℝ)| ≤ 1 / 4 := by
        have ha0 := abs_sub_round r₀; have ha1 := abs_sub_round r₁
        nlinarith [abs_nonneg (r₀ - (q₀ : ℝ)), abs_nonneg (r₁ - (q₁ : ℝ))]
      calc 2 * |r₀ - (q₀ : ℝ)| * |r₁ - (q₁ : ℝ)| * |⟪v₀, v₁⟫|
          = 2 * (|r₀ - (q₀ : ℝ)| * |r₁ - (q₁ : ℝ)|) * |⟪v₀, v₁⟫| := by ring
        _ ≤ 2 * (1 / 4) * (‖v₀‖ ^ 2 / 2) := by gcongr
        _ = 1 / 4 * ‖v₀‖ ^ 2 := by ring
    have hw_le : ‖w‖ ^ 2 ≤ (3 / 4) * ‖v₁‖ ^ 2 := by
      rw [hw_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      have ht0 : (r₀ - (q₀ : ℝ)) ^ 2 * ‖v₀‖ ^ 2 ≤ (1 / 4) * ‖v₁‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hδ₀ (sq_nonneg ‖v₀‖)).trans
          (mul_le_mul_of_nonneg_left h01_sq (by norm_num))
      have ht1 : (r₁ - (q₁ : ℝ)) ^ 2 * ‖v₁‖ ^ 2 ≤ (1 / 4) * ‖v₁‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hδ₁ (sq_nonneg ‖v₁‖)
      linarith [(abs_le.mp hcross).2]
    linarith [pow_pos hv₁_pos 2]
  have hc1 : c 1 = 0 := by
    by_contra h1; rw [hc2, zero_smul, add_zero] at hc
    let r₀ : ℝ := -c 0 / c 1; let q₀ : ℤ := round r₀
    let w : EuclideanSpace ℝ (Fin 3) := v₁ - q₀ • v₀
    have hw_eq : w = (r₀ - (q₀ : ℝ)) • v₀ := by
      have hscale : c 1 • v₁ = (-c 0) • v₀ := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hc)
      have hv₁_eq : v₁ = r₀ • v₀ := by
        calc v₁ = (c 1)⁻¹ • (c 1 • v₁) := by rw [inv_smul_smul₀ h1]
          _ = r₀ • v₀ := by rw [hscale]; simp only [r₀, smul_smul, div_eq_inv_mul, mul_comm]
      dsimp [w]; rw [hv₁_eq, ← Int.cast_smul_eq_zsmul ℝ]; module
    have hw_ge : ‖v₁‖ ≤ ‖w‖ := hv₁_min w (L.sub_mem hv₁L (L.smul_mem q₀ hv₀L)) (by
      have h := hv₁_pm (-q₀); simp only [neg_zsmul] at h; simpa [w, sub_eq_add_neg] using h)
    have hw_le : ‖w‖ ≤ (1 / 2) * ‖v₀‖ := by
      rw [hw_eq, norm_smul]; exact mul_le_mul_of_nonneg_right (abs_sub_round r₀) (norm_nonneg v₀)
    have hv₀_le_v₁ : ‖v₀‖ ≤ ‖v₁‖ := (sq_le_sq₀ hv₀_pos.le (norm_nonneg v₁)).mp h01_sq; linarith
  have hc0 : c 0 = 0 := by
    rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right hv₀_ne
  intro i; fin_cases i <;> assumption

private lemma threeDim_reduced_mem_span_pair
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology L] [IsZLattice ℝ L]
    {v₁ v₂ x' : EuclideanSpace ℝ (Fin 3)} {r₀ r₁ r₂ : ℝ}
    (hv₁L : v₁ ∈ L) (hv₂_not_S₂ : v₂ ∉ Submodule.span ℤ {minVector L, v₁})
    (hv₂_min : ∀ w ∈ L, w ∉ Submodule.span ℤ {minVector L, v₁} → ‖v₂‖ ≤ ‖w‖)
    (h01_sq : ‖minVector L‖ ^ 2 ≤ ‖v₁‖ ^ 2) (h12_sq : ‖v₁‖ ^ 2 ≤ ‖v₂‖ ^ 2)
    (hd_abs : |⟪minVector L, v₁⟫| ≤ ‖minVector L‖ ^ 2 / 2)
    (hf_abs : |⟪v₁, v₂⟫| ≤ ‖v₁‖ ^ 2 / 2)
    (hx'L : x' ∈ L) (hx'_eq : x' = r₀ • minVector L + r₁ • v₁ + r₂ • v₂)
    (hr₀ : |r₀| ≤ 1 / 2) (hr₁ : |r₁| ≤ 1 / 2) (hr₂ : |r₂| ≤ 1 / 2) :
    x' ∈ Submodule.span ℤ {minVector L, v₁} := by
  let v₀ := minVector L; have hv₀L : v₀ ∈ L := minVector_mem L
  have ha_pos : 0 < ‖v₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr (minVector_ne_zero L)) 2
  by_contra hx'_not_S₂
  let ε₀ : ℝ := if 0 ≤ r₀ then 1 else -1; let ε₁ : ℝ := if 0 ≤ r₁ then 1 else -1
  let ε₂ : ℝ := if 0 ≤ r₂ then 1 else -1
  let s₀ : ℝ := |r₀|; let s₁ : ℝ := |r₁|; let s₂ : ℝ := |r₂|
  have hs₀ : 0 ≤ s₀ ∧ s₀ ≤ 1 / 2 := ⟨abs_nonneg _, hr₀⟩
  have hs₁ : 0 ≤ s₁ ∧ s₁ ≤ 1 / 2 := ⟨abs_nonneg _, hr₁⟩
  have hs₂ : 0 ≤ s₂ ∧ s₂ ≤ 1 / 2 := ⟨abs_nonneg _, hr₂⟩
  have hr_sign : ∀ r : ℝ, r = |r| * (if 0 ≤ r then 1 else -1) := fun r ↦ by
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  let u₀ : EuclideanSpace ℝ (Fin 3) := ε₀ • v₀; let u₁ : EuclideanSpace ℝ (Fin 3) := ε₁ • v₁
  let u₂ : EuclideanSpace ℝ (Fin 3) := ε₂ • v₂
  have hx'_u : x' = s₀ • u₀ + s₁ • u₁ + s₂ • u₂ := by
    rw [hx'_eq, hr_sign r₀, hr_sign r₁, hr_sign r₂]; simp [v₀, u₀, u₁, u₂, s₀, s₁, s₂, ε₀, ε₁, ε₂]
  have heps_abs : ∀ r : ℝ, |if (0 : ℝ) ≤ r then (1 : ℝ) else -1| = 1 := fun r ↦ by
    split_ifs <;> norm_num
  have h0_abs : |ε₀| = 1 := heps_abs r₀; have h1_abs : |ε₁| = 1 := heps_abs r₁
  have h2_abs : |ε₂| = 1 := heps_abs r₂; have hu₀_norm : ‖u₀‖ ^ 2 = ‖v₀‖ ^ 2 := by
    dsimp [u₀]; rw [norm_smul, Real.norm_eq_abs, h0_abs, one_mul]
  have hu₁_norm : ‖u₁‖ ^ 2 = ‖v₁‖ ^ 2 := by
    dsimp [u₁]; rw [norm_smul, Real.norm_eq_abs, h1_abs, one_mul]
  have hu₂_norm : ‖u₂‖ ^ 2 = ‖v₂‖ ^ 2 := by
    dsimp [u₂]; rw [norm_smul, Real.norm_eq_abs, h2_abs, one_mul]
  have hu₁₂_in : ⟪u₁, u₂⟫ ≤ ‖v₁‖ ^ 2 / 2 := by
    dsimp [u₁, u₂]; rw [real_inner_smul_left, real_inner_smul_right]
    have hmul : |ε₁ * ε₂ * ⟪v₁, v₂⟫| ≤ ‖v₁‖ ^ 2 / 2 := by
      rw [abs_mul, abs_mul, h1_abs, h2_abs, one_mul, one_mul]; exact hf_abs
    linarith [(abs_le.mp hmul).2]
  have h12_exp : ‖s₁ • u₁ + s₂ • u₂‖ ^ 2 =
      s₁ ^ 2 * ‖v₁‖ ^ 2 + 2 * s₁ * s₂ * ⟪u₁, u₂⟫ + s₂ ^ 2 * ‖v₂‖ ^ 2 := by
    have h1 : ‖s₁ • u₁‖ ^ 2 = s₁ ^ 2 * ‖v₁‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu₁_norm]
    have h2 : ‖s₂ • u₂‖ ^ 2 = s₂ ^ 2 * ‖v₂‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu₂_norm]
    rw [norm_add_sq_real, h1, h2, real_inner_smul_left, real_inner_smul_right]; ring
  have hs₁_sq : s₁ ^ 2 ≤ 1 / 4 := by nlinarith [hs₁.1, hs₁.2]
  have hs₂_sq : s₂ ^ 2 ≤ 1 / 4 := by nlinarith [hs₂.1, hs₂.2]
  have hs₁₂ : s₁ * s₂ ≤ 1 / 4 := by nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
  have ht1 : s₁ ^ 2 * ‖v₁‖ ^ 2 ≤ (1 / 4) * ‖v₂‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hs₁_sq (sq_nonneg ‖v₁‖)).trans
      (mul_le_mul_of_nonneg_left h12_sq (by norm_num))
  have ht2 : 2 * s₁ * s₂ * ⟪u₁, u₂⟫ ≤ (1 / 4) * ‖v₂‖ ^ 2 := by
    calc 2 * s₁ * s₂ * ⟪u₁, u₂⟫ ≤ 2 * s₁ * s₂ * (‖v₁‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hu₁₂_in (by positivity)
      _ = (s₁ * s₂) * ‖v₁‖ ^ 2 := by ring
      _ ≤ (1 / 4) * ‖v₂‖ ^ 2 := (mul_le_mul_of_nonneg_right hs₁₂ (sq_nonneg ‖v₁‖)).trans
            (mul_le_mul_of_nonneg_left h12_sq (by norm_num))
  have ht3 : s₂ ^ 2 * ‖v₂‖ ^ 2 ≤ (1 / 4) * ‖v₂‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hs₂_sq (sq_nonneg ‖v₂‖)
  have h12_bound : ‖s₁ • u₁ + s₂ • u₂‖ ^ 2 ≤ (3 / 4) * ‖v₂‖ ^ 2 := by linarith
  have hshift := threeDim_shift_identity u₀ u₁ u₂ s₀ s₁ s₂; rw [← hx'_u, hu₀_norm] at hshift
  let z₀ : ℤ := if ε₀ = 1 then 1 else -1; let z₁ : ℤ := if ε₁ = 1 then 1 else -1
  have hεR : ∀ r : ℝ,
      ((if (if 0 ≤ r then (1 : ℝ) else -1) = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) =
        if 0 ≤ r then 1 else -1 := fun r ↦ by by_cases h : 0 ≤ r <;> simp [h]; norm_num
  have hz₀R : (z₀ : ℝ) = ε₀ := hεR r₀; have hz₁R : (z₁ : ℝ) = ε₁ := hεR r₁
  have hy_sub_eq : (s₀ - 1) • u₀ + s₁ • u₁ + s₂ • u₂ = x' - z₀ • v₀ := by
    rw [show x' - z₀ • v₀ = x' - u₀ by dsimp [u₀]; rw [← Int.cast_smul_eq_zsmul ℝ, hz₀R], hx'_u]
    module
  rw [hy_sub_eq] at hshift
  have hy_sub_not_S₂ : x' - z₀ • v₀ ∉ Submodule.span ℤ {v₀, v₁} := fun hmem ↦ hx'_not_S₂ (by
    simpa using Submodule.add_mem _ hmem
      (Submodule.smul_mem _ z₀ (Submodule.subset_span (Set.mem_insert v₀ {v₁}))))
  have hge1 : ‖v₂‖ ^ 2 ≤ ‖x'‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hv₂_min x' hx'L hx'_not_S₂) 2
  have hge2 : ‖v₂‖ ^ 2 ≤ ‖x' - z₀ • v₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hv₂_min _ (L.sub_mem hx'L (L.smul_mem z₀ hv₀L))
      hy_sub_not_S₂) 2
  have hlhs_ge : ‖v₂‖ ^ 2 ≤ (1 - s₀) * ‖x'‖ ^ 2 + s₀ * ‖x' - z₀ • v₀‖ ^ 2 := by
    have : ‖v₂‖ ^ 2 = (1 - s₀) * ‖v₂‖ ^ 2 + s₀ * ‖v₂‖ ^ 2 := by ring
    linarith [mul_le_mul_of_nonneg_left hge1 (by linarith : 0 ≤ 1 - s₀),
      mul_le_mul_of_nonneg_left hge2 hs₀.1]
  have h02_sq : ‖v₀‖ ^ 2 ≤ ‖v₂‖ ^ 2 := h01_sq.trans h12_sq
  have hs₀_prod : s₀ * (1 - s₀) ≤ 1 / 4 := by
    have hsq : 0 ≤ (s₀ - 1 / 2) ^ 2 := sq_nonneg _
    linarith only [hsq, show (s₀ - 1 / 2) ^ 2 = 1 / 4 - s₀ * (1 - s₀) by ring]
  have h0_le : s₀ * (1 - s₀) * ‖v₀‖ ^ 2 ≤ (1 / 4) * ‖v₂‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hs₀_prod (sq_nonneg ‖v₀‖)).trans
      (mul_le_mul_of_nonneg_left h02_sq (by norm_num))
  clear_value s₀ s₁ s₂ ε₀ ε₁ ε₂
  have heq_corner : s₀ * (1 - s₀) * ‖v₀‖ ^ 2 + ‖s₁ • u₁ + s₂ • u₂‖ ^ 2 = ‖v₂‖ ^ 2 :=
    le_antisymm ((add_le_add h0_le h12_bound).trans_eq (by
      generalize ‖v₂‖ ^ 2 = x; ring)) (hshift ▸ hlhs_ge)
  have hs₀_prod_eq : s₀ * (1 - s₀) = 1 / 4 := le_antisymm hs₀_prod (by
    by_contra hlt; push Not at hlt
    have h1 : s₀ * (1 - s₀) * ‖v₀‖ ^ 2 < (1 / 4) * ‖v₂‖ ^ 2 :=
      (mul_lt_mul_of_pos_right hlt ha_pos).trans_le
        (mul_le_mul_of_nonneg_left h02_sq (by norm_num))
    exact ((add_lt_add_of_lt_of_le h1 h12_bound).trans_eq (by
      generalize ‖v₂‖ ^ 2 = x; ring)).ne heq_corner)
  have hs₀_half : s₀ = 1 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linear_combination -hs₀_prod_eq))
  have h12_eq : ‖s₁ • u₁ + s₂ • u₂‖ ^ 2 = (3 / 4) * ‖v₂‖ ^ 2 := le_antisymm h12_bound (by
    by_contra hlt; push Not at hlt
    exact ((add_lt_add_of_le_of_lt h0_le hlt).trans_eq (by
      generalize ‖v₂‖ ^ 2 = x; ring)).ne heq_corner)
  have h12_pos : 0 < ‖v₂‖ ^ 2 := lt_of_lt_of_le ha_pos h02_sq
  have hs₁_sq_eq : s₁ ^ 2 = 1 / 4 := mul_right_cancel₀ h12_pos.ne' (by
    have h13 : s₁ ^ 2 * ‖v₁‖ ^ 2 ≤ s₁ ^ 2 * ‖v₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h12_sq (sq_nonneg s₁)
    have hle : s₁ ^ 2 * ‖v₁‖ ^ 2 + 2 * s₁ * s₂ * ⟪u₁, u₂⟫ + s₂ ^ 2 * ‖v₂‖ ^ 2 ≤
        s₁ ^ 2 * ‖v₂‖ ^ 2 + (1 / 4) * ‖v₂‖ ^ 2 + (1 / 4) * ‖v₂‖ ^ 2 :=
      add_le_add (add_le_add h13 ht2) ht3
    have hle2 : s₁ ^ 2 * ‖v₂‖ ^ 2 ≤ (1 / 4) * ‖v₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hs₁_sq h12_pos.le
    linarith only [h12_exp, h12_eq, hle, hle2])
  have hs₂_sq_eq : s₂ ^ 2 = 1 / 4 := mul_right_cancel₀ h12_pos.ne' (by
    have hle : s₁ ^ 2 * ‖v₁‖ ^ 2 + 2 * s₁ * s₂ * ⟪u₁, u₂⟫ + s₂ ^ 2 * ‖v₂‖ ^ 2 ≤
        (1 / 4) * ‖v₂‖ ^ 2 + (1 / 4) * ‖v₂‖ ^ 2 + s₂ ^ 2 * ‖v₂‖ ^ 2 :=
      add_le_add (add_le_add ht1 ht2) le_rfl
    have hle2 : s₂ ^ 2 * ‖v₂‖ ^ 2 ≤ (1 / 4) * ‖v₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hs₂_sq h12_pos.le
    linarith only [h12_exp, h12_eq, hle, hle2])
  have hs₁_half : s₁ = 1 / 2 := (sq_eq_sq₀ hs₁.1 (by norm_num)).mp (by norm_num; exact hs₁_sq_eq)
  have hs₂_half : s₂ = 1 / 2 := (sq_eq_sq₀ hs₂.1 (by norm_num)).mp (by norm_num; exact hs₂_sq_eq)
  have hu₀_eq_z : u₀ = z₀ • v₀ := by dsimp [u₀]; rw [← Int.cast_smul_eq_zsmul ℝ, hz₀R]
  have hu₁_eq_z : u₁ = z₁ • v₁ := by dsimp [u₁]; rw [← Int.cast_smul_eq_zsmul ℝ, hz₁R]
  have hu₀L : u₀ ∈ L := hu₀_eq_z ▸ L.smul_mem z₀ hv₀L
  have hu₁L : u₁ ∈ L := hu₁_eq_z ▸ L.smul_mem z₁ hv₁L
  have hv₀_u : v₀ = z₀ • u₀ := by
    rw [hu₀_eq_z, smul_smul, show z₀ * z₀ = 1 by dsimp [z₀]; split_ifs <;> decide, one_smul]
  have hv₁_u : v₁ = z₁ • u₁ := by
    rw [hu₁_eq_z, smul_smul, show z₁ * z₁ = 1 by dsimp [z₁]; split_ifs <;> decide, one_smul]
  have hspan_eq : Submodule.span ℤ {u₀, u₁} = Submodule.span ℤ {v₀, v₁} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ (rfl | rfl)
      · rw [hu₀_eq_z]
        exact Submodule.smul_mem _ z₀ (Submodule.subset_span (Set.mem_insert v₀ {v₁}))
      · rw [hu₁_eq_z]; exact Submodule.smul_mem _ z₁
          (Submodule.subset_span (Set.mem_insert_of_mem v₀ (Set.mem_singleton v₁)))
    · rintro _ (rfl | rfl)
      · rw [hv₀_u]; exact Submodule.smul_mem _ z₀ (Submodule.subset_span (Set.mem_insert u₀ {u₁}))
      · rw [hv₁_u]; exact Submodule.smul_mem _ z₁
          (Submodule.subset_span (Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁)))
  have hspan_u : ∀ w ∈ L, w ∉ Submodule.span ℤ {u₀, u₁} → ‖u₂‖ ^ 2 ≤ ‖w‖ ^ 2 := fun w hwL hw ↦ by
    rw [hu₂_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hv₂_min w hwL (hspan_eq ▸ hw)) 2
  have hmin_u₀ : ∀ w ∈ L, w ≠ 0 → ‖u₀‖ ^ 2 ≤ ‖w‖ ^ 2 := fun w hwL hw0 ↦ by
    rw [hu₀_norm, norm_minVector L]
    exact pow_le_pow_left₀ (minNorm_nonneg L) (minNorm_le_norm hwL hw0) 2
  have hu₀₁_in : ⟪u₀, u₁⟫ ≤ ‖u₀‖ ^ 2 / 2 := by
    rw [hu₀_norm]; dsimp [u₀, u₁]; rw [real_inner_smul_left, real_inner_smul_right]
    have hmul : |ε₀ * ε₁ * ⟪v₀, v₁⟫| ≤ ‖v₀‖ ^ 2 / 2 := by
      change |ε₀ * ε₁ * ⟪minVector L, v₁⟫| ≤ ‖minVector L‖ ^ 2 / 2
      rw [abs_mul, abs_mul, h0_abs, h1_abs, one_mul, one_mul]; exact hd_abs
    linarith [(abs_le.mp hmul).2]
  have hu₂_not_u : u₂ ∉ Submodule.span ℤ {u₀, u₁} := fun hmem ↦ hv₂_not_S₂ (by
    let z₂ : ℤ := if ε₂ = 1 then 1 else -1
    have hε₂_cases : ε₂ = 1 ∨ ε₂ = -1 := (abs_eq zero_le_one).mp h2_abs
    have hz₂R : (z₂ : ℝ) = ε₂ := by
      rcases hε₂_cases with h | h
      · simp [z₂, h]
      · have hne : ε₂ ≠ 1 := by linarith
        simp [z₂, ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hne), h]
    have hε₂_sq : ε₂ * ε₂ = 1 := by rcases hε₂_cases with h | h <;> rw [h] <;> norm_num
    have hv₂_u : v₂ = z₂ • u₂ := by
      dsimp [u₂]; rw [← Int.cast_smul_eq_zsmul ℝ, hz₂R, smul_smul, hε₂_sq, one_smul]
    rw [hv₂_u]; exact Submodule.smul_mem _ z₂ (hspan_eq ▸ hmem))
  exact threeDim_half_corner_contradiction hu₀L hu₁L hu₂_not_u hspan_u hmin_u₀
    (hu₀_norm ▸ ha_pos) (hu₀_norm ▸ hu₁_norm ▸ h01_sq)
    (hu₁_norm ▸ hu₂_norm ▸ h12_sq) hu₀₁_in hx'L (hspan_eq.symm ▸ hx'_not_S₂)
    (by rw [hx'_u, hs₀_half, hs₁_half, hs₂_half])

private lemma threeDim_reduced_span_eq
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology L] [IsZLattice ℝ L]
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (hv₁L : v₁ ∈ L) (hv₁_not_S₁ : v₁ ∉ Submodule.span ℤ {minVector L})
    (hv₁_min : ∀ w ∈ L, w ∉ Submodule.span ℤ {minVector L} → ‖v₁‖ ≤ ‖w‖)
    (hv₂L : v₂ ∈ L) (hv₂_not_S₂ : v₂ ∉ Submodule.span ℤ {minVector L, v₁})
    (hv₂_min : ∀ w ∈ L, w ∉ Submodule.span ℤ {minVector L, v₁} → ‖v₂‖ ≤ ‖w‖)
    (h01_sq : ‖minVector L‖ ^ 2 ≤ ‖v₁‖ ^ 2) (h12_sq : ‖v₁‖ ^ 2 ≤ ‖v₂‖ ^ 2)
    (hd_abs : |⟪minVector L, v₁⟫| ≤ ‖minVector L‖ ^ 2 / 2)
    (hf_abs : |⟪v₁, v₂⟫| ≤ ‖v₁‖ ^ 2 / 2)
    (hli : LinearIndependent ℝ ![minVector L, v₁, v₂]) :
    Submodule.span ℤ (Set.range ![minVector L, v₁, v₂]) = L := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) := nontrivial_euclideanSpace_of_pos (by decide)
  let v₀ := minVector L
  have hv₀L : v₀ ∈ L := minVector_mem L; have hv₀_ne : v₀ ≠ 0 := minVector_ne_zero L
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hv₁_not_S₁ (h0 ▸ Submodule.zero_mem _)
  obtain ⟨bℝ, hbℝ⟩ : ∃ bℝ : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      (bℝ : Fin 3 → EuclideanSpace ℝ (Fin 3)) = ![v₀, v₁, v₂] :=
    ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp),
      coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp)⟩
  have hb0 : bℝ 0 = v₀ := congrFun hbℝ 0; have hb1 : bℝ 1 = v₁ := congrFun hbℝ 1
  have hb2 : bℝ 2 = v₂ := congrFun hbℝ 2
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ by
    fin_cases i <;> simp [minVector_mem L, hv₁L, hv₂L]) fun x hxL ↦ ?_
  let α : Fin 3 → ℝ := fun i ↦ bℝ.repr x i; let q : Fin 3 → ℤ := fun i ↦ round (α i)
  let x' : EuclideanSpace ℝ (Fin 3) := x - (q 0 • v₀ + q 1 • v₁ + q 2 • v₂)
  have hx'L : x' ∈ L := L.sub_mem hxL
    (L.add_mem (L.add_mem (L.smul_mem _ hv₀L) (L.smul_mem _ hv₁L)) (L.smul_mem _ hv₂L))
  let r₀ : ℝ := α 0 - (q 0 : ℝ); let r₁ : ℝ := α 1 - (q 1 : ℝ); let r₂ : ℝ := α 2 - (q 2 : ℝ)
  have hx'_eq : x' = r₀ • v₀ + r₁ • v₁ + r₂ • v₂ := by
    have hsum := bℝ.sum_repr x; rw [Fin.sum_univ_three, hb0, hb1, hb2] at hsum
    dsimp [x', r₀, r₁, r₂, α]
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
    conv_lhs => rw [← hsum]
    module
  have hr₀ : |r₀| ≤ 1 / 2 := abs_sub_round (α 0)
  have hr₁ : |r₁| ≤ 1 / 2 := abs_sub_round (α 1); have hr₂ : |r₂| ≤ 1 / 2 := abs_sub_round (α 2)
  have hx'_in_S₂ : x' ∈ Submodule.span ℤ {v₀, v₁} :=
    threeDim_reduced_mem_span_pair L hv₁L hv₂_not_S₂ hv₂_min h01_sq h12_sq hd_abs hf_abs
      hx'L hx'_eq hr₀ hr₁ hr₂
  have hcoeff_eq : ∀ a₀ a₁ a₂ : ℤ,
      (a₀ : ℝ) • v₀ + (a₁ : ℝ) • v₁ + (a₂ : ℝ) • v₂ = r₀ • v₀ + r₁ • v₁ + r₂ • v₂ →
      r₀ = a₀ ∧ r₁ = a₁ ∧ r₂ = a₂ := fun a₀ a₁ a₂ heq ↦ by
    have hcomb : ((a₀ : ℝ) - r₀) • v₀ + ((a₁ : ℝ) - r₁) • v₁ + ((a₂ : ℝ) - r₂) • v₂ = 0 := by
      rw [← sub_eq_zero.mpr heq]; module
    have hli' := Fintype.linearIndependent_iff.mp hli
      ![(a₀ : ℝ) - r₀, (a₁ : ℝ) - r₁, (a₂ : ℝ) - r₂] (by simpa [Fin.sum_univ_three] using hcomb)
    have hc0 := hli' 0; have hc1 := hli' 1; have hc2 := hli' 2
    simp at hc0 hc1 hc2; exact ⟨by linarith, by linarith, by linarith⟩
  have hr₂_zero : r₂ = 0 := by
    obtain ⟨a₀, a₁, ha₀₁⟩ := Submodule.mem_span_pair.mp hx'_in_S₂
    simpa using (hcoeff_eq a₀ a₁ 0 (by
      simp only [Int.cast_zero, zero_smul, add_zero, Int.cast_smul_eq_zsmul ℝ, ha₀₁, hx'_eq])).2.2
  have hx'_in_S₁ : x' ∈ Submodule.span ℤ {v₀} := by
    by_contra hx'_not_S₁
    have hsq_ge : ‖v₁‖ ^ 2 ≤ ‖x'‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hv₁_min x' hx'L hx'_not_S₁) 2
    have hsq : ‖x'‖ ^ 2 ≤ (3 / 4) * ‖v₁‖ ^ 2 := by
      rw [show x' = r₀ • v₀ + r₁ • v₁ by rw [hx'_eq, hr₂_zero, zero_smul, add_zero],
        norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      have h0 : r₀ ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg r₀]
      have h1 : r₁ ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg r₁]
      have hcross : |2 * r₀ * r₁ * ⟪v₀, v₁⟫| ≤ 1 / 4 * ‖v₀‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
        have hr01 : |r₀| * |r₁| ≤ 1 / 4 := by nlinarith [abs_nonneg r₀, abs_nonneg r₁]
        calc 2 * |r₀| * |r₁| * |⟪v₀, v₁⟫| = 2 * (|r₀| * |r₁|) * |⟪v₀, v₁⟫| := by ring
          _ ≤ 2 * (1 / 4) * (‖v₀‖ ^ 2 / 2) := by gcongr
          _ = 1 / 4 * ‖v₀‖ ^ 2 := by ring
      have ht0 : r₀ ^ 2 * ‖v₀‖ ^ 2 ≤ (1 / 4) * ‖v₁‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right h0 (sq_nonneg ‖v₀‖)).trans
          (mul_le_mul_of_nonneg_left h01_sq (by norm_num))
      have ht1 : r₁ ^ 2 * ‖v₁‖ ^ 2 ≤ (1 / 4) * ‖v₁‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v₁‖)
      linarith [(abs_le.mp hcross).2]
    linarith [pow_pos (norm_pos_iff.mpr hv₁_ne) 2]
  have hr₁_zero : r₁ = 0 := by
    obtain ⟨a₀, ha₀⟩ := Submodule.mem_span_singleton.mp hx'_in_S₁
    simpa using (hcoeff_eq a₀ 0 0 (by
      simp only [Int.cast_zero, zero_smul, add_zero, Int.cast_smul_eq_zsmul ℝ, ha₀, hx'_eq])).2.1
  have hr₀_zero : r₀ = 0 := by
    by_contra hr₀_ne; have hx'_0 : x' = r₀ • v₀ := by simp [hx'_eq, hr₁_zero, hr₂_zero]
    have hmin_le : ‖v₀‖ ≤ ‖x'‖ :=
      norm_minVector L ▸ minNorm_le_norm hx'L (by rw [hx'_0]; exact smul_ne_zero hr₀_ne hv₀_ne)
    have hx'_lt : ‖x'‖ ≤ (1 / 2) * ‖v₀‖ := by
      rw [hx'_0, norm_smul]; exact mul_le_mul_of_nonneg_right hr₀ (norm_nonneg v₀)
    linarith [norm_pos_iff.mpr hv₀_ne]
  rw [sub_eq_zero.mp (show x' = 0 by simp [hx'_eq, hr₀_zero, hr₁_zero, hr₂_zero])]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-- **Seeber's inequality in dimension $3$ ($\gamma_3^3 = 2$)**: every discrete full-rank
$\mathbb{Z}$-lattice $L \le \mathbb{R}^3$ satisfies
$\mathrm{minNorm}(L)^6 \le 2\,\mathrm{covolume}(L)^2$. -/
theorem hermite_bound_three
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology L] [IsZLattice ℝ L] :
    minNorm L ^ 6 ≤ 2 * covolume L ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) := nontrivial_euclideanSpace_of_pos (by decide)
  let v₀ : EuclideanSpace ℝ (Fin 3) := minVector L
  have hv₀L : v₀ ∈ L := minVector_mem L; have hv₀_ne : v₀ ≠ 0 := minVector_ne_zero L
  have hS₁_ex : ∃ x ∈ L, x ∉ Submodule.span ℤ {v₀} := by
    by_contra h; push Not at h
    have hle : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin 3))) ≤
        Submodule.span ℝ ({v₀} : Set (EuclideanSpace ℝ (Fin 3))) :=
      Submodule.span_le.mpr fun x hxL ↦ Submodule.span_le_restrictScalars ℤ ℝ _ (h x hxL)
    rw [IsZLattice.span_top (K := ℝ) (L := L), top_le_iff] at hle
    have hfin := congrArg (fun V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) ↦ Module.finrank ℝ V) hle
    rw [finrank_top, finrank_euclideanSpace_fin] at hfin
    have hle1 : finrank ℝ (Submodule.span ℝ ({v₀} : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 1 :=
      (finrank_span_le_card (R := ℝ) ({v₀} : Set (EuclideanSpace ℝ (Fin 3)))).trans (by simp)
    omega
  obtain ⟨v₁, hv₁L, hv₁_not_S₁, hv₁_min⟩ := exists_min_norm_outside L (Submodule.span ℤ {v₀}) hS₁_ex
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hv₁_not_S₁ (h0 ▸ Submodule.zero_mem _)
  have hS₂_ex : ∃ x ∈ L, x ∉ Submodule.span ℤ {v₀, v₁} := by
    by_contra h; push Not at h
    have hle : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin 3))) ≤
        Submodule.span ℝ ({v₀, v₁} : Set (EuclideanSpace ℝ (Fin 3))) :=
      Submodule.span_le.mpr fun x hxL ↦ Submodule.span_le_restrictScalars ℤ ℝ _ (h x hxL)
    rw [IsZLattice.span_top (K := ℝ) (L := L), top_le_iff] at hle
    have hfin := congrArg (fun V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) ↦ Module.finrank ℝ V) hle
    rw [finrank_top, finrank_euclideanSpace_fin] at hfin
    have hle2 := (finrank_span_le_card (R := ℝ) ({v₀, v₁} : Set (EuclideanSpace ℝ (Fin 3)))).trans
      (by simpa using (Finset.card_insert_le v₀ {v₁})); omega
  obtain ⟨v₂, hv₂L, hv₂_not_S₂, hv₂_min⟩ :=
    exists_min_norm_outside L (Submodule.span ℤ {v₀, v₁}) hS₂_ex
  have h01_sq : ‖v₀‖ ^ 2 ≤ ‖v₁‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_minVector L ▸ minNorm_le_norm hv₁L hv₁_ne) 2
  have h12_sq : ‖v₁‖ ^ 2 ≤ ‖v₂‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
    (hv₁_min v₂ hv₂L fun hmem ↦ hv₂_not_S₂ (Submodule.span_mono (by simp) hmem)) 2
  have hv₁_pm_not_S₁ : ∀ ε : ℤ, v₁ + ε • v₀ ∉ Submodule.span ℤ {v₀} := fun ε hmem ↦ hv₁_not_S₁ (by
    simpa [add_sub_cancel_right] using Submodule.sub_mem _ hmem
      (Submodule.smul_mem _ ε (Submodule.subset_span (Set.mem_singleton v₀))))
  have hd_abs : |⟪v₀, v₁⟫| ≤ ‖v₀‖ ^ 2 / 2 :=
    inner_le_half_norm_sq_of_add_sub_ge
    (pow_le_pow_left₀ (norm_nonneg _) (hv₁_min _ (L.add_mem hv₁L hv₀L)
      (by simpa using hv₁_pm_not_S₁ 1)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hv₁_min _ (L.sub_mem hv₁L hv₀L)
      (by have h := hv₁_pm_not_S₁ (-1); rwa [neg_one_zsmul, ← sub_eq_add_neg] at h)) 2)
  have hv₂_pm_not_S₂ : ∀ ε₀ ε₁ : ℤ, v₂ + ε₀ • v₀ + ε₁ • v₁ ∉ Submodule.span ℤ {v₀, v₁} :=
    fun ε₀ ε₁ hmem ↦ hv₂_not_S₂ (by
      simpa [add_sub_cancel_right] using Submodule.sub_mem _ (Submodule.sub_mem _ hmem
        (Submodule.smul_mem _ ε₁ (Submodule.subset_span
          (Set.mem_insert_of_mem v₀ (Set.mem_singleton v₁)))))
        (Submodule.smul_mem _ ε₀ (Submodule.subset_span (Set.mem_insert v₀ {v₁}))))
  have he_abs : |⟪v₀, v₂⟫| ≤ ‖v₀‖ ^ 2 / 2 :=
    inner_le_half_norm_sq_of_add_sub_ge
    (pow_le_pow_left₀ (norm_nonneg _) (hv₂_min _ (L.add_mem hv₂L hv₀L)
      (by simpa using hv₂_pm_not_S₂ 1 0)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hv₂_min _ (L.sub_mem hv₂L hv₀L) (by
      have h := hv₂_pm_not_S₂ (-1) 0; simp only [zero_smul, add_zero, neg_one_zsmul] at h
      rwa [← sub_eq_add_neg] at h)) 2)
  have hf_abs : |⟪v₁, v₂⟫| ≤ ‖v₁‖ ^ 2 / 2 :=
    inner_le_half_norm_sq_of_add_sub_ge
    (pow_le_pow_left₀ (norm_nonneg _) (hv₂_min _ (L.add_mem hv₂L hv₁L)
      (by simpa using hv₂_pm_not_S₂ 0 1)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hv₂_min _ (L.sub_mem hv₂L hv₁L) (by
      have h := hv₂_pm_not_S₂ 0 (-1); simp only [zero_smul, add_zero, neg_one_zsmul] at h
      rwa [← sub_eq_add_neg] at h)) 2)
  have hsigns : ∀ ε₀ ε₁ : ℝ, ε₀ ^ 2 = 1 → ε₁ ^ 2 = 1 →
      -(‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) / 2 ≤ ε₀ * ε₁ * ⟪v₀, v₁⟫ + ε₀ * ⟪v₀, v₂⟫ + ε₁ * ⟪v₁, v₂⟫ := by
    intro ε₀ ε₁ hε₀ hε₁
    let z₀ : ℤ := if ε₀ = 1 then 1 else -1; let z₁ : ℤ := if ε₁ = 1 then 1 else -1
    have hz₀R : (z₀ : ℝ) = ε₀ := by
      rcases sq_eq_one_iff.mp hε₀ with h | h <;> simp [z₀, h]; norm_num
    have hz₁R : (z₁ : ℝ) = ε₁ := by
      rcases sq_eq_one_iff.mp hε₁ with h | h <;> simp [z₁, h]; norm_num
    have hge : ‖v₂‖ ^ 2 ≤ ‖v₂ + z₀ • v₀ + z₁ • v₁‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
      (hv₂_min _ (L.add_mem (L.add_mem hv₂L (L.smul_mem z₀ hv₀L)) (L.smul_mem z₁ hv₁L))
        (hv₂_pm_not_S₂ z₀ z₁)) 2
    rw [← Int.cast_smul_eq_zsmul ℝ z₀ v₀, ← Int.cast_smul_eq_zsmul ℝ z₁ v₁, hz₀R, hz₁R] at hge
    have hexp : ‖v₂ + ε₀ • v₀ + ε₁ • v₁‖ ^ 2 = ‖v₂‖ ^ 2 + ε₀ ^ 2 * ‖v₀‖ ^ 2 + ε₁ ^ 2 * ‖v₁‖ ^ 2 +
        2 * (ε₀ * ε₁ * ⟪v₀, v₁⟫ + ε₀ * ⟪v₀, v₂⟫ + ε₁ * ⟪v₁, v₂⟫) := by
      have h1 : v₂ + ε₀ • v₀ + ε₁ • v₁ = (v₂ + ε₀ • v₀) + ε₁ • v₁ := rfl
      rw [h1, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_add_left]
      simp only [real_inner_smul_right, real_inner_smul_left, real_inner_comm v₂ v₀,
        real_inner_comm v₂ v₁]; ring
    rw [hexp, hε₀, hε₁] at hge; linarith
  have hli := threeDim_reduced_linearIndependent hv₀L hv₀_ne hv₁L hv₁_not_S₁ hv₁_min
      hv₂L hv₂_not_S₂ hv₂_min h01_sq h12_sq hd_abs
  have hspanZ := threeDim_reduced_span_eq L hv₁L hv₁_not_S₁ hv₁_min hv₂L hv₂_not_S₂ hv₂_min
    h01_sq h12_sq hd_abs hf_abs hli
  have hmem3 : ∀ i : Fin 3, ![v₀, v₁, v₂] i ∈ L := fun i ↦ by
    fin_cases i <;> simp [hv₀L, hv₁L, hv₂L]
  let bL : Basis (Fin 3) ℤ L :=
    Basis.mk (v := fun i : Fin 3 ↦ ⟨![v₀, v₁, v₂] i, hmem3 i⟩)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' : ∑ i : Fin 3, (c i : ℝ) • ![v₀, v₁, v₂] i = 0 := by
        simpa [Int.cast_smul_eq_zsmul] using congrArg Subtype.val hc
      exact fun i ↦ Int.cast_eq_zero.mp
        (Fintype.linearIndependent_iff.mp hli (fun j ↦ (c j : ℝ)) hc' i))
    (by
      rintro ⟨x, hx⟩ hxtop
      have hex : ∃ c : Fin 3 → ℤ, ∑ i : Fin 3, c i • ![v₀, v₁, v₂] i = x := by
        have hx' : x ∈ Submodule.span ℤ (Set.range ![v₀, v₁, v₂]) := hspanZ.symm ▸ hx
        clear hxtop hx; induction hx' using Submodule.span_induction with
        | mem y hy => rcases hy with ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp⟩
        | zero => exact ⟨0, by simp⟩
        | add u v _ _ hu hv => rcases hu with ⟨cu, rfl⟩; rcases hv with ⟨cv, rfl⟩; exact
            ⟨cu + cv, by simp [add_smul, Finset.sum_add_distrib]⟩
        | smul a u _ hu => rcases hu with ⟨cu, rfl⟩; exact
            ⟨a • cu, by simp [Finset.smul_sum, smul_smul]⟩
      obtain ⟨c, hc⟩ := hex; rw [← (Subtype.ext (by simpa using hc) :
        ∑ i : Fin 3, c i • (⟨![v₀, v₁, v₂] i, hmem3 i⟩ : L) = ⟨x, hx⟩)]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hgram_det : (Matrix.gram ℝ fun i ↦ (bL i : EuclideanSpace ℝ (Fin 3))).det =
      ‖v₀‖ ^ 2 * ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 + 2 * ⟪v₀, v₁⟫ * ⟪v₀, v₂⟫ * ⟪v₁, v₂⟫ -
      ‖v₀‖ ^ 2 * ⟪v₁, v₂⟫ ^ 2 - ‖v₁‖ ^ 2 * ⟪v₀, v₂⟫ ^ 2 - ‖v₂‖ ^ 2 * ⟪v₀, v₁⟫ ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_three, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.gram_apply,
      bL, Fin.succAbove, real_inner_comm v₁ v₀, real_inner_comm v₂ v₀, real_inner_comm v₂ v₁]; ring
  have hdet_ge :=
    det_gram_three_ge_half_mul (sq_nonneg ‖v₀‖) h01_sq h12_sq hd_abs he_abs hf_abs hsigns
  rw [covolume_sq_eq_det_gram L bL, hgram_det]
  have hmin6 : minNorm L ^ 6 ≤ ‖v₀‖ ^ 2 * ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 := by
    rw [← norm_minVector L]; change ‖v₀‖ ^ 6 ≤ ‖v₀‖ ^ 2 * ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2
    have h04 : ‖v₀‖ ^ 4 ≤ ‖v₀‖ ^ 2 * ‖v₁‖ ^ 2 := by nlinarith
    have h06 : ‖v₀‖ ^ 6 ≤ ‖v₀‖ ^ 4 * ‖v₂‖ ^ 2 := by nlinarith [pow_nonneg (norm_nonneg v₀) 4]
    linarith [mul_le_mul_of_nonneg_right h04 (sq_nonneg ‖v₂‖)]
  linarith
end DimensionThree
/-! ### Mordell's Hyperplane-Section Inequality -/
section Mordell
private theorem exists_dual_primitive_split {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (m + 1)))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (x₁ : L) (K : Submodule ℤ L) (bK : Basis (Fin m) ℤ K) (bL : Basis (Fin (m + 1)) ℤ L),
      ⟪minVector (ZLattice.dual L), (x₁ : EuclideanSpace ℝ (Fin (m + 1)))⟫ = 1 ∧
      (∀ k : K, ⟪minVector (ZLattice.dual L), ((k : L) : EuclideanSpace ℝ (Fin (m + 1)))⟫ = 0) ∧
      (bL 0 : EuclideanSpace ℝ (Fin (m + 1))) = (x₁ : EuclideanSpace ℝ (Fin (m + 1))) ∧
      (∀ i : Fin m, (bL i.succ : EuclideanSpace ℝ (Fin (m + 1))) =
        ((bK i : L) : EuclideanSpace ℝ (Fin (m + 1)))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) := nontrivial_euclideanSpace_of_pos (by omega)
  let L_dual := ZLattice.dual L; let w : EuclideanSpace ℝ (Fin (m + 1)) := minVector L_dual
  have hw_mem : w ∈ L_dual := minVector_mem L_dual; have hw_ne : w ≠ 0 := minVector_ne_zero L_dual
  have hw_norm : ‖w‖ = minNorm L_dual := norm_minVector L_dual; let φ : L →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ (ZLattice.mem_dual.mp hw_mem (x : EuclideanSpace ℝ (Fin (m + 1))) x.2).choose
      map_add' := fun x y ↦ by
        have hx := (ZLattice.mem_dual.mp hw_mem (x : _) x.2).choose_spec
        have hy := (ZLattice.mem_dual.mp hw_mem (y : _) y.2).choose_spec
        have hxy := (ZLattice.mem_dual.mp hw_mem ((x + y : L) : _) (x + y).2).choose_spec
        apply Int.cast_injective (α := ℝ); push_cast
        rw [← hx, ← hy, ← hxy, Submodule.coe_add, inner_add_right]
      map_smul' := fun c x ↦ by
        have hx := (ZLattice.mem_dual.mp hw_mem (x : _) x.2).choose_spec
        have hcx := (ZLattice.mem_dual.mp hw_mem ((c • x : L) : _) (c • x).2).choose_spec
        apply Int.cast_injective (α := ℝ); simp only [RingHom.id_apply, smul_eq_mul, Int.cast_mul]
        rw [← hx, ← hcx, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ,
          real_inner_smul_right] }
  have hφ_spec : ∀ x : L, (φ x : ℝ) = ⟪w, (x : EuclideanSpace ℝ (Fin (m + 1)))⟫ := fun x ↦
    (ZLattice.mem_dual.mp hw_mem (x : _) x.2).choose_spec.symm
  have hφ_surj : ∃ x₁ : L, φ x₁ = 1 := by
    let I : Ideal ℤ := LinearMap.range φ; let d : ℤ := Submodule.IsPrincipal.generator I
    have hI_span : I = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hd_ne : d ≠ 0 := fun hd0 ↦ by
      have hI_bot : I = ⊥ := by rw [hI_span, hd0, Ideal.span_singleton_eq_bot]
      have hw_top : ∀ y ∈ Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ⟪w, y⟫ = 0 := fun y hy ↦ by
        induction hy using Submodule.span_induction with
        | mem z hz =>
          have hmem : φ ⟨z, hz⟩ ∈ I := ⟨⟨z, hz⟩, rfl⟩
          rw [hI_bot, Submodule.mem_bot] at hmem; rw [← hφ_spec ⟨z, hz⟩, hmem, Int.cast_zero]
        | zero => simp
        | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
        | smul a u _ hu => rw [real_inner_smul_right, hu, mul_zero]
      rw [IsZLattice.span_top (K := ℝ) (L := L)] at hw_top
      exact hw_ne (inner_self_eq_zero.mp (hw_top w trivial))
    have hd_abs_one : |d| = 1 := by
      by_contra hd1; have hd_ge_two : (2 : ℝ) ≤ |(d : ℝ)| := by
        have hnat : 2 ≤ d.natAbs := by
          have h0 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd_ne
          have h1 : d.natAbs ≠ 1 := fun h ↦ hd1 (by
            have habs : |d| = (d.natAbs : ℤ) := Int.abs_eq_natAbs d; omega)
          omega
        simpa [Int.cast_abs] using (show (2 : ℝ) ≤ (d.natAbs : ℝ) by exact_mod_cast hnat)
      let w' : EuclideanSpace ℝ (Fin (m + 1)) := ((d : ℝ)⁻¹) • w
      have hw'_mem : w' ∈ L_dual := by
        rw [ZLattice.mem_dual]; intro y hy; have hyI : φ ⟨y, hy⟩ ∈ I := ⟨⟨y, hy⟩, rfl⟩
        rw [hI_span, Ideal.mem_span_singleton] at hyI; obtain ⟨k, hk⟩ := hyI
        refine ⟨k, ?_⟩; dsimp [w']
        rw [real_inner_smul_left, ← hφ_spec ⟨y, hy⟩, hk, Int.cast_mul,
          inv_mul_cancel_left₀ (Int.cast_ne_zero.mpr hd_ne)]
      have hw'_lt : ‖w'‖ < minNorm L_dual := by
        rw [← hw_norm]; dsimp [w']; rw [norm_smul, Real.norm_eq_abs, abs_inv]
        have hinv_lt : |(d : ℝ)|⁻¹ < 1 := by rw [inv_lt_one_iff₀]; exact Or.inr (by linarith)
        exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hw_ne) hinv_lt
      exact hw'_lt.not_ge (minNorm_le_norm hw'_mem
        (smul_ne_zero (inv_ne_zero (Int.cast_ne_zero.mpr hd_ne)) hw_ne))
    change (1 : ℤ) ∈ I; rw [hI_span, Ideal.mem_span_singleton]
    rcases (abs_eq zero_le_one).mp hd_abs_one with h1 | h1
    · exact ⟨1, by rw [h1]; ring⟩
    · exact ⟨-1, by rw [h1]; ring⟩
  obtain ⟨x₁, hx₁⟩ := hφ_surj; let K : Submodule ℤ L := LinearMap.ker φ
  let eSplit : L ≃ₗ[ℤ] K × ℤ :=
    { toFun := fun x ↦ (⟨x - φ x • x₁, by simp [K, LinearMap.mem_ker, hx₁]⟩, φ x)
      invFun := fun p ↦ (p.1 : L) + p.2 • x₁, left_inv := fun x ↦ by simp
      right_inv := fun p ↦ Prod.ext (Subtype.ext (by simp [hx₁])) (by simp [hx₁])
      map_add' := fun x y ↦ Prod.ext (Subtype.ext (by simp [add_smul]; abel)) (by simp)
      map_smul' := fun r x ↦ Prod.ext (Subtype.ext (by
        dsimp; rw [map_zsmul, zsmul_eq_mul, mul_smul, smul_sub]; rfl)) (by simp) }
  have hrankK : finrank ℤ K = m := by
    have h := LinearEquiv.finrank_eq eSplit
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin, Module.finrank_prod,
      Module.finrank_self] at h; omega
  let bK : Basis (Fin m) ℤ K := (Module.finBasis ℤ K).reindex (finCongr hrankK)
  let vL : Fin (m + 1) → L := Fin.cases x₁ (fun i ↦ (bK i : L))
  have hvL_li : LinearIndependent ℤ vL := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_succ] at hc
    simp only [vL, Fin.cases_zero, Fin.cases_succ] at hc; have hc0 : c 0 = 0 := by
      have hφ_c := congrArg φ hc
      rw [map_zero, map_add, map_zsmul, hx₁, smul_eq_mul, mul_one, map_sum] at hφ_c
      have hsum0 : ∑ i : Fin m, φ (c i.succ • (bK i : L)) = 0 := Finset.sum_eq_zero fun i _ ↦ by
        rw [map_zsmul, show φ (bK i : L) = 0 from (bK i).2, smul_zero]
      linarith
    have hrest : ∑ i : Fin m, c i.succ • bK i = 0 := by
      apply Subtype.ext; rw [hc0, zero_smul, zero_add] at hc; simpa using hc
    exact Fin.cases hc0 (Fintype.linearIndependent_iff.mp bK.linearIndependent
      (fun i ↦ c i.succ) hrest)
  let bL : Basis (Fin (m + 1)) ℤ L :=
    Basis.mk hvL_li fun x _ ↦ by
      let k : K := ⟨x - φ x • x₁, by simp [K, LinearMap.mem_ker, hx₁]⟩
      have hval : (∑ i : Fin m, bK.repr k i • (bK i : L)) = (k : L) := by
        simpa only [Submodule.coe_subtype, map_sum, map_zsmul] using
          congrArg K.subtype (bK.sum_repr k)
      rw [show x = φ x • vL 0 + ∑ i : Fin m, bK.repr k i • vL i.succ by
        simp only [vL, Fin.cases_zero, Fin.cases_succ]; rw [hval]; dsimp [k]; abel]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩))
  refine ⟨x₁, K, bK, bL, ?_, ?_, by simp [bL, vL], fun i ↦ by simp [bL, vL]⟩
  · rw [← hφ_spec x₁, hx₁, Int.cast_one]
  · intro k; rw [← hφ_spec (k : L), show φ (k : L) = 0 from k.2, Int.cast_zero]

private theorem exists_hyperplane_section_isZLattice {m : ℕ} (hm : 1 ≤ m)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (m + 1)))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (x₁ : L) (K : Submodule ℤ L) (bK : Basis (Fin m) ℤ K) (bL : Basis (Fin (m + 1)) ℤ L)
      (ιK : K →ₗ[ℤ] EuclideanSpace ℝ (Fin m)) (bL₀ : Basis (Fin m) ℤ (LinearMap.range ιK))
      (_ : DiscreteTopology (LinearMap.range ιK)) (_ : IsZLattice ℝ (LinearMap.range ιK)),
      ⟪minVector (ZLattice.dual L), (x₁ : EuclideanSpace ℝ (Fin (m + 1)))⟫ = 1 ∧
      (∀ k : K, ⟪minVector (ZLattice.dual L), ((k : L) : EuclideanSpace ℝ (Fin (m + 1)))⟫ = 0) ∧
      (bL 0 : EuclideanSpace ℝ (Fin (m + 1))) = (x₁ : EuclideanSpace ℝ (Fin (m + 1))) ∧
      (∀ i : Fin m, (bL i.succ : EuclideanSpace ℝ (Fin (m + 1))) =
        ((bK i : L) : EuclideanSpace ℝ (Fin (m + 1)))) ∧
      (LinearIndependent ℝ fun i : Fin m ↦ ((bK i : L) : EuclideanSpace ℝ (Fin (m + 1)))) ∧
      (∀ k : K, ‖ιK k‖ = ‖((k : L) : EuclideanSpace ℝ (Fin (m + 1)))‖) ∧
      (∀ k₁ k₂ : K,
        ⟪ιK k₁, ιK k₂⟫ = ⟪((k₁ : L) : EuclideanSpace ℝ (Fin (m + 1))), ((k₂ : L) : _)⟫) ∧
      (∀ i : Fin m, (bL₀ i : EuclideanSpace ℝ (Fin m)) = ιK (bK i)) ∧
      minNorm L ≤ minNorm (LinearMap.range ιK) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) := nontrivial_euclideanSpace_of_pos (by omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := nontrivial_euclideanSpace_of_pos (by omega)
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let L_dual := ZLattice.dual L; let w : EuclideanSpace ℝ (Fin (m + 1)) := minVector L_dual
  have hw_ne : w ≠ 0 := minVector_ne_zero L_dual
  obtain ⟨x₁, K, bK, bL, hx₁_inner, hk_orth, hbL0, hbLs⟩ := exists_dual_primitive_split L
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := (Submodule.span ℝ {w})ᗮ
  have hdimH : finrank ℝ H = m := by
    have horth := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w} : Set _))
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hw_ne] at horth
    change 1 + finrank ℝ H = m + 1 at horth; omega
  let oH : OrthonormalBasis (Fin m) ℝ H := (stdOrthonormalBasis ℝ H).reindex (finCongr hdimH)
  have hk_mem_H : ∀ k : K, ((k : L) : EuclideanSpace ℝ (Fin (m + 1))) ∈ H := fun k ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]; exact hk_orth k
  let ιK : K →ₗ[ℤ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun k ↦ oH.repr ⟨((k : L) : EuclideanSpace ℝ (Fin (m + 1))), hk_mem_H k⟩
      map_add' := fun k₁ k₂ ↦ by
        rw [show (⟨(((k₁ + k₂ : K) : L) : EuclideanSpace ℝ (Fin (m + 1))), hk_mem_H (k₁ + k₂)⟩ : H)
          = ⟨((k₁ : L) : _), hk_mem_H k₁⟩ + ⟨((k₂ : L) : _), hk_mem_H k₂⟩ by ext; simp, map_add]
      map_smul' := fun r k ↦ by
        simp only [RingHom.id_apply]
        rw [show (⟨(((r • k : K) : L) : EuclideanSpace ℝ (Fin (m + 1))), hk_mem_H (r • k)⟩ : H)
          = (r : ℝ) • ⟨((k : L) : _), hk_mem_H k⟩ by ext; simp, map_smul,
          Int.cast_smul_eq_zsmul ℝ] }
  have hιK_norm : ∀ k : K, ‖ιK k‖ = ‖((k : L) : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
    fun k ↦ oH.repr.norm_map _
  have hιK_inner : ∀ k₁ k₂ : K,
      ⟪ιK k₁, ιK k₂⟫ = ⟪((k₁ : L) : EuclideanSpace ℝ (Fin (m + 1))), ((k₂ : L) : _)⟫ :=
    fun k₁ k₂ ↦ oH.repr.inner_map_map _ _
  have hιK_inj : Function.Injective ιK := fun k₁ k₂ h ↦ by
    have hnorm0 : ‖(((k₁ - k₂ : K) : L) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 0 := by
      rw [← hιK_norm (k₁ - k₂), map_sub, h, sub_self, norm_zero]
    exact sub_eq_zero.mp (Subtype.ext (Subtype.ext (norm_eq_zero.mp hnorm0)))
  let L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin m)) := LinearMap.range ιK
  have hDisc₀ : DiscreteTopology L₀ := by
    let pre (y : L₀) : K := (LinearMap.mem_range.mp y.2).choose
    have hpre (y : L₀) : ιK (pre y) = (y : EuclideanSpace ℝ (Fin m)) :=
      (LinearMap.mem_range.mp y.2).choose_spec
    let f : L₀ → L := fun y ↦ (pre y : L)
    refine DiscreteTopology.of_continuous_injective (f := f) (Metric.continuous_iff.mpr fun y ε hε ↦
      ⟨minNorm L, minNorm_pos L, fun y' hy' ↦ ?_⟩) fun y₁ y₂ h ↦ ?_
    · have hdist : dist (f y') (f y) = dist y' y := by
        change dist ((pre y' : L) : EuclideanSpace ℝ (Fin (m + 1))) ((pre y : L) : _) =
          dist (y' : EuclideanSpace ℝ (Fin m)) (y : _)
        rw [dist_eq_norm, dist_eq_norm, ← hpre y', ← hpre y, ← map_sub,
          hιK_norm, Submodule.coe_sub, Submodule.coe_sub]
      have heq : f y' = f y := by
        by_contra hne
        have hmin_le : minNorm L ≤ dist (f y') (f y) := by
          rw [dist_eq_norm]; exact minNorm_le_norm (L.sub_mem (f y').2 (f y).2)
            (Subtype.coe_ne_coe.mpr (sub_ne_zero.mpr hne))
        linarith [minNorm_pos L]
      rw [heq, dist_self]; exact hε
    · exact Subtype.ext (by rw [← hpre y₁, ← hpre y₂, Subtype.ext h])
  let bL₀ : Basis (Fin m) ℤ L₀ := bK.map (LinearEquiv.ofInjective ιK hιK_inj)
  have hbL_real_li : LinearIndependent ℝ fun s : Fin (m + 1) ↦
      (bL s : EuclideanSpace ℝ (Fin (m + 1))) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    rw [← IsZLattice.span_top (K := ℝ) (L := L)]; refine Submodule.span_le.mpr fun y hy ↦ ?_
    have hval := congrArg L.subtype (bL.sum_repr ⟨y, hy⟩)
    simp only [Submodule.coe_subtype, map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at hval
    rw [← hval]; exact Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hbK_li : LinearIndependent ℝ fun i : Fin m ↦
      ((bK i : L) : EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [show (fun i : Fin m ↦ ((bK i : L) : EuclideanSpace ℝ (Fin (m + 1)))) =
      (fun s : Fin (m + 1) ↦ (bL s : EuclideanSpace ℝ (Fin (m + 1)))) ∘ Fin.succ by
      funext i; exact (hbLs i).symm]
    exact hbL_real_li.comp Fin.succ (Fin.succ_injective m)
  have hLat₀ : IsZLattice ℝ L₀ := by
    refine ⟨?_⟩
    have hli_real : LinearIndependent ℝ fun i : Fin m ↦ (bL₀ i : EuclideanSpace ℝ (Fin m)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hsq : ‖∑ i : Fin m, c i • (bL₀ i : EuclideanSpace ℝ (Fin m))‖ ^ 2 =
          ‖∑ i : Fin m, c i • ((bK i : L) : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
        simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1; exact hιK_inner (bK j) (bK i)
      rw [hc, norm_zero, zero_pow two_ne_zero] at hsq
      exact Fintype.linearIndependent_iff.mp hbK_li c (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm))
    rw [eq_top_iff, ← hli_real.span_eq_top_of_card_eq_finrank' (by simp)]
    exact Submodule.span_mono fun _ ⟨i, hi⟩ ↦ hi ▸ (bL₀ i).2
  have hmin_le : minNorm L ≤ minNorm L₀ := by
    rw [← norm_minVector L₀]; obtain ⟨k, hk⟩ := minVector_mem L₀
    have hk_ne : ((k : L) : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := fun h0 ↦
      minVector_ne_zero L₀ (by
        rw [← hk, ← map_zero ιK]; congr 1; exact Subtype.ext (Subtype.ext h0))
    rw [← hk, hιK_norm k]; exact minNorm_le_norm (k : L).2 hk_ne
  exact ⟨x₁, K, bK, bL, ιK, bL₀, hDisc₀, hLat₀, hx₁_inner, hk_orth, hbL0, hbLs, hbK_li,
    hιK_norm, hιK_inner, fun _ ↦ rfl, hmin_le⟩

private lemma det_gram_upper_tri_one {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : Fin (m + 1) → E) (coeff : Fin m → ℝ)
    (hu0 : u 0 = v 0 + ∑ i : Fin m, coeff i • v i.succ) (hus : ∀ j : Fin m, u j.succ = v j.succ) :
    (Matrix.gram ℝ u).det = (Matrix.gram ℝ v).det := by
  let T' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun r ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0))
      (fun i ↦ Fin.cases (coeff i) (fun j ↦ if i = j then 1 else 0)) r
  have hu_eq : ∀ s : Fin (m + 1), u s = ∑ r : Fin (m + 1), T' r s • v r := fun s ↦ by
    refine Fin.cases ?_ ?_ s
    · rw [Fin.sum_univ_succ]; simp [hu0, T']
    · intro j; rw [Fin.sum_univ_succ]; simp [hus j, T']
  have hT'_det : T'.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · rw [Fin.prod_univ_succ]; simp [T']
    · intro r s hrs; revert hrs
      refine Fin.cases (Fin.cases (fun hrs ↦ absurd (Fin.lt_def.mp hrs) (Nat.lt_irrefl _))
        fun j _ ↦ by simp [T']) (fun i ↦ Fin.cases (fun hrs ↦ absurd (Fin.lt_def.mp hrs)
          (Nat.not_lt_zero _)) fun j hrs ↦ by
            have hlt : i.val < j.val := Nat.lt_of_succ_lt_succ (Fin.lt_def.mp hrs)
            simp [T', Fin.ne_of_val_ne hlt.ne]) r s
  have hgram : Matrix.gram ℝ u = T'ᵀ * Matrix.gram ℝ v * T' := by
    ext p q; simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, hu_eq p,
      hu_eq q, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hT'_det, one_mul, mul_one]

private lemma det_gram_orth_first {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin (m + 1) → E) (c0 : ℝ) (h00 : ⟪v 0, v 0⟫ = c0)
    (h0j : ∀ j : Fin m, ⟪v 0, v j.succ⟫ = 0) :
    (Matrix.gram ℝ v).det = c0 * (Matrix.gram ℝ (fun i : Fin m ↦ v i.succ)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Matrix.gram_apply, h00, h0j, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero]; rfl

private theorem exists_hyperplane_section_covolume {n : ℕ} (hn : 2 ≤ n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin (n - 1)))) (_ : DiscreteTopology L₀)
      (_ : IsZLattice ℝ L₀),
      minNorm L ≤ minNorm L₀ ∧ covolume L₀ = minNorm (ZLattice.dual L) * covolume L := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) := nontrivial_euclideanSpace_of_pos (by omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := nontrivial_euclideanSpace_of_pos (by omega)
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let L_dual := ZLattice.dual L; let w : EuclideanSpace ℝ (Fin (m + 1)) := minVector L_dual
  have hw_ne : w ≠ 0 := minVector_ne_zero L_dual; have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  obtain ⟨x₁, K, bK, bL, ιK, bL₀, hDisc₀, hLat₀, hx₁_inner, hk_orth, hbL0, hbLs, hbK_li,
    _, hιK_inner, hbL₀_eq, hmin_le⟩ := exists_hyperplane_section_isZLattice (by omega) L
  let L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin m)) := LinearMap.range ιK
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := (Submodule.span ℝ {w})ᗮ
  have hdimH : finrank ℝ H = m := by
    have horth := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w} : Set _))
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hw_ne] at horth
    change 1 + finrank ℝ H = m + 1 at horth; omega
  have hk_mem_H : ∀ k : K, ((k : L) : EuclideanSpace ℝ (Fin (m + 1))) ∈ H := fun k ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]; exact hk_orth k
  let x₁E : EuclideanSpace ℝ (Fin (m + 1)) := (x₁ : EuclideanSpace ℝ (Fin (m + 1)))
  let w_unit : EuclideanSpace ℝ (Fin (m + 1)) := (1 / ‖w‖ ^ 2) • w
  let x₁_H : EuclideanSpace ℝ (Fin (m + 1)) := x₁E - w_unit; have hx₁_H_mem : x₁_H ∈ H := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; dsimp [x₁_H, w_unit]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm,
      hx₁_inner, one_div_mul_cancel (pow_ne_zero 2 hw_pos.ne'), sub_self]
  let S_K := Submodule.span ℝ
    (Set.range fun i : Fin m ↦ ((bK i : L) : EuclideanSpace ℝ (Fin (m + 1))))
  have hx₁_H_span : x₁_H ∈ S_K := by
    have hle : S_K ≤ H := Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hk_mem_H (bK i)
    have hfin : finrank ℝ S_K = finrank ℝ H := by
      rw [finrank_span_eq_card hbK_li, Fintype.card_fin, hdimH]
    rw [Submodule.eq_of_le_of_finrank_eq hle hfin]; exact hx₁_H_mem
  obtain ⟨coeff, hcoeff⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx₁_H_span
  have hx₁_decomp : x₁E =
      w_unit + ∑ i : Fin m, coeff i • ((bK i : L) : EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [show x₁E = w_unit + x₁_H by dsimp [x₁_H]; abel, ← hcoeff, Finsupp.sum_fintype _ _ (by simp)]
  let v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    Fin.cases w_unit (fun i ↦ ((bK i : L) : EuclideanSpace ℝ (Fin (m + 1))))
  have hdet_eq : (Matrix.gram ℝ fun s ↦ (bL s : EuclideanSpace ℝ (Fin (m + 1)))).det =
      (Matrix.gram ℝ v).det :=
    det_gram_upper_tri_one _ v coeff (by simp [hbL0, v, hx₁_decomp, x₁E])
      (fun j ↦ by simp [hbLs j, v])
  have hv_gram_det : (Matrix.gram ℝ v).det =
      (1 / ‖w‖ ^ 2) * (Matrix.gram ℝ fun i : Fin m ↦ (bL₀ i : EuclideanSpace ℝ (Fin m))).det := by
    have h00 : ⟪v 0, v 0⟫ = 1 / ‖w‖ ^ 2 := by
      simp only [v, Fin.cases_zero, w_unit, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, one_div_mul_cancel (pow_ne_zero 2 hw_pos.ne'), mul_one]
    have h0j : ∀ j : Fin m, ⟪v 0, v j.succ⟫ = 0 := fun j ↦ by
      simp only [v, Fin.cases_zero, Fin.cases_succ, w_unit, real_inner_smul_left]
      have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hk_mem_H (bK j))
      rw [real_inner_comm] at horth; rw [horth, mul_zero]
    have hsub : (Matrix.gram ℝ fun i : Fin m ↦ v i.succ) =
        Matrix.gram ℝ fun i : Fin m ↦ (bL₀ i : EuclideanSpace ℝ (Fin m)) := by
      ext i j; simp only [Matrix.gram_apply, v, Fin.cases_succ, hbL₀_eq]
      exact (hιK_inner (bK i) (bK j)).symm
    rw [det_gram_orth_first v (1 / ‖w‖ ^ 2) h00 h0j, hsub]
  have hcov_sq : covolume L₀ ^ 2 = (minNorm L_dual * covolume L) ^ 2 := by
    have hm_ne : minNorm L_dual ≠ 0 := (norm_minVector L_dual ▸ hw_pos).ne'
    rw [covolume_sq_eq_det_gram L₀ bL₀, mul_pow, covolume_sq_eq_det_gram L bL, hdet_eq,
      hv_gram_det, norm_minVector L_dual, ← mul_assoc, mul_one_div,
      div_self (pow_ne_zero 2 hm_ne), one_mul]
  exact ⟨L₀, hDisc₀, hLat₀, hmin_le, (sq_eq_sq₀ (covolume_pos L₀ volume).le
    (mul_nonneg (minNorm_nonneg L_dual) (covolume_pos L volume).le)).mp hcov_sq⟩

/-- **Mordell's inequality (Mordell 1944)**: for every $n \ge 3$, if every discrete full-rank
$\mathbb{Z}$-lattice $L' \le \mathbb{R}^{n-1}$ satisfies
$\mathrm{minNorm}(L')^{n-1} \le C\,\mathrm{covolume}(L')$, then every discrete full-rank
$\mathbb{Z}$-lattice $L \le \mathbb{R}^n$ satisfies
$\mathrm{minNorm}(L)^{n(n-2)} \le C^n\,\mathrm{covolume}(L)^{n-2}$. -/
theorem mordell_inequality {n : ℕ} (hn : 3 ≤ n) {C : ℝ}
    (hC : ∀ (L' : Submodule ℤ (EuclideanSpace ℝ (Fin (n - 1))))
      [DiscreteTopology L'] [IsZLattice ℝ L'], minNorm L' ^ (n - 1) ≤ C * covolume L')
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    minNorm L ^ (n * (n - 2)) ≤ C ^ n * covolume L ^ (n - 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin (n - 1))) := nontrivial_euclideanSpace_of_pos (by omega)
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩; have hC_nonneg : 0 ≤ C := by
    let b := EuclideanSpace.basisFun (Fin (n - 1)) ℝ
    let Z' : Submodule ℤ (EuclideanSpace ℝ (Fin (n - 1))) := Submodule.span ℤ (Set.range b)
    have hUni := isUnimodular_span_orthonormalBasis b
    have : DiscreteTopology Z' := hUni.isIntegral.discreteTopology
    have : IsZLattice ℝ Z' := ⟨hUni.span_eq_top⟩; have h := hC Z'
    rw [minNorm_span_orthonormalBasis b, hUni.covolume_eq_one, one_pow, mul_one] at h; linarith
  have hstep : ∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M] [IsZLattice ℝ M],
      minNorm M ^ (n - 1) ≤ C * minNorm (ZLattice.dual M) * covolume M := fun M _ _ ↦ by
    obtain ⟨M₀, hDisc₀, hLat₀, hmin_le, hcov_eq⟩ := exists_hyperplane_section_covolume (by omega) M
    have hpow := pow_le_pow_left₀ (minNorm_nonneg M) hmin_le (n - 1)
    have hM₀ := hC M₀; rw [hcov_eq] at hM₀
    linarith [show C * (minNorm (ZLattice.dual M) * covolume M) =
      C * minNorm (ZLattice.dual M) * covolume M by ring]
  have h1 := hstep L
  have h2 : minNorm (ZLattice.dual L) ^ (n - 1) ≤ C * minNorm L * (covolume L)⁻¹ := by
    have h := hstep (ZLattice.dual L); rwa [ZLattice.dual_dual L, ZLattice.covolume_dual L] at h
  have hcov_pos : 0 < covolume L := covolume_pos L volume
  have hmin_pos : 0 < minNorm L := minNorm_pos L
  have hn_exp : (n - 1) * (n - 1) = n * (n - 2) + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]; ring
  have hC_pow : C ^ (n - 1) * C = C ^ n := by rw [← pow_succ, show n - 1 + 1 = n by omega]
  have hcov_pow : (covolume L)⁻¹ * covolume L ^ (n - 1) = covolume L ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ', ← mul_assoc,
      inv_mul_cancel₀ hcov_pos.ne', one_mul]
  have hchain :
      minNorm L ^ (n * (n - 2)) * minNorm L ≤ (C ^ n * covolume L ^ (n - 2)) * minNorm L := by
    calc minNorm L ^ (n * (n - 2)) * minNorm L = minNorm L ^ ((n - 1) * (n - 1)) := by
          rw [hn_exp, pow_succ]
      _ ≤ (C * minNorm (ZLattice.dual L) * covolume L) ^ (n - 1) := by
          rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hmin_pos.le _) h1 (n - 1)
      _ = C ^ (n - 1) * minNorm (ZLattice.dual L) ^ (n - 1) * covolume L ^ (n - 1) := by
          rw [mul_pow, mul_pow]
      _ ≤ C ^ (n - 1) * (C * minNorm L * (covolume L)⁻¹) * covolume L ^ (n - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (pow_nonneg hC_nonneg _)) (pow_nonneg hcov_pos.le _)
      _ = (C ^ (n - 1) * C) * ((covolume L)⁻¹ * covolume L ^ (n - 1)) * minNorm L := by ring
      _ ≤ (C ^ n * covolume L ^ (n - 2)) * minNorm L :=
          (congrArg (· * minNorm L) (congrArg₂ (· * ·) hC_pow hcov_pow)).le
    exact le_rfl
  exact le_of_mul_le_mul_right hchain hmin_pos
end Mordell
/-! ### Korkine--Zolotareff Four-Dimensional Optimality of $D_4$ -/
section DimensionFour
/-- **Korkine--Zolotareff Hermite bound in dimension $4$ ($\gamma_4 = \sqrt{2}$)**: every discrete
full-rank $\mathbb{Z}$-lattice $L \le \mathbb{R}^4$ satisfies
$\mathrm{minNorm}(L)^4 \le 2\,\mathrm{covolume}(L)$. -/
theorem hermite_bound_four (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4)))
    [DiscreteTopology L] [IsZLattice ℝ L] : minNorm L ^ 4 ≤ 2 * covolume L := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 4)) := nontrivial_euclideanSpace_of_pos (by decide)
  have h3 : ∀ (L' : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology L'] [IsZLattice ℝ L'],
      minNorm L' ^ 3 ≤ Real.sqrt 2 * covolume L' := fun L' _ _ ↦ by
    have hsq : (minNorm L' ^ 3) ^ 2 ≤ (Real.sqrt 2 * covolume L') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, show (minNorm L' ^ 3) ^ 2 = minNorm L' ^ 6 by ring]
      exact hermite_bound_three L'
    exact (sq_le_sq₀ (pow_nonneg (minNorm_nonneg L') 3)
      (mul_nonneg (Real.sqrt_nonneg 2) (covolume_pos L' volume).le)).mp hsq
  have hm : minNorm L ^ 8 ≤ Real.sqrt 2 ^ 4 * covolume L ^ 2 := by
    simpa only [Nat.reduceSub, Nat.reduceMul] using mordell_inequality (n := 4) (by decide) h3 L
  have hrhs : Real.sqrt 2 ^ 4 * covolume L ^ 2 = (2 * covolume L) ^ 2 := by
    rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_two]; ring
  exact (sq_le_sq₀ (pow_nonneg (minNorm_nonneg L) 4)
    (mul_nonneg zero_le_two (covolume_pos L volume).le)).mp
    (by linarith [show (minNorm L ^ 4) ^ 2 = minNorm L ^ 8 by ring])

/-- Every discrete full-rank $\mathbb{Z}$-lattice $L \le \mathbb{R}^4$ of covolume $1$ satisfies
$\mathrm{minNorm}(L) \le \sqrt{2}$. -/
theorem minNorm_le_sqrt_two_of_covolume_eq_one
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 4))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : covolume L = 1) : minNorm L ≤ Real.sqrt 2 := by
  have h := hermite_bound_four L; rw [hcov, mul_one] at h
  exact (sq_le_sq₀ (minNorm_nonneg L) (Real.sqrt_nonneg 2)).mp
    (by rw [Real.sq_sqrt zero_le_two]; nlinarith [sq_nonneg (minNorm L)])

/-- **Sharp $4$-dimensional lattice packing density bound**: every discrete full-rank
$\mathbb{Z}$-lattice $L \le \mathbb{R}^4$ has density at most `Real.pi ^ 2 / 16`. -/
theorem canonicalPackingDensity_le_pi_sq_div_sixteen (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4)))
    [DiscreteTopology L] [IsZLattice ℝ L] : canonicalPackingDensity L ≤ Real.pi ^ 2 / 16 := by
  rw [canonicalPackingDensity_eq_mul_volume_unitBall (by decide) L, volume_real_unitBall_four]
  have hpi_nonneg : 0 ≤ Real.pi ^ 2 / 2 := by positivity
  have hmin4 := hermite_bound_four L
  exact (div_le_iff₀ (covolume_pos L volume)).mpr
    (by rw [show (minNorm L / 2) ^ 4 = minNorm L ^ 4 / 16 by ring]; nlinarith)

/-- Every $4$-dimensional lattice sphere packing $(r, L)$ has density at most $\pi^2 / 16$. -/
theorem packingDensity_le_pi_sq_div_sixteen {r : ℝ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 4))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hP : IsSpherePacking r (L : Set (EuclideanSpace ℝ (Fin 4)))) :
    packingDensity r L ≤ Real.pi ^ 2 / 16 :=
  (packingDensity_le_canonicalPackingDensity (by decide) hP).trans
    (canonicalPackingDensity_le_pi_sq_div_sixteen L)

/-- **Korkine--Zolotareff optimality theorem (1872)**: `PaperLib.ZLattice.d4Lattice` is a densest
discrete full-rank $\mathbb{Z}$-lattice in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isDensestLattice_d4Lattice : IsDensestLattice d4Lattice := fun L _ _ ↦ by
  rw [canonicalPackingDensity_d4Lattice]; exact canonicalPackingDensity_le_pi_sq_div_sixteen L

/-- $\mathbb{Z}^4 \le \mathbb{R}^4$ has canonical packing density $\pi^2 / 32$. -/
theorem canonicalPackingDensity_span_basisFun_four :
    canonicalPackingDensity (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ))) =
      Real.pi ^ 2 / 32 := by
  rw [canonicalPackingDensity_span_basisFun (by decide), volume_real_unitBall_four]; ring

/-- $\mathbb{Z}^4 \le \mathbb{R}^4$ has strictly smaller density than
`PaperLib.ZLattice.d4Lattice`. -/
theorem canonicalPackingDensity_span_basisFun_four_lt_d4 :
    canonicalPackingDensity (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ))) <
      canonicalPackingDensity d4Lattice := by
  rw [canonicalPackingDensity_span_basisFun_four, canonicalPackingDensity_d4Lattice]
  linarith [pow_pos Real.pi_pos 2]

/-- $\mathbb{Z}^4 \le \mathbb{R}^4$ is not a densest lattice in $\mathbb{R}^4$. -/
theorem not_isDensestLattice_span_basisFun_four :
    ¬ IsDensestLattice (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ))) :=
  fun h ↦ canonicalPackingDensity_span_basisFun_four_lt_d4.not_ge (h d4Lattice)

/-- $\mathbb{Z}^4$ and `PaperLib.ZLattice.d4Lattice` in $\mathbb{R}^4$ are not similar. -/
theorem not_areSimilar_span_basisFun_four_d4 :
    ¬ AreSimilar (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ))) d4Lattice := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ; have hUni := isUnimodular_span_orthonormalBasis b
  have : DiscreteTopology (Submodule.span ℤ (Set.range b)) := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ (Submodule.span ℤ (Set.range b)) := ⟨hUni.span_eq_top⟩; intro hsim
  exact canonicalPackingDensity_span_basisFun_four_lt_d4.ne
    (hsim.canonicalPackingDensity_eq (by decide))

/-- Hypothesis-sharpness witness for `PaperLib.ZLattice.minNorm_le_sqrt_two_of_covolume_eq_one`:
omitting `covolume L = 1` admits $2\mathbb{Z}^4 \le \mathbb{R}^4$ with `minNorm L = 2`. -/
theorem exists_isZLattice_four_not_minNorm_le_sqrt_two :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), minNorm L = 2 ∧ ¬ minNorm L ≤ Real.sqrt 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 4)) := nontrivial_euclideanSpace_of_pos (by decide)
  let b := EuclideanSpace.basisFun (Fin 4) ℝ; have hUni := isUnimodular_span_orthonormalBasis b
  let Z4 : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℤ (Set.range b)
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) := (2 : ℝ) • Z4
  have : DiscreteTopology Z4 := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ Z4 := ⟨hUni.span_eq_top⟩
  have hSim : AreSimilar L Z4 := AreSimilar.of_smul zero_lt_two Z4
  have hmin : minNorm L = 2 := by
    rw [minNorm_eq_mul_of_similarity zero_lt_two
      (by simp [L, Submodule.coe_pointwise_smul] : (L : Set (EuclideanSpace ℝ (Fin 4))) =
        (2 : ℝ) • ((LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4))) ''
          (Z4 : Set (EuclideanSpace ℝ (Fin 4))))),
      minNorm_span_orthonormalBasis b, mul_one]
  refine ⟨L, hSim.discreteTopology, hSim.isZLattice, hmin, fun hle ↦ ?_⟩; rw [hmin] at hle
  have hsq : (2 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ zero_le_two hle 2
  rw [Real.sq_sqrt zero_le_two] at hsq; norm_num at hsq
end DimensionFour
end PaperLib.ZLattice
