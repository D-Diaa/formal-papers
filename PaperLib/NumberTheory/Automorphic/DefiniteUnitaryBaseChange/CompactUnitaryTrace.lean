/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticProjective
import PaperLib.NumberTheory.AdelicAnalysis.SecA_1_3
import PaperLib.NumberTheory.Automorphic.SphericalSatake.QuotientHaar
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacewiseCohomology
import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Discreteness, Compact Quotient Haar Measure, and Convolution-Square Positivity

This module establishes the archimedean compactness, arithmetic discreteness, quotient Haar measure
infrastructure, and Hilbert–Schmidt convolution-square $L$-packet positivity underlying totally
definite unitary groups $\mathrm{U}(J)$ over CM number fields $E / E^+$:
1. Spectral Rayleigh bounds, compactness of $\{g \in M_n(\mathbb{C}) \mid g M g^{\mathsf{H}} = M\}$,
   uniform complex-embedding bounds on $\mathrm{U}(J)(E)$, and finiteness of integral and
   bounded-denominator $S$-congruence points.
2. Polish locally compact group structure on $\mathrm{U}(J)(\mathbb{A}_{E^+})$, discreteness of
   $\mathrm{U}(J)(E)$, isometric extension to $L^2(\mathrm{U}(J)(E) \backslash
   \mathrm{U}(J)(\mathbb{A}_{E^+}))$, and normalized right-invariant Borel Haar probability measures
   on compact quotients, instantiated unconditionally in rank one via idelic Hilbert 90.
3. Frobenius identity $\mathrm{tr}(A A^{\mathsf{H}}) = \sum_{p,q} \|A_{p,q}\|^2$ and strict
   positivity $\sum_i m_{\mathrm{disc}}(i)\,\mathrm{tr}(A_S(i) A_S(i)^{\mathsf{H}}) > 0$, plus
   Gaussian CM examples and indefinite $\mathrm{U}(1, 1)(\mathbb{Z}[i])$ sharpness.

## Main definitions
- `cmAdelicTensorTopology`, `cmUnitaryQuotientTopology`, `cmUnitaryQuotientMeasurableSpace`,
  `cmRatToAdelicU`, `extendIsometryToQuotientL2`, `compactGroupCosetProbMeasure`,
  `compactNormalCosetProbMeasure`, `rankOneUnitaryQuotientProbMeasure`, `packetConvSqTrace`,
  `indefiniteGaussianUnitaryHom`.

## Main results
- `exists_rayleigh_lower_bound_of_posDef`, `isCompact_unitaryMatrixSet_of_posDef`,
  `exists_norm_embedding_le_of_isTotallyDefinite`, `finite_integral_unitary_of_isTotallyDefinite`,
  `finite_sCongruence_unitary_of_isTotallyDefinite`, `isTopologicalGroup_cmAdelicUnitary`,
  `t2Space_cmAdelicUnitary`, `locallyCompactSpace_cmAdelicUnitary`, `polishSpace_cmAdelicUnitary`,
  `discreteTopology_range_cmRatToAdelicU`, `compactSpace_rankOneUnitaryQuotient`,
  `isRightInvariant_rankOneUnitaryQuotientProbMeasure`, `re_packetConvSqTrace_pos_of_mem`,
  `isCMField_gaussianRat`, `infinite_unitary_gaussianInt_diag_one_neg_one`.

## References
- A. Borel and Harish-Chandra (1962), *Arithmetic subgroups of algebraic groups*, Ann. of Math. (2)
  **75**, 485–535 (`doi:10.2307/1970210`).
- L. Clozel (1990), *Motifs et formes automorphes*, Perspectives in Math. **10**, pp. 77–159.
- J.-P. Labesse (2011), *Changement de base CM et séries discrètes*, Astérisque **336**, §2 & §4.1.
-/

public noncomputable section

open CategoryTheory Complex Filter Function IsDedekindDomain Matrix MeasureTheory NumberField
open Polynomial Set TopologicalSpace Topology
open TauCeti TauCeti.GlobalNumberFields
open scoped AdeleExtension AdeleGaloisAction BigOperators ComplexConjugate ComplexOrder ENNReal
open scoped InnerProductSpace MatrixGroups NNReal NumberField Pointwise TensorProduct

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Archimedean Rayleigh Bounds, Compactness, and Arithmetic Finiteness -/

section ArchimedeanAndFiniteness
private lemma star_dotProduct_self_re {n : ℕ} (v : Fin n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : Fin n, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
private lemma norm_sq_le_sum_norm_sq {n : ℕ} (v : Fin n → ℂ) :
    ‖v‖ ^ 2 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hsum : 0 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖v‖ ≤ Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (v i))]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun k ↦ ‖v k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  exact (sq_le_sq' (by linarith [norm_nonneg v, Real.sqrt_nonneg (∑ i : Fin n, ‖v i‖ ^ 2)])
    hle).trans_eq (Real.sq_sqrt hsum)
/-- **Spectral Rayleigh Lower Bound for Complex Positive-Definite Matrices**. -/
theorem exists_rayleigh_lower_bound_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) : ∃ c : ℝ, 0 < c ∧
      (∀ v : Fin n → ℂ, c * (∑ i : Fin n, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ M.mulVec v).re) ∧
      ∀ v : Fin n → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ M.mulVec v).re := by
  by_cases hn : Nonempty (Fin n)
  · let hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    let c : ℝ := Finset.univ.inf' hne hM.1.eigenvalues
    have hc_pos : 0 < c := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hM.eigenvalues_pos i
    have hsum_bound : ∀ v : Fin n → ℂ,
        c * (∑ i : Fin n, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ M.mulVec v).re := fun v ↦ by
      let U : Matrix (Fin n) (Fin n) ℂ := (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
      let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k ↦ (hM.1.eigenvalues k : ℂ)
      have hspec : M = U * D * Uᴴ := by
        have hst := hM.1.spectral_theorem
        rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hst
      have hUU : U * Uᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
      set w : Fin n → ℂ := Uᴴ.mulVec v
      have hw_norm : ∑ i : Fin n, ‖w i‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
        rw [← star_dotProduct_self_re, ← star_dotProduct_self_re]
        rw [show star w ⬝ᵥ w = star v ⬝ᵥ v by
          dsimp only [w]
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
            Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]]
      have hquad : star v ⬝ᵥ M.mulVec v = star w ⬝ᵥ D.mulVec w := by
        rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, show star w = star v ᵥ* U by
            dsimp only [w]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
      have hd_re : (star w ⬝ᵥ D.mulVec w).re = ∑ k : Fin n, hM.1.eigenvalues k * ‖w k‖ ^ 2 := by
        simp only [D, dotProduct, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply,
          RCLike.star_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show conj (w k) * ((hM.1.eigenvalues k : ℂ) * w k) =
          (hM.1.eigenvalues k : ℂ) * (w k * conj (w k)) by ring,
          Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hquad, hd_re, ← hw_norm, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) (sq_nonneg _)
    exact ⟨c, hc_pos, hsum_bound, fun v ↦
      (mul_le_mul_of_nonneg_left (norm_sq_le_sum_norm_sq v) hc_pos.le).trans (hsum_bound v)⟩
  · have _ : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    exact ⟨1, zero_lt_one, fun v ↦ by simp [Subsingleton.elim v 0],
      fun v ↦ by simp [Subsingleton.elim v 0]⟩
/-- **Entrywise Bound for Complex Positive-Definite Unitary Matrices**. -/
theorem norm_entry_le_of_mul_posDef_mul_conjTranspose_eq {n : ℕ}
    {M g : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (hc : 0 < c)
    (hray : ∀ v : Fin n → ℂ, c * (∑ j : Fin n, ‖v j‖ ^ 2) ≤ (star v ⬝ᵥ M.mulVec v).re)
    (hg : g * M * gᴴ = M) (i j : Fin n) : ‖g i j‖ ≤ Real.sqrt ((M.trace).re / c) := by
  have hrow : ∀ r : Fin n, c * (∑ k : Fin n, ‖g r k‖ ^ 2) ≤ (M r r).re := fun r ↦ by
    let e_r : Fin n → ℂ := Pi.single r 1
    let u_r : Fin n → ℂ := gᴴ.mulVec e_r
    have hu_coord : ∀ k : Fin n, ‖u_r k‖ = ‖g r k‖ := fun k ↦ by
      dsimp only [u_r, e_r]
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.conjTranspose_apply, RCLike.star_def,
        Complex.norm_conj]
    have h1 : star e_r ⬝ᵥ ((g * M * gᴴ).mulVec e_r) = star u_r ⬝ᵥ M.mulVec u_r := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, show star u_r = star e_r ᵥ* g by
          dsimp only [u_r]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
    have h2 : star e_r ⬝ᵥ M.mulVec e_r = M r r := by
      dsimp only [e_r]
      rw [Matrix.mulVec_single_one, dotProduct, Finset.sum_eq_single r
        (fun b _ hbr ↦ by simp [Pi.single_eq_of_ne hbr])
        (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
      simp
    simpa only [hu_coord, ← h1, hg, h2] using hray u_r
  have hfrob : c * (∑ r : Fin n, ∑ k : Fin n, ‖g r k‖ ^ 2) ≤ (M.trace).re := by
    rw [Finset.mul_sum, Matrix.trace, Complex.re_sum]; exact Finset.sum_le_sum fun r _ ↦ hrow r
  have h1 : ‖g i j‖ ^ 2 ≤ ∑ k : Fin n, ‖g i k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ ‖g i k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ k : Fin n, ‖g i k‖ ^ 2 ≤ ∑ r : Fin n, ∑ k : Fin n, ‖g r k‖ ^ 2 :=
    Finset.single_le_sum (f := fun r ↦ ∑ k : Fin n, ‖g r k‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← Real.sqrt_sq (norm_nonneg (g i j))]
  exact Real.sqrt_le_sqrt ((h1.trans h2).trans ((le_div_iff₀' hc).mpr hfrob))
/-- **Compactness of the Complex Unitary Matrix Locus of a Positive-Definite Form**. -/
theorem isCompact_unitaryMatrixSet_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) : IsCompact {g : Matrix (Fin n) (Fin n) ℂ | g * M * gᴴ = M} := by
  obtain ⟨c, hc_pos, hray, _⟩ := exists_rayleigh_lower_bound_of_posDef hM
  let R : ℝ := Real.sqrt ((M.trace).re / c)
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦
      Metric.closedBall (0 : ℂ) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) R
  have hcont_ct : Continuous (fun g : Matrix (Fin n) (Fin n) ℂ ↦ gᴴ) :=
    continuous_matrix fun i j ↦ Complex.continuous_conj.comp
      (((continuous_apply i).comp (continuous_apply (A := fun _ : Fin n ↦ Fin n → ℂ) j)))
  have hclosed : IsClosed {g : Matrix (Fin n) (Fin n) ℂ | g * M * gᴴ = M} :=
    isClosed_eq ((continuous_id.matrix_mul continuous_const).matrix_mul hcont_ct) continuous_const
  refine hbox.of_isClosed_subset hclosed fun g hg i _ j _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_entry_le_of_mul_posDef_mul_conjTranspose_eq hc_pos hray hg i j
private lemma map_embedding_mem_unitary_locus {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (γ : UnitarySimilitude.U J) (τ : E →+* ℂ) :
    (γ.1.val.map τ) * (J.map τ) * (γ.1.val.map τ)ᴴ = J.map τ := by
  have hH : (γ.1.val.map τ)ᴴ = (γ.1.val)ᴴ.map τ := Matrix.ext fun i j ↦
    (IsCMField.complexEmbedding_complexConj E τ (γ.1.val j i)).symm
  rw [hH, ← Matrix.map_mul, ← Matrix.map_mul, UnitarySimilitude.mem_U_iff.mp γ.2]
/-- **Uniform Archimedean Entry Bound for Totally Definite Rational Unitary Groups**. -/
theorem exists_norm_embedding_le_of_isTotallyDefinite {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsTotallyDefiniteHermitianMatrix J) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (γ : UnitarySimilitude.U J) (τ : E →+* ℂ) (i j : Fin n),
      ‖τ (γ.1.val i j)‖ ≤ B := by
  classical
  have hpos := ((isTotallyDefiniteHermitianMatrix_iff J).mp hJ).2.2.2
  choose c hc_pos hray _ using fun τ : E →+* ℂ ↦ exists_rayleigh_lower_bound_of_posDef (hpos τ)
  let b : (E →+* ℂ) → ℝ := fun τ ↦ Real.sqrt (((J.map τ).trace).re / c τ)
  obtain ⟨τ₀⟩ := (inferInstance : Nonempty (E →+* ℂ))
  refine ⟨Finset.univ.sup' Finset.univ_nonempty b,
    (Real.sqrt_nonneg _).trans (Finset.le_sup' b (Finset.mem_univ τ₀)), fun γ τ i j ↦ ?_⟩
  exact (norm_entry_le_of_mul_posDef_mul_conjTranspose_eq (hc_pos τ) (hray τ)
    (map_embedding_mem_unitary_locus γ τ) i j).trans (Finset.le_sup' b (Finset.mem_univ τ))
private lemma finite_algebraic_integers_of_norm_embedding_le (E : Type*) [Field E] [NumberField E]
    (B : ℝ) : {x : E | (∀ w : HeightOneSpectrum (𝓞 E), w.valuation E x ≤ 1) ∧
      ∀ τ : E →+* ℂ, ‖τ x‖ ≤ B}.Finite := by
  refine Set.Finite.of_finite_image
    ((canonicalEmbedding.integerLattice.inter_ball_finite E B).subset ?_)
    (canonicalEmbedding_injective E).injOn
  rintro _ ⟨x, ⟨hx_int, hx_arch⟩, rfl⟩
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E x hx_int
  exact ⟨⟨algebraMap (𝓞 E) E y, ⟨y, rfl⟩, rfl⟩,
    by rwa [Metric.mem_closedBall, dist_zero_right, canonicalEmbedding.norm_le_iff]⟩
/-- **Finiteness of Integral Unitary Points for Totally Definite Hermitian Forms**
(Borel–Harish-Chandra 1962). -/
theorem finite_integral_unitary_of_isTotallyDefinite {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsTotallyDefiniteHermitianMatrix J) :
    {γ : UnitarySimilitude.U J |
      ∀ (w : HeightOneSpectrum (𝓞 E)) (i j : Fin n),
        w.valuation E (γ.1.val i j) ≤ 1}.Finite := by
  obtain ⟨B, _, hB⟩ := exists_norm_embedding_le_of_isTotallyDefinite hJ
  have hmat_fin := Set.Finite.pi fun _ : Fin n ↦ Set.Finite.pi fun _ : Fin n ↦
    finite_algebraic_integers_of_norm_embedding_le E B
  have hinj : Function.Injective (fun γ : UnitarySimilitude.U J ↦ γ.1.val) :=
    fun _ _ h ↦ Subtype.ext (Units.ext h)
  refine Set.Finite.of_finite_image (hmat_fin.subset ?_) hinj.injOn
  rintro _ ⟨γ, hγ_int, rfl⟩ i _ j _; exact ⟨fun w ↦ hγ_int w i j, fun τ ↦ hB γ τ i j⟩
/-- **Finiteness of Bounded-Denominator $S$-Congruence Points of a Totally Definite Unitary
Group**. -/
theorem finite_sCongruence_unitary_of_isTotallyDefinite {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsTotallyDefiniteHermitianMatrix J)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (m : HeightOneSpectrum (𝓞 E) → ℕ) :
    {γ : UnitarySimilitude.U J |
      (∀ w ∉ S, ∀ i j : Fin n, w.valuation E (γ.1.val i j) ≤ 1) ∧
      ∀ w ∈ S, ∀ i j : Fin n,
        w.valuation E (γ.1.val i j) ≤ WithZero.exp (m w : ℤ)}.Finite := by
  classical
  obtain ⟨B, _, hB⟩ := exists_norm_embedding_le_of_isTotallyDefinite hJ
  choose π hπ_mem hπ_ne using fun w : HeightOneSpectrum (𝓞 E) ↦
    Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let d : 𝓞 E := ∏ w ∈ S, π w ^ m w
  have hd_ne : (algebraMap (𝓞 E) E d) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr
    (Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero (m w) (hπ_ne w))
  have hF_entry : ((fun x : E ↦ algebraMap (𝓞 E) E d * x) ⁻¹'
      {y : E | (∀ w : HeightOneSpectrum (𝓞 E), w.valuation E y ≤ 1) ∧
        ∀ τ : E →+* ℂ, ‖τ y‖ ≤ house (algebraMap (𝓞 E) E d) * B}).Finite :=
    (finite_algebraic_integers_of_norm_embedding_le E _).preimage
      (mul_right_injective₀ hd_ne).injOn
  have hmat_fin := Set.Finite.pi fun _ : Fin n ↦ Set.Finite.pi fun _ : Fin n ↦ hF_entry
  have hinj : Function.Injective (fun γ : UnitarySimilitude.U J ↦ γ.1.val) :=
    fun _ _ h ↦ Subtype.ext (Units.ext h)
  refine Set.Finite.of_finite_image (hmat_fin.subset ?_) hinj.injOn
  rintro _ ⟨γ, ⟨h_out, h_in⟩, rfl⟩ i _ j _
  refine ⟨fun u ↦ ?_, fun τ ↦ ?_⟩
  · rw [map_mul]
    by_cases hu : u ∈ S
    · have hval_pi : u.intValuation (π u) ≤ WithZero.exp (-1 : ℤ) :=
        (u.intValuation_le_pow_iff_mem (π u) 1).mpr (by simpa using hπ_mem u)
      have hval_pow : u.intValuation (π u ^ m u) ≤ WithZero.exp (-(m u : ℤ)) :=
        (map_pow u.intValuation (π u) (m u)).trans_le
          ((pow_le_pow_left' hval_pi (m u)).trans_eq (by rw [← WithZero.exp_nsmul]; simp))
      have hval_d : u.valuation E (algebraMap (𝓞 E) E d) ≤ WithZero.exp (-(m u : ℤ)) := by
        rw [u.valuation_of_algebraMap]; dsimp only [d]
        rw [map_prod, ← Finset.mul_prod_erase S _ hu]
        exact (mul_le_mul' hval_pow
          (Finset.prod_le_one fun _ _ ↦ u.intValuation_le_one _)).trans_eq (mul_one _)
      exact (mul_le_mul' hval_d (h_in u hu i j)).trans_eq
        (by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero])
    · exact (mul_le_mul' (u.valuation_le_one d) (h_out u hu i j)).trans_eq (one_mul 1)
  · rw [map_mul, Complex.norm_mul]
    exact mul_le_mul (norm_embedding_le_house _ τ) (hB γ τ i j) (norm_nonneg _) (house_nonneg _)
end ArchimedeanAndFiniteness

/-! ### 2. Adelic Unitary Topology, Discreteness, $L^2$ Extension, and Compact Quotient Haar -/

section AdelicUnitaryAndQuotientHaar
private abbrev KPos (E : Type*) [Field E] := maximalRealSubfield E
private abbrev APos (E : Type*) [Field E] [NumberField E] :=
  AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
private abbrev TAd (E : Type*) [Field E] [NumberField E] :=
  TensorProduct (maximalRealSubfield E) E (APos E)
/-- Canonical $\mathbb{A}_{E^+}$-module topology on $E \otimes_{E^+} \mathbb{A}_{E^+}$. -/
@[expose, instance_reducible]
def cmAdelicTensorTopology (E : Type*) [Field E] [NumberField E] :
    TopologicalSpace (TensorProduct (maximalRealSubfield E) E
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) :=
  @moduleTopology (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) _
    (TensorProduct (maximalRealSubfield E) E
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) _
    (Algebra.TensorProduct.includeRight :
      AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) →ₐ[maximalRealSubfield E]
        TensorProduct (maximalRealSubfield E) E
          (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))).toRingHom.toModule.toSMul
/-- Canonical quotient topology on $\mathrm{U}(J)(E) \backslash \mathrm{U}(J)(\mathbb{A}_{E^+})$. -/
@[expose, instance_reducible]
def cmUnitaryQuotientTopology (E : Type*) [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) :
    TopologicalSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) :=
  let _ := cmAdelicTensorTopology E; inferInstance
/-- Canonical Borel $\sigma$-algebra on $\mathrm{U}(J)(E) \backslash
\mathrm{U}(J)(\mathbb{A}_{E^+})$. -/
@[expose, instance_reducible]
def cmUnitaryQuotientMeasurableSpace (E : Type*) [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) :
    MeasurableSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) :=
  @borel _ (cmUnitaryQuotientTopology E J)
private def cmTensorToAdeleRingEquiv (E : Type*) [Field E] [NumberField E] :
    TAd E ≃+* AdeleRing (𝓞 E) E :=
  (Algebra.TensorProduct.comm (KPos E) E (APos E)).toRingEquiv.trans
    (TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv (KPos E) E).toRingEquiv
private lemma cmTensorToAdeleRingEquiv_tmul {E : Type*} [Field E] [NumberField E]
    (x : E) (a : APos E) :
    cmTensorToAdeleRingEquiv E (x ⊗ₜ[KPos E] a) =
      adeleExtension (𝓞 (KPos E)) (KPos E) (𝓞 E) E a * algebraMap E (AdeleRing (𝓞 E) E) x :=
  (AlgHom.congr_fun (adeleBaseChangeAlgEquiv_toAlgHom (KPos E) E) (a ⊗ₜ x)).trans
    (adeleBaseChangeHom_tmul (KPos E) E a x)
private lemma cmTensorToAdeleRingEquiv_includeLeft {E : Type*} [Field E] [NumberField E] (x : E) :
    cmTensorToAdeleRingEquiv E ((Algebra.TensorProduct.includeLeft : E →ₐ[KPos E] TAd E) x) =
      algebraMap E (AdeleRing (𝓞 E) E) x := by
  change cmTensorToAdeleRingEquiv E (x ⊗ₜ 1) = _
  rw [cmTensorToAdeleRingEquiv_tmul, map_one, one_mul]
private lemma cmTensorToAdeleRingEquiv_star {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (z : TAd E) :
    cmTensorToAdeleRingEquiv E ((cmTensorStarRing E (APos E)).star z) =
      adeleGaloisAction (KPos E) E (IsCMField.complexConj E) (cmTensorToAdeleRingEquiv E z) := by
  let _ : StarRing (TAd E) := cmTensorStarRing E (APos E)
  change cmTensorToAdeleRingEquiv E (star z) = _
  induction z using TensorProduct.inductionOn with
  | tmul x a =>
    change cmTensorToAdeleRingEquiv E (IsCMField.complexConj E x ⊗ₜ a) = _
    rw [cmTensorToAdeleRingEquiv_tmul, cmTensorToAdeleRingEquiv_tmul, map_mul,
      adeleGaloisAction_adeleExtension, adeleGaloisAction_algebraMap]
  | add u v ihu ihv => rw [star_add, map_add, ihu, ihv, ← map_add, ← map_add]
private def cmTensorToAdeleHomeomorph (E : Type*) [Field E] [NumberField E] :
    @Homeomorph (TAd E) (AdeleRing (𝓞 E) E) (cmAdelicTensorTopology E) inferInstance := by
  let alg₁ : Algebra (APos E) (TAd E) :=
    (Algebra.TensorProduct.includeRight : APos E →ₐ[KPos E] TAd E).toRingHom.toAlgebra
  let _ : Module (APos E) (TAd E) := alg₁.toModule
  let _ : TopologicalSpace (TAd E) := cmAdelicTensorTopology E
  have _ : IsModuleTopology (APos E) (TAd E) := ⟨rfl⟩
  let _ : TopologicalSpace (AdeleRing (𝓞 (KPos E)) (KPos E) ⊗[KPos E] E) :=
    moduleTopology (AdeleRing (𝓞 (KPos E)) (KPos E)) _
  have _ : IsModuleTopology (AdeleRing (𝓞 (KPos E)) (KPos E))
      (AdeleRing (𝓞 (KPos E)) (KPos E) ⊗[KPos E] E) := ⟨rfl⟩
  let e_lin : TAd E ≃ₗ[APos E] (AdeleRing (𝓞 (KPos E)) (KPos E) ⊗[KPos E] E) :=
    { toFun := Algebra.TensorProduct.comm (KPos E) E (APos E)
      map_add' := map_add _
      map_smul' := fun a z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul x b =>
          change Algebra.TensorProduct.comm (KPos E) E (APos E) ((1 ⊗ₜ a) * (x ⊗ₜ b)) =
            a • (b ⊗ₜ x)
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          change (a * b) ⊗ₜ x = a • (b ⊗ₜ x); rw [TensorProduct.smul_tmul', smul_eq_mul]
        | add u v ihu ihv =>
          rw [smul_add, map_add, ihu, ihv, RingHom.id_apply, ← smul_add, ← map_add]
      invFun := (Algebra.TensorProduct.comm (KPos E) E (APos E)).symm
      left_inv := (Algebra.TensorProduct.comm (KPos E) E (APos E)).left_inv
      right_inv := (Algebra.TensorProduct.comm (KPos E) E (APos E)).right_inv }
  exact e_lin.toContinuousLinearEquivOfIsModuleTopology.toHomeomorph.trans
    (TauCeti.GlobalNumberFields.adeleBaseChangeEquiv (KPos E) E).toHomeomorph
private lemma cmTensorToAdeleHomeomorph_apply {E : Type*} [Field E] [NumberField E] (z : TAd E) :
    cmTensorToAdeleHomeomorph E z = cmTensorToAdeleRingEquiv E z := by
  let _ : TopologicalSpace (AdeleRing (𝓞 (KPos E)) (KPos E) ⊗[KPos E] E) :=
    moduleTopology (AdeleRing (𝓞 (KPos E)) (KPos E)) _
  have _ : IsModuleTopology (AdeleRing (𝓞 (KPos E)) (KPos E))
      (AdeleRing (𝓞 (KPos E)) (KPos E) ⊗[KPos E] E) := ⟨rfl⟩
  simp [cmTensorToAdeleHomeomorph, cmTensorToAdeleRingEquiv]; rfl
/-- Injectivity of the rational unitary embedding `cmRatToAdelicU J`. -/
theorem cmRatToAdelicU_injective {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) : Function.Injective (cmRatToAdelicU J) := by
  intro γ₁ γ₂ h
  apply Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
  have hij := congrArg (cmTensorToAdeleRingEquiv E) (congrArg (fun u ↦ u.1.val i j) h)
  change cmTensorToAdeleRingEquiv E
      ((Algebra.TensorProduct.includeLeft : E →ₐ[KPos E] TAd E) (γ₁.1.val i j)) =
    cmTensorToAdeleRingEquiv E
      ((Algebra.TensorProduct.includeLeft : E →ₐ[KPos E] TAd E) (γ₂.1.val i j)) at hij
  rw [cmTensorToAdeleRingEquiv_includeLeft, cmTensorToAdeleRingEquiv_includeLeft] at hij
  exact AdeleRing.algebraMap_injective (𝓞 E) E hij
private lemma isTopologicalRing_cmAdelicTensor (E : Type*) [Field E] [NumberField E] :
    @IsTopologicalRing (TAd E) (cmAdelicTensorTopology E) _ := by
  let _ := cmAdelicTensorTopology E
  let h := cmTensorToAdeleHomeomorph E
  have h_eq : (h : TAd E → AdeleRing (𝓞 E) E) = cmTensorToAdeleRingEquiv E :=
    funext cmTensorToAdeleHomeomorph_apply
  refine { continuous_add := h.isInducing.continuous_iff.mpr ?_
           continuous_mul := h.isInducing.continuous_iff.mpr ?_
           continuous_neg := h.isInducing.continuous_iff.mpr ?_ }
  · rw [show h ∘ (fun p : TAd E × TAd E ↦ p.1 + p.2) = fun p ↦ h p.1 + h p.2 from
      funext fun p ↦ by simp only [Function.comp_apply, h_eq, map_add]]
    exact (h.continuous.comp continuous_fst).add (h.continuous.comp continuous_snd)
  · rw [show h ∘ (fun p : TAd E × TAd E ↦ p.1 * p.2) = fun p ↦ h p.1 * h p.2 from
      funext fun p ↦ by simp only [Function.comp_apply, h_eq, map_mul]]
    exact (h.continuous.comp continuous_fst).mul (h.continuous.comp continuous_snd)
  · rw [show h ∘ Neg.neg = fun x : TAd E ↦ -h x from
      funext fun x ↦ by simp only [Function.comp_apply, h_eq, map_neg]]
    exact h.continuous.neg
private lemma continuous_cmTensorStar (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    @Continuous _ _ (cmAdelicTensorTopology E) (cmAdelicTensorTopology E)
      (cmTensorStarRing E (APos E)).star := by
  let _ := cmAdelicTensorTopology E
  let h := cmTensorToAdeleHomeomorph E
  have hcomp : (cmTensorStarRing E (APos E)).star =
      h.symm ∘ adeleGaloisAction (KPos E) E (IsCMField.complexConj E) ∘ h := by
    ext z; apply h.injective
    rw [Function.comp_apply, Function.comp_apply, Homeomorph.apply_symm_apply,
      cmTensorToAdeleHomeomorph_apply, cmTensorToAdeleHomeomorph_apply]
    exact cmTensorToAdeleRingEquiv_star z
  rw [hcomp]
  exact h.symm.continuous.comp
    ((continuous_adeleGaloisAction (KPos E) E (IsCMField.complexConj E)).comp h.continuous)
private lemma isClosed_cmAdelicUnitary (E : Type*) [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) :
    let _ := cmAdelicTensorTopology E
    IsClosed (cmUnitaryGroup E J (APos E) : Set (GL (Fin n) (TAd E))) := by
  let _ := cmAdelicTensorTopology E
  have _ : IsTopologicalRing (TAd E) := isTopologicalRing_cmAdelicTensor E
  have _ : T2Space (TAd E) := (cmTensorToAdeleHomeomorph E).symm.t2Space
  let _ : StarRing (TAd E) := cmTensorStarRing E _
  let J_ad := J.map (Algebra.TensorProduct.includeLeft : E →ₐ[KPos E] TAd E).toRingHom
  have hstar_cont : Continuous (fun M : Matrix (Fin n) (Fin n) (TAd E) ↦ Mᴴ) :=
    continuous_matrix fun i j ↦ (continuous_cmTensorStar E).comp
      (((continuous_apply i).comp (continuous_apply (A := fun _ : Fin n ↦ Fin n → TAd E) j)))
  rw [show (cmUnitaryGroup E J (APos E) : Set (GL (Fin n) (TAd E))) =
      {g : GL (Fin n) (TAd E) | g.val * J_ad * (g.val)ᴴ = J_ad} from
    Set.ext fun _ ↦ UnitarySimilitude.mem_U_iff]
  have _ : T2Space (Matrix (Fin n) (Fin n) (TAd E)) :=
    inferInstanceAs (T2Space (Fin n → Fin n → TAd E))
  exact isClosed_eq
    (((Units.continuous_val.matrix_mul continuous_const).matrix_mul
      (hstar_cont.comp Units.continuous_val))) continuous_const
/-- **Topological Group Structure on $\mathrm{U}(J)(\mathbb{A}_{E^+})$**. -/
theorem isTopologicalGroup_cmAdelicUnitary (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    let _ := cmAdelicTensorTopology E
    IsTopologicalGroup (cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) := by
  let _ := cmAdelicTensorTopology E
  have _ := isTopologicalRing_cmAdelicTensor E
  exact inferInstance
/-- **Hausdorff Separation (`T2Space`) on $\mathrm{U}(J)(\mathbb{A}_{E^+})$**. -/
theorem t2Space_cmAdelicUnitary (E : Type*) [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) :
    let _ := cmAdelicTensorTopology E
    T2Space (cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) := by
  let _ := cmAdelicTensorTopology E
  have _ : T2Space (TAd E) := (cmTensorToAdeleHomeomorph E).symm.t2Space
  have _ : T2Space (Matrix (Fin n) (Fin n) (TAd E)) :=
    inferInstanceAs (T2Space (Fin n → Fin n → TAd E))
  have _ : T2Space (Matrix (Fin n) (Fin n) (TAd E))ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.t2Space
  have _ : T2Space (GL (Fin n) (TAd E)) := Units.isEmbedding_embedProduct.t2Space
  exact IsEmbedding.subtypeVal.t2Space
/-- **Local Compactness of $\mathrm{U}(J)(\mathbb{A}_{E^+})$**. -/
theorem locallyCompactSpace_cmAdelicUnitary (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    let _ := cmAdelicTensorTopology E
    LocallyCompactSpace (cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) := by
  let _ := cmAdelicTensorTopology E
  have _ : IsTopologicalRing (TAd E) := isTopologicalRing_cmAdelicTensor E
  have _ : ∀ v : HeightOneSpectrum (𝓞 E), Finite (𝓞 E ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have _ : LocallyCompactSpace (AdeleRing (𝓞 E) E) := inferInstance
  have _ : LocallyCompactSpace (TAd E) :=
    (cmTensorToAdeleHomeomorph E).isClosedEmbedding.locallyCompactSpace
  have _ : T2Space (TAd E) := (cmTensorToAdeleHomeomorph E).symm.t2Space
  have _ : T1Space (Matrix (Fin n) (Fin n) (TAd E)) :=
    inferInstanceAs (T1Space (Fin n → Fin n → TAd E))
  have _ : LocallyCompactSpace (Matrix (Fin n) (Fin n) (TAd E)) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → TAd E))
  have _ : LocallyCompactSpace (GL (Fin n) (TAd E)) :=
    Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  exact (isClosed_cmAdelicUnitary E J).locallyCompactSpace
/-- **Second-Countability of $\mathrm{U}(J)(\mathbb{A}_{E^+})$**. -/
theorem secondCountableTopology_cmAdelicUnitary (E : Type*) [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    let _ := cmAdelicTensorTopology E
    SecondCountableTopology (cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) := by
  let _ := cmAdelicTensorTopology E
  have _ : SecondCountableTopology (TAd E) :=
    (cmTensorToAdeleHomeomorph E).isInducing.secondCountableTopology
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) (TAd E)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → TAd E))
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) (TAd E))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  have _ : SecondCountableTopology (GL (Fin n) (TAd E)) :=
    Units.isInducing_embedProduct.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology
/-- **Polish Space Structure on $\mathrm{U}(J)(\mathbb{A}_{E^+})$**. -/
theorem polishSpace_cmAdelicUnitary (E : Type*) [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) :
    let _ := cmAdelicTensorTopology E
    PolishSpace (cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) := by
  let _ := cmAdelicTensorTopology E
  have _ : T2Space (cmUnitaryGroup E J (APos E)) := t2Space_cmAdelicUnitary E J
  have _ : LocallyCompactSpace (cmUnitaryGroup E J (APos E)) :=
    locallyCompactSpace_cmAdelicUnitary E J
  have _ : SecondCountableTopology (cmUnitaryGroup E J (APos E)) :=
    secondCountableTopology_cmAdelicUnitary E J
  exact TopologicalSpace.polishSpace_of_locallyCompact_secondCountable _
/-- **Discreteness of the Rational Unitary Subgroup $\mathrm{U}(J)(E) \subset
\mathrm{U}(J)(\mathbb{A}_{E^+})$**. -/
theorem discreteTopology_range_cmRatToAdelicU (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    let _ := cmAdelicTensorTopology E; DiscreteTopology (cmRatToAdelicU J).range := by
  let _ := cmAdelicTensorTopology E
  have _ := isTopologicalRing_cmAdelicTensor E
  have _ : IsTopologicalGroup (cmUnitaryGroup E J (APos E)) :=
    isTopologicalGroup_cmAdelicUnitary E J
  have _ : DiscreteTopology (AdeleRing.principalSubgroup (𝓞 E) E) :=
    TauCeti.GlobalNumberFields.discreteTopology_principalSubgroup E
  obtain ⟨U₀, hU₀_open, hU₀_zero⟩ := isOpen_induced_iff.mp
    (isOpen_discrete ({(0 : AdeleRing.principalSubgroup (𝓞 E) E)} : Set _))
  have h0U₀ : (0 : AdeleRing (𝓞 E) E) ∈ U₀ := by
    change (0 : AdeleRing.principalSubgroup (𝓞 E) E) ∈ Subtype.val ⁻¹' U₀; simp [hU₀_zero]
  have halg_zero (x : E) (hx : algebraMap E (AdeleRing (𝓞 E) E) x ∈ U₀) : x = 0 := by
    have hpx : (⟨algebraMap E _ x, ⟨x, rfl⟩⟩ : AdeleRing.principalSubgroup (𝓞 E) E) ∈
        Subtype.val ⁻¹' U₀ := hx
    rw [hU₀_zero, Set.mem_singleton_iff, Subtype.ext_iff] at hpx
    exact AdeleRing.algebraMap_injective (𝓞 E) E (by simpa using hpx)
  let h_homeo := cmTensorToAdeleHomeomorph E
  let W : Set (cmUnitaryGroup E J (APos E)) :=
    ⋂ i : Fin n, ⋂ j : Fin n,
      {g | h_homeo (g.1.val i j - (1 : Matrix (Fin n) (Fin n) (TAd E)) i j) ∈ U₀}
  have hW_open : IsOpen W := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    hU₀_open.preimage (h_homeo.continuous.comp
      ((((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j).sub
        continuous_const)))
  rw [discreteTopology_iff_isOpen_singleton_one]
  convert hW_open.preimage continuous_subtype_val
  ext ⟨g, hg⟩; simp only [Set.mem_singleton_iff, Set.mem_preimage]
  refine ⟨?_, fun hgW ↦ ?_⟩
  · rintro h1; rw [Subtype.ext_iff] at h1; dsimp only at h1; subst h1
    simp only [W, Set.mem_iInter, Set.mem_ofPred_eq]; intro i j
    change h_homeo ((1 : Matrix (Fin n) (Fin n) (TAd E)) i j -
      (1 : Matrix (Fin n) (Fin n) (TAd E)) i j) ∈ U₀
    rwa [cmTensorToAdeleHomeomorph_apply, sub_self, map_zero]
  · obtain ⟨γ, rfl⟩ := hg
    simp only [W, Set.mem_iInter, Set.mem_ofPred_eq] at hgW
    have hγ1 : γ = 1 := Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
      have hmem := hgW i j
      let inc := (Algebra.TensorProduct.includeLeft : E →ₐ[KPos E] TAd E)
      have h1 : (cmRatToAdelicU J γ).1.val i j - (1 : Matrix (Fin n) (Fin n) (TAd E)) i j =
          inc (γ.1.val i j - (1 : Matrix (Fin n) (Fin n) E) i j) := by
        rw [map_sub]; congr 1
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      rw [cmTensorToAdeleHomeomorph_apply, h1, cmTensorToAdeleRingEquiv_includeLeft] at hmem
      exact sub_eq_zero.mp (halg_zero _ hmem)
    subst hγ1; exact Subtype.ext (map_one _)
/-- **Finiteness of Compact-Level Rational Unitary Points**. -/
theorem finite_ratUnitary_preimage_of_isCompact {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    let _ := cmAdelicTensorTopology E
    ∀ {K : Set (cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)))},
      IsCompact K → {γ : UnitarySimilitude.U J | cmRatToAdelicU J γ ∈ K}.Finite := by
  dsimp only; let _ := cmAdelicTensorTopology E; intro K hK
  have _ : IsTopologicalGroup _ := isTopologicalGroup_cmAdelicUnitary E J
  have ht2 : T2Space _ := t2Space_cmAdelicUnitary E J
  have _ : T1Space _ := @T2Space.t1Space _ _ ht2
  have _ : DiscreteTopology (cmRatToAdelicU J).range := discreteTopology_range_cmRatToAdelicU E J
  have hK_inter : IsCompact (K ∩ (cmRatToAdelicU J).range) :=
    hK.inter_right Subgroup.isClosed_of_discreteTopology
  have hS_comp : IsCompact (Subtype.val ⁻¹' K : Set (cmRatToAdelicU J).range) :=
    IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      convert hK_inter using 1; ext x
      exact ⟨fun ⟨y, hyK, hyx⟩ ↦ hyx ▸ ⟨hyK, y.2⟩, fun ⟨hxK, hxr⟩ ↦ ⟨⟨x, hxr⟩, hxK, rfl⟩⟩)
  let f : UnitarySimilitude.U J → (cmRatToAdelicU J).range := fun γ ↦ ⟨cmRatToAdelicU J γ, γ, rfl⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    cmRatToAdelicU_injective J (congrArg Subtype.val h)
  change (f ⁻¹' (Subtype.val ⁻¹' K)).Finite
  exact hS_comp.finite_of_discrete.preimage hf_inj.injOn
/-- Left invariance of $g \mapsto \|\phi(g)\|^2$ under `(cmRatToAdelicU J).range`. -/
theorem isLeftSubgroupInvariant_normSq_of_cmRatInvariant {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    {φ : cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) → ℂ}
    (hφ : ∀ (γ : UnitarySimilitude.U J) g, φ (cmRatToAdelicU J γ * g) = φ g) :
    AutomorphicForm.IsLeftSubgroupInvariant (cmRatToAdelicU J).range φ ∧
      AutomorphicForm.IsLeftSubgroupInvariant (cmRatToAdelicU J).range
        (fun g ↦ (‖φ g‖ ^ 2 : ℝ)) := by
  have h1 : AutomorphicForm.IsLeftSubgroupInvariant (cmRatToAdelicU J).range φ := by
    rintro _ ⟨γ, rfl⟩ g; exact hφ γ g
  exact ⟨h1, fun h hh g ↦ by dsimp only; rw [h1 h hh g]⟩

section QuotientL2Extension
variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
  [MeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)]
  [OpensMeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)]
  (μU : Measure (AutomorphicForm.RightCosetQuotient Γ))
  {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] {W : Submodule ℂ H₀}
private lemma memLp_two_leftCosetEval (ι : W →ₗ[ℂ] (G → ℂ)) {C : ℝ} (hC : 0 < C)
    (hcont : ∀ w : W, Continuous (ι w))
    (hinv : ∀ w : W, AutomorphicForm.IsLeftSubgroupInvariant Γ (ι w))
    (hL2 : ∀ w : W,
      (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂μU) = C * ‖w.1‖ ^ 2)
    (w : W) : MemLp (AutomorphicForm.leftCosetEval Γ (ι w)) 2 μU := by
  let _ : Setoid G := QuotientGroup.rightRel Γ
  have hinv_sq : AutomorphicForm.IsLeftSubgroupInvariant Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) :=
    fun h hh g ↦ by dsimp only; rw [hinv w h hh g]
  have heval_sq : AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) =
      fun z ↦ ‖AutomorphicForm.leftCosetEval Γ (ι w) z‖ ^ 2 :=
    funext fun z ↦ Quotient.inductionOn z fun g ↦ by
      rw [AutomorphicForm.leftCosetEval_mk hinv_sq, AutomorphicForm.leftCosetEval_mk (hinv w)]
  have hφ_cont : Continuous (AutomorphicForm.leftCosetEval Γ (ι w)) :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr (by
      rw [show AutomorphicForm.leftCosetEval Γ (ι w) ∘ Quotient.mk' = ι w from
        funext (AutomorphicForm.leftCosetEval_mk (hinv w))]
      exact hcont w)
  by_cases hw0 : w = 0
  · subst hw0; rw [map_zero, AutomorphicForm.leftCosetEval_zero Γ]; exact MemLp.zero
  · have hw1 : w.1 ≠ 0 := fun h0 ↦ hw0 (Subtype.ext h0)
    have hpos : 0 < C * ‖w.1‖ ^ 2 := mul_pos hC (sq_pos_of_pos (norm_pos_iff.mpr hw1))
    have hint : Integrable (fun z ↦ ‖AutomorphicForm.leftCosetEval Γ (ι w) z‖ ^ 2) μU := by
      rw [← heval_sq]; by_contra hnot; linarith [MeasureTheory.integral_undef hnot, hL2 w]
    exact (memLp_two_iff_integrable_sq_norm hφ_cont.aestronglyMeasurable).mpr hint
private def subspaceToQuotientL2 (ι : W →ₗ[ℂ] (G → ℂ)) {C : ℝ} (hC : 0 < C)
    (hcont : ∀ w : W, Continuous (ι w))
    (hinv : ∀ w : W, AutomorphicForm.IsLeftSubgroupInvariant Γ (ι w))
    (hL2 : ∀ w : W,
      (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂μU) = C * ‖w.1‖ ^ 2) :
    W →ₗ[ℂ] Lp ℂ 2 μU where
  toFun w := ((Real.sqrt C : ℂ))⁻¹ •
    (memLp_two_leftCosetEval Γ μU ι hC hcont hinv hL2 w).toLp
      (AutomorphicForm.leftCosetEval Γ (ι w))
  map_add' w₁ w₂ := by
    rw [← smul_add]; congr 1
    have hadd : AutomorphicForm.leftCosetEval Γ (ι (w₁ + w₂)) =
        AutomorphicForm.leftCosetEval Γ (ι w₁) + AutomorphicForm.leftCosetEval Γ (ι w₂) :=
      funext fun z ↦ Quotient.inductionOn z fun g ↦ by
        rw [AutomorphicForm.leftCosetEval_mk (hinv (w₁ + w₂)), Pi.add_apply,
          AutomorphicForm.leftCosetEval_mk (hinv w₁), AutomorphicForm.leftCosetEval_mk (hinv w₂),
          map_add, Pi.add_apply]
    exact (MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq hadd)).trans (MemLp.toLp_add _ _)
  map_smul' c w := by
    rw [RingHom.id_apply, smul_comm c ((Real.sqrt C : ℂ))⁻¹]; congr 1
    have hsmul : AutomorphicForm.leftCosetEval Γ (ι (c • w)) =
        c • AutomorphicForm.leftCosetEval Γ (ι w) :=
      funext fun z ↦ Quotient.inductionOn z fun g ↦ by
        rw [AutomorphicForm.leftCosetEval_mk (hinv (c • w)), Pi.smul_apply,
          AutomorphicForm.leftCosetEval_mk (hinv w), map_smul, Pi.smul_apply]
    exact (MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq hsmul)).trans
      (MemLp.toLp_const_smul c _)
private lemma norm_subspaceToQuotientL2 (ι : W →ₗ[ℂ] (G → ℂ)) {C : ℝ} (hC : 0 < C)
    (hcont : ∀ w : W, Continuous (ι w))
    (hinv : ∀ w : W, AutomorphicForm.IsLeftSubgroupInvariant Γ (ι w))
    (hL2 : ∀ w : W,
      (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂μU) = C * ‖w.1‖ ^ 2)
    (w : W) : ‖subspaceToQuotientL2 Γ μU ι hC hcont hinv hL2 w‖ = ‖w.1‖ := by
  let hm := memLp_two_leftCosetEval Γ μU ι hC hcont hinv hL2 w
  let fLp : Lp ℂ 2 μU := hm.toLp (AutomorphicForm.leftCosetEval Γ (ι w))
  have hinv_sq : AutomorphicForm.IsLeftSubgroupInvariant Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) :=
    fun h hh g ↦ by dsimp only; rw [hinv w h hh g]
  have hfLp_sq : ‖fLp‖ ^ 2 = C * ‖w.1‖ ^ 2 := by
    have hre : ‖fLp‖ ^ 2 = (⟪fLp, fLp⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      change ‖fLp‖ ^ 2 = ((‖fLp‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre, L2.inner_def]
    have hae : (fun z ↦ ⟪fLp z, fLp z⟫_ℂ) =ᵐ[μU]
        fun z ↦ ((AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z : ℝ) : ℂ) := by
      refine hm.coeFn_toLp.mono fun z hz ↦ ?_
      dsimp only [fLp]; rw [hz, inner_self_eq_norm_sq_to_K]
      change ((‖AutomorphicForm.leftCosetEval Γ (ι w) z‖ : ℂ) ^ 2) =
        ((AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z : ℝ) : ℂ)
      rw [← Complex.ofReal_pow]; congr 1
      exact Quotient.inductionOn z fun g ↦ by
        rw [AutomorphicForm.leftCosetEval_mk hinv_sq, AutomorphicForm.leftCosetEval_mk (hinv w)]
    rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_re, hL2 w]
  have hfLp_norm : ‖fLp‖ = Real.sqrt C * ‖w.1‖ := by
    have hsq_rhs : (Real.sqrt C * ‖w.1‖) ^ 2 = C * ‖w.1‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hC.le]
    nlinarith [norm_nonneg fLp, mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg w.1),
      sq_eq_sq₀ (norm_nonneg fLp) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg w.1))]
  change ‖((Real.sqrt C : ℂ))⁻¹ • fLp‖ = ‖w.1‖
  have hsqrt_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, hfLp_norm,
    inv_mul_cancel_left₀ hsqrt_pos.ne']
/-- **Continuous Linear Isometric Extension to Quotient $L^2(\Gamma \backslash G, \mu_U)$**. -/
def extendIsometryToQuotientL2 (hdense : Dense (W : Set H₀)) (ι : W →ₗ[ℂ] (G → ℂ)) {C : ℝ}
    (hC : 0 < C) (hcont : ∀ w : W, Continuous (ι w))
    (hinv : ∀ w : W, AutomorphicForm.IsLeftSubgroupInvariant Γ (ι w))
    (hL2 : ∀ w : W,
      (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂μU) = C * ‖w.1‖ ^ 2) :
    H₀ →ₗᵢ[ℂ] Lp ℂ 2 μU :=
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := fact_one_le_two_ennreal
  (subspaceToQuotientL2 Γ μU ι hC hcont hinv hL2).extendOfIsometry (e := W.subtype)
    (by rwa [DenseRange, Submodule.coe_subtype, Subtype.range_coe])
    (norm_subspaceToQuotientL2 Γ μU ι hC hcont hinv hL2)
/-- Evaluation of `extendIsometryToQuotientL2` on elements $w \in W$. -/
theorem coeFn_extendIsometryToQuotientL2_subspace (hdense : Dense (W : Set H₀))
    (ι : W →ₗ[ℂ] (G → ℂ)) {C : ℝ} (hC : 0 < C) (hcont : ∀ w : W, Continuous (ι w))
    (hinv : ∀ w : W, AutomorphicForm.IsLeftSubgroupInvariant Γ (ι w))
    (hL2 : ∀ w : W,
      (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂μU) = C * ‖w.1‖ ^ 2)
    (w : W) :
    (extendIsometryToQuotientL2 Γ μU hdense ι hC hcont hinv hL2 w.1 :
      AutomorphicForm.RightCosetQuotient Γ → ℂ) =ᵐ[μU]
      fun z ↦ ((Real.sqrt C : ℂ))⁻¹ * AutomorphicForm.leftCosetEval Γ (ι w) z := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := fact_one_le_two_ennreal
  have heq : extendIsometryToQuotientL2 Γ μU hdense ι hC hcont hinv hL2 (W.subtype w) =
      subspaceToQuotientL2 Γ μU ι hC hcont hinv hL2 w :=
    LinearMap.extendOfIsometry_eq (subspaceToQuotientL2 Γ μU ι hC hcont hinv hL2)
      (by rwa [DenseRange, Submodule.coe_subtype, Subtype.range_coe])
      (norm_subspaceToQuotientL2 Γ μU ι hC hcont hinv hL2) w
  change (extendIsometryToQuotientL2 Γ μU hdense ι hC hcont hinv hL2 (W.subtype w) :
    AutomorphicForm.RightCosetQuotient Γ → ℂ) =ᵐ[μU] _
  rw [heq]
  exact (Lp.coeFn_smul _ _).trans
    ((memLp_two_leftCosetEval Γ μU ι hC hcont hinv hL2 w).coeFn_toLp.mono fun z hz ↦ by simp [hz])
end QuotientL2Extension

/-- **Normalized Right-Invariant Borel Haar Probability Measure on Quotients of Compact Groups**. -/
def compactGroupCosetProbMeasure {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (Γ : Subgroup G)
    [MeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)] :
    Measure (AutomorphicForm.RightCosetQuotient Γ) :=
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  (TauCeti.haarProb G).map (Quotient.mk (QuotientGroup.rightRel Γ))
/-- `compactGroupCosetProbMeasure Γ` is a right-$G$-invariant, open-positive probability measure. -/
theorem isRightInvariantProb_compactGroupCosetProbMeasure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (Γ : Subgroup G)
    [MeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)]
    [BorelSpace (AutomorphicForm.RightCosetQuotient Γ)] :
    IsProbabilityMeasure (compactGroupCosetProbMeasure Γ) ∧
      Measure.IsOpenPosMeasure (compactGroupCosetProbMeasure Γ) ∧
      AutomorphicForm.IsRightInvariantCosetMeasure Γ (compactGroupCosetProbMeasure Γ) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : Setoid G := QuotientGroup.rightRel Γ
  have hmk_cont : Continuous (Quotient.mk (QuotientGroup.rightRel Γ)) := continuous_quot_mk
  have hmk_meas : Measurable (Quotient.mk (QuotientGroup.rightRel Γ)) := hmk_cont.measurable
  refine ⟨⟨by
    unfold compactGroupCosetProbMeasure
    rw [Measure.map_apply hmk_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    hmk_cont.isOpenPosMeasure_map Quotient.mk_surjective, fun g₀ ↦ ?_⟩
  have hrm_meas : Measurable (AutomorphicForm.rightMulCoset Γ g₀) :=
    (isQuotientMap_quotient_mk'.continuous_iff.mpr
      (hmk_cont.comp (continuous_mul_const g₀))).measurable
  have hcomp : AutomorphicForm.rightMulCoset Γ g₀ ∘ Quotient.mk (QuotientGroup.rightRel Γ) =
      Quotient.mk (QuotientGroup.rightRel Γ) ∘ (· * g₀) := funext fun _ ↦ rfl
  unfold compactGroupCosetProbMeasure
  rw [Measure.map_map hrm_meas hmk_meas, hcomp,
    ← Measure.map_map hmk_meas (measurable_mul_const g₀),
    MeasureTheory.map_mul_right_eq_self (TauCeti.haarProb G) g₀]
/-- **Normalized Right-Invariant Borel Haar Probability Measure on Compact Normal Quotients**. -/
def compactNormalCosetProbMeasure {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) [Γ.Normal] [T2Space (AutomorphicForm.RightCosetQuotient Γ)]
    [CompactSpace (AutomorphicForm.RightCosetQuotient Γ)]
    [MeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)] :
    Measure (AutomorphicForm.RightCosetQuotient Γ) :=
  let e : AutomorphicForm.RightCosetQuotient Γ ≃ₜ G ⧸ Γ :=
    Dynamics.rightCosetHomeomorphQuotient Γ
  have _ : T2Space (G ⧸ Γ) := e.t2Space
  have _ : CompactSpace (G ⧸ Γ) := e.compactSpace
  let _ : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  have _ : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  (TauCeti.haarProb (G ⧸ Γ)).map e.symm
/-- `compactNormalCosetProbMeasure Γ` is a right-$G$-invariant, open-positive probability
measure. -/
theorem isRightInvariantProb_compactNormalCosetProbMeasure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G) [Γ.Normal]
    [T2Space (AutomorphicForm.RightCosetQuotient Γ)]
    [CompactSpace (AutomorphicForm.RightCosetQuotient Γ)]
    [MeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)]
    [BorelSpace (AutomorphicForm.RightCosetQuotient Γ)] :
    IsProbabilityMeasure (compactNormalCosetProbMeasure Γ) ∧
      Measure.IsOpenPosMeasure (compactNormalCosetProbMeasure Γ) ∧
      AutomorphicForm.IsRightInvariantCosetMeasure Γ (compactNormalCosetProbMeasure Γ) := by
  let e : AutomorphicForm.RightCosetQuotient Γ ≃ₜ G ⧸ Γ :=
    Dynamics.rightCosetHomeomorphQuotient Γ
  have _ : T2Space (G ⧸ Γ) := e.t2Space
  have _ : CompactSpace (G ⧸ Γ) := e.compactSpace
  let _ : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  have _ : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  let _ : Setoid G := QuotientGroup.rightRel Γ
  have he_meas : Measurable e.symm := e.symm.continuous.measurable
  have hmk_cont : Continuous (Quotient.mk (QuotientGroup.rightRel Γ)) := continuous_quot_mk
  refine ⟨⟨by
    unfold compactNormalCosetProbMeasure
    rw [Measure.map_apply he_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    e.symm.continuous.isOpenPosMeasure_map e.symm.surjective, fun g₀ ↦ ?_⟩
  have hrm_meas : Measurable (AutomorphicForm.rightMulCoset Γ g₀) :=
    (isQuotientMap_quotient_mk'.continuous_iff.mpr
      (hmk_cont.comp (continuous_mul_const g₀))).measurable
  let q₀ : G ⧸ Γ := QuotientGroup.mk g₀⁻¹
  have hcomp : AutomorphicForm.rightMulCoset Γ g₀ ∘ e.symm = e.symm ∘ (q₀ * ·) := by
    funext q; refine QuotientGroup.induction_on q fun x ↦ e.injective ?_
    rw [Function.comp_apply, Function.comp_apply, Homeomorph.apply_symm_apply]
    have hsymm : e.symm (QuotientGroup.mk x) = Quotient.mk (QuotientGroup.rightRel Γ) x⁻¹ := by
      simp only [e, Dynamics.rightCosetHomeomorphQuotient_symm_apply]; rfl
    rw [hsymm, AutomorphicForm.rightMulCoset_mk]
    simp only [e, Dynamics.rightCosetHomeomorphQuotient_apply]
    change QuotientGroup.mk ((x⁻¹ * g₀)⁻¹) = q₀ * QuotientGroup.mk x
    rw [_root_.mul_inv_rev, inv_inv, QuotientGroup.mk_mul]
  unfold compactNormalCosetProbMeasure
  rw [Measure.map_map hrm_meas he_meas, hcomp,
    ← Measure.map_map he_meas (measurable_const_mul q₀),
    MeasureTheory.map_mul_left_eq_self (TauCeti.haarProb (G ⧸ Γ)) q₀]
private theorem exists_idele_hilbert90_zero {E₀ : Type} [Field E₀] [NumberField E₀]
    [IsCMField E₀] {u : IdeleGroup (𝓞 E₀) E₀}
    (hu : u * (IsCMField.complexConj E₀ • u) = 1) :
    ∃ y : IdeleGroup (𝓞 E₀) E₀, (IsCMField.complexConj E₀ • y) * y⁻¹ = u := by
  classical
  let K₀ := maximalRealSubfield E₀
  let σ : E₀ ≃ₐ[K₀] E₀ := IsCMField.complexConj E₀
  have hg : ∀ τ : E₀ ≃ₐ[K₀] E₀, τ ∈ Subgroup.zpowers σ :=
    fun τ ↦ by rw [IsCMField.zpowers_complexConj_eq_top E₀]; trivial
  let _ : IsCyclic (E₀ ≃ₐ[K₀] E₀) := ⟨σ, fun τ ↦ Subgroup.mem_zpowers_iff.mp (hg τ)⟩
  let _ : CommGroup (E₀ ≃ₐ[K₀] E₀) := IsCyclic.commGroup
  let A := TauCeti.ClassFieldTheory.idelesRep K₀ E₀
  have hρ (τ : E₀ ≃ₐ[K₀] E₀) (x : IdeleGroup (𝓞 E₀) E₀) :
      A.ρ τ ((Additive.ofMul x : Additive (IdeleGroup (𝓞 E₀) E₀))) =
        (Additive.ofMul (τ • x) : Additive (IdeleGroup (𝓞 E₀) E₀)) :=
    Rep.ofMulDistribMulAction_ρ_apply_apply τ x
  have huniv : (Finset.univ : Finset (E₀ ≃ₐ[K₀] E₀)) = {1, σ} := by
    ext τ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg τ)
    rw [← zpow_mod_orderOf, IsCMField.orderOf_complexConj E₀]
    change σ ^ (m % 2) = 1 ∨ σ ^ (m % 2) = σ
    rcases Int.emod_two_eq_zero_or_one m with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  let uA : A := (Additive.ofMul u : Additive (IdeleGroup (𝓞 E₀) E₀))
  have hker : uA ∈ LinearMap.ker A.norm.asHom.hom.toLinearMap := by
    change (∑ τ : E₀ ≃ₐ[K₀] E₀, A.ρ τ) uA = 0
    rw [LinearMap.sum_apply, huniv, Finset.sum_pair (IsCMField.complexConj_ne_one E₀).symm]
    change A.ρ 1 (Additive.ofMul u : Additive (IdeleGroup (𝓞 E₀) E₀)) +
      A.ρ σ (Additive.ofMul u : Additive (IdeleGroup (𝓞 E₀) E₀)) = 0
    rw [hρ 1 u, hρ σ u]
    exact (ofMul_mul (1 • u) (σ • u)).symm.trans (by rw [one_smul, hu, ofMul_one]; rfl)
  have hzero : Rep.FiniteCyclicGroup.groupCohomologyπOdd A σ hg 1 odd_one ⟨uA, hker⟩ = 0 :=
    (inferInstance : Subsingleton (groupCohomology A 1)).elim _ _
  rw [Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff] at hzero
  obtain ⟨z, hz⟩ := hzero
  let y : IdeleGroup (𝓞 E₀) E₀ := @Additive.toMul (IdeleGroup (𝓞 E₀) E₀) z
  have hz_eq : z = (Additive.ofMul y : Additive (IdeleGroup (𝓞 E₀) E₀)) := rfl
  have hz' : A.ρ σ z - z = uA := hz
  rw [hz_eq, hρ σ y] at hz'
  have hsub : (Additive.ofMul (σ • y) : Additive (IdeleGroup (𝓞 E₀) E₀)) - Additive.ofMul y =
      Additive.ofMul u := hz'
  rw [← ofMul_div, div_eq_mul_inv] at hsub
  exact ⟨y, Additive.ofMul.injective hsub⟩
private theorem exists_idele_hilbert90 {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {u : IdeleGroup (𝓞 E) E} (hu : u * (IsCMField.complexConj E • u) = 1) :
    ∃ y : IdeleGroup (𝓞 E) E, (IsCMField.complexConj E • y) * y⁻¹ = u := by
  have _ : Small.{0} E := Module.Finite.small.{0} ℚ E
  let e : Shrink.{0} E ≃+* E := Shrink.ringEquiv E
  let E₀ := Shrink.{0} E
  have _ : NumberField E₀ := NumberField.of_ringEquiv E E₀ e.symm
  have _ : IsTotallyComplex E₀ := ⟨fun w ↦ by
    rw [← NumberField.InfinitePlace.mk_embedding w, NumberField.InfinitePlace.isComplex_mk_iff]
    intro hreal
    have hconj := DFunLike.ext_iff.mp (ComplexEmbedding.isReal_iff.mp hreal)
    exact IsTotallyComplex.complexEmbedding_not_isReal (w.embedding.comp e.symm.toRingHom)
      (ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x ↦ hconj (e.symm x)))⟩
  have _ : Algebra.IsQuadraticExtension (KPos E) E₀ :=
    ⟨(Shrink.algEquiv (KPos E) E).toLinearEquiv.finrank_eq.trans
      (Algebra.IsQuadraticExtension.finrank_eq_two _ E)⟩
  have _ : IsCMField E₀ := IsCMField.ofCMExtension (KPos E) E₀
  have hconj_comm : ∀ x₀ : E₀, e (IsCMField.complexConj E₀ x₀) =
      IsCMField.complexConj E (e x₀) := by
    let φ : E →+* ℂ := Classical.choice inferInstance
    let φ₀ : E₀ →+* ℂ := φ.comp e.toRingHom
    intro x₀; apply φ.injective
    change φ₀ (IsCMField.complexConj E₀ x₀) = φ (IsCMField.complexConj E (e x₀))
    rw [IsCMField.complexEmbedding_complexConj E₀ φ₀ x₀,
      IsCMField.complexEmbedding_complexConj E φ (e x₀)]; rfl
  let Φ : IdeleGroup (𝓞 E₀) E₀ ≃* IdeleGroup (𝓞 E) E :=
    Units.mapEquiv (adeleEquiv E₀ E e).toMulEquiv
  have hΦ_conj (z₀ : IdeleGroup (𝓞 E₀) E₀) :
      Φ (IsCMField.complexConj E₀ • z₀) = IsCMField.complexConj E • Φ z₀ := by
    apply Units.ext
    have hval (w₀ : IdeleGroup (𝓞 E₀) E₀) : ((Φ w₀ : IdeleGroup (𝓞 E) E) : AdeleRing (𝓞 E) E) =
        adeleEquiv E₀ E e w₀ := rfl
    rw [hval, coe_idele_smul, coe_idele_smul, hval, adeleGaloisAction_apply,
      adeleGaloisAction_apply]
    have ht₁ := RingEquiv.congr_fun
      (adeleEquiv_trans E₀ E₀ E (IsCMField.complexConj E₀).toRingEquiv e) (z₀ : AdeleRing (𝓞 E₀) E₀)
    have ht₂ := RingEquiv.congr_fun
      (adeleEquiv_trans E₀ E E e (IsCMField.complexConj E).toRingEquiv) (z₀ : AdeleRing (𝓞 E₀) E₀)
    have hring_eq : (IsCMField.complexConj E₀).toRingEquiv.trans e =
        e.trans (IsCMField.complexConj E).toRingEquiv := RingEquiv.ext hconj_comm
    exact ht₁.trans ((congrArg (fun r ↦ adeleEquiv E₀ E r z₀) hring_eq).trans ht₂.symm)
  obtain ⟨y₀, hy₀⟩ := exists_idele_hilbert90_zero (u := Φ.symm u) (by
    apply Φ.injective; rw [map_mul, map_one, hΦ_conj, Φ.apply_symm_apply]; exact hu)
  exact ⟨Φ y₀, by rw [← hΦ_conj, ← map_inv, ← map_mul, hy₀, Φ.apply_symm_apply]⟩
private theorem exists_normOne_idele_hilbert90 {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {u : IdeleGroup (𝓞 E) E} (hu : u * (IsCMField.complexConj E • u) = 1) :
    ∃ y : IdeleGroup (𝓞 E) E, ideleNorm y = 1 ∧ (IsCMField.complexConj E • y) * y⁻¹ = u := by
  obtain ⟨y₀, hy₀⟩ := exists_idele_hilbert90 hu
  let r : ℝ≥0 := NNReal.sqrt (((ideleNorm y₀)⁻¹ : ℝ≥0ˣ) : ℝ≥0)
  have hr_ne : r ≠ 0 := fun h0 ↦ ((ideleNorm y₀)⁻¹).ne_zero <| by
    have hsq := congrArg (· ^ 2) h0; rwa [NNReal.sq_sqrt, zero_pow two_ne_zero] at hsq
  obtain ⟨c, hc⟩ := ideleNorm_surjective (K := KPos E) (Units.mk0 r hr_ne)
  let y : IdeleGroup (𝓞 E) E := y₀ * ideleExtension (KPos E) E c
  have hnorm_ext : ideleNorm (ideleExtension (KPos E) E c) = (ideleNorm c) ^ 2 := by
    rw [← ideleNorm_ideleNormMap (K := KPos E) (L := E), ideleNormMap_ideleExtension,
      Algebra.IsQuadraticExtension.finrank_eq_two (KPos E) E, map_pow]
  have hy_norm : ideleNorm y = 1 := by
    dsimp only [y]; rw [map_mul, hnorm_ext, hc]
    exact Units.ext (by change (ideleNorm y₀ : ℝ≥0) * r ^ 2 = 1; rw [NNReal.sq_sqrt]; simp)
  have hc_fix : IsCMField.complexConj E • ideleExtension (KPos E) E c =
      ideleExtension (KPos E) E c := Units.ext <| by
    rw [coe_idele_smul, coe_ideleExtension]
    exact adeleGaloisAction_adeleExtension (KPos E) E (IsCMField.complexConj E) c
  refine ⟨y, hy_norm, ?_⟩
  dsimp only [y]; rw [smul_mul', hc_fix, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  exact hy₀
private def glOneMulEquivUnits (R : Type*) [CommRing R] : GL (Fin 1) R ≃* Rˣ where
  toFun g :=
    { val := g.val 0 0
      inv := (g⁻¹ : GL (Fin 1) R).val 0 0
      val_inv := by
        have h := congrFun (congrFun (Units.mul_inv g) 0) 0
        rwa [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h
      inv_val := by
        have h := congrFun (congrFun (Units.inv_mul g) 0) 0
        rwa [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h }
  invFun u := Matrix.GeneralLinearGroup.scalar (Fin 1) u
  left_inv g := Units.ext <| Matrix.ext fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]; rfl
  right_inv _ := Units.ext rfl
  map_mul' g₁ g₂ := Units.ext <| by
    change (g₁.val * g₂.val) 0 0 = g₁.val 0 0 * g₂.val 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_one]
/-- Every rank-$1$ unitary group $\mathrm{U}(J)(R)$ over a commutative `StarRing` is abelian. -/
@[instance_reducible]
def instCommGroupUnitaryFinOne {R : Type*} [CommRing R] [StarRing R]
    (J : Matrix (Fin 1) (Fin 1) R) : CommGroup (UnitarySimilitude.U J) :=
  { (inferInstance : Group (UnitarySimilitude.U J)) with
    mul_comm := fun a b ↦ Subtype.ext <| (glOneMulEquivUnits R).injective <| by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, mul_comm] }
/-- For any invertible $1 \times 1$ matrix $J \in M_1(E)$, `cmUnitaryGroup E J A_pos` equals
`cmUnitaryGroup E 1 A_pos`. -/
theorem cmUnitaryGroup_fin_one_eq_one (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {J : Matrix (Fin 1) (Fin 1) E} (hJ : IsUnit J.det) :
    cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) =
      cmUnitaryGroup E (1 : Matrix (Fin 1) (Fin 1) E)
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) := by
  let inc := (Algebra.TensorProduct.includeLeft : E →ₐ[KPos E] TAd E).toRingHom
  let _ : StarRing (TAd E) := cmTensorStarRing E _
  obtain ⟨uJ, huJ⟩ := (show IsUnit (J 0 0) by simpa [Matrix.det_fin_one] using hJ).map inc
  ext g
  change g ∈ UnitarySimilitude.U (J.map inc) ↔
    g ∈ UnitarySimilitude.U ((1 : Matrix (Fin 1) (Fin 1) E).map inc)
  rw [UnitarySimilitude.mem_U_iff, UnitarySimilitude.mem_U_iff]
  constructor <;> intro hg <;> ext i j <;> rw [Fin.eq_zero i, Fin.eq_zero j]
  · have h0 := congrFun (congrFun hg 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
      Matrix.map_apply] at h0 ⊢
    rw [← huJ] at h0
    have hmul : (g.val 0 0 * star (g.val 0 0)) * (uJ : TAd E) = 1 * (uJ : TAd E) := by
      linear_combination h0
    simpa only [mul_assoc, Units.mul_inv, mul_one, Matrix.one_apply_eq, map_one] using
      congrArg (· * ((uJ⁻¹ : (TAd E)ˣ) : TAd E)) hmul
  · have h0 := congrFun (congrFun hg 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.one_apply_eq, map_one, mul_one] at h0 ⊢
    linear_combination (inc (J 0 0)) * h0
/-- **Unconditional Compactness of the Rank-One Unitary Automorphic Quotient
$\mathrm{U}(J)(E) \backslash \mathrm{U}(J)(\mathbb{A}_{E^+})$**. -/
theorem compactSpace_rankOneUnitaryQuotient (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {J : Matrix (Fin 1) (Fin 1) E} (hJ : IsUnit J.det) :
    let _ := cmAdelicTensorTopology E
    CompactSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) := by
  let _ := cmAdelicTensorTopology E
  have _ := isTopologicalRing_cmAdelicTensor E
  let _ : StarRing (TAd E) := cmTensorStarRing E _
  let σ : E ≃ₐ[KPos E] E := IsCMField.complexConj E
  let h_homeo := cmTensorToAdeleHomeomorph E
  let h_ring := cmTensorToAdeleRingEquiv E
  have h_symm_eq : (h_ring.symm : AdeleRing (𝓞 E) E → TAd E) = h_homeo.symm :=
    funext fun a ↦ h_ring.injective <| by
      rw [h_ring.apply_symm_apply, ← cmTensorToAdeleHomeomorph_apply, h_homeo.apply_symm_apply]
  let toU (y : IdeleGroup (𝓞 E) E) : cmUnitaryGroup E J (APos E) := by
    let u_id : IdeleGroup (𝓞 E) E := (σ • y) * y⁻¹
    let t_unit : (TAd E)ˣ := Units.map h_ring.symm.toMonoidHom u_id
    refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) t_unit, ?_⟩
    change Matrix.GeneralLinearGroup.scalar (Fin 1) t_unit ∈
      UnitarySimilitude.U (J.map (Algebra.TensorProduct.includeLeft : E →ₐ[KPos E] TAd E).toRingHom)
    rw [UnitarySimilitude.mem_U_iff]; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.map_apply]
    have hnorm1 : (t_unit : TAd E) * star (t_unit : TAd E) = 1 := by
      apply h_ring.injective
      rw [map_mul, map_one, cmTensorToAdeleRingEquiv_star]
      have ht_val : h_ring (t_unit : TAd E) = (u_id : AdeleRing (𝓞 E) E) :=
        h_ring.apply_symm_apply _
      rw [ht_val, ← coe_idele_smul σ u_id]
      have hσσ : σ • (σ • y) = y := by
        rw [← mul_smul, show σ * σ = 1 by ext x; exact IsCMField.complexConj_apply_apply E x,
          one_smul]
      have hu_inv : σ • u_id = u_id⁻¹ := by
        dsimp only [u_id]; rw [smul_mul', smul_inv', hσσ, _root_.mul_inv_rev, inv_inv, mul_comm]
      exact congrArg Units.val (by rw [hu_inv, mul_inv_cancel] : u_id * (σ • u_id) = 1)
    change (t_unit : TAd E) *
        (Algebra.TensorProduct.includeLeft : E →ₐ[KPos E] TAd E) (J 0 0) * star (t_unit : TAd E) =
      (Algebra.TensorProduct.includeLeft : E →ₐ[KPos E] TAd E) (J 0 0)
    linear_combination ((Algebra.TensorProduct.includeLeft : E →ₐ[KPos E] TAd E) (J 0 0)) * hnorm1
  have htoU_val (y : IdeleGroup (𝓞 E) E) :
      (toU y).1.val 0 0 = h_ring.symm ↑((σ • y) * y⁻¹) := rfl
  have htoU_mul (y₁ y₂ : IdeleGroup (𝓞 E) E) : toU (y₁ * y₂) = toU y₁ * toU y₂ := by
    apply Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
    rw [Fin.eq_zero i, Fin.eq_zero j]
    change (toU (y₁ * y₂)).1.val 0 0 = ((toU y₁).1.val * (toU y₂).1.val) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, htoU_val, htoU_val, htoU_val, ← map_mul]
    have hu_mul : (σ • (y₁ * y₂)) * (y₁ * y₂)⁻¹ = ((σ • y₁) * y₁⁻¹) * ((σ • y₂) * y₂⁻¹) := by
      rw [smul_mul', _root_.mul_inv_rev]; simp [mul_assoc, mul_comm, mul_left_comm]
    exact congrArg (fun u : IdeleGroup (𝓞 E) E ↦ h_ring.symm ↑u) hu_mul
  have htoU_cont : Continuous toU := by
    refine Continuous.subtype_mk ?_ _; rw [Units.continuous_iff]
    have h_ucont : Continuous (fun y : IdeleGroup (𝓞 E) E ↦ (σ • y) * y⁻¹) :=
      (continuous_idele_smul σ).mul continuous_inv
    refine ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩
    · rw [Fin.eq_zero i, Fin.eq_zero j]
      change Continuous (fun y : IdeleGroup (𝓞 E) E ↦ h_ring.symm ↑((σ • y) * y⁻¹))
      rw [h_symm_eq]; exact h_homeo.symm.continuous.comp (Units.continuous_val.comp h_ucont)
    · rw [Fin.eq_zero i, Fin.eq_zero j]
      change Continuous (fun y : IdeleGroup (𝓞 E) E ↦ h_ring.symm ↑(((σ • y) * y⁻¹)⁻¹))
      rw [h_symm_eq]
      exact h_homeo.symm.continuous.comp (Units.continuous_val.comp (continuous_inv.comp h_ucont))
  have htoU_prin (x : Eˣ) :
      toU (IdeleGroup.unitEmbedding (𝓞 E) E x) ∈ (cmRatToAdelicU J).range := by
    let α : Eˣ := (σ • x) * x⁻¹
    have hα_val : (α : E) = σ (x : E) * ((x⁻¹ : Eˣ) : E) := rfl
    have hα_norm : (α : E) * star (α : E) = 1 := by
      change (α : E) * IsCMField.complexConj E (α : E) = 1
      rw [hα_val, map_mul, IsCMField.complexConj_apply_apply E x, Units.val_inv_eq_inv_val]
      rw [show IsCMField.complexConj E (x : E)⁻¹ = (σ (x : E))⁻¹ from
        map_inv₀ (σ : E →+* E) (x : E)]
      have hσx0 : σ (x : E) ≠ 0 := (map_ne_zero σ).mpr x.ne_zero
      calc (σ (x : E) * (x : E)⁻¹) * ((x : E) * (σ (x : E))⁻¹)
          = (σ (x : E) * (σ (x : E))⁻¹) * ((x : E) * (x : E)⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hσx0, mul_inv_cancel₀ x.ne_zero, one_mul]
    let γ : UnitarySimilitude.U J :=
      ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) α, by
        rw [UnitarySimilitude.mem_U_iff]; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_apply,
          Fin.sum_univ_one, Matrix.conjTranspose_apply]
        change (α : E) * J 0 0 * star (α : E) = J 0 0
        linear_combination (J 0 0) * hα_norm⟩
    refine ⟨γ, Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))⟩
    rw [Fin.eq_zero i, Fin.eq_zero j]; apply h_ring.injective
    have h_cm : (cmRatToAdelicU J γ).1.val 0 0 =
        (Algebra.TensorProduct.includeLeft : E →ₐ[KPos E] TAd E) (α : E) := rfl
    change h_ring ((cmRatToAdelicU J γ).1.val 0 0) =
      h_ring ((toU (IdeleGroup.unitEmbedding (𝓞 E) E x)).1.val 0 0)
    rw [h_cm, cmTensorToAdeleRingEquiv_includeLeft, htoU_val, h_ring.apply_symm_apply,
      smul_unitEmbedding, ← map_inv, ← map_mul, IdeleGroup.val_unitEmbedding_apply]
  let qMap : IdeleGroup (𝓞 E) E → AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range :=
    fun y ↦ Quotient.mk (QuotientGroup.rightRel (cmRatToAdelicU J).range) (toU y)
  let desc : IdeleClassGroup (𝓞 E) E →
      AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range :=
    fun c ↦ Quotient.liftOn' c qMap fun a b hab ↦ by
      obtain ⟨x, hx⟩ : a⁻¹ * b ∈ IdeleGroup.principalSubgroup (𝓞 E) E :=
        QuotientGroup.leftRel_apply.mp hab
      have hb : b = IdeleGroup.unitEmbedding (𝓞 E) E x * a := by
        rw [mul_comm, ← mul_inv_cancel_left a b, ← hx]
      dsimp only [qMap]; rw [hb, htoU_mul]
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      rw [mul_inv_cancel_right]; exact htoU_prin x
  have hdesc_cont : Continuous desc :=
    (QuotientGroup.isQuotientMap_mk (IdeleGroup.principalSubgroup (𝓞 E) E)).continuous_iff.mpr
      (continuous_quot_mk.comp htoU_cont)
  let descNormOne : IdeleClassGroup.normOne E →
      AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range := fun c ↦ desc c.1
  have hdesc1_surj : Function.Surjective descNormOne := fun z ↦ by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep z
    let u_T : (TAd E)ˣ := glOneMulEquivUnits (TAd E) g.1
    let u : IdeleGroup (𝓞 E) E := Units.map h_ring.toMonoidHom u_T
    have hg1 : g.1 ∈ cmUnitaryGroup E (1 : Matrix (Fin 1) (Fin 1) E) (APos E) := by
      rw [← cmUnitaryGroup_fin_one_eq_one E hJ]; exact g.2
    have huT_norm : (u_T : TAd E) * star (u_T : TAd E) = 1 := by
      have hg_eq := congrFun (congrFun (UnitarySimilitude.mem_U_iff.mp hg1) 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.map_apply,
        Matrix.one_apply_eq, map_one, mul_one] at hg_eq
      exact hg_eq
    have hu_norm : u * (σ • u) = 1 := Units.ext <| by
      rw [Units.val_mul, coe_idele_smul]
      change h_ring (u_T : TAd E) * adeleGaloisAction (KPos E) E σ (h_ring (u_T : TAd E)) = 1
      rw [← cmTensorToAdeleRingEquiv_star, ← map_mul, huT_norm, map_one]
    obtain ⟨y, hy_norm, hy_eq⟩ := exists_normOne_idele_hilbert90 hu_norm
    have htoU_eq : toU y = g := Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j]; change (toU y).1.val 0 0 = g.1.val 0 0
      rw [htoU_val, hy_eq]; exact h_ring.symm_apply_apply (g.1.val 0 0)
    refine ⟨⟨(y : IdeleClassGroup (𝓞 E) E), IdeleClassGroup.mk_mem_normOne_iff.mpr hy_norm⟩, ?_⟩
    change Quotient.mk _ (toU y) = Quotient.mk _ g; rw [htoU_eq]
  exact hdesc1_surj.compactSpace (hdesc_cont.comp continuous_subtype_val)
private lemma normal_range_cmRatToAdelicU_fin_one (E : Type*) [Field E] [NumberField E]
    [IsCMField E] (J : Matrix (Fin 1) (Fin 1) E) : (cmRatToAdelicU J).range.Normal := by
  let _ : StarRing (TAd E) := cmTensorStarRing E _
  let J_ad := J.map (Algebra.TensorProduct.includeLeft : E →ₐ[KPos E] TAd E).toRingHom
  refine ⟨fun n hn g ↦ ?_⟩
  have hgn : g * n = n * g := (instCommGroupUnitaryFinOne J_ad).mul_comm g n
  rwa [hgn, mul_inv_cancel_right]
private lemma t2Space_rankOneQuotient (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (J : Matrix (Fin 1) (Fin 1) E) :
    let _ := cmAdelicTensorTopology E
    T2Space (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) := by
  let _ := cmAdelicTensorTopology E
  have _ : IsTopologicalGroup _ := isTopologicalGroup_cmAdelicUnitary E J
  have _ : T2Space _ := t2Space_cmAdelicUnitary E J
  have _ : DiscreteTopology _ := discreteTopology_range_cmRatToAdelicU E J
  exact
    PaperLib.NumberTheory.Automorphic.SphericalSatake.t2Space_rightCosetQuotient
      (cmRatToAdelicU J).range
/-- **Canonical Normalized Borel Haar Probability Measure on Rank-One
$\mathrm{U}(J)(E) \backslash \mathrm{U}(J)(\mathbb{A}_{E^+})$**. -/
def rankOneUnitaryQuotientProbMeasure (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {J : Matrix (Fin 1) (Fin 1) E} (hJ : IsUnit J.det) :
    @Measure (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range)
      (cmUnitaryQuotientMeasurableSpace E J) :=
  let _ := cmAdelicTensorTopology E; let _ := cmUnitaryQuotientMeasurableSpace E J
  have _ : BorelSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) := ⟨rfl⟩
  have _ := normal_range_cmRatToAdelicU_fin_one E J
  have _ : IsTopologicalGroup _ := isTopologicalGroup_cmAdelicUnitary E J
  have _ : T2Space _ := t2Space_rankOneQuotient E J
  have _ : CompactSpace _ := compactSpace_rankOneUnitaryQuotient E hJ
  compactNormalCosetProbMeasure (cmRatToAdelicU J).range
/-- **Unconditional Probability, Open-Positivity, and Right-Invariance of
`rankOneUnitaryQuotientProbMeasure`**. -/
theorem isRightInvariant_rankOneUnitaryQuotientProbMeasure (E : Type*) [Field E] [NumberField E]
    [IsCMField E] {J : Matrix (Fin 1) (Fin 1) E} (hJ : IsUnit J.det) :
    let _ := cmAdelicTensorTopology E; let _ := cmUnitaryQuotientMeasurableSpace E J
    IsProbabilityMeasure (rankOneUnitaryQuotientProbMeasure E hJ) ∧
      IsFiniteMeasure (rankOneUnitaryQuotientProbMeasure E hJ) ∧
      Measure.IsOpenPosMeasure (rankOneUnitaryQuotientProbMeasure E hJ) ∧
      AutomorphicForm.IsRightInvariantCosetMeasure (cmRatToAdelicU J).range
        (rankOneUnitaryQuotientProbMeasure E hJ) := by
  dsimp only; let _ := cmAdelicTensorTopology E; let _ := cmUnitaryQuotientMeasurableSpace E J
  have _ : BorelSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) := ⟨rfl⟩
  have _ := normal_range_cmRatToAdelicU_fin_one E J
  have _ : IsTopologicalGroup _ := isTopologicalGroup_cmAdelicUnitary E J
  have _ : T2Space _ := t2Space_rankOneQuotient E J
  have _ : CompactSpace _ := compactSpace_rankOneUnitaryQuotient E hJ
  obtain ⟨hprob, hopen, hinv⟩ :=
    isRightInvariantProb_compactNormalCosetProbMeasure (cmRatToAdelicU J).range
  have _ : IsProbabilityMeasure (rankOneUnitaryQuotientProbMeasure E hJ) := hprob
  exact ⟨hprob, inferInstance, hopen, hinv⟩
end AdelicUnitaryAndQuotientHaar

/-! ### 3. Hilbert–Schmidt Convolution-Square Positivity & $L$-Packet Non-Cancellation -/

section ConvolutionSquarePositivity
/-- Exact Frobenius norm-square identity $\mathrm{tr}(A A^{\mathsf{H}}) =
\sum_{p, q} \|A_{p, q}\|^2$. -/
theorem trace_mul_conjTranspose_eq_ofReal_sum_norm_sq {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℂ) : (A * Aᴴ).trace = ((∑ p : m, ∑ q : k, ‖A p q‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
/-- The Hilbert–Schmidt convolution-square trace $\mathrm{tr}(A A^{\mathsf{H}})$ has zero imaginary
part. -/
@[simp]
theorem im_trace_mul_conjTranspose {m k : Type*} [Fintype m] [Fintype k] (A : Matrix m k ℂ) :
    (A * Aᴴ).trace.im = 0 := by
  rw [trace_mul_conjTranspose_eq_ofReal_sum_norm_sq, Complex.ofReal_im]
/-- Non-negativity $\mathrm{Re}\,\mathrm{tr}(A A^{\mathsf{H}}) \ge 0$ of the convolution-square
trace. -/
theorem re_trace_mul_conjTranspose_nonneg {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℂ) : 0 ≤ (A * Aᴴ).trace.re := by
  rw [trace_mul_conjTranspose_eq_ofReal_sum_norm_sq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Strict positivity characterization $\mathrm{Re}\,\mathrm{tr}(A A^{\mathsf{H}}) > 0 \iff
A \ne 0$. -/
theorem re_trace_mul_conjTranspose_pos_iff {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℂ) : 0 < (A * Aᴴ).trace.re ↔ A ≠ 0 := by
  rw [trace_mul_conjTranspose_eq_ofReal_sum_norm_sq, Complex.ofReal_re]
  refine ⟨fun hpos h0 ↦ by subst h0; simp at hpos, fun hne ↦ ?_⟩
  have hex : ∃ p q, A p q ≠ 0 := by by_contra! hall; exact hne (Matrix.ext hall)
  obtain ⟨p₀, q₀, hpq⟩ := hex
  have h1 : 0 < ‖A p₀ q₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpq)
  have h2 : ‖A p₀ q₀‖ ^ 2 ≤ ∑ q : k, ‖A p₀ q‖ ^ 2 :=
    Finset.single_le_sum (f := fun q ↦ ‖A p₀ q‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q₀)
  have h3 : ∑ q : k, ‖A p₀ q‖ ^ 2 ≤ ∑ p : m, ∑ q : k, ‖A p q‖ ^ 2 :=
    Finset.single_le_sum (f := fun p ↦ ∑ q : k, ‖A p q‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p₀)
  exact h1.trans_le (h2.trans h3)
/-- Multiplicity-weighted convolution-square spectral trace across an $L$-packet (Labesse 2011). -/
def packetConvSqTrace {ι : Type*} (s : Finset ι) (d : ι → ℕ) (m_disc : ι → ℕ)
    (A_S : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) : ℂ :=
  ∑ i ∈ s, (m_disc i : ℂ) * (A_S i * (A_S i)ᴴ).trace
/-- Exact real Frobenius expansion of `packetConvSqTrace`. -/
theorem packetConvSqTrace_eq_ofReal {ι : Type*} (s : Finset ι) (d : ι → ℕ) (m_disc : ι → ℕ)
    (A_S : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    packetConvSqTrace s d m_disc A_S =
      ((∑ i ∈ s, (m_disc i : ℝ) *
        ∑ p : Fin (d i), ∑ q : Fin (d i), ‖A_S i p q‖ ^ 2 : ℝ) : ℂ) := by
  unfold packetConvSqTrace; rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [trace_mul_conjTranspose_eq_ofReal_sum_norm_sq, Complex.ofReal_mul, Complex.ofReal_natCast]
/-- `packetConvSqTrace` has zero imaginary part. -/
@[simp]
theorem im_packetConvSqTrace {ι : Type*} (s : Finset ι) (d : ι → ℕ) (m_disc : ι → ℕ)
    (A_S : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    (packetConvSqTrace s d m_disc A_S).im = 0 := by
  rw [packetConvSqTrace_eq_ofReal, Complex.ofReal_im]
/-- `packetConvSqTrace` has non-negative real part. -/
theorem re_packetConvSqTrace_nonneg {ι : Type*} (s : Finset ι) (d : ι → ℕ) (m_disc : ι → ℕ)
    (A_S : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    0 ≤ (packetConvSqTrace s d m_disc A_S).re := by
  rw [packetConvSqTrace_eq_ofReal, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- **Single-Constituent Spectral Lower Bound** preventing inter-constituent cancellation. -/
theorem term_le_re_packetConvSqTrace {ι : Type*} {s : Finset ι} {d : ι → ℕ} {m_disc : ι → ℕ}
    {A_S : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {i₀ : ι} (hi₀ : i₀ ∈ s) :
    (m_disc i₀ : ℝ) * (A_S i₀ * (A_S i₀)ᴴ).trace.re ≤
      (packetConvSqTrace s d m_disc A_S).re := by
  rw [packetConvSqTrace_eq_ofReal, Complex.ofReal_re,
    trace_mul_conjTranspose_eq_ofReal_sum_norm_sq, Complex.ofReal_re]
  exact Finset.single_le_sum
    (f := fun i ↦ (m_disc i : ℝ) * ∑ p : Fin (d i), ∑ q : Fin (d i), ‖A_S i p q‖ ^ 2)
    (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hi₀
/-- **$L$-Packet Convolution-Square Positivity & Spectral Non-Cancellation** (Labesse 2011,
§4.1). -/
theorem re_packetConvSqTrace_pos_of_mem {ι : Type*} {s : Finset ι} {d : ι → ℕ} {m_disc : ι → ℕ}
    {A_S : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hm : 1 ≤ m_disc i₀) (hA : A_S i₀ ≠ 0) :
    (packetConvSqTrace s d m_disc A_S).im = 0 ∧
      0 < (packetConvSqTrace s d m_disc A_S).re ∧ (0 : ℂ) < packetConvSqTrace s d m_disc A_S := by
  have him : (packetConvSqTrace s d m_disc A_S).im = 0 := im_packetConvSqTrace s d m_disc A_S
  have hm_pos : (0 : ℝ) < (m_disc i₀ : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hm)
  have htr_pos : 0 < (A_S i₀ * (A_S i₀)ᴴ).trace.re :=
    (re_trace_mul_conjTranspose_pos_iff (A_S i₀)).mpr hA
  have hre_pos : 0 < (packetConvSqTrace s d m_disc A_S).re :=
    (mul_pos hm_pos htr_pos).trans_le (term_le_re_packetConvSqTrace hi₀)
  exact ⟨him, hre_pos, Complex.lt_def.mpr ⟨by simpa using hre_pos, him.symm⟩⟩
/-- Vanishing characterization for `packetConvSqTrace`. -/
theorem packetConvSqTrace_eq_zero_iff {ι : Type*} (s : Finset ι) (d : ι → ℕ) (m_disc : ι → ℕ)
    (A_S : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    packetConvSqTrace s d m_disc A_S = 0 ↔ ∀ i ∈ s, m_disc i = 0 ∨ A_S i = 0 := by
  refine ⟨fun h0 i hi ↦ ?_, fun hall ↦ Finset.sum_eq_zero fun i hi ↦ ?_⟩
  · by_contra! hboth
    have hpos :=
      (re_packetConvSqTrace_pos_of_mem hi (Nat.one_le_iff_ne_zero.mpr hboth.1) hboth.2).2.1
    rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  · rcases hall i hi with hm0 | hA0
    · simp [hm0]
    · simp [hA0]
end ConvolutionSquarePositivity

/-! ### 4. Gaussian CM Non-Vacuity Examples & Indefinite / Non-Squared Sharpness -/

section ExamplesAndSharpness
/-- The Gaussian rational field $\mathbb{Q}(i) = \mathrm{CyclotomicField}\,4\,\mathbb{Q}$ is CM. -/
theorem isCMField_gaussianRat : IsCMField (CyclotomicField 4 ℚ) := by
  have _ : NeZero (4 : ℚ) := ⟨by norm_num⟩
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  exact IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4})
    ⟨4, Set.mem_singleton 4, by omega⟩
/-- Rank-$1$ identity matrix $I_1$ over $\mathbb{Q}(i)$ is totally definite Hermitian. -/
theorem isTotallyDefinite_gaussianRat_one :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    IsTotallyDefiniteHermitianMatrix
      (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)) := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  refine (isTotallyDefiniteHermitianMatrix_iff _).mpr
    ⟨le_rfl, Matrix.conjTranspose_one, by simp, fun τ ↦ ?_⟩
  rw [show (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)).map τ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) from
    Matrix.ext fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]; simp]
  exact Matrix.PosDef.diagonal fun _ ↦ zero_lt_one
/-- Rank-$2$ anisotropic matrix $\mathrm{diag}(1, 2)$ over $\mathbb{Q}(i)$ is totally definite. -/
theorem isTotallyDefinite_gaussianRat_diag_one_two :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    IsTotallyDefiniteHermitianMatrix
      (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)) := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  refine (isTotallyDefiniteHermitianMatrix_iff _).mpr
    ⟨by omega, ?_, ?_, fun τ ↦ ?_⟩
  · ext i j; by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [Matrix.diagonal]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  · rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact isUnit_iff_ne_zero.mpr two_ne_zero
  · rw [show (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)).map τ =
        Matrix.diagonal ![(1 : ℂ), (2 : ℂ)] from Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; fin_cases i <;> simp [map_ofNat]
      · simp [hij]]
    refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> [exact zero_lt_one; exact zero_lt_two]
/-- Explicit non-identity elements in $\mathrm{U}(I_1)(\mathbb{Q}(i))$ and
$\mathrm{U}(\mathrm{diag}(1, 2))(\mathbb{Q}(i))$. -/
theorem exists_nontrivial_unitary_gaussianRat_rank_one_and_two :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    (∃ γ₁ : UnitarySimilitude.U (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)), γ₁ ≠ 1) ∧
      ∃ γ₂ : UnitarySimilitude.U
          (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)), γ₂ ≠ 1 := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  refine ⟨?_, ?_⟩
  · let g₁ : GL (Fin 1) (CyclotomicField 4 ℚ) :=
      Matrix.GeneralLinearGroup.scalar (Fin 1) (-1 : (CyclotomicField 4 ℚ)ˣ)
    refine ⟨⟨g₁, UnitarySimilitude.mem_U_iff.mpr ?_⟩, fun h1 ↦ ?_⟩
    · ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [g₁, Matrix.mul_apply]
    · have h00 : (-1 : CyclotomicField 4 ℚ) = 1 := congrArg (fun u ↦ u.1.val 0 0) h1
      exact two_ne_zero (by linear_combination -h00 : (2 : CyclotomicField 4 ℚ) = 0)
  · let d₂ : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ) := Matrix.diagonal ![-1, 1]
    let j₂ : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ) := Matrix.diagonal ![1, 2]
    have hsq : d₂ * d₂ = 1 := Matrix.ext fun i j ↦ by
      dsimp only [d₂]; rw [Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j <;> [ (subst hij; fin_cases i <;> simp); simp [hij] ]
    let g₂ : GL (Fin 2) (CyclotomicField 4 ℚ) := ⟨d₂, d₂, hsq, hsq⟩
    refine ⟨⟨g₂, UnitarySimilitude.mem_U_iff.mpr ?_⟩, fun h1 ↦ ?_⟩
    · have hct : g₂.valᴴ = d₂ := Matrix.ext fun r s ↦ by
        by_cases hrs : r = s <;>
          [ (subst hrs; fin_cases r <;> simp [g₂, d₂]);
            simp [g₂, d₂, Matrix.conjTranspose_apply, hrs, Ne.symm hrs] ]
      rw [hct]; refine Matrix.ext fun i j ↦ ?_; change (d₂ * j₂ * d₂) i j = j₂ i j
      dsimp only [d₂, j₂]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j <;> [ (subst hij; fin_cases i <;> simp); simp [hij] ]
    · have h00 : (-1 : CyclotomicField 4 ℚ) = 1 := congrArg (fun u ↦ u.1.val 0 0) h1
      exact two_ne_zero (by linear_combination -h00 : (2 : CyclotomicField 4 ℚ) = 0)
private def indefGaussMat (m : ℤ) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  let α : GaussianInt := ⟨0, m⟩; !![1 + α, α; -α, 1 - α]
private lemma indefGaussMat_zero : indefGaussMat 0 = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> apply Zsqrtd.ext <;> simp [indefGaussMat]
private lemma indefGaussMat_mul (m₁ m₂ : ℤ) :
    indefGaussMat m₁ * indefGaussMat m₂ = indefGaussMat (m₁ + m₂) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> apply Zsqrtd.ext <;>
    simp [indefGaussMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
private lemma indefGaussMat_unitary (m : ℤ) :
    indefGaussMat m * Matrix.diagonal ![1, -1] * (indefGaussMat m)ᴴ =
      (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) GaussianInt) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> apply Zsqrtd.ext <;>
    simp [indefGaussMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]
/-- **Explicit Horocycle Subgroup Embedding $\mathbb{Z} \hookrightarrow
\mathrm{U}(\mathrm{diag}(1, -1))(\mathbb{Z}[i])$**. -/
def indefiniteGaussianUnitaryHom :
    Multiplicative ℤ →*
      UnitarySimilitude.U (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) GaussianInt) where
  toFun m :=
    ⟨{ val := indefGaussMat (Multiplicative.toAdd m)
       inv := indefGaussMat (-Multiplicative.toAdd m)
       val_inv := by rw [indefGaussMat_mul, add_neg_cancel, indefGaussMat_zero]
       inv_val := by rw [indefGaussMat_mul, neg_add_cancel, indefGaussMat_zero] },
      UnitarySimilitude.mem_U_iff.mpr (indefGaussMat_unitary (Multiplicative.toAdd m))⟩
  map_one' := Subtype.ext (Units.ext indefGaussMat_zero)
  map_mul' a b := Subtype.ext <| Units.ext <| by
    change indefGaussMat (Multiplicative.toAdd (a * b)) =
      indefGaussMat (Multiplicative.toAdd a) * indefGaussMat (Multiplicative.toAdd b)
    rw [toAdd_mul, indefGaussMat_mul]
/-- Injectivity of `indefiniteGaussianUnitaryHom`. -/
theorem indefiniteGaussianUnitaryHom_injective :
    Function.Injective indefiniteGaussianUnitaryHom := fun _ _ h ↦
  Multiplicative.toAdd.injective (congrArg (fun u ↦ (u.1.val 0 1).im) h)
/-- **Sharpness of Positive-Definiteness for Integral Finiteness**:
$\mathrm{U}(\mathrm{diag}(1, -1))(\mathbb{Z}[i])$ is infinite. -/
theorem infinite_unitary_gaussianInt_diag_one_neg_one :
    Infinite (UnitarySimilitude.U
      (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) GaussianInt)) :=
  Infinite.of_injective indefiniteGaussianUnitaryHom indefiniteGaussianUnitaryHom_injective
/-- **Sharpness of Positive-Definiteness for Archimedean Entry Bounds**: matrix entries in
$\mathrm{U}(\mathrm{diag}(1, -1))(\mathbb{Z}[i])$ have unbounded complex norms. -/
theorem unbounded_unitary_gaussianInt_diag_one_neg_one (B : ℝ) :
    ∃ g : UnitarySimilitude.U (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) GaussianInt),
      B < ‖((g.1.val 0 1 : GaussianInt) : ℂ)‖ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max B 0)
  refine ⟨indefiniteGaussianUnitaryHom (Multiplicative.ofAdd (k : ℤ)), ?_⟩
  have hentry :
      ((((indefiniteGaussianUnitaryHom (Multiplicative.ofAdd (k : ℤ))).1.val 0 1 :
        GaussianInt) : ℂ)) = (k : ℂ) * Complex.I := by
    change ((⟨0, (k : ℤ)⟩ : GaussianInt) : ℂ) = (k : ℂ) * Complex.I
    rw [GaussianInt.toComplex_def']; simp
  rw [hentry, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
  exact (le_max_left B 0).trans_lt hk
/-- **Sharpness of Convolution-Square Test Functions against $L$-Packet Spectral Cancellation**. -/
theorem exists_nonzero_packet_trace_sum_eq_zero_and_convSq_pos :
    ∃ A : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ,
      (∀ i, A i ≠ 0) ∧ (∑ i : Fin 2, (1 : ℂ) * (A i).trace) = 0 ∧
      packetConvSqTrace Finset.univ (fun _ ↦ 1) (fun _ ↦ 1) A = 2 := by
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun i ↦ if i = 0 then 1 else -1
  refine ⟨A, fun i ↦ ?_, by rw [Fin.sum_univ_two]; simp [A], ?_⟩
  · fin_cases i
    · exact fun h0 ↦ one_ne_zero (congrArg (fun M ↦ M 0 0) h0)
    · exact fun h0 ↦ neg_ne_zero.mpr one_ne_zero (congrArg (fun M ↦ M 0 0) h0)
  · unfold packetConvSqTrace; rw [Fin.sum_univ_two]; simp [A]; norm_num
end ExamplesAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
