module

public import PaperLib.InformationTheory.Quantum.Measurement.Basic
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.LinearCombination

/-!
# Informationally Complete POVMs and Kraus State Reduction

Finite-dimensional theory of informationally complete Positive Operator-Valued Measures (POVMs) on
complex matrix algebras `Matrix d d ℂ` under standard Lean axioms:

- **Informational completeness** (`PaperLib.Matrix.POVM.IsInfoComplete`): every Hermitian matrix
  lies in the real linear span of the measurement operators `{M v | v : V}`, equivalently
  `{M v | v : V}` spans `Matrix d d ℂ` over `ℂ`
  (`PaperLib.Matrix.POVM.isInfoComplete_iff_span_complex_eq_top`), equivalently the real (or
  complex) span has dimension `(Fintype.card d) ^ 2`
  (`PaperLib.Matrix.POVM.isInfoComplete_iff_finrank_span`,
  `PaperLib.Matrix.POVM.isInfoComplete_iff_finrank_span_complex`), yielding
  `(Fintype.card d) ^ 2` linearly independent Hermitian operators
  (`PaperLib.Matrix.POVM.exists_linearIndependent_of_isInfoComplete`).
- **Tomographic state discrimination**: injectivity of Born-rule outcome probabilities on Hermitian
  operators (`PaperLib.Matrix.POVM.IsInfoComplete.prob_injective`) and full equivalence with
  injectivity on density matrices
  (`PaperLib.Matrix.POVM.isInfoComplete_iff_prob_injective_on_isDensityMatrix`).
- **Minimal completeness and overcompleteness** (`PaperLib.Matrix.POVM.IsMinimallyComplete`,
  `PaperLib.Matrix.POVM.IsOvercomplete`): the outcome lower bound
  `Fintype.card d ^ 2 ≤ Fintype.card V`
  (`PaperLib.Matrix.POVM.card_outcomes_ge_sq_of_isInfoComplete`), failure of informational
  completeness for sharp projective measurements in dimension `≥ 2`
  (`PaperLib.Matrix.POVM.IsSharp.not_isInfoComplete`), and unique real operator expansion
  `ρ = ∑ v, (ξ v : ℂ) • M v` for minimally complete POVMs
  (`PaperLib.Matrix.POVM.IsMinimallyComplete.existsUnique_expand`).
- **Kraus realizations and post-measurement states** (`PaperLib.Matrix.POVM.ofKraus`,
  `PaperLib.Matrix.POVM.postMeasurementState`): density-matrix preservation under conditioning on
  nonzero measurement outcomes (`PaperLib.Matrix.POVM.postMeasurementState_isDensityMatrix`,
  `PaperLib.Matrix.POVM.postMeasurementState_isDensityMatrix_of_prob_pos`).

## Main definitions

- `PaperLib.Matrix.POVM.IsInfoComplete`
- `PaperLib.Matrix.POVM.IsMinimallyComplete`
- `PaperLib.Matrix.POVM.IsOvercomplete`
- `PaperLib.Matrix.POVM.ofKraus`
- `PaperLib.Matrix.POVM.postMeasurementState`

## Main results

- `PaperLib.Matrix.POVM.isInfoComplete_iff_span_complex_eq_top`,
  `PaperLib.Matrix.POVM.finrank_span_real_eq_finrank_span_complex`,
  `PaperLib.Matrix.POVM.isInfoComplete_iff_finrank_span`,
  `PaperLib.Matrix.POVM.isInfoComplete_iff_finrank_span_complex`,
  `PaperLib.Matrix.POVM.exists_linearIndependent_of_isInfoComplete`
- `PaperLib.Matrix.POVM.IsInfoComplete.prob_injective`,
  `PaperLib.Matrix.POVM.isInfoComplete_iff_prob_injective_on_isDensityMatrix`
- `PaperLib.Matrix.POVM.card_outcomes_ge_sq_of_isInfoComplete`,
  `PaperLib.Matrix.POVM.IsSharp.not_isInfoComplete`,
  `PaperLib.Matrix.POVM.IsMinimallyComplete.linearIndependent`,
  `PaperLib.Matrix.POVM.IsMinimallyComplete.existsUnique_expand`
- `PaperLib.Matrix.POVM.prob_ofKraus`,
  `PaperLib.Matrix.POVM.postMeasurementState_isDensityMatrix`,
  `PaperLib.Matrix.POVM.postMeasurementState_isDensityMatrix_of_prob_pos`

## References

- J. M. Renes, R. Blume-Kohout, A. J. Scott, and C. M. Caves, *Symmetric informationally complete
  quantum measurements*, J. Math. Phys. 45, 2171–2180 (2004), doi:10.1063/1.1737053.
- D. M. Appleby, *Symmetric informationally complete-positive operator valued measures and the
  extended Clifford group*, J. Math. Phys. 46, 052107 (2005), doi:10.1063/1.1896384.
- P. Busch, P. J. Lahti, J.-P. Pellonpää, and K. Ylinen, *Quantum Measurement*, Springer (2016),
  doi:10.1007/978-3-319-43389-9.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace PaperLib.Matrix.POVM

open _root_.Matrix
open PaperLib.Matrix

section PrivateHelpers

private lemma mem_span_complex_of_mem_span_real {d ι : Type*} (f : ι → Matrix d d ℂ)
    {H : Matrix d d ℂ} (hmem : H ∈ Submodule.span ℝ (Set.range f)) :
    H ∈ Submodule.span ℂ (Set.range f) := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  rw [← hc, Finsupp.sum]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  have hsmul : (c v : ℝ) • f v = (c v : ℂ) • f v := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul]
  exact Submodule.smul_mem _ (c v : ℂ) (Submodule.subset_span ⟨v, rfl⟩)

private lemma linearIndependent_complex_of_real_of_isHermitian {d ι : Type*}
    (f : ι → Matrix d d ℂ) (hf : ∀ i, (f i).IsHermitian) (hlin : LinearIndependent ℝ f) :
    LinearIndependent ℂ f := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  let A : Matrix d d ℂ := ∑ j ∈ s, (c j).re • f j
  let B : Matrix d d ℂ := ∑ j ∈ s, (c j).im • f j
  have hA : A.IsHermitian := by
    ext a b
    simp only [A, Matrix.conjTranspose_sum, Matrix.sum_apply, Matrix.conjTranspose_smul,
      star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hf j).eq]
  have hB : B.IsHermitian := by
    ext a b
    simp only [B, Matrix.conjTranspose_sum, Matrix.sum_apply, Matrix.conjTranspose_smul,
      star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hf j).eq]
  have hsum : A + Complex.I • B = 0 := by
    rw [← hc]
    ext a b
    simp only [A, B, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ((c j).re : ℂ) * f j a b + Complex.I * (((c j).im : ℂ) * f j a b)
        = (((c j).re : ℂ) + ((c j).im : ℂ) * Complex.I) * f j a b := by ring
      _ = c j * f j a b := by rw [Complex.re_add_im]
  have hconj : A - Complex.I • B = 0 := by
    have h0 : (A + Complex.I • B)ᴴ = (0 : Matrix d d ℂ)ᴴ := congrArg Matrix.conjTranspose hsum
    simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.eq, hB.eq,
      sub_eq_add_neg] using h0
  have hA0 : A = 0 := by
    have h2 : (2 : ℂ) • A = 0 := by
      calc (2 : ℂ) • A = (A + Complex.I • B) + (A - Complex.I • B) := by
            ext a b; simp; ring
        _ = 0 := by rw [hsum, hconj, add_zero]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hB0 : B = 0 := by
    have h2 : (2 * Complex.I) • B = 0 := by
      calc (2 * Complex.I) • B = (A + Complex.I • B) - (A - Complex.I • B) := by
            ext a b; simp; ring
        _ = 0 := by rw [hsum, hconj, sub_zero]
    exact (smul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hre : (c i).re = 0 := linearIndependent_iff'.mp hlin s (fun j ↦ (c j).re) hA0 i hi
  have him : (c i).im = 0 := linearIndependent_iff'.mp hlin s (fun j ↦ (c j).im) hB0 i hi
  exact Complex.ext hre him

private def hermitianSymBasis {d : Type*} [DecidableEq d] (j i : d) : Matrix d d ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (Matrix.single j i (1 : ℂ) + Matrix.single i j (1 : ℂ))

private def hermitianSkewBasis {d : Type*} [DecidableEq d] (j i : d) : Matrix d d ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (Matrix.single j i Complex.I - Matrix.single i j Complex.I)

private lemma isHermitian_hermitianSymBasis {d : Type*} [DecidableEq d] (j i : d) :
    (hermitianSymBasis j i).IsHermitian := by
  ext a b
  simp only [hermitianSymBasis, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_single, RCLike.star_def, Complex.conj_ofReal, map_one]
  rw [add_comm]

private lemma isHermitian_hermitianSkewBasis {d : Type*} [DecidableEq d] (j i : d) :
    (hermitianSkewBasis j i).IsHermitian := by
  ext a b
  simp only [hermitianSkewBasis, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_single, RCLike.star_def, Complex.conj_ofReal, Complex.conj_I,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma hermitianSymBasis_symm {d : Type*} [DecidableEq d] (j i : d) :
    hermitianSymBasis i j = hermitianSymBasis j i := by
  simp only [hermitianSymBasis, add_comm]

private lemma hermitianSkewBasis_antisymm {d : Type*} [DecidableEq d] (j i : d) :
    hermitianSkewBasis i j = -hermitianSkewBasis j i := by
  simp only [hermitianSkewBasis, ← smul_neg, neg_sub]

private lemma sum_hermitianBasis_eq {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    ∑ j : d, ∑ i : d, ((H j i).re • hermitianSymBasis j i +
      (H j i).im • hermitianSkewBasis j i) = H := by
  ext a b
  rw [Matrix.sum_apply]
  simp_rw [Matrix.sum_apply]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    hermitianSymBasis, hermitianSkewBasis, Matrix.single_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have h1 : (∑ j : d, ∑ i : d, ((H j i).re : ℂ) * ((1 / 2 : ℂ) *
      ((if j = a ∧ i = b then (1 : ℂ) else 0) + (if i = a ∧ j = b then 1 else 0)))) =
      ((H a b).re : ℂ) := by
    have ha : (∑ j : d, ∑ i : d, ((H j i).re : ℂ) * ((1 / 2 : ℂ) *
        (if j = a ∧ i = b then (1 : ℂ) else 0))) = (1 / 2 : ℂ) * ((H a b).re : ℂ) := by
      rw [Finset.sum_eq_single a _ (fun h ↦ absurd (Finset.mem_univ a) h)]
      · rw [Finset.sum_eq_single b _ (fun h ↦ absurd (Finset.mem_univ b) h)]
        · simp [mul_comm]
        · intro i _ hib
          simp [hib]
      · intro j _ hja
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [hja]
    have hb : (∑ j : d, ∑ i : d, ((H j i).re : ℂ) * ((1 / 2 : ℂ) *
        (if i = a ∧ j = b then (1 : ℂ) else 0))) = (1 / 2 : ℂ) * ((H b a).re : ℂ) := by
      rw [Finset.sum_eq_single b _ (fun h ↦ absurd (Finset.mem_univ b) h)]
      · rw [Finset.sum_eq_single a _ (fun h ↦ absurd (Finset.mem_univ a) h)]
        · simp [mul_comm]
        · intro i _ hia
          simp [hia]
      · intro j _ hjb
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [hjb]
    have hba : (H b a).re = (H a b).re := by
      have h := congrArg Complex.re (congrFun₂ hH.eq a b)
      simpa [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_re] using h
    simp_rw [mul_add, Finset.sum_add_distrib, ha, hb, hba]
    ring
  have h2 : (∑ j : d, ∑ i : d, ((H j i).im : ℂ) * ((1 / 2 : ℂ) *
      ((if j = a ∧ i = b then Complex.I else 0) -
        (if i = a ∧ j = b then Complex.I else 0)))) =
      Complex.I * ((H a b).im : ℂ) := by
    have ha : (∑ j : d, ∑ i : d, ((H j i).im : ℂ) * ((1 / 2 : ℂ) *
        (if j = a ∧ i = b then Complex.I else 0))) =
        (1 / 2 : ℂ) * Complex.I * ((H a b).im : ℂ) := by
      rw [Finset.sum_eq_single a _ (fun h ↦ absurd (Finset.mem_univ a) h)]
      · rw [Finset.sum_eq_single b _ (fun h ↦ absurd (Finset.mem_univ b) h)]
        · simp only [and_true, ↓reduceIte]; ring
        · intro i _ hib
          simp [hib]
      · intro j _ hja
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [hja]
    have hb : (∑ j : d, ∑ i : d, ((H j i).im : ℂ) * ((1 / 2 : ℂ) *
        (if i = a ∧ j = b then Complex.I else 0))) =
        (1 / 2 : ℂ) * Complex.I * ((H b a).im : ℂ) := by
      rw [Finset.sum_eq_single b _ (fun h ↦ absurd (Finset.mem_univ b) h)]
      · rw [Finset.sum_eq_single a _ (fun h ↦ absurd (Finset.mem_univ a) h)]
        · simp only [and_true, ↓reduceIte]; ring
        · intro i _ hia
          simp [hia]
      · intro j _ hjb
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [hjb]
    have hba : (H b a).im = -(H a b).im := by
      have h := congrArg Complex.im (congrFun₂ hH.eq a b)
      simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h
      exact neg_eq_iff_eq_neg.mp h
    simp_rw [mul_sub, Finset.sum_sub_distrib, ha, hb, hba]
    push_cast
    ring
  simp_rw [Finset.sum_add_distrib]
  rw [h1, h2, mul_comm Complex.I _]
  exact Complex.re_add_im (H a b)

private lemma exists_hermitian_pairing_of_linearMap {d : Type*} [Fintype d]
    (φ : selfAdjoint (Matrix d d ℂ) →ₗ[ℝ] ℝ) :
    ∃ Δ : Matrix d d ℂ, Δ.IsHermitian ∧
      ∀ H : Matrix d d ℂ, (hH : H.IsHermitian) →
        RCLike.re (Δ * H).trace = φ ⟨H, Matrix.isHermitian_iff_isSelfAdjoint.mp hH⟩ := by
  classical
  let sElem : d → d → selfAdjoint (Matrix d d ℂ) := fun j i ↦
    ⟨hermitianSymBasis j i,
      Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_hermitianSymBasis j i)⟩
  let aElem : d → d → selfAdjoint (Matrix d d ℂ) := fun j i ↦
    ⟨hermitianSkewBasis j i,
      Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_hermitianSkewBasis j i)⟩
  let Δ : Matrix d d ℂ :=
    Matrix.of fun j i ↦ (φ (sElem j i) : ℂ) + Complex.I * (φ (aElem j i) : ℂ)
  have hΔ : Δ.IsHermitian := by
    ext j i
    simp only [Δ, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_add,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hs : sElem i j = sElem j i := Subtype.ext (hermitianSymBasis_symm j i)
    have ha : aElem i j = -aElem j i := Subtype.ext (hermitianSkewBasis_antisymm j i)
    rw [hs, ha, map_neg, Complex.ofReal_neg]
    ring
  refine ⟨Δ, hΔ, fun H hH ↦ ?_⟩
  have hsum := sum_hermitianBasis_eq hH
  have hsum_sa : (⟨H, Matrix.isHermitian_iff_isSelfAdjoint.mp hH⟩ :
      selfAdjoint (Matrix d d ℂ)) =
      ∑ j : d, ∑ i : d, ((H j i).re • sElem j i + (H j i).im • aElem j i) := by
    ext1
    simpa [sElem, aElem] using hsum.symm
  rw [hsum_sa, map_sum]
  simp_rw [map_sum, map_add, map_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Δ, Matrix.of_apply,
    map_sum, RCLike.re_eq_complex_re, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hre : (H i j).re = (H j i).re := by
    have h := congrArg Complex.re (congrFun₂ hH.eq j i)
    simpa [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_re] using h
  have him : (H i j).im = -(H j i).im := by
    have h := congrArg Complex.im (congrFun₂ hH.eq j i)
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h
    exact neg_eq_iff_eq_neg.mp h
  rw [hre, him]
  ring

end PrivateHelpers

section InformationalCompleteness

variable {d V : Type*} [Fintype d] [DecidableEq d] [Fintype V]

/-- A POVM `M : PaperLib.Matrix.POVM d V ℂ` is *informationally complete* (IC) if every Hermitian
matrix `H : Matrix d d ℂ` lies in the real linear span of `{M v | v : V}`. -/
def IsInfoComplete (M : PaperLib.Matrix.POVM d V ℂ) : Prop :=
  ∀ H : Matrix d d ℂ, H.IsHermitian → H ∈ Submodule.span ℝ (Set.range M)

/-- Definitional unfolding of `PaperLib.Matrix.POVM.IsInfoComplete`. -/
theorem isInfoComplete_def (M : PaperLib.Matrix.POVM d V ℂ) :
    M.IsInfoComplete =
      (∀ H : Matrix d d ℂ, H.IsHermitian → H ∈ Submodule.span ℝ (Set.range M)) := by
  rfl

/-- Characterization of `PaperLib.Matrix.POVM.IsInfoComplete`. -/
@[grind =]
theorem isInfoComplete_iff {M : PaperLib.Matrix.POVM d V ℂ} :
    M.IsInfoComplete ↔
      ∀ H : Matrix d d ℂ, H.IsHermitian → H ∈ Submodule.span ℝ (Set.range M) := by
  exact Iff.rfl

/-- Every Hermitian matrix lies in the `ℝ`-linear span of an informationally complete POVM. -/
theorem IsInfoComplete.mem_span_real {M : PaperLib.Matrix.POVM d V ℂ} (hM : M.IsInfoComplete)
    {H : Matrix d d ℂ} (hH : H.IsHermitian) : H ∈ Submodule.span ℝ (Set.range M) :=
  (isInfoComplete_iff.mp hM) H hH

/-- A POVM is informationally complete on Hermitian matrices over `ℝ` if and only if its
measurement operators span the full matrix algebra `Matrix d d ℂ` over `ℂ`. -/
theorem isInfoComplete_iff_span_complex_eq_top {M : PaperLib.Matrix.POVM d V ℂ} :
    M.IsInfoComplete ↔ Submodule.span ℂ (Set.range M) = ⊤ := by
  refine ⟨fun hM ↦ ?_, fun hspan ↦ isInfoComplete_iff.mpr fun H hH ↦ ?_⟩
  · rw [eq_top_iff]
    intro A _
    set H₁ : Matrix d d ℂ := ((1 / 2 : ℝ) : ℂ) • (A + Aᴴ)
    set H₂ : Matrix d d ℂ := ((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (A - Aᴴ))
    have hH₁ : H₁.IsHermitian := by
      ext i j
      simp only [H₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal]
      rw [add_comm]
    have hH₂ : H₂.IsHermitian := by
      ext i j
      simp only [H₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal, map_neg,
        Complex.conj_I, neg_neg, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hdecomp : A = H₁ + Complex.I • H₂ := by
      ext i j
      simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      linear_combination ((1 / 2 : ℂ) * A i j - (1 / 2 : ℂ) * Aᴴ i j) * Complex.I_sq
    rw [hdecomp]
    exact Submodule.add_mem _ (mem_span_complex_of_mem_span_real M (hM.mem_span_real hH₁))
      (Submodule.smul_mem _ Complex.I
        (mem_span_complex_of_mem_span_real M (hM.mem_span_real hH₂)))
  · have hHmem : H ∈ Submodule.span ℂ (Set.range M) := by rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hHmem
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hc
    have hH_eq : H = ∑ v, (c v).re • M v := by
      have hH_conj : H = ((1 / 2 : ℝ) : ℂ) • (H + Hᴴ) := by
        rw [hH.eq]
        ext i j
        simp
        ring
      rw [hH_conj, ← hc, Matrix.conjTranspose_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Matrix.conjTranspose_smul, (M.isHermitian v).eq, ← add_smul, smul_smul,
        RCLike.star_def, Complex.add_conj]
      ext i j
      simp [Complex.real_smul]
    rw [hH_eq]
    exact Submodule.sum_mem _ fun v _ ↦
      Submodule.smul_mem _ (c v).re (Submodule.subset_span ⟨v, rfl⟩)

private lemma isHermitian_of_mem_span_real {M : PaperLib.Matrix.POVM d V ℂ} {X : Matrix d d ℂ}
    (hX : X ∈ Submodule.span ℝ (Set.range M)) : X.IsHermitian := by
  induction hX using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    exact M.isHermitian v
  | zero => exact Matrix.isHermitian_zero
  | add _ _ _ _ hA hB => exact hA.add hB
  | smul r A _ hA =>
    ext i j
    simp only [Matrix.conjTranspose_smul, star_trivial]
    rw [hA.eq]

/-- The real dimension of the `ℝ`-linear span of a POVM equals the complex dimension of its
`ℂ`-linear span. -/
theorem finrank_span_real_eq_finrank_span_complex (M : PaperLib.Matrix.POVM d V ℂ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range M)) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range M)) := by
  set S := Submodule.span ℝ (Set.range M)
  let b := Module.finBasis ℝ S
  let f : Fin (Module.finrank ℝ S) → Matrix d d ℂ := fun i ↦ (b i : Matrix d d ℂ)
  have hf_herm : ∀ i, (f i).IsHermitian := fun i ↦ isHermitian_of_mem_span_real (b i).2
  have hf_linR : LinearIndependent ℝ f :=
    b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have hf_linC : LinearIndependent ℂ f :=
    linearIndependent_complex_of_real_of_isHermitian f hf_herm hf_linR
  have hspan : Submodule.span ℂ (Set.range f) = Submodule.span ℂ (Set.range M) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact mem_span_complex_of_mem_span_real M (b i).2
    · rintro _ ⟨v, rfl⟩
      have hvS : (⟨M v, Submodule.subset_span ⟨v, rfl⟩⟩ : S) ∈ Submodule.span ℝ (Set.range b) := by
        rw [b.span_eq]
        trivial
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hvS
      have hv_real : M v ∈ Submodule.span ℝ (Set.range f) := by
        refine Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, ?_⟩
        have hsub := congrArg S.subtype hc
        simpa [f, Finsupp.sum] using hsub
      exact mem_span_complex_of_mem_span_real f hv_real
  rw [← hspan, finrank_span_eq_card hf_linC, Fintype.card_fin]

/-- A POVM on a `d`-dimensional system is informationally complete if and only if the real
linear span of its effects has dimension `Fintype.card d ^ 2`. -/
theorem isInfoComplete_iff_finrank_span {M : PaperLib.Matrix.POVM d V ℂ} :
    M.IsInfoComplete ↔ Module.finrank ℝ (Submodule.span ℝ (Set.range M)) = Fintype.card d ^ 2 := by
  rw [isInfoComplete_iff_span_complex_eq_top, finrank_span_real_eq_finrank_span_complex]
  have hfin : Module.finrank ℂ (Matrix d d ℂ) = Fintype.card d ^ 2 := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  rw [← hfin]
  exact Submodule.eq_top_iff_finrank_eq

/-- A POVM on a `d`-dimensional system is informationally complete if and only if the complex
linear span of its effects has dimension `Fintype.card d ^ 2`. -/
theorem isInfoComplete_iff_finrank_span_complex {M : PaperLib.Matrix.POVM d V ℂ} :
    M.IsInfoComplete ↔ Module.finrank ℂ (Submodule.span ℂ (Set.range M)) = Fintype.card d ^ 2 := by
  rw [isInfoComplete_iff_finrank_span, finrank_span_real_eq_finrank_span_complex]

/-- An informationally complete POVM on a `d`-dimensional space yields `Fintype.card d ^ 2`
linearly independent Hermitian operators formed as real linear combinations of `{M v}`. -/
theorem exists_linearIndependent_of_isInfoComplete {M : PaperLib.Matrix.POVM d V ℂ}
    (hM : M.IsInfoComplete) :
    ∃ B : Fin (Fintype.card d ^ 2) → Matrix d d ℂ,
      (∀ i, B i ∈ Submodule.span ℝ (Set.range M)) ∧ LinearIndependent ℝ B := by
  set S := Submodule.span ℝ (Set.range M)
  have hfin : Module.finrank ℝ S = Fintype.card d ^ 2 :=
    isInfoComplete_iff_finrank_span.mp hM
  let e : Fin (Fintype.card d ^ 2) ≃ Fin (Module.finrank ℝ S) := finCongr hfin.symm
  let b := Module.finBasis ℝ S
  refine ⟨fun i ↦ (b (e i) : Matrix d d ℂ), fun i ↦ (b (e i)).2, ?_⟩
  exact (b.linearIndependent.comp e e.injective).map' S.subtype (Submodule.ker_subtype S)

/-- Informational completeness guarantees tomographic state discrimination on Hermitian
operators: two Hermitian operators with identical POVM outcome probabilities are equal. -/
theorem IsInfoComplete.prob_injective {M : PaperLib.Matrix.POVM d V ℂ} (hM : M.IsInfoComplete)
    {ρ₁ ρ₂ : Matrix d d ℂ} (hρ₁ : ρ₁.IsHermitian) (hρ₂ : ρ₂.IsHermitian)
    (h : ∀ v, M.prob ρ₁ v = M.prob ρ₂ v) :
    ρ₁ = ρ₂ := by
  set Δ : Matrix d d ℂ := ρ₁ - ρ₂
  have hΔ : Δ.IsHermitian := hρ₁.sub hρ₂
  let φ : Matrix d d ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ RCLike.re (X * Δ).trace
      map_add' := fun X Y ↦ by simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r X ↦ by simp [Matrix.trace_smul, RCLike.real_smul_eq_coe_mul] }
  have hker : Submodule.span ℝ (Set.range M) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    change RCLike.re (M v * (ρ₁ - ρ₂)).trace = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, map_sub, sub_eq_zero]
    simpa only [prob_def] using h v
  have hΔ_ker : φ Δ = 0 := hker (hM.mem_span_real hΔ)
  have hΔ_sq_tr : RCLike.re (Δᴴ * Δ).trace = 0 := by
    simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, hΔ.eq] using hΔ_ker
  have hΔ_sq : Δᴴ * Δ = 0 :=
    (Matrix.posSemidef_conjTranspose_mul_self Δ).re_trace_eq_zero_iff.mp hΔ_sq_tr
  have hΔ_zero : Δ = 0 := by
    ext i j
    have hdiag : ((Δᴴ * Δ) j j).re = 0 := by rw [hΔ_sq]; simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re] at hdiag
    have hterm : ‖Δ i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖Δ k j‖).mp hdiag
        i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)
  exact sub_eq_zero.mp hΔ_zero

/-- Tomographic state discrimination equivalence: on a nonempty finite system, a POVM `M`
separates all density matrices via its Born-rule outcome probabilities if and only if `M` is
informationally complete. -/
theorem isInfoComplete_iff_prob_injective_on_isDensityMatrix [Nonempty d]
    {M : PaperLib.Matrix.POVM d V ℂ} :
    (∀ ρ₁ ρ₂ : Matrix d d ℂ, ρ₁.IsDensityMatrix → ρ₂.IsDensityMatrix →
      (∀ v, M.prob ρ₁ v = M.prob ρ₂ v) → ρ₁ = ρ₂) ↔ M.IsInfoComplete := by
  refine ⟨fun hinj ↦ ?_, fun hM ρ₁ ρ₂ hρ₁ hρ₂ h ↦
    hM.prob_injective hρ₁.isHermitian hρ₂.isHermitian h⟩
  by_contra hnot
  let S₀ : Submodule ℝ (selfAdjoint (Matrix d d ℂ)) :=
    Submodule.span ℝ (Set.range fun v : V ↦
      (⟨M v, Matrix.isHermitian_iff_isSelfAdjoint.mp (M.isHermitian v)⟩ :
        selfAdjoint (Matrix d d ℂ)))
  have hne_top : S₀ ≠ ⊤ := by
    intro htop
    refine hnot (isInfoComplete_iff.mpr fun H hH ↦ ?_)
    have hmem : (⟨H, Matrix.isHermitian_iff_isSelfAdjoint.mp hH⟩ :
        selfAdjoint (Matrix d d ℂ)) ∈ S₀ := by
      rw [htop]
      trivial
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    refine Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, ?_⟩
    have hsub := congrArg Subtype.val hc
    simpa [Finsupp.sum] using hsub
  obtain ⟨φ, hφ_ne, hker⟩ := Submodule.exists_le_ker_of_lt_top S₀ (lt_top_iff_ne_top.mpr hne_top)
  obtain ⟨Δ, hΔ, hpair⟩ := exists_hermitian_pairing_of_linearMap φ
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    apply hφ_ne
    ext ⟨H, hH⟩
    have hH' : H.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr hH
    have hp := hpair H hH'
    rw [h0, Matrix.zero_mul, Matrix.trace_zero, map_zero] at hp
    exact hp.symm
  have hprob_zero : ∀ v : V, M.prob Δ v = 0 := by
    intro v
    rw [PaperLib.Matrix.POVM.prob_def]
    have hcomm : (M v * Δ).trace = (Δ * M v).trace := Matrix.trace_mul_comm (M v) Δ
    rw [hcomm, hpair (M v) (M.isHermitian v)]
    exact LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨v, rfl⟩))
  have hΔ_tr : Δ.trace = 0 := by
    have hre : RCLike.re Δ.trace = 0 := by
      calc RCLike.re Δ.trace = RCLike.re ((1 : Matrix d d ℂ) * Δ).trace := by
            rw [Matrix.one_mul]
        _ = RCLike.re ((∑ v : V, M v) * Δ).trace := by
            rw [M.sum_coe_eq_one]
        _ = ∑ v : V, M.prob Δ v := by
            simp_rw [Finset.sum_mul, Matrix.trace_sum, map_sum, PaperLib.Matrix.POVM.prob_def]
        _ = 0 := Finset.sum_eq_zero fun v _ ↦ hprob_zero v
    have him : Δ.trace.im = 0 := by
      have hconj : star Δ.trace = Δ.trace := by
        rw [← Matrix.trace_conjTranspose, hΔ.eq]
      exact Complex.conj_eq_iff_im.mp hconj
    exact Complex.ext (by simpa using hre) him
  let n : ℝ := Fintype.card d
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let ρ₀ : Matrix d d ℂ := (n⁻¹ : ℂ) • (1 : Matrix d d ℂ)
  have hρ₀_tr : ρ₀.trace = 1 := by
    simp only [ρ₀, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, n]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn_pos.ne')
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hΔ.eigenvalues i|) + 1
  have hB_pos : 0 < B := by
    have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hΔ.eigenvalues i|) := by
      obtain ⟨i₀⟩ := ‹Nonempty d›
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun i ↦ |hΔ.eigenvalues i|) (Finset.mem_univ i₀))
    linarith
  let ε : ℝ := n⁻¹ / B
  have hε_pos : 0 < ε := div_pos (inv_pos.mpr hn_pos) hB_pos
  set U : Matrix d d ℂ := (hΔ.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hΔ.eigenvectorUnitary
  have hspec : Δ = U * Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hΔ.spectral_theorem
  have hpsd : ∀ s : ℝ, |s| ≤ 1 → (ρ₀ + (s * ε) • Δ).PosSemidef := by
    intro s hs
    have hdiag_nn : ∀ i : d, 0 ≤ n⁻¹ + (s * ε) * hΔ.eigenvalues i := by
      intro i
      have hi : |hΔ.eigenvalues i| ≤ B := by
        have hle := Finset.le_sup' (fun j ↦ |hΔ.eigenvalues j|) (Finset.mem_univ i)
        linarith
      have hmul_le : |s * hΔ.eigenvalues i| ≤ B := by
        rw [abs_mul]
        calc |s| * |hΔ.eigenvalues i| ≤ 1 * B :=
              mul_le_mul hs hi (abs_nonneg _) zero_le_one
          _ = B := one_mul B
      have hneg : -B ≤ s * hΔ.eigenvalues i := (abs_le.mp hmul_le).1
      have h1 : -n⁻¹ ≤ (s * hΔ.eigenvalues i) * (n⁻¹ / B) := by
        calc -n⁻¹ = (-B) * (n⁻¹ / B) := by
              field_simp [hB_pos.ne']
          _ ≤ (s * hΔ.eigenvalues i) * (n⁻¹ / B) :=
              mul_le_mul_of_nonneg_right hneg (div_nonneg (inv_nonneg.mpr hn_pos.le) hB_pos.le)
      linarith
    have hdecomp : ρ₀ + (s * ε) • Δ =
        U * Matrix.diagonal (fun i ↦ ((n⁻¹ + (s * ε) * hΔ.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      have h1 : ρ₀ = U * Matrix.diagonal (fun _ : d ↦ (n⁻¹ : ℂ)) * Uᴴ := by
        have hdiag1 : Matrix.diagonal (fun _ : d ↦ (n⁻¹ : ℂ)) =
            (n⁻¹ : ℂ) • (1 : Matrix d d ℂ) := by
          ext i j
          simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hdiag1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
      have h2 : (s * ε) • Δ =
          U * Matrix.diagonal (fun i ↦ (((s * ε) * hΔ.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
        calc (s * ε) • Δ
            = ((s * ε : ℝ) : ℂ) •
                (U * Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) * Uᴴ) := by
                conv_lhs => rw [hspec]
                ext i j
                simp [Complex.real_smul]
          _ = U * Matrix.diagonal (fun i ↦ (((s * ε) * hΔ.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
                rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
                congr 2
                ext i j
                by_cases hij : i = j <;> simp [hij]
      rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      congr 2
      ext i
      push_cast
      ring
    rw [hdecomp]
    exact (Matrix.PosSemidef.diagonal fun i ↦
      Complex.zero_le_real.mpr (hdiag_nn i)).mul_mul_conjTranspose_same U
  have hpsd1 : (ρ₀ + ε • Δ).PosSemidef := by
    simpa only [one_mul] using hpsd 1 (by norm_num)
  let ρ₁ : Matrix d d ℂ := ρ₀ + ε • Δ
  let ρ₂ : Matrix d d ℂ := ρ₀ + (-1 * ε) • Δ
  have hρ₁ : ρ₁.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨hpsd1, ?_⟩
    simp only [ρ₁, Matrix.trace_add, Matrix.trace_smul, hρ₀_tr, hΔ_tr, smul_zero, add_zero]
  have hρ₂ : ρ₂.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨hpsd (-1) (by norm_num), ?_⟩
    simp only [ρ₂, Matrix.trace_add, Matrix.trace_smul, hρ₀_tr, hΔ_tr, smul_zero, add_zero]
  have hprob_eq : ∀ v : V, M.prob ρ₁ v = M.prob ρ₂ v := by
    intro v
    have hadd : ∀ c : ℝ, M.prob (ρ₀ + c • Δ) v = M.prob ρ₀ v + c * M.prob Δ v := by
      intro c
      simp only [PaperLib.Matrix.POVM.prob_def, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, map_add, RCLike.re_eq_complex_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hadd ε, hadd (-1 * ε), hprob_zero v, mul_zero, mul_zero]
  have hρ_eq := hinj ρ₁ ρ₂ hρ₁ hρ₂ hprob_eq
  have hΔ_smul : ((2 * ε : ℝ) : ℂ) • Δ = 0 := by
    have hdiff : ρ₁ - ρ₂ = ((2 * ε : ℝ) : ℂ) • Δ := by
      ext i j
      simp only [ρ₁, ρ₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.real_smul]
      push_cast
      ring
    rw [← hdiff, hρ_eq, sub_self]
  have h2ε : ((2 * ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact hΔ_ne ((smul_eq_zero.mp hΔ_smul).resolve_left h2ε)

end InformationalCompleteness

section MinimalAndOvercomplete

variable {d V : Type*} [Fintype d] [DecidableEq d] [Fintype V]

/-- An informationally complete POVM `M` is *minimally complete* if the number of outcomes equals
`Fintype.card d ^ 2`. -/
def IsMinimallyComplete (M : PaperLib.Matrix.POVM d V ℂ) : Prop :=
  M.IsInfoComplete ∧ Fintype.card V = Fintype.card d ^ 2

/-- Definitional unfolding of `PaperLib.Matrix.POVM.IsMinimallyComplete`. -/
theorem isMinimallyComplete_def (M : PaperLib.Matrix.POVM d V ℂ) :
    M.IsMinimallyComplete = (M.IsInfoComplete ∧ Fintype.card V = Fintype.card d ^ 2) := by
  rfl

/-- Characterization of `PaperLib.Matrix.POVM.IsMinimallyComplete`. -/
@[simp, grind =]
theorem isMinimallyComplete_iff {M : PaperLib.Matrix.POVM d V ℂ} :
    M.IsMinimallyComplete ↔ M.IsInfoComplete ∧ Fintype.card V = Fintype.card d ^ 2 := by
  exact Iff.rfl

/-- A minimally complete POVM is informationally complete. -/
theorem IsMinimallyComplete.isInfoComplete {M : PaperLib.Matrix.POVM d V ℂ}
    (hM : M.IsMinimallyComplete) : M.IsInfoComplete :=
  (isMinimallyComplete_iff.mp hM).1

/-- A minimally complete POVM on a `d`-dimensional system has `Fintype.card d ^ 2` outcomes. -/
theorem IsMinimallyComplete.card_eq {M : PaperLib.Matrix.POVM d V ℂ}
    (hM : M.IsMinimallyComplete) : Fintype.card V = Fintype.card d ^ 2 :=
  (isMinimallyComplete_iff.mp hM).2

/-- An informationally complete POVM `M` is *overcomplete* if the number of outcomes strictly
exceeds `Fintype.card d ^ 2`. -/
def IsOvercomplete (M : PaperLib.Matrix.POVM d V ℂ) : Prop :=
  M.IsInfoComplete ∧ Fintype.card d ^ 2 < Fintype.card V

/-- Definitional unfolding of `PaperLib.Matrix.POVM.IsOvercomplete`. -/
theorem isOvercomplete_def (M : PaperLib.Matrix.POVM d V ℂ) :
    M.IsOvercomplete = (M.IsInfoComplete ∧ Fintype.card d ^ 2 < Fintype.card V) := by
  rfl

/-- Characterization of `PaperLib.Matrix.POVM.IsOvercomplete`. -/
@[simp, grind =]
theorem isOvercomplete_iff {M : PaperLib.Matrix.POVM d V ℂ} :
    M.IsOvercomplete ↔ M.IsInfoComplete ∧ Fintype.card d ^ 2 < Fintype.card V := by
  exact Iff.rfl

/-- An overcomplete POVM is informationally complete. -/
theorem IsOvercomplete.isInfoComplete {M : PaperLib.Matrix.POVM d V ℂ}
    (hM : M.IsOvercomplete) : M.IsInfoComplete :=
  (isOvercomplete_iff.mp hM).1

/-- An overcomplete POVM on a `d`-dimensional system has strictly more than `Fintype.card d ^ 2`
outcomes. -/
theorem IsOvercomplete.card_gt {M : PaperLib.Matrix.POVM d V ℂ}
    (hM : M.IsOvercomplete) : Fintype.card d ^ 2 < Fintype.card V :=
  (isOvercomplete_iff.mp hM).2

/-- Every informationally complete POVM on a `d`-dimensional space has at least `Fintype.card d ^ 2`
outcomes. -/
theorem card_outcomes_ge_sq_of_isInfoComplete {M : PaperLib.Matrix.POVM d V ℂ}
    (hM : M.IsInfoComplete) :
    Fintype.card d ^ 2 ≤ Fintype.card V := by
  have hspan : Submodule.span ℂ (Set.range M) = ⊤ :=
    isInfoComplete_iff_span_complex_eq_top.mp hM
  have hfin : Module.finrank ℂ (Matrix d d ℂ) = Fintype.card d ^ 2 := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  rw [← hfin, ← finrank_top ℂ (Matrix d d ℂ), ← hspan]
  exact finrank_range_le_card (R := ℂ) (b := M)

/-- The measurement operators of a minimally complete POVM are `ℂ`-linearly independent. -/
theorem IsMinimallyComplete.linearIndependent {M : PaperLib.Matrix.POVM d V ℂ}
    (hM : M.IsMinimallyComplete) :
    LinearIndependent ℂ M := by
  have hspan : Submodule.span ℂ (Set.range M) = ⊤ :=
    isInfoComplete_iff_span_complex_eq_top.mp hM.isInfoComplete
  rw [linearIndependent_iff_card_eq_finrank_span, hM.card_eq]
  change Fintype.card d ^ 2 = Module.finrank ℂ (Submodule.span ℂ (Set.range M))
  rw [hspan, finrank_top ℂ (Matrix d d ℂ), Module.finrank_matrix, Module.finrank_self,
    mul_one, sq]

/-- Every Hermitian operator `ρ` admits a unique real expansion `ρ = ∑ v, (ξ v : ℂ) • M v` in the
effects of a minimally complete POVM `M`. -/
theorem IsMinimallyComplete.existsUnique_expand {M : PaperLib.Matrix.POVM d V ℂ}
    (hM : M.IsMinimallyComplete) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    ∃! ξ : V → ℝ, ρ = ∑ v, (ξ v : ℂ) • M v := by
  obtain ⟨ξ₀, hξ₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hM.isInfoComplete.mem_span_real hρ)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hξ₀
  have hξ₀' : ρ = ∑ v, (ξ₀ v : ℂ) • M v := by
    rw [← hξ₀]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ext i j
    simp [Complex.real_smul]
  have hlin : LinearIndependent ℂ M := hM.linearIndependent
  refine ⟨ξ₀, hξ₀', fun ξ hξ ↦ ?_⟩
  have hdiff : ∑ v, ((ξ v - ξ₀ v : ℝ) : ℂ) • M v = 0 := by
    simp_rw [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, ← hξ, ← hξ₀', sub_self]
  have hcoeff := Fintype.linearIndependent_iff.mp hlin (fun v ↦ ((ξ v - ξ₀ v : ℝ) : ℂ)) hdiff
  ext v
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (hcoeff v))

omit [DecidableEq d] in
private lemma one_le_re_trace_of_isHermitian_idempotent_ne_zero {P : Matrix d d ℂ}
    (hH : P.IsHermitian) (hIdem : P * P = P) (hne : P ≠ 0) :
    1 ≤ RCLike.re P.trace := by
  classical
  have hne_eig : ∃ i : d, hH.eigenvalues i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have hspec := hH.spectral_theorem
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = (0 : Matrix d d ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, hall]
    rw [Unitary.conjStarAlgAut_apply, hdiag, mul_zero, zero_mul] at hspec
    exact hspec
  obtain ⟨i₀, hi₀⟩ := hne_eig
  have heig_idem : ∀ i : d, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    set U : Matrix d d ℂ := (hH.eigenvectorUnitary : Matrix d d ℂ)
    set D : Matrix d d ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hspec : P = U * D * Uᴴ := by
      simpa only [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    have h2 : Uᴴ * P * U = D := by
      calc Uᴴ * P * U = Uᴴ * (U * D * Uᴴ) * U := by rw [hspec]
        _ = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    have h3 : Uᴴ * (P * P) * U = D * D := by
      calc Uᴴ * (P * P) * U = Uᴴ * ((U * D * Uᴴ) * (U * D * Uᴴ)) * U := by rw [hspec]
        _ = (Uᴴ * U) * D * (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = D * D := by rw [hUU, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    have hsq_diag : D * D = D := by
      rw [← h3, ← h2, hIdem]
    have hEntry := congrFun₂ hsq_diag i i
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at hEntry
    have hmul : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hi₀_one : hH.eigenvalues i₀ = 1 := (heig_idem i₀).resolve_left hi₀
  have hnonneg : ∀ i : d, 0 ≤ hH.eigenvalues i := fun i ↦ by
    rcases heig_idem i with h0 | h1
    · rw [h0]
    · rw [h1]; exact zero_le_one
  rw [hH.trace_eq_sum_eigenvalues]
  simp only [map_sum, RCLike.ofReal_re]
  calc (1 : ℝ) = hH.eigenvalues i₀ := hi₀_one.symm
    _ ≤ ∑ i : d, hH.eigenvalues i :=
        Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ i₀)

/-- In dimension `Fintype.card d > 1`, no sharp (projective) POVM is informationally
complete. -/
theorem IsSharp.not_isInfoComplete {M : PaperLib.Matrix.POVM d V ℂ} (hM : M.IsSharp)
    (hd : 1 < Fintype.card d) : ¬ M.IsInfoComplete := by
  intro hIC
  let S_nz : Finset V := Finset.univ.filter (fun v ↦ M v ≠ 0)
  have hcard_le : S_nz.card ≤ Fintype.card d := by
    have h1 : (S_nz.card : ℝ) ≤ Fintype.card d := by
      calc (S_nz.card : ℝ) = ∑ _ ∈ S_nz, (1 : ℝ) := by simp
        _ ≤ ∑ v ∈ S_nz, RCLike.re (M v).trace := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hne : M v ≠ 0 := (Finset.mem_filter.mp hv).2
            exact one_le_re_trace_of_isHermitian_idempotent_ne_zero
              (M.isHermitian v) (hM v) hne
        _ ≤ ∑ v : V, RCLike.re (M v).trace := by
            refine Finset.sum_le_univ_sum_of_nonneg fun v ↦ ?_
            exact (RCLike.nonneg_iff.mp (M.posSemidef v).trace_nonneg).1
        _ = (Fintype.card d : ℝ) := by
            rw [← map_sum, ← Matrix.trace_sum, M.sum_coe_eq_one, Matrix.trace_one]
            simp
    exact_mod_cast h1
  have hspan_le : Submodule.span ℂ (Set.range M) ≤ Submodule.span ℂ (M '' (S_nz : Set V)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    by_cases hv : M v = 0
    · rw [hv]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ v, hv⟩), rfl⟩
  have hfin_span : Module.finrank ℂ (Submodule.span ℂ (Set.range M)) ≤ Fintype.card d := by
    calc Module.finrank ℂ (Submodule.span ℂ (Set.range M))
        ≤ Module.finrank ℂ (Submodule.span ℂ (M '' (S_nz : Set V))) :=
          Submodule.finrank_mono hspan_le
      _ ≤ (S_nz.image M).card := by
          rw [← Finset.coe_image]
          exact finrank_span_finset_le_card (S_nz.image M)
      _ ≤ S_nz.card := Finset.card_image_le
      _ ≤ Fintype.card d := hcard_le
  have hIC_fin := isInfoComplete_iff_finrank_span_complex.mp hIC
  rw [hIC_fin] at hfin_span
  nlinarith

end MinimalAndOvercomplete

section KrausPOVM

variable {d V : Type*} [Fintype d] [DecidableEq d] [Fintype V]

/-- The POVM with effects `M v = (K v)ᴴ * K v` induced by a family of Kraus measurement operators
`K : V → Matrix d d ℂ` satisfying `∑ v, (K v)ᴴ * K v = 1`. -/
def ofKraus (K : V → Matrix d d ℂ) (hK : ∑ v, (K v)ᴴ * K v = 1) : PaperLib.Matrix.POVM d V ℂ where
  op v := (K v)ᴴ * K v
  posSemidef v := Matrix.posSemidef_conjTranspose_mul_self (K v)
  sum_eq_one := hK

/-- Definitional expansion of `PaperLib.Matrix.POVM.ofKraus` at an outcome `v`. -/
theorem ofKraus_def (K : V → Matrix d d ℂ) (hK : ∑ v, (K v)ᴴ * K v = 1) (v : V) :
    ofKraus K hK v = (K v)ᴴ * K v := by
  rfl

/-- Evaluation of `PaperLib.Matrix.POVM.ofKraus` at an outcome `v`. -/
@[simp, grind =]
theorem ofKraus_apply (K : V → Matrix d d ℂ) (hK : ∑ v, (K v)ᴴ * K v = 1) (v : V) :
    ofKraus K hK v = (K v)ᴴ * K v := by
  rfl

/-- Born-rule probability of a Kraus POVM `ofKraus K hK` expressed in terms of
`K v * ρ * (K v)ᴴ`. -/
theorem prob_ofKraus (K : V → Matrix d d ℂ) (hK : ∑ v, (K v)ᴴ * K v = 1)
    (ρ : Matrix d d ℂ) (v : V) :
    (ofKraus K hK).prob ρ v = RCLike.re ((K v * ρ * (K v)ᴴ).trace) := by
  rw [PaperLib.Matrix.POVM.prob_def, ofKraus_apply, Matrix.mul_assoc, Matrix.trace_mul_comm (K v)ᴴ]

end KrausPOVM

section PostMeasurementState

variable {d V : Type*} [Fintype d]

/-- The normalized post-measurement state `((K v * ρ * (K v)ᴴ).trace)⁻¹ • (K v * ρ * (K v)ᴴ)`
conditioned on observing outcome `v` under Kraus operators `K`. -/
def postMeasurementState (K : V → Matrix d d ℂ) (ρ : Matrix d d ℂ) (v : V) : Matrix d d ℂ :=
  ((K v * ρ * (K v)ᴴ).trace)⁻¹ • (K v * ρ * (K v)ᴴ)

/-- Definitional expansion of `PaperLib.Matrix.POVM.postMeasurementState`. -/
theorem postMeasurementState_def (K : V → Matrix d d ℂ) (ρ : Matrix d d ℂ) (v : V) :
    postMeasurementState K ρ v = ((K v * ρ * (K v)ᴴ).trace)⁻¹ • (K v * ρ * (K v)ᴴ) := by
  rfl

/-- Evaluation of `PaperLib.Matrix.POVM.postMeasurementState`. -/
@[simp, grind =]
theorem postMeasurementState_apply (K : V → Matrix d d ℂ) (ρ : Matrix d d ℂ) (v : V) :
    postMeasurementState K ρ v = ((K v * ρ * (K v)ᴴ).trace)⁻¹ • (K v * ρ * (K v)ᴴ) := by
  rfl

/-- Conditioning a density matrix `ρ` on a Kraus measurement outcome `v` with nonzero trace
`(K v * ρ * (K v)ᴴ).trace ≠ 0` yields a density matrix. -/
theorem postMeasurementState_isDensityMatrix {K : V → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (v : V) (htr : (K v * ρ * (K v)ᴴ).trace ≠ 0) :
    (postMeasurementState K ρ v).IsDensityMatrix := by
  classical
  set A : Matrix d d ℂ := K v * ρ * (K v)ᴴ
  have hA : A.PosSemidef := hρ.posSemidef.mul_mul_conjTranspose_same (K v)
  have hAne : A ≠ 0 := fun h0 ↦ htr (by simp [A, h0])
  have hpos : 0 < RCLike.re A.trace := hA.re_trace_pos_of_ne_zero hAne
  have hAtr_real : A.trace = ((RCLike.re A.trace : ℝ) : ℂ) := by
    rw [hA.1.trace_eq_sum_eigenvalues]
    simp
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [postMeasurementState_apply]
    have hsmul : A.trace⁻¹ • A = (RCLike.re A.trace)⁻¹ • A := by
      rw [hAtr_real]
      ext i j
      simp [Complex.real_smul]
    rw [hsmul]
    exact hA.smul (inv_nonneg.mpr hpos.le)
  · rw [postMeasurementState_apply]
    change (A.trace⁻¹ • A).trace = 1
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr]

/-- Conditioning a density matrix `ρ` on a Kraus measurement outcome `v` with strictly positive
Born-rule probability `0 < (ofKraus K hK).prob ρ v` yields a density matrix. -/
theorem postMeasurementState_isDensityMatrix_of_prob_pos [DecidableEq d] [Fintype V]
    {K : V → Matrix d d ℂ} (hK : ∑ v, (K v)ᴴ * K v = 1)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) {v : V}
    (hprob : 0 < (ofKraus K hK).prob ρ v) :
    (postMeasurementState K ρ v).IsDensityMatrix := by
  refine postMeasurementState_isDensityMatrix hρ v ?_
  rw [prob_ofKraus] at hprob
  intro hzero
  rw [hzero, map_zero] at hprob
  exact lt_irrefl 0 hprob

end PostMeasurementState

end PaperLib.Matrix.POVM

end
