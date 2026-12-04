module

public import PaperLib.Analysis.FredholmDeterminant.Perturbation
public import TauCeti.Analysis.InnerProductSpace.Complexification

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Fredholm Determinant on Real Hilbert Spaces via Complexification

This module develops the canonical Fredholm determinant $\det_{\mathbb{R}}(I + A)$ for trace-class
endomorphisms of a real Hilbert space `E` by passing to the $\ell^2$-norm Hilbert-space
complexification `WithLp 2 (TauCeti.Complexification E)` and complexified bounded operators
`ContinuousLinearMap.complexifyL2`.

## Main declarations

- `HilbertBasis.orthonormal_toLp_ofReal`, `HilbertBasis.top_le_span_toLp_ofReal_closure`,
  `HilbertBasis.complexifyL2`, `HilbertBasis.complexifyL2_def`,
  `HilbertBasis.complexifyL2_apply`: complexification of a real Hilbert basis
  `b : HilbertBasis ι ℝ E` to `HilbertBasis ι ℂ (WithLp 2 (TauCeti.Complexification E))` via
  `i ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal (b i))`.
- `ContinuousLinearMap.complexifyL2_hilbertBasis_apply`,
  `ContinuousLinearMap.complexifyL2_hilbertBasis_apply_of_eq_smul`: evaluation and eigenvector
  preservation of `A.complexifyL2` on `b.complexifyL2`.
- `ContinuousLinearMap.hilbertSchmidtEnergy_complexifyL2`,
  `ContinuousLinearMap.hilbertSchmidtNorm_complexifyL2`,
  `ContinuousLinearMap.isHilbertSchmidt_complexifyL2_iff`,
  `ContinuousLinearMap.IsHilbertSchmidt.nuclearENorm_complexifyL2_comp_lt_top`,
  `ContinuousLinearMap.IsHilbertSchmidt.nuclearENorm_complexifyL2_sq_lt_top`,
  `ContinuousLinearMap.IsHilbertSchmidt.nuclearENorm_complexifyL2_neg_sq_lt_top`: preservation of
  Hilbert–Schmidt energy, norm, and class under `complexifyL2`, and trace-class nuclearity of
  products and squares of real Hilbert–Schmidt operators.
- `ContinuousLinearMap.realFredholmDet`, `ContinuousLinearMap.realFredholmDet_def`,
  `ContinuousLinearMap.realFredholmDet_of_nuclearENorm_eq_top`,
  `ContinuousLinearMap.im_fredholmDet_complexifyL2`,
  `ContinuousLinearMap.fredholmDet_complexifyL2`: the real Fredholm determinant
  `A.realFredholmDet = (A.complexifyL2.fredholmDet).re` and unconditional vanishing of the
  imaginary part `(A.complexifyL2.fredholmDet).im = 0` for all bounded real operators `A`.
- `ContinuousLinearMap.realFredholmDet_zero`,
  `ContinuousLinearMap.abs_realFredholmDet_le_exp`,
  `ContinuousLinearMap.abs_realFredholmDet_sub_le`,
  `ContinuousLinearMap.tendsto_realFredholmDet_of_tendsto_nuclearENorm`,
  `ContinuousLinearMap.realFredholmDet_adjoint`,
  `ContinuousLinearMap.realFredholmDet_mul_formula`,
  `ContinuousLinearMap.realFredholmDet_comp_comm_of_left`,
  `ContinuousLinearMap.realFredholmDet_comp_comm_of_right`,
  `ContinuousLinearMap.realFredholmDet_comp_comm_of_isHilbertSchmidt`,
  `ContinuousLinearMap.realFredholmDet_conj_linearIsometryEquiv`,
  `ContinuousLinearMap.isUnit_one_add_iff_realFredholmDet_ne_zero`: zero evaluation, Hadamard and
  Lipschitz bounds, trace-norm continuity, adjoint invariance, multiplicativity, rectangular
  Sylvester–Weinstein–Aronszajn identities, orthogonal invariance, and the invertibility criterion.
- `ContinuousLinearMap.realFredholmDet_eq_tprod_of_hilbertBasis_diagonal`,
  `ContinuousLinearMap.realFredholmDet_neg_sq_of_hilbertBasis_eigenvalues`,
  `ContinuousLinearMap.realFredholmDet_neg_sq_pos_and_le_one`,
  `ContinuousLinearMap.tprod_one_sub_sq_pos_of_hilbertBasis_eigenvalues`,
  `ContinuousLinearMap.realFredholmDet_neg_sq_le_one_sub_sq`,
  `ContinuousLinearMap.realFredholmDet_neg_sq_lt_one_of_ne_zero`: infinite-product formulas for
  diagonal real trace-class operators and `-(T ^ 2)` of diagonalizable Hilbert–Schmidt operators,
  together with strict positivity and upper bounds when `|lam i| < 1`.
- `ContinuousLinearMap.exists_infiniteRank_realFredholmDet_neg_sq_mem_Ioo`,
  `ContinuousLinearMap.exists_eigenvalue_one_realFredholmDet_neg_sq_eq_zero`: concrete
  infinite-rank and boundary-sharpness witnesses on `lp (fun _ : ℕ ↦ ℝ) 2`.
-/

public section

open Filter Finset Topology InnerProductSpace TauCeti
open scoped ENNReal NNReal InnerProductSpace Matrix lp

/-! ### Complexification of a real Hilbert basis -/

namespace HilbertBasis

section ComplexifyL2

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Embedding a real Hilbert basis `b : HilbertBasis ι ℝ E` via
`i ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal (b i))` yields an orthonormal family over `ℂ` in
`WithLp 2 (TauCeti.Complexification E)`. -/
theorem orthonormal_toLp_ofReal (b : HilbertBasis ι ℝ E) :
    Orthonormal ℂ (fun i ↦ WithLp.toLp 2 (Complexification.ofReal (b i))) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have hb := orthonormal_iff_ite.1 b.orthonormal i j
  apply Complex.ext
  · simp only [WithLp.complexification_re_inner, Complexification.ofReal_re,
      Complexification.ofReal_im, inner_zero_left, add_zero, hb]
    split_ifs <;> simp
  · simp only [WithLp.complexification_im_inner, Complexification.ofReal_re,
      Complexification.ofReal_im, inner_zero_right, inner_zero_left, sub_self]
    split_ifs <;> simp

/-- The complex span of the embedded real Hilbert basis
`i ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal (b i))` is dense in
`WithLp 2 (TauCeti.Complexification E)`. -/
theorem top_le_span_toLp_ofReal_closure (b : HilbertBasis ι ℝ E) :
    ⊤ ≤ (Submodule.span ℂ
      (Set.range fun i ↦ WithLp.toLp 2 (Complexification.ofReal (b i)))).topologicalClosure := by
  let v : ι → WithLp 2 (Complexification E) :=
    fun i ↦ WithLp.toLp 2 (Complexification.ofReal (b i))
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range b)
  have hmem_ofReal (x : E) (hx : x ∈ S) :
      WithLp.toLp 2 (Complexification.ofReal x) ∈ Submodule.span ℂ (Set.range v) := by
    refine Submodule.span_induction
      (p := fun x _ ↦ WithLp.toLp 2 (Complexification.ofReal x) ∈ Submodule.span ℂ (Set.range v))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · have h0 : WithLp.toLp 2 (Complexification.ofReal (0 : E)) = 0 :=
        WithLp.ofLp_injective 2 (by simp)
      exact h0 ▸ Submodule.zero_mem _
    · intro x y _ _ hx' hy'
      have hadd : WithLp.toLp 2 (Complexification.ofReal (x + y)) =
          WithLp.toLp 2 (Complexification.ofReal x) +
            WithLp.toLp 2 (Complexification.ofReal y) :=
        WithLp.ofLp_injective 2 (by ext <;> simp)
      exact hadd ▸ Submodule.add_mem _ hx' hy'
    · intro r x _ hx'
      have hsmul : WithLp.toLp 2 (Complexification.ofReal (r • x)) =
          (r : ℂ) • WithLp.toLp 2 (Complexification.ofReal x) :=
        WithLp.ofLp_injective 2 (by ext <;> simp)
      exact hsmul ▸ Submodule.smul_mem _ (r : ℂ) hx'
  have hsub : S.complexifyL2 ≤ Submodule.span ℂ (Set.range v) := fun z hz ↦ by
    have hz_mem := (Submodule.mem_complexifyL2 S z).1 hz
    have hz_eq : z = WithLp.toLp 2 (Complexification.ofReal z.ofLp.re) +
        Complex.I • WithLp.toLp 2 (Complexification.ofReal z.ofLp.im) :=
      WithLp.ofLp_injective 2 (by
        rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
          Complexification.re_add_I_smul_im])
    exact hz_eq ▸ Submodule.add_mem _ (hmem_ofReal z.ofLp.re hz_mem.1)
      (Submodule.smul_mem _ Complex.I (hmem_ofReal z.ofLp.im hz_mem.2))
  have hdense_S : Dense (S : Set E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span
  have htop_S : S.complexifyL2.topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.1 (S.dense_complexifyL2_iff.2 hdense_S)
  exact htop_S.ge.trans (Submodule.topologicalClosure_mono hsub)

/-- **Complexified Hilbert basis.** Given a Hilbert basis `b : HilbertBasis ι ℝ E` of a real inner
product space `E`, `b.complexifyL2` is the complex Hilbert basis of the $\ell^2$ complexification
`WithLp 2 (TauCeti.Complexification E)` obtained by embedding each basis vector `b i` via
`x ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal x)`. -/
noncomputable def complexifyL2 (b : HilbertBasis ι ℝ E) :
    HilbertBasis ι ℂ (WithLp 2 (Complexification E)) :=
  have : CompleteSpace E := b.repr.toIsometryEquiv.completeSpace
  HilbertBasis.mk (orthonormal_toLp_ofReal b) (top_le_span_toLp_ofReal_closure b)

/-- Definitional characterization of `HilbertBasis.complexifyL2`. -/
theorem complexifyL2_def (b : HilbertBasis ι ℝ E) :
    b.complexifyL2 =
      (have : CompleteSpace E := b.repr.toIsometryEquiv.completeSpace
      HilbertBasis.mk (orthonormal_toLp_ofReal b) (top_le_span_toLp_ofReal_closure b)) :=
  (rfl)

/-- Pointwise evaluation of `HilbertBasis.complexifyL2`. -/
@[simp, grind =]
theorem complexifyL2_apply (b : HilbertBasis ι ℝ E) (i : ι) :
    b.complexifyL2 i = WithLp.toLp 2 (Complexification.ofReal (b i)) := by
  have : CompleteSpace E := b.repr.toIsometryEquiv.completeSpace
  exact congrFun
    (HilbertBasis.coe_mk (orthonormal_toLp_ofReal b) (top_le_span_toLp_ofReal_closure b)) i

end ComplexifyL2

end HilbertBasis

/-! ### Complexified basis action and Hilbert–Schmidt / trace-class transfer -/

namespace ContinuousLinearMap

section BasisAndHilbertSchmidt

variable {ι E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Evaluation of `A.complexifyL2` on a complexified Hilbert basis vector `b.complexifyL2 i`. -/
theorem complexifyL2_hilbertBasis_apply (A : E →L[ℝ] F) (b : HilbertBasis ι ℝ E) (i : ι) :
    A.complexifyL2 (b.complexifyL2 i) =
      WithLp.toLp 2 (Complexification.ofReal (A (b i))) := by
  rw [b.complexifyL2_apply, A.complexifyL2_toLp_ofReal]

/-- If `b i` is an eigenvector of `A : E →L[ℝ] E` with real eigenvalue `r`, then
`b.complexifyL2 i` is an eigenvector of `A.complexifyL2` with eigenvalue `(r : ℂ)`. -/
theorem complexifyL2_hilbertBasis_apply_of_eq_smul {A : E →L[ℝ] E} {b : HilbertBasis ι ℝ E}
    {i : ι} {r : ℝ} (hA : A (b i) = r • b i) :
    A.complexifyL2 (b.complexifyL2 i) = (r : ℂ) • b.complexifyL2 i := by
  rw [complexifyL2_hilbertBasis_apply, hA, b.complexifyL2_apply]
  exact WithLp.ofLp_injective 2 (by ext <;> simp)

/-- **Hilbert–Schmidt energy preservation under `complexifyL2`.** The Hilbert–Schmidt energy of
`A.complexifyL2` in `b.complexifyL2` equals the Hilbert–Schmidt energy of `A` in `b`. -/
@[simp, grind =]
theorem hilbertSchmidtEnergy_complexifyL2 (A : E →L[ℝ] F) (b : HilbertBasis ι ℝ E) :
    A.complexifyL2.hilbertSchmidtEnergy b.complexifyL2 = A.hilbertSchmidtEnergy b := by
  rw [hilbertSchmidtEnergy_def, hilbertSchmidtEnergy_def]
  refine tsum_congr fun i ↦ ?_
  rw [complexifyL2_hilbertBasis_apply, ← ofReal_norm, ← ofReal_norm,
    WithLp.complexification_norm_toLp_ofReal]

section Complete

variable [CompleteSpace E]

/-- **Hilbert–Schmidt norm preservation under `complexifyL2`.** -/
@[simp, grind =]
theorem hilbertSchmidtNorm_complexifyL2 (A : E →L[ℝ] F) :
    A.complexifyL2.hilbertSchmidtNorm = A.hilbertSchmidtNorm := by
  let b := (exists_hilbertBasis ℝ E).choose_spec.choose
  rw [A.complexifyL2.hilbertSchmidtNorm_eq_sqrt b.complexifyL2, A.hilbertSchmidtNorm_eq_sqrt b,
    hilbertSchmidtEnergy_complexifyL2]

/-- **Hilbert–Schmidt transfer under `complexifyL2`.** A bounded operator `A : E →L[ℝ] F` between
real Hilbert spaces is Hilbert–Schmidt if and only if `A.complexifyL2` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_complexifyL2_iff {A : E →L[ℝ] F} :
    A.complexifyL2.IsHilbertSchmidt ↔ A.IsHilbertSchmidt := by
  let b := (exists_hilbertBasis ℝ E).choose_spec.choose
  rw [A.complexifyL2.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b.complexifyL2,
    A.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b, hilbertSchmidtEnergy_complexifyL2]

variable [CompleteSpace F] [CompleteSpace G]

/-- The complexification of the composition `S ∘L T` of real Hilbert–Schmidt operators has finite
nuclear norm. -/
theorem IsHilbertSchmidt.nuclearENorm_complexifyL2_comp_lt_top {S : F →L[ℝ] G} {T : E →L[ℝ] F}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    (S ∘L T).complexifyL2.nuclearENorm < ∞ := by
  rw [complexifyL2_comp]
  exact (isHilbertSchmidt_complexifyL2_iff.2 hS).nuclearENorm_comp_lt_top
    (isHilbertSchmidt_complexifyL2_iff.2 hT)

/-- If `T : E →L[ℝ] E` is Hilbert–Schmidt on a real Hilbert space `E`, then `(T ^ 2).complexifyL2`
is trace-class (`nuclearENorm < ∞`). -/
theorem IsHilbertSchmidt.nuclearENorm_complexifyL2_sq_lt_top {T : E →L[ℝ] E}
    (hT : T.IsHilbertSchmidt) : (T ^ 2).complexifyL2.nuclearENorm < ∞ := by
  rw [sq]
  exact hT.nuclearENorm_complexifyL2_comp_lt_top hT

/-- If `T : E →L[ℝ] E` is Hilbert–Schmidt on a real Hilbert space `E`, then
`(-(T ^ 2)).complexifyL2` is trace-class (`nuclearENorm < ∞`). -/
theorem IsHilbertSchmidt.nuclearENorm_complexifyL2_neg_sq_lt_top {T : E →L[ℝ] E}
    (hT : T.IsHilbertSchmidt) : (-(T ^ 2)).complexifyL2.nuclearENorm < ∞ := by
  have hneg : (-(T ^ 2)).complexifyL2 = -(T ^ 2).complexifyL2 := by
    simpa only [complexifyL2ₗᵢ_apply] using (complexifyL2ₗᵢ E E).map_neg (T ^ 2)
  rw [hneg, nuclearENorm_neg]
  exact hT.nuclearENorm_complexifyL2_sq_lt_top

end Complete

end BasisAndHilbertSchmidt

/-! ### Real Fredholm determinant via complexification -/

section RealFredholmDet

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Real Fredholm determinant.** For a bounded operator `A : E →L[ℝ] E` on a real Hilbert space
`E`, `A.realFredholmDet` is the real part `(A.complexifyL2.fredholmDet).re` of the Fredholm
determinant of its $\ell^2$ complexification `A.complexifyL2`. Because `A.complexifyL2.fredholmDet`
always has vanishing imaginary part (`im_fredholmDet_complexifyL2`), `(A.realFredholmDet : ℂ)`
coincides identically with `A.complexifyL2.fredholmDet` (`fredholmDet_complexifyL2`); when
`A.complexifyL2.nuclearENorm = ∞`, it takes the totalized default value `0`. -/
noncomputable def realFredholmDet (A : E →L[ℝ] E) : ℝ :=
  (A.complexifyL2.fredholmDet).re

/-- Definitional unfolding of `ContinuousLinearMap.realFredholmDet`. -/
theorem realFredholmDet_def (A : E →L[ℝ] E) :
    A.realFredholmDet = (A.complexifyL2.fredholmDet).re :=
  (rfl)

/-- Totalized-value guard: `A.realFredholmDet = 0` whenever `A.complexifyL2.nuclearENorm = ∞`. -/
theorem realFredholmDet_of_nuclearENorm_eq_top {A : E →L[ℝ] E}
    (hA : A.complexifyL2.nuclearENorm = ∞) : A.realFredholmDet = 0 := by
  rw [realFredholmDet_def, fredholmDet_of_nuclearENorm_eq_top hA, Complex.zero_re]

/-- **Reality of the complexified Fredholm determinant.** For every bounded linear endomorphism
`A : E →L[ℝ] E` of a real Hilbert space `E` (in particular, for every self-adjoint operator),
`A.complexifyL2.fredholmDet` has vanishing imaginary part. -/
theorem im_fredholmDet_complexifyL2 (A : E →L[ℝ] E) :
    (A.complexifyL2.fredholmDet).im = 0 := by
  by_cases hA : A.complexifyL2.nuclearENorm < ∞
  · classical
    let b := (exists_hilbertBasis ℝ E).choose_spec.choose
    let ι := (exists_hilbertBasis ℝ E).choose
    have hlim := Complex.continuous_im.continuousAt.tendsto.comp
      (tendsto_det_one_add_matrix_hilbertBasis b.complexifyL2 hA)
    have him_zero (S : Finset ι) :
        (((1 : Matrix S S ℂ) +
          Matrix.of fun i j : S ↦
            ⟪b.complexifyL2 i, A.complexifyL2 (b.complexifyL2 j)⟫_ℂ).det).im = 0 := by
      have hmat : ((1 : Matrix S S ℂ) +
            Matrix.of fun i j : S ↦ ⟪b.complexifyL2 i, A.complexifyL2 (b.complexifyL2 j)⟫_ℂ) =
          (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix
            ((1 : Matrix S S ℝ) + Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℝ) := by
        ext i j
        apply Complex.ext <;> by_cases hij : i = j <;> simp [hij]
      rw [hmat, ← RingHom.map_det]
      exact Complex.ofReal_im _
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun S ↦ (him_zero S).symm)
  · rw [fredholmDet_of_nuclearENorm_eq_top (top_unique (not_lt.1 hA)), Complex.zero_im]

/-- **Exact complexification identity for `realFredholmDet`.** For every bounded operator
`A : E →L[ℝ] E` on a real Hilbert space `E` (including every self-adjoint operator),
`A.complexifyL2.fredholmDet = (A.realFredholmDet : ℂ)`. -/
theorem fredholmDet_complexifyL2 (A : E →L[ℝ] E) :
    A.complexifyL2.fredholmDet = (A.realFredholmDet : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, realFredholmDet_def]
  · rw [Complex.ofReal_im, im_fredholmDet_complexifyL2]

/-- The real Fredholm determinant of the zero operator equals `1`. -/
@[simp, grind =]
theorem realFredholmDet_zero : (0 : E →L[ℝ] E).realFredholmDet = 1 := by
  rw [realFredholmDet_def, complexifyL2_zero, fredholmDet_zero, Complex.one_re]

/-- **Hadamard exponential bound for the real Fredholm determinant.** Whenever
`A.complexifyL2.nuclearENorm < ∞`, one has
`|A.realFredholmDet| ≤ Real.exp A.complexifyL2.nuclearENorm.toReal`. -/
theorem abs_realFredholmDet_le_exp {A : E →L[ℝ] E} (hA : A.complexifyL2.nuclearENorm < ∞) :
    |A.realFredholmDet| ≤ Real.exp A.complexifyL2.nuclearENorm.toReal := by
  rw [realFredholmDet_def]
  exact (Complex.abs_re_le_norm _).trans (norm_fredholmDet_le_exp hA)

/-- **Local Lipschitz perturbation estimate for the real Fredholm determinant.** For any two real
operators `A, B : E →L[ℝ] E` with complexified trace norm `< ∞`,
`|A.realFredholmDet - B.realFredholmDet|` is bounded by `(A - B).complexifyL2.nuclearENorm.toReal`
times `Real.exp (max A.complexifyL2.nuclearENorm.toReal B.complexifyL2.nuclearENorm.toReal + 1)`. -/
theorem abs_realFredholmDet_sub_le {A B : E →L[ℝ] E}
    (hA : A.complexifyL2.nuclearENorm < ∞) (hB : B.complexifyL2.nuclearENorm < ∞) :
    |A.realFredholmDet - B.realFredholmDet| ≤
      (A - B).complexifyL2.nuclearENorm.toReal *
        Real.exp
          (max A.complexifyL2.nuclearENorm.toReal B.complexifyL2.nuclearENorm.toReal + 1) := by
  have hsub : (A - B).complexifyL2 = A.complexifyL2 - B.complexifyL2 := by
    simpa only [complexifyL2ₗᵢ_apply] using (complexifyL2ₗᵢ E E).map_sub A B
  rw [realFredholmDet_def, realFredholmDet_def, ← Complex.sub_re, hsub]
  exact (Complex.abs_re_le_norm _).trans (norm_fredholmDet_sub_le hA hB)

/-- **Trace-norm continuity of the real Fredholm determinant.** -/
theorem tendsto_realFredholmDet_of_tendsto_nuclearENorm {α : Type*} {l : Filter α}
    {A_n : α → E →L[ℝ] E} {A : E →L[ℝ] E}
    (hA : A.complexifyL2.nuclearENorm < ∞)
    (hAn : ∀ᶠ n in l, (A_n n).complexifyL2.nuclearENorm < ∞)
    (hlim : Tendsto (fun n ↦ (A_n n - A).complexifyL2.nuclearENorm.toReal) l (𝓝 0)) :
    Tendsto (fun n ↦ (A_n n).realFredholmDet) l (𝓝 A.realFredholmDet) := by
  have hlim' : Tendsto (fun n ↦ ((A_n n).complexifyL2 - A.complexifyL2).nuclearENorm.toReal) l
      (𝓝 0) :=
    hlim.congr fun n ↦ by
      have hsub : (A_n n - A).complexifyL2 = (A_n n).complexifyL2 - A.complexifyL2 := by
        simpa only [complexifyL2ₗᵢ_apply] using (complexifyL2ₗᵢ E E).map_sub (A_n n) A
      rw [hsub]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_fredholmDet_of_tendsto_nuclearENorm hA hAn hlim')

/-- **Adjoint invariance of the real Fredholm determinant.** For every bounded operator
`A : E →L[ℝ] E`, `(adjoint A).realFredholmDet = A.realFredholmDet`. -/
@[simp, grind =]
theorem realFredholmDet_adjoint (A : E →L[ℝ] E) :
    (adjoint A).realFredholmDet = A.realFredholmDet := by
  rw [realFredholmDet_def, ← adjoint_complexifyL2, fredholmDet_adjoint, Complex.conj_re,
    ← realFredholmDet_def]

/-- **Multiplicativity of the real Fredholm determinant.** For all real operators
`A, B : E →L[ℝ] E` with `A.complexifyL2.nuclearENorm < ∞` and `B.complexifyL2.nuclearENorm < ∞`,
`(A + B + A ∘L B).realFredholmDet = A.realFredholmDet * B.realFredholmDet`. -/
theorem realFredholmDet_mul_formula {A B : E →L[ℝ] E}
    (hA : A.complexifyL2.nuclearENorm < ∞) (hB : B.complexifyL2.nuclearENorm < ∞) :
    (A + B + A ∘L B).realFredholmDet = A.realFredholmDet * B.realFredholmDet := by
  have h := fredholmDet_mul_formula hA hB
  rw [← complexifyL2_comp, ← complexifyL2_add, ← complexifyL2_add,
    fredholmDet_complexifyL2, fredholmDet_complexifyL2, fredholmDet_complexifyL2,
    ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- **Rectangular Sylvester–Weinstein–Aronszajn identity on real Hilbert spaces (left trace-class
factor).** -/
theorem realFredholmDet_comp_comm_of_left {A : E →L[ℝ] F} (hA : A.complexifyL2.nuclearENorm < ∞)
    (B : F →L[ℝ] E) : (A ∘L B).realFredholmDet = (B ∘L A).realFredholmDet := by
  rw [realFredholmDet_def, realFredholmDet_def, complexifyL2_comp, complexifyL2_comp,
    fredholmDet_comp_comm_of_left hA B.complexifyL2]

/-- **Rectangular Sylvester–Weinstein–Aronszajn identity on real Hilbert spaces (right trace-class
factor).** -/
theorem realFredholmDet_comp_comm_of_right (A : E →L[ℝ] F) {B : F →L[ℝ] E}
    (hB : B.complexifyL2.nuclearENorm < ∞) :
    (A ∘L B).realFredholmDet = (B ∘L A).realFredholmDet :=
  (realFredholmDet_comp_comm_of_left hB A).symm

/-- **Rectangular Sylvester–Weinstein–Aronszajn identity on real Hilbert spaces for Hilbert–Schmidt
pairs.** -/
theorem realFredholmDet_comp_comm_of_isHilbertSchmidt {A : E →L[ℝ] F} {B : F →L[ℝ] E}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    (A ∘L B).realFredholmDet = (B ∘L A).realFredholmDet := by
  rw [realFredholmDet_def, realFredholmDet_def, complexifyL2_comp, complexifyL2_comp,
    fredholmDet_comp_comm_of_isHilbertSchmidt (isHilbertSchmidt_complexifyL2_iff.2 hA)
      (isHilbertSchmidt_complexifyL2_iff.2 hB)]

/-- **Orthogonal invariance of the real Fredholm determinant.** Conjugating `A : E →L[ℝ] E` by any
real linear isometric equivalence `U : E ≃ₗᵢ[ℝ] E` preserves `A.realFredholmDet`. -/
theorem realFredholmDet_conj_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E) :
    (U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap).realFredholmDet = A.realFredholmDet := by
  let uL := U.toLinearIsometry.toContinuousLinearMap.complexifyL2
  let uR := U.symm.toLinearIsometry.toContinuousLinearMap.complexifyL2
  have huL_norm (z : WithLp 2 (Complexification E)) : ‖uL z‖ = ‖z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
      WithLp.complexification_norm_sq_eq]
    simp [uL, U.norm_map]
  have hlr : uR ∘L uL = ContinuousLinearMap.id ℂ _ := by
    rw [← complexifyL2_comp, ← complexifyL2_id]
    exact congrArg complexifyL2 (ContinuousLinearMap.ext fun x ↦ U.symm_apply_apply x)
  have hrl : uL ∘L uR = ContinuousLinearMap.id ℂ _ := by
    rw [← complexifyL2_comp, ← complexifyL2_id]
    exact congrArg complexifyL2 (ContinuousLinearMap.ext fun x ↦ U.apply_symm_apply x)
  let Uℂ : WithLp 2 (Complexification E) ≃ₗᵢ[ℂ] WithLp 2 (Complexification E) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap uL.toLinearMap uR.toLinearMap
        (congrArg toLinearMap hrl) (congrArg toLinearMap hlr)
      norm_map' := huL_norm }
  rw [realFredholmDet_def, realFredholmDet_def, complexifyL2_comp, complexifyL2_comp]
  exact congrArg Complex.re (fredholmDet_conj_linearIsometryEquiv Uℂ A.complexifyL2)

/-- **Invertibility criterion for the real Fredholm determinant.** For every `A : E →L[ℝ] E` with
`A.complexifyL2.nuclearENorm < ∞`, `1 + A` is invertible in `E →L[ℝ] E` if and only if
`A.realFredholmDet ≠ 0`. -/
theorem isUnit_one_add_iff_realFredholmDet_ne_zero {A : E →L[ℝ] E}
    (hA : A.complexifyL2.nuclearENorm < ∞) :
    IsUnit (1 + A) ↔ A.realFredholmDet ≠ 0 := by
  have h1A : (1 + A).complexifyL2 = 1 + A.complexifyL2 := by
    have hm := map_add (complexifyL2StarAlgHom E) 1 A
    rwa [map_one, complexifyL2StarAlgHom_apply, complexifyL2StarAlgHom_apply] at hm
  have hunit_iff : IsUnit (1 + A) ↔ IsUnit (1 + A.complexifyL2) := by
    refine ⟨fun hu ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · have hu' : IsUnit (complexifyL2StarAlgHom E (1 + A)) :=
        IsUnit.map (complexifyL2StarAlgHom E) hu
      rwa [complexifyL2StarAlgHom_apply, h1A] at hu'
    · let inj : E →L[ℝ] WithLp 2 (Complexification E) :=
        LinearMap.mkContinuous
          { toFun x := WithLp.toLp 2 (Complexification.ofReal x)
            map_add' x y := WithLp.ofLp_injective 2 (by ext <;> simp)
            map_smul' r x := WithLp.ofLp_injective 2 (by ext <;> simp) }
          1 fun x ↦ by simp
      let proj : WithLp 2 (Complexification E) →L[ℝ] E :=
        LinearMap.mkContinuous
          { toFun z := z.ofLp.re
            map_add' _ _ := by simp
            map_smul' _ _ := by simp }
          1 fun z ↦ by
            change ‖z.ofLp.re‖ ≤ 1 * ‖z‖
            rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
              WithLp.complexification_norm_sq_eq]
            linarith [sq_nonneg ‖z.ofLp.im‖]
      let invR : E →L[ℝ] E := proj ∘L (u.inv.restrictScalars ℝ) ∘L inj
      have hre_1A (z : WithLp 2 (Complexification E)) :
          ((1 + A.complexifyL2) z).ofLp.re = (1 + A) z.ofLp.re := by
        change (z + A.complexifyL2 z).ofLp.re = z.ofLp.re + A z.ofLp.re
        simp
      refine ⟨⟨1 + A, invR, ?_, ?_⟩, rfl⟩
      · ext x
        have huv : (1 + A.complexifyL2) (u.inv (inj x)) = inj x :=
          hu ▸ congrArg (fun L ↦ L (inj x)) u.val_inv
        have happ : ((1 + A) * invR) x = (1 + A) (u.inv (inj x)).ofLp.re := by
          rw [mul_def]
          simp [invR, proj]
        calc ((1 + A) * invR) x = (1 + A) (u.inv (inj x)).ofLp.re := happ
          _ = ((1 + A.complexifyL2) (u.inv (inj x))).ofLp.re := (hre_1A _).symm
          _ = (inj x).ofLp.re := by rw [huv]
          _ = x := by simp [inj]
      · ext x
        have h1Ax : inj ((1 + A) x) = (1 + A.complexifyL2) (inj x) := by
          change WithLp.toLp 2 (Complexification.ofReal (x + A x)) =
            inj x + A.complexifyL2 (inj x)
          exact WithLp.ofLp_injective 2 (by ext <;> simp [inj])
        have huv : u.inv ((1 + A.complexifyL2) (inj x)) = inj x :=
          hu ▸ congrArg (fun L ↦ L (inj x)) u.inv_val
        have happ : (invR * (1 + A)) x = (u.inv (inj ((1 + A) x))).ofLp.re := by
          rw [mul_def]
          simp [invR, proj]
        calc (invR * (1 + A)) x = (u.inv (inj ((1 + A) x))).ofLp.re := happ
          _ = (u.inv ((1 + A.complexifyL2) (inj x))).ofLp.re := by rw [h1Ax]
          _ = (inj x).ofLp.re := by rw [huv]
          _ = x := by simp [inj]
  rw [hunit_iff, isUnit_one_add_iff_fredholmDet_ne_zero hA, fredholmDet_complexifyL2, ne_eq,
    Complex.ofReal_eq_zero]

end RealFredholmDet

/-! ### Diagonal and Hilbert–Schmidt eigenbasis infinite-product formulas -/

section DiagonalAndEigenbasis

variable {ι E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Infinite-product formula for diagonal real trace-class operators.** If `A : E →L[ℝ] E` is
diagonal in a Hilbert basis `b : HilbertBasis ι ℝ E` with absolutely summable real eigenvalues
`c : ι → ℝ`, then `A.complexifyL2` is trace-class, `fun i ↦ 1 + c i` is multipliable in `ℝ`, and
`A.realFredholmDet = ∏' i, (1 + c i)`. -/
theorem realFredholmDet_eq_tprod_of_hilbertBasis_diagonal (b : HilbertBasis ι ℝ E)
    {A : E →L[ℝ] E} {c : ι → ℝ} (hc : Summable fun i ↦ |c i|)
    (hA : ∀ i, A (b i) = c i • b i) :
    A.complexifyL2.nuclearENorm < ∞ ∧
      Multipliable (fun i ↦ 1 + c i) ∧
      A.realFredholmDet = ∏' i, (1 + c i) := by
  have hc_norm : Summable (fun i ↦ ‖c i‖) := hc.congr fun i ↦ (Real.norm_eq_abs (c i)).symm
  have hcℂ : Summable (fun i ↦ ‖(c i : ℂ)‖) := hc.congr fun i ↦ by simp
  have hAℂ (i : ι) : A.complexifyL2 (b.complexifyL2 i) = (c i : ℂ) • b.complexifyL2 i :=
    complexifyL2_hilbertBasis_apply_of_eq_smul (hA i)
  obtain ⟨hA_lt, hmultℂ, hprodℂ⟩ :=
    fredholmDet_eq_tprod_of_hilbertBasis_diagonal b.complexifyL2 hcℂ hAℂ
  have hmultℝ : Multipliable (fun i ↦ 1 + c i) := multipliable_one_add_of_summable hc_norm
  have hcast_prod : ((∏' i, (1 + c i) : ℝ) : ℂ) = ∏' i, ((1 : ℂ) + (c i : ℂ)) := by
    have hmap := hmultℝ.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
    have heq := tendsto_nhds_unique (hmap.congr fun S ↦ by simp) hmultℂ.hasProd
    simpa using heq
  refine ⟨hA_lt, hmultℝ, ?_⟩
  rw [realFredholmDet_def, hprodℂ, ← hcast_prod, Complex.ofReal_re]

/-- **Infinite-product formula for `-(T ^ 2)` of a diagonalizable real Hilbert–Schmidt operator.**
If `T : E →L[ℝ] E` is Hilbert–Schmidt and `T (b i) = lam i • b i` in a Hilbert basis `b` of `E`,
then `fun i ↦ lam i ^ 2` is summable, `(-(T ^ 2)).complexifyL2` is trace-class,
`fun i ↦ 1 - lam i ^ 2` is multipliable in `ℝ`, and
`(-(T ^ 2)).realFredholmDet = ∏' i, (1 - lam i ^ 2)`. -/
theorem realFredholmDet_neg_sq_of_hilbertBasis_eigenvalues (b : HilbertBasis ι ℝ E)
    {T : E →L[ℝ] E} {lam : ι → ℝ} (hT : T.IsHilbertSchmidt)
    (heig : ∀ i, T (b i) = lam i • b i) :
    Summable (fun i ↦ lam i ^ 2) ∧
      (-(T ^ 2)).complexifyL2.nuclearENorm < ∞ ∧
      Multipliable (fun i ↦ 1 - lam i ^ 2) ∧
      (-(T ^ 2)).realFredholmDet = ∏' i, (1 - lam i ^ 2) := by
  have hsum_sq : Summable (fun i ↦ lam i ^ 2) :=
    (hT.summable_norm_sq_apply b).congr fun i ↦ by
      rw [heig i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
  have hsum_abs : Summable (fun i ↦ |-(lam i ^ 2)|) :=
    hsum_sq.congr fun i ↦ by rw [abs_neg, abs_of_nonneg (sq_nonneg (lam i))]
  have hneg_sq_apply (i : ι) : (-(T ^ 2)) (b i) = (-(lam i ^ 2)) • b i := by
    rw [neg_apply, sq, mul_def, comp_apply, heig i, map_smul, heig i, smul_smul, ← sq, neg_smul]
  obtain ⟨hnuc, hmult, hdet⟩ :=
    realFredholmDet_eq_tprod_of_hilbertBasis_diagonal b hsum_abs hneg_sq_apply
  simp_rw [← sub_eq_add_neg] at hmult hdet
  exact ⟨hsum_sq, hnuc, hmult, hdet⟩

private lemma tprod_one_sub_sq_bounds {lam : ι → ℝ} (hsum : Summable fun i ↦ lam i ^ 2)
    (hlam : ∀ i, |lam i| < 1) :
    0 < (∏' i, (1 - lam i ^ 2)) ∧
      (∏' i, (1 - lam i ^ 2)) ≤ 1 ∧
      ∀ i₀ : ι, (∏' i, (1 - lam i ^ 2)) ≤ 1 - lam i₀ ^ 2 := by
  have hsq_lt (i : ι) : lam i ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (lam i), hlam i]
  have hpos_fac (i : ι) : 0 < 1 - lam i ^ 2 := sub_pos.2 (hsq_lt i)
  have hle_fac (i : ι) : 1 - lam i ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg (lam i))
  have hsum_norm : Summable (fun i ↦ ‖-(lam i ^ 2)‖) :=
    hsum.congr fun i ↦ by rw [norm_neg, Real.norm_of_nonneg (sq_nonneg (lam i))]
  have hmult : Multipliable (fun i ↦ 1 - lam i ^ 2) := by
    simpa only [← sub_eq_add_neg] using multipliable_one_add_of_summable hsum_norm
  have hnn : 0 ≤ ∏' i, (1 - lam i ^ 2) :=
    ge_of_tendsto' hmult.hasProd fun S ↦ Finset.prod_nonneg fun i _ ↦ (hpos_fac i).le
  have hle1 : (∏' i, (1 - lam i ^ 2)) ≤ 1 :=
    le_of_tendsto' hmult.hasProd fun S ↦
      Finset.prod_le_one₀ (fun i _ ↦ (hpos_fac i).le) (fun i _ ↦ hle_fac i)
  have hne0 : (∏' i, (1 - lam i ^ 2)) ≠ 0 := by
    simpa only [← sub_eq_add_neg] using
      tprod_one_add_ne_zero_of_summable
        (fun i ↦ by rw [← sub_eq_add_neg]; exact (hpos_fac i).ne') hsum_norm
  refine ⟨lt_of_le_of_ne hnn hne0.symm, hle1, fun i₀ ↦ ?_⟩
  classical
  refine le_of_tendsto hmult.hasProd ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨{i₀}, fun S hS ↦ Finset.singleton_subset_iff.1 hS⟩]
    with S hi₀
  rw [← Finset.mul_prod_erase S (fun i ↦ 1 - lam i ^ 2) hi₀]
  have herase : ∏ i ∈ S.erase i₀, (1 - lam i ^ 2) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ (hpos_fac i).le) (fun i _ ↦ hle_fac i)
  exact (mul_le_mul_of_nonneg_left herase (hpos_fac i₀).le).trans_eq (mul_one _)

/-- **Strict positivity and unit upper bound for `(-(T ^ 2)).realFredholmDet`.** If `T : E →L[ℝ] E`
is Hilbert–Schmidt with Hilbert-basis eigenvalues `lam i` satisfying `|lam i| < 1` for every `i`,
then `0 < (-(T ^ 2)).realFredholmDet` and `(-(T ^ 2)).realFredholmDet ≤ 1`. -/
theorem realFredholmDet_neg_sq_pos_and_le_one (b : HilbertBasis ι ℝ E)
    {T : E →L[ℝ] E} {lam : ι → ℝ} (hT : T.IsHilbertSchmidt)
    (heig : ∀ i, T (b i) = lam i • b i) (hlam : ∀ i, |lam i| < 1) :
    0 < (-(T ^ 2)).realFredholmDet ∧ (-(T ^ 2)).realFredholmDet ≤ 1 := by
  obtain ⟨hsum, -, -, hdet⟩ := realFredholmDet_neg_sq_of_hilbertBasis_eigenvalues b hT heig
  obtain ⟨hpos, hle1, -⟩ := tprod_one_sub_sq_bounds hsum hlam
  rw [hdet]
  exact ⟨hpos, hle1⟩

/-- **Strict positivity of the eigenvalue product `∏' i, (1 - lam i ^ 2)`.** Under the hypotheses
of `realFredholmDet_neg_sq_pos_and_le_one`, the infinite product `∏' i, (1 - lam i ^ 2)` is
strictly positive. -/
theorem tprod_one_sub_sq_pos_of_hilbertBasis_eigenvalues (b : HilbertBasis ι ℝ E)
    {T : E →L[ℝ] E} {lam : ι → ℝ} (hT : T.IsHilbertSchmidt)
    (heig : ∀ i, T (b i) = lam i • b i) (hlam : ∀ i, |lam i| < 1) :
    0 < ∏' i, (1 - lam i ^ 2) := by
  obtain ⟨hsum, -, -, -⟩ := realFredholmDet_neg_sq_of_hilbertBasis_eigenvalues b hT heig
  exact (tprod_one_sub_sq_bounds hsum hlam).1

/-- **Single-mode upper bound for `(-(T ^ 2)).realFredholmDet`.** Under the hypotheses of
`realFredholmDet_neg_sq_pos_and_le_one`, `(-(T ^ 2)).realFredholmDet ≤ 1 - lam i₀ ^ 2` for every
index `i₀ : ι`. -/
theorem realFredholmDet_neg_sq_le_one_sub_sq (b : HilbertBasis ι ℝ E)
    {T : E →L[ℝ] E} {lam : ι → ℝ} (hT : T.IsHilbertSchmidt)
    (heig : ∀ i, T (b i) = lam i • b i) (hlam : ∀ i, |lam i| < 1) (i₀ : ι) :
    (-(T ^ 2)).realFredholmDet ≤ 1 - lam i₀ ^ 2 := by
  obtain ⟨hsum, -, -, hdet⟩ := realFredholmDet_neg_sq_of_hilbertBasis_eigenvalues b hT heig
  rw [hdet]
  exact (tprod_one_sub_sq_bounds hsum hlam).2.2 i₀

/-- **Strict upper bound `(-(T ^ 2)).realFredholmDet < 1` in the presence of a nonzero
eigenvalue.** -/
theorem realFredholmDet_neg_sq_lt_one_of_ne_zero (b : HilbertBasis ι ℝ E)
    {T : E →L[ℝ] E} {lam : ι → ℝ} (hT : T.IsHilbertSchmidt)
    (heig : ∀ i, T (b i) = lam i • b i) (hlam : ∀ i, |lam i| < 1)
    {i₀ : ι} (hi₀ : lam i₀ ≠ 0) :
    (-(T ^ 2)).realFredholmDet < 1 :=
  (realFredholmDet_neg_sq_le_one_sub_sq b hT heig hlam i₀).trans_lt
    (sub_lt_self 1 (sq_pos_of_ne_zero hi₀))

end DiagonalAndEigenbasis

/-! ### Concrete infinite-rank and boundary-sharpness witnesses on `lp (fun _ : ℕ ↦ ℝ) 2` -/

section Witnesses

private theorem geomHalfReal_antitone : Antitone (fun n : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ (n + 1)) :=
  fun _ _ hij ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hij 1)

/-- **Positive infinite-rank witness on `lp (fun _ : ℕ ↦ ℝ) 2`.** The diagonal operator `T` with
eigenvalues `lam n = (1 / 2) ^ (n + 1)` in the standard Hilbert basis `b` is Hilbert–Schmidt, has
infinite-dimensional range, and satisfies `0 < (-(T ^ 2)).realFredholmDet` and
`(-(T ^ 2)).realFredholmDet < 1`. -/
theorem exists_infiniteRank_realFredholmDet_neg_sq_mem_Ioo :
    ∃ (T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
      (∀ n : ℕ, T (b n) = ((1 / 2 : ℝ) ^ (n + 1)) • b n) ∧
      T.IsHilbertSchmidt ∧
      ¬ FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
      0 < (-(T ^ 2)).realFredholmDet ∧
      (-(T ^ 2)).realFredholmDet < 1 := by
  let d := lp.ofAntitone ℝ geomHalfReal_antitone
  let T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := lp.diagonalCLM (p := 2) d
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hb (n : ℕ) : b n = lp.single 2 n (1 : ℝ) := (b.repr_symm_single n).symm
  have hd (n : ℕ) : d n = (1 / 2 : ℝ) ^ (n + 1) := by
    simp [d, lp.ofAntitone_apply, one_div]
  have heig (n : ℕ) : T (b n) = ((1 / 2 : ℝ) ^ (n + 1)) • b n := by
    rw [hb]; dsimp only [T]
    rw [lp.diagonalCLM_single, hd, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  have hT_hs : T.IsHilbertSchmidt := by
    rw [T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b,
      T.hilbertSchmidtEnergy_ne_top_iff_summable b]
    have hgeom : Summable (fun n : ℕ ↦ ((1 / 4 : ℝ)) ^ (n + 1)) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) (by norm_num))
    refine hgeom.congr fun n ↦ ?_
    rw [heig n, norm_smul, b.orthonormal.1 n, mul_one,
      Real.norm_of_nonneg (by positivity), ← pow_right_comm, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by
        norm_num]
  have hlam_lt (n : ℕ) : |(1 / 2 : ℝ) ^ (n + 1)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero n)
  have hpos := (realFredholmDet_neg_sq_pos_and_le_one b hT_hs heig hlam_lt).1
  have hlt1 := realFredholmDet_neg_sq_lt_one_of_ne_zero b hT_hs heig hlam_lt (i₀ := 0) (by norm_num)
  have hinf_rank : ¬ FiniteDimensional ℝ (LinearMap.range T.toLinearMap) := fun _ ↦ by
    have hmem (n : ℕ) : b n ∈ LinearMap.range T.toLinearMap :=
      ⟨((2 : ℝ) ^ (n + 1)) • b n, by
        rw [coe_coe, map_smul, heig n, smul_smul, ← mul_pow]; norm_num⟩
    have hli : LinearIndependent ℝ (fun n : ℕ ↦ (⟨b n, hmem n⟩ : LinearMap.range T.toLinearMap)) :=
      LinearIndependent.of_comp (LinearMap.range T.toLinearMap).subtype
        b.orthonormal.linearIndependent
    exact not_finite_iff_infinite.2 inferInstance hli.finite
  exact ⟨T, b, heig, hT_hs, hinf_rank, hpos, hlt1⟩

/-- **Boundary sharpness witness on `lp (fun _ : ℕ ↦ ℝ) 2`.** The diagonal Hilbert–Schmidt operator
`T` with eigenvalues `lam 0 = 1` and `lam (n + 1) = 0` satisfies `|lam n| ≤ 1` for all `n`, yet
`(-(T ^ 2)).realFredholmDet = 0`, demonstrating that `|lam 0| < 1` cannot be dropped in
`realFredholmDet_neg_sq_pos_and_le_one`. -/
theorem exists_eigenvalue_one_realFredholmDet_neg_sq_eq_zero :
    ∃ (T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (lam : ℕ → ℝ),
      lam 0 = 1 ∧
      (∀ n : ℕ, lam (n + 1) = 0) ∧
      (∀ n : ℕ, |lam n| ≤ 1) ∧
      (∀ n : ℕ, T (b n) = lam n • b n) ∧
      T.IsHilbertSchmidt ∧
      (-(T ^ 2)).realFredholmDet = 0 := by
  let d : ℓ^∞(ℕ, ℝ) := lp.single ∞ 0 (1 : ℝ)
  let T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := lp.diagonalCLM (p := 2) d
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  let lam : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hb (n : ℕ) : b n = lp.single 2 n (1 : ℝ) := (b.repr_symm_single n).symm
  have hd_eq (n : ℕ) : d n = lam n := by
    by_cases hn : n = 0 <;> simp [d, lam, hn]
  have heig (n : ℕ) : T (b n) = lam n • b n := by
    rw [hb]; dsimp only [T]
    rw [lp.diagonalCLM_single, hd_eq, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  have hT_hs : T.IsHilbertSchmidt := by
    rw [T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b,
      T.hilbertSchmidtEnergy_ne_top_iff_summable b]
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [heig n, lam, hn0]
  obtain ⟨-, -, hmult, hdet⟩ := realFredholmDet_neg_sq_of_hilbertBasis_eigenvalues b hT_hs heig
  have hprod0 : (∏' n : ℕ, (1 - lam n ^ 2)) = 0 := by
    refine tendsto_nhds_unique hmult.hasProd ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_atTop.2 ⟨{0}, fun S hS ↦ Finset.singleton_subset_iff.1 hS⟩]
      with S h0S
    exact (Finset.prod_eq_zero h0S (by simp [lam])).symm
  refine ⟨T, b, lam, rfl, fun _ ↦ rfl, fun n ↦ by by_cases hn : n = 0 <;> simp [lam, hn],
    heig, hT_hs, hdet.trans hprod0⟩

end Witnesses

end ContinuousLinearMap
