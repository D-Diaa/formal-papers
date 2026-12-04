module

public import PaperLib.AlgebraicGeometry.Real.ConjugationLength
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Submersion

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.RegularValue.Open

/-!
# Smooth Embedded Hypersurface Structure of the Corank-One Locus

For a finite variable index set $\sigma$ and an ideal $I \subseteq \mathbb{R}[X_i : i \in \sigma]$
with degree-$2$ graded quotient $R_2 = S_2 / I_2$ and dual space $R_2^*$, this module develops the
smooth calculus of the Gram determinant $\det_I(\ell) := \det M_I(\ell)$ on $R_2^*$ and equips the
corank-one locus $M(I) = \{\ell \in R_2^* \mid \dim_{\mathbb{R}} \ker(\varphi_\ell) = 1\}$ with its
canonical codimension-one smooth embedded submanifold structure whenever $I$ contains no square
$g^2$ of a nonzero linear form $g \in S_1 \setminus \{0\}$.

## Main declarations

* `MvPolynomial.corankOneOpenSet`, `MvPolynomial.corankOneOpens`,
  `MvPolynomial.isOpen_corankOneOpenSet`,
  `MvPolynomial.corankOneLocus_eq_corankOneOpenSet_inter_det_zero`,
  `MvPolynomial.isOpen_corankOneLocus_in_det_zero`: the open corank-at-most-one locus
  $U(I) = \{\ell \in R_2^* \mid \dim \ker(\varphi_\ell) \le 1\}$, its rank and
  nonvanishing-adjugate characterizations, and the presentation
  $M(I) = U(I) \cap \{\det_I = 0\}$.
* `MvPolynomial.mem_corankOneTangentSubspace_iff_of_mem_quotientQuadKer`: single-generator
  hyperplane characterization $\mu \in T_\ell M(I) \iff \mu([q^2]) = 0$ for any nonzero
  $q \in \ker(\varphi_\ell)$.
* `MvPolynomial.quotientAssociatedMatrixCLM`, `MvPolynomial.quotientDetFun`,
  `MvPolynomial.contDiff_quotientDetFun`, `MvPolynomial.hasStrictFDerivAt_quotientDetFun`,
  `MvPolynomial.hasFDerivAt_quotientDetFun`, `MvPolynomial.fderiv_quotientDetFun`,
  `MvPolynomial.ker_fderiv_quotientDetFun_eq_corankOneTangentSubspace`,
  `MvPolynomial.surjective_fderiv_quotientDetFun_iff`,
  `MvPolynomial.isRegularPoint_quotientDetFun`,
  `MvPolynomial.isSubmersionAtOfComplement_quotientDetFun`,
  `MvPolynomial.isRegularValue_quotientDetFun_corankOneOpens`: smoothness, Jacobi Fréchet
  derivative, exact tangent-kernel equality, submersion normal form, and regular-value property of
  $\det_I$.
* `MvPolynomial.corankOneLocusHomeomorph`, `MvPolynomial.corankOneLocusChartedSpace`,
  `MvPolynomial.isManifold_corankOneLocus`, `MvPolynomial.isSmoothEmbedding_coe_corankOneLocus`,
  `MvPolynomial.range_mfderiv_coe_corankOneLocus`,
  `MvPolynomial.mem_range_mfderiv_coe_corankOneLocus_iff_of_mem_quotientQuadKer`,
  `MvPolynomial.image_range_mfderiv_coe_corankOneLocus_linearMulEvalMap`,
  `MvPolynomial.exists_smooth_curve_corankOneLocus`: codimension-one smooth manifold atlas, smooth
  embedding into $R_2^*$, exact tangent-space and kernel-row evaluation identifications, and smooth
  tangent-realizing curves staying in $M(I)$.
* `MvPolynomial.exists_mem_corankOneLocus_regular`,
  `MvPolynomial.exists_notMem_corankOneOpenSet_zero`,
  `MvPolynomial.exists_mem_corankOneOpenSet_notMem_corankOneLocus`,
  `MvPolynomial.exists_corankOneLocus_not_regular_of_sq_mem`: concrete `Fin 2` witnesses covering
  all three rank regimes and sharpness of the no-linear-square hypothesis.
-/

open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise Topology

namespace MvPolynomial

/-! ### Corank-at-most-one locus and single-generator hyperplane characterization -/

section CorankOneOpenSetAlgebra

variable {σ K : Type*} [Field K]

/-- The corank-at-most-one locus $U(I) := \{\ell \in R_2^* \mid \dim_K \ker(\varphi_\ell) \le 1\}$
of an ideal $I \subseteq K[X_i : i \in \sigma]$ over a field $K$. Over $\mathbb{R}$ and finite
$\sigma$, $U(I)$ is open in $R_2^*$ and $M(I) = U(I) \cap \{\det M_I(\ell) = 0\}$. -/
@[expose] public def corankOneOpenSet (I : Ideal (MvPolynomial σ K)) :
    Set (Module.Dual K (GradedQuotient I 2)) :=
  {ℓ | Module.finrank K (quotientQuadKer ℓ) ≤ 1}

public theorem corankOneOpenSet_def (I : Ideal (MvPolynomial σ K)) :
    corankOneOpenSet I = {ℓ | Module.finrank K (quotientQuadKer ℓ) ≤ 1} := rfl

@[simp, grind =] public theorem mem_corankOneOpenSet_iff (I : Ideal (MvPolynomial σ K))
    (ℓ : Module.Dual K (GradedQuotient I 2)) :
    ℓ ∈ corankOneOpenSet I ↔ Module.finrank K (quotientQuadKer ℓ) ≤ 1 := Iff.rfl

public theorem corankOneLocus_subset_corankOneOpenSet (I : Ideal (MvPolynomial σ K)) :
    corankOneLocus I ⊆ corankOneOpenSet I := fun _ hℓ ↦
  le_of_eq hℓ

/-- Single-generator hyperplane characterization of $T_\ell M(I)$: at any $\ell \in M(I)$ and any
nonzero kernel element $q \in \ker(\varphi_\ell) \setminus \{0\}$, a functional $\mu \in R_2^*$
lies in $T_\ell M(I)$ if and only if $\mu([q^2]) = 0$. -/
public theorem mem_corankOneTangentSubspace_iff_of_mem_quotientQuadKer
    {I : Ideal (MvPolynomial σ K)} {ℓ : Module.Dual K (GradedQuotient I 2)}
    (hℓ : ℓ ∈ corankOneLocus I) {q : homogeneousSubmodule σ K 1}
    (hq_ker : q ∈ quotientQuadKer ℓ) (hq0 : q ≠ 0)
    (μ : Module.Dual K (GradedQuotient I 2)) :
    μ ∈ corankOneTangentSubspace ℓ ↔
      μ (mkGradedQuotient I 2 (homogeneousMul 1 1 q q)) = 0 := by
  have hspan : quotientQuadKer ℓ = K ∙ q :=
    eq_span_singleton_of_mem_of_finrank_eq_one hℓ hq_ker hq0
  rw [mem_corankOneTangentSubspace_iff, hspan]
  refine ⟨fun h ↦ h q (Submodule.mem_span_singleton_self q), fun h0 g hg ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hg
  rw [QuadraticMap.map_smul, quotientInducedQuad_apply, h0, smul_zero]

section FiniteIndex

variable [Fintype σ]

/-- Characterization of `corankOneOpenSet I` via the matrix kernel $\ker(M_I(\ell))$. -/
public theorem mem_corankOneOpenSet_iff_finrank_ker_matrix (I : Ideal (MvPolynomial σ K))
    (ℓ : Module.Dual K (GradedQuotient I 2)) :
    ℓ ∈ corankOneOpenSet I ↔
      Module.finrank K (LinearMap.ker (quotientAssociatedMatrix I ℓ).mulVecLin) ≤ 1 := by
  rw [mem_corankOneOpenSet_iff, finrank_quotientQuadKer_eq_finrank_ker_matrix]

/-- Rank characterization of `corankOneOpenSet I`: $\ell \in U(I)$ if and only if
$|\sigma| \le \mathrm{rank}(M_I(\ell)) + 1$. -/
public theorem mem_corankOneOpenSet_iff_card_le_rank_add_one (I : Ideal (MvPolynomial σ K))
    (ℓ : Module.Dual K (GradedQuotient I 2)) :
    ℓ ∈ corankOneOpenSet I ↔ Fintype.card σ ≤ (quotientAssociatedMatrix I ℓ).rank + 1 := by
  have hbal := (quotientAssociatedMatrix I ℓ).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hbal
  rw [mem_corankOneOpenSet_iff_finrank_ker_matrix]
  omega

/-- Nonvanishing-adjugate characterization of `corankOneOpenSet I`: for nonempty finite $\sigma$,
$\ell \in U(I)$ if and only if $\mathrm{adj}(M_I(\ell)) \ne 0$. -/
public theorem mem_corankOneOpenSet_iff_adjugate_ne_zero [DecidableEq σ] [Nonempty σ]
    (I : Ideal (MvPolynomial σ K)) (ℓ : Module.Dual K (GradedQuotient I 2)) :
    ℓ ∈ corankOneOpenSet I ↔ (quotientAssociatedMatrix I ℓ).adjugate ≠ 0 := by
  rw [mem_corankOneOpenSet_iff_card_le_rank_add_one, ne_eq, Matrix.adjugate_eq_zero_iff]
  omega

/-- Unconditional algebraic characterization of `corankOneLocus I` as the vanishing of
$\det M_I(\ell)$ on `corankOneOpenSet I`. -/
public theorem mem_corankOneLocus_iff_mem_corankOneOpenSet_and_det_eq_zero [DecidableEq σ]
    (I : Ideal (MvPolynomial σ K)) (ℓ : Module.Dual K (GradedQuotient I 2)) :
    ℓ ∈ corankOneLocus I ↔
      ℓ ∈ corankOneOpenSet I ∧ (quotientAssociatedMatrix I ℓ).det = 0 := by
  have hbal := (quotientAssociatedMatrix I ℓ).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hbal
  rw [mem_corankOneLocus_iff_finrank_ker_matrix, mem_corankOneOpenSet_iff_card_le_rank_add_one,
    Matrix.det_eq_zero_iff_rank_lt_card]
  omega

end FiniteIndex

end CorankOneOpenSetAlgebra

/-! ### Smoothness, Jacobi derivative, and regular-value structure of the Gram determinant -/

section DeterminantCalculus

variable {σ : Type*} [Fintype σ]

/-- The associated-matrix linear map
$M_I : R_2^* \to \mathrm{Mat}_{\sigma \times \sigma}(\mathbb{R})$ upgraded to a continuous
$\mathbb{R}$-linear map under the induced elementwise supremum norm on $R_2^*$. -/
@[expose] public noncomputable def quotientAssociatedMatrixCLM (I : Ideal (MvPolynomial σ ℝ)) :
    Module.Dual ℝ (GradedQuotient I 2) →L[ℝ] Matrix σ σ ℝ :=
  (quotientAssociatedMatrix I).mkContinuous 1 fun ℓ ↦ by
    change ‖quotientAssociatedMatrix I ℓ‖ ≤ 1 * ‖quotientAssociatedMatrix I ℓ‖
    rw [one_mul]

public theorem quotientAssociatedMatrixCLM_def (I : Ideal (MvPolynomial σ ℝ)) :
    (quotientAssociatedMatrixCLM I : Module.Dual ℝ (GradedQuotient I 2) →ₗ[ℝ] Matrix σ σ ℝ) =
      quotientAssociatedMatrix I := rfl

@[simp, grind =] public theorem quotientAssociatedMatrixCLM_apply (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) :
    quotientAssociatedMatrixCLM I ℓ = quotientAssociatedMatrix I ℓ := rfl

public theorem norm_quotientAssociatedMatrix_eq (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) :
    ‖quotientAssociatedMatrix I ℓ‖ = ‖ℓ‖ := rfl

/-- Over $\mathbb{R}$ and finite $\sigma$, the corank-at-most-one locus `corankOneOpenSet I` is open
in $R_2^*$. -/
public theorem isOpen_corankOneOpenSet (I : Ideal (MvPolynomial σ ℝ)) :
    IsOpen (corankOneOpenSet I) := by
  classical
  cases isEmpty_or_nonempty σ with
  | inl _ =>
    have huniv : corankOneOpenSet I = Set.univ := by
      ext ℓ
      rw [mem_corankOneOpenSet_iff_card_le_rank_add_one]
      simp
    rw [huniv]
    exact isOpen_univ
  | inr _ =>
    have heq : corankOneOpenSet I =
        (fun ℓ ↦ (quotientAssociatedMatrixCLM I ℓ).adjugate) ⁻¹' ({0}ᶜ) := by
      ext ℓ
      rw [mem_corankOneOpenSet_iff_adjugate_ne_zero]
      rfl
    rw [heq]
    exact isOpen_compl_singleton.preimage
      (continuous_id.matrix_adjugate.comp (quotientAssociatedMatrixCLM I).continuous)

/-- The corank-at-most-one locus $U(I)$ packaged as a `TopologicalSpace.Opens` of $R_2^*$. -/
noncomputable def corankOneOpens (I : Ideal (MvPolynomial σ ℝ)) :
    TopologicalSpace.Opens (Module.Dual ℝ (GradedQuotient I 2)) :=
  ⟨corankOneOpenSet I, isOpen_corankOneOpenSet I⟩

theorem corankOneOpens_def (I : Ideal (MvPolynomial σ ℝ)) :
    corankOneOpens I = ⟨corankOneOpenSet I, isOpen_corankOneOpenSet I⟩ := rfl

@[simp, grind =] theorem coe_corankOneOpens (I : Ideal (MvPolynomial σ ℝ)) :
    (corankOneOpens I : Set (Module.Dual ℝ (GradedQuotient I 2))) = corankOneOpenSet I := rfl

@[simp, grind =] theorem mem_corankOneOpens_iff (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) :
    ℓ ∈ corankOneOpens I ↔ ℓ ∈ corankOneOpenSet I := Iff.rfl

section DetFunction

variable [DecidableEq σ]

/-- The Gram determinant functional $\det_I : R_2^* \to \mathbb{R}$, sending $\ell \in R_2^*$ to
$\det M_I(\ell)$. -/
noncomputable def quotientDetFun (I : Ideal (MvPolynomial σ ℝ)) :
    Module.Dual ℝ (GradedQuotient I 2) → ℝ :=
  fun ℓ ↦ (quotientAssociatedMatrix I ℓ).det

theorem quotientDetFun_def (I : Ideal (MvPolynomial σ ℝ)) :
    quotientDetFun I = fun ℓ ↦ (quotientAssociatedMatrix I ℓ).det := rfl

@[simp, grind =] theorem quotientDetFun_apply (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) :
    quotientDetFun I ℓ = (quotientAssociatedMatrix I ℓ).det := rfl

/-- Set equality $M(I) = U(I) \cap \{\ell \in R_2^* \mid \det_I(\ell) = 0\}$. -/
theorem corankOneLocus_eq_corankOneOpenSet_inter_det_zero (I : Ideal (MvPolynomial σ ℝ)) :
    corankOneLocus I = corankOneOpenSet I ∩ {ℓ | quotientDetFun I ℓ = 0} := by
  ext ℓ
  exact mem_corankOneLocus_iff_mem_corankOneOpenSet_and_det_eq_zero I ℓ

/-- The corank-one locus $M(I)$ is open in the subspace topology of the determinant hypersurface
$\{\ell \in R_2^* \mid \det_I(\ell) = 0\}$. -/
theorem isOpen_corankOneLocus_in_det_zero (I : Ideal (MvPolynomial σ ℝ)) :
    IsOpen {ℓ : {ℓ : Module.Dual ℝ (GradedQuotient I 2) // quotientDetFun I ℓ = 0} |
      ℓ.1 ∈ corankOneLocus I} := by
  have heq : {ℓ : {ℓ : Module.Dual ℝ (GradedQuotient I 2) // quotientDetFun I ℓ = 0} |
      ℓ.1 ∈ corankOneLocus I} = Subtype.val ⁻¹' corankOneOpenSet I := by
    ext ⟨ℓ, hℓ⟩
    change ℓ ∈ corankOneLocus I ↔ ℓ ∈ corankOneOpenSet I
    rw [mem_corankOneLocus_iff_mem_corankOneOpenSet_and_det_eq_zero, ← quotientDetFun_apply, hℓ]
    exact and_iff_left rfl
  rw [heq]
  exact (isOpen_corankOneOpenSet I).preimage continuous_subtype_val

private lemma contDiff_det_elementwise (m : ℕ∞ω) :
    ContDiff ℝ m (Matrix.det : Matrix σ σ ℝ → ℝ) := by
  have hfun : (Matrix.det : Matrix σ σ ℝ → ℝ) =
      fun M ↦ ∑ π : Equiv.Perm σ, Equiv.Perm.sign π • ∏ j : σ, Matrix.entryCLM (π j) j M := by
    ext M
    rw [Matrix.det_apply]
    rfl
  rw [hfun]
  refine ContDiff.sum fun π _ ↦ ContDiff.const_smul _ ?_
  have hprod : ∀ s : Finset σ,
      ContDiff ℝ m (fun M : Matrix σ σ ℝ ↦ ∏ j ∈ s, Matrix.entryCLM (π j) j M) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using contDiff_const
    | cons a s ha ih =>
      simp only [Finset.prod_cons]
      exact (Matrix.entryCLM (𝕜 := ℝ) (π a) a).contDiff.mul ih
  exact hprod Finset.univ

/-- The Gram determinant $\det_I : R_2^* \to \mathbb{R}$ is $C^m$ for every
$m \in \mathbb{N}\infty\omega$ (in particular $C^\infty$ and real analytic $C^\omega$). -/
theorem contDiff_quotientDetFun (I : Ideal (MvPolynomial σ ℝ)) (m : ℕ∞ω) :
    ContDiff ℝ m (quotientDetFun I) :=
  (contDiff_det_elementwise m).comp (quotientAssociatedMatrixCLM I).contDiff

/-- Strict Fréchet derivative of $\det_I$ at $\ell \in R_2^*$ via Jacobi's formula:
$D(\det_I)_\ell(\mu) = \mathrm{tr}(\mathrm{adj}(M_I(\ell)) M_I(\mu))$. -/
theorem hasStrictFDerivAt_quotientDetFun (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) :
    HasStrictFDerivAt (quotientDetFun I)
      ((Matrix.jacobiDetCLM (quotientAssociatedMatrix I ℓ)).comp
        (quotientAssociatedMatrixCLM I)) ℓ :=
  (Matrix.hasStrictFDerivAt_det_elementwise (quotientAssociatedMatrix I ℓ)).comp ℓ
    (quotientAssociatedMatrixCLM I).hasStrictFDerivAt

/-- Fréchet derivative of $\det_I$ at $\ell \in R_2^*$. -/
theorem hasFDerivAt_quotientDetFun (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) :
    HasFDerivAt (quotientDetFun I)
      ((Matrix.jacobiDetCLM (quotientAssociatedMatrix I ℓ)).comp
        (quotientAssociatedMatrixCLM I)) ℓ :=
  (hasStrictFDerivAt_quotientDetFun I ℓ).hasFDerivAt

/-- Explicit formula for `fderiv ℝ (quotientDetFun I) ℓ`. -/
theorem fderiv_quotientDetFun (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) :
    fderiv ℝ (quotientDetFun I) ℓ =
      (Matrix.jacobiDetCLM (quotientAssociatedMatrix I ℓ)).comp
        (quotientAssociatedMatrixCLM I) :=
  (hasFDerivAt_quotientDetFun I ℓ).fderiv

/-- Trace evaluation formula for the Fréchet derivative of $\det_I$. -/
@[simp, grind =] theorem fderiv_quotientDetFun_apply (I : Ideal (MvPolynomial σ ℝ))
    (ℓ μ : Module.Dual ℝ (GradedQuotient I 2)) :
    fderiv ℝ (quotientDetFun I) ℓ μ =
      ((quotientAssociatedMatrix I ℓ).adjugate * quotientAssociatedMatrix I μ).trace := by
  rw [fderiv_quotientDetFun, ContinuousLinearMap.comp_apply, quotientAssociatedMatrixCLM_apply,
    Matrix.jacobiDetCLM_apply]

/-- **Kernel of the determinant differential at corank-one points.** At every $\ell \in M(I)$
(without any extra assumption on $I$), $\ker D(\det_I)_\ell = T_\ell M(I)$. -/
theorem ker_fderiv_quotientDetFun_eq_corankOneTangentSubspace {I : Ideal (MvPolynomial σ ℝ)}
    {ℓ : Module.Dual ℝ (GradedQuotient I 2)} (hℓ : ℓ ∈ corankOneLocus I) :
    (fderiv ℝ (quotientDetFun I) ℓ).ker = corankOneTangentSubspace ℓ := by
  have hker_dim : Module.finrank ℝ (LinearMap.ker (quotientAssociatedMatrix I ℓ).mulVecLin) = 1 :=
    (mem_corankOneLocus_iff_finrank_ker_matrix I ℓ).mp hℓ
  obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦
    zero_ne_one ((finrank_bot ℝ (σ → ℝ)).symm.trans (h ▸ hker_dim))
  have hg_ker : linearFormEquiv v ∈ quotientQuadKer ℓ := by
    rw [quotientQuadKer_def, linearFormEquiv_mem_bilinKer_iff,
      associatedMatrix_comp_mkGradedQuotient]
    exact hv_ker
  have hg0 : linearFormEquiv v ≠ (0 : homogeneousSubmodule σ ℝ 1) :=
    fun h ↦ hv0 (linearFormEquiv.injective (h.trans (map_zero _).symm))
  ext μ
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_quotientDetFun_apply,
    (isSymm_quotientAssociatedMatrix I ℓ).trace_adjugate_mul_eq_zero_iff hker_dim hv_ker hv0,
    ← quotientInducedQuad_linearFormEquiv,
    mem_corankOneTangentSubspace_iff_of_mem_quotientQuadKer hℓ hg_ker hg0,
    quotientInducedQuad_apply]

/-- **Exact regularity criterion for $\det_I$ on $M(I)$.** At $\ell \in M(I)$, the Fréchet
derivative $D(\det_I)_\ell : R_2^* \to \mathbb{R}$ is surjective if and only if no nonzero element
$g \in \ker(\varphi_\ell)$ satisfies $g^2 \in I$. -/
theorem surjective_fderiv_quotientDetFun_iff {I : Ideal (MvPolynomial σ ℝ)}
    {ℓ : Module.Dual ℝ (GradedQuotient I 2)} (hℓ : ℓ ∈ corankOneLocus I) :
    Function.Surjective (fderiv ℝ (quotientDetFun I) ℓ) ↔
      ∀ g ∈ quotientQuadKer ℓ, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I := by
  have hker_eq := ker_fderiv_quotientDetFun_eq_corankOneTangentSubspace hℓ
  obtain ⟨g₀, hg₀_ker, hg₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦
    zero_ne_one ((finrank_bot ℝ (homogeneousSubmodule σ ℝ 1)).symm.trans (h ▸ hℓ))
  have hspan : quotientQuadKer ℓ = ℝ ∙ g₀ :=
    eq_span_singleton_of_mem_of_finrank_eq_one hℓ hg₀_ker hg₀_ne
  let q₀ : GradedQuotient I 2 := mkGradedQuotient I 2 (homogeneousMul 1 1 g₀ g₀)
  have hsurj_iff : Function.Surjective (fderiv ℝ (quotientDetFun I) ℓ) ↔
      corankOneTangentSubspace ℓ ≠ ⊤ := by
    rw [← hker_eq]
    refine (LinearMap.surjective_iff_ne_zero
      (f := (fderiv ℝ (quotientDetFun I) ℓ).toLinearMap)).trans ?_
    rw [ne_eq, ne_eq, LinearMap.ker_eq_top]
  rw [hsurj_iff]
  constructor
  · intro hne g hg_ker hg0 hg2
    rw [hspan] at hg_ker
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hg_ker
    have ht0 : t ≠ 0 := fun ht ↦ hg0 (by simp [ht])
    have hg₀2 : (g₀ : MvPolynomial σ ℝ) ^ 2 ∈ I := by
      have hmul : (t • g₀ : homogeneousSubmodule σ ℝ 1).1 ^ 2 =
          C (t ^ 2) * (g₀ : MvPolynomial σ ℝ) ^ 2 := by
        rw [Submodule.coe_smul, smul_eq_C_mul, mul_pow, map_pow]
      rw [hmul] at hg2
      have hmem := I.mul_mem_left (C (t ^ 2)⁻¹) hg2
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 ht0), map_one, one_mul] at hmem
    have hq0 : q₀ = 0 := by
      rw [mkGradedQuotient_eq_zero_iff, coe_homogeneousMul_apply, ← sq]
      exact hg₀2
    apply hne
    rw [Submodule.eq_top_iff']
    intro μ
    rw [mem_corankOneTangentSubspace_iff_of_mem_quotientQuadKer hℓ hg₀_ker hg₀_ne]
    change μ q₀ = 0
    rw [hq0, map_zero]
  · intro hno htop
    have hq0_ne : q₀ ≠ 0 := by
      rw [ne_eq, mkGradedQuotient_eq_zero_iff, coe_homogeneousMul_apply, ← sq]
      exact hno g₀ hg₀_ker hg₀_ne
    have hinj : LinearMap.ker (LinearMap.toSpanSingleton ℝ (GradedQuotient I 2) q₀) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      exact (smul_eq_zero.mp hc).resolve_right hq0_ne
    obtain ⟨μ₀, hμ₀⟩ :=
      (LinearMap.toSpanSingleton ℝ (GradedQuotient I 2) q₀).exists_leftInverse_of_injective hinj
    have hμ₀_one : μ₀ q₀ = 1 := by simpa using LinearMap.congr_fun hμ₀ 1
    have hμ₀_zero : μ₀ q₀ = 0 :=
      (mem_corankOneTangentSubspace_iff_of_mem_quotientQuadKer hℓ hg₀_ker hg₀_ne μ₀).mp
        (htop ▸ Submodule.mem_top)
    exact one_ne_zero (hμ₀_one.symm.trans hμ₀_zero)

/-- Surjectivity of $D(\det_I)_\ell$ at every $\ell \in M(I)$ whenever $I$ contains no square of a
nonzero linear form. -/
theorem surjective_fderiv_quotientDetFun {I : Ideal (MvPolynomial σ ℝ)}
    (hno_sq : ∀ g : homogeneousSubmodule σ ℝ 1, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I)
    {ℓ : Module.Dual ℝ (GradedQuotient I 2)} (hℓ : ℓ ∈ corankOneLocus I) :
    Function.Surjective (fderiv ℝ (quotientDetFun I) ℓ) :=
  (surjective_fderiv_quotientDetFun_iff hℓ).mpr fun g _ hg0 ↦ hno_sq g hg0

/-- Every $\ell \in M(I)$ is a regular point of $\det_I : R_2^* \to \mathbb{R}$ whenever $I$
contains no square of a nonzero linear form. -/
theorem isRegularPoint_quotientDetFun {I : Ideal (MvPolynomial σ ℝ)}
    (hno_sq : ∀ g : homogeneousSubmodule σ ℝ 1, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I)
    {ℓ : Module.Dual ℝ (GradedQuotient I 2)} (hℓ : ℓ ∈ corankOneLocus I) :
    TauCeti.IsRegularPoint 𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2)) 𝓘(ℝ)
      (quotientDetFun I) ℓ :=
  TauCeti.isRegularPoint_iff_surjective_fderiv.mpr (surjective_fderiv_quotientDetFun hno_sq hℓ)

/-- **Submersion normal form at corank-one points.** For every $m \ge 1$ (including $m = \infty$
and $m = \omega$) and every $\ell \in M(I)$, $\det_I$ is a $C^m$ submersion at $\ell$ with
complement $T_\ell M(I)$ whenever $I$ contains no square of a nonzero linear form. -/
theorem isSubmersionAtOfComplement_quotientDetFun {I : Ideal (MvPolynomial σ ℝ)}
    (hno_sq : ∀ g : homogeneousSubmodule σ ℝ 1, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I)
    {ℓ : Module.Dual ℝ (GradedQuotient I 2)} (hℓ : ℓ ∈ corankOneLocus I)
    {m : ℕ∞ω} (hm : 1 ≤ m) :
    Manifold.IsSubmersionAtOfComplement (corankOneTangentSubspace ℓ)
      𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2)) 𝓘(ℝ) m (quotientDetFun I) ℓ := by
  have hsub := (isRegularPoint_quotientDetFun hno_sq hℓ).isSubmersionAtOfComplement hm
    (.of_forall fun y ↦ (contDiff_quotientDetFun I m).contMDiff y)
  have hker : (fderiv ℝ (quotientDetFun I ∘
      (extChartAt 𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2)) ℓ).symm)
        (extChartAt 𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2)) ℓ ℓ)).ker =
      corankOneTangentSubspace ℓ := by
    simpa [Function.comp_def] using ker_fderiv_quotientDetFun_eq_corankOneTangentSubspace hℓ
  rwa [hker] at hsub

/-- The set of regular points of $\det_I$ is open in $R_2^*$. -/
theorem isOpen_regularPoints_quotientDetFun (I : Ideal (MvPolynomial σ ℝ)) :
    IsOpen {ℓ : Module.Dual ℝ (GradedQuotient I 2) |
      TauCeti.IsRegularPoint 𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2)) 𝓘(ℝ)
        (quotientDetFun I) ℓ} :=
  TauCeti.isOpen_setOf_isRegularPoint (contDiff_quotientDetFun I 1).contMDiff le_rfl

/-- **Regular-value theorem on the corank-at-most-one open set.** Whenever $I$ contains no square
of a nonzero linear form, $0 \in \mathbb{R}$ is a regular value of the restriction
$\det_I|_{U(I)} : U(I) \to \mathbb{R}$. -/
theorem isRegularValue_quotientDetFun_corankOneOpens {I : Ideal (MvPolynomial σ ℝ)}
    (hno_sq : ∀ g : homogeneousSubmodule σ ℝ 1, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I) :
    TauCeti.IsRegularValue 𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2)) 𝓘(ℝ)
      (fun x : corankOneOpens I ↦ quotientDetFun I x.1) 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro x hx
  have hℓ : x.1 ∈ corankOneLocus I :=
    (mem_corankOneLocus_iff_mem_corankOneOpenSet_and_det_eq_zero I x.1).mpr ⟨x.2, hx⟩
  have hreg : TauCeti.IsRegularPoint 𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2)) 𝓘(ℝ)
      (quotientDetFun I) x.1 := isRegularPoint_quotientDetFun hno_sq hℓ
  have hloc := TauCeti.isLocalDiffeomorph_subtype_val
    (I := 𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2))) (n := (1 : ℕ∞ω)) (U := corankOneOpens I) x
  exact hreg.comp
    (TauCeti.isRegularPoint_iff.mpr (hloc.isInvertible_mfderiv one_ne_zero).surjective)

end DetFunction

end DeterminantCalculus

/-! ### Smooth embedded hypersurface structure and tangent curves on the corank-one locus -/

section SmoothManifoldStructure

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Canonical homeomorphism identifying the corank-one locus $M(I)$ with the zero level set of
$\det_I$ inside the open set $U(I) = \mathrm{corankOneOpens}(I)$. -/
noncomputable def corankOneLocusHomeomorph (I : Ideal (MvPolynomial σ ℝ)) :
    ↥(corankOneLocus I) ≃ₜ {x : corankOneOpens I // quotientDetFun I x.1 = 0} where
  toFun ℓ := ⟨⟨ℓ.1, corankOneLocus_subset_corankOneOpenSet I ℓ.2⟩,
    ((mem_corankOneLocus_iff_mem_corankOneOpenSet_and_det_eq_zero I ℓ.1).mp ℓ.2).2⟩
  invFun x := ⟨x.1.1,
    (mem_corankOneLocus_iff_mem_corankOneOpenSet_and_det_eq_zero I x.1.1).mpr ⟨x.1.2, x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[grind =] theorem coe_corankOneLocusHomeomorph_apply (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : corankOneLocus I) :
    ((corankOneLocusHomeomorph I ℓ).1 : Module.Dual ℝ (GradedQuotient I 2)) = ℓ.1 := rfl

@[grind =] theorem coe_corankOneLocusHomeomorph_symm_apply (I : Ideal (MvPolynomial σ ℝ))
    (x : {x : corankOneOpens I // quotientDetFun I x.1 = 0}) :
    ((corankOneLocusHomeomorph I).symm x : Module.Dual ℝ (GradedQuotient I 2)) = x.1.1 := rfl

/-- The canonical codimension-one smooth atlas on the corank-one locus $M(I)$, modelled on
$\mathbb{R}^{\dim R_2 - 1}$ and retaining the subspace topology from $R_2^*$, obtained by pulling
back the regular-level atlas of $\det_I|_{U(I)}$ along `corankOneLocusHomeomorph I`. -/
@[instance_reducible]
noncomputable def corankOneLocusChartedSpace {I : Ideal (MvPolynomial σ ℝ)}
    (hno_sq : ∀ g : homogeneousSubmodule σ ℝ 1, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I) :
    ChartedSpace (Fin (Module.finrank ℝ (GradedQuotient I 2) - 1) → ℝ) ↥(corankOneLocus I) :=
  let _ := TauCeti.regularLevelChartedSpace
    (I := 𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2)))
    (f := fun x : corankOneOpens I ↦ quotientDetFun I x.1) (c := (0 : ℝ))
    (n := Module.finrank ℝ (GradedQuotient I 2) - 1)
    (fun x _ ↦ ((contDiff_quotientDetFun I 1).contMDiff.comp contMDiff_subtype_val) x)
    (isRegularValue_quotientDetFun_corankOneOpens hno_sq)
    (by rw [Subspace.dual_finrank_eq, Module.finrank_self])
  (corankOneLocusHomeomorph I).pullbackChartedSpace

private theorem isManifold_and_isSmoothEmbedding_corankOneLocus {I : Ideal (MvPolynomial σ ℝ)}
    (hno_sq : ∀ g : homogeneousSubmodule σ ℝ 1, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I)
    {m : ℕ∞ω} (hm : 1 ≤ m) :
    let _ := corankOneLocusChartedSpace hno_sq
    IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (GradedQuotient I 2) - 1) → ℝ) m ↥(corankOneLocus I) ∧
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ (GradedQuotient I 2) - 1) → ℝ)
      𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2)) m
      (Subtype.val : ↥(corankOneLocus I) → Module.Dual ℝ (GradedQuotient I 2)) := by
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ (GradedQuotient I 2) - 1) → ℝ)
  let I_E := 𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2))
  let q : corankOneOpens I → ℝ := fun x ↦ quotientDetFun I x.1
  have hqm : ContMDiff I_E 𝓘(ℝ) m q := (contDiff_quotientDetFun I m).contMDiff.comp
    contMDiff_subtype_val
  have hqr : TauCeti.IsRegularValue I_E 𝓘(ℝ) q 0 :=
    isRegularValue_quotientDetFun_corankOneOpens hno_sq
  have hn : Module.finrank ℝ (Module.Dual ℝ (GradedQuotient I 2)) - Module.finrank ℝ ℝ =
      Module.finrank ℝ (GradedQuotient I 2) - 1 := by
    rw [Subspace.dual_finrank_eq, Module.finrank_self]
  let _ := TauCeti.regularLevelChartedSpace (I := I_E) (f := q) (c := (0 : ℝ))
    (fun x _ ↦ (hqm x).of_le hm) hqr hn
  have _ := TauCeti.isManifold_regularLevel (I := I_E) (f := q) (c := (0 : ℝ)) hm
    (fun x _ ↦ hqm x) hqr hn
  let e := corankOneLocusHomeomorph I
  have hman : let _ := corankOneLocusChartedSpace hno_sq
      IsManifold K m ↥(corankOneLocus I) := e.pullback_isManifold K m
  refine ⟨hman, ?_⟩
  let _ := corankOneLocusChartedSpace hno_sq
  have _ := hman
  have hlev := TauCeti.isImmersionOfComplement_coe_regularLevel (I := I_E) (f := q) (c := (0 : ℝ))
    hm (fun x _ ↦ hqm x) hqr hn
  have hpre := TauCeti.isImmersionOfComplement_comp_diffeomorph (e.pullbackDiffeomorph K m) hlev
  rw [Homeomorph.coe_pullbackDiffeomorph] at hpre
  have hpost := TauCeti.isImmersionOfComplement_isLocalDiffeomorphAt_comp
    (fun x ↦ TauCeti.isLocalDiffeomorph_subtype_val (I := I_E) (n := m)
      (U := corankOneOpens I) (e x).1) hpre
  have heq : (fun x : corankOneLocus I ↦ ((e x).1 : Module.Dual ℝ (GradedQuotient I 2))) =
      Subtype.val := rfl
  simp only [Function.comp_def] at hpost
  rw [heq] at hpost
  exact ⟨hpost.isImmersion, Topology.IsEmbedding.subtypeVal⟩

/-- **Smooth manifold structure of the corank-one locus.** Whenever $I$ contains no square of a
nonzero linear form, $M(I)$ is a $C^m$ manifold of dimension $\dim_{\mathbb{R}} R_2 - 1$ for every
$m \ge 1$ (including $m = \infty$ and $m = \omega$). -/
theorem isManifold_corankOneLocus {I : Ideal (MvPolynomial σ ℝ)}
    (hno_sq : ∀ g : homogeneousSubmodule σ ℝ 1, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I)
    {m : ℕ∞ω} (hm : 1 ≤ m) :
    let _ := corankOneLocusChartedSpace hno_sq
    IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (GradedQuotient I 2) - 1) → ℝ) m
      ↥(corankOneLocus I) :=
  (isManifold_and_isSmoothEmbedding_corankOneLocus hno_sq hm).1

/-- **Smooth embedded hypersurface theorem.** Whenever $I$ contains no square of a nonzero linear
form, the inclusion $M(I) \hookrightarrow R_2^*$ is a $C^m$ smooth embedding for every $m \ge 1$
(including $m = \infty$ and $m = \omega$). -/
theorem isSmoothEmbedding_coe_corankOneLocus {I : Ideal (MvPolynomial σ ℝ)}
    (hno_sq : ∀ g : homogeneousSubmodule σ ℝ 1, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I)
    {m : ℕ∞ω} (hm : 1 ≤ m) :
    let _ := corankOneLocusChartedSpace hno_sq
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ (GradedQuotient I 2) - 1) → ℝ)
      𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2)) m
      (Subtype.val : ↥(corankOneLocus I) → Module.Dual ℝ (GradedQuotient I 2)) :=
  (isManifold_and_isSmoothEmbedding_corankOneLocus hno_sq hm).2

/-- **Exact tangent-space identification.** At every $\ell \in M(I)$, the image of the manifold
differential of the embedding $M(I) \hookrightarrow R_2^*$ equals the algebraic tangent hyperplane
`corankOneTangentSubspace ℓ.1`. -/
theorem range_mfderiv_coe_corankOneLocus {I : Ideal (MvPolynomial σ ℝ)}
    (hno_sq : ∀ g : homogeneousSubmodule σ ℝ 1, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I)
    (ℓ : corankOneLocus I) :
    let _ := corankOneLocusChartedSpace hno_sq
    (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (GradedQuotient I 2) - 1) → ℝ)
      𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2))
      (Subtype.val : ↥(corankOneLocus I) → Module.Dual ℝ (GradedQuotient I 2)) ℓ).range =
      corankOneTangentSubspace ℓ.1 := by
  let _ := corankOneLocusChartedSpace hno_sq
  have _ := isManifold_corankOneLocus hno_sq (m := (1 : ℕ∞ω)) le_rfl
  have hreg := isRegularPoint_quotientDetFun hno_sq ℓ.2
  have hker_mf : (mfderiv 𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2)) 𝓘(ℝ)
      (quotientDetFun I) ℓ.1).ker = corankOneTangentSubspace ℓ.1 := by
    rw [mfderiv_eq_fderiv]
    exact ker_fderiv_quotientDetFun_eq_corankOneTangentSubspace ℓ.2
  rw [← hker_mf]
  refine hreg.range_mfderiv_eq_ker_mfderiv
    (.of_forall fun y : corankOneLocus I ↦
      ((mem_corankOneLocus_iff_mem_corankOneOpenSet_and_det_eq_zero I y.1).mp y.2).2)
    ((isSmoothEmbedding_coe_corankOneLocus hno_sq le_rfl).isImmersion.mfderiv_injective
      one_ne_zero ℓ) ?_
  have hfin_ker : Module.finrank ℝ (corankOneTangentSubspace ℓ.1) + 1 =
      Module.finrank ℝ (GradedQuotient I 2) :=
    finrank_corankOneTangentSubspace_add_one hno_sq ℓ.2
  rw [Module.finrank_fin_fun, Subspace.dual_finrank_eq, Module.finrank_self]
  omega

/-- **Hyperplane characterization of the geometric tangent space.** At $\ell \in M(I)$ with nonzero
kernel element $q \in \ker(\varphi_\ell) \setminus \{0\}$, a functional $\mu \in R_2^*$ lies in the
tangent space of the embedded hypersurface $M(I)$ at $\ell$ if and only if $\mu([q^2]) = 0$. -/
theorem mem_range_mfderiv_coe_corankOneLocus_iff_of_mem_quotientQuadKer
    {I : Ideal (MvPolynomial σ ℝ)}
    (hno_sq : ∀ g : homogeneousSubmodule σ ℝ 1, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I)
    (ℓ : corankOneLocus I) {q : homogeneousSubmodule σ ℝ 1}
    (hq_ker : q ∈ quotientQuadKer ℓ.1) (hq0 : q ≠ 0)
    (μ : Module.Dual ℝ (GradedQuotient I 2)) :
    let _ := corankOneLocusChartedSpace hno_sq
    μ ∈ (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (GradedQuotient I 2) - 1) → ℝ)
      𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2))
      (Subtype.val : ↥(corankOneLocus I) → Module.Dual ℝ (GradedQuotient I 2)) ℓ).range ↔
      μ (mkGradedQuotient I 2 (homogeneousMul 1 1 q q)) = 0 := by
  let _ := corankOneLocusChartedSpace hno_sq
  dsimp only
  rw [range_mfderiv_coe_corankOneLocus hno_sq ℓ]
  exact mem_corankOneTangentSubspace_iff_of_mem_quotientQuadKer ℓ.2 hq_ker hq0 μ

/-- **Surjectivity of kernel-row evaluation on the geometric tangent space.** Whenever $g h \in I$
for $g, h \in S_1$ with $g \ne 0$ forces $h = 0$, the evaluation map
$\mu \mapsto (\mu([g_0 X_i]))_{i \in \sigma}$ for $g_0 = \sum_i v_i X_i$ with
$v \in \ker(M_I(\ell)) \setminus \{0\}$ carries the geometric tangent space of $M(I)$ at $\ell$
onto $v^\perp = \{w : \sigma \to \mathbb{R} \mid v \cdot w = 0\}$. -/
theorem image_range_mfderiv_coe_corankOneLocus_linearMulEvalMap
    {I : Ideal (MvPolynomial σ ℝ)}
    (hmul_zero : ∀ g h : homogeneousSubmodule σ ℝ 1,
      g ≠ 0 → (g : MvPolynomial σ ℝ) * (h : MvPolynomial σ ℝ) ∈ I → h = 0)
    (ℓ : corankOneLocus I) {v : σ → ℝ}
    (hv_ker : v ∈ LinearMap.ker (quotientAssociatedMatrix I ℓ.1).mulVecLin) (hv0 : v ≠ 0) :
    let hno_sq : ∀ g : homogeneousSubmodule σ ℝ 1, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I :=
      fun g hg0 hg2 ↦ hg0 (hmul_zero g g hg0 (by simpa [sq] using hg2))
    let _ := corankOneLocusChartedSpace hno_sq
    let T : Submodule ℝ (Module.Dual ℝ (GradedQuotient I 2)) :=
      (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (GradedQuotient I 2) - 1) → ℝ)
        𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2))
        (Subtype.val : ↥(corankOneLocus I) → Module.Dual ℝ (GradedQuotient I 2)) ℓ).range
    linearMulEvalMap I (linearFormEquiv v) '' (T : Set (Module.Dual ℝ (GradedQuotient I 2))) =
      {w : σ → ℝ | v ⬝ᵥ w = 0} := by
  intro hno_sq
  let _ := corankOneLocusChartedSpace hno_sq
  dsimp only
  rw [range_mfderiv_coe_corankOneLocus hno_sq ℓ]
  exact image_corankOneTangentSubspace_linearMulEvalMap hmul_zero ℓ.2 hv_ker hv0

end SmoothManifoldStructure

section SmoothCurves

variable {σ : Type*} [Fintype σ]

/-- **Smooth tangent-realizing curves in the corank-one locus.** Whenever $I$ contains no square of
a nonzero linear form, for every $\ell \in M(I)$ and every tangent vector $v \in T_\ell M(I)$,
there exists a globally $C^\infty$ curve $\gamma : \mathbb{R} \to R_2^*$ with $\gamma(0) = \ell$,
$\gamma'(0) = v$, and $\gamma(t) \in M(I)$ for all $t \in \mathbb{R}$ (in particular, eventually
around $0$). -/
theorem exists_smooth_curve_corankOneLocus {I : Ideal (MvPolynomial σ ℝ)}
    (hno_sq : ∀ g : homogeneousSubmodule σ ℝ 1, g ≠ 0 → (g : MvPolynomial σ ℝ) ^ 2 ∉ I)
    {ℓ : Module.Dual ℝ (GradedQuotient I 2)} (hℓ : ℓ ∈ corankOneLocus I)
    {v : Module.Dual ℝ (GradedQuotient I 2)} (hv : v ∈ corankOneTangentSubspace ℓ) :
    ∃ γ : ℝ → Module.Dual ℝ (GradedQuotient I 2),
      ContDiff ℝ ∞ γ ∧ γ 0 = ℓ ∧ HasDerivAt γ v 0 ∧ ∀ t : ℝ, γ t ∈ corankOneLocus I := by
  classical
  have h1_le_infty : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  let _ := corankOneLocusChartedSpace hno_sq
  have _ := isManifold_corankOneLocus hno_sq (m := (∞ : ℕ∞ω)) h1_le_infty
  let x : corankOneLocus I := ⟨ℓ, hℓ⟩
  let d := Module.finrank ℝ (GradedQuotient I 2) - 1
  let K := 𝓘(ℝ, Fin d → ℝ)
  let I_E := 𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2))
  have hv_mem : v ∈ (mfderiv K I_E (Subtype.val : ↥(corankOneLocus I) → _) x).range := by
    rw [range_mfderiv_coe_corankOneLocus hno_sq x]
    exact hv
  obtain ⟨w_tan, hw⟩ := hv_mem
  let w : Fin d → ℝ := w_tan
  let φ := chartAt (Fin d → ℝ) x
  have hφx : φ x ∈ φ.target := φ.map_source (mem_chart_source _ x)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) hφx
  let r : ℝ := ε / (2 * (Real.pi * (‖w‖ + 1)))
  have hr_pos : 0 < r := by
    positivity [Real.pi_pos]
  let s : ℝ → ℝ := fun t ↦ r * Real.arctan (t / r)
  let c : ℝ → (Fin d → ℝ) := fun t ↦ φ x + s t • w
  have hc_mem : ∀ t : ℝ, c t ∈ φ.target := fun t ↦ by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hr_pos]
    have harctan : |Real.arctan (t / r)| < Real.pi / 2 :=
      abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have h1 : r * |Real.arctan (t / r)| * ‖w‖ < r * (Real.pi / 2) * (‖w‖ + 1) := by
      have hmul1 : r * |Real.arctan (t / r)| < r * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left harctan hr_pos
      have hnonneg : 0 ≤ r * |Real.arctan (t / r)| := by positivity
      calc r * |Real.arctan (t / r)| * ‖w‖
          ≤ r * |Real.arctan (t / r)| * (‖w‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hnonneg
        _ < r * (Real.pi / 2) * (‖w‖ + 1) :=
            mul_lt_mul_of_pos_right hmul1 (by positivity)
    have h2 : r * (Real.pi / 2) * (‖w‖ + 1) = ε / 4 := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hw1 : ‖w‖ + 1 ≠ 0 := by positivity
      dsimp only [r]
      field_simp
      ring
    linarith
  let γ : ℝ → Module.Dual ℝ (GradedQuotient I 2) := fun t ↦ (φ.symm (c t) : _)
  have hs_smooth : ContDiff ℝ ∞ s :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const r))
  have hc_smooth : ContDiff ℝ ∞ c :=
    contDiff_const.add (hs_smooth.smul contDiff_const)
  have hval_smooth : ContMDiff K I_E ∞ (Subtype.val : ↥(corankOneLocus I) → _) :=
    (isSmoothEmbedding_coe_corankOneLocus hno_sq h1_le_infty).isImmersion.contMDiff
  have hγ_smooth : ContDiff ℝ ∞ γ := by
    rw [← contMDiff_iff_contDiff]
    intro t
    have hφ_symm : ContMDiffAt K K ∞ φ.symm (c t) :=
      contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds (hc_mem t))
    exact (hval_smooth (φ.symm (c t))).comp t (hφ_symm.comp t (hc_smooth.contMDiff t))
  have hs0 : s 0 = 0 := by simp [s]
  have hc0 : c 0 = φ x := by simp [c, hs0]
  have hγ0 : γ 0 = ℓ := by
    dsimp only [γ]
    rw [hc0, φ.left_inv (mem_chart_source _ x)]
  have hs_deriv : HasDerivAt s 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / r) (1 / r) 0 := (hasDerivAt_id 0).div_const r
    have h2 := (Real.hasDerivAt_arctan (0 / r)).comp 0 h1
    have h3 : HasDerivAt s (r * (1 / (1 + (0 / r) ^ 2) * (1 / r))) 0 := h2.const_mul r
    have hval : r * (1 / (1 + (0 / r) ^ 2) * (1 / r)) = 1 := by
      have hr0 : r ≠ 0 := hr_pos.ne'
      simp [hr0]
    rwa [hval] at h3
  have hc_deriv : HasDerivAt c w 0 := by
    have h := (hs_deriv.smul_const w).const_add (φ x)
    rwa [one_smul] at h
  have hval_fderiv : HasFDerivAt (Subtype.val ∘ φ.symm)
      ((tangentSpaceCastModel I_E x.1).toContinuousLinearMap.comp
        ((mfderiv K I_E (Subtype.val : ↥(corankOneLocus I) → _) x).comp
          (tangentSpaceCastModel K x).symm.toContinuousLinearMap)) (φ x) := by
    have hmd : MDifferentiableAt K I_E (Subtype.val : ↥(corankOneLocus I) → _) x :=
      (hval_smooth x).mdifferentiableAt (by simp)
    have hfd := hmd.hasMFDerivAt.2
    have hrange : Set.range K = Set.univ := Set.range_id
    rw [hrange, hasFDerivWithinAt_univ] at hfd
    exact hfd
  have hγ_deriv : HasDerivAt γ v 0 := by
    have hcomp := hval_fderiv.comp_hasDerivAt_of_eq 0 hc_deriv hc0.symm
    have hev : ((tangentSpaceCastModel I_E x.1).toContinuousLinearMap.comp
        ((mfderiv K I_E (Subtype.val : ↥(corankOneLocus I) → _) x).comp
          (tangentSpaceCastModel K x).symm.toContinuousLinearMap)) w = v := hw
    rwa [hev] at hcomp
  exact ⟨γ, hγ_smooth, hγ0, hγ_deriv, fun t ↦ (φ.symm (c t)).2⟩

end SmoothCurves

/-! ### Nontrivial `Fin 2` witnesses and sharpness of the no-linear-square hypothesis -/

section Witnesses

private noncomputable def finTwoPointEval (p : Fin 2 → ℝ) :
    Module.Dual ℝ (GradedQuotient (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) 2) :=
  (idealHomogeneousSubmodule (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) 2).liftQ
    { toFun := fun f : homogeneousSubmodule (Fin 2) ℝ 2 ↦ eval p f.1
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    fun f hf ↦ by
      rw [mem_idealHomogeneousSubmodule_iff, Ideal.mem_bot] at hf
      simp [hf]

private lemma no_sq_mem_bot_fin_two :
    ∀ g : homogeneousSubmodule (Fin 2) ℝ 1, g ≠ 0 →
      (g : MvPolynomial (Fin 2) ℝ) ^ 2 ∉ (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) := by
  intro g hg0 hg2
  rw [Ideal.mem_bot, sq_eq_zero_iff] at hg2
  exact hg0 (Subtype.ext hg2)

/-- Positive non-vacuity witness on $\mathbb{R}[X_0, X_1]$ with $I = \bot$: the point evaluation
$f \mapsto f(1, 0)$ lies in `corankOneLocus ⊥` (hence in `corankOneOpenSet ⊥`), has Gram
determinant $0$, and is a regular point of `quotientDetFun ⊥`. -/
theorem exists_mem_corankOneLocus_regular :
    ∃ ℓ : Module.Dual ℝ (GradedQuotient (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) 2),
      ℓ ∈ corankOneLocus (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) ∧
      ℓ ∈ corankOneOpenSet (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) ∧
      quotientDetFun (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) ℓ = 0 ∧
      TauCeti.IsRegularPoint
        𝓘(ℝ, Module.Dual ℝ (GradedQuotient (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) 2)) 𝓘(ℝ)
        (quotientDetFun (⊥ : Ideal (MvPolynomial (Fin 2) ℝ))) ℓ := by
  let I : Ideal (MvPolynomial (Fin 2) ℝ) := ⊥
  let ℓ := finTwoPointEval ![1, 0]
  have hmat : quotientAssociatedMatrix I ℓ =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [I, ℓ, finTwoPointEval, quotientAssociatedMatrix_apply, mkGradedQuotient_def]
  have hker : LinearMap.ker (quotientAssociatedMatrix I ℓ).mulVecLin =
      ℝ ∙ (![0, 1] : Fin 2 → ℝ) := by
    rw [hmat]
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    refine ⟨fun hv ↦ ⟨v 1, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hv0 : v 0 = 0 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hv 0
      ext k
      fin_cases k <;> simp [hv0]
    · subst hc
      ext k
      fin_cases k <;> simp [Matrix.mulVec, dotProduct]
  have hℓ : ℓ ∈ corankOneLocus I := by
    rw [mem_corankOneLocus_iff_finrank_ker_matrix, hker, finrank_span_singleton]
    exact fun h0 ↦ one_ne_zero (congr_fun h0 1)
  exact ⟨ℓ, hℓ, corankOneLocus_subset_corankOneOpenSet I hℓ,
    ((mem_corankOneLocus_iff_mem_corankOneOpenSet_and_det_eq_zero I ℓ).mp hℓ).2,
    isRegularPoint_quotientDetFun no_sq_mem_bot_fin_two hℓ⟩

/-- Negative witness of rank $0$ on $\mathbb{R}[X_0, X_1]$ with $I = \bot$: the zero functional lies
outside `corankOneOpenSet ⊥` and `corankOneLocus ⊥`, has Gram determinant $0$, and is a singular
(non-regular) point of `quotientDetFun ⊥`. -/
theorem exists_notMem_corankOneOpenSet_zero :
    ∃ ℓ : Module.Dual ℝ (GradedQuotient (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) 2),
      ℓ ∉ corankOneLocus (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) ∧
      ℓ ∉ corankOneOpenSet (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) ∧
      quotientDetFun (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) ℓ = 0 ∧
      ¬ TauCeti.IsRegularPoint
        𝓘(ℝ, Module.Dual ℝ (GradedQuotient (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) 2)) 𝓘(ℝ)
        (quotientDetFun (⊥ : Ideal (MvPolynomial (Fin 2) ℝ))) ℓ := by
  let I : Ideal (MvPolynomial (Fin 2) ℝ) := ⊥
  refine ⟨0, ?_, ?_, ?_, ?_⟩
  · rw [mem_corankOneLocus_iff_finrank_ker_matrix, map_zero]
    have hker : LinearMap.ker (0 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin = ⊤ := by ext; simp
    rw [hker, finrank_top, Module.finrank_pi, Fintype.card_fin]
    decide
  · rw [mem_corankOneOpenSet_iff_finrank_ker_matrix, map_zero]
    have hker : LinearMap.ker (0 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin = ⊤ := by ext; simp
    rw [hker, finrank_top, Module.finrank_pi, Fintype.card_fin]
    decide
  · simp [quotientDetFun_apply]
  · rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
    intro hsurj
    obtain ⟨μ, hμ⟩ := hsurj 1
    rw [fderiv_quotientDetFun_apply, map_zero,
      Matrix.adjugate_eq_zero_of_rank_add_two_le (by simp),
      Matrix.zero_mul, Matrix.trace_zero] at hμ
    exact zero_ne_one hμ

/-- Negative witness of full rank $2$ on $\mathbb{R}[X_0, X_1]$ with $I = \bot$: the functional
$f \mapsto f(1, 0) + f(0, 1)$ has associated matrix $I_2$, hence lies in `corankOneOpenSet ⊥` with
Gram determinant $1 \ne 0$ and therefore outside `corankOneLocus ⊥`. -/
theorem exists_mem_corankOneOpenSet_notMem_corankOneLocus :
    ∃ ℓ : Module.Dual ℝ (GradedQuotient (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) 2),
      ℓ ∈ corankOneOpenSet (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) ∧
      ℓ ∉ corankOneLocus (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) ∧
      quotientDetFun (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) ℓ = 1 := by
  let I : Ideal (MvPolynomial (Fin 2) ℝ) := ⊥
  let ℓ := finTwoPointEval ![1, 0] + finTwoPointEval ![0, 1]
  have hmat : quotientAssociatedMatrix I ℓ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [I, ℓ, finTwoPointEval, quotientAssociatedMatrix_apply, mkGradedQuotient_def]
  have hdet : quotientDetFun I ℓ = 1 := by
    rw [quotientDetFun_apply, hmat, Matrix.det_one]
  have hopen : ℓ ∈ corankOneOpenSet I := by
    rw [mem_corankOneOpenSet_iff_adjugate_ne_zero, hmat, Matrix.adjugate_one]
    exact one_ne_zero
  have hnot : ℓ ∉ corankOneLocus I := by
    rw [mem_corankOneLocus_iff_mem_corankOneOpenSet_and_det_eq_zero, ← quotientDetFun_apply, hdet]
    exact fun h ↦ one_ne_zero h.2
  exact ⟨ℓ, hopen, hnot, hdet⟩

/-- **Sharpness of the no-linear-square hypothesis.** For $I = \langle X_0^2 \rangle \subseteq
\mathbb{R}[X_0, X_1]$, the functional $f \mapsto f(0, 1)$ descends to $R_2^*$ and lies in
`corankOneLocus I` (with $\ker(\varphi_\ell) = \mathbb{R} \cdot X_0$), yet $D(\det_I)_\ell = 0$
so $\ell$ is not a regular point of `quotientDetFun I`. -/
theorem exists_corankOneLocus_not_regular_of_sq_mem :
    let I : Ideal (MvPolynomial (Fin 2) ℝ) := Ideal.span {X 0 ^ 2}
    ∃ ℓ : Module.Dual ℝ (GradedQuotient I 2),
      ℓ ∈ corankOneLocus I ∧
      ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Module.Dual ℝ (GradedQuotient I 2)) 𝓘(ℝ)
        (quotientDetFun I) ℓ := by
  let I : Ideal (MvPolynomial (Fin 2) ℝ) := Ideal.span {X 0 ^ 2}
  let ℓ : Module.Dual ℝ (GradedQuotient I 2) :=
    (idealHomogeneousSubmodule I 2).liftQ
      { toFun := fun f : homogeneousSubmodule (Fin 2) ℝ 2 ↦ eval ![0, 1] f.1
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      fun f hf ↦ by
        rw [mem_idealHomogeneousSubmodule_iff, Ideal.mem_span_singleton] at hf
        obtain ⟨q, hq⟩ := hf
        simp [hq]
  have hmat : quotientAssociatedMatrix I ℓ =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [I, ℓ, quotientAssociatedMatrix_apply, mkGradedQuotient_def]
  have hker : LinearMap.ker (quotientAssociatedMatrix I ℓ).mulVecLin =
      ℝ ∙ (![1, 0] : Fin 2 → ℝ) := by
    rw [hmat]
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    refine ⟨fun hv ↦ ⟨v 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hv1 : v 1 = 0 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hv 1
      ext k
      fin_cases k <;> simp [hv1]
    · subst hc
      ext k
      fin_cases k <;> simp [Matrix.mulVec, dotProduct]
  have hℓ : ℓ ∈ corankOneLocus I := by
    rw [mem_corankOneLocus_iff_finrank_ker_matrix, hker, finrank_span_singleton]
    exact fun h0 ↦ one_ne_zero (congr_fun h0 0)
  refine ⟨ℓ, hℓ, ?_⟩
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv, surjective_fderiv_quotientDetFun_iff hℓ]
  push Not
  refine ⟨homogeneousVar 0, ?_, ?_, Ideal.subset_span (Set.mem_singleton _)⟩
  · have hker0 : (![1, 0] : Fin 2 → ℝ) ∈
        LinearMap.ker (quotientAssociatedMatrix I ℓ).mulVecLin := by
      rw [hker]
      exact Submodule.mem_span_singleton_self _
    have hvar : homogeneousVar (R := ℝ) (0 : Fin 2) = linearFormEquiv ![1, 0] := by
      rw [linearFormEquiv_apply, Fin.sum_univ_two]
      simp
    rw [hvar, quotientQuadKer_def, linearFormEquiv_mem_bilinKer_iff,
      associatedMatrix_comp_mkGradedQuotient]
    exact hker0
  · intro h0
    have hcoeff := congrArg (fun f : homogeneousSubmodule (Fin 2) ℝ 1 ↦
      eval ![1, 0] f.1) h0
    simp at hcoeff

end Witnesses

end MvPolynomial
