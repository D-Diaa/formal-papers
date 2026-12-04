module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Archimedean Place Products and Borel Generator Spaces over Number Fields

Let $K$ be an algebraic number field of degree $d = [K : \mathbb{Q}] = r_1 + 2 r_2$ with ring
of integers $\mathcal{O}_K$, $r_1$ real infinite places, and $r_2$ conjugate pairs of complex
infinite places. In Borel's computation of the stable real cohomology of arithmetic groups
(Borel 1974, Sections 10--12) and the resulting higher algebraic $K$-theory ranks of rings of
integers (Borel 1974; Borel 1981; Burgos Gil 2002, Sections 2.1--2.2), the arithmetic subgroup
$\mathrm{SL}_n(\mathcal{O}_K)$ embeds diagonally across the Archimedean places of $K$ into
$\prod_{v \mid \infty} \mathrm{SL}_n(\mathbb{C})$, with each real place $v$ factoring through
$\mathrm{SL}_n(\mathbb{R})$.

By Matsushima's comparison and symmetric-space invariant forms on
$\prod_{v \text{ real}} \mathrm{SL}_n(\mathbb{R})/\mathrm{SO}(n) \times
\prod_{v \text{ complex}} \mathrm{SL}_n(\mathbb{C})/\mathrm{SU}(n)$, the primitive stable real
cohomology generators in odd degree $2 m - 1$ ($m \ge 2$) decompose across the infinite places
of $K$:
- Every real infinite place contributes one primitive generator in degrees
  $2 m - 1 \equiv 1 \pmod{4}$ (that is, odd weights $m \ge 3$: $K_5, K_9, K_{13}, \dots$) and
  zero generators in degrees $2 m - 1 \equiv 3 \pmod{4}$ (even weights $m \ge 2$).
- Every complex infinite place contributes one primitive generator in every odd degree
  $2 m - 1 \ge 3$ (all weights $m \ge 2$: $K_3, K_5, K_7, K_9, \dots$).

Consequently, the space $B_K^{(m)}$ of Archimedean Borel generators at weight $m \ge 2$ has
dimension $r_1 + r_2$ for odd $m$ and $r_2$ for even $m$, satisfying Borel's fundamental
consecutive-weight identity $\dim_{\mathbb{R}} B_K^{(m)} + \dim_{\mathbb{R}} B_K^{(m+1)} =
[K : \mathbb{Q}]$, while at weight $m = 1$ ($K_1(\mathcal{O}_K) \otimes \mathbb{R}$) the
determinant-one constraint reduces the unit rank to $r_1 + r_2 - 1$ by Dirichlet's unit theorem.

## Main declarations

- **Diagonal Archimedean embeddings**: `archPlaceRingHom`, `archPlaceRingHom_apply`,
  `archPlaceRingHom_injective`, `archPlaceRingHom_norm`, `arithPlaceHom`,
  `arithPlaceHom_apply`, `arithPlaceHom_injective`, `arithDiagEmbed`, `arithDiagEmbed_apply`,
  `arithDiagEmbed_entry`, `arithDiagEmbed_injective`, `arithShearTwo`, `arithShearTwo_ne_one`,
  `arithDiagEmbed_shearTwo_ne_one`.
- **Real-place reality and $\mathrm{SL}_n(\mathbb{R})$ factorization**:
  `archRealPlaceRingHom`, `archRealPlaceRingHom_apply`, `archRealPlaceRingHom_coe_complex`,
  `archRealPlaceRingHom_injective`, `arithRealPlaceHom`, `arithRealPlaceHom_apply`,
  `arithRealPlaceHom_injective`, `arithDiagEmbed_im_eq_zero_of_isReal`,
  `arithDiagEmbed_conj_eq_of_isReal`, `arithDiagEmbed_eq_map_ofReal_of_isReal`,
  `arithDiagEmbed_comp_eval_of_isReal`.
- **Active Archimedean places and Borel generator spaces**: `BorelActivePlace`,
  `borelActivePlaceIsEmptyOfLtTwo`, `borelActivePlaceEquivOfOdd`,
  `borelActivePlaceEquivOfEven`, `borelActivePlace_three_nonempty`,
  `borelActivePlace_card_of_lt_two`, `borelActivePlace_card_of_odd`,
  `borelActivePlace_card_of_even`, `BorelPlaceSpace`, `borelPlaceSpaceFunEquiv`,
  `realPlaceGen`, `realPlaceGen_self`, `realPlaceGen_ne_zero`, `complexPlaceGen`,
  `complexPlaceGen_self`, `complexPlaceGen_ne_zero`, `realPlaceGen_apply_complex_eq_zero`.
- **Exact Borel rank theorems and consecutive-weight identity**: `borelOddRank`,
  `borelOddRank_eq_finrank`, `borelPlaceSpace_finrank_of_lt_two`,
  `borelPlaceSpace_finrank_zero`, `borelPlaceSpace_finrank_one`,
  `borelPlaceSpace_finrank_of_odd`, `borelPlaceSpace_finrank_of_odd_eq_card`,
  `borelPlaceSpace_finrank_pos_of_odd`, `borelPlaceSpace_finrank_of_even`,
  `borelPlaceSpace_finrank`, `borelPlaceSpace_finrank_add_two`,
  `borelPlaceSpace_finrank_add_succ`, `borelPlaceSpace_finrank_add_succ_ringOfIntegers`,
  `borelPlaceSpace_finrank_of_isTotallyReal_even`,
  `borelPlaceSpace_finrank_of_isTotallyReal_odd`,
  `borelPlaceSpace_two_mul_finrank_of_isTotallyComplex`.
- **Exterior algebra models and multi-weight truncated spaces**:
  `borelPlaceExterior_finiteDimensional`, `borelPlaceExterior_finrank`,
  `borelPlaceExteriorPower_finrank`, `borelPlaceExterior_finrank_mul_succ`,
  `BorelTruncatedSpace`, `borelTruncatedDirectSumEquiv`, `borelTruncatedSigmaFunEquiv`,
  `borelTruncatedDirectSum_finrank`, `borelTruncatedSigmaFun_finrank`,
  `borelTruncatedSpace_finrank`, `borelTruncatedSpace_finrank_zero`,
  `borelTruncatedSpace_finrank_succ`, `borelTruncatedSpace_finrank_two_add_two_mul`,
  `borelTruncatedExterior_finiteDimensional`, `borelTruncatedExterior_finrank`,
  `borelTruncatedExterior_finrank_two_add_two_mul`.
- **Specialization to $K = \mathbb{Q}$ and $m = 1$ Dirichlet sharpness**:
  `arithRatIntEquiv`, `arithRatIntEquiv_apply`, `archPlace_card_rat`,
  `archPlace_nrRealPlaces_rat`, `archPlace_nrComplexPlaces_rat`,
  `borelPlaceSpace_rat_finrank_of_even`, `borelPlaceSpace_rat_finrank_of_odd`,
  `borelPlaceSpace_rat_two_finrank`, `borelPlaceSpace_rat_three_finrank`,
  `borelPlaceExterior_rat_two_finrank`, `borelPlaceExterior_rat_three_finrank`,
  `borelOddRank_weight_one_unit_rank_add_one`, `borelOddRank_weight_one_ne_place_sum`,
  `borelOddRank_rat_units_finrank_zero`, `borelOddRank_rat_sharpness_m_ge_two`.
-/

public section

open scoped DirectSum Finset

namespace PaperLib.NumberTheory.Iwasawa.BorelRegulator

/-! ### 1. Diagonal Archimedean Embeddings of $\mathrm{SL}_n(\mathcal{O}_K)$ -/

/-- Canonical complex ring homomorphism $\mathcal{O}_K \to \mathbb{C}$ induced by an infinite
place $v$ of a field $K$ via its chosen complex embedding $K \hookrightarrow \mathbb{C}$. -/
@[expose]
noncomputable def archPlaceRingHom (K : Type*) [Field K]
    (v : NumberField.InfinitePlace K) :
    NumberField.RingOfIntegers K →+* ℂ :=
  v.embedding.comp (algebraMap (NumberField.RingOfIntegers K) K)

/-- Pointwise evaluation of `archPlaceRingHom` on an algebraic integer $x \in \mathcal{O}_K$. -/
@[simp]
theorem archPlaceRingHom_apply (K : Type*) [Field K]
    (v : NumberField.InfinitePlace K) (x : NumberField.RingOfIntegers K) :
    archPlaceRingHom K v x =
      v.embedding (algebraMap (NumberField.RingOfIntegers K) K x) :=
  rfl

/-- Every infinite place $v$ induces an injective ring homomorphism
$\mathcal{O}_K \hookrightarrow \mathbb{C}$. -/
theorem archPlaceRingHom_injective (K : Type*) [Field K]
    (v : NumberField.InfinitePlace K) :
    Function.Injective (archPlaceRingHom K v) :=
  v.embedding.injective.comp NumberField.RingOfIntegers.coe_injective

/-- The complex norm of `archPlaceRingHom K v x` recovers the Archimedean absolute value
$v(x)$ on $\mathcal{O}_K$. -/
theorem archPlaceRingHom_norm (K : Type*) [Field K]
    (v : NumberField.InfinitePlace K) (x : NumberField.RingOfIntegers K) :
    ‖archPlaceRingHom K v x‖ = v (algebraMap (NumberField.RingOfIntegers K) K x) := by
  rw [archPlaceRingHom_apply]
  exact NumberField.InfinitePlace.norm_embedding_eq v
    (algebraMap (NumberField.RingOfIntegers K) K x)

/-- Single-place Archimedean group homomorphism
$\mathrm{SL}_n(\mathcal{O}_K) \to \mathrm{SL}_n(\mathbb{C})$ attached to an infinite place $v$. -/
@[expose]
noncomputable def arithPlaceHom (K : Type*) [Field K]
    (v : NumberField.InfinitePlace K) (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers K) →*
      Matrix.SpecialLinearGroup (Fin n) ℂ :=
  Matrix.SpecialLinearGroup.map
    (v.embedding.comp (algebraMap (NumberField.RingOfIntegers K) K))

/-- Unfolding of `arithPlaceHom` in terms of `Matrix.SpecialLinearGroup.map`. -/
@[simp]
theorem arithPlaceHom_apply (K : Type*) [Field K]
    (v : NumberField.InfinitePlace K) (n : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers K)) :
    arithPlaceHom K v n γ =
      Matrix.SpecialLinearGroup.map
        (v.embedding.comp (algebraMap (NumberField.RingOfIntegers K) K)) γ :=
  rfl

/-- Every single infinite place induces an injective homomorphism
$\mathrm{SL}_n(\mathcal{O}_K) \hookrightarrow \mathrm{SL}_n(\mathbb{C})$. -/
theorem arithPlaceHom_injective (K : Type*) [Field K]
    (v : NumberField.InfinitePlace K) (n : ℕ) :
    Function.Injective (arithPlaceHom K v n) := by
  intro γ₁ γ₂ h
  refine Matrix.SpecialLinearGroup.ext γ₁ γ₂ (fun i j => ?_)
  have hij : (arithPlaceHom K v n γ₁ : Matrix (Fin n) (Fin n) ℂ) i j =
      (arithPlaceHom K v n γ₂ : Matrix (Fin n) (Fin n) ℂ) i j := by
    rw [h]
  simp only [arithPlaceHom, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply, RingHom.coe_comp,
    Function.comp_apply] at hij
  exact NumberField.RingOfIntegers.coe_injective (v.embedding.injective hij)

/-- Canonical diagonal Archimedean group homomorphism embedding
$\mathrm{SL}_n(\mathcal{O}_K)$ into $\prod_{v \mid \infty} \mathrm{SL}_n(\mathbb{C})$ across all
infinite places $v$ of $K$. -/
@[expose]
noncomputable def arithDiagEmbed (K : Type*) [Field K] (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers K) →*
      (NumberField.InfinitePlace K → Matrix.SpecialLinearGroup (Fin n) ℂ) where
  toFun γ v :=
    Matrix.SpecialLinearGroup.map
      (v.embedding.comp (algebraMap (NumberField.RingOfIntegers K) K)) γ
  map_one' := by
    funext v
    exact map_one _
  map_mul' γ₁ γ₂ := by
    funext v
    exact map_mul _ γ₁ γ₂

/-- Evaluation of `arithDiagEmbed K n` at an infinite place $v$ of $K$. -/
@[simp]
theorem arithDiagEmbed_apply (K : Type*) [Field K] (n : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers K))
    (v : NumberField.InfinitePlace K) :
    arithDiagEmbed K n γ v =
      Matrix.SpecialLinearGroup.map
        (v.embedding.comp (algebraMap (NumberField.RingOfIntegers K) K)) γ :=
  rfl

/-- Matrix-entry formula for the $v$-component of `arithDiagEmbed K n γ`. -/
theorem arithDiagEmbed_entry (K : Type*) [Field K] (n : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers K))
    (v : NumberField.InfinitePlace K) (i j : Fin n) :
    arithDiagEmbed K n γ v i j =
      v.embedding (algebraMap (NumberField.RingOfIntegers K) K (γ i j)) := by
  simp [arithDiagEmbed_apply]

/-- **Injectivity of the Diagonal Archimedean Embedding**: for every algebraic number field
$K$ and every matrix size $n \in \mathbb{N}$, the diagonal homomorphism
$\mathrm{SL}_n(\mathcal{O}_K) \to \prod_{v \mid \infty} \mathrm{SL}_n(\mathbb{C})$ is injective. -/
theorem arithDiagEmbed_injective (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Function.Injective (arithDiagEmbed K n) := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
  intro γ₁ γ₂ h
  have hv₀ : arithPlaceHom K v₀ n γ₁ = arithPlaceHom K v₀ n γ₂ :=
    congrFun h v₀
  exact arithPlaceHom_injective K v₀ n hv₀

/-- Explicit upper-triangular unipotent shear $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$
in $\mathrm{SL}_2(\mathcal{O}_K)$, providing an unconditional non-identity arithmetic element
for every field $K$. -/
@[expose]
def arithShearTwo (K : Type*) [Field K] :
    Matrix.SpecialLinearGroup (Fin 2) (NumberField.RingOfIntegers K) :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], by
    rw [Matrix.det_fin_two_of]
    ring⟩

/-- The unipotent shear `arithShearTwo K` is strictly non-trivial in
$\mathrm{SL}_2(\mathcal{O}_K)$ for every field $K$. -/
theorem arithShearTwo_ne_one (K : Type*) [Field K] :
    arithShearTwo K ≠ 1 := by
  intro h
  have h01 : (arithShearTwo K).1 0 1 =
      (1 : Matrix.SpecialLinearGroup (Fin 2) (NumberField.RingOfIntegers K)).1 0 1 :=
    congrFun (congrFun (congrArg Subtype.val h) 0) 1
  simp [arithShearTwo] at h01

/-- For every number field $K$, the image of `arithShearTwo K` under `arithDiagEmbed K 2`
is a non-identity element of $\prod_{v \mid \infty} \mathrm{SL}_2(\mathbb{C})$. -/
theorem arithDiagEmbed_shearTwo_ne_one (K : Type*) [Field K] [NumberField K] :
    arithDiagEmbed K 2 (arithShearTwo K) ≠ 1 := by
  intro h
  apply arithShearTwo_ne_one K
  apply arithDiagEmbed_injective K 2
  rw [h, map_one]

/-! ### 2. Real-Place Reality and Factorization through $\mathrm{SL}_n(\mathbb{R})$ -/

/-- Canonical real ring homomorphism $\mathcal{O}_K \to \mathbb{R}$ associated to a real
infinite place `hv : v.IsReal`. -/
@[expose]
noncomputable def archRealPlaceRingHom {K : Type*} [Field K]
    {v : NumberField.InfinitePlace K} (hv : v.IsReal) :
    NumberField.RingOfIntegers K →+* ℝ :=
  (NumberField.InfinitePlace.embedding_of_isReal hv).comp
    (algebraMap (NumberField.RingOfIntegers K) K)

/-- Pointwise evaluation of `archRealPlaceRingHom hv`. -/
@[simp]
theorem archRealPlaceRingHom_apply {K : Type*} [Field K]
    {v : NumberField.InfinitePlace K} (hv : v.IsReal)
    (x : NumberField.RingOfIntegers K) :
    archRealPlaceRingHom hv x =
      NumberField.InfinitePlace.embedding_of_isReal hv
        (algebraMap (NumberField.RingOfIntegers K) K x) :=
  rfl

/-- Coercing `archRealPlaceRingHom hv x` from $\mathbb{R}$ to $\mathbb{C}$ recovers the
complex place embedding `archPlaceRingHom K v x`. -/
theorem archRealPlaceRingHom_coe_complex {K : Type*} [Field K]
    {v : NumberField.InfinitePlace K} (hv : v.IsReal)
    (x : NumberField.RingOfIntegers K) :
    (archRealPlaceRingHom hv x : ℂ) = archPlaceRingHom K v x := by
  rw [archRealPlaceRingHom_apply, archPlaceRingHom_apply]
  exact NumberField.InfinitePlace.embedding_of_isReal_apply hv
    (algebraMap (NumberField.RingOfIntegers K) K x)

/-- Every real infinite place induces an injective ring homomorphism
$\mathcal{O}_K \hookrightarrow \mathbb{R}$. -/
theorem archRealPlaceRingHom_injective {K : Type*} [Field K]
    {v : NumberField.InfinitePlace K} (hv : v.IsReal) :
    Function.Injective (archRealPlaceRingHom hv) :=
  (NumberField.InfinitePlace.embedding_of_isReal hv).injective.comp
    NumberField.RingOfIntegers.coe_injective

/-- Canonical real-place group homomorphism
$\mathrm{SL}_n(\mathcal{O}_K) \to \mathrm{SL}_n(\mathbb{R})$ induced by a real infinite place
`hv : v.IsReal`. -/
@[expose]
noncomputable def arithRealPlaceHom {K : Type*} [Field K]
    {v : NumberField.InfinitePlace K} (hv : v.IsReal) (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers K) →*
      Matrix.SpecialLinearGroup (Fin n) ℝ :=
  Matrix.SpecialLinearGroup.map (archRealPlaceRingHom hv)

/-- Entrywise evaluation of `arithRealPlaceHom hv n γ`. -/
@[simp]
theorem arithRealPlaceHom_apply {K : Type*} [Field K]
    {v : NumberField.InfinitePlace K} (hv : v.IsReal) (n : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers K)) :
    arithRealPlaceHom hv n γ =
      Matrix.SpecialLinearGroup.map (archRealPlaceRingHom hv) γ :=
  rfl

/-- For every real infinite place `hv : v.IsReal` and every $n \in \mathbb{N}$, the homomorphism
$\mathrm{SL}_n(\mathcal{O}_K) \to \mathrm{SL}_n(\mathbb{R})$ is injective. -/
theorem arithRealPlaceHom_injective {K : Type*} [Field K]
    {v : NumberField.InfinitePlace K} (hv : v.IsReal) (n : ℕ) :
    Function.Injective (arithRealPlaceHom hv n) := by
  intro γ₁ γ₂ h
  refine Matrix.SpecialLinearGroup.ext γ₁ γ₂ (fun i j => ?_)
  have hij : (arithRealPlaceHom hv n γ₁ : Matrix (Fin n) (Fin n) ℝ) i j =
      (arithRealPlaceHom hv n γ₂ : Matrix (Fin n) (Fin n) ℝ) i j := by
    rw [h]
  simp only [arithRealPlaceHom, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply] at hij
  exact archRealPlaceRingHom_injective hv hij

/-- **Real-Place Entry Reality**: at any real infinite place `hv : v.IsReal`, every matrix
entry of the $v$-component `arithDiagEmbed K n γ v` has vanishing imaginary part. -/
theorem arithDiagEmbed_im_eq_zero_of_isReal {K : Type*} [Field K]
    {v : NumberField.InfinitePlace K} (hv : v.IsReal) (n : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers K))
    (i j : Fin n) :
    (arithDiagEmbed K n γ v i j).im = 0 := by
  rw [arithDiagEmbed_entry]
  rw [← NumberField.InfinitePlace.embedding_of_isReal_apply hv]
  exact Complex.ofReal_im _

/-- At any real infinite place `hv : v.IsReal`, every matrix entry of `arithDiagEmbed K n γ v`
is fixed by complex conjugation. -/
theorem arithDiagEmbed_conj_eq_of_isReal {K : Type*} [Field K]
    {v : NumberField.InfinitePlace K} (hv : v.IsReal) (n : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers K))
    (i j : Fin n) :
    star (arithDiagEmbed K n γ v i j) = arithDiagEmbed K n γ v i j := by
  rw [RCLike.star_def, Complex.conj_eq_iff_im]
  exact arithDiagEmbed_im_eq_zero_of_isReal hv n γ i j

/-- **Canonical Real-Place Factorization**: whenever `hv : v.IsReal`, the $v$-component of
`arithDiagEmbed K n γ` factors through `arithRealPlaceHom hv n : SL_n(𝓞 K) →* SL_n(ℝ)` followed
by scalar extension $\mathrm{SL}_n(\mathbb{R}) \to \mathrm{SL}_n(\mathbb{C})$. -/
theorem arithDiagEmbed_eq_map_ofReal_of_isReal {K : Type*} [Field K]
    {v : NumberField.InfinitePlace K} (hv : v.IsReal) (n : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers K)) :
    arithDiagEmbed K n γ v =
      Matrix.SpecialLinearGroup.map Complex.ofRealHom (arithRealPlaceHom hv n γ) := by
  apply Subtype.ext
  ext i j
  simp only [arithDiagEmbed_apply, arithRealPlaceHom_apply,
    Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    RingHom.coe_comp, Function.comp_apply, Complex.ofRealHom_eq_coe,
    archRealPlaceRingHom_coe_complex, archPlaceRingHom_apply]

/-- Homomorphism-level formulation of real-place factorization: evaluating `arithDiagEmbed K n`
at a real place `hv : v.IsReal` equals `(map Complex.ofRealHom).comp (arithRealPlaceHom hv n)`. -/
theorem arithDiagEmbed_comp_eval_of_isReal {K : Type*} [Field K]
    {v : NumberField.InfinitePlace K} (hv : v.IsReal) (n : ℕ) :
    (Pi.evalMonoidHom
      (fun _ : NumberField.InfinitePlace K => Matrix.SpecialLinearGroup (Fin n) ℂ) v).comp
        (arithDiagEmbed K n) =
      (Matrix.SpecialLinearGroup.map Complex.ofRealHom).comp (arithRealPlaceHom hv n) := by
  refine MonoidHom.ext (fun γ => ?_)
  simp only [MonoidHom.coe_comp, Function.comp_apply, Pi.evalMonoidHom_apply]
  exact arithDiagEmbed_eq_map_ofReal_of_isReal hv n γ

/-! ### 3. Active Archimedean Places and Multi-Place Borel Generator Spaces $B_K^{(m)}$ -/

/-- Subtype of infinite places of a field $K$ carrying a primitive Borel
generator at weight $m \in \mathbb{N}$ (corresponding to degree $2 m - 1$ for $m \ge 2$):
for odd $m \ge 3$ all infinite places are active, whereas for even $m \ge 2$ precisely the
complex infinite places are active. -/
@[expose]
def BorelActivePlace (K : Type*) [Field K] (m : ℕ) : Type _ :=
  {v : NumberField.InfinitePlace K // 2 ≤ m ∧ (Odd m ∨ v.IsComplex)}

/-- Classical `Fintype` instance on the active Archimedean places `BorelActivePlace K m`. -/
noncomputable scoped instance instFintypeBorelActivePlace (K : Type*) [Field K]
    [NumberField K] (m : ℕ) : Fintype (BorelActivePlace K m) :=
  @Subtype.fintype (NumberField.InfinitePlace K)
    (fun v => 2 ≤ m ∧ (Odd m ∨ v.IsComplex))
    (Classical.decPred _)
    inferInstance

/-- Below weight $2$ ($m = 0$ or $m = 1$), no Archimedean Borel higher-$K$-theory generator
is active. -/
theorem borelActivePlaceIsEmptyOfLtTwo (K : Type*) [Field K]
    {m : ℕ} (hm : m < 2) :
    IsEmpty (BorelActivePlace K m) := by
  refine ⟨fun u => ?_⟩
  have hge : 2 ≤ m := u.2.1
  omega

/-- At odd weights $m \ge 3$ (degrees $2 m - 1 \equiv 1 \pmod{4}$), every infinite place
of $K$ is active, giving a canonical bijection with `NumberField.InfinitePlace K`. -/
@[expose]
def borelActivePlaceEquivOfOdd (K : Type*) [Field K]
    {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    BorelActivePlace K m ≃ NumberField.InfinitePlace K where
  toFun u := u.1
  invFun v := ⟨v, ⟨hm, Or.inl hodd⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- At even weights $m \ge 2$ (degrees $2 m - 1 \equiv 3 \pmod{4}$), the active places are
in canonical bijection with the complex infinite places `{v : InfinitePlace K // v.IsComplex}`. -/
@[expose]
def borelActivePlaceEquivOfEven (K : Type*) [Field K]
    {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    BorelActivePlace K m ≃ {v : NumberField.InfinitePlace K // v.IsComplex} where
  toFun u := ⟨u.1, u.2.2.resolve_left (Nat.not_odd_iff_even.mpr heven)⟩
  invFun v := ⟨v.1, ⟨hm, Or.inr v.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- For every number field $K$, `BorelActivePlace K 3` is unconditionally nonempty. -/
theorem borelActivePlace_three_nonempty (K : Type*) [Field K] [NumberField K] :
    Nonempty (BorelActivePlace K 3) := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
  exact ⟨⟨v₀, ⟨by decide, Or.inl ⟨1, by ring⟩⟩⟩⟩

/-- Cardinality of `BorelActivePlace K m` when $m < 2$. -/
theorem borelActivePlace_card_of_lt_two (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : m < 2) :
    Fintype.card (BorelActivePlace K m) = 0 := by
  have hEmpty : IsEmpty (BorelActivePlace K m) :=
    borelActivePlaceIsEmptyOfLtTwo K hm
  exact Fintype.card_eq_zero

/-- Cardinality of `BorelActivePlace K m` at odd weight $m \ge 3$: equals $r_1 + r_2$. -/
theorem borelActivePlace_card_of_odd (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    Fintype.card (BorelActivePlace K m) =
      NumberField.InfinitePlace.nrRealPlaces K +
        NumberField.InfinitePlace.nrComplexPlaces K := by
  rw [Fintype.card_congr (borelActivePlaceEquivOfOdd K hm hodd)]
  exact NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K

/-- Cardinality of `BorelActivePlace K m` at even weight $m \ge 2$: equals $r_2$. -/
theorem borelActivePlace_card_of_even (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    Fintype.card (BorelActivePlace K m) =
      NumberField.InfinitePlace.nrComplexPlaces K := by
  classical
  exact Fintype.card_congr (borelActivePlaceEquivOfEven K hm heven)

/-- Concrete finite-dimensional real vector space $B_K^{(m)}$ of Archimedean Borel generators
of a field $K$ at weight $m \in \mathbb{N}$ (odd degree $2 m - 1$). -/
@[expose]
def BorelPlaceSpace (K : Type*) [Field K] (m : ℕ) : Type _ :=
  BorelActivePlace K m → ℝ

/-- Scoped additive group structure on `BorelPlaceSpace K m`. -/
scoped instance instAddCommGroupBorelPlaceSpace (K : Type*) [Field K] (m : ℕ) :
    AddCommGroup (BorelPlaceSpace K m) :=
  inferInstanceAs (AddCommGroup (BorelActivePlace K m → ℝ))

/-- Scoped real vector space structure on `BorelPlaceSpace K m`. -/
scoped instance instModuleBorelPlaceSpace (K : Type*) [Field K] (m : ℕ) :
    Module ℝ (BorelPlaceSpace K m) :=
  inferInstanceAs (Module ℝ (BorelActivePlace K m → ℝ))

/-- Scoped free `ℝ`-module structure on `BorelPlaceSpace K m`. -/
scoped instance instModuleFreeBorelPlaceSpace (K : Type*) [Field K] (m : ℕ) :
    Module.Free ℝ (BorelPlaceSpace K m) :=
  inferInstanceAs (Module.Free ℝ (BorelActivePlace K m → ℝ))

/-- Scoped finite-dimensionality of `BorelPlaceSpace K m` over `ℝ`. -/
noncomputable scoped instance instFiniteDimensionalBorelPlaceSpace (K : Type*) [Field K]
    [NumberField K] (m : ℕ) : FiniteDimensional ℝ (BorelPlaceSpace K m) :=
  inferInstanceAs (FiniteDimensional ℝ (BorelActivePlace K m → ℝ))

/-- Canonical $\mathbb{R}$-linear identification of `BorelPlaceSpace K m` with the function
space `BorelActivePlace K m → ℝ`. -/
@[expose]
def borelPlaceSpaceFunEquiv (K : Type*) [Field K] (m : ℕ) :
    BorelPlaceSpace K m ≃ₗ[ℝ] (BorelActivePlace K m → ℝ) :=
  LinearEquiv.refl ℝ (BorelActivePlace K m → ℝ)

/-- Primitive Borel basis generator in $B_K^{(m)}$ attached to a real infinite place
`v : {w : NumberField.InfinitePlace K // w.IsReal}` at an odd weight $m \ge 3$
(cohomology degree $2 m - 1 \equiv 1 \pmod{4}$). -/
@[expose]
noncomputable def realPlaceGen {K : Type*} [Field K]
    (v : {w : NumberField.InfinitePlace K // w.IsReal})
    {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) : BorelPlaceSpace K m :=
  fun u =>
    @ite ℝ (u = ⟨v.1, ⟨hm, Or.inl hodd⟩⟩)
      (Classical.propDecidable (u = ⟨v.1, ⟨hm, Or.inl hodd⟩⟩)) 1 0

/-- Evaluating `realPlaceGen` at its own active real place yields $1$. -/
@[simp]
theorem realPlaceGen_self {K : Type*} [Field K]
    (v : {w : NumberField.InfinitePlace K // w.IsReal})
    {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    realPlaceGen v hm hodd ⟨v.1, ⟨hm, Or.inl hodd⟩⟩ = 1 :=
  ite_eq_left rfl

/-- Every real-place Borel generator `realPlaceGen v hm hodd` is nonzero in $B_K^{(m)}$. -/
theorem realPlaceGen_ne_zero {K : Type*} [Field K]
    (v : {w : NumberField.InfinitePlace K // w.IsReal})
    {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    realPlaceGen v hm hodd ≠ 0 := by
  intro hzero
  have heval : realPlaceGen v hm hodd ⟨v.1, ⟨hm, Or.inl hodd⟩⟩ = 0 := by
    rw [hzero]
    rfl
  rw [realPlaceGen_self v hm hodd] at heval
  exact one_ne_zero heval

/-- Primitive Borel basis generator in $B_K^{(m)}$ attached to a complex infinite place
`v : {w : NumberField.InfinitePlace K // w.IsComplex}` at any weight $m \ge 2$
(every odd cohomology degree $2 m - 1 \ge 3$). -/
@[expose]
noncomputable def complexPlaceGen {K : Type*} [Field K]
    (v : {w : NumberField.InfinitePlace K // w.IsComplex})
    {m : ℕ} (hm : 2 ≤ m) : BorelPlaceSpace K m :=
  fun u =>
    @ite ℝ (u = ⟨v.1, ⟨hm, Or.inr v.2⟩⟩)
      (Classical.propDecidable (u = ⟨v.1, ⟨hm, Or.inr v.2⟩⟩)) 1 0

/-- Evaluating `complexPlaceGen` at its own active complex place yields $1$. -/
@[simp]
theorem complexPlaceGen_self {K : Type*} [Field K]
    (v : {w : NumberField.InfinitePlace K // w.IsComplex})
    {m : ℕ} (hm : 2 ≤ m) :
    complexPlaceGen v hm ⟨v.1, ⟨hm, Or.inr v.2⟩⟩ = 1 :=
  ite_eq_left rfl

/-- Every complex-place Borel generator `complexPlaceGen v hm` is nonzero in $B_K^{(m)}$. -/
theorem complexPlaceGen_ne_zero {K : Type*} [Field K]
    (v : {w : NumberField.InfinitePlace K // w.IsComplex})
    {m : ℕ} (hm : 2 ≤ m) :
    complexPlaceGen v hm ≠ 0 := by
  intro hzero
  have heval : complexPlaceGen v hm ⟨v.1, ⟨hm, Or.inr v.2⟩⟩ = 0 := by
    rw [hzero]
    rfl
  rw [complexPlaceGen_self v hm] at heval
  exact one_ne_zero heval

/-- Real-place and complex-place Borel generators at odd weight $m \ge 3$ have disjoint
support: a real-place generator vanishes identically on every complex infinite place. -/
theorem realPlaceGen_apply_complex_eq_zero {K : Type*} [Field K]
    (v : {u : NumberField.InfinitePlace K // u.IsReal})
    (w : {u : NumberField.InfinitePlace K // u.IsComplex})
    {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    realPlaceGen v hm hodd ⟨w.1, ⟨hm, Or.inr w.2⟩⟩ = 0 := by
  have hne : (⟨w.1, ⟨hm, Or.inr w.2⟩⟩ : BorelActivePlace K m) ≠
      ⟨v.1, ⟨hm, Or.inl hodd⟩⟩ := by
    intro heq
    exact NumberField.InfinitePlace.ne_of_isReal_isComplex v.2 w.2
      (congrArg Subtype.val heq).symm
  exact ite_eq_right hne

/-! ### 4. Exact Borel Odd-$K$-Theory Ranks and Consecutive-Weight Identity -/

/-- Integer rank `borelOddRank K m` of the higher odd algebraic $K$-group
$K_{2m-1}(\mathcal{O}_K)$ for $m \ge 2$, defined as the real vector-space dimension of
`BorelPlaceSpace K m`. -/
@[expose]
noncomputable def borelOddRank (K : Type*) [Field K] (m : ℕ) : ℕ :=
  Module.finrank ℝ (BorelPlaceSpace K m)

/-- Unfolding of `borelOddRank K m` as `Module.finrank ℝ (BorelPlaceSpace K m)`. -/
@[simp]
theorem borelOddRank_eq_finrank (K : Type*) [Field K] (m : ℕ) :
    borelOddRank K m = Module.finrank ℝ (BorelPlaceSpace K m) :=
  rfl

/-- **Borel Generator Dimension Below Weight $2$**: when $m < 2$,
$\dim_{\mathbb{R}} B_K^{(m)} = 0$. -/
theorem borelPlaceSpace_finrank_of_lt_two (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : m < 2) :
    Module.finrank ℝ (BorelPlaceSpace K m) = 0 := by
  rw [(borelPlaceSpaceFunEquiv K m).finrank_eq]
  rw [Module.finrank_fintype_fun_eq_card]
  exact borelActivePlace_card_of_lt_two K hm

/-- At weight $m = 0$, `BorelPlaceSpace K 0` has dimension $0$. -/
@[simp]
theorem borelPlaceSpace_finrank_zero (K : Type*) [Field K] [NumberField K] :
    Module.finrank ℝ (BorelPlaceSpace K 0) = 0 :=
  borelPlaceSpace_finrank_of_lt_two K (by decide)

/-- At weight $m = 1$, `BorelPlaceSpace K 1` has dimension $0$. -/
@[simp]
theorem borelPlaceSpace_finrank_one (K : Type*) [Field K] [NumberField K] :
    Module.finrank ℝ (BorelPlaceSpace K 1) = 0 :=
  borelPlaceSpace_finrank_of_lt_two K (by decide)

/-- **Borel Odd-Weight Rank Theorem** ($2 m - 1 \equiv 1 \pmod{4}$: $K_5, K_9, K_{13}, \dots$):
for every number field $K$ and every odd $m \ge 3$,
$\dim_{\mathbb{R}} B_K^{(m)} = r_1 + r_2$. -/
theorem borelPlaceSpace_finrank_of_odd (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    Module.finrank ℝ (BorelPlaceSpace K m) =
      NumberField.InfinitePlace.nrRealPlaces K +
        NumberField.InfinitePlace.nrComplexPlaces K := by
  rw [(borelPlaceSpaceFunEquiv K m).finrank_eq]
  rw [Module.finrank_fintype_fun_eq_card]
  exact borelActivePlace_card_of_odd K hm hodd

/-- Equivalent formulation at odd weight $m \ge 3$: $\dim_{\mathbb{R}} B_K^{(m)}$ equals
the total number of infinite places `Fintype.card (NumberField.InfinitePlace K)`. -/
theorem borelPlaceSpace_finrank_of_odd_eq_card (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    Module.finrank ℝ (BorelPlaceSpace K m) =
      Fintype.card (NumberField.InfinitePlace K) := by
  rw [borelPlaceSpace_finrank_of_odd K hm hodd]
  exact (NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K).symm

/-- For every number field $K$ and every odd weight $m \ge 3$, the Borel generator space
$B_K^{(m)}$ has strictly positive dimension ($\mathrm{rk}\,K_{4k+1}(\mathcal{O}_K) \ge 1$). -/
theorem borelPlaceSpace_finrank_pos_of_odd (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    0 < Module.finrank ℝ (BorelPlaceSpace K m) := by
  rw [borelPlaceSpace_finrank_of_odd_eq_card K hm hodd]
  exact Fintype.card_pos

/-- **Borel Even-Weight Rank Theorem** ($2 m - 1 \equiv 3 \pmod{4}$: $K_3, K_7, K_{11}, \dots$):
for every number field $K$ and every even $m \ge 2$,
$\dim_{\mathbb{R}} B_K^{(m)} = r_2$. -/
theorem borelPlaceSpace_finrank_of_even (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    Module.finrank ℝ (BorelPlaceSpace K m) =
      NumberField.InfinitePlace.nrComplexPlaces K := by
  rw [(borelPlaceSpaceFunEquiv K m).finrank_eq]
  rw [Module.finrank_fintype_fun_eq_card]
  exact borelActivePlace_card_of_even K hm heven

/-- **Unified Borel Dimension Formula**: complete closed-form evaluation of
`Module.finrank ℝ (BorelPlaceSpace K m)` across all weights $m \in \mathbb{N}$ for an
arbitrary algebraic number field $K$. -/
theorem borelPlaceSpace_finrank (K : Type*) [Field K] [NumberField K] (m : ℕ) :
    Module.finrank ℝ (BorelPlaceSpace K m) =
      if m < 2 then 0
      else if Even m then NumberField.InfinitePlace.nrComplexPlaces K
      else
        NumberField.InfinitePlace.nrRealPlaces K +
          NumberField.InfinitePlace.nrComplexPlaces K := by
  split_ifs with hlt heven
  · exact borelPlaceSpace_finrank_of_lt_two K hlt
  · exact borelPlaceSpace_finrank_of_even K (Nat.le_of_not_lt hlt) heven
  · exact borelPlaceSpace_finrank_of_odd K (Nat.le_of_not_lt hlt)
      (Nat.not_even_iff_odd.mp heven)

/-- **Four-Periodicity in Cohomological Degree** (weight periodicity $m \mapsto m + 2$):
for every number field $K$ and every $m \ge 2$, shifting weight by $2$ (cohomological
degree by $4$) preserves $\dim_{\mathbb{R}} B_K^{(m)}$. -/
theorem borelPlaceSpace_finrank_add_two (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank ℝ (BorelPlaceSpace K (m + 2)) =
      Module.finrank ℝ (BorelPlaceSpace K m) := by
  have hm2 : 2 ≤ m + 2 := by omega
  rcases Nat.even_or_odd m with heven | hodd
  · have heven2 : Even (m + 2) := heven.add even_two
    rw [borelPlaceSpace_finrank_of_even K hm2 heven2]
    rw [borelPlaceSpace_finrank_of_even K hm heven]
  · have hodd2 : Odd (m + 2) := hodd.add_even even_two
    rw [borelPlaceSpace_finrank_of_odd K hm2 hodd2]
    rw [borelPlaceSpace_finrank_of_odd K hm hodd]

/-- **Borel's Fundamental Consecutive-Weight Field-Degree Identity**: for every algebraic
number field $K$ and every integer weight $m \ge 2$,
$\dim_{\mathbb{R}} B_K^{(m)} + \dim_{\mathbb{R}} B_K^{(m + 1)} = [K : \mathbb{Q}]$. -/
theorem borelPlaceSpace_finrank_add_succ (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank ℝ (BorelPlaceSpace K m) +
        Module.finrank ℝ (BorelPlaceSpace K (m + 1)) =
      Module.finrank ℚ K := by
  have hm1 : 2 ≤ m + 1 := by omega
  have hdeg : NumberField.InfinitePlace.nrRealPlaces K +
      2 * NumberField.InfinitePlace.nrComplexPlaces K = Module.finrank ℚ K :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rcases Nat.even_or_odd m with heven | hodd
  · have hodd1 : Odd (m + 1) := heven.add_one
    rw [borelPlaceSpace_finrank_of_even K hm heven]
    rw [borelPlaceSpace_finrank_of_odd K hm1 hodd1]
    omega
  · have heven1 : Even (m + 1) := hodd.add_one
    rw [borelPlaceSpace_finrank_of_odd K hm hodd]
    rw [borelPlaceSpace_finrank_of_even K hm1 heven1]
    omega

/-- Integral-lattice reformulation of Borel's consecutive-weight identity: for every $m \ge 2$,
$\dim_{\mathbb{R}} B_K^{(m)} + \dim_{\mathbb{R}} B_K^{(m + 1)} =
\mathrm{rk}_{\mathbb{Z}}\,\mathcal{O}_K$. -/
theorem borelPlaceSpace_finrank_add_succ_ringOfIntegers (K : Type*) [Field K]
    [NumberField K] {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank ℝ (BorelPlaceSpace K m) +
        Module.finrank ℝ (BorelPlaceSpace K (m + 1)) =
      Module.finrank ℤ (NumberField.RingOfIntegers K) := by
  rw [borelPlaceSpace_finrank_add_succ K hm]
  exact (NumberField.RingOfIntegers.rank K).symm

/-- For a totally real number field $K$, `BorelPlaceSpace K m` vanishes at every even weight
$m \ge 2$ ($K_{4k-1}(\mathcal{O}_K) \otimes \mathbb{R} = 0$). -/
theorem borelPlaceSpace_finrank_of_isTotallyReal_even (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    Module.finrank ℝ (BorelPlaceSpace K m) = 0 := by
  rw [borelPlaceSpace_finrank_of_even K hm heven]
  exact NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K

/-- For a totally real number field $K$, `BorelPlaceSpace K m` has dimension $[K : \mathbb{Q}]$
at every odd weight $m \ge 3$ ($\mathrm{rk}\,K_{4k+1}(\mathcal{O}_K) = [K : \mathbb{Q}]$). -/
theorem borelPlaceSpace_finrank_of_isTotallyReal_odd (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    Module.finrank ℝ (BorelPlaceSpace K m) = Module.finrank ℚ K := by
  rw [borelPlaceSpace_finrank_of_odd K hm hodd]
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K, add_zero]
  exact (NumberField.IsTotallyReal.finrank K).symm

/-- For a totally complex number field $K$, twice the Borel generator rank equals
$[K : \mathbb{Q}]$ at every weight $m \ge 2$, independent of parity. -/
theorem borelPlaceSpace_two_mul_finrank_of_isTotallyComplex (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyComplex K] {m : ℕ} (hm : 2 ≤ m) :
    2 * Module.finrank ℝ (BorelPlaceSpace K m) = Module.finrank ℚ K := by
  rcases Nat.even_or_odd m with heven | hodd
  · rw [borelPlaceSpace_finrank_of_even K hm heven]
    exact (NumberField.IsTotallyComplex.finrank K).symm
  · rw [borelPlaceSpace_finrank_of_odd K hm hodd]
    rw [NumberField.IsTotallyComplex.nrRealPlaces_eq_zero K, zero_add]
    exact (NumberField.IsTotallyComplex.finrank K).symm

/-! ### 5. Exterior Algebra Models and Multi-Weight Truncated Cohomology -/

/-- Helper theorem computing the finite-dimensionality and exact dimension $2^{\dim V}$ of the
exterior algebra $\bigwedge_{\mathbb{R}} V$ of any finite-dimensional real vector space $V$. -/
private theorem finrank_exteriorAlgebra_real (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (ExteriorAlgebra ℝ V) ∧
      Module.finrank ℝ (ExteriorAlgebra ℝ V) = 2 ^ Module.finrank ℝ V := by
  let b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := Module.finBasis ℝ V
  let B : Module.Basis (Finset (Fin (Module.finrank ℝ V))) ℝ (ExteriorAlgebra ℝ V) :=
    b.ExteriorAlgebra
  refine ⟨Module.Finite.of_basis B, ?_⟩
  rw [Module.finrank_eq_card_basis B]
  rw [Fintype.card_finset, Fintype.card_fin]

/-- The exterior algebra `ExteriorAlgebra ℝ (BorelPlaceSpace K m)` is finite-dimensional
over $\mathbb{R}$ for every number field $K$ and weight $m$. -/
theorem borelPlaceExterior_finiteDimensional (K : Type*) [Field K] [NumberField K]
    (m : ℕ) :
    FiniteDimensional ℝ (ExteriorAlgebra ℝ (BorelPlaceSpace K m)) :=
  (finrank_exteriorAlgebra_real (BorelPlaceSpace K m)).1

/-- Exact real vector-space dimension of the single-weight exterior algebra
$\bigwedge_{\mathbb{R}} B_K^{(m)}$: equals $2^{\dim_{\mathbb{R}} B_K^{(m)}}$. -/
theorem borelPlaceExterior_finrank (K : Type*) [Field K] [NumberField K] (m : ℕ) :
    Module.finrank ℝ (ExteriorAlgebra ℝ (BorelPlaceSpace K m)) =
      2 ^ Module.finrank ℝ (BorelPlaceSpace K m) :=
  (finrank_exteriorAlgebra_real (BorelPlaceSpace K m)).2

/-- Exact dimension of the $k$-th exterior power $\bigwedge_{\mathbb{R}}^k B_K^{(m)}$:
equals $\binom{\dim_{\mathbb{R}} B_K^{(m)}}{k}$. -/
theorem borelPlaceExteriorPower_finrank (K : Type*) [Field K] [NumberField K]
    (m k : ℕ) :
    Module.finrank ℝ (⋀[ℝ]^k (BorelPlaceSpace K m)) =
      (Module.finrank ℝ (BorelPlaceSpace K m)).choose k :=
  exteriorPower.finrank_eq ℝ (BorelPlaceSpace K m) k

/-- Product of the exterior-algebra dimensions at two consecutive weights $m, m + 1$
($m \ge 2$) equals $2^{[K : \mathbb{Q}]}$. -/
theorem borelPlaceExterior_finrank_mul_succ (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank ℝ (ExteriorAlgebra ℝ (BorelPlaceSpace K m)) *
        Module.finrank ℝ (ExteriorAlgebra ℝ (BorelPlaceSpace K (m + 1))) =
      2 ^ Module.finrank ℚ K := by
  rw [borelPlaceExterior_finrank K m, borelPlaceExterior_finrank K (m + 1)]
  rw [← pow_add, borelPlaceSpace_finrank_add_succ K hm]

/-- Finite-weight truncated Borel generator vector space up to weight cutoff $M \in \mathbb{N}$,
assembling the multi-weight spaces $B_K^{(m)}$ across all $m \in \{0, \dots, M - 1\}$. -/
@[expose]
def BorelTruncatedSpace (K : Type*) [Field K] (M : ℕ) : Type _ :=
  ∀ m : Fin M, BorelPlaceSpace K m.val

/-- Scoped additive group structure on `BorelTruncatedSpace K M`. -/
scoped instance instAddCommGroupBorelTruncatedSpace (K : Type*) [Field K]
    (M : ℕ) : AddCommGroup (BorelTruncatedSpace K M) :=
  inferInstanceAs (AddCommGroup (∀ m : Fin M, BorelPlaceSpace K m.val))

/-- Scoped real vector space structure on `BorelTruncatedSpace K M`. -/
scoped instance instModuleBorelTruncatedSpace (K : Type*) [Field K] (M : ℕ) :
    Module ℝ (BorelTruncatedSpace K M) :=
  inferInstanceAs (Module ℝ (∀ m : Fin M, BorelPlaceSpace K m.val))

/-- Scoped free `ℝ`-module structure on `BorelTruncatedSpace K M`. -/
scoped instance instModuleFreeBorelTruncatedSpace (K : Type*) [Field K] (M : ℕ) :
    Module.Free ℝ (BorelTruncatedSpace K M) :=
  inferInstanceAs (Module.Free ℝ (∀ m : Fin M, BorelPlaceSpace K m.val))

/-- Scoped finite-dimensionality of `BorelTruncatedSpace K M` over `ℝ`. -/
noncomputable scoped instance instFiniteDimensionalBorelTruncatedSpace (K : Type*) [Field K]
    [NumberField K] (M : ℕ) : FiniteDimensional ℝ (BorelTruncatedSpace K M) :=
  inferInstanceAs (FiniteDimensional ℝ (∀ m : Fin M, BorelPlaceSpace K m.val))

/-- Canonical $\mathbb{R}$-linear isomorphism between the graded direct sum
$\bigoplus_{m : \mathrm{Fin}\,M} B_K^{(m)}$ and `BorelTruncatedSpace K M`. -/
@[expose]
noncomputable def borelTruncatedDirectSumEquiv (K : Type*) [Field K]
    (M : ℕ) :
    (⨁ m : Fin M, BorelPlaceSpace K m.val) ≃ₗ[ℝ] BorelTruncatedSpace K M :=
  DirectSum.linearEquivFunOnFintype ℝ (Fin M) (fun m : Fin M => BorelPlaceSpace K m.val)

/-- Canonical $\mathbb{R}$-linear isomorphism identifying `BorelTruncatedSpace K M` with
real-valued functions on the disjoint union of active Archimedean places below weight $M$. -/
@[expose]
def borelTruncatedSigmaFunEquiv (K : Type*) [Field K] (M : ℕ) :
    BorelTruncatedSpace K M ≃ₗ[ℝ]
      ((Σ m : Fin M, BorelActivePlace K m.val) → ℝ) :=
  (LinearEquiv.piCurry ℝ (fun m : Fin M => fun _ : BorelActivePlace K m.val => ℝ)).symm

/-- Exact dimension of `BorelTruncatedSpace K M`: sum of the per-weight Borel dimensions
$\sum_{m < M} \dim_{\mathbb{R}} B_K^{(m)}$. -/
theorem borelTruncatedSpace_finrank (K : Type*) [Field K] [NumberField K] (M : ℕ) :
    Module.finrank ℝ (BorelTruncatedSpace K M) =
      ∑ m : Fin M, Module.finrank ℝ (BorelPlaceSpace K m.val) := by
  let e : BorelTruncatedSpace K M ≃ₗ[ℝ] (∀ m : Fin M, BorelPlaceSpace K m.val) :=
    LinearEquiv.refl ℝ _
  rw [e.finrank_eq]
  exact Module.finrank_pi_fintype ℝ

/-- Dimension comparison along `borelTruncatedDirectSumEquiv`. -/
theorem borelTruncatedDirectSum_finrank (K : Type*) [Field K] [NumberField K] (M : ℕ) :
    Module.finrank ℝ (⨁ m : Fin M, BorelPlaceSpace K m.val) =
      ∑ m : Fin M, Module.finrank ℝ (BorelPlaceSpace K m.val) := by
  rw [(borelTruncatedDirectSumEquiv K M).finrank_eq]
  exact borelTruncatedSpace_finrank K M

/-- Dimension comparison along `borelTruncatedSigmaFunEquiv`. -/
theorem borelTruncatedSigmaFun_finrank (K : Type*) [Field K] [NumberField K] (M : ℕ) :
    Module.finrank ℝ ((Σ m : Fin M, BorelActivePlace K m.val) → ℝ) =
      ∑ m : Fin M, Module.finrank ℝ (BorelPlaceSpace K m.val) := by
  rw [← (borelTruncatedSigmaFunEquiv K M).finrank_eq]
  exact borelTruncatedSpace_finrank K M

/-- At cutoff $M = 0$, `BorelTruncatedSpace K 0` is zero-dimensional. -/
@[simp]
theorem borelTruncatedSpace_finrank_zero (K : Type*) [Field K] [NumberField K] :
    Module.finrank ℝ (BorelTruncatedSpace K 0) = 0 := by
  rw [borelTruncatedSpace_finrank]
  simp

/-- Stepping the cutoff from $M$ to $M + 1$ adds `Module.finrank ℝ (BorelPlaceSpace K M)`. -/
theorem borelTruncatedSpace_finrank_succ (K : Type*) [Field K] [NumberField K] (M : ℕ) :
    Module.finrank ℝ (BorelTruncatedSpace K (M + 1)) =
      Module.finrank ℝ (BorelTruncatedSpace K M) +
        Module.finrank ℝ (BorelPlaceSpace K M) := by
  rw [borelTruncatedSpace_finrank, borelTruncatedSpace_finrank]
  exact Fin.sum_univ_castSucc (fun m : Fin (M + 1) =>
    Module.finrank ℝ (BorelPlaceSpace K m.val))

/-- Across $k$ consecutive weight pairs $(2, 3), (4, 5), \dots, (2k, 2k + 1)$ (cutoff
$M = 2 + 2 k$), the total Borel generator dimension equals $k \cdot [K : \mathbb{Q}]$. -/
theorem borelTruncatedSpace_finrank_two_add_two_mul (K : Type*) [Field K] [NumberField K]
    (k : ℕ) :
    Module.finrank ℝ (BorelTruncatedSpace K (2 + 2 * k)) =
      k * Module.finrank ℚ K := by
  induction k with
  | zero =>
      simp only [Nat.mul_zero, zero_mul]
      rw [borelTruncatedSpace_finrank_succ, borelTruncatedSpace_finrank_succ]
      rw [borelTruncatedSpace_finrank_zero]
      rw [borelPlaceSpace_finrank_zero, borelPlaceSpace_finrank_one]
      rfl
  | succ k ih =>
      have hstep : 2 + 2 * (k + 1) = (2 + 2 * k) + 1 + 1 := by omega
      rw [hstep]
      rw [borelTruncatedSpace_finrank_succ, borelTruncatedSpace_finrank_succ]
      rw [ih, add_assoc]
      have hm : 2 ≤ 2 + 2 * k := by omega
      rw [borelPlaceSpace_finrank_add_succ K hm]
      ring

/-- Finite-dimensionality of the truncated Borel exterior algebra
$\bigwedge_{\mathbb{R}} (\mathrm{BorelTruncatedSpace}\,K\,M)$ modeling stable real cohomology
below weight cutoff $M$. -/
theorem borelTruncatedExterior_finiteDimensional (K : Type*) [Field K] [NumberField K]
    (M : ℕ) :
    FiniteDimensional ℝ (ExteriorAlgebra ℝ (BorelTruncatedSpace K M)) :=
  (finrank_exteriorAlgebra_real (BorelTruncatedSpace K M)).1

/-- **Exact Dimension of the Truncated Borel Exterior Algebra**: for every number field $K$
and weight cutoff $M \in \mathbb{N}$,
$\dim_{\mathbb{R}} \bigwedge_{\mathbb{R}} (\mathrm{BorelTruncatedSpace}\,K\,M) =
2^{\sum_{m < M} \dim_{\mathbb{R}} B_K^{(m)}}$. -/
theorem borelTruncatedExterior_finrank (K : Type*) [Field K] [NumberField K] (M : ℕ) :
    Module.finrank ℝ (ExteriorAlgebra ℝ (BorelTruncatedSpace K M)) =
      2 ^ (∑ m : Fin M, Module.finrank ℝ (BorelPlaceSpace K m.val)) := by
  rw [(finrank_exteriorAlgebra_real (BorelTruncatedSpace K M)).2]
  rw [borelTruncatedSpace_finrank]

/-- At paired cutoff $M = 2 + 2 k$, the truncated Borel exterior algebra has exact dimension
$2^{k \cdot [K : \mathbb{Q}]}$. -/
theorem borelTruncatedExterior_finrank_two_add_two_mul (K : Type*) [Field K]
    [NumberField K] (k : ℕ) :
    Module.finrank ℝ (ExteriorAlgebra ℝ (BorelTruncatedSpace K (2 + 2 * k))) =
      2 ^ (k * Module.finrank ℚ K) := by
  rw [(finrank_exteriorAlgebra_real (BorelTruncatedSpace K (2 + 2 * k))).2]
  rw [borelTruncatedSpace_finrank_two_add_two_mul]

/-! ### 6. Specialization to $K = \mathbb{Q}$ and Dirichlet Sharpness at Weight $m = 1$ -/

/-- Canonical group isomorphism $\mathrm{SL}_n(\mathcal{O}_{\mathbb{Q}}) \simeq
\mathrm{SL}_n(\mathbb{Z})$ induced by `Rat.ringOfIntegersEquiv : 𝓞 ℚ ≃+* ℤ`. -/
@[expose]
noncomputable def arithRatIntEquiv (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers ℚ) ≃*
      Matrix.SpecialLinearGroup (Fin n) ℤ where
  toFun := Matrix.SpecialLinearGroup.map Rat.ringOfIntegersEquiv.toRingHom
  invFun := Matrix.SpecialLinearGroup.map Rat.ringOfIntegersEquiv.symm.toRingHom
  left_inv γ := by
    ext i j
    simp [Matrix.SpecialLinearGroup.map_apply_coe]
  right_inv γ := by
    ext i j
    simp [Matrix.SpecialLinearGroup.map_apply_coe]
  map_mul' γ₁ γ₂ := map_mul _ γ₁ γ₂

/-- Evaluation of `arithRatIntEquiv n` via `Rat.ringOfIntegersEquiv`. -/
@[simp]
theorem arithRatIntEquiv_apply (n : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers ℚ)) :
    arithRatIntEquiv n γ =
      Matrix.SpecialLinearGroup.map Rat.ringOfIntegersEquiv.toRingHom γ :=
  rfl

/-- The rational field $\mathbb{Q}$ has a unique infinite place (`card = 1`). -/
theorem archPlace_card_rat : Fintype.card (NumberField.InfinitePlace ℚ) = 1 :=
  Fintype.card_unique

/-- The rational field $\mathbb{Q}$ has $r_1(\mathbb{Q}) = 1$. -/
@[scoped simp]
theorem archPlace_nrRealPlaces_rat : NumberField.InfinitePlace.nrRealPlaces ℚ = 1 :=
  NumberField.InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)

/-- The rational field $\mathbb{Q}$ has $r_2(\mathbb{Q}) = 0$. -/
theorem archPlace_nrComplexPlaces_rat : NumberField.InfinitePlace.nrComplexPlaces ℚ = 0 :=
  NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)

/-- For $K = \mathbb{Q}$ and even $m \ge 2$, $\dim_{\mathbb{R}} B_{\mathbb{Q}}^{(m)} = 0$
($K_{4k-1}(\mathbb{Z}) \otimes \mathbb{R} = 0$). -/
theorem borelPlaceSpace_rat_finrank_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    Module.finrank ℝ (BorelPlaceSpace ℚ m) = 0 := by
  rw [borelPlaceSpace_finrank_of_even ℚ hm heven, archPlace_nrComplexPlaces_rat]

/-- For $K = \mathbb{Q}$ and odd $m \ge 3$, $\dim_{\mathbb{R}} B_{\mathbb{Q}}^{(m)} = 1$
($\dim_{\mathbb{R}}(K_{4k+1}(\mathbb{Z}) \otimes \mathbb{R}) = 1$). -/
theorem borelPlaceSpace_rat_finrank_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    Module.finrank ℝ (BorelPlaceSpace ℚ m) = 1 := by
  rw [borelPlaceSpace_finrank_of_odd ℚ hm hodd]
  rw [archPlace_nrRealPlaces_rat, archPlace_nrComplexPlaces_rat]

/-- Weight $m = 2$ over $\mathbb{Q}$ ($K_3(\mathbb{Z}) \otimes \mathbb{R} = 0$). -/
@[simp]
theorem borelPlaceSpace_rat_two_finrank : Module.finrank ℝ (BorelPlaceSpace ℚ 2) = 0 :=
  borelPlaceSpace_rat_finrank_of_even (by decide) even_two

/-- Weight $m = 3$ over $\mathbb{Q}$ ($\mathrm{rk}\,K_5(\mathbb{Z}) = 1$). -/
@[simp]
theorem borelPlaceSpace_rat_three_finrank : Module.finrank ℝ (BorelPlaceSpace ℚ 3) = 1 :=
  borelPlaceSpace_rat_finrank_of_odd (by decide) ⟨1, by ring⟩

/-- Exterior algebra dimension over $\mathbb{Q}$ at weight $m = 2$ equals $1$. -/
theorem borelPlaceExterior_rat_two_finrank :
    Module.finrank ℝ (ExteriorAlgebra ℝ (BorelPlaceSpace ℚ 2)) = 1 := by
  rw [borelPlaceExterior_finrank ℚ 2, borelPlaceSpace_rat_two_finrank, pow_zero]

/-- Exterior algebra dimension over $\mathbb{Q}$ at weight $m = 3$ equals $2$. -/
theorem borelPlaceExterior_rat_three_finrank :
    Module.finrank ℝ (ExteriorAlgebra ℝ (BorelPlaceSpace ℚ 3)) = 2 := by
  rw [borelPlaceExterior_finrank ℚ 3, borelPlaceSpace_rat_three_finrank, pow_one]

/-- **Dirichlet Unit Rank vs. Higher Odd-$K$-Theory Place Sum**: for every algebraic number
field $K$, the $\mathbb{Z}$-rank of the unit group $\mathcal{O}_K^{\times}$ satisfies
$\mathrm{rk}_{\mathbb{Z}}\,\mathcal{O}_K^{\times} + 1 = r_1 + r_2$ because the determinant
condition $\det = 1$ in $\mathrm{SL}_n$ kills the norm character at weight $m = 1$. -/
theorem borelOddRank_weight_one_unit_rank_add_one (K : Type*) [Field K] [NumberField K] :
    Module.finrank ℤ (Additive (NumberField.RingOfIntegers K)ˣ) + 1 =
      NumberField.InfinitePlace.nrRealPlaces K +
        NumberField.InfinitePlace.nrComplexPlaces K := by
  rw [NumberField.Units.finrank_eq, NumberField.Units.rank]
  have hpos : 0 < Fintype.card (NumberField.InfinitePlace K) := Fintype.card_pos
  have hcard : Fintype.card (NumberField.InfinitePlace K) =
      NumberField.InfinitePlace.nrRealPlaces K +
        NumberField.InfinitePlace.nrComplexPlaces K :=
    NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  omega

/-- **Universal Failure of the Higher Odd-Weight Formula at $m = 1$**: for every algebraic
number field $K$, the true weight-$1$ rank $\mathrm{rk}_{\mathbb{Z}}\,\mathcal{O}_K^{\times} =
r_1 + r_2 - 1$ is strictly smaller than the naive odd-weight formula $r_1 + r_2$. -/
theorem borelOddRank_weight_one_ne_place_sum (K : Type*) [Field K] [NumberField K] :
    Module.finrank ℤ (Additive (NumberField.RingOfIntegers K)ˣ) ≠
      NumberField.InfinitePlace.nrRealPlaces K +
        NumberField.InfinitePlace.nrComplexPlaces K := by
  have h := borelOddRank_weight_one_unit_rank_add_one K
  omega

/-- Over $K = \mathbb{Q}$, the unit group $\mathcal{O}_{\mathbb{Q}}^{\times} \cong
\mathbb{Z}^{\times} = \{\pm 1\}$ has $\mathbb{Z}$-rank $0$. -/
@[scoped simp]
theorem borelOddRank_rat_units_finrank_zero :
    Module.finrank ℤ (Additive (NumberField.RingOfIntegers ℚ)ˣ) = 0 := by
  have h := borelOddRank_weight_one_unit_rank_add_one ℚ
  rw [archPlace_nrRealPlaces_rat, archPlace_nrComplexPlaces_rat] at h
  omega

/-- **Sharpness of the Hypothesis $m \ge 2$ in Borel's Rank Formula**: over $K = \mathbb{Q}$
($r_1 = 1$, $r_2 = 0$), the naive odd-weight formula $r_1 + r_2 = 1$ holds for every odd
$m \ge 3$ (`borelPlaceSpace_rat_finrank_of_odd`), whereas at odd weight $m = 1$
($K_1(\mathbb{Z}) \otimes \mathbb{R} = \mathbb{Z}^{\times} \otimes \mathbb{R}$) the actual
unit rank is $r_1 + r_2 - 1 = 0 \ne 1 = r_1 + r_2$. -/
theorem borelOddRank_rat_sharpness_m_ge_two :
    NumberField.InfinitePlace.nrRealPlaces ℚ +
        NumberField.InfinitePlace.nrComplexPlaces ℚ = 1 ∧
      Module.finrank ℤ (Additive (NumberField.RingOfIntegers ℚ)ˣ) = 0 ∧
      NumberField.InfinitePlace.nrRealPlaces ℚ +
          NumberField.InfinitePlace.nrComplexPlaces ℚ ≠
        Module.finrank ℤ (Additive (NumberField.RingOfIntegers ℚ)ˣ) := by
  refine ⟨?_, borelOddRank_rat_units_finrank_zero, ?_⟩
  · rw [archPlace_nrRealPlaces_rat, archPlace_nrComplexPlaces_rat]
  · rw [archPlace_nrRealPlaces_rat, archPlace_nrComplexPlaces_rat]
    rw [borelOddRank_rat_units_finrank_zero]
    exact one_ne_zero

end PaperLib.NumberTheory.Iwasawa.BorelRegulator
