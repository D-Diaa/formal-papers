module

public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.GaussianSiegelSection
public import PaperLib.Geometry.BoundedSymmetricDomain.MatrixBall

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Hua Matrix-Ball Generic-Norm Zeta Integrals on $I_{p, q}$

This module establishes the general higher-rank archimedean Hua integral over the rectangular
contractive matrix domain
$$I_{p, q} = \{ Z \in \mathrm{Mat}_{p \times q}(\mathbb{C}) : 1 - Z Z^* > 0 \}$$
in `EuclideanSpace ℂ (Fin p × Fin q)`:

1. **Matrix identification and operator-norm equivalence**:
   `ArchimedeanDoubling.toRectMatrix`, `ArchimedeanDoubling.rectGenericNorm`, and
   `ArchimedeanDoubling.contractiveMatrixBall`, proving the contractive operator-norm
   equivalence (`1 - Z Z^* > 0` iff `‖Z‖_{\mathrm{op}} < 1`), openness, and exact
   identification `contractiveMatrixBall 2 2 = Complex.matrixTwoBall`.
2. **Row-splitting and spectral square-root measure scaling**:
   splitting the first row $z \in B^q_{\mathbb{C}}$ from $Y \in \mathrm{Mat}_{p \times
   q}(\mathbb{C})$
   and applying the Hermitian square-root substitution $Y = X (1 - z^* z)^{1/2}$ with exact
   Jacobian $(1 - \|z\|^2)^p$ and determinant factorization
   $\det(1 - Z Z^*) = (1 - \|z\|^2)\det(1 - X X^*)$.
3. **General $(p, q)$ Hua matrix-ball integral**:
   $$\int_{I_{p, q}} \det(1 - Z Z^*)^{s - p - q}\,dZ
   = 2^{-p q}\,\mathrm{huaGammaRatio}\ p\ q\ s$$
   for all $p, q \in \mathbb{N}$ and $\mathrm{Re}(s) > p + q - 1$, together with the self-dual
   measure normalization, the exact Euclidean volume formula
   $$\mathrm{vol}_{\mathbb{R}}(I_{p, q}) = \pi^{p q} \frac{\prod_{i=0}^{p-1} i!}{\prod_{i=0}^{p-1}
   (q + i)!},$$
   and a concrete `2 × 2` matrix-ball witness (`volume.real Complex.matrixTwoBall = π^4 / 12`
   and `∫ Z in Complex.matrixTwoBall, matrixTwoGenericNorm Z Z = π^4 / 72`).
-/

namespace ArchimedeanDoubling

open scoped Matrix ComplexConjugate ComplexOrder ENNReal
open MeasureTheory Metric Set

public section

/-! ### 1. Rectangular Contractive Matrix Ball $I_{p, q}$ -/

section ContractiveBall

/-- Canonical `ℂ`-linear equivalence identifying `EuclideanSpace ℂ (Fin p × Fin q)` with
`Matrix (Fin p) (Fin q) ℂ`. -/
noncomputable def toRectMatrix (p q : ℕ) :
    EuclideanSpace ℂ (Fin p × Fin q) ≃ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ where
  toFun Z := Matrix.of fun i j ↦ Z.ofLp (i, j)
  invFun M := WithLp.toLp 2 fun x ↦ M x.1 x.2
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  left_inv _ := by ext ⟨i, j⟩; simp
  right_inv _ := by ext i j; simp

@[simp]
theorem toRectMatrix_apply (p q : ℕ) (Z : EuclideanSpace ℂ (Fin p × Fin q))
    (i : Fin p) (j : Fin q) :
    toRectMatrix p q Z i j = Z.ofLp (i, j) := by rfl

@[simp]
theorem ofLp_toRectMatrix_symm (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℂ) (x : Fin p × Fin q) :
    ((toRectMatrix p q).symm M).ofLp x = M x.1 x.2 := by rfl

theorem toRectMatrix_symm_toRectMatrix (p q : ℕ) (Z : EuclideanSpace ℂ (Fin p × Fin q)) :
    (toRectMatrix p q).symm (toRectMatrix p q Z) = Z :=
  (toRectMatrix p q).symm_apply_apply Z

theorem toRectMatrix_toRectMatrix_symm (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℂ) :
    toRectMatrix p q ((toRectMatrix p q).symm M) = M :=
  (toRectMatrix p q).apply_symm_apply M

/-- Generic norm polynomial $N(Z, W) = \det(1 - Z W^*)$ on `EuclideanSpace ℂ (Fin p × Fin q)`. -/
noncomputable def rectGenericNorm (p q : ℕ) (Z W : EuclideanSpace ℂ (Fin p × Fin q)) : ℂ :=
  (1 - toRectMatrix p q Z * (toRectMatrix p q W)ᴴ).det

theorem rectGenericNorm_def (p q : ℕ) (Z W : EuclideanSpace ℂ (Fin p × Fin q)) :
    rectGenericNorm p q Z W = (1 - toRectMatrix p q Z * (toRectMatrix p q W)ᴴ).det := by rfl

/-- Bounded symmetric domain $I_{p, q} = \{ Z \in \mathrm{Mat}_{p \times q}(\mathbb{C}) :
1 - Z Z^* > 0 \}$. -/
def contractiveMatrixBall (p q : ℕ) : Set (EuclideanSpace ℂ (Fin p × Fin q)) :=
  {Z | (1 - toRectMatrix p q Z * (toRectMatrix p q Z)ᴴ).PosDef}

@[simp]
theorem mem_contractiveMatrixBall_iff {p q : ℕ} {Z : EuclideanSpace ℂ (Fin p × Fin q)} :
    Z ∈ contractiveMatrixBall p q ↔
      (1 - toRectMatrix p q Z * (toRectMatrix p q Z)ᴴ).PosDef := by rfl

theorem zero_mem_contractiveMatrixBall (p q : ℕ) : (0 : EuclideanSpace ℂ (Fin p × Fin q)) ∈
    contractiveMatrixBall p q := by
  rw [mem_contractiveMatrixBall_iff, map_zero, Matrix.zero_mul, sub_zero]
  exact Matrix.PosDef.one

private lemma isHermitian_one_sub_mul_conjTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    (1 - M * Mᴴ).IsHermitian :=
  Matrix.isHermitian_one.sub (Matrix.isHermitian_mul_conjTranspose_self M)

private lemma dotProduct_one_sub_mul_conjTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) :
    star x.ofLp ⬝ᵥ ((1 - M * Mᴴ) *ᵥ x.ofLp) =
      ((‖x‖ ^ 2 - ‖Mᴴ.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) := by
  have hx1 : star x.ofLp ⬝ᵥ x.ofLp = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    change inner ℂ x x = _
    rw [inner_self_eq_norm_sq_to_K]
    simp [sq]
  have hx2 : star x.ofLp ⬝ᵥ ((M * Mᴴ) *ᵥ x.ofLp) =
      ((‖Mᴴ.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : star x.ofLp ⬝ᵥ ((M * Mᴴ) *ᵥ x.ofLp) =
        star (Mᴴ *ᵥ x.ofLp) ⬝ᵥ (Mᴴ *ᵥ x.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show star x.ofLp ᵥ* M = star (Mᴴ *ᵥ x.ofLp) by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
    rw [hmul, dotProduct_comm]
    change (Mᴴ.toEuclideanLin x).ofLp ⬝ᵥ star (Mᴴ.toEuclideanLin x).ofLp = _
    rw [← EuclideanSpace.inner_eq_star_dotProduct]
    change inner ℂ (Mᴴ.toEuclideanLin x) (Mᴴ.toEuclideanLin x) = _
    rw [inner_self_eq_norm_sq_to_K]
    simp [sq]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hx1, hx2]
  push_cast; rfl

private lemma posDef_one_sub_mul_conjTranspose_iff_conjTranspose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) :
    (1 - M * Mᴴ).PosDef ↔ ∀ x : EuclideanSpace ℂ (Fin m), ‖x‖ = 1 → ‖Mᴴ.toEuclideanLin x‖ < 1 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩ x hx
    have hxne : x.ofLp ≠ 0 := fun h ↦ by
      have : ‖x‖ = 0 := by rw [norm_eq_zero]; exact PiLp.ext fun i ↦ congrFun h i
      linarith
    have hq := hpos hxne
    rw [dotProduct_one_sub_mul_conjTranspose, Complex.zero_lt_real, hx, one_pow] at hq
    by_contra hge
    push Not at hge
    nlinarith [norm_nonneg (Mᴴ.toEuclideanLin x)]
  · intro hlt
    refine ⟨isHermitian_one_sub_mul_conjTranspose M, fun v hv ↦ ?_⟩
    let x : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 v
    have hxne : x ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hu : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    have h1 := hlt _ hu
    rw [LinearMap.map_smul_of_tower, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
      inv_mul_lt_iff₀ hnorm, mul_one] at h1
    change 0 < star x.ofLp ⬝ᵥ ((1 - M * Mᴴ) *ᵥ x.ofLp)
    rw [dotProduct_one_sub_mul_conjTranspose, Complex.zero_lt_real]
    nlinarith [norm_nonneg (Mᴴ.toEuclideanLin x)]

private lemma inner_toEuclideanLin_eq_conjTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (Mᴴ.toEuclideanLin x) y = inner ℂ x (M.toEuclideanLin y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
    Pi.star_apply, Complex.star_def, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul,
    starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma contractive_toEuclideanLin_iff_conjTranspose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) :
    (∀ x : EuclideanSpace ℂ (Fin m), ‖x‖ = 1 → ‖Mᴴ.toEuclideanLin x‖ < 1) ↔
      (∀ y : EuclideanSpace ℂ (Fin n), ‖y‖ = 1 → ‖M.toEuclideanLin y‖ < 1) := by
  have impl : ∀ {a b : ℕ} (N : Matrix (Fin a) (Fin b) ℂ),
      (∀ x : EuclideanSpace ℂ (Fin a), ‖x‖ = 1 → ‖Nᴴ.toEuclideanLin x‖ < 1) →
      (∀ y : EuclideanSpace ℂ (Fin b), ‖y‖ = 1 → ‖N.toEuclideanLin y‖ < 1) := by
    intro a b N hN y hy
    set w := N.toEuclideanLin y
    by_cases hw : w = 0
    · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hu : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      have hct := hN _ hu
      rw [LinearMap.map_smul_of_tower, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
        inv_mul_lt_iff₀ hw_pos, mul_one] at hct
      have hsq : ‖w‖ ^ 2 ≤ ‖Nᴴ.toEuclideanLin w‖ * ‖y‖ := by
        calc ‖w‖ ^ 2 = (inner ℂ w w).re := by
              rw [inner_self_eq_norm_sq_to_K]; simp [sq]
          _ = (inner ℂ (Nᴴ.toEuclideanLin w) y).re := by
              rw [← inner_toEuclideanLin_eq_conjTranspose]
          _ ≤ ‖inner ℂ (Nᴴ.toEuclideanLin w) y‖ := Complex.re_le_norm _
          _ ≤ ‖Nᴴ.toEuclideanLin w‖ * ‖y‖ := norm_inner_le_norm _ _
      rw [hy, mul_one] at hsq
      have hlt2 : ‖w‖ ^ 2 < ‖w‖ * 1 := by linarith
      nlinarith
  refine ⟨impl M, fun h ↦ ?_⟩
  have h' := impl Mᴴ (fun y hy ↦ by simpa using h y hy)
  simpa using h'

private lemma posDef_one_sub_mul_conjTranspose_iff_swap {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) :
    (1 - M * Mᴴ).PosDef ↔ (1 - Mᴴ * M).PosDef := by
  rw [posDef_one_sub_mul_conjTranspose_iff_conjTranspose,
    contractive_toEuclideanLin_iff_conjTranspose]
  have h2 := posDef_one_sub_mul_conjTranspose_iff_conjTranspose Mᴴ
  simpa using h2.symm

/-- Contractive operator-norm characterization of `contractiveMatrixBall`. -/
theorem mem_contractiveMatrixBall_iff_norm_toEuclideanLin_lt_one {p q : ℕ}
    {Z : EuclideanSpace ℂ (Fin p × Fin q)} :
    Z ∈ contractiveMatrixBall p q ↔
      ∀ x : EuclideanSpace ℂ (Fin q), ‖x‖ = 1 → ‖(toRectMatrix p q Z).toEuclideanLin x‖ < 1 := by
  rw [mem_contractiveMatrixBall_iff,
    posDef_one_sub_mul_conjTranspose_iff_conjTranspose,
    contractive_toEuclideanLin_iff_conjTranspose]

private lemma toRectMatrix_two_two (Z : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    toRectMatrix 2 2 Z = Complex.toMatrixTwo Z := by
  ext i j
  rw [toRectMatrix_apply, Complex.toMatrixTwo_apply]

@[simp]
theorem rectGenericNorm_two_two_eq_matrixTwoGenericNorm
    (Z W : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    rectGenericNorm 2 2 Z W = Complex.matrixTwoGenericNorm Z W := by
  rw [rectGenericNorm_def, Complex.matrixTwoGenericNorm_def, toRectMatrix_two_two,
    toRectMatrix_two_two]

/-- In size $2 \times 2$, `contractiveMatrixBall 2 2` coincides with `Complex.matrixTwoBall`. -/
theorem contractiveMatrixBall_two_two_eq_matrixTwoBall :
    contractiveMatrixBall 2 2 = Complex.matrixTwoBall := by
  ext Z
  rw [mem_contractiveMatrixBall_iff_norm_toEuclideanLin_lt_one,
    Complex.mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one, toRectMatrix_two_two]

theorem rectGenericNorm_pos_of_mem_contractiveMatrixBall {p q : ℕ}
    {Z : EuclideanSpace ℂ (Fin p × Fin q)} (hZ : Z ∈ contractiveMatrixBall p q) :
    (rectGenericNorm p q Z Z).im = 0 ∧ 0 < (rectGenericNorm p q Z Z).re :=
  posDef_det_im_eq_zero_and_re_pos (mem_contractiveMatrixBall_iff.mp hZ)

private lemma continuous_toRectMatrix (p q : ℕ) :
    Continuous (fun Z : EuclideanSpace ℂ (Fin p × Fin q) ↦ toRectMatrix p q Z) :=
  continuous_matrix fun i j ↦ (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)

private lemma continuous_rectGenericNorm_self (p q : ℕ) :
    Continuous (fun Z : EuclideanSpace ℂ (Fin p × Fin q) ↦ rectGenericNorm p q Z Z) :=
  (continuous_const.sub ((continuous_toRectMatrix p q).matrix_mul
    (continuous_toRectMatrix p q).matrix_conjTranspose)).matrix_det

private lemma isOpen_contractiveMatrixBall (p q : ℕ) : IsOpen (contractiveMatrixBall p q) := by
  by_cases hp : p = 0
  · subst hp
    have huniv : contractiveMatrixBall 0 q = Set.univ := by
      ext Z
      simp only [mem_contractiveMatrixBall_iff, Set.mem_univ, iff_true]
      have h1 : (1 - toRectMatrix 0 q Z * (toRectMatrix 0 q Z)ᴴ : Matrix (Fin 0) (Fin 0) ℂ) = 1 :=
        by ext i; exact Fin.elim0 i
      rw [h1]
      exact Matrix.PosDef.one
    rw [huniv]
    exact isOpen_univ
  · let f : EuclideanSpace ℂ (Fin p × Fin q) × EuclideanSpace ℂ (Fin p) → ℝ := fun Zx ↦
      (star Zx.2.ofLp ⬝ᵥ
        ((1 - toRectMatrix p q Zx.1 * (toRectMatrix p q Zx.1)ᴴ) *ᵥ Zx.2.ofLp)).re
    have hcont : Continuous f :=
      Complex.continuous_re.comp <|
        (continuous_star.comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).dotProduct <|
          (continuous_const.sub
            (((continuous_toRectMatrix p q).comp continuous_fst).matrix_mul
              ((continuous_toRectMatrix p q).comp
                continuous_fst).matrix_conjTranspose)).matrix_mulVec
            ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    have hmem : ∀ Z : EuclideanSpace ℂ (Fin p × Fin q),
        Z ∈ contractiveMatrixBall p q ↔
          ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin p)) 1, 0 < f (Z, x) := by
      intro Z
      rw [mem_contractiveMatrixBall_iff, posDef_one_sub_mul_conjTranspose_iff_conjTranspose]
      refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right] at hx
        have hlt := h x hx
        dsimp only [f]
        rw [dotProduct_one_sub_mul_conjTranspose, Complex.ofReal_re, hx, one_pow]
        nlinarith [norm_nonneg ((toRectMatrix p q Z)ᴴ.toEuclideanLin x)]
      · have hxsp : x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin p)) 1 := by
          rwa [Metric.mem_sphere, dist_zero_right]
        have hpos := h x hxsp
        dsimp only [f] at hpos
        rw [dotProduct_one_sub_mul_conjTranspose, Complex.ofReal_re, hx, one_pow] at hpos
        by_contra hge
        push Not at hge
        nlinarith [norm_nonneg ((toRectMatrix p q Z)ᴴ.toEuclideanLin x)]
    rw [isOpen_iff_mem_nhds]
    intro Z₀ hZ₀
    have hopen : IsOpen (f ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage hcont
    have hsub : ({Z₀} ×ˢ Metric.sphere (0 : EuclideanSpace ℂ (Fin p)) 1) ⊆ f ⁻¹' Set.Ioi 0 := by
      rintro ⟨Z, x⟩ ⟨rfl, hx⟩
      exact (hmem Z).mp hZ₀ x hx
    obtain ⟨U, V, hU, _, hZ₀U, hsV, hUV⟩ := generalized_tube_lemma
      isCompact_singleton (isCompact_sphere (0 : EuclideanSpace ℂ (Fin p)) 1) hopen hsub
    exact mem_nhds_iff.mpr ⟨U, fun Z hZU ↦ (hmem Z).mpr fun y hy ↦ hUV ⟨hZU, hsV hy⟩,
      hU, hZ₀U rfl⟩

private lemma measurableSet_contractiveMatrixBall (p q : ℕ) :
    MeasurableSet (contractiveMatrixBall p q) :=
  (isOpen_contractiveMatrixBall p q).measurableSet

end ContractiveBall

/-! ### 2. Row-Splitting and Spectral Square-Root Substitution -/

section RowSplitting

private noncomputable def splitFirstRowEquiv (p q : ℕ) :
    EuclideanSpace ℂ (Fin (p + 1) × Fin q) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℂ (Fin q) × EuclideanSpace ℂ (Fin p × Fin q)) where
  toLinearEquiv :=
    { toFun := fun Z ↦ WithLp.toLp 2
        (WithLp.toLp 2 fun j ↦ Z.ofLp (0, j), WithLp.toLp 2 fun ij ↦ Z.ofLp (ij.1.succ, ij.2))
      invFun := fun uv ↦ WithLp.toLp 2 fun ij ↦
        Fin.cases (fun j ↦ uv.ofLp.1.ofLp j) (fun i j ↦ uv.ofLp.2.ofLp (i, j)) ij.1 ij.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun Z ↦ by
        ext ⟨i, j⟩
        cases i using Fin.cases with
        | zero => rfl
        | succ i' => rfl
      right_inv := fun uv ↦
        WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun _ ↦ rfl) (PiLp.ext fun _ ↦ rfl)) }
  norm_map' Z := by
    have hsq : ‖WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ Z.ofLp (0, j)),
          WithLp.toLp 2 (fun ij : Fin p × Fin q ↦ Z.ofLp (ij.1.succ, ij.2)))‖ ^ 2 =
        ‖Z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_succ]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def splitFirstRowMeasEquiv (p q : ℕ) :
    EuclideanSpace ℂ (Fin (p + 1) × Fin q) ≃ᵐ
      EuclideanSpace ℂ (Fin q) × EuclideanSpace ℂ (Fin p × Fin q) :=
  (splitFirstRowEquiv p q).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℂ (Fin q) × EuclideanSpace ℂ (Fin p × Fin q))).symm

private lemma measurePreserving_splitFirstRowMeasEquiv (p q : ℕ) :
    MeasurePreserving (splitFirstRowMeasEquiv p q) :=
  (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
    (EuclideanSpace ℂ (Fin q)) (EuclideanSpace ℂ (Fin p × Fin q))).comp
    (splitFirstRowEquiv p q).measurePreserving

private def rowVecToMatrix {q : ℕ} (z : EuclideanSpace ℂ (Fin q)) : Matrix (Fin 1) (Fin q) ℂ :=
  Matrix.of fun _ j ↦ z.ofLp j

private def rowColDefect {q : ℕ} (z : EuclideanSpace ℂ (Fin q)) : Matrix (Fin q) (Fin q) ℂ :=
  1 - (rowVecToMatrix z)ᴴ * rowVecToMatrix z

private lemma rowColDefect_posDef {q : ℕ} {z : EuclideanSpace ℂ (Fin q)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) : (rowColDefect z).PosDef :=
  (posDef_one_sub_mul_conjTranspose_iff_swap (rowVecToMatrix z)).mp
    ((rowMatrix_posDef_iff_mem_ball z).mpr hz)

private lemma rowColDefect_det {q : ℕ} (z : EuclideanSpace ℂ (Fin q)) :
    (rowColDefect z).det = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hcomm : (1 - (rowVecToMatrix z)ᴴ * rowVecToMatrix z).det =
      (1 - rowVecToMatrix z * (rowVecToMatrix z)ᴴ).det := by
    rw [sub_eq_add_neg, ← Matrix.neg_mul, Matrix.det_one_add_mul_comm, Matrix.mul_neg,
      ← sub_eq_add_neg]
  rw [rowColDefect, hcomm, Matrix.det_unique]
  have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin q, z.ofLp j * starRingEnd ℂ (z.ofLp j) := by
    rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Fin.default_eq_zero, Matrix.mul_apply,
    Matrix.conjTranspose_apply, rowVecToMatrix, Matrix.of_apply, Complex.star_def]
  rw [← hnorm]
  push_cast; rfl

private lemma conjTranspose_mul_splitFirstRow {p q : ℕ}
    (z : EuclideanSpace ℂ (Fin q)) (Y : EuclideanSpace ℂ (Fin p × Fin q)) :
    (toRectMatrix (p + 1) q ((splitFirstRowMeasEquiv p q).symm (z, Y)))ᴴ *
        toRectMatrix (p + 1) q ((splitFirstRowMeasEquiv p q).symm (z, Y)) =
      (rowVecToMatrix z)ᴴ * rowVecToMatrix z +
        (toRectMatrix p q Y)ᴴ * toRectMatrix p q Y := by
  ext j₁ j₂
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, toRectMatrix_apply,
    rowVecToMatrix, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  rw [Fin.sum_univ_succ]
  rfl

private noncomputable def rowColSqrt {q : ℕ} {z : EuclideanSpace ℂ (Fin q)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) : Matrix (Fin q) (Fin q) ℂ :=
  let hA := rowColDefect_posDef hz
  hA.1.eigenvectorUnitary.1 *
    Matrix.diagonal (fun j ↦ ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ)) *
    hA.1.eigenvectorUnitary.1ᴴ

private noncomputable def rowColSqrtInv {q : ℕ} {z : EuclideanSpace ℂ (Fin q)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) : Matrix (Fin q) (Fin q) ℂ :=
  let hA := rowColDefect_posDef hz
  hA.1.eigenvectorUnitary.1 *
    Matrix.diagonal (fun j ↦ (((Real.sqrt (hA.1.eigenvalues j))⁻¹ : ℝ) : ℂ)) *
    hA.1.eigenvectorUnitary.1ᴴ

private lemma rowColSqrt_isHermitian {q : ℕ} {z : EuclideanSpace ℂ (Fin q)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) :
    (rowColSqrt hz)ᴴ = rowColSqrt hz := by
  dsimp only [rowColSqrt]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  simp [Matrix.diagonal_apply]

private lemma rowColSqrt_mul_self {q : ℕ} {z : EuclideanSpace ℂ (Fin q)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) :
    rowColSqrt hz * rowColSqrt hz = rowColDefect z := by
  let hA := rowColDefect_posDef hz
  let U := hA.1.eigenvectorUnitary
  have hU : U.1ᴴ * U.1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose U.1]
    exact Matrix.mem_unitaryGroup_iff'.mp U.2
  have hspec : rowColDefect z = U.1 *
      Matrix.diagonal (fun j ↦ (hA.1.eigenvalues j : ℂ)) * U.1ᴴ := by
    have hs := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose U.1,
      RCLike.ofReal_eq_complex_ofReal] at hs
    exact hs
  rw [hspec]
  dsimp only [rowColSqrt]
  calc (U.1 * Matrix.diagonal (fun j ↦ ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ)) * U.1ᴴ) *
        (U.1 * Matrix.diagonal (fun j ↦ ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ)) * U.1ᴴ)
      = U.1 * (Matrix.diagonal (fun j ↦ ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ)) *
          ((U.1ᴴ * U.1) *
            Matrix.diagonal (fun j ↦ ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ)))) * U.1ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U.1 * Matrix.diagonal (fun j ↦ (hA.1.eigenvalues j : ℂ)) * U.1ᴴ := by
          rw [hU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          rw [show (Matrix.diagonal fun j ↦
                ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ) *
                  ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ)) =
              Matrix.diagonal (fun j ↦ (hA.1.eigenvalues j : ℂ)) by
            congr 1; ext j
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_pos j).le]]

private lemma rowColSqrt_mul_inv {q : ℕ} {z : EuclideanSpace ℂ (Fin q)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) :
    rowColSqrt hz * rowColSqrtInv hz = 1 := by
  let hA := rowColDefect_posDef hz
  let U := hA.1.eigenvectorUnitary
  have hU1 : U.1ᴴ * U.1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose U.1]
    exact Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU2 : U.1 * U.1ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose U.1]
    exact Matrix.mem_unitaryGroup_iff.mp U.2
  dsimp only [rowColSqrt, rowColSqrtInv]
  calc (U.1 * Matrix.diagonal (fun j ↦ ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ)) * U.1ᴴ) *
        (U.1 * Matrix.diagonal (fun j ↦ (((Real.sqrt (hA.1.eigenvalues j))⁻¹ : ℝ) : ℂ)) * U.1ᴴ)
      = U.1 * (Matrix.diagonal (fun j ↦ ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ)) *
          ((U.1ᴴ * U.1) *
            Matrix.diagonal (fun j ↦ (((Real.sqrt (hA.1.eigenvalues j))⁻¹ : ℝ) : ℂ)))) *
          U.1ᴴ := by simp only [Matrix.mul_assoc]
    _ = U.1 * 1 * U.1ᴴ := by
          rw [hU1, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          have hd : Matrix.diagonal (fun j ↦ ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ) *
              (((Real.sqrt (hA.1.eigenvalues j))⁻¹ : ℝ) : ℂ)) = 1 := by
            rw [← Matrix.diagonal_one]
            congr 1
            ext j
            have hp : Real.sqrt (hA.1.eigenvalues j) ≠ 0 :=
              (Real.sqrt_pos.mpr (hA.eigenvalues_pos j)).ne'
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ hp, Complex.ofReal_one]
          rw [hd]
    _ = 1 := by rw [Matrix.mul_one, hU2]

private lemma rowColSqrtInv_mul {q : ℕ} {z : EuclideanSpace ℂ (Fin q)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) :
    rowColSqrtInv hz * rowColSqrt hz = 1 := by
  let hA := rowColDefect_posDef hz
  let U := hA.1.eigenvectorUnitary
  have hU1 : U.1ᴴ * U.1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose U.1]
    exact Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU2 : U.1 * U.1ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose U.1]
    exact Matrix.mem_unitaryGroup_iff.mp U.2
  dsimp only [rowColSqrt, rowColSqrtInv]
  calc (U.1 * Matrix.diagonal (fun j ↦ (((Real.sqrt (hA.1.eigenvalues j))⁻¹ : ℝ) : ℂ)) * U.1ᴴ) *
        (U.1 * Matrix.diagonal (fun j ↦ ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ)) * U.1ᴴ)
      = U.1 * (Matrix.diagonal (fun j ↦ (((Real.sqrt (hA.1.eigenvalues j))⁻¹ : ℝ) : ℂ)) *
          ((U.1ᴴ * U.1) *
            Matrix.diagonal (fun j ↦ ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ)))) *
          U.1ᴴ := by simp only [Matrix.mul_assoc]
    _ = U.1 * 1 * U.1ᴴ := by
          rw [hU1, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          have hd : Matrix.diagonal (fun j ↦ (((Real.sqrt (hA.1.eigenvalues j))⁻¹ : ℝ) : ℂ) *
              ((Real.sqrt (hA.1.eigenvalues j) : ℝ) : ℂ)) = 1 := by
            rw [← Matrix.diagonal_one]
            congr 1
            ext j
            have hp : Real.sqrt (hA.1.eigenvalues j) ≠ 0 :=
              (Real.sqrt_pos.mpr (hA.eigenvalues_pos j)).ne'
            rw [← Complex.ofReal_mul, inv_mul_cancel₀ hp, Complex.ofReal_one]
          rw [hd]
    _ = 1 := by rw [Matrix.mul_one, hU2]

private lemma rowColSqrt_mulVec_ne_zero {q : ℕ} {z : EuclideanSpace ℂ (Fin q)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) {v : Fin q → ℂ} (hv : v ≠ 0) :
    (rowColSqrt hz).mulVec v ≠ 0 := fun h ↦ by
  have h1 := congrArg (rowColSqrtInv hz).mulVec h
  rw [Matrix.mulVec_mulVec, rowColSqrtInv_mul hz, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact hv h1

private lemma trace_toRectMatrix_mul_conjTranspose_self (p q : ℕ)
    (X : EuclideanSpace ℂ (Fin p × Fin q)) :
    (toRectMatrix p q X * (toRectMatrix p q X)ᴴ).trace = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    toRectMatrix_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private noncomputable def unitaryRightLieEquiv (p q : ℕ) (U : Matrix.unitaryGroup (Fin q) ℂ) :
    EuclideanSpace ℂ (Fin p × Fin q) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin p × Fin q) where
  toLinearEquiv :=
    { toFun := fun X ↦ (toRectMatrix p q).symm (toRectMatrix p q X * U.1)
      invFun := fun X ↦ (toRectMatrix p q).symm (toRectMatrix p q X * U.1ᴴ)
      map_add' := fun A B ↦ by simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by
        simp only [RingHom.id_apply, ← Complex.coe_smul, map_smul, Matrix.smul_mul]
      left_inv := fun X ↦ by
        simp only [toRectMatrix_toRectMatrix_symm, Matrix.mul_assoc]
        have hU : U.1 * U.1ᴴ = 1 := by
          rw [← Matrix.star_eq_conjTranspose U.1]
          exact Matrix.mem_unitaryGroup_iff.mp U.2
        rw [hU, Matrix.mul_one, toRectMatrix_symm_toRectMatrix]
      right_inv := fun X ↦ by
        simp only [toRectMatrix_toRectMatrix_symm, Matrix.mul_assoc]
        have hU : U.1ᴴ * U.1 = 1 := by
          rw [← Matrix.star_eq_conjTranspose U.1]
          exact Matrix.mem_unitaryGroup_iff'.mp U.2
        rw [hU, Matrix.mul_one, toRectMatrix_symm_toRectMatrix] }
  norm_map' X := by
    have hsq : ((‖(toRectMatrix p q).symm (toRectMatrix p q X * U.1)‖ ^ 2 : ℝ) : ℂ) =
        ((‖X‖ ^ 2 : ℝ) : ℂ) := by
      rw [← trace_toRectMatrix_mul_conjTranspose_self, ← trace_toRectMatrix_mul_conjTranspose_self]
      simp only [toRectMatrix_toRectMatrix_symm, Matrix.conjTranspose_mul]
      have hU : U.1 * U.1ᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose U.1]
        exact Matrix.mem_unitaryGroup_iff.mp U.2
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.1 U.1ᴴ, hU, Matrix.one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective hsq)

private noncomputable def diagRightScaleEquiv (p q : ℕ) (c : Fin q → ℝ) (hc : ∀ j, 0 < c j) :
    EuclideanSpace ℂ (Fin p × Fin q) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin p × Fin q) where
  toFun X := (toRectMatrix p q).symm (toRectMatrix p q X * Matrix.diagonal (fun j ↦ (c j : ℂ)))
  invFun X :=
    (toRectMatrix p q).symm (toRectMatrix p q X * Matrix.diagonal (fun j ↦ ((c j)⁻¹ : ℂ)))
  map_add' _ _ := by simp [Matrix.add_mul]
  map_smul' r _ := by simp [← Complex.coe_smul, Matrix.smul_mul]
  left_inv X := by
    simp only [toRectMatrix_toRectMatrix_symm, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hd : Matrix.diagonal (fun j ↦ (c j : ℂ) * ((c j)⁻¹ : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1; ext j
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hc j).ne')
    rw [hd, Matrix.mul_one, toRectMatrix_symm_toRectMatrix]
  right_inv X := by
    simp only [toRectMatrix_toRectMatrix_symm, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hd : Matrix.diagonal (fun j ↦ ((c j)⁻¹ : ℂ) * (c j : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1; ext j
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hc j).ne')
    rw [hd, Matrix.mul_one, toRectMatrix_symm_toRectMatrix]

private lemma measure_pi_smul_of_ne_top {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (w : ι → ℝ≥0∞) (hw : ∀ i, w i ≠ ⊤)
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    Measure.pi (fun i ↦ w i • μ i) = (∏ i : ι, w i) • Measure.pi μ := by
  have : ∀ i, SigmaFinite (w i • μ i) := fun i ↦
    ⟨⟨⟨spanningSets (μ i), fun _ ↦ trivial, fun n ↦ by
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (hw i).lt_top (measure_spanningSets_lt_top (μ i) n),
      iUnion_spanningSets (μ i)⟩⟩⟩
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul]
  simp_rw [smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

private lemma map_volume_diagRightScaleEquiv (p q : ℕ) (c : Fin q → ℝ) (hc : ∀ j, 0 < c j) :
    Measure.map (diagRightScaleEquiv p q c hc) volume =
      ENNReal.ofReal (((∏ j : Fin q, c j ^ 2) ^ p)⁻¹) •
        (volume : Measure (EuclideanSpace ℂ (Fin p × Fin q))) := by
  let e : EuclideanSpace ℂ (Fin p × Fin q) ≃ᵐ (Fin p × Fin q → ℂ) :=
    (MeasurableEquiv.toLp 2 (Fin p × Fin q → ℂ)).symm
  have he_mp : MeasurePreserving e volume volume :=
    PiLp.volume_preserving_symm_measurableEquiv_toLp (F := fun _ : Fin p × Fin q ↦ ℂ)
  let g : (Fin p × Fin q → ℂ) → (Fin p × Fin q → ℂ) := fun f ij ↦ c ij.2 • f ij
  have hcomp : (diagRightScaleEquiv p q c hc : EuclideanSpace ℂ (Fin p × Fin q) →
        EuclideanSpace ℂ (Fin p × Fin q)) = e.symm ∘ g ∘ e := by
    ext X ⟨i, j⟩
    simp [diagRightScaleEquiv, e, g, Matrix.mul_diagonal, Complex.real_smul, mul_comm]
  have hg_meas : ∀ ij : Fin p × Fin q, Measurable (fun z : ℂ ↦ c ij.2 • z) :=
    fun ij ↦ (continuous_const_smul (c ij.2)).measurable
  have hsf : ∀ ij : Fin p × Fin q,
      SigmaFinite (Measure.map (fun z : ℂ ↦ c ij.2 • z) (volume : Measure ℂ)) := by
    intro ij
    rw [Measure.map_addHaar_smul volume (hc ij.2).ne']
    exact ⟨⟨⟨spanningSets volume, fun _ ↦ trivial, fun n ↦ by
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top volume n),
      iUnion_spanningSets volume⟩⟩⟩
  have hg_pi_meas : Measurable g :=
    Measurable.of_eval fun ij ↦ (hg_meas ij).comp (measurable_pi_apply ij)
  rw [hcomp, ← Measure.map_map e.symm.measurable (hg_pi_meas.comp e.measurable),
    ← Measure.map_map hg_pi_meas e.measurable, he_mp.map_eq, MeasureTheory.volume_pi]
  dsimp only [g]
  rw [Measure.pi_map_pi (fun ij ↦ (hg_meas ij).aemeasurable)]
  have hmap_coord : (fun ij : Fin p × Fin q ↦ Measure.map (fun z : ℂ ↦ c ij.2 • z)
        (volume : Measure ℂ)) =
      fun ij : Fin p × Fin q ↦ ENNReal.ofReal ((c ij.2 ^ 2)⁻¹) • (volume : Measure ℂ) := by
    ext1 ij
    rw [Measure.map_addHaar_smul volume (hc ij.2).ne', Complex.finrank_real_complex,
      abs_of_pos (inv_pos.mpr (pow_pos (hc ij.2) 2))]
  rw [hmap_coord, measure_pi_smul_of_ne_top _ (fun _ ↦ ENNReal.ofReal_ne_top),
    Measure.map_smul _ e.symm.measurable.aemeasurable, ← MeasureTheory.volume_pi, he_mp.symm.map_eq]
  congr 1
  have hprod : (∏ ij : Fin p × Fin q, ENNReal.ofReal ((c ij.2 ^ 2)⁻¹)) =
      ENNReal.ofReal (((∏ j : Fin q, c j ^ 2) ^ p)⁻¹) := by
    rw [Fintype.prod_prod_type]
    simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ inv_nonneg.mpr (sq_nonneg (c j))),
      ← ENNReal.ofReal_pow (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (sq_nonneg (c j)))]
    congr 1
    rw [Finset.prod_inv_distrib, inv_pow]
  exact hprod

private noncomputable def rightMulSqrtEquiv (p : ℕ) {q : ℕ} {z : EuclideanSpace ℂ (Fin q)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) :
    EuclideanSpace ℂ (Fin p × Fin q) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin p × Fin q) where
  toFun X := (toRectMatrix p q).symm (toRectMatrix p q X * rowColSqrt hz)
  invFun Y := (toRectMatrix p q).symm (toRectMatrix p q Y * rowColSqrtInv hz)
  map_add' _ _ := by simp [Matrix.add_mul]
  map_smul' r _ := by simp [← Complex.coe_smul, Matrix.smul_mul]
  left_inv X := by
    simp only [toRectMatrix_toRectMatrix_symm, Matrix.mul_assoc, rowColSqrt_mul_inv hz,
      Matrix.mul_one, toRectMatrix_symm_toRectMatrix]
  right_inv Y := by
    simp only [toRectMatrix_toRectMatrix_symm, Matrix.mul_assoc, rowColSqrtInv_mul hz,
      Matrix.mul_one, toRectMatrix_symm_toRectMatrix]

private lemma map_volume_rightMulSqrtEquiv (p : ℕ) {q : ℕ} {z : EuclideanSpace ℂ (Fin q)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) :
    Measure.map (rightMulSqrtEquiv p hz) volume =
      ENNReal.ofReal (((1 - ‖z‖ ^ 2) ^ p)⁻¹) •
        (volume : Measure (EuclideanSpace ℂ (Fin p × Fin q))) := by
  let hA := rowColDefect_posDef hz
  let U := hA.1.eigenvectorUnitary
  let c : Fin q → ℝ := fun j ↦ Real.sqrt (hA.1.eigenvalues j)
  have hc : ∀ j, 0 < c j := fun j ↦ Real.sqrt_pos.mpr (hA.eigenvalues_pos j)
  let rU := unitaryRightLieEquiv p q U
  let rUstar := unitaryRightLieEquiv p q (star U)
  let dC := diagRightScaleEquiv p q c hc
  have hdC_meas : Measurable dC := dC.toLinearMap.continuous_of_finiteDimensional.measurable
  have hcomp : (rightMulSqrtEquiv p hz : EuclideanSpace ℂ (Fin p × Fin q) →
      EuclideanSpace ℂ (Fin p × Fin q)) = rUstar ∘ dC ∘ rU := by
    ext X ⟨i, j⟩
    change ((toRectMatrix p q).symm (toRectMatrix p q X * rowColSqrt hz)).ofLp (i, j) =
      ((toRectMatrix p q).symm (toRectMatrix p q
        ((toRectMatrix p q).symm (toRectMatrix p q
          ((toRectMatrix p q).symm (toRectMatrix p q X * U.1)) *
            Matrix.diagonal (fun j ↦ (c j : ℂ)))) *
          (star U : Matrix.unitaryGroup (Fin q) ℂ).1)).ofLp (i, j)
    rw [toRectMatrix_toRectMatrix_symm, toRectMatrix_toRectMatrix_symm,
      show ((star U : Matrix.unitaryGroup (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ) = U.1ᴴ from
        Matrix.star_eq_conjTranspose U.1,
      Matrix.mul_assoc, Matrix.mul_assoc]
    dsimp only [rowColSqrt, U, c]
    rw [Matrix.mul_assoc]
  rw [hcomp,
    ← Measure.map_map rUstar.continuous.measurable (hdC_meas.comp rU.continuous.measurable),
    ← Measure.map_map hdC_meas rU.continuous.measurable,
    rU.measurePreserving.map_eq, map_volume_diagRightScaleEquiv p q c hc,
    Measure.map_smul _ rUstar.continuous.aemeasurable, rUstar.measurePreserving.map_eq]
  congr 2
  have hprod_c : ∏ j : Fin q, c j ^ 2 = 1 - ‖z‖ ^ 2 := by
    have hsq : ∀ j, c j ^ 2 = hA.1.eigenvalues j :=
      fun j ↦ Real.sq_sqrt (hA.eigenvalues_pos j).le
    simp_rw [hsq]
    have hdet : ((∏ j : Fin q, hA.1.eigenvalues j : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod, ← rowColDefect_det z]
      simpa using hA.1.det_eq_prod_eigenvalues.symm
    exact Complex.ofReal_injective hdet
  rw [hprod_c]

private lemma volume_eq_smul_map_rightMulSqrtEquiv (p : ℕ) {q : ℕ} {z : EuclideanSpace ℂ (Fin q)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) :
    (volume : Measure (EuclideanSpace ℂ (Fin p × Fin q))) =
      ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ p) • Measure.map (rightMulSqrtEquiv p hz) volume := by
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    nlinarith [norm_nonneg z]
  have hp : 0 < (1 - ‖z‖ ^ 2) ^ p := pow_pos h1z p
  rw [map_volume_rightMulSqrtEquiv p hz, smul_smul, ← ENNReal.ofReal_mul hp.le,
    mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_smul]

private lemma det_one_sub_splitFirstRow_rightMulSqrt (p : ℕ) {q : ℕ}
    {z : EuclideanSpace ℂ (Fin q)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1)
    (X : EuclideanSpace ℂ (Fin p × Fin q)) :
    let Z := (splitFirstRowMeasEquiv p q).symm (z, rightMulSqrtEquiv p hz X)
    rectGenericNorm (p + 1) q Z Z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * rectGenericNorm p q X X := by
  intro Z
  rw [rectGenericNorm_def, rectGenericNorm_def]
  have hcomm1 : (1 - toRectMatrix (p + 1) q Z * (toRectMatrix (p + 1) q Z)ᴴ).det =
      (1 - (toRectMatrix (p + 1) q Z)ᴴ * toRectMatrix (p + 1) q Z).det := by
    rw [sub_eq_add_neg, ← Matrix.neg_mul, Matrix.det_one_add_mul_comm, Matrix.mul_neg,
      ← sub_eq_add_neg]
  have hcomm2 : (1 - toRectMatrix p q X * (toRectMatrix p q X)ᴴ).det =
      (1 - (toRectMatrix p q X)ᴴ * toRectMatrix p q X).det := by
    rw [sub_eq_add_neg, ← Matrix.neg_mul, Matrix.det_one_add_mul_comm, Matrix.mul_neg,
      ← sub_eq_add_neg]
  rw [hcomm1, hcomm2]
  have hY : toRectMatrix p q (rightMulSqrtEquiv p hz X) = toRectMatrix p q X * rowColSqrt hz :=
    toRectMatrix_toRectMatrix_symm p q _
  have hsplit : 1 - (toRectMatrix (p + 1) q Z)ᴴ * toRectMatrix (p + 1) q Z =
      rowColSqrt hz * (1 - (toRectMatrix p q X)ᴴ * toRectMatrix p q X) * rowColSqrt hz := by
    rw [conjTranspose_mul_splitFirstRow, hY, Matrix.conjTranspose_mul, rowColSqrt_isHermitian hz,
      ← sub_sub]
    change rowColDefect z - _ = _
    rw [← rowColSqrt_mul_self hz, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hsplit, Matrix.det_mul, Matrix.det_mul, mul_comm _ (rowColSqrt hz).det, ← mul_assoc,
    ← Matrix.det_mul, rowColSqrt_mul_self hz, rowColDefect_det z]

private lemma mem_contractiveMatrixBall_splitFirstRow_iff (p : ℕ) {q : ℕ}
    {z : EuclideanSpace ℂ (Fin q)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1)
    (X : EuclideanSpace ℂ (Fin p × Fin q)) :
    (splitFirstRowMeasEquiv p q).symm (z, rightMulSqrtEquiv p hz X) ∈
        contractiveMatrixBall (p + 1) q ↔
      X ∈ contractiveMatrixBall p q := by
  let Z := (splitFirstRowMeasEquiv p q).symm (z, rightMulSqrtEquiv p hz X)
  rw [mem_contractiveMatrixBall_iff, mem_contractiveMatrixBall_iff,
    posDef_one_sub_mul_conjTranspose_iff_swap, posDef_one_sub_mul_conjTranspose_iff_swap]
  have hY : toRectMatrix p q (rightMulSqrtEquiv p hz X) = toRectMatrix p q X * rowColSqrt hz :=
    toRectMatrix_toRectMatrix_symm p q _
  have hsplit : 1 - (toRectMatrix (p + 1) q Z)ᴴ * toRectMatrix (p + 1) q Z =
      rowColSqrt hz * (1 - (toRectMatrix p q X)ᴴ * toRectMatrix p q X) * rowColSqrt hz := by
    rw [conjTranspose_mul_splitFirstRow, hY, Matrix.conjTranspose_mul, rowColSqrt_isHermitian hz,
      ← sub_sub]
    change rowColDefect z - _ = _
    rw [← rowColSqrt_mul_self hz, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hsplit, Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  have hhermZ : (rowColSqrt hz * (1 - (toRectMatrix p q X)ᴴ * toRectMatrix p q X) *
      rowColSqrt hz).IsHermitian := by
    rw [← hsplit]
    exact Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self _)
  have hhermX : (1 - (toRectMatrix p q X)ᴴ * toRectMatrix p q X).IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self _)
  constructor
  · rintro ⟨_, hpos⟩
    refine ⟨hhermX, fun v hv ↦ ?_⟩
    let w : Fin q → ℂ := (rowColSqrtInv hz).mulVec v
    have hw : w ≠ 0 := fun h ↦ by
      have h1 := congrArg (rowColSqrt hz).mulVec h
      rw [Matrix.mulVec_mulVec, rowColSqrt_mul_inv hz, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact hv h1
    have hq := hpos hw
    have hw1 : (rowColSqrt hz).mulVec w = v := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, rowColSqrt_mul_inv hz, Matrix.one_mulVec]
    have hdot : star w ⬝ᵥ (rowColSqrt hz * (1 - (toRectMatrix p q X)ᴴ * toRectMatrix p q X) *
        rowColSqrt hz).mulVec w =
        star v ⬝ᵥ (1 - (toRectMatrix p q X)ᴴ * toRectMatrix p q X).mulVec v := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw1,
        Matrix.dotProduct_mulVec]
      nth_rw 1 [← rowColSqrt_isHermitian hz]
      rw [← Matrix.star_mulVec, hw1]
    rwa [← hdot]
  · rintro ⟨_, hpos⟩
    refine ⟨hhermZ, fun v hv ↦ ?_⟩
    have hw : (rowColSqrt hz).mulVec v ≠ 0 := rowColSqrt_mulVec_ne_zero hz hv
    have hq := hpos hw
    have hdot : star v ⬝ᵥ (rowColSqrt hz * (1 - (toRectMatrix p q X)ᴴ * toRectMatrix p q X) *
        rowColSqrt hz).mulVec v =
        star ((rowColSqrt hz).mulVec v) ⬝ᵥ
          (1 - (toRectMatrix p q X)ᴴ * toRectMatrix p q X).mulVec ((rowColSqrt hz).mulVec v) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      nth_rw 1 [← rowColSqrt_isHermitian hz]
      rw [← Matrix.star_mulVec]
    rwa [hdot]

private lemma toRectMatrix_splitFirstRow_zero (p q : ℕ) (z : EuclideanSpace ℂ (Fin q))
    (Y : EuclideanSpace ℂ (Fin p × Fin q)) (j : Fin q) :
    toRectMatrix (p + 1) q ((splitFirstRowMeasEquiv p q).symm (z, Y)) 0 j = z.ofLp j := rfl

private lemma fst_mem_ball_of_splitFirstRow_mem_contractiveMatrixBall (p : ℕ) {q : ℕ}
    {z : EuclideanSpace ℂ (Fin q)} {Y : EuclideanSpace ℂ (Fin p × Fin q)}
    (hmem : (splitFirstRowMeasEquiv p q).symm (z, Y) ∈ contractiveMatrixBall (p + 1) q) :
    z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  by_cases hz : z = 0
  · simp [hz]
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let w : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 (star z.ofLp)
  have hw_norm : ‖w‖ = ‖z‖ := by
    have hsq : ‖w‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [w]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let v : EuclideanSpace ℂ (Fin q) := (‖z‖⁻¹ : ℝ) • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, hw_norm, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le), inv_mul_cancel₀ hzn.ne']
  have hlt := mem_contractiveMatrixBall_iff_norm_toEuclideanLin_lt_one.mp hmem v hv_norm
  have hrow0 : ((toRectMatrix (p + 1) q ((splitFirstRowMeasEquiv p q).symm (z, Y))).toEuclideanLin
      v).ofLp 0 = ((‖z‖ : ℝ) : ℂ) := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, toRectMatrix_splitFirstRow_zero,
      v, w, PiLp.smul_apply, Complex.real_smul, Pi.star_apply, Complex.star_def]
    have hsum : (∑ j : Fin q, z.ofLp j * (((‖z‖⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (z.ofLp j))) =
        (((‖z‖⁻¹ : ℝ) : ℂ)) * ∑ j : Fin q, z.ofLp j * starRingEnd ℂ (z.ofLp j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hnorm : (∑ j : Fin q, z.ofLp j * starRingEnd ℂ (z.ofLp j)) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, hnorm]
    push_cast
    field_simp [hzn.ne']
  have hle : ‖z‖ ^ 2 ≤ ‖(toRectMatrix (p + 1) q
      ((splitFirstRowMeasEquiv p q).symm (z, Y))).toEuclideanLin v‖ ^ 2 := by
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
    have h0le := Finset.single_le_sum (f := fun i : Fin (p + 1) ↦
        ‖((toRectMatrix (p + 1) q ((splitFirstRowMeasEquiv p q).symm (z, Y))).toEuclideanLin
          v).ofLp i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (p + 1)))
    rw [hrow0, Complex.norm_real, Real.norm_of_nonneg hzn.le] at h0le
    exact h0le
  have hsq_lt : ‖z‖ ^ 2 < 1 :=
    lt_of_le_of_lt hle (by nlinarith [norm_nonneg ((toRectMatrix (p + 1) q
      ((splitFirstRowMeasEquiv p q).symm (z, Y))).toEuclideanLin v)])
  nlinarith

end RowSplitting

/-! ### 3. General $(p, q)$ Hua Matrix-Ball Integral and Euclidean Volume -/

section HuaIntegral

private lemma volume_euclideanSpace_empty {ι : Type*} [Fintype ι] [IsEmpty ι] :
    (volume : Measure (EuclideanSpace ℂ ι)) Set.univ = 1 := by
  let e : EuclideanSpace ℂ ι ≃ᵐ (ι → ℂ) := (MeasurableEquiv.toLp 2 (ι → ℂ)).symm
  have hmp := PiLp.volume_preserving_symm_measurableEquiv_toLp (F := fun _ : ι ↦ ℂ)
  have h1 : e ⁻¹' Set.univ = Set.univ := rfl
  rw [← h1, hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet,
    MeasureTheory.volume_pi, Measure.pi_empty_univ]

private lemma huaGammaRatio_succ_left (p q : ℕ) {s : ℂ}
    (hs : ((p + 1 + q : ℕ) : ℝ) - 1 < s.re) :
    huaGammaRatio (p + 1) q s = huaGammaRatio 1 q s * huaGammaRatio p q (s - 1) := by
  have hs0 : 0 < s.re := by
    have : (0 : ℝ) ≤ ((p + 1 + q : ℕ) : ℝ) - 1 := by
      simp only [Nat.cast_add, Nat.cast_one]; linarith
    linarith
  have hs_nneg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hr
    linarith
  have hG1 : Complex.Gammaℂ s ≠ 0 := Complex.Gammaℂ_ne_zero_of_not_nonpos_int hs_nneg
  have hGp : multivariateComplexGamma p (s - 1) ≠ 0 := by
    refine multivariateComplexGamma_ne_zero_of_lt_re ?_
    simp only [Complex.sub_re, Complex.one_re]
    simp only [Nat.cast_add, Nat.cast_one] at hs
    linarith
  rw [huaGammaRatio_def, huaGammaRatio_one_left, huaGammaRatio_def,
    multivariateComplexGamma_succ, multivariateComplexGamma_succ,
    show s - (q : ℂ) - 1 = (s - 1) - (q : ℂ) by ring]
  field_simp [hG1, hGp]

private lemma aestronglyMeasurableOn_rectGenericNorm_cpow (p q : ℕ) (c : ℂ) :
    AEStronglyMeasurable (fun Z : EuclideanSpace ℂ (Fin p × Fin q) ↦
        (rectGenericNorm p q Z Z) ^ c)
      (volume.restrict (contractiveMatrixBall p q)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_contractiveMatrixBall p q)
  refine (continuous_rectGenericNorm_self p q).continuousOn.cpow_const fun Z hZ ↦ ?_
  exact Complex.mem_slitPlane_iff.mpr (.inl (rectGenericNorm_pos_of_mem_contractiveMatrixBall hZ).2)

private lemma integrableOn_and_integral_contractiveMatrixBall_aux (p : ℕ) :
    ∀ q : ℕ, ∀ s : ℂ, ((p + q : ℕ) : ℝ) - 1 < s.re →
      IntegrableOn (fun Z : EuclideanSpace ℂ (Fin p × Fin q) ↦
          (rectGenericNorm p q Z Z) ^ (s - (p : ℂ) - (q : ℂ)))
        (contractiveMatrixBall p q) volume ∧
      ∫ Z in contractiveMatrixBall p q,
          (rectGenericNorm p q Z Z) ^ (s - (p : ℂ) - (q : ℂ)) =
        (2 : ℂ) ^ (-((p * q : ℕ) : ℂ)) * huaGammaRatio p q s := by
  induction p with
  | zero =>
    intro q s _
    have huniv : contractiveMatrixBall 0 q = Set.univ := by
      ext Z
      simp only [mem_contractiveMatrixBall_iff, Set.mem_univ, iff_true]
      have h1 : (1 - toRectMatrix 0 q Z * (toRectMatrix 0 q Z)ᴴ : Matrix (Fin 0) (Fin 0) ℂ) = 1 :=
        by ext i; exact Fin.elim0 i
      rw [h1]
      exact Matrix.PosDef.one
    have hnorm1 : ∀ Z : EuclideanSpace ℂ (Fin 0 × Fin q), rectGenericNorm 0 q Z Z = 1 := fun Z ↦ by
      rw [rectGenericNorm_def]
      exact Matrix.det_isEmpty
    have hvol : (volume : Measure (EuclideanSpace ℂ (Fin 0 × Fin q))) Set.univ = 1 :=
      volume_euclideanSpace_empty
    simp_rw [hnorm1, Complex.one_cpow, huniv]
    refine ⟨integrableOn_const (hs := by rw [hvol]; simp), ?_⟩
    rw [setIntegral_const, Measure.real, hvol, ENNReal.toReal_one]
    simp [huaGammaRatio_zero_left]
  | succ p ih =>
    intro q s hs
    cases q with
    | zero =>
      have huniv : contractiveMatrixBall (p + 1) 0 = Set.univ := by
        ext Z
        simp only [mem_contractiveMatrixBall_iff, Set.mem_univ, iff_true]
        have hmul : toRectMatrix (p + 1) 0 Z * (toRectMatrix (p + 1) 0 Z)ᴴ = 0 := by
          ext i j; simp [Matrix.mul_apply]
        rw [hmul, sub_zero]
        exact Matrix.PosDef.one
      have hnorm1 : ∀ Z : EuclideanSpace ℂ (Fin (p + 1) × Fin 0),
          rectGenericNorm (p + 1) 0 Z Z = 1 := fun Z ↦ by
        rw [rectGenericNorm_def]
        have hmul : toRectMatrix (p + 1) 0 Z * (toRectMatrix (p + 1) 0 Z)ᴴ = 0 := by
          ext i j; simp [Matrix.mul_apply]
        rw [hmul, sub_zero, Matrix.det_one]
      have hvol : (volume : Measure (EuclideanSpace ℂ (Fin (p + 1) × Fin 0))) Set.univ = 1 :=
        volume_euclideanSpace_empty
      have hG : multivariateComplexGamma (p + 1) s ≠ 0 :=
        multivariateComplexGamma_ne_zero_of_lt_re (by simpa using hs)
      simp_rw [hnorm1, Complex.one_cpow, huniv]
      refine ⟨integrableOn_const (hs := by rw [hvol]; simp), ?_⟩
      rw [setIntegral_const, Measure.real, hvol, ENNReal.toReal_one, huaGammaRatio_zero_right hG]
      simp
    | succ q' =>
      classical
      set q := q' + 1
      have hs_ball : ((q : ℕ) : ℝ) < s.re := by
        simp only [Nat.cast_add, Nat.cast_one] at hs ⊢
        linarith
      have hs_sub : ((p + q : ℕ) : ℝ) - 1 < (s - 1).re := by
        simp only [Complex.sub_re, Complex.one_re, Nat.cast_add, Nat.cast_one] at hs ⊢
        linarith
      obtain ⟨hint_p, heq_p⟩ := ih q (s - 1) hs_sub
      have hint_ball := integrableOn_unitBall_genericNorm (q := q) hs_ball
      have heq_ball := integral_unitBall_genericNorm (q := q) hs_ball
      let e := splitFirstRowMeasEquiv p q
      let f : EuclideanSpace ℂ (Fin (p + 1) × Fin q) → ℂ := fun Z ↦
        (rectGenericNorm (p + 1) q Z Z) ^ (s - ((p + 1 : ℕ) : ℂ) - (q : ℂ))
      let fp : EuclideanSpace ℂ (Fin p × Fin q) → ℂ := fun X ↦
        (rectGenericNorm p q X X) ^ ((s - 1) - (p : ℂ) - (q : ℂ))
      let f1 : EuclideanSpace ℂ (Fin q) → ℂ := fun z ↦
        (Complex.unitBallGenericNorm z z) ^ (s - (q : ℂ) - 1)
      let S := e '' contractiveMatrixBall (p + 1) q
      let g : EuclideanSpace ℂ (Fin q) × EuclideanSpace ℂ (Fin p × Fin q) → ℂ :=
        Set.indicator S (fun zy ↦ f (e.symm zy))
      have he_mp := measurePreserving_splitFirstRowMeasEquiv p q
      have hpre : e.symm ⁻¹' contractiveMatrixBall (p + 1) q = S := by
        ext zy
        refine ⟨fun h ↦ ⟨e.symm zy, h, e.apply_symm_apply zy⟩, ?_⟩
        rintro ⟨w, hw, hwe⟩
        rw [Set.mem_preimage, ← hwe, e.symm_apply_apply]
        exact hw
      have hS_meas : MeasurableSet S := by
        rw [← hpre]
        exact (measurableSet_contractiveMatrixBall (p + 1) q).preimage e.symm.measurable
      have hf_aesm : AEStronglyMeasurable f (volume.restrict (contractiveMatrixBall (p + 1) q)) :=
        aestronglyMeasurableOn_rectGenericNorm_cpow (p + 1) q _
      have hg_S_aesm : AEStronglyMeasurable (f ∘ e.symm) (volume.restrict S) := by
        have hqmp : QuasiMeasurePreserving e.symm (volume.restrict S)
            (volume.restrict (contractiveMatrixBall (p + 1) q)) := by
          rw [← hpre]
          exact
            (he_mp.symm.restrict_preimage_emb e.symm.measurableEmbedding _).quasiMeasurePreserving
        exact hf_aesm.comp_quasiMeasurePreserving hqmp
      have hg_aesm : AEStronglyMeasurable g volume :=
        (aestronglyMeasurable_indicator_iff hS_meas).mpr hg_S_aesm
      have hg_eq : ∀ z Y, g (z, Y) =
          if hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1 then
            if ((rightMulSqrtEquiv p hz).symm Y) ∈ contractiveMatrixBall p q then
              ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (s - ((p + 1 : ℕ) : ℂ) - (q : ℂ)) *
                fp ((rightMulSqrtEquiv p hz).symm Y)
            else 0
          else 0 := by
        intro z Y
        dsimp only [g]
        by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1
        · simp only [hz, ↓reduceDIte]
          split_ifs with hX
          · set X := (rightMulSqrtEquiv p hz).symm Y
            have hYX : rightMulSqrtEquiv p hz X = Y := (rightMulSqrtEquiv p hz).apply_symm_apply Y
            have hmem_S : (z, Y) ∈ S := by
              have hp0 : (z, Y) ∈ S ↔ e.symm (z, Y) ∈ contractiveMatrixBall (p + 1) q := by
                rw [← hpre]; rfl
              rw [hp0, ← hYX]
              exact (mem_contractiveMatrixBall_splitFirstRow_iff p hz X).mpr hX
            rw [Set.indicator_of_mem hmem_S]
            dsimp only [f, fp]
            rw [← hYX, det_one_sub_splitFirstRow_rightMulSqrt p hz X]
            have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by
              rw [Metric.mem_ball, dist_zero_right] at hz
              nlinarith [norm_nonneg z]
            have hNX := rectGenericNorm_pos_of_mem_contractiveMatrixBall hX
            have hNX_eq : rectGenericNorm p q X X = ((rectGenericNorm p q X X).re : ℂ) :=
              Complex.ext rfl hNX.1
            rw [hNX_eq, Complex.mul_cpow_ofReal_nonneg h1z hNX.2.le, ← hNX_eq,
              show s - ((p + 1 : ℕ) : ℂ) - (q : ℂ) = (s - 1) - (p : ℂ) - (q : ℂ) by
                push_cast; ring]
          · have hnot_S : (z, Y) ∉ S := fun hmem ↦ by
              have hp0 : e.symm (z, Y) ∈ contractiveMatrixBall (p + 1) q := by
                rwa [← hpre] at hmem
              have hYX : rightMulSqrtEquiv p hz ((rightMulSqrtEquiv p hz).symm Y) = Y :=
                (rightMulSqrtEquiv p hz).apply_symm_apply Y
              rw [← hYX] at hp0
              exact hX ((mem_contractiveMatrixBall_splitFirstRow_iff p hz _).mp hp0)
            rw [Set.indicator_of_notMem hnot_S]
        · simp only [hz, ↓reduceDIte]
          rw [Set.indicator_of_notMem]
          intro hmem
          have hp0 : e.symm (z, Y) ∈ contractiveMatrixBall (p + 1) q := by
            rwa [← hpre] at hmem
          exact hz (fst_mem_ball_of_splitFirstRow_mem_contractiveMatrixBall p hp0)
      have hfp_aem : AEMeasurable (Set.indicator (contractiveMatrixBall p q) fun X ↦ ‖fp X‖ₑ)
          volume :=
        ((aestronglyMeasurable_indicator_iff (measurableSet_contractiveMatrixBall p q)).mpr
          (aestronglyMeasurableOn_rectGenericNorm_cpow p q ((s - 1) - (p : ℂ) -
            (q : ℂ)))).eNorm.congr
            (Filter.Eventually.of_forall fun X ↦ by
              by_cases hX : X ∈ contractiveMatrixBall p q <;> simp [fp, hX])
      have hfib_lint : ∀ z : EuclideanSpace ℂ (Fin q),
          ∫⁻ Y : EuclideanSpace ℂ (Fin p × Fin q), ‖g (z, Y)‖ₑ ∂volume =
            Set.indicator (Metric.ball 0 1)
              (fun w ↦ ‖f1 w‖ₑ *
                ∫⁻ X in contractiveMatrixBall p q, ‖fp X‖ₑ ∂volume) z := by
        intro z
        by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1
        · rw [Set.indicator_of_mem hz]
          have h1z : 0 < 1 - ‖z‖ ^ 2 := by
            rw [Metric.mem_ball, dist_zero_right] at hz
            nlinarith [norm_nonneg z]
          let T := rightMulSqrtEquiv p hz
          have hfun_eq : (fun Y ↦ ‖g (z, Y)‖ₑ) =
              fun Y ↦ ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (s - ((p + 1 : ℕ) : ℂ) - (q : ℂ))‖ₑ *
                (Set.indicator (contractiveMatrixBall p q) (fun X ↦ ‖fp X‖ₑ) (T.symm Y)) := by
            ext Y
            rw [hg_eq z Y]
            simp only [hz, ↓reduceDIte]
            split_ifs with hX
            · rw [Set.indicator_of_mem hX, eNorm_mul]
            · rw [Set.indicator_of_notMem hX, eNorm_zero, mul_zero]
          rw [hfun_eq]
          conv_lhs => rw [volume_eq_smul_map_rightMulSqrtEquiv p hz]
          rw [lintegral_smul_measure]
          have hT_meas : Measurable T := T.toLinearMap.continuous_of_finiteDimensional.measurable
          have hTs_meas : Measurable T.symm :=
            T.symm.toLinearMap.continuous_of_finiteDimensional.measurable
          have hT_mp : QuasiMeasurePreserving T.symm (Measure.map T volume) volume := by
            refine ⟨hTs_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
            rw [Measure.map_apply hTs_meas hA, Measure.map_apply hT_meas (hTs_meas hA)]
            have hinv : T ⁻¹' (T.symm ⁻¹' A) = A := by ext X; simp
            rwa [hinv]
          have hT_aem : AEMeasurable (fun Y : EuclideanSpace ℂ (Fin p × Fin q) ↦
              ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (s - ((p + 1 : ℕ) : ℂ) - (q : ℂ))‖ₑ *
                Set.indicator (contractiveMatrixBall p q) (fun X ↦ ‖fp X‖ₑ) (T.symm Y))
              (Measure.map T volume) :=
            (hfp_aem.comp_quasiMeasurePreserving hT_mp).const_mul _
          rw [lintegral_map' hT_aem hT_meas.aemeasurable]
          simp_rw [LinearEquiv.symm_apply_apply]
          rw [smul_eq_mul, lintegral_const_mul'' _ hfp_aem,
            ← lintegral_indicator (measurableSet_contractiveMatrixBall p q), ← mul_assoc]
          congr 1
          have hexp1 : ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (s - ((p + 1 : ℕ) : ℂ) - (q : ℂ))‖ₑ =
              ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s.re - p - 1 - q)) := by
            rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
              Complex.norm_cpow_eq_rpow_re_of_pos h1z]
            simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.natCast_re,
              Nat.cast_add, Nat.cast_one]
            congr 1; ring
          have hexp2 : ‖f1 z‖ₑ = ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s.re - q - 1)) := by
            dsimp only [f1]
            rw [unitBallGenericNorm_self_eq, show (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) =
                ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
              eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
              Complex.norm_cpow_eq_rpow_re_of_pos h1z]
            simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
          rw [hexp1, hexp2, ← ENNReal.ofReal_mul (pow_nonneg h1z.le p),
            ← Real.rpow_natCast (1 - ‖z‖ ^ 2) p, ← Real.rpow_add h1z]
          congr 2; ring
        · rw [Set.indicator_of_notMem hz]
          have h0 : ∀ Y, ‖g (z, Y)‖ₑ = 0 := fun Y ↦ by
            rw [hg_eq z Y]
            simp only [hz, ↓reduceDIte, eNorm_zero]
          simp_rw [h0, lintegral_zero]
      have hvol_prod : (volume : Measure (EuclideanSpace ℂ (Fin q) ×
          EuclideanSpace ℂ (Fin p × Fin q))) = volume.prod volume :=
        Measure.volume_eq_prod _ _
      have htot_lt : (∫⁻ zy, ‖g zy‖ₑ ∂volume) < ⊤ := by
        rw [hvol_prod, lintegral_prod _ (hvol_prod ▸ hg_aesm).eNorm]
        simp_rw [hfib_lint]
        have hf1_aem : AEMeasurable (fun z : EuclideanSpace ℂ (Fin q) ↦ ‖f1 z‖ₑ)
            (volume.restrict (Metric.ball 0 1)) := hint_ball.1.eNorm
        have hI1 : (∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1, ‖f1 z‖ₑ) < ⊤ :=
          hint_ball.2
        have hIp : (∫⁻ X in contractiveMatrixBall p q, ‖fp X‖ₑ) < ⊤ := hint_p.2
        rw [lintegral_indicator measurableSet_ball, lintegral_mul_const'' _ hf1_aem]
        exact ENNReal.mul_lt_top hI1 hIp
      have hg_int : Integrable g volume := ⟨hg_aesm, htot_lt⟩
      have hf_int_S : IntegrableOn (f ∘ e.symm) S volume :=
        (integrable_indicator_iff hS_meas).mp hg_int
      have hf_int : IntegrableOn f (contractiveMatrixBall (p + 1) q) volume :=
        (he_mp.symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mp
          (by rw [hpre]; exact hf_int_S)
      refine ⟨hf_int, ?_⟩
      have hint_eq : ∫ Z in contractiveMatrixBall (p + 1) q, f Z = ∫ zy, g zy := by
        have hind : ∫ zy, g zy = ∫ zy in S, f (e.symm zy) := integral_indicator hS_meas
        rw [hind, ← hpre, he_mp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding f _]
      have hg_int_prod : Integrable g (volume.prod volume) := hvol_prod ▸ hg_int
      rw [hint_eq, show (∫ zy, g zy) = ∫ zy, g zy ∂(volume.prod volume) by rw [hvol_prod],
        integral_prod g hg_int_prod]
      have hfib_int : ∀ z : EuclideanSpace ℂ (Fin q),
          ∫ Y : EuclideanSpace ℂ (Fin p × Fin q), g (z, Y) ∂volume =
            Set.indicator (Metric.ball 0 1) (fun w ↦ f1 w * ∫ X in contractiveMatrixBall p q,
              fp X) z := by
        intro z
        by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1
        · rw [Set.indicator_of_mem hz]
          have h1z : 0 < 1 - ‖z‖ ^ 2 := by
            rw [Metric.mem_ball, dist_zero_right] at hz
            nlinarith [norm_nonneg z]
          let T := rightMulSqrtEquiv p hz
          have hfun_eq : (fun Y ↦ g (z, Y)) =
              fun Y ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (s - ((p + 1 : ℕ) : ℂ) - (q : ℂ)) *
                Set.indicator (contractiveMatrixBall p q) fp (T.symm Y) := by
            ext Y
            rw [hg_eq z Y]
            simp only [hz, ↓reduceDIte]
            split_ifs with hX
            · rw [Set.indicator_of_mem hX]
            · rw [Set.indicator_of_notMem hX, mul_zero]
          rw [hfun_eq]
          conv_lhs => rw [volume_eq_smul_map_rightMulSqrtEquiv p hz]
          rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg h1z.le p)]
          have hT_meas : Measurable T := T.toLinearMap.continuous_of_finiteDimensional.measurable
          have hTs_meas : Measurable T.symm :=
            T.symm.toLinearMap.continuous_of_finiteDimensional.measurable
          have hT_mp : QuasiMeasurePreserving T.symm (Measure.map T volume) volume := by
            refine ⟨hTs_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
            rw [Measure.map_apply hTs_meas hA, Measure.map_apply hT_meas (hTs_meas hA)]
            have hinv : T ⁻¹' (T.symm ⁻¹' A) = A := by ext X; simp
            rwa [hinv]
          have hfp_ind_aesm : AEStronglyMeasurable
              (Set.indicator (contractiveMatrixBall p q) fp) volume :=
            (aestronglyMeasurable_indicator_iff (measurableSet_contractiveMatrixBall p q)).mpr
              (aestronglyMeasurableOn_rectGenericNorm_cpow p q ((s - 1) - (p : ℂ) - (q : ℂ)))
          have hT_aesm : AEStronglyMeasurable (fun Y : EuclideanSpace ℂ (Fin p × Fin q) ↦
              ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (s - ((p + 1 : ℕ) : ℂ) - (q : ℂ)) *
                Set.indicator (contractiveMatrixBall p q) fp (T.symm Y))
              (Measure.map T volume) :=
            (hfp_ind_aesm.comp_quasiMeasurePreserving hT_mp).const_mul _
          rw [integral_map hT_meas.aemeasurable hT_aesm]
          simp_rw [LinearEquiv.symm_apply_apply]
          rw [integral_const_mul, integral_indicator (measurableSet_contractiveMatrixBall p q),
            Complex.real_smul, ← mul_assoc]
          congr 1
          dsimp only [f1]
          rw [unitBallGenericNorm_self_eq, show (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) =
              ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_pow, ← Complex.cpow_natCast ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) p,
            ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h1z.ne')]
          congr 1
          push_cast; ring
        · rw [Set.indicator_of_notMem hz]
          have h0 : ∀ Y, g (z, Y) = 0 := fun Y ↦ by
            rw [hg_eq z Y]
            simp only [hz, ↓reduceDIte]
          simp_rw [h0, integral_zero]
      simp_rw [hfib_int]
      rw [integral_indicator measurableSet_ball]
      simp_rw [integral_mul_const]
      rw [heq_ball, heq_p]
      calc ((2 : ℂ) ^ (-(q : ℂ)) * huaGammaRatio 1 q s) *
            ((2 : ℂ) ^ (-(p * q : ℕ) : ℂ) * huaGammaRatio p q (s - 1))
          = ((2 : ℂ) ^ (-(q : ℂ)) * (2 : ℂ) ^ (-(p * q : ℕ) : ℂ)) *
              (huaGammaRatio 1 q s * huaGammaRatio p q (s - 1)) := by ring
        _ = (2 : ℂ) ^ (-(((p + 1) * q : ℕ) : ℂ)) * huaGammaRatio (p + 1) q s := by
            rw [← huaGammaRatio_succ_left p q hs,
              ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
            congr 2
            push_cast; ring

/-- Integrability of `det(1 - Z Z^*) ^ (s - p - q)` on `contractiveMatrixBall p q` for
`Re(s) > p + q - 1`. -/
theorem integrableOn_contractiveMatrixBall_genericNorm {p q : ℕ} {s : ℂ}
    (hs : ((p + q : ℕ) : ℝ) - 1 < s.re) :
    IntegrableOn (fun Z : EuclideanSpace ℂ (Fin p × Fin q) ↦
        (rectGenericNorm p q Z Z) ^ (s - (p : ℂ) - (q : ℂ)))
      (contractiveMatrixBall p q) volume :=
  (integrableOn_and_integral_contractiveMatrixBall_aux p q s hs).1

/-- **General $(p, q)$ Hua matrix-ball zeta integral**: for all $p, q \in \mathbb{N}$ and
$\mathrm{Re}(s) > p + q - 1$,
$$\int_{I_{p, q}} \det(1 - Z Z^*)^{s - p - q}\,dZ
= 2^{-p q}\,\mathrm{huaGammaRatio}\ p\ q\ s.$$ -/
theorem integral_contractiveMatrixBall_genericNorm {p q : ℕ} {s : ℂ}
    (hs : ((p + q : ℕ) : ℝ) - 1 < s.re) :
    ∫ Z in contractiveMatrixBall p q,
        (rectGenericNorm p q Z Z) ^ (s - (p : ℂ) - (q : ℂ)) =
      (2 : ℂ) ^ (-((p * q : ℕ) : ℂ)) * huaGammaRatio p q s :=
  (integrableOn_and_integral_contractiveMatrixBall_aux p q s hs).2

/-- Self-dual Lebesgue measure normalization `(2 ^ (p * q)) • volume` cancels the $2^{-p q}$ factor
in the general Hua matrix-ball integral. -/
theorem integral_contractiveMatrixBall_genericNorm_selfDual {p q : ℕ} {s : ℂ}
    (hs : ((p + q : ℕ) : ℝ) - 1 < s.re) :
    ∫ Z in contractiveMatrixBall p q,
        (rectGenericNorm p q Z Z) ^ (s - (p : ℂ) - (q : ℂ))
        ∂(((2 : ℝ≥0∞) ^ (p * q)) • volume) =
      huaGammaRatio p q s := by
  rw [Measure.restrict_smul, integral_smul_measure,
    integral_contractiveMatrixBall_genericNorm hs, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hpow : (((2 : ℝ) ^ (p * q) : ℝ) : ℂ) * (2 : ℂ) ^ (-((p * q : ℕ) : ℂ)) = 1 := by
    rw [Complex.cpow_neg, Complex.cpow_natCast]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero (p * q) (by norm_num : (2 : ℂ) ≠ 0))
  rw [Complex.real_smul, ← mul_assoc, hpow, one_mul]

/-- **Exact Euclidean volume of $I_{p, q}$**:
$$\mathrm{vol}_{\mathbb{R}}(I_{p, q}) = \pi^{p q} \frac{\prod_{i=0}^{p-1} i!}{\prod_{i=0}^{p-1}
(q + i)!}.$$ -/
theorem volumeReal_contractiveMatrixBall (p q : ℕ) :
    volume.real (contractiveMatrixBall p q) =
      Real.pi ^ (p * q) * (∏ i : Fin p, (Nat.factorial i.1 : ℝ)) /
        (∏ i : Fin p, (Nat.factorial (q + i.1) : ℝ)) := by
  have hs : ((p + q : ℕ) : ℝ) - 1 < ((p + q : ℕ) : ℂ).re := by simp
  have hint := integral_contractiveMatrixBall_genericNorm (p := p) (q := q) hs
  have hzero :
      (fun Z : EuclideanSpace ℂ (Fin p × Fin q) ↦
        (rectGenericNorm p q Z Z) ^ (((p + q : ℕ) : ℂ) - (p : ℂ) - (q : ℂ))) =
      fun _ ↦ 1 := funext fun Z ↦ by
    rw [show ((p + q : ℕ) : ℂ) - (p : ℂ) - (q : ℂ) = 0 by push_cast; ring, Complex.cpow_zero]
  have h1 : (∫ Z in contractiveMatrixBall p q,
        (rectGenericNorm p q Z Z) ^ (((p + q : ℕ) : ℂ) - (p : ℂ) - (q : ℂ))) =
      (volume.real (contractiveMatrixBall p q) : ℂ) := by
    rw [hzero, setIntegral_const, Complex.real_smul, mul_one]
  have hden : (∏ i : Fin p, Complex.Gamma (((p + q : ℕ) : ℂ) - (i : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Nat.cast_add]
    have hi : (i.1 : ℝ) < p := Nat.cast_lt.mpr i.2
    linarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
  rw [h1, huaGammaRatio_eq_pi_mul_gamma hden] at hint
  have hnum_fac : (∏ i : Fin p, Complex.Gamma (((p + q : ℕ) : ℂ) - (q : ℂ) - (i : ℂ))) =
      ((∏ i : Fin p, (Nat.factorial i.1 : ℝ) : ℝ) : ℂ) := by
    rw [← Equiv.prod_comp Fin.revPerm]
    simp only [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : ((p + q : ℕ) : ℂ) - (q : ℂ) - ((Fin.revPerm i : Fin p) : ℂ) =
        ((i.1 : ℕ) : ℂ) + 1 := by
      change ((p + q : ℕ) : ℂ) - (q : ℂ) - ((Fin.rev i : Fin p) : ℂ) = _
      rw [Fin.val_rev]
      have hle : i.1 + 1 ≤ p := i.2
      push_cast [Nat.cast_sub hle]
      ring
    rw [hi, Complex.Gamma_nat_eq_factorial]
    simp
  have hden_fac : (∏ i : Fin p, Complex.Gamma (((p + q : ℕ) : ℂ) - (i : ℂ))) =
      ((∏ i : Fin p, (Nat.factorial (q + i.1) : ℝ) : ℝ) : ℂ) := by
    rw [← Equiv.prod_comp Fin.revPerm]
    simp only [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : ((p + q : ℕ) : ℂ) - ((Fin.revPerm i : Fin p) : ℂ) =
        ((q + i.1 : ℕ) : ℂ) + 1 := by
      change ((p + q : ℕ) : ℂ) - ((Fin.rev i : Fin p) : ℂ) = _
      rw [Fin.val_rev]
      have hle : i.1 + 1 ≤ p := i.2
      push_cast [Nat.cast_sub hle]
      ring
    rw [hi, Complex.Gamma_nat_eq_factorial]
    simp
  rw [hnum_fac, hden_fac, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div] at hint
  exact Complex.ofReal_injective hint

/-- **Rank-one $\mathrm{U}(1, 1)$ Hua integral**: for every $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 0$,
$$\int_{|z| < 1} (1 - |z|^2)^{s - 1}\,dz
= 2^{-1}\,\frac{\Gamma_{\mathbb{C}}(s)}{\Gamma_{\mathbb{C}}(s + 1)}
= \frac{\pi}{s}.$$ -/
theorem integral_unitBall_dimOne_eq_pi_div {s : ℂ} (hs : 0 < s.re) :
    ∫ Z in Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1,
        (Complex.unitBallGenericNorm Z Z) ^ (s - 1) =
      (Real.pi : ℂ) / s := by
  have hs1 : ((1 : ℕ) : ℝ) < (s + 1).re := by simp; linarith
  have hint := integral_unitBall_genericNorm (q := 1) (s := s + 1) hs1
  have hneq : ∀ n : ℕ, (s + 1) - 1 ≠ -(n : ℂ) := fun n heq ↦ by
    rw [add_sub_cancel_right] at heq
    have hre := congrArg Complex.re heq
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hgam := huaGammaRatio_one_one (s := s + 1) hneq
  rw [show (s + 1) - ((1 : ℕ) : ℂ) - 1 = s - 1 by push_cast; ring,
    show (2 : ℂ) ^ (-((1 : ℕ) : ℂ)) = (2 : ℂ)⁻¹ by simp [Complex.cpow_neg_one],
    hgam, show (s + 1) - 1 = s by ring] at hint
  rw [hint]
  ring

/-- **Rank-two $2 \times 2$ Hermitian matrix-ball Hua integral**: for every $s \in \mathbb{C}$
with $\mathrm{Re}(s) > 3$,
$$\int_{I_{2, 2}} \det(1 - Z Z^*)^{s - 4}\,dZ
= 2^{-4}\,\mathrm{huaGammaRatio}\ 2\ 2\ s
= \pi^4\,\frac{\Gamma(s - 2)\,\Gamma(s - 3)}{\Gamma(s)\,\Gamma(s - 1)}.$$ -/
theorem integral_matrixTwoBall_genericNorm {s : ℂ} (hs : (3 : ℝ) < s.re) :
    ∫ Z in Complex.matrixTwoBall, (Complex.matrixTwoGenericNorm Z Z) ^ (s - 4) =
      (2 : ℂ) ^ (-(4 : ℂ)) * huaGammaRatio 2 2 s ∧
    ∫ Z in Complex.matrixTwoBall, (Complex.matrixTwoGenericNorm Z Z) ^ (s - 4) =
      (Real.pi : ℂ) ^ 4 * (Complex.Gamma (s - 2) * Complex.Gamma (s - 3)) /
        (Complex.Gamma s * Complex.Gamma (s - 1)) := by
  have hs22 : ((2 + 2 : ℕ) : ℝ) - 1 < s.re := by norm_num; exact hs
  have hint := integral_contractiveMatrixBall_genericNorm (p := 2) (q := 2) (s := s) hs22
  have hpow : ∀ Z : EuclideanSpace ℂ (Fin 2 × Fin 2),
      (rectGenericNorm 2 2 Z Z) ^ (s - ((2 : ℕ) : ℂ) - ((2 : ℕ) : ℂ)) =
        (Complex.matrixTwoGenericNorm Z Z) ^ (s - 4) := fun Z ↦ by
    rw [rectGenericNorm_two_two_eq_matrixTwoGenericNorm]
    congr 1
    push_cast
    ring
  simp_rw [hpow, contractiveMatrixBall_two_two_eq_matrixTwoBall] at hint
  refine ⟨by simpa only [show (-((2 * 2 : ℕ) : ℂ)) = -(4 : ℂ) by norm_num] using hint, ?_⟩
  have hden : (∏ i : Fin 2, Complex.Gamma (s - (i : ℂ))) ≠ 0 := by
    rw [Fin.prod_univ_two]
    refine mul_ne_zero
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hpi := huaGammaRatio_eq_pi_mul_gamma (p := 2) (q := 2) (s := s) hden
  rw [hint, hpi, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
  rw [show s - 2 - 1 = s - 3 by ring, show (2 * 2 : ℕ) = 4 by rfl]

/-- **Rank-2 $2 \times 2$ matrix-ball witness**: identifies `contractiveMatrixBall 2 2` with
`Complex.matrixTwoBall`, evaluates its exact Euclidean volume `π^4 / 12`, and computes the Hua
generic-norm integral `∫ Z in Complex.matrixTwoBall, Complex.matrixTwoGenericNorm Z Z =
  π^4 / 72`. -/
theorem witness_matrixTwoBall_hua_integral :
    contractiveMatrixBall 2 2 = Complex.matrixTwoBall ∧
    volume.real Complex.matrixTwoBall = Real.pi ^ 4 / 12 ∧
    ∫ Z in Complex.matrixTwoBall, Complex.matrixTwoGenericNorm Z Z =
      (Real.pi : ℂ) ^ 4 / 72 := by
  refine ⟨contractiveMatrixBall_two_two_eq_matrixTwoBall, ?_, ?_⟩
  · rw [← contractiveMatrixBall_two_two_eq_matrixTwoBall, volumeReal_contractiveMatrixBall]
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num [Nat.factorial]
  · have hs : ((2 + 2 : ℕ) : ℝ) - 1 < (5 : ℂ).re := by norm_num
    have hint := integral_contractiveMatrixBall_genericNorm (p := 2) (q := 2) (s := 5) hs
    have hpow : ∀ Z : EuclideanSpace ℂ (Fin 2 × Fin 2),
        (rectGenericNorm 2 2 Z Z) ^ ((5 : ℂ) - ((2 : ℕ) : ℂ) - ((2 : ℕ) : ℂ)) =
          Complex.matrixTwoGenericNorm Z Z := fun Z ↦ by
      rw [rectGenericNorm_two_two_eq_matrixTwoGenericNorm,
        show (5 : ℂ) - ((2 : ℕ) : ℂ) - ((2 : ℕ) : ℂ) = 1 by norm_num, Complex.cpow_one]
    simp_rw [hpow, contractiveMatrixBall_two_two_eq_matrixTwoBall] at hint
    rw [hint]
    have hden : (∏ i : Fin 2, Complex.Gamma ((5 : ℂ) - (i : ℂ))) ≠ 0 := by
      rw [Fin.prod_univ_two]
      refine mul_ne_zero ?_ ?_ <;> refine Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    rw [huaGammaRatio_eq_pi_mul_gamma hden, Fin.prod_univ_two, Fin.prod_univ_two]
    have hG3 : Complex.Gamma ((5 : ℂ) - ((2 : ℕ) : ℂ) - ((0 : Fin 2) : ℂ)) = (2 : ℂ) := by
      rw [show (5 : ℂ) - ((2 : ℕ) : ℂ) - ((0 : Fin 2) : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num,
        Complex.Gamma_nat_eq_factorial]
      norm_num
    have hG2 : Complex.Gamma ((5 : ℂ) - ((2 : ℕ) : ℂ) - ((1 : Fin 2) : ℂ)) = (1 : ℂ) := by
      rw [show (5 : ℂ) - ((2 : ℕ) : ℂ) - ((1 : Fin 2) : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num,
        Complex.Gamma_nat_eq_factorial]
      norm_num
    have hG5 : Complex.Gamma ((5 : ℂ) - ((0 : Fin 2) : ℂ)) = (24 : ℂ) := by
      rw [show (5 : ℂ) - ((0 : Fin 2) : ℂ) = ((4 : ℕ) : ℂ) + 1 by norm_num,
        Complex.Gamma_nat_eq_factorial]
      norm_num
    have hG4 : Complex.Gamma ((5 : ℂ) - ((1 : Fin 2) : ℂ)) = (6 : ℂ) := by
      rw [show (5 : ℂ) - ((1 : Fin 2) : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num,
        Complex.Gamma_nat_eq_factorial]
      norm_num
    rw [hG3, hG2, hG5, hG4]
    ring

end HuaIntegral

end

end ArchimedeanDoubling
