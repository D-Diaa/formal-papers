module

public import PaperLib.Analysis.ReproducingKernel.NevanlinnaPick
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.InnerProductSpace.ContractiveExtension
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Quiggin's Multiplier Extension Theorem for One-Positive-Square Kernels

One-positive-square kernels (`IsOnePositiveSquareKernel`), the rescaled Schur-complement /
Kolmogorov factorization lemma (`posSemidef_one_sub_inv_rescaled`), the finite-subset and global
Quiggin multiplier extension theorems on arbitrary scalar positive-semidefinite kernels and on
complex scalar reproducing kernel Hilbert spaces, and concrete Drury--Arveson and Bergman
witnesses.

## Main declarations

- One-positive-square kernels (`PaperLib.RKHS`): `IsOnePositiveSquareKernel`,
  `isOnePositiveSquareKernel_def`, `isOnePositiveSquareKernel_iff`,
  `isOnePositiveSquareKernel_of_rankOne_sub`, `rescaledKernel`,
  `posSemidef_one_sub_inv_rescaled`, `isNormalizedCompleteNPKernel_rescaledKernel`.
- Quiggin extension theorems (`PaperLib.RKHS`):
  `exists_multiplier_extension_of_posSemidef_of_isOnePositiveSquareKernel`,
  `exists_clm_extension_of_isOnePositiveSquareKernel`.
- Witnesses (`PaperLib.RKHS`): `isOnePositiveSquareKernel_druryArvesonKernel`,
  `exists_clm_extension_druryArveson`, `exists_nontrivial_druryArveson_multiplier_extension`,
  `not_isOnePositiveSquareKernel_bergman`.
-/

public noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace PaperLib.RKHS

/-! ### Spectral helpers and one-positive-square kernels -/

section SpectralHelpers

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj']
  norm_cast

private lemma star_dotProduct_eq_inner {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    star x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℂ :=
  (dotProduct_comm _ _).trans (EuclideanSpace.inner_eq_star_dotProduct x y).symm

private lemma posSemidef_of_re_dotProduct_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hre : ∀ c : Fin n → ℂ, 0 ≤ (star c ⬝ᵥ A.mulVec c).re) :
    A.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun c ↦
    Complex.nonneg_iff.mpr ⟨hre c, (hA.im_star_dotProduct_mulVec_self c).symm⟩

private lemma re_star_dotProduct_mulVec_eq_sum_eigenvalues {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : Fin n → ℂ) :
    (star c ⬝ᵥ A.mulVec c).re =
      ∑ i : Fin n, hA.eigenvalues i *
        ‖hA.eigenvectorBasis.repr (WithLp.toLp 2 c) i‖ ^ 2 := by
  let b := hA.eigenvectorBasis
  let cLp : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 c
  let yLp : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (A.mulVec c)
  have hrepr : ∀ i : Fin n, b.repr yLp i = (hA.eigenvalues i : ℂ) * b.repr cLp i := fun i ↦ by
    rw [b.repr_apply_apply, ← star_dotProduct_eq_inner]
    change star (b i).ofLp ⬝ᵥ A.mulVec c = (hA.eigenvalues i : ℂ) * b.repr cLp i
    have hmul : star (b i).ofLp ᵥ* A = star (A.mulVec (b i).ofLp) := by
      rw [Matrix.star_mulVec, hA.eq]
    rw [Matrix.dotProduct_mulVec, hmul, hA.mulVec_eigenvectorBasis i,
      RCLike.real_smul_eq_coe_smul (K := ℂ), star_smul, RCLike.star_def, RCLike.conj_ofReal,
      smul_dotProduct, smul_eq_mul, star_dotProduct_eq_inner]
    rw [b.repr_apply_apply cLp i]; rfl
  have hinner : star c ⬝ᵥ A.mulVec c =
      ∑ i : Fin n, (hA.eigenvalues i : ℂ) * (star (b.repr cLp i) * b.repr cLp i) := by
    have h0 : star c ⬝ᵥ A.mulVec c = ⟪cLp, yLp⟫_ℂ := star_dotProduct_eq_inner cLp yLp
    rw [h0, ← b.repr.inner_map_map cLp yLp, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply', hrepr i, ← Complex.star_def]
    ring
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul_self_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma exists_pos_eigenvalue_of_pos_re_dotProduct {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hc : ∃ c : Fin n → ℂ, 0 < (star c ⬝ᵥ A.mulVec c).re) :
    ∃ i : Fin n, 0 < hA.eigenvalues i := by
  obtain ⟨c, hc⟩ := hc
  by_contra hno
  push Not at hno
  have hle : (star c ⬝ᵥ A.mulVec c).re ≤ 0 := by
    rw [re_star_dotProduct_mulVec_eq_sum_eigenvalues hA c]
    exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hno i) (sq_nonneg _)
  exact absurd hc (not_lt.mpr hle)

private lemma not_card_pos_eigenvalues_le_one_of_two_pos_subspace {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (u₁ u₂ : Fin n → ℂ)
    (hpos : ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 →
      0 < (star (a • u₁ + b • u₂) ⬝ᵥ A.mulVec (a • u₁ + b • u₂)).re) :
    ¬ Fintype.card {i : Fin n // 0 < hA.eigenvalues i} ≤ 1 := by
  intro hcard
  obtain ⟨i₀, hi₀⟩ := exists_pos_eigenvalue_of_pos_re_dotProduct hA
    ⟨(1 : ℂ) • u₁ + (0 : ℂ) • u₂, hpos 1 0 (Or.inl one_ne_zero)⟩
  have hsub : Subsingleton {i : Fin n // 0 < hA.eigenvalues i} :=
    Fintype.card_le_one_iff_subsingleton.mp hcard
  have hi_uniq : ∀ i : Fin n, i ≠ i₀ → hA.eigenvalues i ≤ 0 := fun i hi ↦ by
    by_contra hgt
    push Not at hgt
    exact hi (Subtype.ext_iff.mp (hsub.elim ⟨i, hgt⟩ ⟨i₀, hi₀⟩))
  let z₁ : ℂ := hA.eigenvectorBasis.repr (WithLp.toLp 2 u₁) i₀
  let z₂ : ℂ := hA.eigenvectorBasis.repr (WithLp.toLp 2 u₂) i₀
  obtain ⟨α, β, hne, horth⟩ : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α * z₁ + β * z₂ = 0 := by
    by_cases hz₁ : z₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hz₁]⟩
    · exact ⟨-z₂, z₁, Or.inr hz₁, by ring⟩
  let c : Fin n → ℂ := α • u₁ + β • u₂
  have hrepr₀ : hA.eigenvectorBasis.repr (WithLp.toLp 2 c) i₀ = 0 := by
    have hcLp : WithLp.toLp 2 c = α • WithLp.toLp 2 u₁ + β • WithLp.toLp 2 u₂ := rfl
    rw [hcLp, map_add, map_smul, map_smul]
    simpa [z₁, z₂] using horth
  have hle : (star c ⬝ᵥ A.mulVec c).re ≤ 0 := by
    rw [re_star_dotProduct_mulVec_eq_sum_eigenvalues hA c]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hii₀ : i = i₀
    · subst hii₀; simp [hrepr₀]
    · exact mul_nonpos_of_nonpos_of_nonneg (hi_uniq i hii₀) (sq_nonneg _)
  exact absurd (hpos α β hne) (not_lt.mpr hle)

private lemma exists_gram_eq_of_posSemidef {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℂ}
    (hQ : Q.PosSemidef) :
    ∃ ξ : Fin m → EuclideanSpace ℂ (Fin m), ∀ i j : Fin m, ⟪ξ i, ξ j⟫_ℂ = Q i j := by
  let hQh := hQ.isHermitian
  let U : Matrix (Fin m) (Fin m) ℂ := (hQh.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  let ev := hQh.eigenvalues
  let ξ : Fin m → EuclideanSpace ℂ (Fin m) := fun i ↦
    WithLp.toLp 2 fun r : Fin m ↦ (Real.sqrt (ev r) : ℂ) * star (U i r)
  refine ⟨ξ, fun i j ↦ ?_⟩
  have hspec : Q = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, ev] using
      hQh.spectral_theorem
  rw [PiLp.inner_apply]
  have hsum : (∑ r : Fin m, ⟪ξ i r, ξ j r⟫_ℂ) =
      ∑ r : Fin m, U i r * (ev r : ℂ) * star (U j r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsq : (Real.sqrt (ev r) : ℂ) * (Real.sqrt (ev r) : ℂ) = (ev r : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hQ.eigenvalues_nonneg r)
    rw [RCLike.inner_apply']
    change star ((Real.sqrt (ev r) : ℂ) * star (U i r)) *
        ((Real.sqrt (ev r) : ℂ) * star (U j r)) = U i r * (ev r : ℂ) * star (U j r)
    rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
    calc (U i r * (Real.sqrt (ev r) : ℂ)) * ((Real.sqrt (ev r) : ℂ) * star (U j r))
      = U i r * ((Real.sqrt (ev r) : ℂ) * (Real.sqrt (ev r) : ℂ)) * star (U j r) := by ring
      _ = U i r * (ev r : ℂ) * star (U j r) := by rw [hsq]
  rw [hsum]
  symm
  conv_lhs => rw [hspec]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · simp [Matrix.conjTranspose_apply]
  · intro s _ hs; simp [hs]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma posSemidef_of_forall_fin_submatrix {X : Type*} {M : Matrix X X ℂ}
    (hH : ∀ x y : X, star (M y x) = M x y)
    (hsub : ∀ (n : ℕ) (y : Fin n → X) (c : Fin n → ℂ),
      0 ≤ (star c ⬝ᵥ (M.submatrix y y).mulVec c).re) :
    M.PosSemidef := by
  have hMH : M.IsHermitian := Matrix.ext fun x y ↦ hH x y
  refine ⟨hMH, fun f ↦ ?_⟩
  let n : ℕ := Fintype.card f.support
  let e : Fin n ≃ f.support := (Fintype.equivFin f.support).symm
  let y : Fin n → X := fun i ↦ (e i).1
  let c : Fin n → ℂ := fun i ↦ f (y i)
  have he1 : ∀ g : X → ℂ, (∑ x ∈ f.support, g x) = ∑ i : Fin n, g (y i) := fun g ↦ by
    rw [← Finset.sum_coe_sort f.support]
    exact (Fintype.sum_equiv e (fun i ↦ g (y i)) (fun a ↦ g a.1) fun _ ↦ rfl).symm
  have hsum : (f.sum fun x cx ↦ f.sum fun z cz ↦ star cx * M x z * cz) =
      star c ⬝ᵥ (M.submatrix y y).mulVec c := by
    simp only [Finsupp.sum, dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply]
    rw [he1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, he1]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [c, mul_assoc]
  rw [hsum, Complex.nonneg_iff]
  exact ⟨hsub n y c, ((hMH.submatrix y).im_star_dotProduct_mulVec_self c).symm⟩

private lemma posSemidef_congr_fin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (d : Fin n → ℂ) :
    (Matrix.of fun i j ↦ star (d i) * M i j * d j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_star,
      hM.isHermitian.apply i j]
    ring
  · have hsum : star c ⬝ᵥ (Matrix.of fun i j ↦ star (d i) * M i j * d j).mulVec c =
        star (fun i ↦ d i * c i) ⬝ᵥ M.mulVec (fun i ↦ d i * c i) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul]; ring
    rw [hsum]
    exact hM.dotProduct_mulVec_nonneg (fun i ↦ d i * c i)

private lemma posSemidef_congr_kernel {X : Type*} {K : X → X → ℂ}
    (hK : (Matrix.of K).PosSemidef) (d : X → ℂ) :
    (Matrix.of fun x y ↦ star (d x) * K x y * d y).PosSemidef := by
  refine posSemidef_of_forall_fin_submatrix ?_ ?_
  · intro x y
    change star (star (d y) * K y x * d x) = star (d x) * K x y * d y
    have hH : star (K y x) = K x y := hK.isHermitian.apply x y
    simp only [star_mul, star_star, hH]; ring
  · intro n y c
    have hcongr := posSemidef_congr_fin (hK.submatrix y) (d ∘ y)
    have hmat : ((Matrix.of fun a b ↦ star (d a) * K a b * d b).submatrix y y) =
        Matrix.of fun i j ↦ star (d (y i)) * ((Matrix.of K).submatrix y y) i j * d (y j) := by
      ext i j; rfl
    rw [hmat]
    exact hcongr.re_dotProduct_nonneg c

end SpectralHelpers

section OnePositiveSquare

/-- A complex kernel `k : X → X → ℂ` is a *one-positive-square kernel* (or has the one
positive square property on `k⁻¹`) if `k x y ≠ 0` everywhere, `k` is Hermitian symmetric, and
for every nonempty finite tuple `x : Fin n → X`, the reciprocal matrix
`((k (x i) (x j))⁻¹)_{i, j}` has exactly one strictly positive eigenvalue. -/
def IsOnePositiveSquareKernel {X : Type*} (k : X → X → ℂ) : Prop :=
  (∀ x y, k x y ≠ 0) ∧ (∀ x y, star (k y x) = k x y) ∧
    ∀ (n : ℕ) (_hn : 0 < n) (x : Fin n → X),
      let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (k (x i) (x j))⁻¹
      ∃ (hL : L.IsHermitian), Fintype.card {i : Fin n // 0 < hL.eigenvalues i} = 1

/-- Definitional unfolding of `PaperLib.RKHS.IsOnePositiveSquareKernel`. -/
theorem isOnePositiveSquareKernel_def {X : Type*} (k : X → X → ℂ) :
    IsOnePositiveSquareKernel k =
      ((∀ x y, k x y ≠ 0) ∧ (∀ x y, star (k y x) = k x y) ∧
        ∀ (n : ℕ) (_hn : 0 < n) (x : Fin n → X),
          let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (k (x i) (x j))⁻¹
          ∃ (hL : L.IsHermitian), Fintype.card {i : Fin n // 0 < hL.eigenvalues i} = 1) := by
  rfl

/-- Characterization of `PaperLib.RKHS.IsOnePositiveSquareKernel`. -/
theorem isOnePositiveSquareKernel_iff {X : Type*} {k : X → X → ℂ} :
    IsOnePositiveSquareKernel k ↔
      (∀ x y, k x y ≠ 0) ∧ (∀ x y, star (k y x) = k x y) ∧
        ∀ (n : ℕ) (_hn : 0 < n) (x : Fin n → X),
          ∃ (hL : (Matrix.of fun i j ↦ (k (x i) (x j))⁻¹).IsHermitian),
            Fintype.card {i : Fin n // 0 < hL.eigenvalues i} = 1 :=
  Iff.rfl

/-- Transfer `IsOnePositiveSquareKernel` across pointwise equal kernels. -/
theorem IsOnePositiveSquareKernel.congr {X : Type*} {k₁ k₂ : X → X → ℂ}
    (hk : IsOnePositiveSquareKernel k₁) (h : ∀ x y, k₁ x y = k₂ x y) :
    IsOnePositiveSquareKernel k₂ := by
  have hfun : k₁ = k₂ := funext fun x ↦ funext fun y ↦ h x y
  rwa [← hfun]

/-- Pointwise equal kernels have the same `IsOnePositiveSquareKernel` property. -/
theorem isOnePositiveSquareKernel_congr {X : Type*} {k₁ k₂ : X → X → ℂ}
    (h : ∀ x y, k₁ x y = k₂ x y) :
    IsOnePositiveSquareKernel k₁ ↔ IsOnePositiveSquareKernel k₂ :=
  ⟨fun hk ↦ hk.congr h, fun hk ↦ hk.congr fun x y ↦ (h x y).symm⟩

/-- Every one-positive-square kernel is nowhere zero. -/
theorem IsOnePositiveSquareKernel.ne_zero {X : Type*} {k : X → X → ℂ}
    (hk : IsOnePositiveSquareKernel k) (x y : X) : k x y ≠ 0 :=
  hk.1 x y

/-- Every one-positive-square kernel is Hermitian symmetric: `star (k y x) = k x y`. -/
theorem IsOnePositiveSquareKernel.conj_symm {X : Type*} {k : X → X → ℂ}
    (hk : IsOnePositiveSquareKernel k) (x y : X) : star (k y x) = k x y :=
  hk.2.1 x y

/-- Diagonal entries of a one-positive-square kernel are real. -/
theorem IsOnePositiveSquareKernel.im_diag_eq_zero {X : Type*} {k : X → X → ℂ}
    (hk : IsOnePositiveSquareKernel k) (x : X) : (k x x).im = 0 := by
  have him := congrArg Complex.im (hk.conj_symm x x)
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Diagonal entries of a one-positive-square kernel have strictly positive real part. -/
theorem IsOnePositiveSquareKernel.re_diag_pos {X : Type*} {k : X → X → ℂ}
    (hk : IsOnePositiveSquareKernel k) (x : X) : 0 < (k x x).re := by
  obtain ⟨hL, hcard⟩ := hk.2.2 1 zero_lt_one (fun _ ↦ x)
  have hpos_ev : 0 < hL.eigenvalues 0 := by
    by_contra hle
    push Not at hle
    have h0 : Fintype.card {i : Fin 1 // 0 < hL.eigenvalues i} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i] at hi; exact not_lt.mpr hle hi⟩
    omega
  have htr : (k x x)⁻¹ = (hL.eigenvalues 0 : ℂ) := by
    simpa [Matrix.trace] using hL.trace_eq_sum_eigenvalues
  have hk_eq : k x x = ((k x x).re : ℂ) := Complex.ext rfl (hk.im_diag_eq_zero x)
  have hinv_re : ((k x x)⁻¹).re = ((k x x).re)⁻¹ := by
    conv_lhs => rw [hk_eq, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact inv_pos.mp (by rw [← hinv_re, htr, Complex.ofReal_re]; exact hpos_ev)

/-- **Rank-one subtraction criterion for one-positive-square kernels.** If `k : X → X → ℂ` is
nowhere zero, Hermitian symmetric, positive on the diagonal, and on every nonempty finite tuple
`x : Fin n → X` the reciprocal matrix `((k (x i) (x j))⁻¹)` is negative semidefinite on the
hyperplane `c ⬝ᵥ v = 0` for some `v : Fin n → ℂ`, then `IsOnePositiveSquareKernel k`. -/
theorem isOnePositiveSquareKernel_of_rankOne_sub {X : Type*} {k : X → X → ℂ}
    (hne : ∀ x y, k x y ≠ 0) (hsymm : ∀ x y, star (k y x) = k x y)
    (hdiag : ∀ x, 0 < (k x x).re)
    (hrank : ∀ (n : ℕ), 0 < n → ∀ (x : Fin n → X), ∃ v : Fin n → ℂ,
      ∀ c : Fin n → ℂ, c ⬝ᵥ v = 0 →
        (star c ⬝ᵥ (Matrix.of fun i j ↦ (k (x i) (x j))⁻¹).mulVec c).re ≤ 0) :
    IsOnePositiveSquareKernel k := by
  refine ⟨hne, hsymm, fun n hn x ↦ ?_⟩
  let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (k (x i) (x j))⁻¹
  have hL : L.IsHermitian := by
    ext i j; dsimp only [L]
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, star_inv₀, hsymm (x i) (x j)]
  refine ⟨hL, ?_⟩
  let i0 : Fin n := ⟨0, hn⟩
  let e0 : Fin n → ℂ := Pi.single i0 (1 : ℂ)
  have him0 : (k (x i0) (x i0)).im = 0 := by
    have him := congrArg Complex.im (hsymm (x i0) (x i0))
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hpos0 : 0 < (star e0 ⬝ᵥ L.mulVec e0).re := by
    have hquad : star e0 ⬝ᵥ L.mulVec e0 = (k (x i0) (x i0))⁻¹ := by
      simp [e0, L, dotProduct, Pi.single_apply]
    have hk_eq : k (x i0) (x i0) = ((k (x i0) (x i0)).re : ℂ) := Complex.ext rfl him0
    conv_rhs => rw [hquad, hk_eq, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_pos.mpr (hdiag (x i0))
  obtain ⟨i_pos, hi_pos⟩ := exists_pos_eigenvalue_of_pos_re_dotProduct hL ⟨e0, hpos0⟩
  obtain ⟨v, hv⟩ := hrank n hn x
  have hsub : Subsingleton {i : Fin n // 0 < hL.eigenvalues i} := by
    refine ⟨fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ↦ ?_⟩
    by_contra hne_sub
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne_sub (Subtype.ext h)
    let u₁ : Fin n → ℂ := ⇑(hL.eigenvectorBasis i₁)
    let u₂ : Fin n → ℂ := ⇑(hL.eigenvectorBasis i₂)
    obtain ⟨a, b, hab, hdot⟩ : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ (a • u₁ + b • u₂) ⬝ᵥ v = 0 := by
      by_cases hu₁ : u₁ ⬝ᵥ v = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hu₁]⟩
      · refine ⟨-(u₂ ⬝ᵥ v), u₁ ⬝ᵥ v, Or.inr hu₁, ?_⟩
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
    let c : Fin n → ℂ := a • u₁ + b • u₂
    have hle : (star c ⬝ᵥ L.mulVec c).re ≤ 0 := hv c hdot
    let cLp : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 c
    have hrepr : ∀ i : Fin n, hL.eigenvectorBasis.repr cLp i =
        (if i = i₁ then a else 0) + (if i = i₂ then b else 0) := fun i ↦ by
      have hcLp : cLp = a • hL.eigenvectorBasis i₁ + b • hL.eigenvectorBasis i₂ := rfl
      rw [hcLp, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        OrthonormalBasis.repr_self, OrthonormalBasis.repr_self, EuclideanSpace.single,
        EuclideanSpace.single]
      simp [PiLp.single_apply, eq_comm]
    have hgt : 0 < (star c ⬝ᵥ L.mulVec c).re := by
      rw [re_star_dotProduct_mulVec_eq_sum_eigenvalues hL c]
      change 0 < ∑ i : Fin n, hL.eigenvalues i * ‖hL.eigenvectorBasis.repr cLp i‖ ^ 2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase (Finset.univ.erase i₁) _
          (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₂⟩)]
      have hzero : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
          hL.eigenvalues i * ‖hL.eigenvectorBasis.repr cLp i‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have h1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have h2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        simp [hrepr i, h1, h2]
      rw [hzero, add_zero]
      simp only [hrepr i₁, hrepr i₂, hi_ne, hi_ne.symm, ↓reduceIte, add_zero, zero_add]
      rcases hab with ha | hb
      · linarith [mul_pos hi₁ (sq_pos_of_pos (norm_pos_iff.mpr ha)),
          mul_nonneg hi₂.le (sq_nonneg ‖b‖)]
      · linarith [mul_nonneg hi₁.le (sq_nonneg ‖a‖),
          mul_pos hi₂ (sq_pos_of_pos (norm_pos_iff.mpr hb))]
    exact absurd hgt (not_lt.mpr hle)
  exact le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hsub)
    (Fintype.card_pos_iff.mpr ⟨⟨i_pos, hi_pos⟩⟩)

end OnePositiveSquare

/-! ### Rescaled kernels and the Schur-complement / Kolmogorov lemma -/

section RescaledKernel

/-- Rescaling a nowhere-zero kernel `k : X → X → ℂ` at basepoint `x₀ : X` so that
`rescaledKernel k x₀ x₀ y = 1` and `rescaledKernel k x₀ x x₀ = 1`. -/
def rescaledKernel {X : Type*} (k : X → X → ℂ) (x₀ x y : X) : ℂ :=
  k x y * k x₀ x₀ / (k x x₀ * k x₀ y)

/-- Definitional unfolding of `PaperLib.RKHS.rescaledKernel`. -/
theorem rescaledKernel_def {X : Type*} (k : X → X → ℂ) (x₀ x y : X) :
    rescaledKernel k x₀ x y = k x y * k x₀ x₀ / (k x x₀ * k x₀ y) := by
  rfl

/-- Evaluation formula for `PaperLib.RKHS.rescaledKernel`. -/
theorem rescaledKernel_apply {X : Type*} (k : X → X → ℂ) (x₀ x y : X) :
    rescaledKernel k x₀ x y = k x y * k x₀ x₀ / (k x x₀ * k x₀ y) := by
  rfl

/-- Rescaled kernel evaluates to `1` when its first argument is the basepoint `x₀`. -/
theorem rescaledKernel_left_eq_one {X : Type*} {k : X → X → ℂ}
    (hk_one : IsOnePositiveSquareKernel k) (x₀ y : X) :
    rescaledKernel k x₀ x₀ y = 1 := by
  rw [rescaledKernel_apply, mul_comm (k x₀ y) (k x₀ x₀)]
  exact div_self (mul_ne_zero (hk_one.ne_zero x₀ x₀) (hk_one.ne_zero x₀ y))

/-- Rescaled kernel evaluates to `1` when its second argument is the basepoint `x₀`. -/
theorem rescaledKernel_right_eq_one {X : Type*} {k : X → X → ℂ}
    (hk_one : IsOnePositiveSquareKernel k) (x₀ x : X) :
    rescaledKernel k x₀ x x₀ = 1 := by
  rw [rescaledKernel_apply]
  exact div_self (mul_ne_zero (hk_one.ne_zero x x₀) (hk_one.ne_zero x₀ x₀))

/-- A rescaled one-positive-square kernel is nowhere zero. -/
theorem rescaledKernel_ne_zero {X : Type*} {k : X → X → ℂ}
    (hk_one : IsOnePositiveSquareKernel k) (x₀ x y : X) :
    rescaledKernel k x₀ x y ≠ 0 := by
  rw [rescaledKernel_apply]
  exact div_ne_zero (mul_ne_zero (hk_one.ne_zero x y) (hk_one.ne_zero x₀ x₀))
    (mul_ne_zero (hk_one.ne_zero x x₀) (hk_one.ne_zero x₀ y))

/-- A rescaled one-positive-square kernel is Hermitian symmetric. -/
theorem rescaledKernel_conj_symm {X : Type*} {k : X → X → ℂ}
    (hk_one : IsOnePositiveSquareKernel k) (x₀ x y : X) :
    star (rescaledKernel k x₀ y x) = rescaledKernel k x₀ x y := by
  simp only [rescaledKernel_apply, star_div₀, star_mul, hk_one.conj_symm]
  ring

private lemma rescaledKernel_eq_congr {X : Type*} {k : X → X → ℂ}
    (hk_one : IsOnePositiveSquareKernel k) (x₀ x y : X) :
    let d : X → ℂ := fun z ↦ (Real.sqrt (k x₀ x₀).re : ℂ) / k x₀ z
    rescaledKernel k x₀ x y = star (d x) * k x y * d y := by
  intro d
  have hk0_eq : k x₀ x₀ = ((k x₀ x₀).re : ℂ) := Complex.ext rfl (hk_one.im_diag_eq_zero x₀)
  have hsqrt : (Real.sqrt (k x₀ x₀).re : ℂ) * (Real.sqrt (k x₀ x₀).re : ℂ) = k x₀ x₀ := by
    rw [hk0_eq]; exact_mod_cast Real.mul_self_sqrt (hk_one.re_diag_pos x₀).le
  have hstar_d : star (d x) = (Real.sqrt (k x₀ x₀).re : ℂ) / k x x₀ := by
    simp only [d, star_div₀]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hk_one.conj_symm x x₀]
  rw [hstar_d, rescaledKernel_apply]
  dsimp only [d]
  conv_lhs => rw [← hsqrt]
  ring

private lemma mul_rescaledKernel_congr {X : Type*} {k : X → X → ℂ}
    (hk_one : IsOnePositiveSquareKernel k) (x₀ x y : X) :
    let e : X → ℂ := fun z ↦ k x₀ z / (Real.sqrt (k x₀ x₀).re : ℂ)
    star (e x) * rescaledKernel k x₀ x y * e y = k x y := by
  intro e
  rw [rescaledKernel_eq_congr hk_one x₀ x y]
  have hsqrt : (Real.sqrt (k x₀ x₀).re : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hk_one.re_diag_pos x₀)).ne'
  have hd_eq : ∀ z, ((Real.sqrt (k x₀ x₀).re : ℂ) / k x₀ z) * e z = 1 := fun z ↦ by
    simp only [e]; field_simp [hk_one.ne_zero x₀ z, hsqrt]
  have hd_star : ∀ z, star (e z) * star ((Real.sqrt (k x₀ x₀).re : ℂ) / k x₀ z) = 1 := fun z ↦ by
    rw [← star_mul, hd_eq z, star_one]
  calc star (e x) * (star (↑√(k x₀ x₀).re / k x₀ x) * k x y * (↑√(k x₀ x₀).re / k x₀ y)) * e y
    = (star (e x) * star (↑√(k x₀ x₀).re / k x₀ x)) * k x y *
        ((↑√(k x₀ x₀).re / k x₀ y) * e y) := by ring
    _ = k x y := by rw [hd_star x, hd_eq y, one_mul, mul_one]

/-- Rescaling preserves positive semidefiniteness of a one-positive-square kernel. -/
theorem posSemidef_rescaledKernel {X : Type*} {k : X → X → ℂ}
    (hk_psd : (Matrix.of k).PosSemidef) (hk_one : IsOnePositiveSquareKernel k) (x₀ : X) :
    (Matrix.of (rescaledKernel k x₀)).PosSemidef := by
  let d : X → ℂ := fun z ↦ (Real.sqrt (k x₀ x₀).re : ℂ) / k x₀ z
  have hmat : Matrix.of (rescaledKernel k x₀) = Matrix.of fun x y ↦ star (d x) * k x y * d y := by
    ext x y; exact rescaledKernel_eq_congr hk_one x₀ x y
  rw [hmat]
  exact posSemidef_congr_kernel hk_psd d

/-- Diagonal entries of a rescaled one-positive-square kernel are strictly positive real numbers. -/
theorem rescaledKernel_diag_pos {X : Type*} {k : X → X → ℂ}
    (hk_one : IsOnePositiveSquareKernel k) (x₀ x : X) :
    0 < (rescaledKernel k x₀ x x).re ∧ (rescaledKernel k x₀ x x).im = 0 := by
  have hkxx : k x x = ((k x x).re : ℂ) := Complex.ext rfl (hk_one.im_diag_eq_zero x)
  have hk00 : k x₀ x₀ = ((k x₀ x₀).re : ℂ) := Complex.ext rfl (hk_one.im_diag_eq_zero x₀)
  have hprod : k x x₀ * k x₀ x = ((‖k x₀ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hk_one.conj_symm x x₀, star_mul_self_eq_norm_sq]
  have hreal : rescaledKernel k x₀ x x =
      (((k x x).re * (k x₀ x₀).re / ‖k x₀ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [rescaledKernel_apply, hkxx, hk00, hprod]; push_cast; rfl
  rw [hreal, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_pos (mul_pos (hk_one.re_diag_pos x) (hk_one.re_diag_pos x₀))
    (sq_pos_of_pos (norm_pos_iff.mpr (hk_one.ne_zero x₀ x))), rfl⟩

/-- **Schur-complement / Kolmogorov lemma (Quiggin).** If `k : X → X → ℂ` is positive
semidefinite and has the one-positive-square property, then for every `x₀ : X` the kernel
`(x, y) ↦ 1 - (rescaledKernel k x₀ x y)⁻¹` is positive semidefinite. -/
theorem posSemidef_one_sub_inv_rescaled {X : Type*} {k : X → X → ℂ}
    (hk_psd : (Matrix.of k).PosSemidef) (hk_one : IsOnePositiveSquareKernel k) (x₀ : X) :
    (Matrix.of fun x y ↦ 1 - (rescaledKernel k x₀ x y)⁻¹).PosSemidef := by
  have hk0_diag_nonneg : 0 ≤ k x₀ x₀ := hk_psd.diag_nonneg
  have hk0_re_pos : 0 < (k x₀ x₀).re := by
    have hre := (Complex.nonneg_iff.mp hk0_diag_nonneg).1
    have him := (Complex.nonneg_iff.mp hk0_diag_nonneg).2
    refine lt_of_le_of_ne hre fun heq ↦ hk_one.ne_zero x₀ x₀ (Complex.ext heq.symm him.symm)
  refine posSemidef_of_forall_fin_submatrix ?_ ?_
  · intro x y
    change star (1 - (rescaledKernel k x₀ y x)⁻¹) = 1 - (rescaledKernel k x₀ x y)⁻¹
    rw [star_sub, star_one, star_inv₀, rescaledKernel_conj_symm hk_one]
  · intro n y c
    by_contra hneg
    push Not at hneg
    let y' : Fin (n + 1) → X := Fin.cons x₀ y
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun a b ↦ (k (y' a) (y' b))⁻¹
    have hL : L.IsHermitian := by
      ext a b; dsimp only [L]
      rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, star_inv₀, hk_one.conj_symm]
    obtain ⟨_, hcard_eq⟩ := hk_one.2.2 (n + 1) (Nat.succ_pos n) y'
    let L' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun a b ↦ (rescaledKernel k x₀ (y' a) (y' b))⁻¹
    let e : X → ℂ := fun z ↦ k x₀ z / (Real.sqrt (k x₀ x₀).re : ℂ)
    have hL'_congr : ∀ a b, L' a b = star (e (y' a)) * L a b * e (y' b) := fun a b ↦ by
      have hsqrt : (Real.sqrt (k x₀ x₀).re : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk0_re_pos).ne'
      have hstar_e : star (e (y' a)) = k (y' a) x₀ / (Real.sqrt (k x₀ x₀).re : ℂ) := by
        simp only [e, star_div₀]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hk_one.conj_symm]
      have hsq : (Real.sqrt (k x₀ x₀).re : ℂ) * (Real.sqrt (k x₀ x₀).re : ℂ) = k x₀ x₀ := by
        have h0 : k x₀ x₀ = ((k x₀ x₀).re : ℂ) :=
          Complex.ext rfl (Complex.nonneg_iff.mp hk0_diag_nonneg).2.symm
        rw [h0]; exact_mod_cast Real.mul_self_sqrt hk0_re_pos.le
      simp only [L', L, rescaledKernel_apply, Matrix.of_apply, inv_div]
      rw [hstar_e]; dsimp only [e]
      calc (k (y' a) x₀ * k x₀ (y' b)) / (k (y' a) (y' b) * k x₀ x₀)
        = (k (y' a) x₀ * k x₀ (y' b)) / (k (y' a) (y' b) *
            ((Real.sqrt (k x₀ x₀).re : ℂ) * (Real.sqrt (k x₀ x₀).re : ℂ))) := by rw [hsq]
        _ = (k (y' a) x₀ / ↑√(k x₀ x₀).re) * (k (y' a) (y' b))⁻¹ *
              (k x₀ (y' b) / ↑√(k x₀ x₀).re) := by
            field_simp [hk_one.ne_zero (y' a) (y' b), hsqrt]
    let v₀ : Fin (n + 1) → ℂ := Pi.single 0 (1 : ℂ)
    let c' : Fin (n + 1) → ℂ := Fin.cons (-(∑ i : Fin n, c i)) c
    have hL'0_row : ∀ b : Fin (n + 1), L' 0 b = 1 := fun b ↦ by
      simp only [L', y', Matrix.of_apply, Fin.cons_zero, rescaledKernel_left_eq_one hk_one, inv_one]
    have hL'0_col : ∀ a : Fin (n + 1), L' a 0 = 1 := fun a ↦ by
      simp only [L', y', Matrix.of_apply, Fin.cons_zero, rescaledKernel_right_eq_one hk_one,
        inv_one]
    have hv₀_quad : star v₀ ⬝ᵥ L'.mulVec v₀ = 1 := by
      simp [v₀, dotProduct, Matrix.mulVec, Pi.single_apply, hL'0_row 0]
    have hcross_01 : star v₀ ⬝ᵥ L'.mulVec c' = 0 := by
      simp only [v₀, dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Finset.sum_eq_single 0 _ (fun h ↦ absurd (Finset.mem_univ 0) h)]
      · simp only [Pi.single_eq_same, star_one, one_mul]
        simp_rw [hL'0_row, Fin.sum_univ_succ]; simp [c']
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    have hcross_10 : star c' ⬝ᵥ L'.mulVec v₀ = 0 := by
      simp only [v₀, dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hL'0_col]
      rw [← star_sum, Fin.sum_univ_succ]; simp [c']
    have hc'_quad : star c' ⬝ᵥ L'.mulVec c' =
        -(star c ⬝ᵥ ((Matrix.of fun x y ↦
          1 - (rescaledKernel k x₀ x y)⁻¹).submatrix y y).mulVec c) := by
      let S : ℂ := ∑ i : Fin n, c i
      have hL_sum : star c' ⬝ᵥ L'.mulVec c' =
          star (-S) * (-S) + ∑ j : Fin n, star (-S) * c j +
            ∑ i : Fin n, star (c i) * (-S) +
            ∑ i : Fin n, ∑ j : Fin n, star (c i) * (rescaledKernel k x₀ (y i) (y j))⁻¹ * c j := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_succ, c', L', y',
          Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
        simp only [rescaledKernel_left_eq_one hk_one, rescaledKernel_right_eq_one hk_one, inv_one,
          one_mul]
        change star (-S) * (-S + ∑ j : Fin n, c j) +
            ∑ i : Fin n,
              star (c i) * (-S + ∑ j : Fin n, (rescaledKernel k x₀ (y i) (y j))⁻¹ * c j) = _
        have h0 : star (-S) * (-S + ∑ j : Fin n, c j) = 0 := by simp [S]
        have h1 : (∑ i : Fin n, star (c i) * (-S + ∑ j : Fin n,
            (rescaledKernel k x₀ (y i) (y j))⁻¹ * c j)) =
            (∑ i : Fin n, star (c i) * (-S)) +
              ∑ i : Fin n, ∑ j : Fin n, star (c i) * (rescaledKernel k x₀ (y i) (y j))⁻¹ * c j := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        have h2 : star (-S) * (-S) + ∑ j : Fin n, star (-S) * c j = 0 := by
          rw [← Finset.mul_sum, ← mul_add]; simp [S]
        rw [h0, zero_add, h1, h2, zero_add]
      have hS0 : star (-S) * (-S) + ∑ j : Fin n, star (-S) * c j +
          ∑ i : Fin n, star (c i) * (-S) = -(star S * S) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
        change star (-S) * (-S) + star (-S) * S + star S * (-S) = -(star S * S)
        rw [star_neg]; ring
      have hS_double : star S * S = ∑ i : Fin n, ∑ j : Fin n, star (c i) * 1 * c j := by
        simp only [S, star_sum, Finset.sum_mul, Finset.mul_sum, mul_one]; exact Finset.sum_comm
      rw [hL_sum, hS0, hS_double]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply,
        Matrix.of_apply, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    let u₁ : Fin (n + 1) → ℂ := fun a ↦ e (y' a) * v₀ a
    let u₂ : Fin (n + 1) → ℂ := fun a ↦ e (y' a) * c' a
    have hpull : ∀ w : Fin (n + 1) → ℂ,
        star (fun a ↦ e (y' a) * w a) ⬝ᵥ L.mulVec (fun a ↦ e (y' a) * w a) =
          star w ⬝ᵥ L'.mulVec w := fun w ↦ by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hL'_congr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [star_mul]; ring
    have hpos_sub : ∀ α β : ℂ, α ≠ 0 ∨ β ≠ 0 →
        0 < (star (α • u₁ + β • u₂) ⬝ᵥ L.mulVec (α • u₁ + β • u₂)).re := fun α β hne ↦ by
      have heq_vec : α • u₁ + β • u₂ = fun a ↦ e (y' a) * (α • v₀ + β • c') a := by
        ext a; simp [u₁, u₂]; ring
      have hbil : star (α • u₁ + β • u₂) ⬝ᵥ L.mulVec (α • u₁ + β • u₂) =
          (star α * α) * 1 + (star β * β) * (star c' ⬝ᵥ L'.mulVec c') := by
        rw [heq_vec, hpull, star_add, star_smul, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul]
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hv₀_quad, hcross_01, hcross_10]
        ring
      rw [hbil, hc'_quad, star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq, mul_one,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re]
      have hq_pos : 0 < -(star c ⬝ᵥ
          ((Matrix.of fun x y ↦ 1 - (rescaledKernel k x₀ x y)⁻¹).submatrix y y).mulVec c).re :=
        neg_pos.mpr hneg
      rcases hne with hα | hβ
      · linarith [sq_pos_of_pos (norm_pos_iff.mpr hα), mul_nonneg (sq_nonneg ‖β‖) hq_pos.le]
      · linarith [sq_nonneg ‖α‖, mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hβ)) hq_pos]
    exact not_card_pos_eigenvalues_le_one_of_two_pos_subspace hL u₁ u₂ hpos_sub hcard_eq.le

/-- Any rescaled one-positive-square positive-semidefinite kernel is a normalized complete
Nevanlinna--Pick kernel at `x₀`. -/
theorem isNormalizedCompleteNPKernel_rescaledKernel {X : Type*} {k : X → X → ℂ}
    (hk_psd : (Matrix.of k).PosSemidef) (hk_one : IsOnePositiveSquareKernel k) (x₀ : X) :
    IsNormalizedCompleteNPKernel x₀ (rescaledKernel k x₀) := by
  let B : X → X → ℂ := fun x y ↦ 1 - (rescaledKernel k x₀ x y)⁻¹
  have hB : (Matrix.of B).PosSemidef := posSemidef_one_sub_inv_rescaled hk_psd hk_one x₀
  let BT : X → X → ℂ := fun x y ↦ B y x
  have hBT : Matrix.PosSemidef BT := by
    have hEq : Matrix.of BT = (Matrix.of B)ᵀ := by ext x y; rfl
    change (Matrix.of BT).PosSemidef
    rw [hEq]; exact hB.transpose
  let Q : X → hBT.KolmogorovSpace := hBT.kolmogorovFeature
  rw [isNormalizedCompleteNPKernel_iff]
  refine ⟨hBT.KolmogorovSpace, inferInstance, inferInstance, inferInstance, Q, ?_, ?_, ?_⟩
  · have h00 : ⟪Q x₀, Q x₀⟫_ℂ = 0 := by
      change ⟪hBT.kolmogorovFeature x₀, hBT.kolmogorovFeature x₀⟫_ℂ = 0
      rw [Matrix.PosSemidef.inner_kolmogorovFeature]
      dsimp only [BT, B]
      rw [rescaledKernel_left_eq_one hk_one, inv_one, sub_self]
    have hsq : ‖Q x₀‖ ^ 2 = (0 : ℝ) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h00]; simp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro z
    have hsq : ‖Q z‖ ^ 2 < 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      change (⟪hBT.kolmogorovFeature z, hBT.kolmogorovFeature z⟫_ℂ).re < 1
      rw [Matrix.PosSemidef.inner_kolmogorovFeature]
      dsimp only [BT, B]
      have hpos := (rescaledKernel_diag_pos hk_one x₀ z).1
      have hk'z : rescaledKernel k x₀ z z = ((rescaledKernel k x₀ z z).re : ℂ) :=
        Complex.ext rfl (rescaledKernel_diag_pos hk_one x₀ z).2
      rw [hk'z, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.ofReal_re]
      linarith [inv_pos.mpr hpos]
    nlinarith [norm_nonneg (Q z)]
  · intro z w
    change rescaledKernel k x₀ z w = (1 - ⟪hBT.kolmogorovFeature w, hBT.kolmogorovFeature z⟫_ℂ)⁻¹
    rw [Matrix.PosSemidef.inner_kolmogorovFeature]
    simp only [BT, B, sub_sub_cancel, inv_inv]

end RescaledKernel

/-! ### Finite-subset and global Quiggin multiplier extension theorems -/

section QuigginExtension

private lemma finset_multiplier_extension_of_kolmogorov {X : Type*} {k : X → X → ℂ}
    (hk_psd : (Matrix.of k).PosSemidef) (hk_one : IsOnePositiveSquareKernel k)
    (X₀ : Set X) (x₀ : X₀) (α : X₀ → ℂ)
    (hPick : ∀ (n : ℕ) (x : Fin n → X₀),
      (Matrix.of fun i j ↦
        (1 - star (α (x i)) * α (x j)) * k (x i).1 (x j).1).PosSemidef)
    {K_b : Type*} [NormedAddCommGroup K_b] [InnerProductSpace ℂ K_b] [CompleteSpace K_b]
    (b : X → K_b) (hb_inner : ∀ x y : X, ⟪b x, b y⟫_ℂ = 1 - (rescaledKernel k x₀.1 x y)⁻¹)
    (s : Finset X₀) :
    ∃ α_s : X → ℂ, (∀ x ∈ s, α_s x.1 = α x) ∧ (∀ x : X, ‖α_s x‖ ≤ 1) ∧
      ∀ (n : ℕ) (y : Fin n → X),
        (Matrix.of fun i j ↦
          (1 - star (α_s (y i)) * α_s (y j)) * k (y i) (y j)).PosSemidef := by
  by_cases hs : s = ∅
  · subst hs
    refine ⟨fun _ ↦ 0, fun x hx ↦ absurd hx (Finset.notMem_empty x), fun _ ↦ by simp,
      fun n y ↦ ?_⟩
    have hmat : (Matrix.of fun i j ↦ (1 - star (0 : ℂ) * 0) * k (y i) (y j)) =
        (Matrix.of k).submatrix y y := by ext i j; simp
    rw [hmat]; exact hk_psd.submatrix y
  let m : ℕ := Fintype.card s
  let e : Fin m ≃ s := (Fintype.equivFin s).symm
  let xs : Fin m → X₀ := fun i ↦ (e i).1
  let k' : X → X → ℂ := rescaledKernel k x₀.1
  have hk'_psd : (Matrix.of k').PosSemidef := posSemidef_rescaledKernel hk_psd hk_one x₀.1
  have hb_norm_lt : ∀ x : X, ‖b x‖ < 1 := fun x ↦ by
    have hsq : ‖b x‖ ^ 2 < 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hb_inner x x]
      have hpos := (rescaledKernel_diag_pos hk_one x₀.1 x).1
      have hk'x : rescaledKernel k x₀.1 x x = ((rescaledKernel k x₀.1 x x).re : ℂ) :=
        Complex.ext rfl (rescaledKernel_diag_pos hk_one x₀.1 x).2
      rw [hk'x, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      change ((1 - (rescaledKernel k x₀.1 x x).re⁻¹ : ℝ) : ℂ).re < 1
      rw [Complex.ofReal_re]
      linarith [inv_pos.mpr hpos]
    nlinarith [norm_nonneg (b x)]
  let F₂ := EuclideanSpace ℂ (Fin m)
  let E₂ := PiLp 2 (fun _ : Fin m ↦ K_b)
  let BxLin : X → (F₂ →ₗ[ℂ] E₂) := fun x ↦
    { toFun := fun v ↦ WithLp.toLp 2 (fun r : Fin m ↦ v r • b x)
      map_add' := fun v w ↦ by
        apply (WithLp.equiv 2 _).injective; funext r
        change (v + w) r • b x = v r • b x + w r • b x; exact add_smul _ _ _
      map_smul' := fun c v ↦ by
        apply (WithLp.equiv 2 _).injective; funext r
        change (c * v r) • b x = c • (v r • b x); exact mul_smul _ _ _ }
  let Bx : X → (F₂ →L[ℂ] E₂) := fun x ↦
    (BxLin x).mkContinuous ‖b x‖ fun v ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hsum : (∑ r : Fin m, ‖BxLin x v r‖ ^ 2) = ‖b x‖ ^ 2 * ∑ r : Fin m, ‖v r‖ ^ 2 := by
        simp_rw [BxLin, LinearMap.coe_mk, AddHom.coe_mk, norm_smul, mul_pow,
          mul_comm (‖v _‖ ^ 2) (‖b x‖ ^ 2), ← Finset.mul_sum]
      exact hsum.le
  have hBx_apply : ∀ (x : X) (v : F₂) (r : Fin m), Bx x v r = v r • b x := fun _ _ _ ↦ rfl
  have hBx_norm : ∀ x : X, ‖Bx x‖ ≤ ‖b x‖ := fun x ↦
    LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  have hBx_inner : ∀ (x y : X) (v w : F₂),
      ⟪Bx x v, Bx y w⟫_ℂ = ⟪v, w⟫_ℂ * (1 - (k' x y)⁻¹) := fun x y v w ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [hBx_apply, inner_smul_left, inner_smul_right, hb_inner, RCLike.inner_apply']; ring
  let d : X → ℂ := fun z ↦ (Real.sqrt (k x₀.1 x₀.1).re : ℂ) / k x₀.1 z
  let Q : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j ↦ (1 - star (α (xs i)) * α (xs j)) * k' (xs i).1 (xs j).1
  have hQ_psd : Q.PosSemidef := by
    have hc := posSemidef_congr_fin (hPick m xs) (fun i ↦ d (xs i).1)
    have hmat : Q = Matrix.of fun i j ↦
        star (d (xs i).1) * ((1 - star (α (xs i)) * α (xs j)) * k (xs i).1 (xs j).1) *
          d (xs j).1 := by
      ext i j; simp only [Q, Matrix.of_apply, k']
      rw [rescaledKernel_eq_congr hk_one x₀.1 (xs i).1 (xs j).1]; ring
    rwa [hmat]
  obtain ⟨ξ, hξ⟩ := exists_gram_eq_of_posSemidef hQ_psd
  let u : Fin m → WithLp 2 (ℂ × E₂) := fun i ↦ WithLp.toLp 2 ((1 : ℂ), Bx (xs i).1 (ξ i))
  let w : Fin m → WithLp 2 (ℂ × F₂) := fun i ↦ WithLp.toLp 2 (α (xs i), ξ i)
  have hgram_psd : (Matrix.gram ℂ u - Matrix.gram ℂ w).PosSemidef := by
    have hgram_eq : Matrix.gram ℂ u - Matrix.gram ℂ w = 0 := by
      ext i j
      rw [Matrix.sub_apply, Matrix.zero_apply, Matrix.gram_apply, Matrix.gram_apply]
      change ⟪WithLp.toLp 2 ((1 : ℂ), Bx (xs i).1 (ξ i)),
          WithLp.toLp 2 ((1 : ℂ), Bx (xs j).1 (ξ j))⟫_ℂ -
        ⟪WithLp.toLp 2 (α (xs i), ξ i), WithLp.toLp 2 (α (xs j), ξ j)⟫_ℂ = 0
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, hBx_inner, hξ i j]
      simp only [RCLike.inner_apply', star_one, mul_one, ← Complex.star_def]
      have hne : k' (xs i).1 (xs j).1 ≠ 0 := rescaledKernel_ne_zero hk_one x₀.1 _ _
      have hmul : Q i j * (1 - (k' (xs i).1 (xs j).1)⁻¹) =
          Q i j - (1 - star (α (xs i)) * α (xs j)) := by
        simp only [Q, Matrix.of_apply]
        rw [mul_sub, mul_one, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      rw [hmul]; ring
    rw [hgram_eq]; exact Matrix.PosSemidef.zero
  obtain ⟨W, hW_norm, hW_eq⟩ :=
    (InnerProductSpace.gram_sub_posSemidef_iff_exists_contraction u w).mp hgram_psd
  let inrCLM : E₂ →L[ℂ] WithLp 2 (ℂ × E₂) :=
    ((WithLp.linearEquiv 2 ℂ (ℂ × E₂)).symm.toLinearMap.comp (LinearMap.inr ℂ ℂ E₂)).mkContinuous
      1 fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp
  let a : ℂ := (W (WithLp.toLp 2 (1, 0))).fst
  let c₀ : F₂ := (W (WithLp.toLp 2 (1, 0))).snd
  let Bop : E₂ →L[ℂ] ℂ := WithLp.fstL 2 ℂ ℂ F₂ ∘L W ∘L inrCLM
  let Dop : E₂ →L[ℂ] F₂ := WithLp.sndL 2 ℂ ℂ F₂ ∘L W ∘L inrCLM
  have hDop_norm : ‖Dop‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    have h1 : ‖Dop v‖ ≤ ‖W (inrCLM v)‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      have hnonneg : 0 ≤ ‖(W (inrCLM v)).fst‖ ^ 2 := sq_nonneg _
      change ‖(W (inrCLM v)).snd‖ ^ 2 ≤ ‖(W (inrCLM v)).fst‖ ^ 2 + ‖(W (inrCLM v)).snd‖ ^ 2
      linarith
    have h3 : ‖inrCLM v‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp [inrCLM]
    calc ‖Dop v‖ ≤ ‖W (inrCLM v)‖ := h1
      _ ≤ ‖W‖ * ‖inrCLM v‖ := W.le_opNorm _
      _ ≤ 1 * ‖v‖ := by rw [h3]; exact mul_le_mul_of_nonneg_right hW_norm (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  have hDBx_lt : ∀ x : X, ‖Dop ∘L Bx x‖ < 1 := fun x ↦ by
    calc ‖Dop ∘L Bx x‖ ≤ ‖Dop‖ * ‖Bx x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖b x‖ := mul_le_mul hDop_norm (hBx_norm x) (norm_nonneg (Bx x)) zero_le_one
      _ = ‖b x‖ := one_mul _
      _ < 1 := hb_norm_lt x
  let Sx : X → (F₂ →L[ℂ] F₂) := fun x ↦ ↑(Units.oneSub (Dop ∘L Bx x) (hDBx_lt x))⁻¹
  have hSx_right : ∀ x : X, (1 - Dop ∘L Bx x) ∘L Sx x = 1 := fun x ↦
    Units.mul_inv (Units.oneSub (Dop ∘L Bx x) (hDBx_lt x))
  have hSx_left : ∀ x : X, Sx x ∘L (1 - Dop ∘L Bx x) = 1 := fun x ↦
    Units.inv_mul (Units.oneSub (Dop ∘L Bx x) (hDBx_lt x))
  let ξ_ext : X → F₂ := fun x ↦ Sx x c₀
  let α_s : X → ℂ := fun x ↦ a + Bop (Bx x (ξ_ext x))
  have hW_decomp : ∀ (z : ℂ) (v : E₂),
      W (WithLp.toLp 2 (z, v)) = WithLp.toLp 2 (z * a + Bop v, z • c₀ + Dop v) := fun z v ↦ by
    have hsplit : WithLp.toLp 2 (z, v) = z • WithLp.toLp 2 ((1 : ℂ), (0 : E₂)) + inrCLM v := by
      apply (WithLp.equiv 2 _).injective; ext <;> simp [inrCLM]
    rw [hsplit, map_add, map_smul]; apply (WithLp.equiv 2 _).injective
    ext <;> simp [a, c₀, Bop, Dop]
  have hW_ext : ∀ x : X, W (WithLp.toLp 2 (1, Bx x (ξ_ext x))) =
      WithLp.toLp 2 (α_s x, ξ_ext x) := fun x ↦ by
    rw [hW_decomp]; congr 1; refine Prod.ext (by simp [α_s]) ?_
    have hinv : (1 - Dop ∘L Bx x) (ξ_ext x) = c₀ := by
      simpa [ξ_ext] using DFunLike.congr_fun (hSx_right x) c₀
    have hsub : ξ_ext x - Dop (Bx x (ξ_ext x)) = c₀ := by
      simpa [sub_apply] using hinv
    rw [one_smul, ← hsub, sub_add_cancel]
  have hα_mem : ∀ x ∈ s, α_s x.1 = α x := fun x hx ↦ by
    let i : Fin m := e.symm ⟨x, hx⟩
    have hxi : xs i = x := by simp [xs, i]
    have hWi := hW_eq i
    dsimp only [u, w] at hWi; rw [hxi, hW_decomp] at hWi
    have h1 : a + Bop (Bx x.1 (ξ i)) = α x := by
      simpa using congrArg (fun p : WithLp 2 (ℂ × F₂) ↦ p.fst) hWi
    have h2 : c₀ + Dop (Bx x.1 (ξ i)) = ξ i := by
      simpa using congrArg (fun p : WithLp 2 (ℂ × F₂) ↦ p.snd) hWi
    have hinv : (1 - Dop ∘L Bx x.1) (ξ i) = c₀ := by
      calc (1 - Dop ∘L Bx x.1) (ξ i)
        = ξ i - Dop (Bx x.1 (ξ i)) := rfl
        _ = (c₀ + Dop (Bx x.1 (ξ i))) - Dop (Bx x.1 (ξ i)) := by rw [h2]
        _ = c₀ := add_sub_cancel_right _ _
    have hξ_eq : ξ i = ξ_ext x.1 := by
      have h3 := congrArg (Sx x.1) hinv
      simpa [ξ_ext] using (DFunLike.congr_fun (hSx_left x.1) (ξ i)).symm.trans h3
    dsimp only [α_s]; rw [← hξ_eq]; exact h1
  have hQ_ext_psd : ∀ (n : ℕ) (y : Fin n → X),
      (Matrix.of fun i j ↦ (1 - star (α_s (y i)) * α_s (y j)) * k (y i) (y j)).PosSemidef := by
    intro n y
    let U : Fin n → WithLp 2 (ℂ × E₂) := fun i ↦ WithLp.toLp 2 (1, Bx (y i) (ξ_ext (y i)))
    let V : Fin n → WithLp 2 (ℂ × F₂) := fun i ↦ WithLp.toLp 2 (α_s (y i), ξ_ext (y i))
    have hUV_gram : (Matrix.gram ℂ U - Matrix.gram ℂ V).PosSemidef := by
      rw [InnerProductSpace.gram_sub_posSemidef_iff_exists_contraction]
      exact ⟨W, hW_norm, fun i ↦ hW_ext (y i)⟩
    have hUV_entry : Matrix.gram ℂ U - Matrix.gram ℂ V =
        Matrix.of fun i j ↦ (1 - star (α_s (y i)) * α_s (y j)) -
          (k' (y i) (y j))⁻¹ * ⟪ξ_ext (y i), ξ_ext (y j)⟫_ℂ := by
      ext i j
      rw [Matrix.sub_apply, Matrix.gram_apply, Matrix.gram_apply, Matrix.of_apply]
      change ⟪WithLp.toLp 2 (1, Bx (y i) (ξ_ext (y i))),
          WithLp.toLp 2 (1, Bx (y j) (ξ_ext (y j)))⟫_ℂ -
        ⟪WithLp.toLp 2 (α_s (y i), ξ_ext (y i)), WithLp.toLp 2 (α_s (y j), ξ_ext (y j))⟫_ℂ = _
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, hBx_inner]
      simp only [RCLike.inner_apply', star_one, mul_one, ← Complex.star_def]
      ring
    let K'_y : Matrix (Fin n) (Fin n) ℂ := (Matrix.of k').submatrix y y
    have hadd :=
      (hUV_gram.hadamard (hk'_psd.submatrix y)).add (Matrix.posSemidef_gram ℂ (ξ_ext ∘ y))
    have hmat_k' : Matrix.of (fun i j ↦ (1 - star (α_s (y i)) * α_s (y j)) * k' (y i) (y j)) =
        ((Matrix.gram ℂ U - Matrix.gram ℂ V) ⊙ K'_y) + Matrix.gram ℂ (ξ_ext ∘ y) := by
      ext i j
      rw [Matrix.add_apply, Matrix.hadamard_apply, hUV_entry, Matrix.of_apply, Matrix.of_apply]
      have hne : k' (y i) (y j) ≠ 0 := rescaledKernel_ne_zero hk_one x₀.1 (y i) (y j)
      have hmul : (k' (y i) (y j))⁻¹ * ⟪ξ_ext (y i), ξ_ext (y j)⟫_ℂ * k' (y i) (y j) =
          ⟪ξ_ext (y i), ξ_ext (y j)⟫_ℂ := by
        rw [mul_assoc, mul_comm ⟪ξ_ext (y i), ξ_ext (y j)⟫_ℂ (k' (y i) (y j)), ← mul_assoc,
          inv_mul_cancel₀ hne, one_mul]
      change (1 - star (α_s (y i)) * α_s (y j)) * k' (y i) (y j) =
        ((1 - star (α_s (y i)) * α_s (y j)) -
          (k' (y i) (y j))⁻¹ * ⟪ξ_ext (y i), ξ_ext (y j)⟫_ℂ) * k' (y i) (y j) +
          ⟪ξ_ext (y i), ξ_ext (y j)⟫_ℂ
      rw [sub_mul, sub_mul, hmul]; ring
    have hk'_sub_psd :
        (Matrix.of fun i j ↦ (1 - star (α_s (y i)) * α_s (y j)) * k' (y i) (y j)).PosSemidef := by
      rwa [hmat_k']
    let e_inv : X → ℂ := fun z ↦ k x₀.1 z / (Real.sqrt (k x₀.1 x₀.1).re : ℂ)
    have hc_psd := posSemidef_congr_fin hk'_sub_psd (fun i ↦ e_inv (y i))
    have hmat_k :
        Matrix.of (fun i j ↦ (1 - star (α_s (y i)) * α_s (y j)) * k (y i) (y j)) =
          Matrix.of fun i j ↦
            star (e_inv (y i)) * ((1 - star (α_s (y i)) * α_s (y j)) * k' (y i) (y j)) *
              e_inv (y j) := by
      ext i j; simp only [Matrix.of_apply]
      have hcon := mul_rescaledKernel_congr hk_one x₀.1 (y i) (y j)
      dsimp only at hcon
      rw [show star (e_inv (y i)) * ((1 - star (α_s (y i)) * α_s (y j)) * k' (y i) (y j)) *
          e_inv (y j) = (1 - star (α_s (y i)) * α_s (y j)) *
          (star (e_inv (y i)) * rescaledKernel k x₀.1 (y i) (y j) * e_inv (y j)) by
        dsimp only [e_inv, k']; ring]
      rw [hcon]
    rwa [hmat_k]
  have hnorm_le : ∀ x : X, ‖α_s x‖ ≤ 1 := fun x ↦ by
    have hre := (Complex.nonneg_iff.mp ((hQ_ext_psd 1 (fun _ ↦ x)).diag_nonneg (i := 0))).1
    simp only [Matrix.of_apply] at hre
    have hkx : k x x = ((k x x).re : ℂ) := Complex.ext rfl (hk_one.im_diag_eq_zero x)
    rw [hkx, star_mul_self_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have hle1 : ‖α_s x‖ ^ 2 ≤ 1 := by nlinarith [hk_one.re_diag_pos x]
    nlinarith [norm_nonneg (α_s x)]
  exact ⟨α_s, hα_mem, hnorm_le, hQ_ext_psd⟩

private lemma exists_multiplier_extension_unit {X : Type*} {k : X → X → ℂ}
    (hk_psd : (Matrix.of k).PosSemidef) (hk_one : IsOnePositiveSquareKernel k)
    (X₀ : Set X) (x₀ : X₀) (α : X₀ → ℂ)
    (hPick : ∀ (n : ℕ) (x : Fin n → X₀),
      (Matrix.of fun i j ↦
        (1 - star (α (x i)) * α (x j)) * k (x i).1 (x j).1).PosSemidef) :
    ∃ αExt : X → ℂ, (∀ x : X₀, αExt x.1 = α x) ∧
      ∀ (n : ℕ) (y : Fin n → X),
        (Matrix.of fun i j ↦
          (1 - star (αExt (y i)) * αExt (y j)) * k (y i) (y j)).PosSemidef := by
  classical
  let B := Metric.closedBall (0 : ℂ) 1
  let F : Finset X₀ → Set (X → B) := fun s ↦
    {f : X → B | (∀ x ∈ s, (f x.1 : ℂ) = α x) ∧
      ∀ (n : ℕ) (y : Fin n → X),
        (Matrix.of fun i j ↦
          (1 - star (f (y i) : ℂ) * (f (y j) : ℂ)) * k (y i) (y j)).PosSemidef}
  have hcompact_B : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K_b_kern : X → X → ℂ := fun x y ↦ 1 - (rescaledKernel k x₀.1 x y)⁻¹
  have hB_psd : Matrix.PosSemidef K_b_kern := posSemidef_one_sub_inv_rescaled hk_psd hk_one x₀.1
  have hne : ∀ s : Finset X₀, (F s).Nonempty := fun s ↦ by
    obtain ⟨α_s, hα_mem, hnorm, hpsd⟩ := finset_multiplier_extension_of_kolmogorov
      hk_psd hk_one X₀ x₀ α hPick hB_psd.kolmogorovFeature hB_psd.inner_kolmogorovFeature s
    exact ⟨fun x ↦ ⟨α_s x, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hnorm x)⟩,
      hα_mem, hpsd⟩
  have hclosed : ∀ s : Finset X₀, IsClosed (F s) := fun s ↦ by
    have h1 : IsClosed {f : X → B | ∀ x ∈ s, (f x.1 : ℂ) = α x} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_subtype_val.comp (continuous_apply x.1)) continuous_const
    have h2 : IsClosed {f : X → B | ∀ (n : ℕ) (y : Fin n → X),
        (Matrix.of fun i j ↦
          (1 - star (f (y i) : ℂ) * (f (y j) : ℂ)) * k (y i) (y j)).PosSemidef} := by
      have heq : {f : X → B | ∀ (n : ℕ) (y : Fin n → X),
          (Matrix.of fun i j ↦
            (1 - star (f (y i) : ℂ) * (f (y j) : ℂ)) * k (y i) (y j)).PosSemidef} =
          ⋂ (n : ℕ) (y : Fin n → X) (c : Fin n → ℂ),
            {f : X → B | 0 ≤ (star c ⬝ᵥ
              (Matrix.of fun i j ↦
                (1 - star (f (y i) : ℂ) * (f (y j) : ℂ)) * k (y i) (y j)).mulVec c).re} := by
        ext f; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        refine ⟨fun h n y c ↦ (h n y).re_dotProduct_nonneg c, fun h n y ↦ ?_⟩
        refine posSemidef_of_re_dotProduct_nonneg ?_ (h n y)
        ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_sub, star_one,
          star_star, hk_one.conj_symm]; ring
      rw [heq]
      refine isClosed_iInter fun n ↦ isClosed_iInter fun y ↦ isClosed_iInter fun c ↦ ?_
      have hcont : Continuous fun f : X → B ↦
          (star c ⬝ᵥ (Matrix.of fun i j ↦
            (1 - star (f (y i) : ℂ) * (f (y j) : ℂ)) * k (y i) (y j)).mulVec c).re := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum,
          Complex.re_sum]
        refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          Complex.continuous_re.comp ?_
        have hfi : Continuous fun f : X → B ↦ (f (y i) : ℂ) :=
          continuous_subtype_val.comp (continuous_apply (y i))
        have hfj : Continuous fun f : X → B ↦ (f (y j) : ℂ) :=
          continuous_subtype_val.comp (continuous_apply (y j))
        exact continuous_const.mul (((continuous_const.sub
          ((Complex.continuous_conj.comp hfi).mul hfj)).mul continuous_const).mul continuous_const)
      exact isClosed_Ici.preimage hcont
    exact h1.inter h2
  have hdir : Directed (· ⊇ ·) F := fun s₁ s₂ ↦
    ⟨s₁ ∪ s₂, fun f hf ↦ ⟨fun x hx ↦ hf.1 x (Finset.mem_union_left s₂ hx), hf.2⟩,
      fun f hf ↦ ⟨fun x hx ↦ hf.1 x (Finset.mem_union_right s₁ hx), hf.2⟩⟩
  obtain ⟨f₀, hf₀⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hdir hne (fun s ↦ (hclosed s).isCompact) hclosed
  rw [Set.mem_iInter] at hf₀
  exact ⟨fun x ↦ (f₀ x : ℂ), fun x ↦ (hf₀ {x}).1 x (Finset.mem_singleton_self x),
    fun n y ↦ (hf₀ ∅).2 n y⟩

/-- **Quiggin's Multiplier Extension Theorem (kernel form).** Given a positive semidefinite
one-positive-square kernel `k : X → X → ℂ`, a subset `X₀ : Set X`, and a function `α : X₀ → ℂ`
whose `M`-Pick matrices on `X₀` are positive semidefinite (`0 ≤ M`), there exists an extension
`α̃ : X → ℂ` agreeing with `α` on `X₀` whose `M`-Pick matrices on all of `X` remain positive
semidefinite. -/
theorem exists_multiplier_extension_of_posSemidef_of_isOnePositiveSquareKernel
    {X : Type*} {k : X → X → ℂ} (hk_psd : (Matrix.of k).PosSemidef)
    (hk_one : IsOnePositiveSquareKernel k) (X₀ : Set X) (α : X₀ → ℂ)
    {M : ℝ} (hM : 0 ≤ M)
    (hPick : ∀ (n : ℕ) (x : Fin n → X₀),
      (Matrix.of fun i j ↦
        (M ^ 2 - star (α (x i)) * α (x j)) * k (x i).1 (x j).1).PosSemidef) :
    ∃ αExt : X → ℂ, (∀ x : X₀, αExt x.1 = α x) ∧
      ∀ (n : ℕ) (y : Fin n → X),
        (Matrix.of fun i j ↦
          (M ^ 2 - star (αExt (y i)) * αExt (y j)) * k (y i) (y j)).PosSemidef := by
  by_cases hX₀ : Nonempty X₀
  · obtain ⟨x₀⟩ := hX₀
    by_cases hM0 : M = 0
    · subst hM0
      refine ⟨fun _ ↦ 0, fun x ↦ ?_, fun n y ↦ ?_⟩
      · have hre := (Complex.nonneg_iff.mp ((hPick 1 (fun _ ↦ x)).diag_nonneg (i := 0))).1
        simp only [Matrix.of_apply, sq, Complex.ofReal_zero] at hre
        have hkx : k x.1 x.1 = ((k x.1 x.1).re : ℂ) :=
          Complex.ext rfl (hk_one.im_diag_eq_zero x.1)
        rw [hkx, mul_zero, zero_sub, neg_mul, star_mul_self_eq_norm_sq, ← Complex.ofReal_mul,
          Complex.neg_re, Complex.ofReal_re] at hre
        have hnorm0 : ‖α x‖ ^ 2 ≤ 0 := by nlinarith [hk_one.re_diag_pos x.1]
        have hα0 : ‖α x‖ = 0 := by nlinarith [norm_nonneg (α x)]
        exact (norm_eq_zero.mp hα0).symm
      · convert Matrix.PosSemidef.zero (n := Fin n) (R := ℂ) using 1
        ext i j; simp
    · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
      let α' : X₀ → ℂ := fun x ↦ α x / (M : ℂ)
      have hPick' : ∀ (n : ℕ) (x : Fin n → X₀),
          (Matrix.of fun i j ↦
            (1 - star (α' (x i)) * α' (x j)) * k (x i).1 (x j).1).PosSemidef := fun n x ↦ by
        have hsmul := (hPick n x).smul (R := ℂ) (α := ℝ) (inv_pos.mpr (sq_pos_of_pos hM_pos)).le
        have hmat : ((M ^ 2)⁻¹ : ℝ) •
            (Matrix.of fun i j ↦ (M ^ 2 - star (α (x i)) * α (x j)) * k (x i).1 (x j).1) =
            Matrix.of fun i j ↦ (1 - star (α' (x i)) * α' (x j)) * k (x i).1 (x j).1 := by
          ext i j
          simp only [Matrix.smul_apply, Matrix.of_apply, α', star_div₀, Complex.star_def,
            Complex.conj_ofReal, Complex.real_smul]
          push_cast; field_simp [hMC]
        rwa [← hmat]
      obtain ⟨αExt', hαExt'_ext, hαExt'_psd⟩ :=
        exists_multiplier_extension_unit hk_psd hk_one X₀ x₀ α' hPick'
      refine ⟨fun x ↦ (M : ℂ) * αExt' x, fun x ↦ ?_, fun n y ↦ ?_⟩
      · dsimp only; rw [hαExt'_ext x]; simp [α', mul_div_cancel₀ _ hMC]
      · have hsmul := (hαExt'_psd n y).smul (R := ℂ) (α := ℝ) (sq_nonneg M)
        have hmat : (M ^ 2 : ℝ) •
            (Matrix.of fun i j ↦ (1 - star (αExt' (y i)) * αExt' (y j)) * k (y i) (y j)) =
            Matrix.of fun i j ↦
              (M ^ 2 - star ((M : ℂ) * αExt' (y i)) * ((M : ℂ) * αExt' (y j))) *
                k (y i) (y j) := by
          ext i j
          simp only [Matrix.smul_apply, Matrix.of_apply, star_mul, Complex.star_def,
            Complex.conj_ofReal, Complex.real_smul]
          push_cast; ring
        rwa [← hmat]
  · rw [not_nonempty_iff] at hX₀
    refine ⟨fun _ ↦ 0, fun x ↦ False.elim (hX₀.false x), fun n y ↦ ?_⟩
    have hsmul := (hk_psd.submatrix y).smul (R := ℂ) (α := ℝ) (sq_nonneg M)
    have hmat : (M ^ 2 : ℝ) • ((Matrix.of k).submatrix y y) =
        Matrix.of fun i j ↦ (M ^ 2 - star (0 : ℂ) * 0) * k (y i) (y j) := by
      ext i j; simp [Complex.real_smul]
    rwa [← hmat]

private lemma inner_kerFun_one {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [_root_.RKHS ℂ H X ℂ] (x y : X) :
    ⟪_root_.RKHS.kerFun H x 1, _root_.RKHS.kerFun H y 1⟫_ℂ = _root_.RKHS.kernel H x y 1 := by
  rw [_root_.RKHS.kerFun_inner, _root_.RKHS.kerFun_apply, RCLike.inner_apply,
    map_one (starRingEnd ℂ), mul_one]

/-- The scalar reproducing kernel matrix of any complex scalar RKHS is positive semidefinite. -/
theorem posSemidef_scalar_kernel {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [_root_.RKHS ℂ H X ℂ] :
    (Matrix.of fun x y : X ↦ _root_.RKHS.kernel H x y 1).PosSemidef := by
  rw [← posSemidef_scalarKernelMatrix_iff]
  have heq : scalarKernelMatrix (fun x y : X ↦ _root_.RKHS.kernel H x y 1) =
      _root_.RKHS.kernel H := by
    refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun (z : ℂ) ↦ ?_
    have hmul : _root_.RKHS.kernel H x y z = z * _root_.RKHS.kernel H x y 1 := by
      simpa [smul_eq_mul] using (_root_.RKHS.kernel H x y).map_smul z (1 : ℂ)
    simp [scalarKernelMatrix_apply, hmul, mul_comm]
  rw [heq]; exact _root_.RKHS.posSemidef_kernel H

private lemma norm_sq_sum_smul_kerFun {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [_root_.RKHS ℂ H X ℂ] {n : ℕ} (y : Fin n → X) (c : Fin n → ℂ) :
    ‖∑ i : Fin n, c i • _root_.RKHS.kerFun H (y i) 1‖ ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, star (c i) * _root_.RKHS.kernel H (y i) (y j) 1 * c j).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_kerFun_one]
  change (∑ i : Fin n, ∑ j : Fin n,
    (starRingEnd ℂ) (c i) * (c j * _root_.RKHS.kernel H (y i) (y j) 1)).re = _
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; rw [← Complex.star_def]; ring

private lemma re_pick_quadForm_eq_sub {X : Type*} (k : X → X → ℂ) (M : ℝ) {n : ℕ}
    (y : Fin n → X) (β c : Fin n → ℂ) :
    (star c ⬝ᵥ (Matrix.of fun i j ↦ (M ^ 2 - star (β i) * β j) * k (y i) (y j)).mulVec c).re =
      M ^ 2 * (∑ i : Fin n, ∑ j : Fin n, star (c i) * k (y i) (y j) * c j).re -
        (∑ i : Fin n, ∑ j : Fin n,
          star (c i * β i) * k (y i) (y j) * (c j * β j)).re := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum]
  have h1 : M ^ 2 * (∑ i : Fin n, ∑ j : Fin n, star (c i) * k (y i) (y j) * c j).re =
      (∑ i : Fin n, ∑ j : Fin n, star (c i) * ((M ^ 2 : ℂ) * k (y i) (y j)) * c j).re := by
    simp only [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hm2 : ((M ^ 2 : ℝ) : ℂ) = (M ^ 2 : ℂ) := by norm_cast
    rw [← hm2, ← Complex.re_ofReal_mul]; congr 1; ring
  rw [h1]; simp only [Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.sub_re]; congr 1; rw [star_mul]; ring

private lemma finsupp_pick_norm_le {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [_root_.RKHS ℂ H X ℂ] {M : ℝ} (hM : 0 ≤ M) (β : X → ℂ)
    (hPick : ∀ (n : ℕ) (y : Fin n → X),
      (Matrix.of fun i j ↦
        (M ^ 2 - star (β (y i)) * β (y j)) * _root_.RKHS.kernel H (y i) (y j) 1).PosSemidef)
    (c : X →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun x : X ↦ β x • _root_.RKHS.kerFun H x 1) c‖ ≤
      M * ‖Finsupp.linearCombination ℂ (fun x : X ↦ _root_.RKHS.kerFun H x 1) c‖ := by
  let m : ℕ := Fintype.card c.support
  let eqv : Fin m ≃ c.support := (Fintype.equivFin c.support).symm
  let y : Fin m → X := fun i ↦ (eqv i).1
  let cv : Fin m → ℂ := fun i ↦ c (y i)
  have he_eq : Finsupp.linearCombination ℂ (fun x : X ↦ _root_.RKHS.kerFun H x 1) c =
      ∑ i : Fin m, cv i • _root_.RKHS.kerFun H (y i) 1 := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← Finset.sum_coe_sort c.support]
    exact (Fintype.sum_equiv eqv (fun i ↦ cv i • _root_.RKHS.kerFun H (y i) 1)
      (fun a ↦ c a.1 • _root_.RKHS.kerFun H a.1 1) fun _ ↦ rfl).symm
  have hf_eq : Finsupp.linearCombination ℂ (fun x : X ↦ β x • _root_.RKHS.kerFun H x 1) c =
      ∑ i : Fin m, (cv i * β (y i)) • _root_.RKHS.kerFun H (y i) 1 := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← Finset.sum_coe_sort c.support]
    refine (Fintype.sum_equiv eqv (fun i ↦ (cv i * β (y i)) • _root_.RKHS.kerFun H (y i) 1)
      (fun a ↦ c a.1 • (β a.1 • _root_.RKHS.kerFun H a.1 1)) fun a ↦ ?_).symm
    simp [cv, y, smul_smul]
  have hre_nonneg : 0 ≤ (star cv ⬝ᵥ (Matrix.of fun i j ↦
      (M ^ 2 - star (β (y i)) * β (y j)) * _root_.RKHS.kernel H (y i) (y j) 1).mulVec cv).re :=
    (hPick m y).re_dotProduct_nonneg cv
  rw [re_pick_quadForm_eq_sub (fun x y ↦ _root_.RKHS.kernel H x y 1) M y (fun i ↦ β (y i)) cv,
    ← norm_sq_sum_smul_kerFun y cv, ← norm_sq_sum_smul_kerFun y (fun i ↦ cv i * β (y i)),
    ← he_eq, ← hf_eq] at hre_nonneg
  have hsq : ‖Finsupp.linearCombination ℂ (fun x : X ↦ β x • _root_.RKHS.kerFun H x 1) c‖ ^ 2 ≤
      (M * ‖Finsupp.linearCombination ℂ (fun x : X ↦ _root_.RKHS.kerFun H x 1) c‖) ^ 2 := by
    rw [mul_pow]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp hsq

/-- **Quiggin's Multiplier Extension Theorem (RKHS operator form).** Let `H` be a complex scalar
reproducing kernel Hilbert space over `X` whose kernel has the one-positive-square property, and let
`M₀` be the closed linear span of `{kerFun H x 1 | x ∈ X₀}` for `X₀ : Set X`. Every bounded linear
map `T : M₀ →L[ℂ] H` acting diagonally on `{kerFun H x 1 | x ∈ X₀}` via `α : X₀ → ℂ` extends to
a bounded linear operator `T̃ : H →L[ℂ] H` with `‖T̃‖ = ‖T‖` acting diagonally on all kernel
functions `kerFun H x 1` (`x : X`) via an extension `α̃ : X → ℂ` of `α`. -/
theorem exists_clm_extension_of_isOnePositiveSquareKernel
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [_root_.RKHS ℂ H X ℂ]
    (hk_one : IsOnePositiveSquareKernel (fun x y ↦ _root_.RKHS.kernel H x y 1))
    (X₀ : Set X) (α : X₀ → ℂ)
    (T : (Submodule.span ℂ (Set.range fun x : X₀ ↦
      _root_.RKHS.kerFun H x.1 1)).topologicalClosure →L[ℂ] H)
    (hT : ∀ x : X₀,
      T ⟨_root_.RKHS.kerFun H x.1 1,
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)⟩ =
          α x • _root_.RKHS.kerFun H x.1 1) :
    ∃ (TExt : H →L[ℂ] H) (αExt : X → ℂ),
      ‖TExt‖ = ‖T‖ ∧
      (∀ x : X, TExt (_root_.RKHS.kerFun H x 1) = αExt x • _root_.RKHS.kerFun H x 1) ∧
      (∀ x : X₀, αExt x.1 = α x) ∧
      ∀ m : (Submodule.span ℂ (Set.range fun x : X₀ ↦
        _root_.RKHS.kerFun H x.1 1)).topologicalClosure, TExt m = T m := by
  let S₀ : Submodule ℂ H :=
    Submodule.span ℂ (Set.range fun x : X₀ ↦ _root_.RKHS.kerFun H x.1 1)
  let M₀ : Submodule ℂ H := S₀.topologicalClosure
  let k : X → X → ℂ := fun x y ↦ _root_.RKHS.kernel H x y 1
  have hk_psd : (Matrix.of k).PosSemidef := posSemidef_scalar_kernel
  have hPick : ∀ (n : ℕ) (x : Fin n → X₀),
      (Matrix.of fun i j ↦
        (‖T‖ ^ 2 - star (α (x i)) * α (x j)) * k (x i).1 (x j).1).PosSemidef := by
    intro n x
    refine posSemidef_of_re_dotProduct_nonneg ?_ fun c ↦ ?_
    · ext i j
      rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, star_mul, star_sub]
      rw [show (‖T‖ ^ 2 : ℂ) = ((‖T‖ ^ 2 : ℝ) : ℂ) by norm_cast, Complex.star_def,
        Complex.conj_ofReal, ← Complex.star_def, star_mul, star_star, hk_one.conj_symm _ _]
      ring
    · let mem_x : Fin n → M₀ := fun i ↦
        ⟨_root_.RKHS.kerFun H (x i).1 1,
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x i, rfl⟩)⟩
      let f₀ : M₀ := ∑ i : Fin n, c i • mem_x i
      have hnorm_f₀ : ‖f₀‖ ^ 2 =
          (∑ i : Fin n, ∑ j : Fin n, star (c i) * k (x i).1 (x j).1 * c j).re := by
        change ‖(f₀ : H)‖ ^ 2 = _
        have hcoe : (f₀ : H) = ∑ i : Fin n, c i • _root_.RKHS.kerFun H (x i).1 1 := by
          simp [f₀, mem_x]
        rw [hcoe]; exact norm_sq_sum_smul_kerFun (fun i ↦ (x i).1) c
      have hTf₀ : T f₀ = ∑ i : Fin n, (c i * α (x i)) • _root_.RKHS.kerFun H (x i).1 1 := by
        simp only [f₀, map_sum, map_smul, mem_x, hT]
        exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
      have hnorm_Tf₀ : ‖T f₀‖ ^ 2 =
          (∑ i : Fin n, ∑ j : Fin n,
            star (c i * α (x i)) * k (x i).1 (x j).1 * (c j * α (x j))).re := by
        rw [hTf₀]; exact norm_sq_sum_smul_kerFun (fun i ↦ (x i).1) (fun i ↦ c i * α (x i))
      have hle_T : ‖T f₀‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f₀‖ ^ 2 := by
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
          (T.le_opNorm f₀)
      rw [re_pick_quadForm_eq_sub k ‖T‖ (fun i ↦ (x i).1) (fun i ↦ α (x i)) c,
        ← hnorm_f₀, ← hnorm_Tf₀]
      linarith
  obtain ⟨αExt, hαExt_ext, hαExt_psd⟩ :=
    exists_multiplier_extension_of_posSemidef_of_isOnePositiveSquareKernel
      hk_psd hk_one X₀ α (norm_nonneg T) hPick
  let e : (X →₀ ℂ) →ₗ[ℂ] H :=
    Finsupp.linearCombination ℂ fun x : X ↦ _root_.RKHS.kerFun H x 1
  let f : (X →₀ ℂ) →ₗ[ℂ] H :=
    Finsupp.linearCombination ℂ fun x : X ↦ αExt x • _root_.RKHS.kerFun H x 1
  have hdense : DenseRange e := by
    change Dense (LinearMap.range e : Set H)
    rw [Finsupp.range_linearCombination, Submodule.dense_iff_topologicalClosure_eq_top]
    have hspan : Submodule.span ℂ {_root_.RKHS.kerFun H x v | (x) (v)} =
        Submodule.span ℂ (Set.range fun x : X ↦ _root_.RKHS.kerFun H x 1) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨x, v, rfl⟩
        have hv : _root_.RKHS.kerFun H x v = v • _root_.RKHS.kerFun H x 1 := by
          rw [← map_smul]; simp
        rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
      · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, 1, rfl⟩
    rw [← hspan]; exact _root_.RKHS.kerFun_dense H
  have hbound : ∀ c : X →₀ ℂ, ‖f c‖ ≤ ‖T‖ * ‖e c‖ :=
    finsupp_pick_norm_le (norm_nonneg T) αExt hαExt_psd
  let TExt : H →L[ℂ] H := f.extendOfNorm e
  have hTExt_ker : ∀ x : X,
      TExt (_root_.RKHS.kerFun H x 1) = αExt x • _root_.RKHS.kerFun H x 1 := fun x ↦ by
    simpa [TExt, e, f] using LinearMap.extendOfNorm_eq hdense ⟨‖T‖, hbound⟩ (Finsupp.single x 1)
  have hTExt_norm_le : ‖TExt‖ ≤ ‖T‖ :=
    LinearMap.opNorm_extendOfNorm_le hdense (norm_nonneg T) hbound
  have hTExt_span : ∀ g (hg : g ∈ S₀), TExt g = T ⟨g, Submodule.le_topologicalClosure _ hg⟩ := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem z hz => obtain ⟨x, rfl⟩ := hz; rw [hTExt_ker x.1, hαExt_ext x, hT x]
    | zero =>
      have hz : (⟨0, Submodule.le_topologicalClosure S₀ (zero_mem S₀)⟩ : M₀) = 0 := rfl
      rw [hz, map_zero, map_zero]
    | add u v hu hv ihu ihv =>
      have hsum : (⟨u + v, Submodule.le_topologicalClosure S₀ (add_mem hu hv)⟩ : M₀) =
          ⟨u, Submodule.le_topologicalClosure S₀ hu⟩ +
            ⟨v, Submodule.le_topologicalClosure S₀ hv⟩ := rfl
      rw [hsum, map_add, map_add, ihu, ihv]
    | smul c u hu ihu =>
      have hsm : (⟨c • u, Submodule.le_topologicalClosure S₀ (Submodule.smul_mem _ c hu)⟩ : M₀) =
          c • ⟨u, Submodule.le_topologicalClosure S₀ hu⟩ := rfl
      rw [hsm, map_smul, map_smul, ihu]
  have hTExt_M₀ : ∀ m : M₀, TExt m = T m := fun m ↦ by
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
      (m.2 : (m : H) ∈ closure (S₀ : Set H))
    let u' : ℕ → M₀ := fun n ↦ ⟨u n, Submodule.le_topologicalClosure _ (hu_mem n)⟩
    have hu'_lim : Filter.Tendsto u' Filter.atTop (nhds m) := tendsto_subtype_rng.mpr hu_lim
    have hL1 : Filter.Tendsto (fun n ↦ TExt (u n)) Filter.atTop (nhds (TExt m)) :=
      (TExt.continuous.tendsto (m : H)).comp hu_lim
    have hL2 : Filter.Tendsto (fun n ↦ TExt (u n)) Filter.atTop (nhds (T m)) :=
      ((T.continuous.tendsto m).comp hu'_lim).congr fun n ↦ (hTExt_span (u n) (hu_mem n)).symm
    exact tendsto_nhds_unique hL1 hL2
  have hT_norm_le : ‖T‖ ≤ ‖TExt‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg TExt) fun m ↦ ?_
    rw [← hTExt_M₀ m]; exact TExt.le_opNorm (m : H)
  exact ⟨TExt, αExt, le_antisymm hTExt_norm_le hT_norm_le, hTExt_ker, hαExt_ext, hTExt_M₀⟩

end QuigginExtension

/-! ### Concrete Drury--Arveson and Bergman witnesses -/

section Witnesses

/-- The Drury--Arveson kernel `druryArvesonKernel d` on the open unit ball $\mathbb{B}_d$ is a
one-positive-square kernel for every `d : ℕ`. -/
theorem isOnePositiveSquareKernel_druryArvesonKernel (d : ℕ) :
    IsOnePositiveSquareKernel (druryArvesonKernel d) := by
  refine isOnePositiveSquareKernel_of_rankOne_sub ?_ ?_ ?_ ?_
  · intro x y; rw [druryArvesonKernel_apply]
    exact inv_ne_zero (one_sub_inner_ne_zero_of_mem_ball x.2 y.2)
  · intro x y
    simp only [druryArvesonKernel_apply, star_inv₀, star_sub, star_one, RCLike.star_def,
      inner_conj_symm]
  · intro x
    have hx_lt : ‖x.1‖ ^ 2 < 1 := by
      have hx : ‖x.1‖ < 1 := mem_ball_zero_iff.mp x.2; nlinarith [norm_nonneg x.1]
    have hinv : (1 - ⟪x.1, x.1⟫_ℂ)⁻¹ = (((1 - ‖x.1‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [druryArvesonKernel_apply, hinv, Complex.ofReal_re]
    exact inv_pos.mpr (sub_pos.mpr hx_lt)
  · intro n _ x
    refine ⟨fun _ ↦ (1 : ℂ), fun c hc ↦ ?_⟩
    have hsum_c : ∑ i : Fin n, c i = 0 := by simpa [dotProduct] using hc
    let L : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j ↦ (druryArvesonKernel d (x i) (x j))⁻¹
    have hL_entry : ∀ i j, L i j = 1 - ⟪(x j).1, (x i).1⟫_ℂ := fun i j ↦ by
      simp [L, druryArvesonKernel_apply]
    let z : EuclideanSpace ℂ (Fin d) := ∑ i : Fin n, star (c i) • (x i).1
    have hquad : star c ⬝ᵥ L.mulVec c = -⟪z, z⟫_ℂ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hL_entry, Finset.mul_sum]
      have h1 : (∑ i : Fin n, ∑ j : Fin n, star (c i) * (1 - ⟪(x j).1, (x i).1⟫_ℂ) * c j) =
          (∑ i : Fin n, star (c i)) * (∑ j : Fin n, c j) -
            ∑ i : Fin n, ∑ j : Fin n, star (c i) * ⟪(x j).1, (x i).1⟫_ℂ * c j := by
        simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_one]; congr 1
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.mul_sum]
      have h2 : ⟪z, z⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n, star (c i) * ⟪(x j).1, (x i).1⟫_ℂ * c j := by
        dsimp only [z]
        rw [sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.star_def,
          starRingEnd_self_apply]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      change ∑ i : Fin n, ∑ j : Fin n, star (c i) * ((1 - ⟪(x j).1, (x i).1⟫_ℂ) * c j) = -⟪z, z⟫_ℂ
      simp_rw [← mul_assoc]; rw [h1, hsum_c, mul_zero, zero_sub, h2]
    rw [hquad, Complex.neg_re]
    have hnn : 0 ≤ (⟪z, z⟫_ℂ).re := by change 0 ≤ RCLike.re ⟪z, z⟫_ℂ; exact inner_self_nonneg
    linarith

/-- Quiggin's multiplier extension theorem specialized to the Drury--Arveson reproducing kernel
Hilbert space `_root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d))`. -/
theorem exists_clm_extension_druryArveson (d : ℕ)
    (X₀ : Set (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)) (α : X₀ → ℂ)
    (T : Submodule.topologicalClosure (Submodule.span ℂ (Set.range fun x : X₀ ↦
      _root_.RKHS.kerFun
        (_root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d))) x.1 1)) →L[ℂ]
      _root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d)))
    (hT : ∀ x : X₀,
      T ⟨_root_.RKHS.kerFun
          (_root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d))) x.1 1,
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)⟩ =
          α x • _root_.RKHS.kerFun
            (_root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d))) x.1 1) :
    ∃ (TExt : _root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d)) →L[ℂ]
          _root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d)))
        (αExt : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ),
      ‖TExt‖ = ‖T‖ ∧
      (∀ x, TExt (_root_.RKHS.kerFun
          (_root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d))) x 1) =
        αExt x • _root_.RKHS.kerFun
          (_root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d))) x 1) ∧
      (∀ x : X₀, αExt x.1 = α x) ∧
      ∀ m : Submodule.topologicalClosure (Submodule.span ℂ (Set.range fun x : X₀ ↦
        _root_.RKHS.kerFun
          (_root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d))) x.1 1)),
        TExt m = T m := by
  refine exists_clm_extension_of_isOnePositiveSquareKernel ?_ X₀ α T hT
  refine (isOnePositiveSquareKernel_congr fun z w ↦ ?_).mpr
    (isOnePositiveSquareKernel_druryArvesonKernel d)
  simp [_root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply]

private lemma ball_unit_half_mem {d : ℕ} (hd : 0 < d) (c : ℂ) (hc : ‖c‖ = 1 / 2) :
    (c • EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)) ∈
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
  rw [mem_ball_zero_iff, norm_smul, hc]
  simp [EuclideanSpace.single]
  norm_num

/-- **Positive `[Nontrivial]` Quiggin extension witness (Drury--Arveson space):** for `d ≥ 1`, on
the nontrivial Drury--Arveson RKHS `H` over $\mathbb{B}_d$, two-point non-constant interpolation
`0 ↦ 0`, `(1/2)e₀ ↦ 1/2` is realized by a norm-`1` subspace operator `T` and extends to
`T̃ : H →L[ℂ] H` with `‖T̃‖ = 1`. -/
theorem exists_nontrivial_druryArveson_multiplier_extension {d : ℕ} (hd : 0 < d) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : _root_.RKHS ℂ H (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) ℂ),
      Nontrivial H ∧
      ∃ (z₀ z₁ : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
        (TExt : H →L[ℂ] H) (αExt : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ),
        z₀ ≠ z₁ ∧ ‖TExt‖ = 1 ∧
          αExt z₀ = 0 ∧ αExt z₁ = (2 : ℂ)⁻¹ ∧
          ∀ z, TExt (_root_.RKHS.kerFun H z 1) = αExt z • _root_.RKHS.kerFun H z 1 := by
  let H := _root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d))
  have hH_nt : Nontrivial H := nontrivial_ofKernel_scalarKernelMatrix_of_ne_zero
    (x₀ := ⟨0, Metric.mem_ball_self zero_lt_one⟩) (by simp [druryArvesonKernel_zero_left])
  let e₀ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let z₀ : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let z₁ : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 :=
    ⟨(2 : ℂ)⁻¹ • e₀, ball_unit_half_mem hd (2 : ℂ)⁻¹ (by norm_num)⟩
  have hz_ne : z₀ ≠ z₁ := fun h ↦ by
    have hval := congrArg (fun z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦ ‖z.1‖) h
    simp [z₀, z₁, norm_smul, he₀_norm] at hval
  let X₀ : Set (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) := {z₀, z₁}
  let α : X₀ → ℂ := fun x ↦ if x.1 = z₀ then 0 else (2 : ℂ)⁻¹
  let M₀ := Submodule.topologicalClosure
    (Submodule.span ℂ (Set.range fun x : X₀ ↦ _root_.RKHS.kerFun H x.1 1))
  let k₀ : H := _root_.RKHS.kerFun H z₀ 1
  let k₁ : H := _root_.RKHS.kerFun H z₁ 1
  have hk₀_mem : k₀ ∈ M₀ :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨z₀, by simp [X₀]⟩, rfl⟩)
  have hk₁_mem : k₁ ∈ M₀ :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨z₁, by simp [X₀]⟩, rfl⟩)
  have he₀_self : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀_norm]; norm_num
  have hz₁_inner : ⟪z₁.1, z₁.1⟫_ℂ = (4 : ℂ)⁻¹ := by
    simp only [z₁, inner_smul_left, inner_smul_right, he₀_self, map_inv₀, map_ofNat]; norm_num
  have hk00 : ⟪k₀, k₀⟫_ℂ = 1 := by
    rw [inner_kerFun_one]
    simp [H, z₀, _root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply,
      druryArvesonKernel_zero_left]
  have hk01 : ⟪k₀, k₁⟫_ℂ = 1 := by
    rw [inner_kerFun_one]
    simp [H, z₀, _root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply,
      druryArvesonKernel_zero_left]
  have hk10 : ⟪k₁, k₀⟫_ℂ = 1 := by
    rw [inner_kerFun_one]
    simp [H, z₀, _root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply,
      druryArvesonKernel_zero_right]
  have hk11 : ⟪k₁, k₁⟫_ℂ = (4 : ℂ) / 3 := by
    rw [inner_kerFun_one]
    simp only [H, _root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply_one,
      druryArvesonKernel_apply, hz₁_inner]; norm_num
  let u : Fin 2 → M₀ := ![⟨k₀, hk₀_mem⟩, ⟨k₁, hk₁_mem⟩]
  let w : Fin 2 → H := ![0, (2 : ℂ)⁻¹ • k₁]
  have hgram : (Matrix.gram ℂ u - Matrix.gram ℂ w).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_gram ℂ u).sub (Matrix.isHermitian_gram ℂ w)) fun c ↦ ?_
    have hmat : Matrix.gram ℂ u - Matrix.gram ℂ w = Matrix.of ![![1, 1], ![1, 1]] := by
      ext i j; fin_cases i <;> fin_cases j
      · change ⟪k₀, k₀⟫_ℂ - ⟪(0 : H), (0 : H)⟫_ℂ = 1; rw [hk00]; simp
      · change ⟪k₀, k₁⟫_ℂ - ⟪(0 : H), (2 : ℂ)⁻¹ • k₁⟫_ℂ = 1; simp [hk01]
      · change ⟪k₁, k₀⟫_ℂ - ⟪(2 : ℂ)⁻¹ • k₁, (0 : H)⟫_ℂ = 1; simp [hk10]
      · change ⟪k₁, k₁⟫_ℂ - ⟪(2 : ℂ)⁻¹ • k₁, (2 : ℂ)⁻¹ • k₁⟫_ℂ = 1
        simp only [inner_smul_left, inner_smul_right, hk11, map_inv₀, map_ofNat]; norm_num
    rw [hmat]
    have hquad : star c ⬝ᵥ (Matrix.of ![![(1 : ℂ), 1], ![1, 1]]).mulVec c =
        star (c 0 + c 1) * (c 0 + c 1) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hquad, star_mul_self_eq_norm_sq]
    exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩
  obtain ⟨T, hT_norm_le, hT_eq⟩ :=
    (InnerProductSpace.gram_sub_posSemidef_iff_exists_contraction u w).mp hgram
  have hT_z₀ : T ⟨k₀, hk₀_mem⟩ = 0 := by simpa [u, w] using hT_eq 0
  have hT_z₁ : T ⟨k₁, hk₁_mem⟩ = (2 : ℂ)⁻¹ • k₁ := by simpa [u, w] using hT_eq 1
  have hT_cond : ∀ x : X₀,
      T ⟨_root_.RKHS.kerFun H x.1 1,
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)⟩ =
          α x • _root_.RKHS.kerFun H x.1 1 := fun ⟨x, hx⟩ ↦ by
    dsimp only [α]
    rcases hx with rfl | rfl
    · split_ifs with h
      · rw [zero_smul]; exact hT_z₀
      · exact absurd rfl h
    · split_ifs with h
      · exact absurd h hz_ne.symm
      · exact hT_z₁
  have hT_norm_ge : 1 ≤ ‖T‖ := by
    let m : M₀ := ⟨k₁ - k₀, sub_mem hk₁_mem hk₀_mem⟩
    have hm_norm : ‖m‖ ^ 2 = (1 / 3 : ℝ) := by
      change ‖k₁ - k₀‖ ^ 2 = (1 / 3 : ℝ)
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        hk00, hk01, hk10, hk11]; norm_num
    have hTm : T m = (2 : ℂ)⁻¹ • k₁ := by
      change T (⟨k₁, hk₁_mem⟩ - ⟨k₀, hk₀_mem⟩) = _; rw [map_sub, hT_z₁, hT_z₀, sub_zero]
    have hTm_norm : ‖T m‖ ^ 2 = (1 / 3 : ℝ) := by
      rw [hTm, ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, hk11]; norm_num
    have hsq : ‖T m‖ ^ 2 ≤ (‖T‖ * ‖m‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg (T m)) (mul_nonneg (norm_nonneg T) (norm_nonneg m))).mpr
        (T.le_opNorm m)
    rw [mul_pow, hTm_norm, hm_norm] at hsq
    have hT2 : 1 ≤ ‖T‖ ^ 2 := by linarith
    nlinarith [norm_nonneg T]
  obtain ⟨TExt, αExt, hTExt_norm, hTExt_ker, hαExt_ext, _⟩ :=
    exists_clm_extension_druryArveson d X₀ α T hT_cond
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hH_nt, z₀, z₁, TExt, αExt,
    hz_ne, hTExt_norm.trans (le_antisymm hT_norm_le hT_norm_ge), ?_, ?_, hTExt_ker⟩
  · simpa [α] using hαExt_ext ⟨z₀, by simp [X₀]⟩
  · simpa [α, hz_ne.symm] using hαExt_ext ⟨z₁, by simp [X₀]⟩

/-- **Sharpness witness (Bergman kernel):** for `d ≥ 1`, the Bergman-type kernel
`(z, w) ↦ ((1 - ⟪w, z⟫_ℂ) ^ 2)⁻¹` on $\mathbb{B}_d$ fails `IsOnePositiveSquareKernel` at `3`
points (`0`, `(1/2)e₀`, `-(1/2)e₀`), where the reciprocal matrix has two positive eigenvalues. -/
theorem not_isOnePositiveSquareKernel_bergman {d : ℕ} (hd : 0 < d) :
    ¬ IsOnePositiveSquareKernel
      (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        ((1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : EuclideanSpace ℂ (Fin d))⟫_ℂ) ^ 2)⁻¹) := by
  intro hk
  let e₀ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let z₀ : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let z₁ : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 :=
    ⟨(2 : ℂ)⁻¹ • e₀, ball_unit_half_mem hd (2 : ℂ)⁻¹ (by norm_num)⟩
  let z₂ : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 :=
    ⟨-(2 : ℂ)⁻¹ • e₀, ball_unit_half_mem hd (-(2 : ℂ)⁻¹) (by norm_num)⟩
  let x : Fin 3 → Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := ![z₀, z₁, z₂]
  obtain ⟨hL, hcard⟩ := hk.2.2 3 (by decide) x
  let L : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ (((1 - ⟪(x j).1, (x i).1⟫_ℂ) ^ 2)⁻¹)⁻¹
  have he₀_self : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀_norm]; norm_num
  have h11 : ⟪z₁.1, z₁.1⟫_ℂ = (4 : ℂ)⁻¹ := by
    simp only [z₁, inner_smul_left, inner_smul_right, he₀_self, map_inv₀, map_ofNat]; norm_num
  have h22 : ⟪z₂.1, z₂.1⟫_ℂ = (4 : ℂ)⁻¹ := by
    simp only [z₂, inner_smul_left, inner_smul_right, he₀_self, map_neg, map_inv₀, map_ofNat]
    norm_num
  have h12 : ⟪z₁.1, z₂.1⟫_ℂ = -(4 : ℂ)⁻¹ := by
    simp only [z₁, z₂, inner_smul_left, inner_smul_right, he₀_self, map_inv₀, map_ofNat]; norm_num
  have h21 : ⟪z₂.1, z₁.1⟫_ℂ = -(4 : ℂ)⁻¹ := by
    simp only [z₁, z₂, inner_smul_left, inner_smul_right, he₀_self, map_neg, map_inv₀, map_ofNat]
    norm_num
  have hz₀ : z₀.1 = 0 := rfl
  have hL_eq : L = Matrix.of ![![1, 1, 1], ![1, 9 / 16, 25 / 16], ![1, 25 / 16, 9 / 16]] := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp [L, x] <;>
      simp only [inv_inv, hz₀, inner_zero_left, inner_zero_right, h11, h12, h21, h22] <;> norm_num
  let u₁ : Fin 3 → ℂ := ![1, 0, 0]
  let u₂ : Fin 3 → ℂ := ![0, 1, 1]
  have hpos : ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 →
      0 < (star (a • u₁ + b • u₂) ⬝ᵥ L.mulVec (a • u₁ + b • u₂)).re := fun a b hab ↦ by
    have hquad : star (a • u₁ + b • u₂) ⬝ᵥ L.mulVec (a • u₁ + b • u₂) =
        star (a + 2 * b) * (a + 2 * b) + (1 / 4 : ℂ) * (star b * b) := by
      rw [hL_eq]; simp [u₁, u₂, dotProduct, Fin.sum_univ_three]; ring
    rw [hquad, star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.ofReal_re]
    rcases hab with ha | hb
    · by_cases hb0 : b = 0
      · subst hb0; simp [sq_pos_of_pos (norm_pos_iff.mpr ha)]
      · linarith [sq_nonneg ‖a + 2 * b‖, mul_pos (by norm_num : (0 : ℝ) < 1 / 4)
          (sq_pos_of_pos (norm_pos_iff.mpr hb0))]
    · linarith [sq_nonneg ‖a + 2 * b‖, mul_pos (by norm_num : (0 : ℝ) < 1 / 4)
        (sq_pos_of_pos (norm_pos_iff.mpr hb))]
  exact not_card_pos_eigenvalues_le_one_of_two_pos_subspace hL u₁ u₂ hpos hcard.le

end Witnesses

end PaperLib.RKHS

end
