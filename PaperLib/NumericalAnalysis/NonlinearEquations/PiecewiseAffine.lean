module

public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import PaperLib.Topology.BorsukUlam.InvarianceDomain

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Continuous Piecewise Affine Maps and the Fujisawa–Kuh Theorem

This module develops nested leading principal submatrix restrictions and P-matrix positivity of
leading principal minors (building on `PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower`),
the algebraic and Lipschitz calculus of continuous piecewise affine maps on $\mathbb{R}^n$
(Scholtes 2012, Chapter 2), and the Fujisawa–Kuh Global Homeomorphism Theorem (Fujisawa and Kuh
1972, Theorem 1):

1. **Nested leading principal submatrices and P-matrix minors (`Matrix`)**:
   `Matrix.leadingPrincipalSubmatrix_leadingPrincipalSubmatrix` and strict positivity and
   invertibility for P-matrices (`Matrix.IsPMatrix.leadingPrincipalMinor_pos`,
   `Matrix.IsPMatrix.leadingPrincipalMinor_ne_zero`,
   `Matrix.IsPMatrix.isUnit_leadingPrincipalSubmatrix`).
2. **Continuous piecewise affine maps (`NumericalAnalysis.NonlinearEquations`)**:
   `IsPiecewiseAffine`, global Lipschitz continuity (`IsPiecewiseAffine.lipschitzWith`),
   monotonicity in the affine selection (`IsPiecewiseAffine.mono`), and closure under affine maps,
   addition, negation, subtraction, scalar multiplication, and composition
   (`isPiecewiseAffine_affine`, `IsPiecewiseAffine.add`, `IsPiecewiseAffine.neg`,
   `IsPiecewiseAffine.sub`, `IsPiecewiseAffine.smul`, `IsPiecewiseAffine.comp`).
3. **Fujisawa–Kuh Global Homeomorphism Theorem**: if $f : \mathbb{R}^n \to \mathbb{R}^n$ is
   continuous piecewise affine subordinate to a finite collection of affine pieces whose leading
   principal minors of every order $1 \le l \le n$ are nonzero and share a common strict sign, then
   $f$ is globally antilipschitz (`exists_mul_norm_sub_le_of_isPiecewiseAffine`,
   `antilipschitzWith_of_isPiecewiseAffine`), bijective (`bijective_of_isPiecewiseAffine`), an
   open map (`isOpenMap_of_isPiecewiseAffine`), and induces a global homeomorphism
   $\mathbb{R}^n \simeq_{\mathrm{top}} \mathbb{R}^n$ (`homeomorphOfIsPiecewiseAffine`,
   `nonempty_homeomorph_of_isPiecewiseAffine`), specializing directly to piecewise affine maps with
   P-matrix Jacobians (`bijective_of_isPiecewiseAffine_of_isPMatrix`,
   `isOpenMap_of_isPiecewiseAffine_of_isPMatrix`).
4. **Positive and sharpness witnesses**: a two-dimensional piecewise linear homeomorphism
   `twoDimReLUShift` ($x_i \mapsto x_i + \max(x_i, 0)$) and a one-dimensional counterexample
   `oneDimAbsMap` ($x_0 \mapsto |x_0|$) whose leading principal minors are nonzero ($1$ and $-1$)
   yet fail injectivity due to opposite signs (`exists_not_injective_isPiecewiseAffine_fin_one`).

## Main declarations

- `Matrix.leadingPrincipalSubmatrix_leadingPrincipalSubmatrix`,
  `Matrix.IsPMatrix.leadingPrincipalMinor_pos`, `Matrix.IsPMatrix.leadingPrincipalMinor_ne_zero`,
  `Matrix.IsPMatrix.isUnit_leadingPrincipalSubmatrix`: nested leading principal submatrices and
  P-matrix leading principal minor positivity.
- `NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine`,
  `NumericalAnalysis.NonlinearEquations.isPiecewiseAffine_def`,
  `NumericalAnalysis.NonlinearEquations.isPiecewiseAffine_iff`,
  `NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine.continuous`,
  `NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine.exists_piece`,
  `NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine.nonempty_pieces`,
  `NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine.mono`,
  `NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine.congr`,
  `NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine.lipschitzWith`,
  `NumericalAnalysis.NonlinearEquations.isPiecewiseAffine_affine`,
  `NumericalAnalysis.NonlinearEquations.isPiecewiseAffine_linear`,
  `NumericalAnalysis.NonlinearEquations.isPiecewiseAffine_const`,
  `NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine.add`,
  `NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine.neg`,
  `NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine.sub`,
  `NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine.smul`,
  `NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine.comp`: continuous piecewise affine maps.
- `NumericalAnalysis.NonlinearEquations.exists_mul_norm_sub_le_of_isPiecewiseAffine`,
  `NumericalAnalysis.NonlinearEquations.antilipschitzWith_of_isPiecewiseAffine`,
  `NumericalAnalysis.NonlinearEquations.bijective_of_isPiecewiseAffine`,
  `NumericalAnalysis.NonlinearEquations.isOpenMap_of_isPiecewiseAffine`,
  `NumericalAnalysis.NonlinearEquations.homeomorphOfIsPiecewiseAffine`,
  `NumericalAnalysis.NonlinearEquations.homeomorphOfIsPiecewiseAffine_apply`,
  `NumericalAnalysis.NonlinearEquations.nonempty_homeomorph_of_isPiecewiseAffine`,
  `NumericalAnalysis.NonlinearEquations.bijective_of_isPiecewiseAffine_of_isPMatrix`,
  `NumericalAnalysis.NonlinearEquations.isOpenMap_of_isPiecewiseAffine_of_isPMatrix`:
  Fujisawa–Kuh Global Homeomorphism Theorem.
- `NumericalAnalysis.NonlinearEquations.twoDimReLUShift`,
  `NumericalAnalysis.NonlinearEquations.twoDimReLUShiftPieces`,
  `NumericalAnalysis.NonlinearEquations.isPiecewiseAffine_twoDimReLUShift`,
  `NumericalAnalysis.NonlinearEquations.bijective_twoDimReLUShift`,
  `NumericalAnalysis.NonlinearEquations.isOpenMap_twoDimReLUShift`,
  `NumericalAnalysis.NonlinearEquations.oneDimAbsMap`,
  `NumericalAnalysis.NonlinearEquations.exists_not_injective_isPiecewiseAffine_fin_one`:
  concrete positive and sharpness witnesses.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### Nested leading principal submatrices and P-matrix minors -/

section PMatrixLeadingMinor

/-- Restricting a leading principal submatrix to a smaller leading block agrees with taking the
smaller leading principal submatrix directly. -/
@[simp, grind =]
theorem leadingPrincipalSubmatrix_leadingPrincipalSubmatrix {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) {m l : ℕ} (hl : l ≤ m) (hm : m ≤ n) :
    (A.leadingPrincipalSubmatrix hm).leadingPrincipalSubmatrix hl =
      A.leadingPrincipalSubmatrix (hl.trans hm) := by
  ext i j
  rfl

/-- Every nonempty leading principal minor (`1 ≤ l ≤ n`) of a P-matrix `A` is strictly positive. -/
theorem IsPMatrix.leadingPrincipalMinor_pos {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsPMatrix) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ n) :
    0 < A.leadingPrincipalMinor hl₂ := by
  rw [leadingPrincipalMinor_eq_principalMinor]
  have hne : (Finset.univ : Finset (Fin l)).Nonempty := ⟨⟨0, hl₁⟩, Finset.mem_univ _⟩
  exact hA.principalMinor_pos hne.map

/-- Every nonempty leading principal minor (`1 ≤ l ≤ n`) of a P-matrix `A` is nonzero. -/
theorem IsPMatrix.leadingPrincipalMinor_ne_zero {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsPMatrix) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ n) :
    A.leadingPrincipalMinor hl₂ ≠ 0 :=
  (hA.leadingPrincipalMinor_pos hl₁ hl₂).ne'

/-- Every leading principal submatrix (`0 ≤ l ≤ n`) of a P-matrix `A` over a partially ordered
field is invertible (`IsUnit`). -/
theorem IsPMatrix.isUnit_leadingPrincipalSubmatrix {n : ℕ} {R : Type*} [Field R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsPMatrix) (l : ℕ) (hl : l ≤ n) :
    IsUnit (A.leadingPrincipalSubmatrix hl) := by
  rw [isUnit_iff_isUnit_det, ← leadingPrincipalMinor_def]
  rcases Nat.eq_zero_or_pos l with rfl | hl₁
  · rw [leadingPrincipalMinor_zero]
    exact isUnit_one
  · exact (hA.leadingPrincipalMinor_ne_zero hl₁ hl).isUnit

end PMatrixLeadingMinor

end Matrix

namespace NumericalAnalysis.NonlinearEquations

/-! ### Continuous piecewise affine maps on $\mathbb{R}^n$ -/

section PiecewiseAffineDefs

variable {n m : ℕ}

/-- A map `f : (Fin n → ℝ) → (Fin m → ℝ)` is **continuous piecewise affine** subordinate to a
finite selection `pieces : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))` (Scholtes 2012,
Chapter 2) if `f` is continuous and at every `x : Fin n → ℝ` agrees with `p.1 *ᵥ x + p.2` for
some `p ∈ pieces`. -/
def IsPiecewiseAffine (f : (Fin n → ℝ) → (Fin m → ℝ))
    (pieces : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))) : Prop :=
  Continuous f ∧ ∀ x : Fin n → ℝ, ∃ p ∈ pieces, f x = p.1 *ᵥ x + p.2

/-- Definitional expansion of `IsPiecewiseAffine`. -/
theorem isPiecewiseAffine_def (f : (Fin n → ℝ) → (Fin m → ℝ))
    (pieces : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))) :
    IsPiecewiseAffine f pieces ↔
      Continuous f ∧ ∀ x : Fin n → ℝ, ∃ p ∈ pieces, f x = p.1 *ᵥ x + p.2 :=
  Iff.rfl

/-- Unfolding characterization of `IsPiecewiseAffine`. -/
@[simp, grind =]
theorem isPiecewiseAffine_iff {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {pieces : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))} :
    IsPiecewiseAffine f pieces ↔
      Continuous f ∧ ∀ x : Fin n → ℝ, ∃ p ∈ pieces, f x = p.1 *ᵥ x + p.2 :=
  Iff.rfl

/-- A continuous piecewise affine map is continuous. -/
theorem IsPiecewiseAffine.continuous {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {pieces : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))}
    (hf : IsPiecewiseAffine f pieces) : Continuous f :=
  hf.1

/-- At every point `x : Fin n → ℝ`, a continuous piecewise affine map agrees with some affine
piece `p ∈ pieces`. -/
theorem IsPiecewiseAffine.exists_piece {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {pieces : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))}
    (hf : IsPiecewiseAffine f pieces) (x : Fin n → ℝ) :
    ∃ p ∈ pieces, f x = p.1 *ᵥ x + p.2 :=
  hf.2 x

/-- Any affine selection supporting a continuous piecewise affine map is nonempty. -/
theorem IsPiecewiseAffine.nonempty_pieces {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {pieces : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))}
    (hf : IsPiecewiseAffine f pieces) : pieces.Nonempty := by
  obtain ⟨p, hp, _⟩ := hf.exists_piece 0
  exact ⟨p, hp⟩

/-- Enlarging the finite set of affine pieces preserves `IsPiecewiseAffine`. -/
theorem IsPiecewiseAffine.mono {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {pieces pieces' : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))}
    (hf : IsPiecewiseAffine f pieces) (hsub : pieces ⊆ pieces') :
    IsPiecewiseAffine f pieces' :=
  ⟨hf.1, fun x ↦ by
    obtain ⟨p, hp, hfx⟩ := hf.2 x
    exact ⟨p, hsub hp, hfx⟩⟩

/-- Pointwise equality of functions preserves `IsPiecewiseAffine`. -/
theorem IsPiecewiseAffine.congr {f g : (Fin n → ℝ) → (Fin m → ℝ)}
    {pieces : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))}
    (hf : IsPiecewiseAffine f pieces) (hfg : ∀ x, f x = g x) :
    IsPiecewiseAffine g pieces := by
  have heq : f = g := funext hfg
  rwa [← heq]

end PiecewiseAffineDefs

section PiecewiseAffineLipschitzAndClosure

private noncomputable def matrixRowSumNNNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : NNReal :=
  Finset.univ.sup fun i : Fin m ↦ ∑ j : Fin n, ‖A i j‖₊

private lemma norm_mulVec_le_matrixRowSumNNNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    ‖A *ᵥ v‖ ≤ (matrixRowSumNNNorm A : ℝ) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg v))]
  intro i
  simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc
    |∑ j : Fin n, A i j * v j| ≤ ∑ j : Fin n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |A i j| * |v j| := by simp [abs_mul]
    _ ≤ ∑ j : Fin n, |A i j| * ‖v‖ :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
          (abs_nonneg _)
    _ = (∑ j : Fin n, |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (matrixRowSumNNNorm A : ℝ) * ‖v‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
      have hle : (∑ j : Fin n, ‖A i j‖₊) ≤ matrixRowSumNNNorm A :=
        Finset.le_sup (f := fun r : Fin m ↦ ∑ j : Fin n, ‖A r j‖₊) (Finset.mem_univ i)
      simpa using NNReal.coe_le_coe.mpr hle

private lemma lipschitzWith_of_continuous_of_finset_piecewise {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [T2Space F]
    {f : E → F} (hf_cont : Continuous f) (S : Finset ι) (g : ι → E → F) {K : NNReal}
    (hg_lip : ∀ i ∈ S, LipschitzWith K (g i))
    (hcover : ∀ x : E, ∃ i ∈ S, f x = g i x) :
    LipschitzWith K f := by
  classical
  refine LipschitzWith.of_dist_le_mul fun y x ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_step (t₁ t₂ : ℝ) : γ t₂ - γ t₁ = (t₂ - t₁) • (y - x) := by
    simp only [γ]
    module
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ‖f (γ t) - f x‖ ≤ (K : ℝ) * ‖y - x‖ * t}
  have h0_mem : (0 : ℝ) ∈ T := by
    simp [T, γ]
  have hT_closed : IsClosed T :=
    isClosed_Icc.inter
      (isClosed_le ((hf_cont.comp hγ_cont).sub continuous_const).norm
        (continuous_const.mul continuous_id))
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hts_mem : sSup T ∈ T := hT_closed.csSup_mem ⟨0, h0_mem⟩ hT_bdd
  set ts := sSup T
  have hts_eq_one : ts = 1 := by
    by_contra hne
    have hts_lt : ts < 1 := lt_of_le_of_ne hts_mem.1.2 hne
    let Ioff := S.filter (fun i ↦ f (γ ts) ≠ g i (γ ts))
    have hU_open : IsOpen (⋂ i ∈ Ioff, ({t : ℝ | f (γ t) ≠ g i (γ t)} : Set ℝ)) := by
      refine isOpen_biInter_finset fun i hi ↦ ?_
      exact isOpen_ne_fun (hf_cont.comp hγ_cont)
        ((hg_lip i (Finset.mem_filter.mp hi).1).continuous.comp hγ_cont)
    have hts_mem_U : ts ∈ ⋂ i ∈ Ioff, {t : ℝ | f (γ t) ≠ g i (γ t)} := by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Ioff, Finset.mem_filter]
      exact fun _ hi ↦ hi.2
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open ts hts_mem_U
    set δ := min (r / 2) (1 - ts)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (sub_pos.mpr hts_lt)
    set t₁ := ts + δ
    have ht₁_gt : ts < t₁ := lt_add_of_pos_right ts hδ_pos
    have ht₁_le : t₁ ≤ 1 := by
      have : δ ≤ 1 - ts := min_le_right _ _
      linarith
    have ht₁_mem_U : t₁ ∈ ⋂ i ∈ Ioff, {t : ℝ | f (γ t) ≠ g i (γ t)} := by
      refine hr_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    obtain ⟨i, hiS, hft₁⟩ := hcover (γ t₁)
    have hi_active : f (γ ts) = g i (γ ts) := by
      by_contra hneq
      have hi_off : i ∈ Ioff := Finset.mem_filter.mpr ⟨hiS, hneq⟩
      have hne_t₁ : f (γ t₁) ≠ g i (γ t₁) := by
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at ht₁_mem_U
        exact ht₁_mem_U i hi_off
      exact hne_t₁ hft₁
    have hstep_norm : ‖f (γ t₁) - f (γ ts)‖ ≤ (K : ℝ) * ‖y - x‖ * (t₁ - ts) := by
      rw [hft₁, hi_active]
      have hlip := (hg_lip i hiS).norm_sub_le (γ t₁) (γ ts)
      rw [hγ_step ts t₁, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₁_gt.le)] at hlip
      calc
        ‖g i (γ t₁) - g i (γ ts)‖ ≤ (K : ℝ) * ((t₁ - ts) * ‖y - x‖) := hlip
        _ = (K : ℝ) * ‖y - x‖ * (t₁ - ts) := by ring
    have ht₁_mem_T : t₁ ∈ T := by
      refine ⟨⟨le_trans hts_mem.1.1 ht₁_gt.le, ht₁_le⟩, ?_⟩
      calc
        ‖f (γ t₁) - f x‖ ≤ ‖f (γ t₁) - f (γ ts)‖ + ‖f (γ ts) - f x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (K : ℝ) * ‖y - x‖ * (t₁ - ts) + (K : ℝ) * ‖y - x‖ * ts :=
          add_le_add hstep_norm hts_mem.2
        _ = (K : ℝ) * ‖y - x‖ * t₁ := by ring
    exact not_lt_of_ge (le_csSup hT_bdd ht₁_mem_T) ht₁_gt
  have h1_mem : (1 : ℝ) ∈ T := hts_eq_one ▸ hts_mem
  have hγ1 : γ 1 = y := by simp [γ]
  have hbound := h1_mem.2
  rw [hγ1, mul_one] at hbound
  exact hbound

private lemma lipschitzWith_of_isPiecewiseAffine_bound {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {pieces : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))}
    (hf : IsPiecewiseAffine f pieces) {K : NNReal}
    (hK : ∀ p ∈ pieces, matrixRowSumNNNorm p.1 ≤ K) :
    LipschitzWith K f := by
  refine lipschitzWith_of_continuous_of_finset_piecewise hf.1 pieces
    (fun p x ↦ p.1 *ᵥ x + p.2) (fun p hp ↦ ?_) hf.2
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : (p.1 *ᵥ x + p.2) - (p.1 *ᵥ y + p.2) = p.1 *ᵥ (x - y) := by
    rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
  rw [hdiff]
  have hle : (matrixRowSumNNNorm p.1 : ℝ) ≤ (K : ℝ) := hK p hp
  exact (norm_mulVec_le_matrixRowSumNNNorm p.1 (x - y)).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Every continuous piecewise affine map is globally Lipschitz continuous (Scholtes 2012,
Proposition 2.1.2). -/
theorem IsPiecewiseAffine.lipschitzWith {n m : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {pieces : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))}
    (hf : IsPiecewiseAffine f pieces) :
    ∃ K : NNReal, LipschitzWith K f := by
  refine ⟨pieces.sup fun p ↦ matrixRowSumNNNorm p.1,
    lipschitzWith_of_isPiecewiseAffine_bound hf fun p hp ↦ ?_⟩
  exact Finset.le_sup (f := fun q : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
    matrixRowSumNNNorm q.1) hp

/-- Every affine map `x ↦ A *ᵥ x + b` is continuous piecewise affine subordinate to `{(A, b)}`. -/
theorem isPiecewiseAffine_affine {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsPiecewiseAffine (fun x : Fin n → ℝ ↦ A *ᵥ x + b) {(A, b)} := by
  refine ⟨?_, fun x ↦ ⟨(A, b), Finset.mem_singleton_self _, rfl⟩⟩
  refine continuous_pi fun i ↦ ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  fun_prop

/-- Every linear map `x ↦ A *ᵥ x` is continuous piecewise affine subordinate to `{(A, 0)}`. -/
theorem isPiecewiseAffine_linear {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsPiecewiseAffine (fun x : Fin n → ℝ ↦ A *ᵥ x) {(A, 0)} := by
  simpa using isPiecewiseAffine_affine A 0

/-- Every constant map `x ↦ b` is continuous piecewise affine subordinate to `{(0, b)}`. -/
theorem isPiecewiseAffine_const {n m : ℕ} (b : Fin m → ℝ) :
    IsPiecewiseAffine (fun _ : Fin n → ℝ ↦ b) {(0, b)} := by
  simpa using isPiecewiseAffine_affine (0 : Matrix (Fin m) (Fin n) ℝ) b

/-- The pointwise sum of two continuous piecewise affine maps is continuous piecewise affine. -/
theorem IsPiecewiseAffine.add {n m : ℕ} {f g : (Fin n → ℝ) → (Fin m → ℝ)}
    {P Q : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))}
    (hf : IsPiecewiseAffine f P) (hg : IsPiecewiseAffine g Q) :
    IsPiecewiseAffine (f + g)
      ((P ×ˢ Q).image fun pq ↦ (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)) := by
  refine ⟨hf.1.add hg.1, fun x ↦ ?_⟩
  obtain ⟨p, hp, hfx⟩ := hf.2 x
  obtain ⟨q, hq, hgx⟩ := hg.2 x
  refine ⟨(p.1 + q.1, p.2 + q.2),
    Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩, ?_⟩
  simp only [Pi.add_apply, hfx, hgx, Matrix.add_mulVec]
  abel

/-- Negating a continuous piecewise affine map preserves `IsPiecewiseAffine`. -/
theorem IsPiecewiseAffine.neg {n m : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {P : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))}
    (hf : IsPiecewiseAffine f P) :
    IsPiecewiseAffine (-f) (P.image fun p ↦ (-p.1, -p.2)) := by
  refine ⟨hf.1.neg, fun x ↦ ?_⟩
  obtain ⟨p, hp, hfx⟩ := hf.2 x
  refine ⟨(-p.1, -p.2), Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
  simp only [Pi.neg_apply, hfx, Matrix.neg_mulVec]
  abel

/-- The pointwise difference of two continuous piecewise affine maps is continuous piecewise
affine. -/
theorem IsPiecewiseAffine.sub {n m : ℕ} {f g : (Fin n → ℝ) → (Fin m → ℝ)}
    {P Q : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))}
    (hf : IsPiecewiseAffine f P) (hg : IsPiecewiseAffine g Q) :
    IsPiecewiseAffine (f - g)
      ((P ×ˢ Q).image fun pq ↦ (pq.1.1 - pq.2.1, pq.1.2 - pq.2.2)) := by
  refine ⟨hf.1.sub hg.1, fun x ↦ ?_⟩
  obtain ⟨p, hp, hfx⟩ := hf.2 x
  obtain ⟨q, hq, hgx⟩ := hg.2 x
  refine ⟨(p.1 - q.1, p.2 - q.2),
    Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩, ?_⟩
  simp only [Pi.sub_apply, hfx, hgx, Matrix.sub_mulVec]
  abel

/-- Scalar multiplication by `c : ℝ` preserves `IsPiecewiseAffine`. -/
theorem IsPiecewiseAffine.smul {n m : ℕ} (c : ℝ) {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {P : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))}
    (hf : IsPiecewiseAffine f P) :
    IsPiecewiseAffine (c • f) (P.image fun p ↦ (c • p.1, c • p.2)) := by
  refine ⟨hf.1.const_smul c, fun x ↦ ?_⟩
  obtain ⟨p, hp, hfx⟩ := hf.2 x
  refine ⟨(c • p.1, c • p.2), Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
  simp only [Pi.smul_apply, hfx, Matrix.smul_mulVec, smul_add]

/-- The composition of two continuous piecewise affine maps is continuous piecewise affine
(Scholtes 2012, Proposition 2.2.1). -/
theorem IsPiecewiseAffine.comp {n m k : ℕ} {g : (Fin m → ℝ) → (Fin k → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {Q : Finset (Matrix (Fin k) (Fin m) ℝ × (Fin k → ℝ))}
    {P : Finset (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))}
    (hg : IsPiecewiseAffine g Q) (hf : IsPiecewiseAffine f P) :
    IsPiecewiseAffine (g ∘ f)
      ((Q ×ˢ P).image fun qp ↦ (qp.1.1 * qp.2.1, qp.1.1 *ᵥ qp.2.2 + qp.1.2)) := by
  refine ⟨hg.1.comp hf.1, fun x ↦ ?_⟩
  obtain ⟨p, hp, hfx⟩ := hf.2 x
  obtain ⟨q, hq, hgfx⟩ := hg.2 (f x)
  refine ⟨(q.1 * p.1, q.1 *ᵥ p.2 + q.2),
    Finset.mem_image.mpr ⟨(q, p), Finset.mem_product.mpr ⟨hq, hp⟩, rfl⟩, ?_⟩
  calc
    (g ∘ f) x = q.1 *ᵥ f x + q.2 := hgfx
    _ = q.1 *ᵥ (p.1 *ᵥ x + p.2) + q.2 := by rw [hfx]
    _ = (q.1 * p.1) *ᵥ x + (q.1 *ᵥ p.2 + q.2) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

end PiecewiseAffineLipschitzAndClosure

/-! ### Fujisawa–Kuh Global Homeomorphism Theorem -/

section FujisawaKuh

private lemma one_dim_monotone_of_pos_slopes {g : ℝ → ℝ} (hg_cont : Continuous g)
    (S : Finset (ℝ × ℝ)) {c : ℝ} (hcover : ∀ x : ℝ, ∃ p ∈ S, g x = p.1 * x + p.2)
    (hslope : ∀ p ∈ S, c ≤ p.1) :
    Monotone (fun t : ℝ ↦ g t - c * t) := by
  classical
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  let T : Set ℝ := {t ∈ Set.Icc a b | g a - c * a ≤ g t - c * t}
  have ha_mem : a ∈ T := ⟨⟨le_rfl, hab⟩, le_rfl⟩
  have hT_closed : IsClosed T :=
    isClosed_Icc.inter
      (isClosed_le continuous_const (hg_cont.sub (continuous_const.mul continuous_id)))
  have hT_bdd : BddAbove T := ⟨b, fun _ ht ↦ ht.1.2⟩
  have hts_mem : sSup T ∈ T := hT_closed.csSup_mem ⟨a, ha_mem⟩ hT_bdd
  set ts := sSup T
  have hts_eq_b : ts = b := by
    by_contra hne
    have hts_lt : ts < b := lt_of_le_of_ne hts_mem.1.2 hne
    let Ioff := S.filter (fun p ↦ g ts ≠ p.1 * ts + p.2)
    have hU_open : IsOpen (⋂ p ∈ Ioff, {t : ℝ | g t ≠ p.1 * t + p.2}) := by
      refine isOpen_biInter_finset fun p _ ↦ ?_
      exact isOpen_ne_fun hg_cont ((continuous_const.mul continuous_id).add continuous_const)
    have hts_mem_U : ts ∈ ⋂ p ∈ Ioff, {t : ℝ | g t ≠ p.1 * t + p.2} := by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Ioff, Finset.mem_filter]
      exact fun _ hp ↦ hp.2
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open ts hts_mem_U
    set δ := min (r / 2) (b - ts)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (sub_pos.mpr hts_lt)
    set t₁ := ts + δ
    have ht₁_gt : ts < t₁ := lt_add_of_pos_right ts hδ_pos
    have ht₁_le : t₁ ≤ b := by
      have : δ ≤ b - ts := min_le_right _ _
      linarith
    have ht₁_mem_U : t₁ ∈ ⋂ p ∈ Ioff, {t : ℝ | g t ≠ p.1 * t + p.2} := by
      refine hr_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    obtain ⟨p, hpS, hgt₁⟩ := hcover t₁
    have hp_active : g ts = p.1 * ts + p.2 := by
      by_contra hneq
      have hp_off : p ∈ Ioff := Finset.mem_filter.mpr ⟨hpS, hneq⟩
      have hne_t₁ : g t₁ ≠ p.1 * t₁ + p.2 := by
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at ht₁_mem_U
        exact ht₁_mem_U p hp_off
      exact hne_t₁ hgt₁
    have hstep : g ts - c * ts ≤ g t₁ - c * t₁ := by
      have hmul : c * (t₁ - ts) ≤ p.1 * (t₁ - ts) :=
        mul_le_mul_of_nonneg_right (hslope p hpS) (sub_nonneg.mpr ht₁_gt.le)
      linarith [hgt₁, hp_active]
    have ht₁_mem_T : t₁ ∈ T :=
      ⟨⟨le_trans hts_mem.1.1 ht₁_gt.le, ht₁_le⟩, le_trans hts_mem.2 hstep⟩
    exact not_lt_of_ge (le_csSup hT_bdd ht₁_mem_T) ht₁_gt
  have hb_mem : b ∈ T := hts_eq_b ▸ hts_mem
  exact hb_mem.2

private lemma one_dim_antilipschitz_of_same_sign_slopes {g : ℝ → ℝ} (hg_cont : Continuous g)
    {S : Finset (ℝ × ℝ)} (hS : S.Nonempty) {c : ℝ}
    (hcover : ∀ x : ℝ, ∃ p ∈ S, g x = p.1 * x + p.2)
    (habs : ∀ p ∈ S, c ≤ |p.1|)
    (hsign : ∀ p ∈ S, ∀ q ∈ S, 0 < p.1 * q.1) :
    ∀ x y : ℝ, c * |x - y| ≤ |g x - g y| := by
  obtain ⟨p₀, hp₀⟩ := hS
  have hp₀_ne : p₀.1 ≠ 0 := by
    have hsq : 0 < p₀.1 * p₀.1 := hsign p₀ hp₀ p₀ hp₀
    exact fun h ↦ by simp [h] at hsq
  rcases lt_or_gt_of_ne hp₀_ne with hp₀_neg | hp₀_pos
  · have hslope_neg : ∀ p ∈ S, c ≤ -p.1 := by
      intro p hp
      have hprod : 0 < p₀.1 * p.1 := hsign p₀ hp₀ p hp
      have hp_neg : p.1 < 0 := by
        by_contra hge
        push Not at hge
        have : p₀.1 * p.1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp₀_neg.le hge
        linarith
      have habs_p := habs p hp
      rwa [abs_of_neg hp_neg] at habs_p
    have hmono : Monotone (fun t : ℝ ↦ (-g t) - c * t) :=
      one_dim_monotone_of_pos_slopes hg_cont.neg (S.image fun p ↦ (-p.1, -p.2))
        (fun x ↦ by
          obtain ⟨p, hp, hgx⟩ := hcover x
          refine ⟨(-p.1, -p.2), Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
          simp only [Pi.neg_apply, hgx]
          ring)
        (fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          exact hslope_neg p hp)
    intro x y
    rcases le_total x y with hxy | hyx
    · have hle := hmono hxy
      rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      have hsub : c * (y - x) ≤ g x - g y := by linarith
      exact hsub.trans (le_abs_self _)
    · have hle := hmono hyx
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      have hsub : c * (x - y) ≤ g y - g x := by linarith
      have hneg : -(g x - g y) ≤ |g x - g y| := neg_le_abs (g x - g y)
      linarith
  · have hslope_pos : ∀ p ∈ S, c ≤ p.1 := by
      intro p hp
      have hprod : 0 < p₀.1 * p.1 := hsign p₀ hp₀ p hp
      have hp_pos : 0 < p.1 := (mul_pos_iff_of_pos_left hp₀_pos).mp hprod
      have habs_p := habs p hp
      rwa [abs_of_pos hp_pos] at habs_p
    have hmono : Monotone (fun t : ℝ ↦ g t - c * t) :=
      one_dim_monotone_of_pos_slopes hg_cont S hcover hslope_pos
    intro x y
    rcases le_total x y with hxy | hyx
    · have hle := hmono hxy
      rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      have hsub : c * (y - x) ≤ g y - g x := by linarith
      have hneg : -(g x - g y) ≤ |g x - g y| := neg_le_abs (g x - g y)
      linarith
    · have hle := hmono hyx
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      have hsub : c * (x - y) ≤ g x - g y := by linarith
      exact hsub.trans (le_abs_self _)

private lemma norm_snoc_le_add {d : ℕ} (v : Fin d → ℝ) (r : ℝ) :
    ‖Fin.snoc (α := fun _ ↦ ℝ) v r‖ ≤ ‖v‖ + |r| := by
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg v) (abs_nonneg r))]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last, Real.norm_eq_abs]
    exact le_add_of_nonneg_left (norm_nonneg v)
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (norm_le_pi_norm v j).trans (le_add_of_nonneg_right (abs_nonneg r))

private lemma norm_init_le {d : ℕ} (x : Fin (d + 1) → ℝ) :
    ‖Fin.init x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  exact norm_le_pi_norm x i.castSucc

private lemma abs_last_le_norm {d : ℕ} (x : Fin (d + 1) → ℝ) :
    |x (Fin.last d)| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x (Fin.last d)

private noncomputable def lastSchurScalar {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : ℝ :=
  A (Fin.last d) (Fin.last d) -
    (fun j : Fin d ↦ A (Fin.last d) j.castSucc) ⬝ᵥ
      ((A.leadingPrincipalSubmatrix (Nat.le_succ d))⁻¹ *ᵥ
        fun i : Fin d ↦ A i.castSucc (Fin.last d))

private lemma det_eq_leading_mul_lastSchurScalar {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hdet : (A.leadingPrincipalSubmatrix (Nat.le_succ d)).det ≠ 0) :
    A.det = (A.leadingPrincipalSubmatrix (Nat.le_succ d)).det * lastSchurScalar A := by
  let A₁₁ : Matrix (Fin d) (Fin d) ℝ := A.leadingPrincipalSubmatrix (Nat.le_succ d)
  let B₁₂ : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ A i.castSucc (Fin.last d)
  let B₂₁ : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ A (Fin.last d) j.castSucc
  let B₂₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ A (Fin.last d) (Fin.last d)
  have hunit : IsUnit A₁₁ := (Matrix.isUnit_iff_isUnit_det A₁₁).mpr hdet.isUnit
  obtain ⟨hinv⟩ := (nonempty_invertible_iff_isUnit A₁₁).mpr hunit
  let _ : Invertible A₁₁ := hinv
  have hreindex : A.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A₁₁ B₁₂ B₂₁ B₂₂ := by
    ext (i | i) (j | j)
    · rfl
    · fin_cases j
      rfl
    · fin_cases i
      rfl
    · fin_cases i
      fin_cases j
      rfl
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv A, hreindex, Matrix.det_fromBlocks₁₁]
  congr 1
  rw [Matrix.det_fin_one, Matrix.sub_apply, Matrix.mul_apply, Matrix.invOf_eq_nonsing_inv]
  simp only [B₂₂, B₂₁, B₁₂, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    lastSchurScalar]
  congr 1
  dsimp [A₁₁]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma init_mulVec_snoc_add {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (b : Fin (d + 1) → ℝ) (x0 : Fin d → ℝ) (t : ℝ) :
    Fin.init (A *ᵥ Fin.snoc (α := fun _ ↦ ℝ) x0 t + b) =
      (A.leadingPrincipalSubmatrix (Nat.le_succ d)) *ᵥ x0 +
        (t • (fun i : Fin d ↦ A i.castSucc (Fin.last d)) + Fin.init b) := by
  ext i
  simp only [Fin.init_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Matrix.leadingPrincipalSubmatrix_apply]
  have hcast : ∀ j : Fin d, Fin.castLE (Nat.le_succ d) j = j.castSucc := fun j ↦ by ext; rfl
  simp only [hcast]
  ring

private lemma last_mulVec_snoc_add {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (b : Fin (d + 1) → ℝ) (x0 : Fin d → ℝ) (t : ℝ) :
    (A *ᵥ Fin.snoc (α := fun _ ↦ ℝ) x0 t + b) (Fin.last d) =
      ((fun j : Fin d ↦ A (Fin.last d) j.castSucc) ⬝ᵥ x0) +
        A (Fin.last d) (Fin.last d) * t + b (Fin.last d) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]

private lemma bijective_pi_of_mul_norm_sub_le {d : ℕ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hg_cont : Continuous g) {c : ℝ} (hc : 0 < c)
    (hg_low : ∀ x y : Fin d → ℝ, c * ‖x - y‖ ≤ ‖g x - g y‖) :
    Function.Bijective g := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let gE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := e.symm ∘ g ∘ e
  have hg_anti : AntilipschitzWith (Real.toNNReal c⁻¹) g :=
    antilipschitzWith_of_mul_norm_sub_le hc hg_low
  have hgE_anti : AntilipschitzWith _ gE :=
    e.symm.antilipschitzWith.comp (hg_anti.comp e.antilipschitzWith)
  have hgE_cont : Continuous gE := e.symm.continuous.comp (hg_cont.comp e.continuous)
  have hgE_bij : Function.Bijective gE := hgE_anti.bijective_of_continuous hgE_cont
  have hcomp : g = e ∘ gE ∘ e.symm := by
    ext x
    simp [gE]
  rw [hcomp]
  exact e.bijective.comp (hgE_bij.comp e.symm.bijective)

private lemma exists_uniform_mul_norm_sub_le :
    ∀ (n : ℕ) (mats : Finset (Matrix (Fin n) (Fin n) ℝ)),
      mats.Nonempty →
      (∀ (l : ℕ), 1 ≤ l → ∀ (hl₂ : l ≤ n),
        ∀ A ∈ mats, ∀ B ∈ mats,
          0 < A.leadingPrincipalMinor hl₂ * B.leadingPrincipalMinor hl₂) →
      ∃ c : ℝ, 0 < c ∧
        ∀ (f : (Fin n → ℝ) → (Fin n → ℝ))
          (pieces : Finset (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))),
          IsPiecewiseAffine f pieces →
          (∀ p ∈ pieces, p.1 ∈ mats) →
          ∀ x y : Fin n → ℝ, c * ‖x - y‖ ≤ ‖f x - f y‖
  | 0, _, _, _ =>
    ⟨1, zero_lt_one, fun _ _ _ _ x y ↦ by
      have hxy : x - y = 0 := Subsingleton.elim _ _
      simp [hxy]⟩
  | d + 1, mats, hmats, hsign => by
    let mats_d : Finset (Matrix (Fin d) (Fin d) ℝ) :=
      mats.image fun A ↦ A.leadingPrincipalSubmatrix (Nat.le_succ d)
    have hmats_d : mats_d.Nonempty := hmats.image _
    have hsign_d : ∀ (l : ℕ), 1 ≤ l → ∀ (hl₂ : l ≤ d),
        ∀ A' ∈ mats_d, ∀ B' ∈ mats_d,
          0 < A'.leadingPrincipalMinor hl₂ * B'.leadingPrincipalMinor hl₂ := by
      intro l hl₁ hl₂ A' hA' B' hB'
      rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
      simpa [Matrix.leadingPrincipalMinor_def,
        Matrix.leadingPrincipalSubmatrix_leadingPrincipalSubmatrix] using
        hsign l hl₁ (hl₂.trans (Nat.le_succ d)) A hA B hB
    obtain ⟨cd, hcd_pos, hcd_bound⟩ := exists_uniform_mul_norm_sub_le d mats_d hmats_d hsign_d
    let LmatNN : NNReal := mats.sup matrixRowSumNNNorm
    let Lmat : ℝ := (LmatNN : ℝ)
    have hLmat_nonneg : 0 ≤ Lmat := NNReal.coe_nonneg _
    have hLmat_bound : ∀ A ∈ mats, matrixRowSumNNNorm A ≤ LmatNN := fun A hA ↦
      Finset.le_sup (f := matrixRowSumNNNorm) hA
    have hsub_det_sign : ∀ A ∈ mats, ∀ B ∈ mats,
        0 < (A.leadingPrincipalSubmatrix (Nat.le_succ d)).det *
          (B.leadingPrincipalSubmatrix (Nat.le_succ d)).det := by
      intro A hA B hB
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · simpa [Matrix.leadingPrincipalMinor_def] using hsign d hd (Nat.le_succ d) A hA B hB
    have hsub_det_ne : ∀ A ∈ mats, (A.leadingPrincipalSubmatrix (Nat.le_succ d)).det ≠ 0 := by
      intro A hA
      have hsq := hsub_det_sign A hA A hA
      exact fun h ↦ by simp [h] at hsq
    have hschur_sign : ∀ A ∈ mats, ∀ B ∈ mats, 0 < lastSchurScalar A * lastSchurScalar B := by
      intro A hA B hB
      have hdetA :
          A.det = (A.leadingPrincipalSubmatrix (Nat.le_succ d)).det * lastSchurScalar A :=
        det_eq_leading_mul_lastSchurScalar A (hsub_det_ne A hA)
      have hdetB :
          B.det = (B.leadingPrincipalSubmatrix (Nat.le_succ d)).det * lastSchurScalar B :=
        det_eq_leading_mul_lastSchurScalar B (hsub_det_ne B hB)
      have htop : 0 < A.det * B.det := by
        simpa [Matrix.leadingPrincipalMinor_self] using
          hsign (d + 1) (Nat.succ_pos d) le_rfl A hA B hB
      have hbot : 0 < (A.leadingPrincipalSubmatrix (Nat.le_succ d)).det *
          (B.leadingPrincipalSubmatrix (Nat.le_succ d)).det := hsub_det_sign A hA B hB
      have hprod_eq : A.det * B.det =
          ((A.leadingPrincipalSubmatrix (Nat.le_succ d)).det *
            (B.leadingPrincipalSubmatrix (Nat.le_succ d)).det) *
            (lastSchurScalar A * lastSchurScalar B) := by
        rw [hdetA, hdetB]
        ring
      rw [hprod_eq] at htop
      exact (mul_pos_iff_of_pos_left hbot).mp htop
    let slopeAbsSet : Finset ℝ := mats.image fun A ↦ |lastSchurScalar A|
    have hslopeAbs_ne : slopeAbsSet.Nonempty := hmats.image _
    let cslope : ℝ := slopeAbsSet.min' hslopeAbs_ne
    have hcslope_pos : 0 < cslope := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨A, hA, rfl⟩
      rw [abs_pos]
      have hsq := hschur_sign A hA A hA
      exact fun h ↦ by simp [h] at hsq
    have hcslope_le : ∀ A ∈ mats, cslope ≤ |lastSchurScalar A| := fun A hA ↦
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨A, hA, rfl⟩)
    let Ct : ℝ := cslope⁻¹ * (Lmat * cd⁻¹ + 1)
    have hCt_pos : 0 < Ct :=
      mul_pos (inv_pos.mpr hcslope_pos)
        (add_pos_of_nonneg_of_pos (mul_nonneg hLmat_nonneg (inv_nonneg.mpr hcd_pos.le)) zero_lt_one)
    let c : ℝ := (cd⁻¹ * (1 + Lmat * Ct) + Ct)⁻¹
    have hc_pos : 0 < c :=
      inv_pos.mpr (add_pos_of_nonneg_of_pos
        (mul_nonneg (inv_nonneg.mpr hcd_pos.le) (by linarith [mul_nonneg hLmat_nonneg hCt_pos.le]))
        hCt_pos)
    refine ⟨c, hc_pos, fun f pieces hf hmats_sub ↦ ?_⟩
    have hf_lip : ∀ u v : Fin (d + 1) → ℝ, ‖f u - f v‖ ≤ Lmat * ‖u - v‖ := by
      have hlip := lipschitzWith_of_isPiecewiseAffine_bound hf (K := LmatNN)
        (fun p hp ↦ hLmat_bound p.1 (hmats_sub p hp))
      intro u v
      simpa [dist_eq_norm, Lmat] using hlip.norm_sub_le u v
    let sliceMap (t : ℝ) (x0 : Fin d → ℝ) : Fin d → ℝ := Fin.init (f (Fin.snoc x0 t))
    have hslice_pa (t : ℝ) :
        IsPiecewiseAffine (sliceMap t)
          (pieces.image fun p ↦ (p.1.leadingPrincipalSubmatrix (Nat.le_succ d),
            t • (fun i : Fin d ↦ p.1 i.castSucc (Fin.last d)) + Fin.init p.2)) := by
      refine ⟨?_, fun x0 ↦ ?_⟩
      · have hsnoc_cont : Continuous (fun x0 : Fin d → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x0 t) := by
          refine continuous_pi fun j ↦ ?_
          refine Fin.lastCases ?_ ?_ j
          · simpa using (continuous_const : Continuous fun _ : Fin d → ℝ ↦ t)
          · intro k
            simpa using (continuous_apply k : Continuous fun x0 : Fin d → ℝ ↦ x0 k)
        refine continuous_pi fun i ↦ ?_
        exact (continuous_apply i.castSucc).comp (hf.1.comp hsnoc_cont)
      · obtain ⟨p, hp, hfx⟩ := hf.2 (Fin.snoc (α := fun _ ↦ ℝ) x0 t)
        refine ⟨(p.1.leadingPrincipalSubmatrix (Nat.le_succ d),
            t • (fun i : Fin d ↦ p.1 i.castSucc (Fin.last d)) + Fin.init p.2),
          Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
        simp only [sliceMap, hfx, init_mulVec_snoc_add]
    have hslice_low (t : ℝ) (x0₁ x0₂ : Fin d → ℝ) :
        cd * ‖x0₁ - x0₂‖ ≤ ‖sliceMap t x0₁ - sliceMap t x0₂‖ := by
      refine hcd_bound (sliceMap t) _ (hslice_pa t) (fun q hq ↦ ?_) x0₁ x0₂
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact Finset.mem_image.mpr ⟨p.1, hmats_sub p hp, rfl⟩
    have hslice_bij (t : ℝ) : Function.Bijective (sliceMap t) :=
      bijective_pi_of_mul_norm_sub_le (hslice_pa t).1 hcd_pos (hslice_low t)
    let sliceInv (y : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
      Function.surjInv (hslice_bij t).2 y
    have hsliceInv_right (y : Fin d → ℝ) (t : ℝ) : sliceMap t (sliceInv y t) = y :=
      Function.surjInv_eq (hslice_bij t).2 y
    have hsliceInv_left (x0 : Fin d → ℝ) (t : ℝ) : sliceInv (sliceMap t x0) t = x0 :=
      (hslice_bij t).1 (hsliceInv_right (sliceMap t x0) t)
    have hsliceInv_y_bound (y₁ y₂ : Fin d → ℝ) (t : ℝ) :
        ‖sliceInv y₁ t - sliceInv y₂ t‖ ≤ cd⁻¹ * ‖y₁ - y₂‖ := by
      rw [inv_mul_eq_div, le_div_iff₀' hcd_pos]
      calc
        cd * ‖sliceInv y₁ t - sliceInv y₂ t‖ ≤
            ‖sliceMap t (sliceInv y₁ t) - sliceMap t (sliceInv y₂ t)‖ :=
          hslice_low t _ _
        _ = ‖y₁ - y₂‖ := by rw [hsliceInv_right, hsliceInv_right]
    have hsliceInv_t_bound (y : Fin d → ℝ) (t₁ t₂ : ℝ) :
        ‖sliceInv y t₁ - sliceInv y t₂‖ ≤ cd⁻¹ * Lmat * |t₁ - t₂| := by
      rw [mul_assoc, inv_mul_eq_div, le_div_iff₀' hcd_pos]
      have heq : sliceMap t₂ (sliceInv y t₂) = sliceMap t₁ (sliceInv y t₁) := by
        rw [hsliceInv_right, hsliceInv_right]
      let u₁ : Fin (d + 1) → ℝ := Fin.snoc (sliceInv y t₁) t₁
      let u₂ : Fin (d + 1) → ℝ := Fin.snoc (sliceInv y t₁) t₂
      have hdiff_snoc : u₁ - u₂ = Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin d → ℝ) (t₁ - t₂) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [u₁, u₂]
        · intro j
          simp [u₁, u₂]
      calc
        cd * ‖sliceInv y t₁ - sliceInv y t₂‖ ≤
            ‖sliceMap t₂ (sliceInv y t₁) - sliceMap t₂ (sliceInv y t₂)‖ :=
          hslice_low t₂ _ _
        _ = ‖sliceMap t₂ (sliceInv y t₁) - sliceMap t₁ (sliceInv y t₁)‖ := by rw [heq]
        _ = ‖Fin.init (f u₂ - f u₁)‖ := rfl
        _ ≤ ‖f u₂ - f u₁‖ := norm_init_le _
        _ = ‖f u₁ - f u₂‖ := norm_sub_rev _ _
        _ ≤ Lmat * ‖u₁ - u₂‖ := hf_lip u₁ u₂
        _ ≤ Lmat * |t₁ - t₂| := by
          rw [hdiff_snoc]
          refine mul_le_mul_of_nonneg_left ?_ hLmat_nonneg
          simpa using norm_snoc_le_add (0 : Fin d → ℝ) (t₁ - t₂)
    let ψ (y : Fin d → ℝ) (t : ℝ) : ℝ := f (Fin.snoc (sliceInv y t) t) (Fin.last d)
    have hψ_cont (y : Fin d → ℝ) : Continuous (ψ y) := by
      have hinv_lip : LipschitzWith (Real.toNNReal (cd⁻¹ * Lmat)) (fun t : ℝ ↦ sliceInv y t) := by
        refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
        rw [dist_eq_norm, Real.dist_eq,
          Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hcd_pos.le) hLmat_nonneg)]
        exact hsliceInv_t_bound y t₁ t₂
      have hinv_cont : Continuous (fun t : ℝ ↦ sliceInv y t) := hinv_lip.continuous
      have hsnoc_cont :
          Continuous (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) (sliceInv y t) t) := by
        refine continuous_pi fun i ↦ ?_
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          exact continuous_id
        · intro j
          simp only [Fin.snoc_castSucc]
          exact (continuous_apply j).comp hinv_cont
      exact (continuous_apply (Fin.last d)).comp (hf.1.comp hsnoc_cont)
    have hψ_low (y : Fin d → ℝ) (t₁ t₂ : ℝ) : cslope * |t₁ - t₂| ≤ |ψ y t₁ - ψ y t₂| := by
      let intercept (p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ × (Fin (d + 1) → ℝ)) : ℝ :=
        (fun j : Fin d ↦ p.1 (Fin.last d) j.castSucc) ⬝ᵥ
          ((p.1.leadingPrincipalSubmatrix (Nat.le_succ d))⁻¹ *ᵥ (y - Fin.init p.2)) +
          p.2 (Fin.last d)
      let S_y : Finset (ℝ × ℝ) := pieces.image fun p ↦ (lastSchurScalar p.1, intercept p)
      have hS_ne : S_y.Nonempty := hf.nonempty_pieces.image _
      refine one_dim_antilipschitz_of_same_sign_slopes (hψ_cont y) hS_ne
        (fun t ↦ ?_) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ ↦ ?_) t₁ t₂
      · obtain ⟨p, hp, hfx⟩ := hf.2 (Fin.snoc (α := fun _ ↦ ℝ) (sliceInv y t) t)
        refine ⟨(lastSchurScalar p.1, intercept p), Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
        let A₁₁ := p.1.leadingPrincipalSubmatrix (Nat.le_succ d)
        let a₁₂ : Fin d → ℝ := fun i ↦ p.1 i.castSucc (Fin.last d)
        let a₂₁ : Fin d → ℝ := fun j ↦ p.1 (Fin.last d) j.castSucc
        let a₂₂ : ℝ := p.1 (Fin.last d) (Fin.last d)
        have hinit_eq : y = A₁₁ *ᵥ sliceInv y t + (t • a₁₂ + Fin.init p.2) := by
          have hs := hsliceInv_right y t
          dsimp [sliceMap] at hs
          rw [hfx, init_mulVec_snoc_add] at hs
          exact hs.symm
        have hmul_inv : A₁₁⁻¹ * A₁₁ = 1 :=
          Matrix.nonsing_inv_mul A₁₁ (hsub_det_ne p.1 (hmats_sub p hp)).isUnit
        have hx0_eq : sliceInv y t = A₁₁⁻¹ *ᵥ (y - Fin.init p.2) - t • (A₁₁⁻¹ *ᵥ a₁₂) := by
          have hlin : A₁₁ *ᵥ sliceInv y t = (y - Fin.init p.2) - t • a₁₂ := by
            ext i
            have hi := congrFun hinit_eq i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hi ⊢
            linarith
          calc
            sliceInv y t = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ sliceInv y t :=
              (Matrix.one_mulVec _).symm
            _ = (A₁₁⁻¹ * A₁₁) *ᵥ sliceInv y t := by rw [hmul_inv]
            _ = A₁₁⁻¹ *ᵥ (A₁₁ *ᵥ sliceInv y t) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = A₁₁⁻¹ *ᵥ ((y - Fin.init p.2) - t • a₁₂) := by rw [hlin]
            _ = A₁₁⁻¹ *ᵥ (y - Fin.init p.2) - t • (A₁₁⁻¹ *ᵥ a₁₂) := by
              rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
        have hlast_eq : ψ y t = a₂₁ ⬝ᵥ sliceInv y t + a₂₂ * t + p.2 (Fin.last d) := by
          dsimp [ψ]
          rw [hfx, last_mulVec_snoc_add]
        rw [hlast_eq, hx0_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        dsimp [lastSchurScalar, intercept, A₁₁, a₁₂, a₂₁, a₂₂]
        ring
      · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact hcslope_le p.1 (hmats_sub p hp)
      · rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
        exact hschur_sign p₁.1 (hmats_sub p₁ hp₁) p₂.1 (hmats_sub p₂ hp₂)
    intro x₁ x₂
    let x0₁ := Fin.init x₁
    let t₁ := x₁ (Fin.last d)
    let x0₂ := Fin.init x₂
    let t₂ := x₂ (Fin.last d)
    let y₁ := Fin.init (f x₁)
    let y₂ := Fin.init (f x₂)
    have hx₁_snoc : Fin.snoc (α := fun _ ↦ ℝ) x0₁ t₁ = x₁ := Fin.snoc_init_self x₁
    have hx₂_snoc : Fin.snoc (α := fun _ ↦ ℝ) x0₂ t₂ = x₂ := Fin.snoc_init_self x₂
    have hx0₁_inv : sliceInv y₁ t₁ = x0₁ := by
      have hy₁ : sliceMap t₁ x0₁ = y₁ := by simp [sliceMap, hx₁_snoc, y₁]
      rw [← hy₁, hsliceInv_left]
    have hx0₂_inv : sliceInv y₂ t₂ = x0₂ := by
      have hy₂ : sliceMap t₂ x0₂ = y₂ := by simp [sliceMap, hx₂_snoc, y₂]
      rw [← hy₂, hsliceInv_left]
    have hψ₁ : ψ y₁ t₁ = f x₁ (Fin.last d) := by
      simp [ψ, hx0₁_inv, hx₁_snoc]
    have hψ₂ : ψ y₂ t₂ = f x₂ (Fin.last d) := by
      simp [ψ, hx0₂_inv, hx₂_snoc]
    have hy_norm : ‖y₁ - y₂‖ ≤ ‖f x₁ - f x₂‖ := norm_init_le (f x₁ - f x₂)
    have hlast_norm : |f x₁ (Fin.last d) - f x₂ (Fin.last d)| ≤ ‖f x₁ - f x₂‖ :=
      abs_last_le_norm (f x₁ - f x₂)
    have hψ_cross : |ψ y₂ t₁ - ψ y₁ t₁| ≤ Lmat * cd⁻¹ * ‖f x₁ - f x₂‖ := by
      let w₂ : Fin (d + 1) → ℝ := Fin.snoc (sliceInv y₂ t₁) t₁
      let w₁ : Fin (d + 1) → ℝ := Fin.snoc (sliceInv y₁ t₁) t₁
      have hdiff_snoc :
          w₂ - w₁ = Fin.snoc (α := fun _ ↦ ℝ) (sliceInv y₂ t₁ - sliceInv y₁ t₁) 0 := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [w₁, w₂]
        · intro j
          simp [w₁, w₂]
      calc
        |ψ y₂ t₁ - ψ y₁ t₁| = |(f w₂ - f w₁) (Fin.last d)| := rfl
        _ ≤ ‖f w₂ - f w₁‖ := abs_last_le_norm _
        _ ≤ Lmat * ‖w₂ - w₁‖ := hf_lip w₂ w₁
        _ ≤ Lmat * ‖sliceInv y₂ t₁ - sliceInv y₁ t₁‖ := by
          rw [hdiff_snoc]
          refine mul_le_mul_of_nonneg_left ?_ hLmat_nonneg
          simpa using norm_snoc_le_add (sliceInv y₂ t₁ - sliceInv y₁ t₁) 0
        _ ≤ Lmat * (cd⁻¹ * ‖y₂ - y₁‖) :=
          mul_le_mul_of_nonneg_left (hsliceInv_y_bound y₂ y₁ t₁) hLmat_nonneg
        _ = Lmat * cd⁻¹ * ‖y₁ - y₂‖ := by
          rw [norm_sub_rev y₂ y₁]
          ring
        _ ≤ Lmat * cd⁻¹ * ‖f x₁ - f x₂‖ :=
          mul_le_mul_of_nonneg_left hy_norm (mul_nonneg hLmat_nonneg (inv_nonneg.mpr hcd_pos.le))
    have ht_bound : |t₁ - t₂| ≤ Ct * ‖f x₁ - f x₂‖ := by
      have hmul_bound : cslope * |t₁ - t₂| ≤ (Lmat * cd⁻¹ + 1) * ‖f x₁ - f x₂‖ := by
        calc
          cslope * |t₁ - t₂| ≤ |ψ y₂ t₁ - ψ y₂ t₂| := hψ_low y₂ t₁ t₂
          _ ≤ |ψ y₂ t₁ - ψ y₁ t₁| + |ψ y₁ t₁ - ψ y₂ t₂| := abs_sub_le _ _ _
          _ = |ψ y₂ t₁ - ψ y₁ t₁| + |f x₁ (Fin.last d) - f x₂ (Fin.last d)| := by rw [hψ₁, hψ₂]
          _ ≤ Lmat * cd⁻¹ * ‖f x₁ - f x₂‖ + ‖f x₁ - f x₂‖ := add_le_add hψ_cross hlast_norm
          _ = (Lmat * cd⁻¹ + 1) * ‖f x₁ - f x₂‖ := by ring
      dsimp [Ct]
      rw [mul_assoc]
      exact (le_inv_mul_iff₀ hcslope_pos).mpr hmul_bound
    have hx0_bound : ‖x0₁ - x0₂‖ ≤ cd⁻¹ * (1 + Lmat * Ct) * ‖f x₁ - f x₂‖ := by
      rw [← hx0₁_inv, ← hx0₂_inv]
      calc
        ‖sliceInv y₁ t₁ - sliceInv y₂ t₂‖ ≤
            ‖sliceInv y₁ t₁ - sliceInv y₂ t₁‖ + ‖sliceInv y₂ t₁ - sliceInv y₂ t₂‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ cd⁻¹ * ‖y₁ - y₂‖ + cd⁻¹ * Lmat * |t₁ - t₂| :=
          add_le_add (hsliceInv_y_bound y₁ y₂ t₁) (hsliceInv_t_bound y₂ t₁ t₂)
        _ ≤ cd⁻¹ * ‖f x₁ - f x₂‖ + cd⁻¹ * Lmat * (Ct * ‖f x₁ - f x₂‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hy_norm (inv_nonneg.mpr hcd_pos.le))
            (mul_le_mul_of_nonneg_left ht_bound
              (mul_nonneg (inv_nonneg.mpr hcd_pos.le) hLmat_nonneg))
        _ = cd⁻¹ * (1 + Lmat * Ct) * ‖f x₁ - f x₂‖ := by ring
    have hx_snoc_sub : x₁ - x₂ = Fin.snoc (α := fun _ ↦ ℝ) (x0₁ - x0₂) (t₁ - t₂) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [t₁, t₂]
      · intro j
        simp [x0₁, x0₂, Fin.init]
    have htotal : ‖x₁ - x₂‖ ≤ c⁻¹ * ‖f x₁ - f x₂‖ := by
      dsimp [c]
      rw [inv_inv]
      calc
        ‖x₁ - x₂‖ = ‖Fin.snoc (α := fun _ ↦ ℝ) (x0₁ - x0₂) (t₁ - t₂)‖ := by rw [hx_snoc_sub]
        _ ≤ ‖x0₁ - x0₂‖ + |t₁ - t₂| := norm_snoc_le_add _ _
        _ ≤ cd⁻¹ * (1 + Lmat * Ct) * ‖f x₁ - f x₂‖ + Ct * ‖f x₁ - f x₂‖ :=
          add_le_add hx0_bound ht_bound
        _ = (cd⁻¹ * (1 + Lmat * Ct) + Ct) * ‖f x₁ - f x₂‖ := by ring
    exact (le_inv_mul_iff₀ hc_pos).mp htotal

/-- **Fujisawa–Kuh metric coercivity theorem** (Fujisawa and Kuh 1972, Theorem 1): if
`f : (Fin n → ℝ) → (Fin n → ℝ)` is continuous piecewise affine subordinate to `pieces` and, for
every order `1 ≤ l ≤ n`, all order-`l` leading principal minors of matrices in `pieces` are
nonzero and share the same strict sign, then there exists `c > 0` such that
`c * ‖x - y‖ ≤ ‖f x - f y‖` for all `x, y : Fin n → ℝ`. -/
theorem exists_mul_norm_sub_le_of_isPiecewiseAffine {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {pieces : Finset (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))}
    (hf : IsPiecewiseAffine f pieces)
    (hsign : ∀ (l : ℕ), 1 ≤ l → ∀ (hl₂ : l ≤ n),
      ∀ p ∈ pieces, ∀ q ∈ pieces,
        0 < p.1.leadingPrincipalMinor hl₂ * q.1.leadingPrincipalMinor hl₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Fin n → ℝ, c * ‖x - y‖ ≤ ‖f x - f y‖ := by
  let mats : Finset (Matrix (Fin n) (Fin n) ℝ) := pieces.image Prod.fst
  have hmats : mats.Nonempty := hf.nonempty_pieces.image _
  have hmats_sign : ∀ (l : ℕ), 1 ≤ l → ∀ (hl₂ : l ≤ n),
      ∀ A ∈ mats, ∀ B ∈ mats,
        0 < A.leadingPrincipalMinor hl₂ * B.leadingPrincipalMinor hl₂ := by
    intro l hl₁ hl₂ A hA B hB
    rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨q, hq, rfl⟩
    exact hsign l hl₁ hl₂ p hp q hq
  obtain ⟨c, hc_pos, hbound⟩ := exists_uniform_mul_norm_sub_le n mats hmats hmats_sign
  exact ⟨c, hc_pos, hbound f pieces hf (fun p hp ↦ Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩

/-- **Fujisawa–Kuh antilipschitz theorem** (Fujisawa and Kuh 1972, Theorem 1): under the
same-sign nonvanishing condition on all leading principal minors of `pieces`, a continuous
piecewise affine map `f : (Fin n → ℝ) → (Fin n → ℝ)` is globally `AntilipschitzWith`. -/
theorem antilipschitzWith_of_isPiecewiseAffine {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {pieces : Finset (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))}
    (hf : IsPiecewiseAffine f pieces)
    (hsign : ∀ (l : ℕ), 1 ≤ l → ∀ (hl₂ : l ≤ n),
      ∀ p ∈ pieces, ∀ q ∈ pieces,
        0 < p.1.leadingPrincipalMinor hl₂ * q.1.leadingPrincipalMinor hl₂) :
    ∃ K : NNReal, AntilipschitzWith K f := by
  obtain ⟨c, hc_pos, hbound⟩ := exists_mul_norm_sub_le_of_isPiecewiseAffine hf hsign
  exact ⟨Real.toNNReal c⁻¹, antilipschitzWith_of_mul_norm_sub_le hc_pos hbound⟩

/-- **Fujisawa–Kuh Global Homeomorphism Theorem (bijectivity)** (Fujisawa and Kuh 1972,
Theorem 1): any continuous piecewise affine map `f : (Fin n → ℝ) → (Fin n → ℝ)` whose affine
pieces have nonzero same-sign leading principal minors of all orders `1 ≤ l ≤ n` is bijective. -/
theorem bijective_of_isPiecewiseAffine {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {pieces : Finset (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))}
    (hf : IsPiecewiseAffine f pieces)
    (hsign : ∀ (l : ℕ), 1 ≤ l → ∀ (hl₂ : l ≤ n),
      ∀ p ∈ pieces, ∀ q ∈ pieces,
        0 < p.1.leadingPrincipalMinor hl₂ * q.1.leadingPrincipalMinor hl₂) :
    Function.Bijective f := by
  obtain ⟨c, hc_pos, hbound⟩ := exists_mul_norm_sub_le_of_isPiecewiseAffine hf hsign
  exact bijective_pi_of_mul_norm_sub_le hf.1 hc_pos hbound

/-- **Fujisawa–Kuh Global Homeomorphism Theorem (openness)**: any continuous piecewise affine map
`f : (Fin n → ℝ) → (Fin n → ℝ)` whose affine pieces have nonzero same-sign leading principal
minors of all orders `1 ≤ l ≤ n` is an open map (`IsOpenMap`). -/
theorem isOpenMap_of_isPiecewiseAffine {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {pieces : Finset (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))}
    (hf : IsPiecewiseAffine f pieces)
    (hsign : ∀ (l : ℕ), 1 ≤ l → ∀ (hl₂ : l ≤ n),
      ∀ p ∈ pieces, ∀ q ∈ pieces,
        0 < p.1.leadingPrincipalMinor hl₂ * q.1.leadingPrincipalMinor hl₂) :
    IsOpenMap f := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let fE : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := e.symm ∘ f ∘ e
  obtain ⟨K, hf_anti⟩ := antilipschitzWith_of_isPiecewiseAffine hf hsign
  have hfE_anti : AntilipschitzWith _ fE :=
    e.symm.antilipschitzWith.comp (hf_anti.comp e.antilipschitzWith)
  have hfE_cont : Continuous fE := e.symm.continuous.comp (hf.1.comp e.continuous)
  have hfE_open : IsOpenMap fE := hfE_anti.isOpenMap_of_continuous hfE_cont
  have hcomp : f = e ∘ fE ∘ e.symm := by
    ext x
    simp [fE]
  rw [hcomp]
  exact e.isOpenMap.comp (hfE_open.comp e.symm.isOpenMap)

/-- The explicit global homeomorphism `(Fin n → ℝ) ≃ₜ (Fin n → ℝ)` induced by a continuous
piecewise affine map satisfying the Fujisawa–Kuh same-sign leading principal minor condition. -/
noncomputable def homeomorphOfIsPiecewiseAffine {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {pieces : Finset (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))}
    (hf : IsPiecewiseAffine f pieces)
    (hsign : ∀ (l : ℕ), 1 ≤ l → ∀ (hl₂ : l ≤ n),
      ∀ p ∈ pieces, ∀ q ∈ pieces,
        0 < p.1.leadingPrincipalMinor hl₂ * q.1.leadingPrincipalMinor hl₂) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toEquiv := Equiv.ofBijective f (bijective_of_isPiecewiseAffine hf hsign)
  continuous_toFun := hf.1
  continuous_invFun := by
    rw [continuous_def]
    intro U hU
    rw [Equiv.invFun_as_coe,
      ← (Equiv.ofBijective f (bijective_of_isPiecewiseAffine hf hsign)).image_eq_preimage_symm]
    exact isOpenMap_of_isPiecewiseAffine hf hsign U hU

/-- Evaluation of `homeomorphOfIsPiecewiseAffine` at `x : Fin n → ℝ` recovers `f x`. -/
@[simp, grind =]
theorem homeomorphOfIsPiecewiseAffine_apply {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {pieces : Finset (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))}
    (hf : IsPiecewiseAffine f pieces)
    (hsign : ∀ (l : ℕ), 1 ≤ l → ∀ (hl₂ : l ≤ n),
      ∀ p ∈ pieces, ∀ q ∈ pieces,
        0 < p.1.leadingPrincipalMinor hl₂ * q.1.leadingPrincipalMinor hl₂)
    (x : Fin n → ℝ) :
    homeomorphOfIsPiecewiseAffine hf hsign x = f x :=
  rfl

/-- Existence of a global self-homeomorphism `(Fin n → ℝ) ≃ₜ (Fin n → ℝ)` under the Fujisawa–Kuh
leading principal minor hypothesis. -/
theorem nonempty_homeomorph_of_isPiecewiseAffine {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {pieces : Finset (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))}
    (hf : IsPiecewiseAffine f pieces)
    (hsign : ∀ (l : ℕ), 1 ≤ l → ∀ (hl₂ : l ≤ n),
      ∀ p ∈ pieces, ∀ q ∈ pieces,
        0 < p.1.leadingPrincipalMinor hl₂ * q.1.leadingPrincipalMinor hl₂) :
    Nonempty ((Fin n → ℝ) ≃ₜ (Fin n → ℝ)) :=
  ⟨homeomorphOfIsPiecewiseAffine hf hsign⟩

/-- **P-matrix specialization of Fujisawa–Kuh bijectivity**: any continuous piecewise affine map
`f : (Fin n → ℝ) → (Fin n → ℝ)` whose affine pieces all have P-matrix Jacobians is bijective. -/
theorem bijective_of_isPiecewiseAffine_of_isPMatrix {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {pieces : Finset (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))}
    (hf : IsPiecewiseAffine f pieces)
    (hP : ∀ p ∈ pieces, p.1.IsPMatrix) :
    Function.Bijective f :=
  bijective_of_isPiecewiseAffine hf fun _ hl₁ hl₂ p hp q hq ↦
    mul_pos ((hP p hp).leadingPrincipalMinor_pos hl₁ hl₂)
      ((hP q hq).leadingPrincipalMinor_pos hl₁ hl₂)

/-- **P-matrix specialization of Fujisawa–Kuh openness**: any continuous piecewise affine map
`f : (Fin n → ℝ) → (Fin n → ℝ)` whose affine pieces all have P-matrix Jacobians is an open
map (`IsOpenMap`). -/
theorem isOpenMap_of_isPiecewiseAffine_of_isPMatrix {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {pieces : Finset (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))}
    (hf : IsPiecewiseAffine f pieces)
    (hP : ∀ p ∈ pieces, p.1.IsPMatrix) :
    IsOpenMap f :=
  isOpenMap_of_isPiecewiseAffine hf fun _ hl₁ hl₂ p hp q hq ↦
    mul_pos ((hP p hp).leadingPrincipalMinor_pos hl₁ hl₂)
      ((hP q hq).leadingPrincipalMinor_pos hl₁ hl₂)

end FujisawaKuh

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Two-dimensional coordinatewise piecewise linear map `x ↦ (x₀ + max x₀ 0, x₁ + max x₁ 0)`,
having four diagonal P-matrix pieces with diagonal entries in `{1, 2}`. -/
def twoDimReLUShift (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ x i + max (x i) 0

/-- Definitional expansion of `twoDimReLUShift`. -/
theorem twoDimReLUShift_def :
    twoDimReLUShift = fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ x i + max (x i) 0 :=
  rfl

/-- Componentwise evaluation of `twoDimReLUShift`. -/
@[simp, grind =]
theorem twoDimReLUShift_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    twoDimReLUShift x i = x i + max (x i) 0 :=
  rfl

/-- The four diagonal affine pieces supporting `twoDimReLUShift` across the coordinate
orthants of `Fin 2 → ℝ`. -/
noncomputable def twoDimReLUShiftPieces :
    Finset (Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ)) :=
  { (Matrix.diagonal (fun _ ↦ (1 : ℝ)), 0),
    (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1), 0),
    (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2), 0),
    (Matrix.diagonal (fun _ ↦ (2 : ℝ)), 0) }

/-- `twoDimReLUShift` is continuous piecewise affine subordinate to `twoDimReLUShiftPieces`. -/
theorem isPiecewiseAffine_twoDimReLUShift :
    IsPiecewiseAffine twoDimReLUShift twoDimReLUShiftPieces := by
  refine ⟨continuous_pi fun i ↦
      (continuous_apply i).add ((continuous_apply i).max continuous_const),
    fun x ↦ ?_⟩
  let d : Fin 2 → ℝ := fun i ↦ if 0 ≤ x i then 2 else 1
  have hmem : (Matrix.diagonal d, (0 : Fin 2 → ℝ)) ∈ twoDimReLUShiftPieces := by
    by_cases h0 : 0 ≤ x 0 <;> by_cases h1 : 0 ≤ x 1
    · have hd : d = fun _ ↦ (2 : ℝ) := by
        ext i
        fin_cases i <;> simp [d, h0, h1]
      simp [twoDimReLUShiftPieces, hd]
    · have hd : d = fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1 := by
        ext i
        fin_cases i <;> simp [d, h0, h1]
      simp [twoDimReLUShiftPieces, hd]
    · have hd : d = fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2 := by
        ext i
        fin_cases i <;> simp [d, h0, h1]
      simp [twoDimReLUShiftPieces, hd]
    · have hd : d = fun _ ↦ (1 : ℝ) := by
        ext i
        fin_cases i <;> simp [d, h0, h1]
      simp [twoDimReLUShiftPieces, hd]
  refine ⟨(Matrix.diagonal d, 0), hmem, ?_⟩
  ext i
  simp only [twoDimReLUShift_apply, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec_diagonal,
    d]
  by_cases hi : 0 ≤ x i
  · simp [hi, two_mul]
  · simp [hi, le_of_not_ge hi]

/-- `twoDimReLUShift` is globally bijective via the Fujisawa–Kuh theorem. -/
theorem bijective_twoDimReLUShift : Function.Bijective twoDimReLUShift := by
  refine bijective_of_isPiecewiseAffine_of_isPMatrix
    isPiecewiseAffine_twoDimReLUShift fun p hp ↦ ?_
  simp only [twoDimReLUShiftPieces, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    rw [Matrix.isPMatrix_diagonal_iff] <;>
    intro i <;> fin_cases i <;> norm_num

/-- `twoDimReLUShift` is a global open map (`IsOpenMap`) via the Fujisawa–Kuh theorem. -/
theorem isOpenMap_twoDimReLUShift : IsOpenMap twoDimReLUShift := by
  refine isOpenMap_of_isPiecewiseAffine_of_isPMatrix
    isPiecewiseAffine_twoDimReLUShift fun p hp ↦ ?_
  simp only [twoDimReLUShiftPieces, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    rw [Matrix.isPMatrix_diagonal_iff] <;>
    intro i <;> fin_cases i <;> norm_num

/-- One-dimensional absolute-value map `x ↦ (|x 0|)` on `Fin 1 → ℝ`, serving as a sharpness
counterexample where all leading principal minors are nonzero (`1` and `-1`) yet have opposite
signs. -/
def oneDimAbsMap (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ |x 0|

/-- Definitional expansion of `oneDimAbsMap`. -/
theorem oneDimAbsMap_def :
    oneDimAbsMap = fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ |x 0| :=
  rfl

/-- Componentwise evaluation of `oneDimAbsMap`. -/
@[simp, grind =]
theorem oneDimAbsMap_apply (x : Fin 1 → ℝ) (i : Fin 1) :
    oneDimAbsMap x i = |x 0| :=
  rfl

/-- **Sharpness counterexample for the Fujisawa–Kuh sign condition**: `oneDimAbsMap` is continuous
piecewise affine on `Fin 1 → ℝ` with affine pieces having nonzero `1 × 1` leading principal minors
(`1` and `-1`), yet opposite minor signs violate injectivity (`oneDimAbsMap (fun _ ↦ 1) =
oneDimAbsMap (fun _ ↦ -1)`). -/
theorem exists_not_injective_isPiecewiseAffine_fin_one :
    ∃ pieces : Finset (Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ)),
      IsPiecewiseAffine oneDimAbsMap pieces ∧
      (∀ (l : ℕ), 1 ≤ l → ∀ (hl₂ : l ≤ 1),
        ∀ p ∈ pieces, p.1.leadingPrincipalMinor hl₂ ≠ 0) ∧
      ¬ Function.Injective oneDimAbsMap := by
  let Mpos : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let Mneg : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let pieces : Finset (Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ)) := {(Mpos, 0), (Mneg, 0)}
  refine ⟨pieces, ?_, ?_, ?_⟩
  · refine ⟨continuous_pi fun _ ↦ (continuous_apply 0).abs, fun x ↦ ?_⟩
    rcases le_total 0 (x 0) with hx | hx
    · refine ⟨(Mpos, 0), by simp [pieces], ?_⟩
      ext i
      fin_cases i
      simp [oneDimAbsMap_apply, Mpos, abs_of_nonneg hx, Matrix.mulVec, dotProduct]
    · refine ⟨(Mneg, 0), by simp [pieces], ?_⟩
      ext i
      fin_cases i
      simp [oneDimAbsMap_apply, Mneg, abs_of_nonpos hx, Matrix.mulVec, dotProduct]
  · intro l hl₁ hl₂ p hp
    have hl_eq : l = 1 := le_antisymm hl₂ hl₁
    subst hl_eq
    simp only [pieces, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      simp [Mpos, Mneg]
  · intro hinj
    have heq :
        oneDimAbsMap (fun _ : Fin 1 ↦ (1 : ℝ)) = oneDimAbsMap (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
      ext i
      simp [oneDimAbsMap_apply]
    have hcontra := congrFun (hinj heq) 0
    norm_num at hcontra

end Witnesses

end NumericalAnalysis.NonlinearEquations
