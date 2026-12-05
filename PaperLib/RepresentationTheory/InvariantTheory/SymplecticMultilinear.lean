module

public import PaperLib.RepresentationTheory.InvariantTheory.SymplecticFirstFundamental
public import PaperLib.RepresentationTheory.Weingarten.OrthogonalSymplectic
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection

/-!
# Symplectic Unitary Trick and Complete-Pairing Multilinear Invariants

This module proves Weyl's unitary trick equating polynomial invariance under the compact symplectic
group $\mathrm{U}(2m) \cap \mathrm{Sp}(2m, \mathbb{C})$ with invariance under
$\mathrm{Sp}(2m, \mathbb{C})$, deduces the compact-group forms of the symplectic First
Fundamental Theorem, proves the complete-pairing characterization of symplectic-invariant
multilinear forms on $\mathbb{C}^{2m}$ (over both all permutations and canonical pairings), and
establishes explicit low-rank identities and a maximal-torus sharpness witness.

## Main declarations

- `Matrix.unitarySymplectic_invariant_iff_symplecticGroup_invariant`: Weyl's unitary trick equating
  polynomial invariance under $\mathrm{U}(2m) \cap \mathrm{Sp}(2m, \mathbb{C})$ and
  $\mathrm{Sp}(2m, \mathbb{C})$.
- `Matrix.mem_sympGramSubalgebra_iff_unitarySymplectic_invariant`,
  `Matrix.exists_mvPolynomial_sympGram_iff_unitarySymplectic`: compact-symplectic forms of the
  First Fundamental Theorem.
- `Matrix.sympPairingMultilinear`,
  `Matrix.multilinearMap_eq_zero_of_odd_of_symplecticGroup_invariant`,
  `Matrix.multilinearMap_eq_zero_of_odd_of_unitarySymplectic_invariant`,
  `Matrix.multilinearMap_mem_span_sympPairingMultilinear_iff`,
  `Matrix.multilinearMap_mem_span_sympPairingMultilinear_iff_unitarySymplectic`,
  `Matrix.span_range_sympPairingMultilinear_canonicalPairing_eq`: complete-pairing characterization
  of symplectic-invariant multilinear forms.
- `Matrix.eval_sympGramPoly_one_two_eq_det`, `Matrix.sympGramSubalgebra_one_right`,
  `Matrix.exists_torus_invariant_not_sympGram_polynomial`: determinant specialization,
  single-column triviality, and maximal-torus sharpness witness.
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

private abbrev SpIdx (m : ℕ) := Fin m ⊕ Fin m

private abbrev SpMat (m d : ℕ) := Matrix (SpIdx m) (Fin d) ℂ

private abbrev SpSq (m : ℕ) := Matrix (SpIdx m) (SpIdx m) ℂ

private abbrev SpPoly (m d : ℕ) := MvPolynomial (SpIdx m × Fin d) ℂ

private abbrev SpFVec (m : ℕ) := Fin (m + m) → ℂ

private abbrev SpFSq (m : ℕ) := Matrix (Fin (m + m)) (Fin (m + m)) ℂ

private abbrev IsSpInv {m d : ℕ} (P : SpPoly m d) : Prop :=
  ∀ (g : Matrix.symplecticGroup (Fin m) ℂ) (X : SpMat m d),
    MvPolynomial.eval (fun p : SpIdx m × Fin d ↦ ((g : SpSq m) * X) p.1 p.2) P =
      MvPolynomial.eval (fun p : SpIdx m × Fin d ↦ X p.1 p.2) P

private abbrev IsUSpInv {m d : ℕ} (P : SpPoly m d) : Prop :=
  ∀ (g : Matrix.unitaryGroup (SpIdx m) ℂ),
    (g : SpSq m)ᵀ * Matrix.J (Fin m) ℂ * (g : SpSq m) = Matrix.J (Fin m) ℂ →
    ∀ X : SpMat m d,
      MvPolynomial.eval (fun p : SpIdx m × Fin d ↦ ((g : SpSq m) * X) p.1 p.2) P =
        MvPolynomial.eval (fun p : SpIdx m × Fin d ↦ X p.1 p.2) P

/-! ### 2. Weyl's Unitary Trick: `U(2m) ∩ Sp(2m, ℂ)` vs `Sp(2m, ℂ)` Invariance -/

section UnitaryTrick

open TauCeti

private def sympFinMat {m : ℕ} (g : GLSymplecticFin m ℂ) : SpSq m :=
  (((g : GeneralLinearGroup (Fin (m + m)) ℂ) : SpFSq m)).submatrix finSumFinEquiv finSumFinEquiv

private def sympInvSubgroup {m d : ℕ} (P : SpPoly m d) : Subgroup (GLSymplecticFin m ℂ) where
  carrier := {g | ∀ X : SpMat m d,
    MvPolynomial.eval (fun p ↦ (sympFinMat g * X) p.1 p.2) P =
      MvPolynomial.eval (fun p ↦ X p.1 p.2) P}
  one_mem' X := by
    change MvPolynomial.eval
      (fun p ↦ (((1 : SpFSq m).submatrix finSumFinEquiv finSumFinEquiv) * X) p.1 p.2) P = _
    rw [submatrix_one_equiv, Matrix.one_mul]
  mul_mem' {a b} ha hb X := by
    rw [show sympFinMat (a * b) = sympFinMat a * sympFinMat b from
        (submatrix_mul_equiv _ _ finSumFinEquiv finSumFinEquiv finSumFinEquiv).symm,
      Matrix.mul_assoc, ha (sympFinMat b * X), hb X]
  inv_mem' {a} ha X := by
    have h := ha (sympFinMat a⁻¹ * X)
    have haa : a.1.val * (a⁻¹).1.val = 1 := by simp
    have hmul : sympFinMat a * sympFinMat a⁻¹ = 1 := by
      change a.1.val.submatrix finSumFinEquiv finSumFinEquiv *
          (a⁻¹).1.val.submatrix finSumFinEquiv finSumFinEquiv = 1
      rw [submatrix_mul_equiv, haa, submatrix_one_equiv]
    rwa [← Matrix.mul_assoc, hmul, Matrix.one_mul, eq_comm] at h

private def sympPartner {m : ℕ} (u : SpFVec m) : SpFVec m := -(JFin m ℂ *ᵥ star u)

private lemma star_sympPartner {m : ℕ} (u : SpFVec m) :
    star (sympPartner u) = u ᵥ* JFin m ℂ := by
  ext b
  change star (-(∑ a : Fin (m + m), JFin m ℂ b a * star (u a))) =
    ∑ a : Fin (m + m), u a * JFin m ℂ a b
  rw [star_neg, star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hJs : star (JFin m ℂ b a) = JFin m ℂ b a := by
    simpa [map_apply, Complex.star_def] using
      congrArg (fun M : SpFSq m ↦ M b a) (JFin_map (m := m) (starRingEnd ℂ))
  have hJt : JFin m ℂ a b = -JFin m ℂ b a := by
    simpa [transpose_apply] using
      congrArg (fun M : SpFSq m ↦ M b a) (JFin_transpose (m := m) (R := ℂ))
  rw [star_mul', star_star, hJs, hJt]; ring

private lemma JFin_mulVec_sympPartner {m : ℕ} (u : SpFVec m) :
    JFin m ℂ *ᵥ sympPartner u = star u := by
  rw [sympPartner, mulVec_neg, mulVec_mulVec, JFin_mul_self, neg_mulVec, one_mulVec, neg_neg]

private lemma star_sympPartner_dot_sympPartner {m : ℕ} {u : SpFVec m} (hu : star u ⬝ᵥ u = 1) :
    star (sympPartner u) ⬝ᵥ sympPartner u = 1 := by
  rw [star_sympPartner, ← dotProduct_mulVec, JFin_mulVec_sympPartner, dotProduct_comm, hu]

private lemma star_dot_sympPartner {m : ℕ} (u : SpFVec m) : star u ⬝ᵥ sympPartner u = 0 := by
  rw [sympPartner, dotProduct_neg, dotProduct_JFin_mulVec_self, neg_zero]

private lemma star_sympPartner_dot {m : ℕ} (u : SpFVec m) : star (sympPartner u) ⬝ᵥ u = 0 := by
  rw [star_sympPartner, ← dotProduct_mulVec, dotProduct_JFin_mulVec_self]

private def embed2Mat {m : ℕ} (u : SpFVec m) (a b c d : ℂ) : SpFSq m :=
  1 + (a - 1) • vecMulVec u (star u) + b • vecMulVec u (star (sympPartner u)) +
    c • vecMulVec (sympPartner u) (star u) +
    (d - 1) • vecMulVec (sympPartner u) (star (sympPartner u))

private lemma embed2Mat_mulVec {m : ℕ} (u : SpFVec m) (a b c d : ℂ) (x : SpFVec m) :
    embed2Mat u a b c d *ᵥ x =
      x + ((a - 1) * (star u ⬝ᵥ x) + b * (star (sympPartner u) ⬝ᵥ x)) • u +
        (c * (star u ⬝ᵥ x) + (d - 1) * (star (sympPartner u) ⬝ᵥ x)) • sympPartner u := by
  have hvmv : ∀ p q : SpFVec m, vecMulVec p q *ᵥ x = (q ⬝ᵥ x) • p := fun p q ↦ by
    ext i; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum]; ring
  simp only [embed2Mat, add_mulVec, one_mulVec, smul_mulVec, hvmv]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma embed2Mat_mul {m : ℕ} {u : SpFVec m} (hu : star u ⬝ᵥ u = 1)
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    embed2Mat u a₁ b₁ c₁ d₁ * embed2Mat u a₂ b₂ c₂ d₂ =
      embed2Mat u (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  classical
  ext i j
  have hx := congrFun (show (embed2Mat u a₁ b₁ c₁ d₁ * embed2Mat u a₂ b₂ c₂ d₂) *ᵥ
      Pi.single j 1 = embed2Mat u (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) *ᵥ Pi.single j 1 by
    let x : SpFVec m := Pi.single j 1
    rw [← mulVec_mulVec, embed2Mat_mulVec, embed2Mat_mulVec, embed2Mat_mulVec]
    have h1 : star u ⬝ᵥ (x + ((a₂ - 1) * (star u ⬝ᵥ x) + b₂ * (star (sympPartner u) ⬝ᵥ x)) • u +
        (c₂ * (star u ⬝ᵥ x) + (d₂ - 1) * (star (sympPartner u) ⬝ᵥ x)) • sympPartner u) =
        a₂ * (star u ⬝ᵥ x) + b₂ * (star (sympPartner u) ⬝ᵥ x) := by
      simp only [dotProduct_add, dotProduct_smul, hu, star_dot_sympPartner, smul_eq_mul]; ring
    have h2 : star (sympPartner u) ⬝ᵥ
        (x + ((a₂ - 1) * (star u ⬝ᵥ x) + b₂ * (star (sympPartner u) ⬝ᵥ x)) • u +
        (c₂ * (star u ⬝ᵥ x) + (d₂ - 1) * (star (sympPartner u) ⬝ᵥ x)) • sympPartner u) =
        c₂ * (star u ⬝ᵥ x) + d₂ * (star (sympPartner u) ⬝ᵥ x) := by
      simp only [dotProduct_add, dotProduct_smul, star_sympPartner_dot,
        star_sympPartner_dot_sympPartner hu, smul_eq_mul]; ring
    rw [h1, h2]; ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) i
  simpa [mulVec, dotProduct, Pi.single_apply] using hx

private lemma embed2Mat_transpose_mul_JFin_mul {m : ℕ} {u : SpFVec m} (hu : star u ⬝ᵥ u = 1)
    {a b c d : ℂ} (hdet : a * d - b * c = 1) :
    (embed2Mat u a b c d)ᵀ * JFin m ℂ * embed2Mat u a b c d = JFin m ℂ := by
  have huJ : ∀ y, u ⬝ᵥ (JFin m ℂ *ᵥ y) = star (sympPartner u) ⬝ᵥ y :=
    fun y ↦ by rw [dotProduct_mulVec, ← star_sympPartner]
  have hwJ : ∀ y, sympPartner u ⬝ᵥ (JFin m ℂ *ᵥ y) = -(star u ⬝ᵥ y) :=
    fun y ↦ by rw [dotProduct_JFin_mulVec_eq_neg, JFin_mulVec_sympPartner, dotProduct_comm]
  have hbilin : ∀ x y,
      (embed2Mat u a b c d *ᵥ x) ⬝ᵥ (JFin m ℂ *ᵥ (embed2Mat u a b c d *ᵥ y)) =
        x ⬝ᵥ (JFin m ℂ *ᵥ y) := fun x y ↦ by
    have hxJu : x ⬝ᵥ (JFin m ℂ *ᵥ u) = -(star (sympPartner u) ⬝ᵥ x) := by
      rw [dotProduct_JFin_mulVec_eq_neg, huJ]
    have hxJw : x ⬝ᵥ (JFin m ℂ *ᵥ sympPartner u) = star u ⬝ᵥ x := by
      rw [dotProduct_JFin_mulVec_eq_neg, hwJ, neg_neg]
    rw [embed2Mat_mulVec, embed2Mat_mulVec]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hxJu, hxJw, huJ, hwJ, hu, star_dot_sympPartner,
      star_sympPartner_dot, star_sympPartner_dot_sympPartner hu]
    linear_combination ((star u ⬝ᵥ x) * (star (sympPartner u) ⬝ᵥ y) -
      (star (sympPartner u) ⬝ᵥ x) * (star u ⬝ᵥ y)) * hdet
  ext i j
  have hL : (embed2Mat u a b c d *ᵥ Pi.single i 1) ⬝ᵥ
      (JFin m ℂ *ᵥ (embed2Mat u a b c d *ᵥ Pi.single j 1)) =
      ((embed2Mat u a b c d)ᵀ * JFin m ℂ * embed2Mat u a b c d) i j := by
    simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hL.symm.trans ((hbilin _ _).trans (by simp [mulVec, dotProduct, Pi.single_apply]))

private def embed2SL {m : ℕ} {u : SpFVec m} (hu : star u ⬝ᵥ u = 1) (a b c d : ℂ)
    (hdet : a * d - b * c = 1) : GLSymplecticFin m ℂ :=
  ⟨⟨embed2Mat u a b c d, embed2Mat u d (-b) (-c) a,
      by rw [embed2Mat_mul hu, show a * d + b * -c = 1 by linear_combination hdet,
          show a * -b + b * a = 0 by ring, show c * d + d * -c = 0 by ring,
          show c * -b + d * a = 1 by linear_combination hdet]; simp [embed2Mat],
      by rw [embed2Mat_mul hu, show d * a + -b * c = 1 by linear_combination hdet,
          show d * b + -b * d = 0 by ring, show -c * a + a * c = 0 by ring,
          show -c * b + a * d = 1 by linear_combination hdet]; simp [embed2Mat]⟩,
    GLSymplecticFin.mem_iff'.mpr (embed2Mat_transpose_mul_JFin_mul hu hdet)⟩

private lemma embed2SL_mul {m : ℕ} {u : SpFVec m} (hu : star u ⬝ᵥ u = 1)
    (a₁ b₁ c₁ d₁ : ℂ) (h₁ : a₁ * d₁ - b₁ * c₁ = 1)
    (a₂ b₂ c₂ d₂ : ℂ) (h₂ : a₂ * d₂ - b₂ * c₂ = 1) :
    embed2SL hu a₁ b₁ c₁ d₁ h₁ * embed2SL hu a₂ b₂ c₂ d₂ h₂ =
      embed2SL hu (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂)
        (by linear_combination (a₂ * d₂ - b₂ * c₂) * h₁ + h₂) := by
  ext i j; simpa [embed2SL] using congrArg (fun M : SpFSq m ↦ M i j)
    (embed2Mat_mul hu a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂)

private lemma embed2SL_mem_sympInvSubgroup_of_unitary {m d : ℕ} {P : SpPoly m d}
    (hinv : IsUSpInv P) {u : SpFVec m} (hu : star u ⬝ᵥ u = 1)
    (α β : ℂ) (hunit : α * star α + β * star β = 1) :
    embed2SL hu α β (-star β) (star α) (by linear_combination hunit) ∈ sympInvSubgroup P := by
  let gFin := embed2SL hu α β (-star β) (star α) (by linear_combination hunit)
  let M : SpSq m := sympFinMat gFin
  have hM_star : star M = (embed2Mat u (star α) (-β) (star β) α).submatrix
      finSumFinEquiv finSumFinEquiv := by
    ext i j
    simp only [M, sympFinMat, gFin, embed2SL, star_eq_conjTranspose, conjTranspose_apply,
      submatrix_apply, embed2Mat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, star_add, star_sub, star_mul', star_one, Pi.star_apply,
      star_star]
    by_cases hij : j = i
    · subst hij; simp; ring
    · simp [hij, Ne.symm hij]; ring
  have hM_unit : M ∈ unitaryGroup (SpIdx m) ℂ := by
    rw [mem_unitaryGroup_iff, hM_star]
    have hmul : embed2Mat u α β (-star β) (star α) * embed2Mat u (star α) (-β) (star β) α = 1 := by
      rw [embed2Mat_mul hu, show α * star α + β * star β = 1 from hunit,
        show α * -β + β * α = 0 by ring, show -star β * star α + star α * star β = 0 by ring,
        show -star β * -β + star α * α = 1 by linear_combination hunit]; simp [embed2Mat]
    change (embed2Mat u α β (-star β) (star α)).submatrix finSumFinEquiv finSumFinEquiv *
      (embed2Mat u (star α) (-β) (star β) α).submatrix finSumFinEquiv finSumFinEquiv = 1
    rw [submatrix_mul_equiv, hmul, submatrix_one_equiv]
  have hM_symp : Mᵀ * J (Fin m) ℂ * M = J (Fin m) ℂ :=
    SymplecticGroup.mem_iff'.mp (submatrix_mem_symplecticGroup (GLSymplecticFin.mem_iff.mp gFin.2))
  exact fun X ↦ hinv ⟨M, hM_unit⟩ hM_symp X

private def unitCircleSeq (k : ℕ) : ℂ :=
  let t : ℝ := (k : ℝ) + 2
  (((t ^ 2 - 1 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / (((t ^ 2 + 1 : ℝ) : ℂ))

private lemma unitCircleSeq_mul_star (k : ℕ) : unitCircleSeq k * star (unitCircleSeq k) = 1 := by
  dsimp only [unitCircleSeq]; set t : ℝ := (k : ℝ) + 2
  have hd : ((t ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [star_div₀, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  field_simp [hd]
  have hrel : (((t ^ 2 - 1 : ℝ) : ℂ)) ^ 2 + (((2 * t : ℝ) : ℂ)) ^ 2 =
      (((t ^ 2 + 1 : ℝ) : ℂ)) ^ 2 := by
    exact_mod_cast (by ring : (t ^ 2 - 1) ^ 2 + (2 * t) ^ 2 = (t ^ 2 + 1) ^ 2)
  calc (((t ^ 2 - 1 : ℝ) : ℂ) + ((t * 2 : ℝ) : ℂ) * Complex.I) *
        (((t ^ 2 - 1 : ℝ) : ℂ) + -(((t * 2 : ℝ) : ℂ) * Complex.I))
      = (((t ^ 2 - 1 : ℝ) : ℂ)) ^ 2 - (((2 * t : ℝ) : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
    _ = (((t ^ 2 + 1 : ℝ) : ℂ)) ^ 2 := by rw [Complex.I_sq]; linear_combination hrel

private lemma unitCircleSeq_injective : Function.Injective unitCircleSeq := by
  intro j k hjk
  have hre_calc : ∀ n : ℕ,
      (unitCircleSeq n).re = (((n : ℝ) + 2) ^ 2 - 1) / (((n : ℝ) + 2) ^ 2 + 1) := fun n ↦ by
    dsimp only [unitCircleSeq]; set t : ℝ := (n : ℝ) + 2
    rw [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hre := congrArg Complex.re hjk
  rw [hre_calc j, hre_calc k, div_eq_div_iff (by positivity) (by positivity)] at hre
  have ht : (j : ℝ) + 2 = (k : ℝ) + 2 := by
    nlinarith [show (0 : ℝ) < j + 2 by positivity, show (0 : ℝ) < k + 2 by positivity]
  exact Nat.cast_injective (by linarith : (j : ℝ) = (k : ℝ))

private lemma embed2SL_diag_mem_sympInvSubgroup {m d : ℕ} {P : SpPoly m d}
    (hinv : IsUSpInv P) {u : SpFVec m} (hu : star u ⬝ᵥ u = 1) {z : ℂ} (hz : z ≠ 0) :
    embed2SL hu z 0 0 z⁻¹ (by simp [mul_inv_cancel₀ hz]) ∈ sympInvSubgroup P := by
  classical
  intro X
  let E₁ := (vecMulVec u (star u)).submatrix finSumFinEquiv finSumFinEquiv
  let E₂ := (vecMulVec (sympPartner u) (star (sympPartner u))).submatrix
    finSumFinEquiv finSumFinEquiv
  let A₀ := (1 - E₁ - E₂) * X; let A₁ := E₁ * X; let A₂ := E₂ * X
  have hDX : ∀ w : ℂ, (hv : w ≠ 0) →
      sympFinMat (embed2SL hu w 0 0 w⁻¹ (by simp [mul_inv_cancel₀ hv])) * X =
        A₀ + w • A₁ + w⁻¹ • A₂ := fun w hv ↦ by
    have hmat : sympFinMat (embed2SL hu w 0 0 w⁻¹ (by simp [mul_inv_cancel₀ hv])) =
        (1 - E₁ - E₂) + w • E₁ + w⁻¹ • E₂ := by
      ext r s
      simp only [sympFinMat, embed2SL, embed2Mat, E₁, E₂, zero_smul, add_zero, submatrix_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Equiv.apply_eq_iff_eq]
      ring
    rw [hmat, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
  let N := P.totalDegree
  let qE : SpIdx m × Fin d → Polynomial ℂ := fun p ↦ Polynomial.C (A₂ p.1 p.2) +
    Polynomial.C (A₀ p.1 p.2) * Polynomial.X + Polynomial.C (A₁ p.1 p.2) * Polynomial.X ^ 2
  let Fpoly : Polynomial ℂ :=
    (∑ α ∈ P.support, Polynomial.C (P.coeff α) * Polynomial.X ^ (N - α.sum fun _ k ↦ k) *
        (α.prod fun p k ↦ qE p ^ k)) -
      Polynomial.C (MvPolynomial.eval (fun p ↦ X p.1 p.2) P) * Polynomial.X ^ N
  have hFeval : ∀ {w : ℂ} (hw : w ≠ 0), Fpoly.eval w = w ^ N * (MvPolynomial.eval
        (fun p ↦ (sympFinMat (embed2SL hu w 0 0 w⁻¹
          (by simp [mul_inv_cancel₀ hw])) * X) p.1 p.2) P -
        MvPolynomial.eval (fun p ↦ X p.1 p.2) P) := fun {w} hw ↦ by
    have hq : ∀ p, (qE p).eval w = w * (A₀ + w • A₁ + w⁻¹ • A₂) p.1 p.2 := fun p ↦ by
      simp only [qE, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc A₂ p.1 p.2 + A₀ p.1 p.2 * w + A₁ p.1 p.2 * w ^ 2
          = w * A₀ p.1 p.2 + w ^ 2 * A₁ p.1 p.2 + (w * w⁻¹) * A₂ p.1 p.2 := by
            rw [mul_inv_cancel₀ hw, one_mul]; ring
        _ = _ := by ring
    rw [hDX w hw, ← Polynomial.coe_evalRingHom]
    simp only [Fpoly, map_sub, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, mul_sub]
    congr 1
    · conv_rhs => rw [MvPolynomial.as_sum P, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hprod : Polynomial.eval w (α.prod fun p k ↦ qE p ^ k) =
          w ^ (α.sum fun _ k ↦ k) * (α.prod fun p k ↦ (A₀ + w • A₁ + w⁻¹ • A₂) p.1 p.2 ^ k) := by
        rw [Finsupp.prod, Finsupp.prod, ← Polynomial.coe_evalRingHom, map_prod]
        simp_rw [map_pow, Polynomial.coe_evalRingHom, hq, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, Finsupp.sum]
      rw [hprod, MvPolynomial.eval_monomial]
      calc _ = (w ^ (N - α.sum fun _ k ↦ k) * w ^ (α.sum fun _ k ↦ k)) *
            (P.coeff α * (α.prod fun p k ↦ (A₀ + w • A₁ + w⁻¹ • A₂) p.1 p.2 ^ k)) := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel (MvPolynomial.le_totalDegree hα)]
    · exact mul_comm _ _
  have hFzero : Fpoly = 0 := by
    by_contra hFne
    let S : Finset ℂ := (Finset.range (Fpoly.natDegree + 1)).image unitCircleSeq
    have hS_sub : ∀ ζ ∈ S, ζ ∈ Fpoly.roots := fun ζ hζ ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hζ
      have hk_unit := unitCircleSeq_mul_star k
      have hk_ne : unitCircleSeq k ≠ 0 := fun h0 ↦ by simp [h0] at hk_unit
      have hmem := embed2SL_mem_sympInvSubgroup_of_unitary hinv hu (unitCircleSeq k) 0
        (by simpa using hk_unit) X
      have heq_g : embed2SL hu (unitCircleSeq k) 0 0 (unitCircleSeq k)⁻¹
          (by simp [mul_inv_cancel₀ hk_ne]) =
          embed2SL hu (unitCircleSeq k) 0 (-star 0) (star (unitCircleSeq k))
            (by linear_combination (by simpa using hk_unit :
              unitCircleSeq k * star (unitCircleSeq k) + 0 * star 0 = 1)) := by
        ext i j; simp [embed2SL, inv_eq_of_mul_eq_one_right hk_unit]
      rw [Polynomial.mem_roots hFne, Polynomial.IsRoot.def, hFeval hk_ne, heq_g, hmem, sub_self,
        mul_zero]
    have hcard : S.card ≤ Fpoly.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup S)).mpr hS_sub)
    rw [Finset.card_image_of_injective _ unitCircleSeq_injective, Finset.card_range] at hcard
    exact absurd (hcard.trans (Polynomial.card_roots' Fpoly)) (by omega)
  have heval_z := hFeval hz; rw [hFzero, Polynomial.eval_zero] at heval_z
  exact sub_eq_zero.mp ((mul_eq_zero.mp heval_z.symm).resolve_left (pow_ne_zero N hz))

private lemma symplecticTransvection_mem_sympInvSubgroup {m d : ℕ} {P : SpPoly m d}
    (hinv : IsUSpInv P) (v : SpFVec m) (c : ℂ) :
    GLSymplecticFin.symplecticTransvection v c ∈ sympInvSubgroup P := by
  let H := sympInvSubgroup P
  have hunit_complex : ∀ {u : SpFVec m} (hu : star u ⬝ᵥ u = 1) (d₀ : ℂ),
      GLSymplecticFin.symplecticTransvection u d₀ ∈ H := fun {u} hu d₀ ↦ by
    have hbase : embed2SL hu 1 (7 / 12 : ℂ) 0 1 (by ring) ∈ H := by
      have hprod : embed2SL hu (3 / 5 : ℂ) (4 / 5) (-star (4 / 5)) (star (3 / 5)) (by norm_num) *
          embed2SL hu (3 / 4 : ℂ) 0 0 (3 / 4)⁻¹ (by norm_num) *
          embed2SL hu (4 / 5 : ℂ) (-3 / 5) (-star (-3 / 5)) (star (4 / 5)) (by norm_num) =
          embed2SL hu 1 (7 / 12 : ℂ) 0 1 (by ring) := by
        rw [embed2SL_mul, embed2SL_mul]; ext i j; simp only [embed2SL]; norm_num
      rw [← hprod]
      exact H.mul_mem (H.mul_mem
        (embed2SL_mem_sympInvSubgroup_of_unitary hinv hu (3 / 5) (4 / 5) (by norm_num))
        (embed2SL_diag_mem_sympInvSubgroup hinv hu (by norm_num : (3 / 4 : ℂ) ≠ 0)))
        (embed2SL_mem_sympInvSubgroup_of_unitary hinv hu (4 / 5) (-3 / 5) (by norm_num))
    have hsq : ∀ w : ℂ, embed2SL hu 1 (7 / 12 * w ^ 2) 0 1 (by ring) ∈ H := fun w ↦ by
      by_cases hw : w = 0
      · subst hw
        rw [show embed2SL hu 1 (7 / 12 * (0 : ℂ) ^ 2) 0 1 (by ring) = 1 by
          ext i j; simp [embed2SL, embed2Mat]]
        exact H.one_mem
      · have hconj : embed2SL hu w 0 0 w⁻¹ (by simp [mul_inv_cancel₀ hw]) *
            embed2SL hu 1 (7 / 12 : ℂ) 0 1 (by ring) *
            embed2SL hu w⁻¹ 0 0 w (by simp [inv_mul_cancel₀ hw]) =
            embed2SL hu 1 (7 / 12 * w ^ 2) 0 1 (by ring) := by
          rw [embed2SL_mul, embed2SL_mul]; ext i j
          simp [embed2SL, mul_inv_cancel₀ hw, inv_mul_cancel₀ hw,
            show w * (7 / 12 : ℂ) * w = 7 / 12 * w ^ 2 by ring]
        rw [← hconj]
        exact H.mul_mem (H.mul_mem (embed2SL_diag_mem_sympInvSubgroup hinv hu hw) hbase)
          (by simpa only [inv_inv] using
            embed2SL_diag_mem_sympInvSubgroup hinv hu (inv_ne_zero hw))
    have hsq_neg : ∀ w : ℂ, embed2SL hu 1 (-(7 / 12 * w ^ 2)) 0 1 (by ring) ∈ H := fun w ↦ by
      have hi : (embed2SL hu 1 (7 / 12 * w ^ 2) 0 1 (by ring))⁻¹ =
          embed2SL hu 1 (-(7 / 12 * w ^ 2)) 0 1 (by ring) :=
        mul_left_cancel (a := embed2SL hu 1 (7 / 12 * w ^ 2) 0 1 (by ring))
          (by rw [mul_inv_cancel, embed2SL_mul]; ext i j; simp [embed2SL, embed2Mat])
      exact hi ▸ H.inv_mem (hsq w)
    let w₁ : ℂ := (12 / 7 * d₀ + 1) / 2; let w₂ : ℂ := (12 / 7 * d₀ - 1) / 2
    have htr : embed2SL hu 1 d₀ 0 1 (by ring) = GLSymplecticFin.symplecticTransvection u d₀ := by
      ext i j; have hcoe := congrArg (fun M : SpFSq m ↦ M i j)
        (GLSymplecticFin.coe_symplecticTransvection u d₀)
      simp only [embed2SL, embed2Mat, sub_self, zero_smul, add_zero, star_sympPartner] at hcoe ⊢
      exact hcoe.symm
    have hdiff : embed2SL hu 1 (7 / 12 * w₁ ^ 2) 0 1 (by ring) *
        embed2SL hu 1 (-(7 / 12 * w₂ ^ 2)) 0 1 (by ring) = embed2SL hu 1 d₀ 0 1 (by ring) := by
      rw [embed2SL_mul]; ext i j
      simp [embed2SL, show -(7 / 12 * w₂ ^ 2) + 7 / 12 * w₁ ^ 2 = d₀ by dsimp [w₁, w₂]; ring]
    rw [← htr, ← hdiff]; exact H.mul_mem (hsq w₁) (hsq_neg w₂)
  by_cases hv : v = 0
  · rw [hv, GLSymplecticFin.symplecticTransvection_zero_left]; exact H.one_mem
  · obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hv
    let s : ℝ := ∑ a : Fin (m + m), Complex.normSq (v a)
    have hs_pos : 0 < s := Finset.sum_pos' (fun a _ ↦ Complex.normSq_nonneg (v a))
      ⟨a₀, Finset.mem_univ a₀, Complex.normSq_pos.mpr ha₀⟩
    let r : ℝ := Real.sqrt s
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs_pos).ne'
    let u : SpFVec m := (r : ℂ)⁻¹ • v
    have hu : star u ⬝ᵥ u = 1 := by
      have hr2 : (r : ℂ) * (r : ℂ) = (s : ℂ) := by exact_mod_cast Real.mul_self_sqrt hs_pos.le
      have hterm : ∀ a, star ((r : ℂ)⁻¹ * v a) * ((r : ℂ)⁻¹ * v a) =
          ((s : ℂ))⁻¹ * (Complex.normSq (v a) : ℂ) := fun a ↦ by
        rw [star_mul, star_inv₀, show star (r : ℂ) = (r : ℂ) by simp,
          show star (v a) * (r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * v a) =
            ((r : ℂ) * (r : ℂ))⁻¹ * (v a * star (v a)) by rw [mul_inv]; ring,
          hr2, show v a * star (v a) = (Complex.normSq (v a) : ℂ) by
            simpa [Complex.star_def] using Complex.mul_conj (v a)]
      simp only [u, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne')
    rw [show v = (r : ℂ) • u by simp [u, smul_smul, mul_inv_cancel₀ hr_ne],
      GLSymplecticFin.symplecticTransvection_smul]
    exact hunit_complex hu ((r : ℂ) ^ 2 * c)

/-- **Weyl's unitary trick for symplectic matrix polynomials**: a complex polynomial in the entries
of `Matrix (Fin m ⊕ Fin m) (Fin d) ℂ` is invariant under left multiplication by all unitary
symplectic matrices `g ∈ U(2m) ∩ Sp(2m, ℂ)` if and only if it is invariant under left
multiplication by the full complex symplectic group `Matrix.symplecticGroup (Fin m) ℂ`. -/
theorem unitarySymplectic_invariant_iff_symplecticGroup_invariant (m d : ℕ)
    (P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℂ) :
    (∀ (g : Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ),
      (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ * Matrix.J (Fin m) ℂ *
        (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) = Matrix.J (Fin m) ℂ →
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℂ,
        MvPolynomial.eval
            (fun p : (Fin m ⊕ Fin m) × Fin d ↦
              ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) * X) p.1 p.2) P =
          MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦ X p.1 p.2) P) ↔
    (∀ (g : Matrix.symplecticGroup (Fin m) ℂ) (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℂ),
      MvPolynomial.eval
          (fun p : (Fin m ⊕ Fin m) × Fin d ↦
            ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) * X) p.1 p.2) P =
        MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦ X p.1 p.2) P) := by
  refine ⟨fun hinv g X ↦ ?_,
    fun hinv g hg X ↦ hinv ⟨(g : SpSq m), SymplecticGroup.mem_iff'.mpr hg⟩ X⟩
  have htop : sympInvSubgroup P = ⊤ :=
    GLSymplecticFin.eq_top_of_symplecticTransvection_mem (sympInvSubgroup P)
      (symplecticTransvection_mem_sympInvSubgroup hinv)
  let G : SpSq m := g; let Ginv : SpSq m := (g⁻¹ : symplecticGroup (Fin m) ℂ)
  let M := G.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let Minv := Ginv.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hM_sub : M.submatrix finSumFinEquiv finSumFinEquiv = G := by ext i j; simp [M]
  have hmul1 : M * Minv = 1 := by
    change G.submatrix _ _ * Ginv.submatrix _ _ = 1
    rw [submatrix_mul_equiv, show G * Ginv = 1 from congrArg Subtype.val (mul_inv_cancel g),
      submatrix_one_equiv]
  have hmul2 : Minv * M = 1 := by
    change Ginv.submatrix _ _ * G.submatrix _ _ = 1
    rw [submatrix_mul_equiv, show Ginv * G = 1 from congrArg Subtype.val (inv_mul_cancel g),
      submatrix_one_equiv]
  let gFin : GLSymplecticFin m ℂ :=
    ⟨⟨M, Minv, hmul1, hmul2⟩, GLSymplecticFin.mem_iff.mpr
      (mul_JFin_mul_transpose_of_submatrix_mem_symplecticGroup (by rw [hM_sub]; exact g.2))⟩
  have hgFin_mem : gFin ∈ sympInvSubgroup P := by rw [htop]; trivial
  simpa [show sympFinMat gFin = G from hM_sub, G] using hgFin_mem X

end UnitaryTrick

/-- **First Fundamental Theorem of Invariant Theory for `U(2m) ∩ Sp(2m, ℂ)` (algebraic form)**: a
complex polynomial `P` in the entries of `Matrix (Fin m ⊕ Fin m) (Fin d) ℂ` belongs to
`Matrix.sympGramSubalgebra m d` if and only if its evaluation is invariant under left
multiplication by all unitary symplectic matrices `g ∈ U(2m) ∩ Sp(2m, ℂ)`. -/
theorem mem_sympGramSubalgebra_iff_unitarySymplectic_invariant (m d : ℕ)
    (P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℂ) :
    P ∈ sympGramSubalgebra m d ↔
      ∀ (g : Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ),
        (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ * Matrix.J (Fin m) ℂ *
          (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) = Matrix.J (Fin m) ℂ →
        ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℂ,
          MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦
              ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) * X) p.1 p.2) P =
            MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦ X p.1 p.2) P :=
  (mem_sympGramSubalgebra_iff_symplecticGroup_invariant m d P).trans
    (unitarySymplectic_invariant_iff_symplecticGroup_invariant m d P).symm


/-- **First Fundamental Theorem of Invariant Theory for `U(2m) ∩ Sp(2m, ℂ)` (function form)**: a
function `F : Matrix (Fin m ⊕ Fin m) (Fin d) ℂ → ℂ` is a polynomial in the symplectic Gram matrix
`Xᵀ * Matrix.J (Fin m) ℂ * X` if and only if `F` is a polynomial function invariant under left
multiplication by all unitary symplectic matrices `g ∈ U(2m) ∩ Sp(2m, ℂ)`. -/
theorem exists_mvPolynomial_sympGram_iff_unitarySymplectic (m d : ℕ)
    (F : Matrix (Fin m ⊕ Fin m) (Fin d) ℂ → ℂ) :
    (∃ Q : MvPolynomial (Fin d × Fin d) ℂ,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℂ,
        F X = MvPolynomial.eval
          (fun p : Fin d × Fin d ↦ (Xᵀ * Matrix.J (Fin m) ℂ * X) p.1 p.2) Q) ↔
    (∃ P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℂ,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℂ,
        F X = MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦ X p.1 p.2) P) ∧
    (∀ (g : Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ),
      (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ * Matrix.J (Fin m) ℂ *
        (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) = Matrix.J (Fin m) ℂ →
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℂ,
        F ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) * X) = F X) := by
  refine (exists_mvPolynomial_sympGram_iff m d F).trans ⟨fun ⟨hpoly, hinv⟩ ↦
    ⟨hpoly, fun g hg X ↦ hinv ⟨(g : SpSq m), SymplecticGroup.mem_iff'.mpr hg⟩ X⟩, ?_⟩
  rintro ⟨⟨P, hP⟩, hinv⟩
  exact ⟨⟨P, hP⟩, fun g X ↦ by
    rw [hP, hP]; exact (unitarySymplectic_invariant_iff_symplecticGroup_invariant m d P).mp
      (fun u hu Y ↦ by rw [← hP, ← hP]; exact hinv u hu Y) g X⟩


/-! ### 4. Complete-Pairing Characterization of Symplectic-Invariant Multilinear Forms -/

section MultilinearPairing

open Weingarten TauCeti

private lemma prod_sympPairing_update {m k : ℕ} [DecidableEq (Fin (2 * k))]
    (σ : Equiv.Perm (Fin (2 * k))) (v : Fin (2 * k) → SpIdx m → ℂ)
    (i : Fin (2 * k)) (w : SpIdx m → ℂ) :
    (∏ r : Fin k, stdSymplecticBilinForm ℂ m
        (Function.update v i w (σ ⟨2 * r.1, by omega⟩))
        (Function.update v i w (σ ⟨2 * r.1 + 1, by omega⟩))) =
      (if (σ.symm i).1 % 2 = 0
        then stdSymplecticBilinForm ℂ m w (v (σ ⟨2 * ((σ.symm i).1 / 2) + 1, by omega⟩))
        else stdSymplecticBilinForm ℂ m (v (σ ⟨2 * ((σ.symm i).1 / 2), by omega⟩)) w) *
      ∏ r ∈ Finset.univ.erase (⟨(σ.symm i).1 / 2, by omega⟩ : Fin k),
        stdSymplecticBilinForm ℂ m
          (v (σ ⟨2 * r.1, by omega⟩)) (v (σ ⟨2 * r.1 + 1, by omega⟩)) := by
  let j₀ : ℕ := (σ.symm i).1
  have hj₀ : j₀ < 2 * k := (σ.symm i).isLt
  let r₀ : Fin k := ⟨j₀ / 2, by omega⟩
  have hne : ∀ (r : Fin k) (b : ℕ) (hb : 2 * r.1 + b < 2 * k), b < 2 →
      (r.1 ≠ r₀.1 ∨ j₀ % 2 ≠ b) → σ ⟨2 * r.1 + b, hb⟩ ≠ i := fun r b hb hb2 hor h ↦ by
    have hv : j₀ = 2 * r.1 + b := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm)
    dsimp [r₀] at hor; omega
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]; congr 1
  · by_cases hm : (σ.symm i).1 % 2 = 0
    · have h0 : σ ⟨2 * r₀.1, by omega⟩ = i := by
        rw [show (⟨2 * r₀.1, by omega⟩ : Fin (2 * k)) = σ.symm i from
          Fin.ext (by change 2 * (j₀ / 2) = j₀; omega)]; simp
      have h1 := hne r₀ 1 (by omega) (by omega) (Or.inr (by omega))
      rw [h0, Function.update_self, Function.update_of_ne h1,
        ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    · have h1 : σ ⟨2 * r₀.1 + 1, by omega⟩ = i := by
        rw [show (⟨2 * r₀.1 + 1, by omega⟩ : Fin (2 * k)) = σ.symm i from
          Fin.ext (by change 2 * (j₀ / 2) + 1 = j₀; omega)]; simp
      have h0 : σ ⟨2 * r₀.1, by omega⟩ ≠ i := by
        simpa using hne r₀ 0 (by omega) (by omega) (Or.inr (by omega))
      rw [h1, Function.update_of_ne h0, Function.update_self,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  · refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrne : r.1 ≠ r₀.1 := fun h ↦ Finset.ne_of_mem_erase hr (Fin.ext h)
    have h0 : σ ⟨2 * r.1, by omega⟩ ≠ i := by
      simpa using hne r 0 (by omega) (by omega) (Or.inl hrne)
    rw [Function.update_of_ne h0,
      Function.update_of_ne (hne r 1 (by omega) (by omega) (Or.inl hrne))]

/-- Complete-pairing `(2 * k)`-multilinear functional on `(Fin m ⊕ Fin m) → ℂ` associated to a
permutation `σ : Equiv.Perm (Fin (2 * k))`:
`v ↦ ∏ r : Fin k, TauCeti.stdSymplecticBilinForm ℂ m (v (σ (2 * r))) (v (σ (2 * r + 1)))`. -/
def sympPairingMultilinear (m k : ℕ) (σ : Equiv.Perm (Fin (2 * k))) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin (2 * k) ↦ (Fin m ⊕ Fin m) → ℂ) ℂ where
  toFun v := ∏ r : Fin k,
    stdSymplecticBilinForm ℂ m (v (σ ⟨2 * r.1, by omega⟩)) (v (σ ⟨2 * r.1 + 1, by omega⟩))
  map_update_add' := fun {_} v i x y ↦ by
    rw [prod_sympPairing_update, prod_sympPairing_update, prod_sympPairing_update]
    split_ifs <;> simp only [map_add, LinearMap.add_apply] <;> ring
  map_update_smul' := fun {_} v i c x ↦ by
    rw [prod_sympPairing_update, prod_sympPairing_update]
    split_ifs <;> simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

/-- Definitional expansion of `Matrix.sympPairingMultilinear`. -/
theorem sympPairingMultilinear_def (m k : ℕ) (σ : Equiv.Perm (Fin (2 * k)))
    (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℂ) :
    sympPairingMultilinear m k σ v = ∏ r : Fin k, stdSymplecticBilinForm ℂ m
      (v (σ ⟨2 * r.1, by omega⟩)) (v (σ ⟨2 * r.1 + 1, by omega⟩)) := by rfl

/-- Evaluation formula for `Matrix.sympPairingMultilinear`. -/
@[simp, grind =]
theorem sympPairingMultilinear_apply (m k : ℕ) (σ : Equiv.Perm (Fin (2 * k)))
    (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℂ) :
    sympPairingMultilinear m k σ v = ∏ r : Fin k, stdSymplecticBilinForm ℂ m
      (v (σ ⟨2 * r.1, by omega⟩)) (v (σ ⟨2 * r.1 + 1, by omega⟩)) := by rfl

/-- Every complete-pairing multilinear functional is `Sp(2m, ℂ)`-invariant. -/
theorem sympPairingMultilinear_symplecticGroup_invariant (m k : ℕ)
    (σ : Equiv.Perm (Fin (2 * k))) (g : Matrix.symplecticGroup (Fin m) ℂ)
    (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℂ) :
    sympPairingMultilinear m k σ
        (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) *ᵥ v i) =
      sympPairingMultilinear m k σ v := by
  simp only [sympPairingMultilinear_apply]; refine Finset.prod_congr rfl fun r _ ↦ ?_
  exact congrArg (fun B : LinearMap.BilinForm ℂ (SpIdx m → ℂ) ↦
      B (v (σ ⟨2 * r.1, by omega⟩)) (v (σ ⟨2 * r.1 + 1, by omega⟩)))
    (stdSymplecticBilinForm_comp_stdSymplecticRep ℂ m g)

private lemma multilinearMap_symp_is_polynomial {m d : ℕ}
    (T : MultilinearMap (RingHom.id ℂ) (fun _ : Fin d ↦ SpIdx m → ℂ) ℂ) :
    ∃ P : SpPoly m d, ∀ X : SpMat m d,
      T (fun i a ↦ X a i) = MvPolynomial.eval (fun p : SpIdx m × Fin d ↦ X p.1 p.2) P := by
  classical
  refine ⟨∑ f : Fin d → SpIdx m,
      MvPolynomial.C (T fun i ↦ Pi.single (f i) 1) * ∏ i : Fin d, MvPolynomial.X (f i, i),
    fun X ↦ ?_⟩
  calc T (fun i a ↦ X a i)
      = T (fun i ↦ ∑ a : SpIdx m, X a i • Pi.single a (1 : ℂ)) := by
        congr 1; ext i a; simp [Pi.single_apply]
    _ = ∑ f : Fin d → SpIdx m, T (fun i ↦ X (f i) i • Pi.single (f i) (1 : ℂ)) := by
        simpa [Fintype.piFinset_univ] using T.map_sum_finset
          (fun i a ↦ X a i • Pi.single a (1 : ℂ)) (fun _ : Fin d ↦ (Finset.univ : Finset (SpIdx m)))
    _ = ∑ f : Fin d → SpIdx m, (∏ i : Fin d, X (f i) i) * T (fun i ↦ Pi.single (f i) (1 : ℂ)) :=
        Finset.sum_congr rfl fun f _ ↦ by
          rw [MultilinearMap.map_smul_univ, smul_eq_mul]; simp only [RingHom.id_apply]
    _ = _ := by simp [mul_comm]

private lemma multilinearMap_symplecticGroup_invariant_of_unitarySymplectic {m d : ℕ}
    (T : MultilinearMap (RingHom.id ℂ) (fun _ : Fin d ↦ SpIdx m → ℂ) ℂ)
    (hinv : ∀ (g : Matrix.unitaryGroup (SpIdx m) ℂ),
      (g : SpSq m)ᵀ * Matrix.J (Fin m) ℂ * (g : SpSq m) = Matrix.J (Fin m) ℂ →
      ∀ v : Fin d → SpIdx m → ℂ, T (fun i ↦ (g : SpSq m) *ᵥ v i) = T v)
    (g : Matrix.symplecticGroup (Fin m) ℂ) (v : Fin d → SpIdx m → ℂ) :
    T (fun i ↦ (g : SpSq m) *ᵥ v i) = T v := by
  obtain ⟨P, hP⟩ := multilinearMap_symp_is_polynomial T
  let X : SpMat m d := Matrix.of fun a i ↦ v i a
  have hX : ∀ g' : SpSq m, T (fun i ↦ g' *ᵥ v i) =
      MvPolynomial.eval (fun p ↦ (g' * X) p.1 p.2) P := fun g' ↦ by
    rw [show (fun i ↦ g' *ᵥ v i) = (fun i a ↦ (g' * X) a i) by
      ext i a; simp [X, Matrix.mul_apply, mulVec, dotProduct]]; exact hP (g' * X)
  rw [hX, show T v = MvPolynomial.eval (fun p ↦ X p.1 p.2) P from hP X]
  refine (unitarySymplectic_invariant_iff_symplecticGroup_invariant m d P).mp (fun u hu Y ↦ ?_) g X
  rw [← hP Y, ← hP ((u : SpSq m) * Y), show (fun i a ↦ ((u : SpSq m) * Y) a i) =
    (fun i ↦ (u : SpSq m) *ᵥ fun a ↦ Y a i) by ext i a; simp [Matrix.mul_apply, mulVec, dotProduct]]
  exact hinv u hu _

private lemma multilinearMap_symp_eq_sum_deg_one {m d : ℕ}
    (T : MultilinearMap (RingHom.id ℂ) (fun _ : Fin d ↦ SpIdx m → ℂ) ℂ)
    (hinv : ∀ (g : Matrix.symplecticGroup (Fin m) ℂ) (v : Fin d → SpIdx m → ℂ),
      T (fun i ↦ (g : SpSq m) *ᵥ v i) = T v) :
    ∃ Q : MvPolynomial (Fin d × Fin d) ℂ, ∀ v : Fin d → SpIdx m → ℂ,
      T v = ∑ β ∈ Q.support with
          (∀ i : Fin d, (∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i)) = 1),
        Q.coeff β * ∏ p ∈ β.support, stdSymplecticBilinForm ℂ m (v p.1) (v p.2) ^ (β p) := by
  classical
  let F : SpMat m d → ℂ := fun X ↦ T (fun i a ↦ X a i)
  obtain ⟨Q, hQ⟩ := (exists_mvPolynomial_sympGram_iff m d F).mpr
    ⟨multilinearMap_symp_is_polynomial T, fun g X ↦ by
      change T (fun i a ↦ ((g : SpSq m) * X) a i) = T (fun i a ↦ X a i)
      rw [show (fun i a ↦ ((g : SpSq m) * X) a i) = (fun i ↦ (g : SpSq m) *ᵥ fun a ↦ X a i) by
        ext i a; simp [Matrix.mul_apply, mulVec, dotProduct]]; exact hinv g _⟩
  refine ⟨Q, fun v ↦ ?_⟩
  let ones : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
  let deg (β : Fin d × Fin d →₀ ℕ) : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i ↦ (∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i)))
  have hpoly : (MvPolynomial.monomial ones (T v) : MvPolynomial (Fin d) ℂ) =
      ∑ β ∈ Q.support, MvPolynomial.monomial (deg β) (Q.coeff β *
        ∏ p ∈ β.support, stdSymplecticBilinForm ℂ m (v p.1) (v p.2) ^ (β p)) := by
    apply MvPolynomial.funext; intro t
    let X : SpMat m d := Matrix.of fun a i ↦ (t i • v i) a
    have hL : MvPolynomial.eval t (MvPolynomial.monomial ones (T v)) = T (fun i ↦ t i • v i) := by
      rw [MultilinearMap.map_smul_univ, smul_eq_mul, MvPolynomial.eval_monomial, Finsupp.prod,
        Finset.prod_subset (Finset.subset_univ _) (fun i _ hi ↦ by simp [ones] at hi)]
      simp [ones, mul_comm]
    have hR : MvPolynomial.eval t (∑ β ∈ Q.support, MvPolynomial.monomial (deg β) (Q.coeff β *
          ∏ p ∈ β.support, stdSymplecticBilinForm ℂ m (v p.1) (v p.2) ^ (β p))) =
        MvPolynomial.eval (fun p : Fin d × Fin d ↦ (Xᵀ * J (Fin m) ℂ * X) p.1 p.2) Q := by
      conv_rhs => rw [MvPolynomial.as_sum Q]
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod, Finsupp.prod]
      have hsub : ∏ p ∈ β.support, (Xᵀ * J (Fin m) ℂ * X) p.1 p.2 ^ (β p) =
          (∏ p ∈ β.support, (t p.1 * t p.2) ^ (β p)) *
            ∏ p ∈ β.support, stdSymplecticBilinForm ℂ m (v p.1) (v p.2) ^ (β p) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [show (Xᵀ * J (Fin m) ℂ * X) p.1 p.2 =
            (t p.1 * t p.2) * stdSymplecticBilinForm ℂ m (v p.1) (v p.2) by
          rw [stdSymplecticBilinForm_apply]
          simp only [X, Matrix.mul_apply, transpose_apply, of_apply, Pi.smul_apply, smul_eq_mul,
            mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, mul_pow]
      have htpow : ∏ i ∈ (deg β).support, t i ^ (deg β i) =
          ∏ p ∈ β.support, (t p.1 * t p.2) ^ (β p) := by
        rw [Finset.prod_subset (Finset.subset_univ _)
            (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]),
          Finset.prod_congr rfl fun i _ ↦ show t i ^ (deg β i) =
            (∏ j : Fin d, t i ^ (β (i, j))) * (∏ j : Fin d, t i ^ (β (j, i))) by
            change t i ^ ((∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i))) = _
            rw [pow_add, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum],
          Finset.prod_mul_distrib, ← Fintype.prod_prod_type', Finset.prod_comm,
          ← Fintype.prod_prod_type', ← Finset.prod_mul_distrib,
          Finset.prod_congr rfl fun p _ ↦ (mul_pow _ _ _).symm,
          ← Finset.prod_subset (Finset.subset_univ _)
            (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, pow_zero])]
      rw [hsub, htpow]; ring
    rw [hL, hR]; exact hQ X
  have hcoeff := congrArg (fun q : MvPolynomial (Fin d) ℂ ↦ q.coeff ones) hpoly
  simp only [MvPolynomial.coeff_monomial, ↓reduceIte, MvPolynomial.coeff_sum] at hcoeff
  rw [hcoeff, Finset.sum_filter]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hiff : deg β = ones ↔
      ∀ i : Fin d, (∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i)) = 1 := by
    simp [deg, ones, funext_iff]
  by_cases h : deg β = ones <;> [simp [h, hiff.mp h]; simp [h, mt hiff.mpr h]]

/-- **Odd-degree vanishing (`Sp(2m, ℂ)`)**: every `Sp(2m, ℂ)`-invariant `d`-multilinear form on
`(Fin m ⊕ Fin m) → ℂ` with `Odd d` is identically zero. -/
theorem multilinearMap_eq_zero_of_odd_of_symplecticGroup_invariant {m d : ℕ} (hd : Odd d)
    (T : MultilinearMap (RingHom.id ℂ) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → ℂ) ℂ)
    (hinv : ∀ (g : Matrix.symplecticGroup (Fin m) ℂ) (v : Fin d → (Fin m ⊕ Fin m) → ℂ),
      T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) *ᵥ v i) = T v) :
    T = 0 := by
  classical
  obtain ⟨Q, hQ⟩ := multilinearMap_symp_eq_sum_deg_one T hinv
  ext v; rw [hQ v, zero_apply]; refine Finset.sum_eq_zero fun β hβ ↦ ?_
  have hsum : ∑ i : Fin d, ((∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i))) = d := by
    simp [(Finset.mem_filter.mp hβ).2]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j ↦ β (j, i)), ← two_mul,
    ← Fintype.sum_prod_type'] at hsum
  obtain ⟨k, hk⟩ := hd; omega

/-- **Odd-degree vanishing (`U(2m) ∩ Sp(2m, ℂ)`)**: every multilinear form on
`(Fin m ⊕ Fin m) → ℂ` of odd degree invariant under all unitary symplectic matrices
`g ∈ U(2m) ∩ Sp(2m, ℂ)` is identically zero. -/
theorem multilinearMap_eq_zero_of_odd_of_unitarySymplectic_invariant {m d : ℕ} (hd : Odd d)
    (T : MultilinearMap (RingHom.id ℂ) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → ℂ) ℂ)
    (hinv : ∀ (g : Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ),
      (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ * Matrix.J (Fin m) ℂ *
        (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) = Matrix.J (Fin m) ℂ →
      ∀ v : Fin d → (Fin m ⊕ Fin m) → ℂ,
        T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) *ᵥ v i) = T v) :
    T = 0 :=
  multilinearMap_eq_zero_of_odd_of_symplecticGroup_invariant hd T
    (multilinearMap_symplecticGroup_invariant_of_unitarySymplectic T hinv)

private lemma exists_perm_of_symp_deg_one {k : ℕ} {β : Fin (2 * k) × Fin (2 * k) →₀ ℕ}
    (hdeg : ∀ i : Fin (2 * k),
      (∑ j : Fin (2 * k), β (i, j)) + (∑ j : Fin (2 * k), β (j, i)) = 1) :
    ∃ σ : Equiv.Perm (Fin (2 * k)), ∀ (m : ℕ) (v : Fin (2 * k) → SpIdx m → ℂ),
      ∏ p ∈ β.support, stdSymplecticBilinForm ℂ m (v p.1) (v p.2) ^ (β p) =
        sympPairingMultilinear m k σ v := by
  classical
  have hval1 : ∀ p ∈ β.support, β p = 1 := fun ⟨a, b⟩ hp ↦ by
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have := Finset.single_le_sum (f := fun j ↦ β (a, j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    have := hdeg a; omega
  have hcard : β.support.card = k := by
    have h1 : ∑ i : Fin (2 * k),
        ((∑ j : Fin (2 * k), β (i, j)) + (∑ j : Fin (2 * k), β (j, i))) = 2 * k := by simp [hdeg]
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j ↦ β (j, i)), ← two_mul,
      ← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ β.support)
        (fun p _ hp ↦ Finsupp.notMem_support_iff.mp hp),
      Finset.sum_congr rfl hval1, Finset.sum_const, smul_eq_mul, mul_one] at h1; omega
  let e : Fin k ≃ β.support := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let split : Fin k × Fin 2 ≃ Fin (2 * k) :=
    { toFun := fun ⟨r, b⟩ ↦ ⟨2 * r.1 + b.1, by omega⟩
      invFun := fun t ↦ (⟨t.1 / 2, by omega⟩, ⟨t.1 % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨r, b⟩ ↦ Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
      right_inv := fun t ↦ Fin.ext (by simp; omega) }
  let g : β.support × Fin 2 → Fin (2 * k) := fun ⟨p, b⟩ ↦ if b = 0 then p.1.1 else p.1.2
  have hg_surj : Function.Surjective g := fun i ↦ by
    have hcnt : (Finset.univ.filter fun x : β.support × Fin 2 ↦ g x = i).card = 1 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, g, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        Finset.sum_add_distrib]
      rw [Finset.sum_coe_sort β.support (fun p ↦ if p.1 = i then 1 else 0),
        Finset.sum_coe_sort β.support (fun p ↦ if p.2 = i then 1 else 0)]
      have hL : ∑ p ∈ β.support, (if p.1 = i then 1 else 0) = ∑ j : Fin (2 * k), β (i, j) := by
        rw [Finset.sum_congr rfl fun p hp ↦ show (if p.1 = i then 1 else 0) =
            if p.1 = i then β p else 0 by rw [hval1 p hp],
          Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
            simp [Finsupp.notMem_support_iff.mp hp], Fintype.sum_prod_type, Finset.sum_comm]; simp
      have hR : ∑ p ∈ β.support, (if p.2 = i then 1 else 0) = ∑ j : Fin (2 * k), β (j, i) := by
        rw [Finset.sum_congr rfl fun p hp ↦ show (if p.2 = i then 1 else 0) =
            if p.2 = i then β p else 0 by rw [hval1 p hp],
          Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
            simp [Finsupp.notMem_support_iff.mp hp], Fintype.sum_prod_type_right,
          Finset.sum_comm]; simp
      rw [hL, hR, hdeg i]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcnt]; omega)
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  let eg : β.support × Fin 2 ≃ Fin (2 * k) := Equiv.ofBijective g
    ((Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨hg_surj, by rw [Fintype.card_prod, Fintype.card_coe, hcard]; simp; ring⟩)
  let σ : Equiv.Perm (Fin (2 * k)) := split.symm.trans ((e.prodCongr (Equiv.refl (Fin 2))).trans eg)
  refine ⟨σ, fun m v ↦ ?_⟩
  rw [sympPairingMultilinear_apply, ← Finset.prod_coe_sort β.support,
    Finset.prod_congr rfl fun p _ ↦
      show stdSymplecticBilinForm ℂ m (v p.1.1) (v p.1.2) ^ (β p.1) =
        stdSymplecticBilinForm ℂ m (v p.1.1) (v p.1.2) by rw [hval1 p.1 p.2, pow_one],
    ← Fintype.prod_equiv e (fun r ↦ stdSymplecticBilinForm ℂ m (v (e r).1.1) (v (e r).1.2))
      (fun p : β.support ↦ stdSymplecticBilinForm ℂ m (v p.1.1) (v p.1.2)) (fun _ ↦ rfl)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [show σ ⟨2 * r.1, by omega⟩ = (e r).1.1 by
      rw [← show split (r, 0) = ⟨2 * r.1, by omega⟩ from Fin.ext (by simp [split])]
      simp [σ, eg, g],
    show σ ⟨2 * r.1 + 1, by omega⟩ = (e r).1.2 by
      rw [← show split (r, 1) = ⟨2 * r.1 + 1, by omega⟩ from Fin.ext (by simp [split])]
      simp [σ, eg, g]]

/-- **Multilinear pairing theorem for `Sp(2m, ℂ)`**: a `(2 * k)`-multilinear form on
`(Fin m ⊕ Fin m) → ℂ` lies in the `ℂ`-linear span of the complete-pairing functionals
`Matrix.sympPairingMultilinear m k σ` if and only if it is invariant under the diagonal action of
`Matrix.symplecticGroup (Fin m) ℂ`. -/
theorem multilinearMap_mem_span_sympPairingMultilinear_iff (m k : ℕ)
    (T : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (2 * k) ↦ (Fin m ⊕ Fin m) → ℂ) ℂ) :
    T ∈ Submodule.span ℂ (Set.range (sympPairingMultilinear m k)) ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) ℂ) (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℂ),
        T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) *ᵥ v i) = T v := by
  classical
  refine ⟨fun hT g v ↦ Submodule.span_induction
      (fun _ ⟨σ, h⟩ ↦ h ▸ sympPairingMultilinear_symplecticGroup_invariant m k σ g v) (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hT, fun hinv ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := multilinearMap_symp_eq_sum_deg_one T hinv
  let S := Q.support.filter fun β ↦
    ∀ i : Fin (2 * k), (∑ j : Fin (2 * k), β (i, j)) + (∑ j : Fin (2 * k), β (j, i)) = 1
  choose σ hσ using fun β : S ↦ exists_perm_of_symp_deg_one (Finset.mem_filter.mp β.2).2
  rw [show T = ∑ β : S, Q.coeff β.1 • sympPairingMultilinear m k (σ β) by
    ext v; rw [hQ v, sum_apply, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [smul_apply, smul_eq_mul, hσ β m v]]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ β, rfl⟩)

/-- **Multilinear pairing theorem for `U(2m) ∩ Sp(2m, ℂ)`**: a `(2 * k)`-multilinear form on
`(Fin m ⊕ Fin m) → ℂ` lies in the `ℂ`-linear span of `Matrix.sympPairingMultilinear m k σ` if and
only if it is invariant under the diagonal action of all unitary symplectic matrices
`g ∈ U(2m) ∩ Sp(2m, ℂ)`. -/
theorem multilinearMap_mem_span_sympPairingMultilinear_iff_unitarySymplectic (m k : ℕ)
    (T : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (2 * k) ↦ (Fin m ⊕ Fin m) → ℂ) ℂ) :
    T ∈ Submodule.span ℂ (Set.range (sympPairingMultilinear m k)) ↔
      ∀ (g : Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ),
        (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ * Matrix.J (Fin m) ℂ *
          (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) = Matrix.J (Fin m) ℂ →
        ∀ v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℂ,
          T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) *ᵥ v i) = T v := by
  rw [multilinearMap_mem_span_sympPairingMultilinear_iff]
  exact ⟨fun hinv g hg v ↦ hinv ⟨(g : SpSq m), SymplecticGroup.mem_iff'.mpr hg⟩ v,
    multilinearMap_symplecticGroup_invariant_of_unitarySymplectic T⟩

private lemma sympPairingMultilinear_mul_mem_hyperoctahedral {m k : ℕ}
    (σ : Equiv.Perm (Fin (2 * k))) {ζ : Equiv.Perm (Fin (2 * k))}
    (hζ : ζ ∈ hyperoctahedralPairSubgroup k) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      sympPairingMultilinear m k (σ * ζ) = s • sympPairingMultilinear m k σ := by
  have hcomm := (mem_hyperoctahedralPairSubgroup_iff.mp hζ).eq
  have hmod : ∀ r : Fin k, ζ ⟨2 * r.1 + 1, by omega⟩ =
      basePairing k (ζ ⟨2 * r.1, by omega⟩) := fun r ↦ by
    simpa [Equiv.Perm.mul_apply, basePairing_two_mul] using
      (Equiv.Perm.congr_fun hcomm ⟨2 * r.1, by omega⟩).symm
  let f : Fin k → Fin k := fun r ↦ ⟨(ζ ⟨2 * r.1, by omega⟩).1 / 2, by omega⟩
  have hf_inj : Function.Injective f := fun r₁ r₂ hr ↦ by
    have h1 := congrArg Fin.val hr; dsimp [f] at h1
    by_cases hm : (ζ ⟨2 * r₁.1, by omega⟩).1 % 2 = (ζ ⟨2 * r₂.1, by omega⟩).1 % 2
    · have := congrArg Fin.val (ζ.injective (Fin.ext (by omega) :
        ζ ⟨2 * r₁.1, by omega⟩ = ζ ⟨2 * r₂.1, by omega⟩)); dsimp at this; exact Fin.ext (by omega)
    · exfalso; let p := ζ ⟨2 * r₂.1, by omega⟩
      have hpair : ζ ⟨2 * r₁.1, by omega⟩ = ζ ⟨2 * r₂.1 + 1, by omega⟩ := by
        rw [hmod r₂]; rcases (by omega : p.1 % 2 = 0 ∨ p.1 % 2 = 1) with h2' | h2'
        · have hb := basePairing_two_mul k ⟨p.1 / 2, by omega⟩
          rw [show (⟨2 * (p.1 / 2), by omega⟩ : Fin (2 * k)) = p from
            Fin.ext (by simp [p]; omega)] at hb; rw [hb]; ext; simp [p] at h1 hm h2' ⊢; omega
        · have hb := basePairing_two_mul_add_one k ⟨p.1 / 2, by omega⟩
          rw [show (⟨2 * (p.1 / 2) + 1, by omega⟩ : Fin (2 * k)) = p from
            Fin.ext (by simp [p]; omega)] at hb; rw [hb]; ext; simp [p] at h1 hm h2' ⊢; omega
      have := congrArg Fin.val (ζ.injective hpair); dsimp at this; omega
  let fPerm : Equiv.Perm (Fin k) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  let s₀ : Fin k → ℂ := fun r ↦ if (ζ ⟨2 * r.1, by omega⟩).1 % 2 = 0 then 1 else -1
  refine ⟨∏ r : Fin k, s₀ r, Finset.prod_induction s₀ (fun x ↦ x = 1 ∨ x = -1)
    (fun {a b} ha hb ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp)
    (Or.inl rfl) (fun r _ ↦ by dsimp [s₀]; split_ifs <;> simp), ?_⟩
  ext v; simp only [sympPairingMultilinear_apply, smul_apply, smul_eq_mul, Equiv.Perm.mul_apply]
  have hfac : ∀ r : Fin k, stdSymplecticBilinForm ℂ m
      (v (σ (ζ ⟨2 * r.1, by omega⟩))) (v (σ (ζ ⟨2 * r.1 + 1, by omega⟩))) =
      s₀ r * stdSymplecticBilinForm ℂ m
        (v (σ ⟨2 * (fPerm r).1, by omega⟩)) (v (σ ⟨2 * (fPerm r).1 + 1, by omega⟩)) := fun r ↦ by
    let p := ζ ⟨2 * r.1, by omega⟩; have hfval : (fPerm r).1 = p.1 / 2 := rfl
    by_cases hp : p.1 % 2 = 0
    · have hp0 : p = ⟨2 * (fPerm r).1, by omega⟩ := Fin.ext (by simp [hfval]; omega)
      have hp1 : ζ ⟨2 * r.1 + 1, by omega⟩ = ⟨2 * (fPerm r).1 + 1, by omega⟩ := by
        rw [hmod r]; simpa [← hp0] using basePairing_two_mul k (fPerm r)
      simp [s₀, show ζ ⟨2 * r.1, by omega⟩ = ⟨2 * (fPerm r).1, by omega⟩ from hp0, hp1]
    · have hp1 : p = ⟨2 * (fPerm r).1 + 1, by omega⟩ := Fin.ext (by simp [hfval]; omega)
      have hp0 : ζ ⟨2 * r.1 + 1, by omega⟩ = ⟨2 * (fPerm r).1, by omega⟩ := by
        rw [hmod r]; simpa [← hp1] using basePairing_two_mul_add_one k (fPerm r)
      simp only [s₀, show (ζ ⟨2 * r.1, by omega⟩).1 % 2 ≠ 0 from hp, ↓reduceIte]
      rw [show ζ ⟨2 * r.1, by omega⟩ = ⟨2 * (fPerm r).1 + 1, by omega⟩ from hp1, hp0, neg_one_mul,
        neg_eq_iff_eq_neg.mpr ((isAlt_stdSymplecticBilinForm ℂ m).neg_eq _ _).symm]
  simp_rw [hfac, Finset.prod_mul_distrib]; congr 1
  exact Fintype.prod_equiv fPerm _ _ (fun _ ↦ rfl)

/-- **Canonical-pairing span equality**: restricting `Matrix.sympPairingMultilinear m k` to the
set of canonical pairings `Weingarten.CanonicalPairing k` yields the exact same `ℂ`-linear span as
taking all permutations `Equiv.Perm (Fin (2 * k))`. -/
theorem span_range_sympPairingMultilinear_canonicalPairing_eq (m k : ℕ) :
    Submodule.span ℂ
        (Set.range fun σ : Weingarten.CanonicalPairing k ↦ sympPairingMultilinear m k σ.1) =
      Submodule.span ℂ (Set.range (sympPairingMultilinear m k)) := by
  refine le_antisymm
    (Submodule.span_mono (Set.range_subset_iff.mpr fun σ ↦ ⟨σ.1, rfl⟩))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨π, rfl⟩
  let σ₀ := canonicalPairingOfPerm π
  obtain ⟨s, _, hs⟩ := sympPairingMultilinear_mul_mem_hyperoctahedral (m := m) σ₀.1
    (canonicalPairingOfPerm_spec π)
  rw [show σ₀.1 * (σ₀.1⁻¹ * π) = π by simp] at hs
  rw [hs]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ₀, rfl⟩)

end MultilinearPairing

/-! ### 5. Base Specialization and Sharpness Witness -/

section BaseAndSharpness

/-- For `m = 1` and `d = 2` (`Sp(2, ℂ) = SL(2, ℂ)`), the symplectic Gram polynomial
`sympGramPoly 1 2 1 0` evaluates to the `2 × 2` matrix determinant. -/
theorem eval_sympGramPoly_one_two_eq_det (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℂ) :
    MvPolynomial.eval (fun p : (Fin 1 ⊕ Fin 1) × Fin 2 ↦ X p.1 p.2) (sympGramPoly 1 2 1 0) =
      (X.submatrix finSumFinEquiv.symm id).det := by
  rw [eval_sympGramPoly, det_fin_two]
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, J, Fintype.sum_sum_type,
    Fin.sum_univ_one, Fin.isValue, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, mul_zero,
    zero_add, add_zero, mul_neg, mul_one]
  rw [show (finSumFinEquiv.symm : Fin (1 + 1) → Fin 1 ⊕ Fin 1) 0 = Sum.inl 0 by decide,
    show (finSumFinEquiv.symm : Fin (1 + 1) → Fin 1 ⊕ Fin 1) 1 = Sum.inr 0 by decide]; ring

/-- With a single column (`d = 1`), the skew-symmetric Gram matrix `Xᵀ * Matrix.J (Fin m) ℂ * X`
vanishes identically, so `Matrix.sympGramSubalgebra m 1 = ⊥`. -/
theorem sympGramSubalgebra_one_right (m : ℕ) : sympGramSubalgebra m 1 = ⊥ := by
  rw [eq_bot_iff, sympGramSubalgebra_def]; refine Algebra.adjoin_le ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩; fin_cases i; fin_cases j
  change sympGramPoly m 1 0 0 ∈ (⊥ : Subalgebra ℂ _)
  rw [show sympGramPoly m 1 0 0 = 0 from by
    rw [sympGramPoly_def]; exact Finset.sum_eq_zero fun r _ ↦ by
      rw [mul_comm (MvPolynomial.X (Sum.inr r, (0 : Fin 1))), sub_self]]
  exact Subalgebra.zero_mem _

/-- **Hypothesis sharpness (maximal torus vs `U(2) ∩ Sp(2, ℂ)`)**: on `2 × 1` complex matrices,
the polynomial `X ↦ X (Sum.inl 0) 0 * X (Sum.inr 0) 0` is invariant under the maximal torus
`{diag(z, star z) | z * star z = 1}` of `U(2) ∩ Sp(2, ℂ)`, yet is neither invariant under all of
`U(2) ∩ Sp(2, ℂ)` nor representable as a polynomial in `Xᵀ * Matrix.J (Fin 1) ℂ * X`. -/
theorem exists_torus_invariant_not_sympGram_polynomial :
    ∃ F : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℂ → ℂ,
      (∃ P : MvPolynomial ((Fin 1 ⊕ Fin 1) × Fin 1) ℂ,
        ∀ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℂ,
          F X = MvPolynomial.eval (fun p : (Fin 1 ⊕ Fin 1) × Fin 1 ↦ X p.1 p.2) P) ∧
      (∀ (z : ℂ), z * star z = 1 →
        ∀ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℂ,
          F (Matrix.fromBlocks (Matrix.diagonal fun _ ↦ z) 0 0
              (Matrix.diagonal fun _ ↦ star z) * X) = F X) ∧
      ¬ (∀ (g : Matrix.unitaryGroup (Fin 1 ⊕ Fin 1) ℂ),
        (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)ᵀ * Matrix.J (Fin 1) ℂ *
          (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) = Matrix.J (Fin 1) ℂ →
        ∀ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℂ,
          F ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) * X) = F X) ∧
      ¬ (∃ Q : MvPolynomial (Fin 1 × Fin 1) ℂ,
        ∀ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℂ,
          F X = MvPolynomial.eval
            (fun p : Fin 1 × Fin 1 ↦ (Xᵀ * Matrix.J (Fin 1) ℂ * X) p.1 p.2) Q) := by
  refine ⟨fun X ↦ X (Sum.inl 0) 0 * X (Sum.inr 0) 0,
    ⟨MvPolynomial.X (Sum.inl 0, 0) * MvPolynomial.X (Sum.inr 0, 0), fun X ↦ by simp⟩,
    fun z hz X ↦ ?_, fun hinv ↦ ?_, ?_⟩
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, diagonal_apply_eq,
      Matrix.zero_apply, zero_mul, add_zero, zero_add]
    calc (z * X (Sum.inl 0) 0) * (star z * X (Sum.inr 0) 0)
        = (z * star z) * (X (Sum.inl 0) 0 * X (Sum.inr 0) 0) := by ring
      _ = X (Sum.inl 0) 0 * X (Sum.inr 0) 0 := by rw [hz, one_mul]
  · have hJ_unit : J (Fin 1) ℂ ∈ unitaryGroup (Fin 1 ⊕ Fin 1) ℂ := by
      rw [mem_unitaryGroup_iff]
      have hJs : (J (Fin 1) ℂ)ᴴ = -J (Fin 1) ℂ := by
        ext a b
        have htr := congrArg (fun M : SpSq 1 ↦ M a b) (J_transpose (Fin 1) ℂ)
        have hmap := congrArg (fun M : SpSq 1 ↦ M b a) (map_J (Fin 1) (starRingEnd ℂ))
        simp only [Matrix.map_apply] at hmap; rw [transpose_apply] at htr
        rw [conjTranspose_apply, Complex.star_def, hmap, htr, Matrix.neg_apply]
      rw [show star (J (Fin 1) ℂ) = (J (Fin 1) ℂ)ᴴ from rfl, hJs, mul_neg, J_squared, neg_neg]
    have h := hinv ⟨J (Fin 1) ℂ, hJ_unit⟩
      (by rw [J_transpose, neg_mul, J_squared, neg_neg, Matrix.one_mul]) (of fun _ _ ↦ 1)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, J, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.neg_apply, Matrix.one_apply, of_apply, zero_mul, one_mul, neg_mul, zero_add,
      add_zero] at h
    norm_num at h
  · rintro ⟨Q, hQ⟩
    let X₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℂ := of fun _ _ ↦ 1
    let X₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℂ := of fun _ _ ↦ 0
    have hG : ∀ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℂ, Xᵀ * J (Fin 1) ℂ * X = 0 := fun X ↦ by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, transpose_apply, J, Fintype.sum_sum_type, Fin.sum_univ_one,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, mul_zero, zero_add,
        add_zero, mul_neg, mul_one]; ring
    have h0 := hQ X₀; have h1 := hQ X₁; rw [hG X₀] at h0; rw [hG X₁] at h1
    simpa [X₀, X₁] using h0.trans h1.symm

end BaseAndSharpness

end Matrix
