module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Unit-Sphere Supremum Norm and Bombieri–Fubini–Study Distortion on Homogeneous Polynomials

This module develops the quantitative $L^\infty$–$L^2$ norm comparison (the Gromov–Bernstein–Markov
polynomial distortion bound of Gillet–Soulé and Zhang) on the complex vector space
$H^0(\mathbb{P}^d, \mathcal{O}(k))$ of degree-$k$ homogeneous polynomials in $d + 1$ variables.

## Main declarations

* `ComplexUnitSphere`, `sphereSupNorm`, `polyBombieriNorm`, `polyFSNorm`, `choose_add_pos`,
  `prod_factorial_mul_multinomial_eq`, `prod_factorial_div_factorial_eq_inv_multinomial`,
  `sum_multinomial_finsuppAntidiag_eq_pow`, `eval_eq_sum_finsuppAntidiag`, `isHomogeneous_X_pow`.
* `sphereSupNorm_le_polyBombieriNorm`, `sphereSupNorm_le_sqrt_choose_mul_polyFSNorm`.
* `pow_mul_factorial_le_pow_self_mul_factorial`, `polyModeRadius`,
  `one_le_choose_mul_multinomial_mul_prod_div_pow`.
* `polycircleGridPoint`, `fourier_avg_eval_polycircleGridPoint_eq`,
  `polyBombieriNorm_le_choose_mul_sphereSupNorm`, `polyFSNorm_le_sqrt_choose_mul_sphereSupNorm`.
* `sphereSupNorm_X_pow`, `polyBombieriNorm_X_pow`, `diagonalLinearFormPow`,
  `rpow_neg_half_factorial_le_polyFSNorm_map_intCast`,
  `rpow_neg_half_dim_pow_le_sphereSupNorm_map_intCast`,
  `two_rpow_neg_div_choose_le_sphereSupNorm_intCast`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.AmpleAsymptotics

/-! ### Complex Unit Sphere $S^{2d+1}$ and Supremum Seminorm on Polynomials -/

/-- The Euclidean complex unit sphere
$S^{2d+1} = \{z \in \mathbb{C}^{d+1} \mid \sum_{i=0}^d \lVert z_i \rVert^2 = 1\}$. -/
def ComplexUnitSphere (d : ℕ) : Set (Fin (d + 1) → ℂ) :=
  {z | ∑ i : Fin (d + 1), ‖z i‖ ^ 2 = 1}

/-- Definitional unfolding of `ComplexUnitSphere`. -/
theorem ComplexUnitSphere_def (d : ℕ) :
    ComplexUnitSphere d = {z | ∑ i : Fin (d + 1), ‖z i‖ ^ 2 = 1} := rfl

/-- Membership in `ComplexUnitSphere d` is characterized by unit Euclidean squared norm. -/
@[scoped simp]
theorem mem_ComplexUnitSphere {d : ℕ} {z : Fin (d + 1) → ℂ} :
    z ∈ ComplexUnitSphere d ↔ ∑ i : Fin (d + 1), ‖z i‖ ^ 2 = 1 := Iff.rfl

/-- Any coordinate vector `Pi.single j w` with `‖w‖ = 1` lies on `ComplexUnitSphere d`. -/
theorem pi_single_mem_ComplexUnitSphere (d : ℕ) (j : Fin (d + 1)) {w : ℂ} (hw : ‖w‖ = 1) :
    Pi.single j w ∈ ComplexUnitSphere d := by
  rw [mem_ComplexUnitSphere, Finset.sum_eq_single j]
  · simp [hw]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Every standard basis vector `Pi.single j 1` lies on `ComplexUnitSphere d`. -/
theorem pi_single_one_mem_ComplexUnitSphere (d : ℕ) (j : Fin (d + 1)) :
    Pi.single j (1 : ℂ) ∈ ComplexUnitSphere d :=
  pi_single_mem_ComplexUnitSphere d j norm_one

/-- The zeroth standard basis vector `Pi.single 0 1` lies on `ComplexUnitSphere d`. -/
theorem pi_single_zero_one_mem_ComplexUnitSphere (d : ℕ) :
    Pi.single 0 (1 : ℂ) ∈ ComplexUnitSphere d :=
  pi_single_one_mem_ComplexUnitSphere d 0

/-- The complex unit sphere `ComplexUnitSphere d` is nonempty for every `d : ℕ`. -/
theorem complexUnitSphere_nonempty (d : ℕ) : (ComplexUnitSphere d).Nonempty :=
  ⟨Pi.single 0 (1 : ℂ), pi_single_zero_one_mem_ComplexUnitSphere d⟩

/-- Every coordinate of a point on `ComplexUnitSphere d` has complex modulus at most `1`. -/
theorem norm_apply_le_one_of_mem_ComplexUnitSphere {d : ℕ} {z : Fin (d + 1) → ℂ}
    (hz : z ∈ ComplexUnitSphere d) (i : Fin (d + 1)) : ‖z i‖ ≤ 1 := by
  have hsq : ‖z i‖ ^ 2 ≤ 1 := by
    rw [← hz]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (z i)]

/-- On `ComplexUnitSphere d`, any finite monomial product of coordinate norms is at most `1`. -/
theorem prod_norm_pow_le_one_of_mem_ComplexUnitSphere {d : ℕ} {z : Fin (d + 1) → ℂ}
    (hz : z ∈ ComplexUnitSphere d) (s : Finset (Fin (d + 1))) (α : Fin (d + 1) → ℕ) :
    ∏ i ∈ s, ‖z i‖ ^ α i ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (norm_nonneg (z i)) (α i)) fun i _ ↦
    pow_le_one₀ (norm_nonneg (z i)) (norm_apply_le_one_of_mem_ComplexUnitSphere hz i)

/-- At any point of `ComplexUnitSphere d`, `‖MvPolynomial.eval z P‖` is bounded above by the
$\ell^1$ sum of the moduli of all coefficients of `P`. -/
theorem norm_eval_le_sum_norm_coeff_of_mem_ComplexUnitSphere {d : ℕ}
    (P : MvPolynomial (Fin (d + 1)) ℂ) {z : Fin (d + 1) → ℂ} (hz : z ∈ ComplexUnitSphere d) :
    ‖MvPolynomial.eval z P‖ ≤ ∑ α ∈ P.support, ‖P.coeff α‖ := by
  rw [MvPolynomial.eval_eq]
  refine (norm_sum_le P.support _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [norm_mul, norm_prod]
  have hprod : ∏ i ∈ α.support, ‖z i ^ α i‖ ≤ 1 := by
    simpa only [norm_pow] using prod_norm_pow_le_one_of_mem_ComplexUnitSphere hz α.support α
  exact mul_le_of_le_one_right (norm_nonneg (P.coeff α)) hprod

/-- The image of `ComplexUnitSphere d` under `z ↦ ‖MvPolynomial.eval z P‖` is bounded above. -/
theorem bddAbove_image_norm_eval_ComplexUnitSphere (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    BddAbove ((fun z ↦ ‖MvPolynomial.eval z P‖) '' ComplexUnitSphere d) := by
  refine ⟨∑ α ∈ P.support, ‖P.coeff α‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact norm_eval_le_sum_norm_coeff_of_mem_ComplexUnitSphere P hz

/-- The supremum norm $\lVert P \rVert_{\mathrm{sup}, S^{2d+1}} =
\sup_{z \in S^{2d+1}} \lVert P(z) \rVert$ of a multivariate polynomial on `ComplexUnitSphere d`. -/
noncomputable def sphereSupNorm (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) : ℝ :=
  sSup ((fun z ↦ ‖MvPolynomial.eval z P‖) '' ComplexUnitSphere d)

/-- Definitional unfolding of `sphereSupNorm`. -/
theorem sphereSupNorm_def (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    sphereSupNorm d P = sSup ((fun z ↦ ‖MvPolynomial.eval z P‖) '' ComplexUnitSphere d) := rfl

/-- Pointwise evaluation bound on `ComplexUnitSphere d`: for every `z ∈ ComplexUnitSphere d`,
`‖MvPolynomial.eval z P‖ ≤ sphereSupNorm d P`. -/
theorem norm_eval_le_sphereSupNorm {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℂ)
    {z : Fin (d + 1) → ℂ} (hz : z ∈ ComplexUnitSphere d) :
    ‖MvPolynomial.eval z P‖ ≤ sphereSupNorm d P :=
  le_csSup (bddAbove_image_norm_eval_ComplexUnitSphere d P) (Set.mem_image_of_mem _ hz)

/-- The unit-sphere supremum norm `sphereSupNorm d P` is nonnegative. -/
theorem sphereSupNorm_nonneg (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    0 ≤ sphereSupNorm d P :=
  (norm_nonneg _).trans (norm_eval_le_sphereSupNorm P (pi_single_zero_one_mem_ComplexUnitSphere d))

/-- Least-upper-bound characterization of `sphereSupNorm d P ≤ B`. -/
theorem sphereSupNorm_le_iff {d : ℕ} {P : MvPolynomial (Fin (d + 1)) ℂ} {B : ℝ} :
    sphereSupNorm d P ≤ B ↔ ∀ z ∈ ComplexUnitSphere d, ‖MvPolynomial.eval z P‖ ≤ B := by
  refine ⟨fun hB z hz ↦ (norm_eval_le_sphereSupNorm P hz).trans hB, fun hB ↦ ?_⟩
  refine csSup_le ((complexUnitSphere_nonempty d).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hB z hz

/-- Coefficient $\ell^1$ upper bound `sphereSupNorm d P ≤ ∑ α ∈ P.support, ‖P.coeff α‖`. -/
theorem sphereSupNorm_le_sum_norm_coeff (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    sphereSupNorm d P ≤ ∑ α ∈ P.support, ‖P.coeff α‖ :=
  sphereSupNorm_le_iff.mpr fun _ hz ↦ norm_eval_le_sum_norm_coeff_of_mem_ComplexUnitSphere P hz

/-- The unit-sphere supremum norm of a constant polynomial `C c` is `‖c‖`. -/
@[scoped simp]
theorem sphereSupNorm_C (d : ℕ) (c : ℂ) : sphereSupNorm d (MvPolynomial.C c) = ‖c‖ := by
  refine le_antisymm (sphereSupNorm_le_iff.mpr fun z _ ↦ by simp) ?_
  simpa using norm_eval_le_sphereSupNorm (MvPolynomial.C c)
    (pi_single_zero_one_mem_ComplexUnitSphere d)

/-- The unit-sphere supremum norm of the zero polynomial vanishes. -/
@[scoped simp]
theorem sphereSupNorm_zero (d : ℕ) : sphereSupNorm d 0 = 0 := by simpa using sphereSupNorm_C d 0

/-- The unit-sphere supremum norm of `1` equals `1`. -/
@[scoped simp]
theorem sphereSupNorm_one (d : ℕ) : sphereSupNorm d 1 = 1 := by simpa using sphereSupNorm_C d 1

/-- Negation invariance of `sphereSupNorm`. -/
@[scoped simp]
theorem sphereSupNorm_neg (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    sphereSupNorm d (-P) = sphereSupNorm d P := by
  have himg : ((fun z ↦ ‖MvPolynomial.eval z (-P)‖) '' ComplexUnitSphere d) =
      ((fun z ↦ ‖MvPolynomial.eval z P‖) '' ComplexUnitSphere d) := by
    ext r
    simp [map_neg, norm_neg]
  rw [sphereSupNorm_def, sphereSupNorm_def, himg]

/-- Complex scalar homogeneity of `sphereSupNorm`. -/
theorem sphereSupNorm_smul (d : ℕ) (c : ℂ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    sphereSupNorm d (c • P) = ‖c‖ * sphereSupNorm d P := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    apply le_antisymm
    · refine sphereSupNorm_le_iff.mpr fun z hz ↦ ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_eval_le_sphereSupNorm P hz) (norm_nonneg c)
    · rw [← le_div_iff₀' hcpos]
      refine sphereSupNorm_le_iff.mpr fun z hz ↦ ?_
      rw [le_div_iff₀' hcpos]
      have heval : ‖c‖ * ‖MvPolynomial.eval z P‖ = ‖MvPolynomial.eval z (c • P)‖ := by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, norm_mul]
      rw [heval]
      exact norm_eval_le_sphereSupNorm (c • P) hz

/-- Triangle inequality for `sphereSupNorm`. -/
theorem sphereSupNorm_add_le (d : ℕ) (P Q : MvPolynomial (Fin (d + 1)) ℂ) :
    sphereSupNorm d (P + Q) ≤ sphereSupNorm d P + sphereSupNorm d Q :=
  sphereSupNorm_le_iff.mpr fun z hz ↦ by
    rw [map_add]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_eval_le_sphereSupNorm P hz) (norm_eval_le_sphereSupNorm Q hz))

/-- Submultiplicativity of `sphereSupNorm` on polynomial products. -/
theorem sphereSupNorm_mul_le (d : ℕ) (P Q : MvPolynomial (Fin (d + 1)) ℂ) :
    sphereSupNorm d (P * Q) ≤ sphereSupNorm d P * sphereSupNorm d Q :=
  sphereSupNorm_le_iff.mpr fun z hz ↦ by
    rw [map_mul, norm_mul]
    exact mul_le_mul (norm_eval_le_sphereSupNorm P hz) (norm_eval_le_sphereSupNorm Q hz)
      (norm_nonneg _) (sphereSupNorm_nonneg d P)

/-! ### Multinomial Simplex Identities and Bombieri / Fubini–Study $L^2$ Norms -/

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) k), ← pow_right_comm, Real.sq_sqrt hx]

/-- The cardinality of the degree-$k$ exponent simplex on `Fin (d + 1)` equals `(k + d).choose d`,
the complex dimension of $H^0(\mathbb{P}^d, \mathcal{O}(k))$. -/
theorem card_finsuppAntidiag_fin_eq_choose (d k : ℕ) :
    ((Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k).card = (k + d).choose d := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
  have hsum : d + 1 + k - 1 = k + d := by omega
  rw [hsum]
  conv_rhs => rw [← Nat.choose_symm (Nat.le_add_left d k), Nat.add_sub_cancel_right]

/-- The binomial dimension `(k + d).choose d` is strictly positive for all `d k : ℕ`. -/
theorem choose_add_pos (d k : ℕ) : 0 < (k + d).choose d :=
  Nat.choose_pos (Nat.le_add_left d k)

/-- For `α ∈ Finset.univ.finsuppAntidiag k`, the coordinate sum `∑ i, α i` equals `k`. -/
theorem sum_apply_eq_of_mem_finsuppAntidiag {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    ∑ i : Fin (d + 1), α i = k :=
  (Finset.mem_finsuppAntidiag.mp hα).1

/-- Every coordinate of `α ∈ Finset.univ.finsuppAntidiag k` satisfies `α i ≤ k`. -/
private theorem apply_le_of_mem_finsuppAntidiag_aux {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) (i : Fin (d + 1)) :
    α i ≤ k := by
  rw [← sum_apply_eq_of_mem_finsuppAntidiag hα]
  exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)

/-- Every degree-$k$ monomial in the support of a degree-$k$ homogeneous polynomial lies in
`Finset.univ.finsuppAntidiag k`. -/
theorem mem_finsuppAntidiag_of_isHomogeneous {d k : ℕ} {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin (d + 1)) R} (hP : P.IsHomogeneous k) {α : Fin (d + 1) →₀ ℕ}
    (hα : P.coeff α ≠ 0) :
    α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k := by
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, Finset.subset_univ _⟩
  have hdeg : (α.weight 1 : ℕ) = k := hP hα
  have hw : (α.weight 1 : ℕ) = ∑ i : Fin (d + 1), α i := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp
    · intro _
      simp
  exact hw.symm.trans hdeg

/-- For `α ∈ Finset.univ.finsuppAntidiag k`, `(∏ i, (α i)!) * Nat.multinomial univ α = k!`. -/
theorem prod_factorial_mul_multinomial_eq {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    (∏ i : Fin (d + 1), (α i).factorial) * Nat.multinomial Finset.univ α = k.factorial := by
  rw [Nat.multinomial_spec, sum_apply_eq_of_mem_finsuppAntidiag hα]

/-- Real identity `k! / ∏ i, (α i)! = Nat.multinomial univ α` on `finsuppAntidiag k`. -/
theorem factorial_div_prod_factorial_eq_multinomial {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    (k.factorial : ℝ) / (∏ i : Fin (d + 1), ((α i).factorial : ℝ)) =
      (Nat.multinomial Finset.univ α : ℝ) := by
  have hprod_pos : (0 : ℝ) < ∏ i : Fin (d + 1), ((α i).factorial : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (α i))
  rw [div_eq_iff hprod_pos.ne', mul_comm]
  exact_mod_cast (prod_factorial_mul_multinomial_eq hα).symm

/-- Real identity `(∏ i, (α i)!) / k! = (Nat.multinomial univ α)⁻¹` on `finsuppAntidiag k`. -/
theorem prod_factorial_div_factorial_eq_inv_multinomial {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    (∏ i : Fin (d + 1), ((α i).factorial : ℝ)) / (k.factorial : ℝ) =
      ((Nat.multinomial Finset.univ α : ℝ))⁻¹ := by
  rw [← factorial_div_prod_factorial_eq_multinomial hα, inv_div]

/-- Multinomial expansion indexed over `Finset.univ.finsuppAntidiag k` in any commutative
semiring. -/
theorem sum_multinomial_prod_pow_finsuppAntidiag {R : Type*} [CommSemiring R] (d k : ℕ)
    (f : Fin (d + 1) → R) :
    ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
      (Nat.multinomial Finset.univ α : R) * ∏ i : Fin (d + 1), f i ^ α i =
      (∑ i : Fin (d + 1), f i) ^ k := by
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ f k]
  refine Finset.sum_bij (fun (α : Fin (d + 1) →₀ ℕ) _ ↦ (α : Fin (d + 1) → ℕ)) ?_ ?_ ?_ ?_
  · intro α hα
    exact Finset.mem_piAntidiag.mpr
      ⟨sum_apply_eq_of_mem_finsuppAntidiag hα, fun i _ ↦ Finset.mem_univ i⟩
  · intro _ _ _ _ h
    exact DFunLike.coe_injective h
  · intro β hβ
    refine ⟨Finsupp.equivFunOnFinite.symm β, ?_, rfl⟩
    exact Finset.mem_finsuppAntidiag.mpr ⟨(Finset.mem_piAntidiag.mp hβ).1, Finset.subset_univ _⟩
  · intro _ _
    rfl

/-- Total sum of multinomial coefficients over `finsuppAntidiag k` equals `(d + 1) ^ k`. -/
theorem sum_multinomial_finsuppAntidiag_eq_pow (d k : ℕ) :
    ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
      Nat.multinomial Finset.univ α = (d + 1) ^ k := by
  simpa using sum_multinomial_prod_pow_finsuppAntidiag d k (fun _ : Fin (d + 1) ↦ (1 : ℕ))

/-- The Bombieri $L^2$ norm on degree-$k$ homogeneous polynomials in $d + 1$ variables:
$\lVert P \rVert_{\mathrm{Bom}, k} =
\bigl(\sum_{\lvert \alpha \rvert = k} \lVert c_\alpha \rVert^2 \frac{\alpha!}{k!}\bigr)^{1/2}$. -/
noncomputable def polyBombieriNorm (d k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) : ℝ :=
  Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
    ‖P.coeff α‖ ^ 2 * ((∏ i, (α i).factorial : ℝ) / (k.factorial : ℝ)))

/-- The normalized Fubini–Study $L^2$ norm on degree-$k$ homogeneous polynomials in $d + 1$
variables: $\lVert P \rVert_{\mathrm{FS}, k} =
\binom{k + d}{d}^{-1/2} \lVert P \rVert_{\mathrm{Bom}, k}$. -/
noncomputable def polyFSNorm (d k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) : ℝ :=
  polyBombieriNorm d k P / Real.sqrt ((k + d).choose d : ℝ)

/-- Definitional unfolding of `polyBombieriNorm`. -/
theorem polyBombieriNorm_def (d k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    polyBombieriNorm d k P =
      Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        ‖P.coeff α‖ ^ 2 * ((∏ i, (α i).factorial : ℝ) / (k.factorial : ℝ))) := rfl

/-- Definitional unfolding of `polyFSNorm`. -/
theorem polyFSNorm_def (d k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    polyFSNorm d k P = polyBombieriNorm d k P / Real.sqrt ((k + d).choose d : ℝ) := rfl

/-- The Bombieri $L^2$ norm is nonnegative. -/
theorem polyBombieriNorm_nonneg (d k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    0 ≤ polyBombieriNorm d k P := Real.sqrt_nonneg _

/-- The Fubini–Study $L^2$ norm is nonnegative. -/
theorem polyFSNorm_nonneg (d k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    0 ≤ polyFSNorm d k P := div_nonneg (polyBombieriNorm_nonneg d k P) (Real.sqrt_nonneg _)

/-- Exact identity `polyBombieriNorm d k P = √((k + d).choose d) * polyFSNorm d k P`. -/
theorem polyBombieriNorm_eq_sqrt_choose_mul_polyFSNorm (d k : ℕ)
    (P : MvPolynomial (Fin (d + 1)) ℂ) :
    polyBombieriNorm d k P = Real.sqrt ((k + d).choose d : ℝ) * polyFSNorm d k P := by
  have hpos : (0 : ℝ) < Real.sqrt ((k + d).choose d : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (choose_add_pos d k))
  rw [polyFSNorm_def, mul_div_cancel₀ _ hpos.ne']

/-- Squared Bombieri norm formula as a weighted sum over `finsuppAntidiag k`. -/
theorem polyBombieriNorm_sq (d k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    polyBombieriNorm d k P ^ 2 =
      ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        ‖P.coeff α‖ ^ 2 * ((∏ i, (α i).factorial : ℝ) / (k.factorial : ℝ)) := by
  rw [polyBombieriNorm_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun α _ ↦ mul_nonneg (sq_nonneg _) (by positivity)

/-- Squared Bombieri norm written with reciprocal multinomial weights. -/
theorem polyBombieriNorm_sq_eq_sum_div_multinomial (d k : ℕ)
    (P : MvPolynomial (Fin (d + 1)) ℂ) :
    polyBombieriNorm d k P ^ 2 =
      ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        ‖P.coeff α‖ ^ 2 / (Nat.multinomial Finset.univ α : ℝ) := by
  rw [polyBombieriNorm_sq]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [prod_factorial_div_factorial_eq_inv_multinomial hα, div_eq_mul_inv]

/-- Squared Fubini–Study norm formula. -/
theorem polyFSNorm_sq (d k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    polyFSNorm d k P ^ 2 = polyBombieriNorm d k P ^ 2 / ((k + d).choose d : ℝ) := by
  rw [polyFSNorm_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The Bombieri norm of the zero polynomial vanishes. -/
@[scoped simp]
theorem polyBombieriNorm_zero (d k : ℕ) : polyBombieriNorm d k 0 = 0 := by
  simp [polyBombieriNorm_def]

/-- The Fubini–Study norm of the zero polynomial vanishes. -/
@[scoped simp]
theorem polyFSNorm_zero (d k : ℕ) : polyFSNorm d k 0 = 0 := by simp [polyFSNorm_def]

/-- Negation invariance of `polyBombieriNorm`. -/
@[scoped simp]
theorem polyBombieriNorm_neg (d k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    polyBombieriNorm d k (-P) = polyBombieriNorm d k P := by simp [polyBombieriNorm_def]

/-- Negation invariance of `polyFSNorm`. -/
@[scoped simp]
theorem polyFSNorm_neg (d k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    polyFSNorm d k (-P) = polyFSNorm d k P := by simp [polyFSNorm_def]

/-- Scalar homogeneity of `polyBombieriNorm`. -/
theorem polyBombieriNorm_smul (d k : ℕ) (c : ℂ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    polyBombieriNorm d k (c • P) = ‖c‖ * polyBombieriNorm d k P := by
  rw [polyBombieriNorm_def, polyBombieriNorm_def, ← Real.sqrt_sq (norm_nonneg c),
    ← Real.sqrt_mul (sq_nonneg ‖c‖), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, norm_mul, mul_pow, mul_assoc]

/-- Scalar homogeneity of `polyFSNorm`. -/
theorem polyFSNorm_smul (d k : ℕ) (c : ℂ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    polyFSNorm d k (c • P) = ‖c‖ * polyFSNorm d k P := by
  rw [polyFSNorm_def, polyBombieriNorm_smul, mul_div_assoc, ← polyFSNorm_def]

/-- The Fubini–Study norm never exceeds the Bombieri norm. -/
theorem polyFSNorm_le_polyBombieriNorm (d k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℂ) :
    polyFSNorm d k P ≤ polyBombieriNorm d k P := by
  have h1 : (1 : ℝ) ≤ Real.sqrt ((k + d).choose d : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast choose_add_pos d k
  exact div_le_self (polyBombieriNorm_nonneg d k P) h1

/-- Definiteness of `polyBombieriNorm` on degree-$k$ homogeneous polynomials. -/
theorem polyBombieriNorm_eq_zero_iff_of_isHomogeneous {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k) :
    polyBombieriNorm d k P = 0 ↔ P = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ polyBombieriNorm_zero d k⟩
  have hsq : polyBombieriNorm d k P ^ 2 = 0 := by rw [h0, sq, mul_zero]
  rw [polyBombieriNorm_sq] at hsq
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
    mul_nonneg (sq_nonneg ‖P.coeff α‖)
      (div_nonneg (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _))).mp hsq
  ext α
  have hzero : (0 : MvPolynomial (Fin (d + 1)) ℂ).coeff α = 0 := by simp
  rw [hzero]
  by_cases hne : P.coeff α = 0
  · exact hne
  · have hterm := hall α (mem_finsuppAntidiag_of_isHomogeneous hP hne)
    have hwpos : (0 : ℝ) < (∏ i : Fin (d + 1), ((α i).factorial : ℝ)) / (k.factorial : ℝ) := by
      positivity
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_right hwpos.ne'))

/-- Definiteness of `polyFSNorm` on degree-$k$ homogeneous polynomials. -/
theorem polyFSNorm_eq_zero_iff_of_isHomogeneous {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k) :
    polyFSNorm d k P = 0 ↔ P = 0 := by
  have hpos : (0 : ℝ) < Real.sqrt ((k + d).choose d : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (choose_add_pos d k))
  rw [polyFSNorm_def, div_eq_zero_iff, or_iff_left hpos.ne',
    polyBombieriNorm_eq_zero_iff_of_isHomogeneous hP]

/-! ### Cauchy–Schwarz Multinomial Upper Bound on the Unit Sphere -/

/-- Expansion of `MvPolynomial.eval z P` over `Finset.univ.finsuppAntidiag k` for a degree-$k$
homogeneous polynomial `P`. -/
theorem eval_eq_sum_finsuppAntidiag {d k : ℕ} {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin (d + 1)) R} (hP : P.IsHomogeneous k) (z : Fin (d + 1) → R) :
    MvPolynomial.eval z P =
      ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        P.coeff α * ∏ i : Fin (d + 1), z i ^ α i := by
  simpa using hP.aeval_eq_sum_finsuppAntidiag z

/-- Homogeneous Euclidean Cauchy–Schwarz bound: for any `P` homogeneous of degree `k` and any
vector `z ∈ ℂ^{d+1}`, `‖P(z)‖ ≤ polyBombieriNorm d k P * (√(∑ i, ‖z i‖ ^ 2)) ^ k`. -/
theorem norm_eval_le_polyBombieriNorm_mul_sqrt_pow {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k) (z : Fin (d + 1) → ℂ) :
    ‖MvPolynomial.eval z P‖ ≤
      polyBombieriNorm d k P * Real.sqrt (∑ i : Fin (d + 1), ‖z i‖ ^ 2) ^ k := by
  set S := (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k
  set f : (Fin (d + 1) →₀ ℕ) → ℝ := fun α ↦
    ‖P.coeff α‖ * Real.sqrt ((∏ i, (α i).factorial : ℝ) / (k.factorial : ℝ))
  set g : (Fin (d + 1) →₀ ℕ) → ℝ := fun α ↦
    Real.sqrt ((k.factorial : ℝ) / (∏ i, (α i).factorial : ℝ)) * ∏ i : Fin (d + 1), ‖z i‖ ^ α i
  rw [eval_eq_sum_finsuppAntidiag hP z]
  refine (norm_sum_le S _).trans ?_
  have hsplit : ∑ α ∈ S, ‖P.coeff α * ∏ i : Fin (d + 1), z i ^ α i‖ = ∑ α ∈ S, f α * g α := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [norm_mul, norm_prod]
    simp only [norm_pow, f, g]
    have hA : (0 : ℝ) < ∏ i : Fin (d + 1), ((α i).factorial : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (α i))
    have hB : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hmul : Real.sqrt ((∏ i, (α i).factorial : ℝ) / (k.factorial : ℝ)) *
        Real.sqrt ((k.factorial : ℝ) / (∏ i, (α i).factorial : ℝ)) = 1 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hB.ne', div_self hA.ne',
        Real.sqrt_one]
    calc
      ‖P.coeff α‖ * ∏ i : Fin (d + 1), ‖z i‖ ^ α i
        = ‖P.coeff α‖ * (Real.sqrt ((∏ i, (α i).factorial : ℝ) / (k.factorial : ℝ)) *
            Real.sqrt ((k.factorial : ℝ) / (∏ i, (α i).factorial : ℝ))) *
            ∏ i : Fin (d + 1), ‖z i‖ ^ α i := by rw [hmul, mul_one]
      _ = (‖P.coeff α‖ * Real.sqrt ((∏ i, (α i).factorial : ℝ) / (k.factorial : ℝ))) *
            (Real.sqrt ((k.factorial : ℝ) / (∏ i, (α i).factorial : ℝ)) *
              ∏ i : Fin (d + 1), ‖z i‖ ^ α i) := by ring
  rw [hsplit]
  refine (Real.sum_mul_le_sqrt_mul_sqrt S f g).trans ?_
  have hf_eq : Real.sqrt (∑ α ∈ S, f α ^ 2) = polyBombieriNorm d k P := by
    rw [polyBombieriNorm_def]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [f, mul_pow]
    rw [Real.sq_sqrt (by positivity)]
  have hg_eq : Real.sqrt (∑ α ∈ S, g α ^ 2) =
      Real.sqrt (∑ i : Fin (d + 1), ‖z i‖ ^ 2) ^ k := by
    have hsum_g : ∑ α ∈ S, g α ^ 2 = (∑ i : Fin (d + 1), ‖z i‖ ^ 2) ^ k := by
      rw [← sum_multinomial_prod_pow_finsuppAntidiag d k (fun i ↦ ‖z i‖ ^ 2)]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      simp only [g, mul_pow]
      rw [Real.sq_sqrt (by positivity), factorial_div_prod_factorial_eq_multinomial hα,
        ← Finset.prod_pow]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ pow_right_comm ‖z i‖ (α i) 2
    rw [hsum_g, sqrt_pow_eq (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖z i‖) k]
  rw [hf_eq, hg_eq]

/-- Pointwise Bombieri upper bound on `ComplexUnitSphere d`. -/
theorem norm_eval_le_polyBombieriNorm_of_mem_ComplexUnitSphere {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k)
    {z : Fin (d + 1) → ℂ} (hz : z ∈ ComplexUnitSphere d) :
    ‖MvPolynomial.eval z P‖ ≤ polyBombieriNorm d k P := by
  simpa [mem_ComplexUnitSphere.mp hz] using norm_eval_le_polyBombieriNorm_mul_sqrt_pow hP z

/-- Sharp constant-`1` Cauchy–Schwarz upper bound: for every degree-$k$ homogeneous polynomial `P`,
`sphereSupNorm d P ≤ polyBombieriNorm d k P`. -/
theorem sphereSupNorm_le_polyBombieriNorm {d k : ℕ} {P : MvPolynomial (Fin (d + 1)) ℂ}
    (hP : P.IsHomogeneous k) : sphereSupNorm d P ≤ polyBombieriNorm d k P :=
  sphereSupNorm_le_iff.mpr fun _ hz ↦ norm_eval_le_polyBombieriNorm_of_mem_ComplexUnitSphere hP hz

/-- Fubini–Study upper bound on the unit-sphere supremum norm: for every degree-$k$ homogeneous
polynomial `P`, `sphereSupNorm d P ≤ √((k + d).choose d) * polyFSNorm d k P`. -/
theorem sphereSupNorm_le_sqrt_choose_mul_polyFSNorm {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k) :
    sphereSupNorm d P ≤ Real.sqrt ((k + d).choose d : ℝ) * polyFSNorm d k P := by
  rw [← polyBombieriNorm_eq_sqrt_choose_mul_polyFSNorm]
  exact sphereSupNorm_le_polyBombieriNorm hP

/-! ### Pure `ℕ` Poisson Mode Inequality and Simplex Multinomial Maximization -/

private lemma pow_sub_mul_factorial_le_pow_self_mul_factorial (γ : ℕ) :
    ∀ m ≤ γ, γ ^ (γ - m) * γ.factorial ≤ γ ^ γ * (γ - m).factorial
  | 0, _ => by simp
  | m + 1, hm => by
      have hγ_pos : 0 < γ := by omega
      have ih := pow_sub_mul_factorial_le_pow_self_mul_factorial γ m (by omega)
      set r := γ - (m + 1)
      have hsub : γ - m = r + 1 := by omega
      have hr_le : r + 1 ≤ γ := by omega
      rw [hsub] at ih
      refine Nat.le_of_mul_le_mul_left ?_ hγ_pos
      calc
        γ * (γ ^ r * γ.factorial)
          = (γ * γ ^ r) * γ.factorial := (mul_assoc _ _ _).symm
        _ = γ ^ (r + 1) * γ.factorial := by rw [pow_succ']
        _ ≤ γ ^ γ * (r + 1).factorial := ih
        _ = γ ^ γ * ((r + 1) * r.factorial) := by rw [Nat.factorial_succ]
        _ ≤ γ ^ γ * (γ * r.factorial) :=
            Nat.mul_le_mul_left (γ ^ γ) (Nat.mul_le_mul_right r.factorial hr_le)
        _ = γ * (γ ^ γ * r.factorial) := by ring

/-- Pure `ℕ` Poisson mode inequality: for all `γ b : ℕ`, `γ ^ b * γ! ≤ γ ^ γ * b!`, expressing that
the Poisson term `γ ^ b / b!` achieves its maximum over `b ∈ ℕ` at `b = γ`. -/
theorem pow_mul_factorial_le_pow_self_mul_factorial (γ b : ℕ) :
    γ ^ b * γ.factorial ≤ γ ^ γ * b.factorial := by
  rcases le_total b γ with hle | hge
  · have hsub : γ - (γ - b) = b := Nat.sub_sub_self hle
    simpa [hsub] using pow_sub_mul_factorial_le_pow_self_mul_factorial γ (γ - b) (Nat.sub_le γ b)
  · refine Nat.le_induction (le_refl _) (fun n hn ih ↦ ?_) b hge
    calc
      γ ^ (n + 1) * γ.factorial = γ * (γ ^ n * γ.factorial) := by
        rw [pow_succ]
        ring
      _ ≤ (n + 1) * (γ ^ n * γ.factorial) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (n + 1) * (γ ^ γ * n.factorial) := Nat.mul_le_mul_left (n + 1) ih
      _ = γ ^ γ * (n + 1).factorial := by
        rw [Nat.factorial_succ]
        ring

/-- Multi-index product form of the pure `ℕ` Poisson mode inequality over `Fin (d + 1)`. -/
theorem prod_pow_mul_prod_factorial_le (d : ℕ) (γ β : Fin (d + 1) → ℕ) :
    (∏ i : Fin (d + 1), γ i ^ β i) * (∏ i : Fin (d + 1), (γ i).factorial) ≤
      (∏ i : Fin (d + 1), γ i ^ γ i) * (∏ i : Fin (d + 1), (β i).factorial) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ ↦ pow_mul_factorial_le_pow_self_mul_factorial (γ i) (β i)

/-- Pure `ℕ` multinomial mode maximization on `Finset.univ.finsuppAntidiag k`: for any degree-`k`
multi-indices `γ, β`, `Nat.multinomial univ β * ∏ i, γ i ^ β i` is maximized at `β = γ`. -/
theorem multinomial_mul_prod_pow_le_self {d k : ℕ} {γ β : Fin (d + 1) →₀ ℕ}
    (hγ : γ ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k)
    (hβ : β ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    Nat.multinomial Finset.univ β * ∏ i : Fin (d + 1), γ i ^ β i ≤
      Nat.multinomial Finset.univ γ * ∏ i : Fin (d + 1), γ i ^ γ i := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos k)
  have h1 := prod_factorial_mul_multinomial_eq hγ
  have h2 := prod_factorial_mul_multinomial_eq hβ
  have hmul := Nat.mul_le_mul_left (Nat.multinomial Finset.univ β * Nat.multinomial Finset.univ γ)
    (prod_pow_mul_prod_factorial_le d γ β)
  calc
    Nat.multinomial Finset.univ β * (∏ i : Fin (d + 1), γ i ^ β i) * k.factorial
      = Nat.multinomial Finset.univ β * (∏ i : Fin (d + 1), γ i ^ β i) *
          ((∏ i : Fin (d + 1), (γ i).factorial) * Nat.multinomial Finset.univ γ) := by rw [h1]
    _ = (Nat.multinomial Finset.univ β * Nat.multinomial Finset.univ γ) *
          ((∏ i : Fin (d + 1), γ i ^ β i) * ∏ i : Fin (d + 1), (γ i).factorial) := by ring
    _ ≤ (Nat.multinomial Finset.univ β * Nat.multinomial Finset.univ γ) *
          ((∏ i : Fin (d + 1), γ i ^ γ i) * ∏ i : Fin (d + 1), (β i).factorial) := hmul
    _ = Nat.multinomial Finset.univ γ * (∏ i : Fin (d + 1), γ i ^ γ i) *
          ((∏ i : Fin (d + 1), (β i).factorial) * Nat.multinomial Finset.univ β) := by ring
    _ = Nat.multinomial Finset.univ γ * (∏ i : Fin (d + 1), γ i ^ γ i) * k.factorial := by rw [h2]

/-- Adaptive polycircle radius vector $r_{\gamma, i} = \sqrt{\gamma_i / k}$ associated to a
multi-index $\gamma \in \mathbb{N}^{d+1}$ at degree $k$. -/
noncomputable def polyModeRadius (d k : ℕ) (γ : Fin (d + 1) →₀ ℕ) (i : Fin (d + 1)) : ℝ :=
  Real.sqrt ((γ i : ℝ) / (k : ℝ))

/-- Coordinate evaluation of `polyModeRadius`. -/
@[scoped simp]
theorem polyModeRadius_apply (d k : ℕ) (γ : Fin (d + 1) →₀ ℕ) (i : Fin (d + 1)) :
    polyModeRadius d k γ i = Real.sqrt ((γ i : ℝ) / (k : ℝ)) := rfl

/-- Every coordinate of `polyModeRadius` is nonnegative. -/
theorem polyModeRadius_nonneg (d k : ℕ) (γ : Fin (d + 1) →₀ ℕ) (i : Fin (d + 1)) :
    0 ≤ polyModeRadius d k γ i := Real.sqrt_nonneg _

/-- Squared coordinate identity `(polyModeRadius d k γ i) ^ 2 = γ i / k`. -/
theorem polyModeRadius_sq (d k : ℕ) (γ : Fin (d + 1) →₀ ℕ) (i : Fin (d + 1)) :
    polyModeRadius d k γ i ^ 2 = (γ i : ℝ) / (k : ℝ) := Real.sq_sqrt (by positivity)

/-- For `1 ≤ k` and `γ ∈ Finset.univ.finsuppAntidiag k`, the squared mode radii sum to `1`. -/
theorem sum_polyModeRadius_sq_eq_one {d k : ℕ} (hk : 1 ≤ k) {γ : Fin (d + 1) →₀ ℕ}
    (hγ : γ ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    ∑ i : Fin (d + 1), polyModeRadius d k γ i ^ 2 = 1 := by
  simp_rw [polyModeRadius_sq, div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : ∑ i : Fin (d + 1), (γ i : ℝ) = (k : ℝ) := by
    exact_mod_cast sum_apply_eq_of_mem_finsuppAntidiag hγ
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, mul_inv_cancel₀ hk0]

/-- Product identity `∏ i, ((γ i : ℝ) / k) ^ β i = (∏ i, γ i ^ β i) / k ^ k` on
`finsuppAntidiag k`. -/
theorem prod_div_pow_eq_prod_pow_div {d k : ℕ} (γ : Fin (d + 1) →₀ ℕ)
    {β : Fin (d + 1) →₀ ℕ}
    (hβ : β ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    ∏ i : Fin (d + 1), ((γ i : ℝ) / (k : ℝ)) ^ β i =
      (∏ i : Fin (d + 1), (γ i : ℝ) ^ β i) / (k : ℝ) ^ k := by
  simp only [div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_apply_eq_of_mem_finsuppAntidiag hβ]

/-- Multinomial probability-weight mode inequality at `r i = √(γ i / k)`. -/
theorem multinomial_mul_prod_polyModeRadius_sq_pow_le {d k : ℕ} {γ β : Fin (d + 1) →₀ ℕ}
    (hγ : γ ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k)
    (hβ : β ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    (Nat.multinomial Finset.univ β : ℝ) *
        ∏ i : Fin (d + 1), (polyModeRadius d k γ i ^ 2) ^ β i ≤
      (Nat.multinomial Finset.univ γ : ℝ) *
        ∏ i : Fin (d + 1), (polyModeRadius d k γ i ^ 2) ^ γ i := by
  simp only [polyModeRadius_sq]
  rw [prod_div_pow_eq_prod_pow_div γ hβ, prod_div_pow_eq_prod_pow_div γ hγ, mul_div_assoc',
    mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast multinomial_mul_prod_pow_le_self hγ hβ

/-- Averaging the multinomial mode bound over all `(k + d).choose d` degree-`k` exponents yields
`1 ≤ ((k + d).choose d) * Nat.multinomial univ γ * ∏ i, (γ i / k) ^ γ i` for `1 ≤ k`. -/
theorem one_le_choose_mul_multinomial_mul_prod_div_pow {d k : ℕ} (hk : 1 ≤ k)
    {γ : Fin (d + 1) →₀ ℕ}
    (hγ : γ ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    1 ≤ ((k + d).choose d : ℝ) * (Nat.multinomial Finset.univ γ : ℝ) *
      ∏ i : Fin (d + 1), ((γ i : ℝ) / (k : ℝ)) ^ γ i := by
  set S := (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k
  have h1 : (1 : ℝ) = ∑ β ∈ S, (Nat.multinomial Finset.univ β : ℝ) *
      ∏ i : Fin (d + 1), (polyModeRadius d k γ i ^ 2) ^ β i := by
    rw [sum_multinomial_prod_pow_finsuppAntidiag, sum_polyModeRadius_sq_eq_one hk hγ, one_pow]
  have hle : ∑ β ∈ S, (Nat.multinomial Finset.univ β : ℝ) *
        ∏ i : Fin (d + 1), (polyModeRadius d k γ i ^ 2) ^ β i ≤
      ∑ _β ∈ S, (Nat.multinomial Finset.univ γ : ℝ) *
        ∏ i : Fin (d + 1), (polyModeRadius d k γ i ^ 2) ^ γ i :=
    Finset.sum_le_sum fun β hβ ↦ multinomial_mul_prod_polyModeRadius_sq_pow_le hγ hβ
  rw [h1]
  refine hle.trans ?_
  rw [Finset.sum_const, card_finsuppAntidiag_fin_eq_choose d k, nsmul_eq_mul, ← mul_assoc]
  simp only [polyModeRadius_sq, le_refl]

/-- Division-free factorial-weight bound deduced from
`one_le_choose_mul_multinomial_mul_prod_div_pow` for `1 ≤ k`. -/
theorem prod_factorial_div_factorial_le_choose_mul_prod_polyModeRadius_pow_sq {d k : ℕ}
    (hk : 1 ≤ k) {γ : Fin (d + 1) →₀ ℕ}
    (hγ : γ ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    (∏ i : Fin (d + 1), ((γ i).factorial : ℝ)) / (k.factorial : ℝ) ≤
      ((k + d).choose d : ℝ) * (∏ i : Fin (d + 1), polyModeRadius d k γ i ^ γ i) ^ 2 := by
  rw [prod_factorial_div_factorial_eq_inv_multinomial hγ]
  have hmpos : (0 : ℝ) < (Nat.multinomial Finset.univ γ : ℝ) :=
    Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ γ)
  rw [inv_eq_one_div, div_le_iff₀ hmpos]
  have hsq : (∏ i : Fin (d + 1), polyModeRadius d k γ i ^ γ i) ^ 2 =
      ∏ i : Fin (d + 1), ((γ i : ℝ) / (k : ℝ)) ^ γ i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pow_right_comm, polyModeRadius_sq]
  rw [hsq]
  linarith [one_le_choose_mul_multinomial_mul_prod_div_pow hk hγ]

/-! ### Discrete Root-of-Unity Fourier Projection and Lower Distortion Bound -/

/-- Torsion polycircle sample point
$z_r(a)_i = r_i \exp\bigl(2\pi i a_i / (k + 1)\bigr) \in \mathbb{C}^{d+1}$ indexed by
$a : \mathrm{Fin}(d + 1) \to \mathrm{Fin}(k + 1)$. -/
noncomputable def polycircleGridPoint (d k : ℕ) (r : Fin (d + 1) → ℝ)
    (a : Fin (d + 1) → Fin (k + 1)) : Fin (d + 1) → ℂ :=
  fun i ↦ (r i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((a i : ℕ) : ℂ) / (k + 1 : ℂ))

/-- Coordinate evaluation of `polycircleGridPoint`. -/
@[scoped simp]
theorem polycircleGridPoint_apply (d k : ℕ) (r : Fin (d + 1) → ℝ)
    (a : Fin (d + 1) → Fin (k + 1)) (i : Fin (d + 1)) :
    polycircleGridPoint d k r a i =
      (r i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((a i : ℕ) : ℂ) / (k + 1 : ℂ)) := rfl

private lemma norm_exp_two_pi_I_mul_div_eq_one (x : ℝ) (k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (k + 1 : ℂ))‖ = 1 := by
  have hexp : 2 * Real.pi * Complex.I * (x : ℂ) / (k + 1 : ℂ) =
      (((2 * Real.pi * x / (k + 1 : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Whenever `∑ i, r i ^ 2 = 1`, every torsion sample point `polycircleGridPoint d k r a` lies on
`ComplexUnitSphere d`. -/
theorem polycircleGridPoint_mem_ComplexUnitSphere {d k : ℕ} {r : Fin (d + 1) → ℝ}
    (hr : ∑ i : Fin (d + 1), r i ^ 2 = 1) (a : Fin (d + 1) → Fin (k + 1)) :
    polycircleGridPoint d k r a ∈ ComplexUnitSphere d := by
  rw [mem_ComplexUnitSphere]
  have hterm : ∀ i : Fin (d + 1), ‖polycircleGridPoint d k r a i‖ ^ 2 = r i ^ 2 := fun i ↦ by
    rw [polycircleGridPoint_apply, norm_mul]
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((a i : ℕ) : ℂ) / (k + 1 : ℂ))‖ = 1 := by
      simpa using norm_exp_two_pi_I_mul_div_eq_one (a i : ℕ) k
    rw [h1, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm, hr]

/-- For `1 ≤ k` and `γ ∈ Finset.univ.finsuppAntidiag k`, every adaptive mode grid point
`polycircleGridPoint d k (polyModeRadius d k γ) a` lies on `ComplexUnitSphere d`. -/
theorem polyModeGridPoint_mem_ComplexUnitSphere {d k : ℕ} (hk : 1 ≤ k) {γ : Fin (d + 1) →₀ ℕ}
    (hγ : γ ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k)
    (a : Fin (d + 1) → Fin (k + 1)) :
    polycircleGridPoint d k (polyModeRadius d k γ) a ∈ ComplexUnitSphere d :=
  polycircleGridPoint_mem_ComplexUnitSphere (sum_polyModeRadius_sq_eq_one hk hγ) a

/-- One-variable discrete character orthogonality over `Fin (k + 1)` for exponents `u, v ≤ k`. -/
theorem sum_exp_sub_mul_div_eq {k u v : ℕ} (hu : u ≤ k) (hv : v ≤ k) :
    ∑ b : Fin (k + 1),
      Complex.exp (2 * Real.pi * Complex.I * (((u : ℂ) - (v : ℂ)) * ((b : ℕ) : ℂ)) /
        (k + 1 : ℂ)) = if u = v then (k + 1 : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((k + 1 : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (k + 1) := Complex.isPrimitiveRoot_exp (k + 1) (Nat.succ_ne_zero k)
  have hterm : ∀ b : Fin (k + 1),
      Complex.exp (2 * Real.pi * Complex.I * (((u : ℂ) - (v : ℂ)) * ((b : ℕ) : ℂ)) /
        (k + 1 : ℂ)) = (ζ ^ ((u : ℤ) - (v : ℤ))) ^ (b : ℕ) := fun b ↦ by
    simp only [ζ]
    rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [hζ.sum_zpow_pow_eq ((u : ℤ) - (v : ℤ))]
  have hdvd_iff : (((k + 1 : ℕ) : ℤ) ∣ ((u : ℤ) - (v : ℤ))) ↔ u = v := by
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq⟩
      by_contra hne
      rcases eq_or_ne q 0 with rfl | hq0
      · omega
      · rcases lt_or_gt_of_ne hq0 with hqneg | hqpos
        · have hmul : ((k + 1 : ℕ) : ℤ) * q ≤ -((k + 1 : ℕ) : ℤ) := by nlinarith
          omega
        · have hmul : ((k + 1 : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * q := by nlinarith
          omega
    · rintro rfl
      simp
  rw [if_congr hdvd_iff rfl rfl]
  push_cast
  rfl

/-- Multi-index discrete character orthogonality over `a : Fin (d + 1) → Fin (k + 1)` on
`Finset.univ.finsuppAntidiag k`. -/
theorem sum_prod_exp_sub_finsuppAntidiag_eq {d k : ℕ} {α γ : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k)
    (hγ : γ ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    ∑ a : Fin (d + 1) → Fin (k + 1), ∏ i : Fin (d + 1),
      Complex.exp (2 * Real.pi * Complex.I * (((α i : ℂ) - (γ i : ℂ)) * ((a i : ℕ) : ℂ)) /
        (k + 1 : ℂ)) = if α = γ then (k + 1 : ℂ) ^ (d + 1) else 0 := by
  rw [← Fintype.prod_sum (fun (i : Fin (d + 1)) (b : Fin (k + 1)) ↦
    Complex.exp (2 * Real.pi * Complex.I * (((α i : ℂ) - (γ i : ℂ)) * ((b : ℕ) : ℂ)) /
      (k + 1 : ℂ)))]
  have hfactors : ∀ i : Fin (d + 1),
      (∑ b : Fin (k + 1), Complex.exp (2 * Real.pi * Complex.I *
        (((α i : ℂ) - (γ i : ℂ)) * ((b : ℕ) : ℂ)) / (k + 1 : ℂ))) =
        if α i = γ i then (k + 1 : ℂ) else 0 := fun i ↦
    sum_exp_sub_mul_div_eq (apply_le_of_mem_finsuppAntidiag_aux hα i)
      (apply_le_of_mem_finsuppAntidiag_aux hγ i)
  simp_rw [hfactors]
  by_cases h : α = γ
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i : Fin (d + 1), α i ≠ γ i := by
      by_contra! hall
      exact h (DFunLike.ext α γ hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Exact discrete Fourier projection of the `γ`-th homogeneous coefficient by averaging over the
`(k + 1) ^ (d + 1)` torsion points of the radius-`r` polycircle. -/
theorem fourier_avg_eval_polycircleGridPoint_eq {d k : ℕ} (r : Fin (d + 1) → ℝ)
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k) {γ : Fin (d + 1) →₀ ℕ}
    (hγ : γ ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    (∑ a : Fin (d + 1) → Fin (k + 1), MvPolynomial.eval (polycircleGridPoint d k r a) P *
      ∏ i : Fin (d + 1), Complex.exp (-2 * Real.pi * Complex.I * ((γ i : ℂ) * ((a i : ℕ) : ℂ)) /
        (k + 1 : ℂ))) / (k + 1 : ℂ) ^ (d + 1) =
      P.coeff γ * ∏ i : Fin (d + 1), (r i : ℂ) ^ γ i := by
  set S := (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k
  have hk0 : (k + 1 : ℂ) ^ (d + 1) ≠ 0 :=
    pow_ne_zero (d + 1) (by exact_mod_cast Nat.succ_ne_zero k)
  rw [div_eq_iff hk0]
  have hexpand : ∀ a : Fin (d + 1) → Fin (k + 1),
      MvPolynomial.eval (polycircleGridPoint d k r a) P *
        ∏ i : Fin (d + 1), Complex.exp (-2 * Real.pi * Complex.I *
          ((γ i : ℂ) * ((a i : ℕ) : ℂ)) / (k + 1 : ℂ)) =
      ∑ α ∈ S, P.coeff α * (∏ i : Fin (d + 1), (r i : ℂ) ^ α i) *
        ∏ i : Fin (d + 1), Complex.exp (2 * Real.pi * Complex.I *
          (((α i : ℂ) - (γ i : ℂ)) * ((a i : ℕ) : ℂ)) / (k + 1 : ℂ)) := fun a ↦ by
    rw [eval_eq_sum_finsuppAntidiag hP (polycircleGridPoint d k r a), Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hprod : (∏ i : Fin (d + 1), polycircleGridPoint d k r a i ^ α i) *
        (∏ i : Fin (d + 1), Complex.exp (-2 * Real.pi * Complex.I *
          ((γ i : ℂ) * ((a i : ℕ) : ℂ)) / (k + 1 : ℂ))) =
        (∏ i : Fin (d + 1), (r i : ℂ) ^ α i) *
        (∏ i : Fin (d + 1), Complex.exp (2 * Real.pi * Complex.I *
          (((α i : ℂ) - (γ i : ℂ)) * ((a i : ℕ) : ℂ)) / (k + 1 : ℂ))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [polycircleGridPoint_apply, mul_pow, mul_assoc]
      congr 1
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    rw [mul_assoc, hprod, ← mul_assoc]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hinner : ∀ α ∈ S, (∑ a : Fin (d + 1) → Fin (k + 1),
      P.coeff α * (∏ i : Fin (d + 1), (r i : ℂ) ^ α i) *
        ∏ i : Fin (d + 1), Complex.exp (2 * Real.pi * Complex.I *
          (((α i : ℂ) - (γ i : ℂ)) * ((a i : ℕ) : ℂ)) / (k + 1 : ℂ))) =
      if α = γ then P.coeff α * (∏ i : Fin (d + 1), (r i : ℂ) ^ α i) * (k + 1 : ℂ) ^ (d + 1)
      else 0 := fun α hα ↦ by
    rw [← Finset.mul_sum, sum_prod_exp_sub_finsuppAntidiag_eq hα hγ, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' S γ, ite_eq_left hγ]

/-- Polycircle Cauchy inequality on `ComplexUnitSphere d`: for any nonnegative radius vector `r`
with `∑ i, r i ^ 2 = 1` and any `γ ∈ Finset.univ.finsuppAntidiag k`,
`‖P.coeff γ‖ * ∏ i, r i ^ γ i ≤ sphereSupNorm d P`. -/
theorem norm_coeff_mul_prod_pow_le_sphereSupNorm {d k : ℕ} {r : Fin (d + 1) → ℝ}
    (hr_nn : ∀ i : Fin (d + 1), 0 ≤ r i) (hr_sum : ∑ i : Fin (d + 1), r i ^ 2 = 1)
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k) {γ : Fin (d + 1) →₀ ℕ}
    (hγ : γ ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    ‖P.coeff γ‖ * ∏ i : Fin (d + 1), r i ^ γ i ≤ sphereSupNorm d P := by
  have hlhs : ‖P.coeff γ‖ * ∏ i : Fin (d + 1), r i ^ γ i =
      ‖P.coeff γ * ∏ i : Fin (d + 1), (r i : ℂ) ^ γ i‖ := by
    rw [norm_mul, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hr_nn i)]
  rw [hlhs, ← fourier_avg_eval_polycircleGridPoint_eq r hP hγ, norm_div, norm_pow]
  have hden_norm : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
    have hcast : (k + 1 : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    push_cast
    rfl
  rw [hden_norm, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ a : Fin (d + 1) → Fin (k + 1),
      ‖MvPolynomial.eval (polycircleGridPoint d k r a) P *
        ∏ i : Fin (d + 1), Complex.exp (-2 * Real.pi * Complex.I *
          ((γ i : ℂ) * ((a i : ℕ) : ℂ)) / (k + 1 : ℂ))‖ ≤ sphereSupNorm d P := fun a ↦ by
    rw [norm_mul, norm_prod]
    have hprod_one : ∏ i : Fin (d + 1), ‖Complex.exp (-2 * Real.pi * Complex.I *
        ((γ i : ℂ) * ((a i : ℕ) : ℂ)) / (k + 1 : ℂ))‖ = 1 := Finset.prod_eq_one fun i _ ↦ by
      have harg : -2 * Real.pi * Complex.I * ((γ i : ℂ) * ((a i : ℕ) : ℂ)) / (k + 1 : ℂ) =
          2 * Real.pi * Complex.I * ((-((γ i : ℝ) * (a i : ℕ)) : ℝ) : ℂ) / (k + 1 : ℂ) := by
        push_cast
        ring
      rw [harg]
      exact norm_exp_two_pi_I_mul_div_eq_one (-((γ i : ℝ) * (a i : ℕ))) k
    rw [hprod_one, mul_one]
    exact norm_eval_le_sphereSupNorm P (polycircleGridPoint_mem_ComplexUnitSphere hr_sum a)
  refine (Finset.sum_le_sum fun a _ ↦ hterm a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, mul_comm]
  push_cast
  exact le_refl _

/-- Degree-zero homogeneous polynomials satisfy `sphereSupNorm d P = ‖P.coeff 0‖`. -/
theorem sphereSupNorm_eq_norm_coeff_zero_of_isHomogeneous_zero {d : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous 0) :
    sphereSupNorm d P = ‖P.coeff 0‖ := by
  have heval : ∀ z : Fin (d + 1) → ℂ, MvPolynomial.eval z P = P.coeff 0 := fun z ↦ by
    rw [eval_eq_sum_finsuppAntidiag hP z, Finset.finsuppAntidiag_zero]
    simp
  refine le_antisymm (sphereSupNorm_le_iff.mpr fun z _ ↦ by rw [heval z]) ?_
  simpa [heval] using norm_eval_le_sphereSupNorm P (pi_single_zero_one_mem_ComplexUnitSphere d)

/-- Weighted single-monomial bound: for every `d k : ℕ`, every `P` homogeneous of degree `k`, and
every `γ ∈ Finset.univ.finsuppAntidiag k`,
`‖P.coeff γ‖ ^ 2 * ((∏ i, (γ i)!) / k!) ≤ ((k + d).choose d) * sphereSupNorm d P ^ 2`. -/
theorem norm_coeff_sq_mul_factorial_div_le_choose_mul_sq {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k)
    {γ : Fin (d + 1) →₀ ℕ}
    (hγ : γ ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    ‖P.coeff γ‖ ^ 2 * ((∏ i : Fin (d + 1), ((γ i).factorial : ℝ)) / (k.factorial : ℝ)) ≤
      ((k + d).choose d : ℝ) * sphereSupNorm d P ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Finset.finsuppAntidiag_zero, Finset.mem_singleton] at hγ
    subst hγ
    rw [sphereSupNorm_eq_norm_coeff_zero_of_isHomogeneous_zero hP]
    simp [Nat.choose_self]
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hfour := norm_coeff_mul_prod_pow_le_sphereSupNorm
      (polyModeRadius_nonneg d k γ) (sum_polyModeRadius_sq_eq_one hk hγ) hP hγ
    have hnn : 0 ≤ ‖P.coeff γ‖ * ∏ i : Fin (d + 1), polyModeRadius d k γ i ^ γ i :=
      mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg (polyModeRadius_nonneg d k γ i) (γ i))
    have hsq := pow_le_pow_left₀ hnn hfour 2
    rw [mul_pow] at hsq
    have hmode := prod_factorial_div_factorial_le_choose_mul_prod_polyModeRadius_pow_sq hk hγ
    calc
      ‖P.coeff γ‖ ^ 2 * ((∏ i : Fin (d + 1), ((γ i).factorial : ℝ)) / (k.factorial : ℝ))
        ≤ ‖P.coeff γ‖ ^ 2 *
            (((k + d).choose d : ℝ) *
              (∏ i : Fin (d + 1), polyModeRadius d k γ i ^ γ i) ^ 2) :=
          mul_le_mul_of_nonneg_left hmode (sq_nonneg _)
      _ = ((k + d).choose d : ℝ) *
            (‖P.coeff γ‖ ^ 2 * (∏ i : Fin (d + 1), polyModeRadius d k γ i ^ γ i) ^ 2) := by ring
      _ ≤ ((k + d).choose d : ℝ) * sphereSupNorm d P ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)

/-- Gillet–Soulé / Zhang Gromov–Bernstein–Markov lower bound in Bombieri normalization: for all
`d k : ℕ` and every `P` homogeneous of degree `k`,
`polyBombieriNorm d k P ≤ ((k + d).choose d) * sphereSupNorm d P`. -/
theorem polyBombieriNorm_le_choose_mul_sphereSupNorm {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k) :
    polyBombieriNorm d k P ≤ ((k + d).choose d : ℝ) * sphereSupNorm d P := by
  have hsum : polyBombieriNorm d k P ^ 2 ≤
      (((k + d).choose d : ℝ) * sphereSupNorm d P) ^ 2 := by
    rw [polyBombieriNorm_sq]
    refine (Finset.sum_le_sum fun γ hγ ↦
      norm_coeff_sq_mul_factorial_div_le_choose_mul_sq hP hγ).trans ?_
    rw [Finset.sum_const, card_finsuppAntidiag_fin_eq_choose d k, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hrhs_nn : 0 ≤ ((k + d).choose d : ℝ) * sphereSupNorm d P :=
    mul_nonneg (Nat.cast_nonneg _) (sphereSupNorm_nonneg d P)
  simpa [Real.sqrt_sq (polyBombieriNorm_nonneg d k P), Real.sqrt_sq hrhs_nn] using
    Real.sqrt_le_sqrt hsum

/-- Gillet–Soulé / Zhang Gromov–Bernstein–Markov lower bound in Fubini–Study normalization: for all
`d k : ℕ` and every `P` homogeneous of degree `k`,
`polyFSNorm d k P ≤ √((k + d).choose d) * sphereSupNorm d P`. -/
theorem polyFSNorm_le_sqrt_choose_mul_sphereSupNorm {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k) :
    polyFSNorm d k P ≤ Real.sqrt ((k + d).choose d : ℝ) * sphereSupNorm d P := by
  have hpos : (0 : ℝ) < Real.sqrt ((k + d).choose d : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (choose_add_pos d k))
  rw [polyFSNorm_def, div_le_iff₀ hpos]
  have hsq : Real.sqrt ((k + d).choose d : ℝ) * sphereSupNorm d P *
      Real.sqrt ((k + d).choose d : ℝ) = ((k + d).choose d : ℝ) * sphereSupNorm d P := by
    calc
      Real.sqrt ((k + d).choose d : ℝ) * sphereSupNorm d P *
          Real.sqrt ((k + d).choose d : ℝ)
        = (Real.sqrt ((k + d).choose d : ℝ) * Real.sqrt ((k + d).choose d : ℝ)) *
            sphereSupNorm d P := by ring
      _ = ((k + d).choose d : ℝ) * sphereSupNorm d P := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [hsq]
  exact polyBombieriNorm_le_choose_mul_sphereSupNorm hP

/-- Definiteness of `sphereSupNorm` on degree-$k$ homogeneous polynomials: a homogeneous polynomial
vanishing identically on `ComplexUnitSphere d` is the zero polynomial. -/
theorem sphereSupNorm_eq_zero_iff_of_isHomogeneous {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k) :
    sphereSupNorm d P = 0 ↔ P = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ sphereSupNorm_zero d⟩
  have hle := polyBombieriNorm_le_choose_mul_sphereSupNorm hP
  rw [h0, mul_zero] at hle
  exact (polyBombieriNorm_eq_zero_iff_of_isHomogeneous hP).mp
    (le_antisymm hle (polyBombieriNorm_nonneg d k P))

/-- Symmetric two-sided Fubini–Study comparison sandwiching `sphereSupNorm d P` within a factor of
`√((k + d).choose d)` of `polyFSNorm d k P`. -/
theorem polyFSNorm_div_sqrt_choose_le_and_le_sqrt_choose_mul {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k) :
    polyFSNorm d k P / Real.sqrt ((k + d).choose d : ℝ) ≤ sphereSupNorm d P ∧
      sphereSupNorm d P ≤ Real.sqrt ((k + d).choose d : ℝ) * polyFSNorm d k P := by
  have hpos : (0 : ℝ) < Real.sqrt ((k + d).choose d : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (choose_add_pos d k))
  refine ⟨?_, sphereSupNorm_le_sqrt_choose_mul_polyFSNorm hP⟩
  rw [div_le_iff₀ hpos, mul_comm]
  exact polyFSNorm_le_sqrt_choose_mul_sphereSupNorm hP

/-- Logarithmic Gromov–Bernstein–Markov distortion bound on nonzero degree-$k$ homogeneous
polynomials:
`|log (sphereSupNorm d P) - log (polyFSNorm d k P)| ≤ (1 / 2) * log ((k + d).choose d)`. -/
theorem abs_log_sphereSupNorm_sub_log_polyFSNorm_le {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k) (hP0 : P ≠ 0) :
    |Real.log (sphereSupNorm d P) - Real.log (polyFSNorm d k P)| ≤
      (1 / 2 : ℝ) * Real.log ((k + d).choose d : ℝ) := by
  have hsup_pos : 0 < sphereSupNorm d P :=
    lt_of_le_of_ne (sphereSupNorm_nonneg d P)
      (Ne.symm ((sphereSupNorm_eq_zero_iff_of_isHomogeneous hP).not.mpr hP0))
  have hfs_pos : 0 < polyFSNorm d k P :=
    lt_of_le_of_ne (polyFSNorm_nonneg d k P)
      (Ne.symm ((polyFSNorm_eq_zero_iff_of_isHomogeneous hP).not.mpr hP0))
  have hc_pos : (0 : ℝ) < ((k + d).choose d : ℝ) := Nat.cast_pos.mpr (choose_add_pos d k)
  have hsqrt_pos : 0 < Real.sqrt ((k + d).choose d : ℝ) := Real.sqrt_pos.mpr hc_pos
  have hlog_sqrt : Real.log (Real.sqrt ((k + d).choose d : ℝ)) =
      (1 / 2 : ℝ) * Real.log ((k + d).choose d : ℝ) := by
    rw [Real.log_sqrt hc_pos.le]
    ring
  rw [abs_le]
  constructor
  · have hlog := Real.log_le_log hfs_pos (polyFSNorm_le_sqrt_choose_mul_sphereSupNorm hP)
    rw [Real.log_mul hsqrt_pos.ne' hsup_pos.ne', hlog_sqrt] at hlog
    linarith
  · have hlog := Real.log_le_log hsup_pos (sphereSupNorm_le_sqrt_choose_mul_polyFSNorm hP)
    rw [Real.log_mul hsqrt_pos.ne' hfs_pos.ne', hlog_sqrt] at hlog
    linarith

/-! ### Concrete `0`-Axiom Producers, Sharpness, and Nonzero Integer Polynomial Lower Bounds -/

/-- Pure coordinate monomial `(MvPolynomial.X j) ^ k` is homogeneous of degree `k`. -/
theorem isHomogeneous_X_pow (d k : ℕ) (j : Fin (d + 1)) :
    ((MvPolynomial.X j : MvPolynomial (Fin (d + 1)) ℂ) ^ k).IsHomogeneous k := by
  simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow k

private lemma single_mem_finsuppAntidiag (d k : ℕ) (j : Fin (d + 1)) :
    Finsupp.single j k ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k := by
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, Finset.subset_univ _⟩
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma prod_factorial_single_eq (d k : ℕ) (j : Fin (d + 1)) :
    ∏ i : Fin (d + 1), ((Finsupp.single j k i).factorial : ℝ) = (k.factorial : ℝ) := by
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Every pure coordinate power `X j ^ k` has unit Bombieri norm. -/
theorem polyBombieriNorm_X_pow (d k : ℕ) (j : Fin (d + 1)) :
    polyBombieriNorm d k ((MvPolynomial.X j : MvPolynomial (Fin (d + 1)) ℂ) ^ k) = 1 := by
  rw [polyBombieriNorm_def, Finset.sum_eq_single (Finsupp.single j k)]
  · rw [MvPolynomial.coeff_X_pow, ite_eq_left rfl, norm_one, one_pow, one_mul,
      prod_factorial_single_eq d k j]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
    rw [div_self hk, Real.sqrt_one]
  · intro α _ hne
    rw [MvPolynomial.coeff_X_pow, ite_eq_right hne.symm, norm_zero]
    ring
  · intro hmem
    exact False.elim (hmem (single_mem_finsuppAntidiag d k j))

/-- Every pure coordinate power `X j ^ k` has Fubini–Study norm `1 / √((k + d).choose d)`. -/
theorem polyFSNorm_X_pow (d k : ℕ) (j : Fin (d + 1)) :
    polyFSNorm d k ((MvPolynomial.X j : MvPolynomial (Fin (d + 1)) ℂ) ^ k) =
      1 / Real.sqrt ((k + d).choose d : ℝ) := by
  rw [polyFSNorm_def, polyBombieriNorm_X_pow]

/-- Every pure coordinate power `X j ^ k` has unit sphere supremum norm:
`sphereSupNorm d (X j ^ k) = 1`, proving that constant `1` in
`sphereSupNorm d P ≤ polyBombieriNorm d k P` is exact for all `d, k`. -/
theorem sphereSupNorm_X_pow (d k : ℕ) (j : Fin (d + 1)) :
    sphereSupNorm d ((MvPolynomial.X j : MvPolynomial (Fin (d + 1)) ℂ) ^ k) = 1 := by
  apply le_antisymm
  · rw [← polyBombieriNorm_X_pow d k j]
    exact sphereSupNorm_le_polyBombieriNorm (isHomogeneous_X_pow d k j)
  · have hmem := pi_single_one_mem_ComplexUnitSphere d j
    have heval : ‖MvPolynomial.eval (Pi.single j (1 : ℂ))
        ((MvPolynomial.X j : MvPolynomial (Fin (d + 1)) ℂ) ^ k)‖ = 1 := by simp
    rw [← heval]
    exact norm_eval_le_sphereSupNorm _ hmem

/-- Exact attainment of both `sphereSupNorm ≤ polyBombieriNorm` and
`sphereSupNorm ≤ √((k + d).choose d) * polyFSNorm` on `X j ^ k`. -/
theorem sphereSupNorm_X_pow_eq_polyBombieriNorm_and_polyFSNorm (d k : ℕ) (j : Fin (d + 1)) :
    sphereSupNorm d ((MvPolynomial.X j : MvPolynomial (Fin (d + 1)) ℂ) ^ k) =
        polyBombieriNorm d k ((MvPolynomial.X j : MvPolynomial (Fin (d + 1)) ℂ) ^ k) ∧
      sphereSupNorm d ((MvPolynomial.X j : MvPolynomial (Fin (d + 1)) ℂ) ^ k) =
        Real.sqrt ((k + d).choose d : ℝ) *
          polyFSNorm d k ((MvPolynomial.X j : MvPolynomial (Fin (d + 1)) ℂ) ^ k) := by
  refine ⟨by rw [sphereSupNorm_X_pow, polyBombieriNorm_X_pow], ?_⟩
  rw [← polyBombieriNorm_eq_sqrt_choose_mul_polyFSNorm, sphereSupNorm_X_pow,
    polyBombieriNorm_X_pow]

/-- The $k$-th power of the diagonal linear form
$L_{d,k}(X) = (\sum_{i=0}^d X_i)^k \in H^0(\mathbb{P}^d, \mathcal{O}(k))$. -/
noncomputable def diagonalLinearFormPow (d k : ℕ) : MvPolynomial (Fin (d + 1)) ℂ :=
  (∑ i : Fin (d + 1), MvPolynomial.X i) ^ k

/-- Definitional unfolding of `diagonalLinearFormPow`. -/
theorem diagonalLinearFormPow_def (d k : ℕ) :
    diagonalLinearFormPow d k = (∑ i : Fin (d + 1), MvPolynomial.X i) ^ k := rfl

/-- `diagonalLinearFormPow d k` is homogeneous of degree `k`. -/
theorem isHomogeneous_diagonalLinearFormPow (d k : ℕ) :
    (diagonalLinearFormPow d k).IsHomogeneous k := by
  have hmem := TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule (fun _ : Fin (d + 1) ↦ (1 : ℂ)) k
  simp only [one_smul] at hmem
  exact (MvPolynomial.mem_homogeneousSubmodule k _).mp hmem

/-- Multinomial coefficient formula for `diagonalLinearFormPow d k` on `finsuppAntidiag k`. -/
theorem coeff_diagonalLinearFormPow_of_mem_finsuppAntidiag {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    (diagonalLinearFormPow d k).coeff α = (Nat.multinomial Finset.univ α : ℂ) := by
  rw [diagonalLinearFormPow_def, MvPolynomial.coeff_sum_X_pow_of_fintype]
  have hsum : (α.sum fun _ m ↦ m) = k := (Finset.mem_finsuppAntidiag'.mp hα).1
  rw [ite_eq_left hsum, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]

/-- Bombieri norm of `(∑ i, X i) ^ k` equals `√(d + 1) ^ k`. -/
theorem polyBombieriNorm_diagonalLinearFormPow (d k : ℕ) :
    polyBombieriNorm d k (diagonalLinearFormPow d k) = Real.sqrt (d + 1 : ℝ) ^ k := by
  have hsq : polyBombieriNorm d k (diagonalLinearFormPow d k) ^ 2 = (d + 1 : ℝ) ^ k := by
    rw [polyBombieriNorm_sq_eq_sum_div_multinomial]
    have hcongr : ∀ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        ‖(diagonalLinearFormPow d k).coeff α‖ ^ 2 / (Nat.multinomial Finset.univ α : ℝ) =
          (Nat.multinomial Finset.univ α : ℝ) := fun α hα ↦ by
      rw [coeff_diagonalLinearFormPow_of_mem_finsuppAntidiag hα]
      have hnorm : ‖(Nat.multinomial Finset.univ α : ℂ)‖ = (Nat.multinomial Finset.univ α : ℝ) := by
        simp
      have hm0 : (Nat.multinomial Finset.univ α : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ α).ne'
      rw [hnorm, sq, mul_div_cancel_right₀ _ hm0]
    rw [Finset.sum_congr rfl hcongr]
    exact_mod_cast sum_multinomial_finsuppAntidiag_eq_pow d k
  rw [← Real.sqrt_sq (polyBombieriNorm_nonneg d k _), hsq, sqrt_pow_eq (by positivity) k]

/-- Fubini–Study norm of `(∑ i, X i) ^ k`. -/
theorem polyFSNorm_diagonalLinearFormPow (d k : ℕ) :
    polyFSNorm d k (diagonalLinearFormPow d k) =
      Real.sqrt (d + 1 : ℝ) ^ k / Real.sqrt ((k + d).choose d : ℝ) := by
  rw [polyFSNorm_def, polyBombieriNorm_diagonalLinearFormPow]

/-- Unit-sphere supremum norm of `(∑ i, X i) ^ k` equals `√(d + 1) ^ k`, attained at the symmetric
diagonal point `z i = 1 / √(d + 1)`. -/
theorem sphereSupNorm_diagonalLinearFormPow (d k : ℕ) :
    sphereSupNorm d (diagonalLinearFormPow d k) = Real.sqrt (d + 1 : ℝ) ^ k := by
  apply le_antisymm
  · rw [← polyBombieriNorm_diagonalLinearFormPow d k]
    exact sphereSupNorm_le_polyBombieriNorm (isHomogeneous_diagonalLinearFormPow d k)
  · set r : ℝ := 1 / Real.sqrt (d + 1 : ℝ)
    set z : Fin (d + 1) → ℂ := fun _ ↦ (r : ℂ)
    have hd_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (d + 1 : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hz_mem : z ∈ ComplexUnitSphere d := by
      rw [mem_ComplexUnitSphere]
      have hnorm : ∀ i : Fin (d + 1), ‖z i‖ ^ 2 = 1 / (d + 1 : ℝ) := fun _ ↦ by
        dsimp only [z, r]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
          Real.sq_sqrt hd_pos.le]
      simp_rw [hnorm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_one_div_cancel hd_pos.ne'
    have heval : ‖MvPolynomial.eval z (diagonalLinearFormPow d k)‖ = Real.sqrt (d + 1 : ℝ) ^ k := by
      rw [diagonalLinearFormPow_def, map_pow, map_sum]
      have hsum : ∑ i : Fin (d + 1), MvPolynomial.eval z (MvPolynomial.X i) =
          (Real.sqrt (d + 1 : ℝ) : ℂ) := by
        simp only [MvPolynomial.eval_X, z, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, r]
        have hsqc : (Real.sqrt (d + 1 : ℝ) : ℂ) * (Real.sqrt (d + 1 : ℝ) : ℂ) = (d + 1 : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt hd_pos.le
        have hne : (Real.sqrt (d + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
        push_cast
        rw [← hsqc, mul_assoc, mul_one_div_cancel hne, mul_one]
      rw [hsum, norm_pow, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
    rw [← heval]
    exact norm_eval_le_sphereSupNorm _ hz_mem

/-- Exact ratio `sphereSupNorm / polyFSNorm = √((k + d).choose d)` on `diagonalLinearFormPow d k`,
demonstrating square-root-of-dimension growth of the $L^\infty / L^2_{\mathrm{FS}}$ ratio. -/
theorem sphereSupNorm_div_polyFSNorm_diagonalLinearFormPow (d k : ℕ) :
    sphereSupNorm d (diagonalLinearFormPow d k) /
      polyFSNorm d k (diagonalLinearFormPow d k) = Real.sqrt ((k + d).choose d : ℝ) := by
  have hd_pos : (0 : ℝ) < Real.sqrt (d + 1 : ℝ) ^ k := pow_pos (Real.sqrt_pos.mpr (by positivity)) k
  rw [sphereSupNorm_diagonalLinearFormPow, polyFSNorm_diagonalLinearFormPow,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hd_pos.ne']

/-- Uniform inscribed-polycircle Cauchy bound: for every degree-$k$ homogeneous polynomial `P` and
every `γ ∈ Finset.univ.finsuppAntidiag k`, `‖P.coeff γ‖ ≤ √(d + 1) ^ k * sphereSupNorm d P`. -/
theorem norm_coeff_le_sqrt_dim_pow_mul_sphereSupNorm {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℂ} (hP : P.IsHomogeneous k)
    {γ : Fin (d + 1) →₀ ℕ}
    (hγ : γ ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    ‖P.coeff γ‖ ≤ Real.sqrt (d + 1 : ℝ) ^ k * sphereSupNorm d P := by
  set r : Fin (d + 1) → ℝ := fun _ ↦ 1 / Real.sqrt (d + 1 : ℝ)
  have hd_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (d + 1 : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hr_nn : ∀ i : Fin (d + 1), 0 ≤ r i := fun _ ↦ by positivity
  have hr_sum : ∑ i : Fin (d + 1), r i ^ 2 = 1 := by
    simp only [r, div_pow, one_pow, Real.sq_sqrt hd_pos.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel hd_pos.ne'
  have hfour := norm_coeff_mul_prod_pow_le_sphereSupNorm hr_nn hr_sum hP hγ
  have hprod : ∏ i : Fin (d + 1), r i ^ γ i = 1 / Real.sqrt (d + 1 : ℝ) ^ k := by
    simp only [r]
    rw [Finset.prod_pow_eq_pow_sum, sum_apply_eq_of_mem_finsuppAntidiag hγ, one_div_pow]
  rw [hprod, mul_one_div, div_le_iff₀ (pow_pos hsqrt_pos k), mul_comm] at hfour
  exact hfour

/-- Existence of a degree-$k$ multi-index with modulus at least `1` for any nonzero integer
homogeneous polynomial of degree `k`. -/
theorem exists_mem_finsuppAntidiag_one_le_norm_coeff_map_intCast {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℤ}
    (hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) (hP0 : P ≠ 0) :
    ∃ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
      1 ≤ ‖(MvPolynomial.map (Int.castRingHom ℂ) P).coeff α‖ := by
  obtain ⟨α, hα_mem⟩ := MvPolynomial.support_nonempty.mpr hP0
  have hne : P.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα_mem
  have hP_hom : P.IsHomogeneous k := (MvPolynomial.mem_homogeneousSubmodule k P).mp hP
  refine ⟨α, mem_finsuppAntidiag_of_isHomogeneous hP_hom hne, ?_⟩
  rw [MvPolynomial.coeff_map, eq_intCast, Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hne

/-- Nonzero integer polynomial Fubini–Study lower bound: for any nonzero degree-$k$ homogeneous
integer polynomial `P`, `((k + d)! : ℝ) ^ (-1 / 2) ≤ polyFSNorm d k (map (Int.castRingHom ℂ) P)`. -/
theorem rpow_neg_half_factorial_le_polyFSNorm_map_intCast {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℤ}
    (hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) (hP0 : P ≠ 0) :
    ((k + d).factorial : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      polyFSNorm d k (MvPolynomial.map (Int.castRingHom ℂ) P) := by
  obtain ⟨α, hα, hcoeff⟩ := exists_mem_finsuppAntidiag_one_le_norm_coeff_map_intCast hP hP0
  set PC := MvPolynomial.map (Int.castRingHom ℂ) P
  have hprod_ge : (1 : ℝ) ≤ ∏ i : Fin (d + 1), ((α i).factorial : ℝ) := by
    exact_mod_cast Finset.one_le_prod fun i _ ↦ Nat.factorial_pos (α i)
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hc_pos : (0 : ℝ) < ((k + d).choose d : ℝ) := Nat.cast_pos.mpr (choose_add_pos d k)
  have hbom_sq : 1 / (k.factorial : ℝ) ≤ polyBombieriNorm d k PC ^ 2 := by
    rw [polyBombieriNorm_sq]
    refine le_trans ?_ (Finset.single_le_sum
      (fun β _ ↦ mul_nonneg (sq_nonneg _) (by positivity)) hα)
    have h1 : (1 : ℝ) ≤ ‖PC.coeff α‖ ^ 2 := by nlinarith
    have hdiv : 1 / (k.factorial : ℝ) ≤
        (∏ i : Fin (d + 1), ((α i).factorial : ℝ)) / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right hprod_ge hk_pos.le
    calc
      1 / (k.factorial : ℝ) = 1 * (1 / (k.factorial : ℝ)) := (one_mul _).symm
      _ ≤ ‖PC.coeff α‖ ^ 2 *
            ((∏ i : Fin (d + 1), ((α i).factorial : ℝ)) / (k.factorial : ℝ)) :=
          mul_le_mul h1 hdiv (by positivity) (sq_nonneg _)
  have hfac_le : (k.factorial : ℝ) * ((k + d).choose d : ℝ) ≤ ((k + d).factorial : ℝ) := by
    have hnat : k.factorial * (k + d).choose d ≤ (k + d).factorial := by
      have hid := Nat.add_choose_mul_factorial_mul_factorial k d
      have hd1 : 1 ≤ d.factorial := Nat.factorial_pos d
      nlinarith
    exact_mod_cast hnat
  have hfs_sq : 1 / ((k + d).factorial : ℝ) ≤ polyFSNorm d k PC ^ 2 := by
    rw [polyFSNorm_sq]
    have hdiv1 : (1 / (k.factorial : ℝ)) / ((k + d).choose d : ℝ) ≤
        polyBombieriNorm d k PC ^ 2 / ((k + d).choose d : ℝ) :=
      div_le_div_of_nonneg_right hbom_sq hc_pos.le
    rw [div_div] at hdiv1
    exact (one_div_le_one_div_of_le (mul_pos hk_pos hc_pos) hfac_le).trans hdiv1
  have hrpow : ((k + d).factorial : ℝ) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (1 / ((k + d).factorial : ℝ)) := by
    have hneg : -(1 / 2 : ℝ) = -((1 : ℝ) / 2) := by ring
    rw [hneg, Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div, Real.sqrt_div zero_le_one,
      Real.sqrt_one, Real.sqrt_eq_rpow]
  rw [hrpow, ← Real.sqrt_sq (polyFSNorm_nonneg d k PC)]
  exact Real.sqrt_le_sqrt hfs_sq

/-- Sharp all-dimension unit-sphere supremum lower bound for nonzero integer homogeneous
polynomials: `(d + 1) ^ (-k / 2) ≤ sphereSupNorm d (map (Int.castRingHom ℂ) P)`. -/
theorem rpow_neg_half_dim_pow_le_sphereSupNorm_map_intCast {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℤ}
    (hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) (hP0 : P ≠ 0) :
    ((d + 1 : ℕ) : ℝ) ^ (-(k : ℝ) / 2) ≤
      sphereSupNorm d (MvPolynomial.map (Int.castRingHom ℂ) P) := by
  obtain ⟨α, hα, hcoeff⟩ := exists_mem_finsuppAntidiag_one_le_norm_coeff_map_intCast hP hP0
  set PC := MvPolynomial.map (Int.castRingHom ℂ) P
  have hPC_hom : PC.IsHomogeneous k :=
    ((MvPolynomial.mem_homogeneousSubmodule k P).mp hP).map (Int.castRingHom ℂ)
  have h1le : 1 ≤ Real.sqrt (d + 1 : ℝ) ^ k * sphereSupNorm d PC :=
    hcoeff.trans (norm_coeff_le_sqrt_dim_pow_mul_sphereSupNorm hPC_hom hα)
  have hd_nn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd_pos : (0 : ℝ) < Real.sqrt (d + 1 : ℝ) ^ k :=
    pow_pos (Real.sqrt_pos.mpr (by positivity)) k
  have hrpow : ((d + 1 : ℕ) : ℝ) ^ (-(k : ℝ) / 2) = 1 / Real.sqrt (d + 1 : ℝ) ^ k := by
    have hneg : -(k : ℝ) / 2 = -((k : ℝ) / 2) := by ring
    have hcast : (d + 1 : ℝ) = ((d + 1 : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hneg, Real.rpow_neg hd_nn, ← Real.pow_sqrt_eq_rpow hd_nn k, hcast, one_div]
  rw [hrpow, div_le_iff₀ hd_pos, mul_comm]
  exact h1le

/-- Nonzero integer polynomial unit-sphere lower bound in low dimensions (`d ≤ 3`, covering
$\mathbb{P}^1$, $\mathbb{P}^2$, and $\mathbb{P}^3$):
`2 ^ (-k) / ((k + d).choose d) ≤ sphereSupNorm d (map (Int.castRingHom ℂ) P)`. -/
theorem two_rpow_neg_div_choose_le_sphereSupNorm_intCast {d k : ℕ} (hd : d ≤ 3)
    {P : MvPolynomial (Fin (d + 1)) ℤ}
    (hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) (hP0 : P ≠ 0) :
    (2 : ℝ) ^ (-(k : ℝ)) / ((k + d).choose d : ℝ) ≤
      sphereSupNorm d (MvPolynomial.map (Int.castRingHom ℂ) P) := by
  have hmain := rpow_neg_half_dim_pow_le_sphereSupNorm_map_intCast hP hP0
  have hd_le4 : ((d + 1 : ℕ) : ℝ) ≤ 4 := by
    have hnat : d + 1 ≤ 4 := by omega
    exact_mod_cast hnat
  have htwo : (2 : ℝ) ^ (-(k : ℝ)) ≤ ((d + 1 : ℕ) : ℝ) ^ (-(k : ℝ) / 2) := by
    have h4 : (2 : ℝ) ^ (-(k : ℝ)) = (4 : ℝ) ^ (-((k : ℝ) / 2)) := by
      have hsq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [hsq, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    have hneg : -(k : ℝ) / 2 = -((k : ℝ) / 2) := by ring
    have h4nn : (0 : ℝ) ≤ 4 := by norm_num
    rw [h4, hneg, Real.rpow_neg h4nn, Real.rpow_neg (Nat.cast_nonneg _)]
    have hpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    exact inv_anti₀ hpos (Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le4 (by positivity))
  have hc1 : (1 : ℝ) ≤ ((k + d).choose d : ℝ) := by
    exact_mod_cast choose_add_pos d k
  have hdiv : (2 : ℝ) ^ (-(k : ℝ)) / ((k + d).choose d : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
    div_le_self (Real.rpow_nonneg (by norm_num) _) hc1
  exact (hdiv.trans htwo).trans hmain

/-- Unconditional $\mathbb{P}^1$ specialization (`d = 1`) of
`two_rpow_neg_div_choose_le_sphereSupNorm_intCast`. -/
theorem two_rpow_neg_div_choose_le_sphereSupNorm_one_intCast {k : ℕ}
    {P : MvPolynomial (Fin 2) ℤ}
    (hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℤ k) (hP0 : P ≠ 0) :
    (2 : ℝ) ^ (-(k : ℝ)) / ((k + 1).choose 1 : ℝ) ≤
      sphereSupNorm 1 (MvPolynomial.map (Int.castRingHom ℂ) P) :=
  two_rpow_neg_div_choose_le_sphereSupNorm_intCast (by decide) hP hP0

end AlgebraicGeometry.Arakelov.AmpleAsymptotics
