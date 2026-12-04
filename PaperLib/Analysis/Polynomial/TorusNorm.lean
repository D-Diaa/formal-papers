module

public import PaperLib.Analysis.Polynomial.Norm

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Multivariate Torus Supremum Norm, Polydisc Maximum Modulus, and Sub-Littlewood Bounds

This module develops the distinguished unit-torus supremum norm, the closed-polydisc Shilov maximum
modulus principle, Cauchy's torus coefficient inequality, and sub-Littlewood modulus lower bounds
for complex multivariate polynomials `MvPolynomial σ ℂ` over an arbitrary variable index type `σ`:

1. **Distinguished unit torus and supremum norm**: `MvPolynomial.unitTorus` and
   `MvPolynomial.torusSupNorm`, algebraic boundedness via the coefficient $\ell^1$ sum
   $\sum_d |c_d|$, complete seminorm/submultiplicativity calculus, functoriality under variable
   renaming (`MvPolynomial.torusSupNorm_rename_le`,
   `MvPolynomial.torusSupNorm_rename_of_injective`), and the univariate embedding bridge
   `MvPolynomial.torusSupNorm_aeval_X` to `Polynomial.circleSupNorm`.
2. **Compact attainment and polydisc maximum modulus**: Tychonoff compactness of
   `MvPolynomial.unitTorus`, attainment of `MvPolynomial.torusSupNorm` on the unit torus
   (`MvPolynomial.exists_forall_norm_eq_one_norm_eval_eq_torusSupNorm`), and the closed-polydisc
   maximum modulus principle `MvPolynomial.norm_eval_le_torusSupNorm_of_forall_norm_le_one` with
   Shilov boundary identity `MvPolynomial.sSup_norm_eval_forall_norm_le_one_eq_torusSupNorm`.
3. **Cauchy's torus coefficient inequality and definiteness**: finite-variable slice induction
   via `MvPolynomial.finSuccEquiv` and variable-support reduction proving
   `MvPolynomial.exists_forall_norm_eq_one_norm_coeff_le_norm_eval`,
   `MvPolynomial.norm_coeff_le_torusSupNorm`, and norm definiteness
   `MvPolynomial.torusSupNorm_eq_zero_iff`.
4. **Multivariate sub-Littlewood polynomials**: `MvPolynomial.IsSubLittlewood` (coefficients in
   `{-1, 0, 1}`), closure properties, unimodular-coefficient and sub-Littlewood lower bounds
   (`MvPolynomial.IsSubLittlewood.one_le_torusSupNorm`,
   `MvPolynomial.IsSubLittlewood.exists_forall_norm_eq_one_one_le_norm_eval`), and nontrivial
   bivariate witnesses and hypothesis-sharpness counterexamples on `MvPolynomial (Fin 2) ℂ`.

## Main declarations

- `MvPolynomial.unitTorus`, `MvPolynomial.unitTorus_def`, `MvPolynomial.mem_unitTorus_iff`,
  `MvPolynomial.unitTorus_nonempty`, `MvPolynomial.isCompact_unitTorus`.
- `MvPolynomial.torusSupNorm`, `MvPolynomial.torusSupNorm_def`, `MvPolynomial.torusSupNorm_nonneg`,
  `MvPolynomial.norm_eval_le_torusSupNorm_of_mem_unitTorus`,
  `MvPolynomial.norm_eval_le_torusSupNorm_of_forall_norm_eq_one`,
  `MvPolynomial.torusSupNorm_le_iff`,
  `MvPolynomial.torusSupNorm_le_sum_norm_coeff`, `MvPolynomial.torusSupNorm_monomial`,
  `MvPolynomial.torusSupNorm_smul`, `MvPolynomial.torusSupNorm_add_le`,
  `MvPolynomial.torusSupNorm_mul_le`, `MvPolynomial.torusSupNorm_rename_le`,
  `MvPolynomial.torusSupNorm_rename_of_injective`, `MvPolynomial.torusSupNorm_aeval_X`.
- `MvPolynomial.isGreatest_torusSupNorm`,
  `MvPolynomial.exists_forall_norm_eq_one_norm_eval_eq_torusSupNorm`,
  `MvPolynomial.norm_eval_le_torusSupNorm_of_forall_norm_le_one`,
  `MvPolynomial.sSup_norm_eval_forall_norm_le_one_eq_torusSupNorm`.
- `MvPolynomial.exists_forall_norm_eq_one_norm_coeff_le_norm_eval`,
  `MvPolynomial.norm_coeff_le_torusSupNorm`, `MvPolynomial.torusSupNorm_eq_zero_iff`,
  `MvPolynomial.torusSupNorm_pos_iff`.
- `MvPolynomial.IsSubLittlewood`, `MvPolynomial.isSubLittlewood_def`,
  `MvPolynomial.isSubLittlewood_iff`, `MvPolynomial.isSubLittlewood_rename`,
  `MvPolynomial.one_le_torusSupNorm_of_exists_one_le_norm_coeff`,
  `MvPolynomial.IsSubLittlewood.one_le_torusSupNorm`,
  `MvPolynomial.IsSubLittlewood.exists_forall_norm_eq_one_one_le_norm_eval`,
  `MvPolynomial.exists_isSubLittlewood_ne_zero`, `MvPolynomial.exists_not_isSubLittlewood`,
  `MvPolynomial.torusSupNorm_X_zero_sub_X_one`, `MvPolynomial.torusSupNorm_zero_lt_one`,
  `MvPolynomial.C_half_ne_zero_and_torusSupNorm_lt_one`.
-/

public section

open scoped Polynomial

namespace MvPolynomial

/-! ### Distinguished Unit Torus and Torus Supremum Norm -/

section UnitTorusAndNorm

/-- The distinguished complex unit torus $\mathbb{T}^\sigma = \{z \in \mathbb{C}^\sigma :
\forall i,\, \|z_i\| = 1\}$ indexed by `σ`. -/
@[expose] def unitTorus (σ : Type*) : Set (σ → ℂ) := {z : σ → ℂ | ∀ i, ‖z i‖ = 1}

/-- Unfolding equation for `MvPolynomial.unitTorus`. -/
theorem unitTorus_def (σ : Type*) : unitTorus σ = {z : σ → ℂ | ∀ i, ‖z i‖ = 1} := rfl

/-- Membership characterization for `MvPolynomial.unitTorus`. -/
@[simp, grind =] theorem mem_unitTorus_iff {σ : Type*} {z : σ → ℂ} :
    z ∈ unitTorus σ ↔ ∀ i, ‖z i‖ = 1 := Iff.rfl

/-- Product-sphere representation of `MvPolynomial.unitTorus`. -/
theorem unitTorus_eq_univ_pi (σ : Type*) :
    unitTorus σ = Set.univ.pi (fun _ : σ ↦ Metric.sphere (0 : ℂ) 1) := by
  ext z; simp [mem_unitTorus_iff]

/-- The constant all-ones tuple belongs to `MvPolynomial.unitTorus`. -/
theorem one_mem_unitTorus (σ : Type*) : (fun _ : σ ↦ (1 : ℂ)) ∈ unitTorus σ := by simp

/-- The distinguished unit torus `MvPolynomial.unitTorus σ` is nonempty for every index type `σ`. -/
theorem unitTorus_nonempty {σ : Type*} : (unitTorus σ).Nonempty := ⟨fun _ ↦ 1, one_mem_unitTorus σ⟩

/-- By Tychonoff's theorem, `MvPolynomial.unitTorus σ` is compact in the product topology on
`σ → ℂ` for every index type `σ`. -/
theorem isCompact_unitTorus {σ : Type*} : IsCompact (unitTorus σ) := by
  rw [unitTorus_eq_univ_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1

/-- The distinguished unit-torus supremum norm
$\|F\|_{\mathbb{T}^\sigma} = \sup_{z \in \mathbb{T}^\sigma} |F(z)|$ of a complex multivariate
polynomial `F : MvPolynomial σ ℂ`. -/
@[expose] noncomputable def torusSupNorm {σ : Type*} (F : MvPolynomial σ ℂ) : ℝ :=
  sSup ((fun z : σ → ℂ ↦ ‖eval z F‖) '' unitTorus σ)

/-- Unfolding equation for `MvPolynomial.torusSupNorm`. -/
theorem torusSupNorm_def {σ : Type*} (F : MvPolynomial σ ℂ) :
    F.torusSupNorm = sSup ((fun z : σ → ℂ ↦ ‖eval z F‖) '' unitTorus σ) := rfl

/-- Triangle-inequality bound on the closed unit polydisc: if `‖w i‖ ≤ 1` for every `i : σ`, then
`‖eval w F‖ ≤ ∑ d ∈ F.support, ‖F.coeff d‖`. -/
theorem norm_eval_le_sum_norm_coeff_of_forall_norm_le_one {σ : Type*} (F : MvPolynomial σ ℂ)
    {w : σ → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖eval w F‖ ≤ ∑ d ∈ F.support, ‖F.coeff d‖ := by
  rw [eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [norm_mul, norm_prod]
  have hprod : ∏ i ∈ d.support, ‖w i ^ d i‖ ≤ ∏ _i ∈ d.support, (1 : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw i)
  rw [Finset.prod_const_one] at hprod
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (mul_one _)

/-- For every index type `σ` and `F : MvPolynomial σ ℂ`, the set of moduli `‖eval z F‖` over
`z ∈ unitTorus σ` is bounded above (by `∑ d ∈ F.support, ‖F.coeff d‖`). -/
theorem bddAbove_image_norm_eval_unitTorus {σ : Type*} (F : MvPolynomial σ ℂ) :
    BddAbove ((fun z : σ → ℂ ↦ ‖eval z F‖) '' unitTorus σ) := by
  refine ⟨∑ d ∈ F.support, ‖F.coeff d‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact norm_eval_le_sum_norm_coeff_of_forall_norm_le_one F fun i ↦ (mem_unitTorus_iff.mp hz i).le

/-- Pointwise evaluation bound on `MvPolynomial.unitTorus` by `MvPolynomial.torusSupNorm`. -/
theorem norm_eval_le_torusSupNorm_of_mem_unitTorus {σ : Type*} {F : MvPolynomial σ ℂ}
    {z : σ → ℂ} (hz : z ∈ unitTorus σ) :
    ‖eval z F‖ ≤ F.torusSupNorm :=
  le_csSup (bddAbove_image_norm_eval_unitTorus F) ⟨z, hz, rfl⟩

/-- Pointwise evaluation bound on tuples of unit-modulus complex numbers by
`MvPolynomial.torusSupNorm`. -/
theorem norm_eval_le_torusSupNorm_of_forall_norm_eq_one {σ : Type*} {F : MvPolynomial σ ℂ}
    {z : σ → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖eval z F‖ ≤ F.torusSupNorm :=
  norm_eval_le_torusSupNorm_of_mem_unitTorus (mem_unitTorus_iff.mpr hz)

/-- The unit-torus supremum norm is nonnegative. -/
theorem torusSupNorm_nonneg {σ : Type*} (F : MvPolynomial σ ℂ) : 0 ≤ F.torusSupNorm :=
  (norm_nonneg (eval (fun _ ↦ 1) F)).trans
    (norm_eval_le_torusSupNorm_of_mem_unitTorus (one_mem_unitTorus σ))

/-- Upper-bound characterization of `MvPolynomial.torusSupNorm`: `F.torusSupNorm ≤ M` if and only
if `‖eval z F‖ ≤ M` for every `z : σ → ℂ` satisfying `∀ i, ‖z i‖ = 1`. -/
theorem torusSupNorm_le_iff {σ : Type*} {F : MvPolynomial σ ℂ} {M : ℝ} :
    F.torusSupNorm ≤ M ↔ ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z F‖ ≤ M := by
  refine ⟨fun h z hz ↦ (norm_eval_le_torusSupNorm_of_forall_norm_eq_one hz).trans h, fun h ↦ ?_⟩
  refine csSup_le (unitTorus_nonempty.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z (mem_unitTorus_iff.mp hz)

/-- Coefficient $\ell^1$ upper bound `F.torusSupNorm ≤ ∑ d ∈ F.support, ‖F.coeff d‖`. -/
theorem torusSupNorm_le_sum_norm_coeff {σ : Type*} (F : MvPolynomial σ ℂ) :
    F.torusSupNorm ≤ ∑ d ∈ F.support, ‖F.coeff d‖ :=
  torusSupNorm_le_iff.mpr fun _ hz ↦
    norm_eval_le_sum_norm_coeff_of_forall_norm_le_one F fun i ↦ (hz i).le

private lemma norm_eval_monomial_of_forall_norm_eq_one {σ : Type*} (d : σ →₀ ℕ) (c : ℂ)
    {z : σ → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖eval z (monomial d c)‖ = ‖c‖ := by
  rw [eval_monomial, norm_mul, Finsupp.prod, norm_prod,
    Finset.prod_eq_one fun i _ ↦ by rw [norm_pow, hz i, one_pow], mul_one]

/-- The zero polynomial has unit-torus supremum norm zero. -/
@[simp, grind =] theorem torusSupNorm_zero {σ : Type*} :
    (0 : MvPolynomial σ ℂ).torusSupNorm = 0 :=
  le_antisymm (torusSupNorm_le_iff.mpr fun _ _ ↦ by simp) (torusSupNorm_nonneg 0)

/-- The unit-torus supremum norm of a monomial equals the modulus of its coefficient. -/
@[simp, grind =] theorem torusSupNorm_monomial {σ : Type*} (d : σ →₀ ℕ) (c : ℂ) :
    (monomial d c).torusSupNorm = ‖c‖ := by
  refine le_antisymm
    (torusSupNorm_le_iff.mpr fun _ hz ↦ (norm_eval_monomial_of_forall_norm_eq_one d c hz).le) ?_
  have h := norm_eval_le_torusSupNorm_of_mem_unitTorus (F := monomial d c) (one_mem_unitTorus σ)
  rwa [norm_eval_monomial_of_forall_norm_eq_one d c (fun _ ↦ norm_one)] at h

/-- The unit-torus supremum norm of a constant polynomial equals the modulus of its scalar. -/
@[simp, grind =] theorem torusSupNorm_C {σ : Type*} (c : ℂ) :
    (C c : MvPolynomial σ ℂ).torusSupNorm = ‖c‖ := by rw [← monomial_zero', torusSupNorm_monomial]

/-- The constant polynomial `1` has unit-torus supremum norm `1`. -/
@[simp, grind =] theorem torusSupNorm_one {σ : Type*} :
    (1 : MvPolynomial σ ℂ).torusSupNorm = 1 := by rw [← C_1, torusSupNorm_C, norm_one]

/-- Every indeterminate `X i` has unit-torus supremum norm `1`. -/
@[simp, grind =] theorem torusSupNorm_X {σ : Type*} (i : σ) :
    (X i : MvPolynomial σ ℂ).torusSupNorm = 1 := by rw [X, torusSupNorm_monomial, norm_one]

/-- Every pure variable power `X i ^ n` has unit-torus supremum norm `1`. -/
@[simp, grind =] theorem torusSupNorm_X_pow {σ : Type*} (i : σ) (n : ℕ) :
    (X i ^ n : MvPolynomial σ ℂ).torusSupNorm = 1 := by
  rw [X_pow_eq_monomial, torusSupNorm_monomial, norm_one]

/-- Negating a polynomial preserves its unit-torus supremum norm. -/
@[simp, grind =] theorem torusSupNorm_neg {σ : Type*} (F : MvPolynomial σ ℂ) :
    (-F).torusSupNorm = F.torusSupNorm :=
  le_antisymm
    (torusSupNorm_le_iff.mpr fun _ hz ↦ by
      simpa using norm_eval_le_torusSupNorm_of_forall_norm_eq_one (F := F) hz)
    (torusSupNorm_le_iff.mpr fun _ hz ↦ by
      simpa using norm_eval_le_torusSupNorm_of_forall_norm_eq_one (F := -F) hz)

/-- Scalar homogeneity of `MvPolynomial.torusSupNorm` over any normed scalar field acting on `ℂ`. -/
theorem torusSupNorm_smul {σ K : Type*} [NormedField K] [NormedAlgebra K ℂ] (c : K)
    (F : MvPolynomial σ ℂ) :
    (c • F).torusSupNorm = ‖c‖ * F.torusSupNorm := by
  have hle : ∀ (a : K) (G : MvPolynomial σ ℂ), (a • G).torusSupNorm ≤ ‖a‖ * G.torusSupNorm :=
    fun a G ↦ torusSupNorm_le_iff.mpr fun z hz ↦ by
      rw [← algebraMap_smul ℂ a G, smul_eq_C_mul, map_mul, eval_C, ← Algebra.smul_def, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_eval_le_torusSupNorm_of_forall_norm_eq_one hz)
        (norm_nonneg a)
  refine le_antisymm (hle c F) ?_
  by_cases hc : c = 0
  · simp [hc]
  · calc
      ‖c‖ * F.torusSupNorm = ‖c‖ * (c⁻¹ • (c • F)).torusSupNorm := by rw [inv_smul_smul₀ hc]
      _ ≤ ‖c‖ * (‖c⁻¹‖ * (c • F).torusSupNorm) :=
        mul_le_mul_of_nonneg_left (hle c⁻¹ (c • F)) (norm_nonneg c)
      _ = (c • F).torusSupNorm := by
        rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

/-- Left multiplication by a constant polynomial scales `torusSupNorm` by the modulus of the
constant. -/
@[simp, grind =] theorem torusSupNorm_C_mul {σ : Type*} (c : ℂ) (F : MvPolynomial σ ℂ) :
    (C c * F).torusSupNorm = ‖c‖ * F.torusSupNorm := by rw [← smul_eq_C_mul, torusSupNorm_smul]

/-- Multiplying by a monomial `monomial d c` scales `torusSupNorm` by `‖c‖`. -/
@[simp, grind =] theorem torusSupNorm_mul_monomial {σ : Type*} (F : MvPolynomial σ ℂ)
    (d : σ →₀ ℕ) (c : ℂ) : (F * monomial d c).torusSupNorm = ‖c‖ * F.torusSupNorm := by
  have hm : monomial d c = C c * monomial d 1 := by simp [C_mul_monomial]
  rw [hm, ← mul_assoc, mul_comm F (C c), mul_assoc, torusSupNorm_C_mul]; congr 1
  refine le_antisymm
    (torusSupNorm_le_iff.mpr fun z hz ↦ by
      rw [map_mul, norm_mul, norm_eval_monomial_of_forall_norm_eq_one d 1 hz, norm_one, mul_one]
      exact norm_eval_le_torusSupNorm_of_forall_norm_eq_one hz)
    (torusSupNorm_le_iff.mpr fun z hz ↦ by
      have h := norm_eval_le_torusSupNorm_of_forall_norm_eq_one (F := F * monomial d 1) hz
      rwa [map_mul, norm_mul, norm_eval_monomial_of_forall_norm_eq_one d 1 hz, norm_one,
        mul_one] at h)

/-- Multiplying by `X i` preserves `MvPolynomial.torusSupNorm`. -/
@[simp, grind =] theorem torusSupNorm_mul_X {σ : Type*} (F : MvPolynomial σ ℂ) (i : σ) :
    (F * X i).torusSupNorm = F.torusSupNorm := by
  rw [X, torusSupNorm_mul_monomial, norm_one, one_mul]

/-- Multiplying by `X i ^ n` preserves `MvPolynomial.torusSupNorm`. -/
@[simp, grind =] theorem torusSupNorm_mul_X_pow {σ : Type*} (F : MvPolynomial σ ℂ) (i : σ)
    (n : ℕ) : (F * X i ^ n).torusSupNorm = F.torusSupNorm := by
  rw [X_pow_eq_monomial, torusSupNorm_mul_monomial, norm_one, one_mul]

/-- Triangle inequality for the unit-torus supremum norm. -/
theorem torusSupNorm_add_le {σ : Type*} (F G : MvPolynomial σ ℂ) :
    (F + G).torusSupNorm ≤ F.torusSupNorm + G.torusSupNorm :=
  torusSupNorm_le_iff.mpr fun _ hz ↦ by
    rw [map_add]; exact (norm_add_le _ _).trans
      (add_le_add (norm_eval_le_torusSupNorm_of_forall_norm_eq_one hz)
        (norm_eval_le_torusSupNorm_of_forall_norm_eq_one hz))

/-- Difference triangle inequality for the unit-torus supremum norm. -/
theorem torusSupNorm_sub_le {σ : Type*} (F G : MvPolynomial σ ℂ) :
    (F - G).torusSupNorm ≤ F.torusSupNorm + G.torusSupNorm := by
  simpa only [sub_eq_add_neg, torusSupNorm_neg] using torusSupNorm_add_le F (-G)

/-- Finite-sum triangle inequality for the unit-torus supremum norm. -/
theorem torusSupNorm_sum_le {σ ι : Type*} (s : Finset ι) (F : ι → MvPolynomial σ ℂ) :
    (∑ i ∈ s, F i).torusSupNorm ≤ ∑ i ∈ s, (F i).torusSupNorm :=
  s.le_sum_of_subadditive torusSupNorm torusSupNorm_zero.le torusSupNorm_add_le F

/-- Submultiplicativity of the unit-torus supremum norm. -/
theorem torusSupNorm_mul_le {σ : Type*} (F G : MvPolynomial σ ℂ) :
    (F * G).torusSupNorm ≤ F.torusSupNorm * G.torusSupNorm :=
  torusSupNorm_le_iff.mpr fun _ hz ↦ by
    rw [map_mul, norm_mul]; exact mul_le_mul (norm_eval_le_torusSupNorm_of_forall_norm_eq_one hz)
      (norm_eval_le_torusSupNorm_of_forall_norm_eq_one hz) (norm_nonneg _) F.torusSupNorm_nonneg

/-- Power submultiplicativity of the unit-torus supremum norm. -/
theorem torusSupNorm_pow_le {σ : Type*} (F : MvPolynomial σ ℂ) (n : ℕ) :
    (F ^ n).torusSupNorm ≤ F.torusSupNorm ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (torusSupNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih F.torusSupNorm_nonneg)

/-- Coefficientwise complex conjugation preserves `MvPolynomial.torusSupNorm`. -/
@[simp, grind =] theorem torusSupNorm_map_starRingEnd {σ : Type*} (F : MvPolynomial σ ℂ) :
    (F.map (starRingEnd ℂ)).torusSupNorm = F.torusSupNorm := by
  have hle : ∀ G : MvPolynomial σ ℂ, (G.map (starRingEnd ℂ)).torusSupNorm ≤ G.torusSupNorm :=
    fun G ↦ torusSupNorm_le_iff.mpr fun z hz ↦ by
      have hev : eval z (G.map (starRingEnd ℂ)) =
          starRingEnd ℂ (eval (fun i ↦ starRingEnd ℂ (z i)) G) := by
        induction G using MvPolynomial.induction_on with
        | C a => simp
        | add P Q hP hQ => simp [hP, hQ]
        | mul_X P i hP => simp [hP]
      rw [hev, Complex.norm_conj]
      exact norm_eval_le_torusSupNorm_of_forall_norm_eq_one fun i ↦ by simp [hz i]
  have hinv : (F.map (starRingEnd ℂ)).map (starRingEnd ℂ) = F := by
    rw [map_map, RingHomCompTriple.comp_eq, map_id]
  exact le_antisymm (hle F) (by simpa [hinv] using hle (F.map (starRingEnd ℂ)))

/-- Renaming variables along any map `f : σ → τ` does not increase `MvPolynomial.torusSupNorm`. -/
theorem torusSupNorm_rename_le {σ τ : Type*} (f : σ → τ) (F : MvPolynomial σ ℂ) :
    (rename f F).torusSupNorm ≤ F.torusSupNorm :=
  torusSupNorm_le_iff.mpr fun w hw ↦ by
    rw [eval_rename]; exact norm_eval_le_torusSupNorm_of_forall_norm_eq_one fun i ↦ hw (f i)

/-- Renaming variables along an injective map `f : σ → τ` preserves `MvPolynomial.torusSupNorm`. -/
theorem torusSupNorm_rename_of_injective {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    (F : MvPolynomial σ ℂ) : (rename f F).torusSupNorm = F.torusSupNorm := by
  refine le_antisymm (torusSupNorm_rename_le f F) (torusSupNorm_le_iff.mpr fun z hz ↦ ?_)
  classical
  let w : τ → ℂ := Function.extend f z (fun _ ↦ 1)
  have hw_comp : w ∘ f = z := funext fun i ↦ hf.extend_apply z (fun _ ↦ 1) i
  have hw_norm : ∀ j : τ, ‖w j‖ = 1 := fun j ↦ by
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj; rw [show w (f i) = z i from hf.extend_apply z (fun _ ↦ 1) i, hz i]
    · rw [show w j = 1 from Function.extend_apply' z (fun _ ↦ 1) j hj, norm_one]
  rw [← hw_comp, ← eval_rename]
  exact norm_eval_le_torusSupNorm_of_forall_norm_eq_one hw_norm

/-- Renaming variables along the coercion of `e : σ ≃ τ` preserves `MvPolynomial.torusSupNorm`. -/
@[simp, grind =] theorem torusSupNorm_rename_equiv {σ τ : Type*} (e : σ ≃ τ)
    (F : MvPolynomial σ ℂ) : (rename ⇑e F).torusSupNorm = F.torusSupNorm :=
  torusSupNorm_rename_of_injective e.injective F

/-- Renaming variables along an equivalence `e : σ ≃ τ` preserves `MvPolynomial.torusSupNorm`. -/
theorem torusSupNorm_renameEquiv {σ τ : Type*} (e : σ ≃ τ)
    (F : MvPolynomial σ ℂ) : (renameEquiv ℂ e F).torusSupNorm = F.torusSupNorm :=
  torusSupNorm_rename_of_injective e.injective F

private lemma eval_polynomial_aeval_X {σ : Type*} (i : σ) (p : ℂ[X]) (w : σ → ℂ) :
    eval w (Polynomial.aeval (X i : MvPolynomial σ ℂ) p) = p.eval (w i) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial k c => simp [Polynomial.aeval_monomial]

/-- Univariate embedding bridge: evaluating `p : ℂ[X]` at a single indeterminate `X i` preserves
the uniform torus/circle norm, `(Polynomial.aeval (X i) p).torusSupNorm = p.circleSupNorm`. -/
@[simp, grind =] theorem torusSupNorm_aeval_X {σ : Type*} (i : σ) (p : ℂ[X]) :
    (Polynomial.aeval (X i : MvPolynomial σ ℂ) p).torusSupNorm = p.circleSupNorm := by
  refine le_antisymm
    (torusSupNorm_le_iff.mpr fun w hw ↦ by
      rw [eval_polynomial_aeval_X]
      exact Polynomial.norm_eval_le_circleSupNorm_of_norm_eq_one (hw i))
    (Polynomial.circleSupNorm_le_iff.mpr fun z hz ↦ ?_)
  classical
  let w : σ → ℂ := fun j ↦ if j = i then z else 1
  have hw : ∀ j, ‖w j‖ = 1 := fun j ↦ by dsimp only [w]; split_ifs <;> simp [hz]
  rw [← show w i = z by simp [w], ← eval_polynomial_aeval_X]
  exact norm_eval_le_torusSupNorm_of_forall_norm_eq_one hw

end UnitTorusAndNorm

/-! ### Compact Attainment and Polydisc Maximum Modulus Principle -/

section CompactAndMaximumModulus

/-- On the compact distinguished torus `unitTorus σ`, `‖eval z F‖` attains `F.torusSupNorm` as a
greatest element. -/
theorem isGreatest_torusSupNorm {σ : Type*} (F : MvPolynomial σ ℂ) :
    IsGreatest ((fun z : σ → ℂ ↦ ‖eval z F‖) '' unitTorus σ) F.torusSupNorm := by
  have hcomp : IsCompact ((fun z : σ → ℂ ↦ ‖eval z F‖) '' unitTorus σ) :=
    isCompact_unitTorus.image (continuous_eval F).norm
  exact ⟨hcomp.sSup_mem (unitTorus_nonempty.image _), fun _ hy ↦ le_csSup hcomp.bddAbove hy⟩

/-- Every complex multivariate polynomial attains its torus supremum norm at a point of
`MvPolynomial.unitTorus σ`. -/
theorem exists_mem_unitTorus_norm_eval_eq_torusSupNorm {σ : Type*} (F : MvPolynomial σ ℂ) :
    ∃ z ∈ unitTorus σ, ‖eval z F‖ = F.torusSupNorm := F.isGreatest_torusSupNorm.1

/-- Every complex multivariate polynomial attains its torus supremum norm at some tuple
`z : σ → ℂ` with `∀ i, ‖z i‖ = 1`. -/
theorem exists_forall_norm_eq_one_norm_eval_eq_torusSupNorm {σ : Type*} (F : MvPolynomial σ ℂ) :
    ∃ z : σ → ℂ, (∀ i, ‖z i‖ = 1) ∧ ‖eval z F‖ = F.torusSupNorm :=
  let ⟨z, hz, heq⟩ := F.exists_mem_unitTorus_norm_eval_eq_torusSupNorm
  ⟨z, mem_unitTorus_iff.mp hz, heq⟩

private lemma eval_aeval_cons_C_X {n : ℕ} (z₀ : ℂ) (u : Fin n → ℂ)
    (F : MvPolynomial (Fin (n + 1)) ℂ) :
    eval u (aeval (Fin.cons (C z₀ : MvPolynomial (Fin n) ℂ) X) F) = eval (Fin.cons z₀ u) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, map_mul, hP, map_mul, aeval_X, eval_X]
    exact congrArg _ (Fin.cases (by simp) (fun _ ↦ by simp) i)

private lemma norm_eval_le_torusSupNorm_fin :
    ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℂ) {w : Fin n → ℂ},
      (∀ i, ‖w i‖ ≤ 1) → ‖eval w F‖ ≤ F.torusSupNorm := by
  intro n; induction n with
  | zero => intro F _ _; obtain ⟨c, rfl⟩ := C_surjective (Fin 0) F; simp
  | succ n ih =>
    intro F w hw
    let w' : Fin n → ℂ := Fin.tail w
    let q : ℂ[X] := (finSuccEquiv ℂ n F).map (eval w')
    obtain ⟨z₀, hz₀, hq_eq⟩ := q.exists_norm_eq_one_norm_eval_eq_circleSupNorm
    let G : MvPolynomial (Fin n) ℂ := aeval (Fin.cons (C z₀ : MvPolynomial (Fin n) ℂ) X) F
    have hG_norm : G.torusSupNorm ≤ F.torusSupNorm :=
      torusSupNorm_le_iff.mpr fun z' hz' ↦ by
        rw [eval_aeval_cons_C_X]
        exact norm_eval_le_torusSupNorm_of_forall_norm_eq_one (Fin.cases hz₀ hz')
    calc
      ‖eval w F‖ = ‖eval (Fin.cons (w 0) w') F‖ := by rw [Fin.cons_self_tail w]
      _ = ‖q.eval (w 0)‖ := by rw [eval_eq_eval_mv_eval']
      _ ≤ q.circleSupNorm := Polynomial.norm_eval_le_circleSupNorm_of_norm_le_one (hw 0)
      _ = ‖q.eval z₀‖ := hq_eq.symm
      _ = ‖eval (Fin.cons z₀ w') F‖ := by rw [eval_eq_eval_mv_eval']
      _ = ‖eval w' G‖ := by rw [eval_aeval_cons_C_X]
      _ ≤ G.torusSupNorm := ih G fun j ↦ hw j.succ
      _ ≤ F.torusSupNorm := hG_norm

/-- **Polydisc Shilov maximum modulus principle**: for every index type `σ`, polynomial
`F : MvPolynomial σ ℂ`, and point `w : σ → ℂ` in the closed unit polydisc (`∀ i, ‖w i‖ ≤ 1`),
`‖eval w F‖ ≤ F.torusSupNorm`. -/
theorem norm_eval_le_torusSupNorm_of_forall_norm_le_one {σ : Type*} {F : MvPolynomial σ ℂ}
    {w : σ → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) : ‖eval w F‖ ≤ F.torusSupNorm := by
  classical
  have hmem : F ∈ (rename ((↑) : F.vars → σ)).range := by
    rw [← supported_eq_range_rename]; exact F.mem_supported_vars
  obtain ⟨F₀, hF₀⟩ := hmem
  let e : F.vars ≃ Fin (Fintype.card F.vars) := Fintype.equivFin F.vars
  let f : Fin (Fintype.card F.vars) → σ := ((↑) : F.vars → σ) ∘ e.symm
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  let F₁ : MvPolynomial (Fin (Fintype.card F.vars)) ℂ := rename e F₀
  have hF₁ : rename f F₁ = F := by
    dsimp only [f, F₁]
    rw [rename_rename, show (Subtype.val ∘ ⇑e.symm) ∘ ⇑e = Subtype.val by ext; simp]; exact hF₀
  rw [← hF₁, eval_rename, torusSupNorm_rename_of_injective hf]
  exact norm_eval_le_torusSupNorm_fin _ F₁ fun k ↦ hw (f k)

/-- The supremum of `‖eval w F‖` over the entire closed unit polydisc `{w : σ → ℂ | ∀ i, ‖w i‖ ≤ 1}`
coincides with the distinguished-boundary supremum `F.torusSupNorm`. -/
theorem sSup_norm_eval_forall_norm_le_one_eq_torusSupNorm {σ : Type*} (F : MvPolynomial σ ℂ) :
    sSup ((fun w : σ → ℂ ↦ ‖eval w F‖) '' {w : σ → ℂ | ∀ i, ‖w i‖ ≤ 1}) = F.torusSupNorm := by
  have hne : ({w : σ → ℂ | ∀ i, ‖w i‖ ≤ 1}).Nonempty := ⟨0, by simp⟩
  have hbdd : BddAbove ((fun w : σ → ℂ ↦ ‖eval w F‖) '' {w : σ → ℂ | ∀ i, ‖w i‖ ≤ 1}) :=
    ⟨∑ d ∈ F.support, ‖F.coeff d‖, fun _ ⟨w, hw, h⟩ ↦
      h ▸ norm_eval_le_sum_norm_coeff_of_forall_norm_le_one F hw⟩
  refine le_antisymm (csSup_le (hne.image _) fun _ ⟨_, hw, h⟩ ↦
    h ▸ norm_eval_le_torusSupNorm_of_forall_norm_le_one hw) ?_
  exact csSup_le_csSup hbdd (unitTorus_nonempty.image _)
    (Set.image_mono fun _ hz i ↦ (mem_unitTorus_iff.mp hz i).le)

end CompactAndMaximumModulus

/-! ### Cauchy's Torus Coefficient Inequality and Definiteness -/

section CauchyInequality

private lemma exists_forall_norm_eq_one_norm_coeff_le_norm_eval_fin :
    ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℂ) (d : Fin n →₀ ℕ),
      ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) ∧ ‖F.coeff d‖ ≤ ‖eval z F‖ := by
  intro n; induction n with
  | zero =>
    intro F d; obtain ⟨c, rfl⟩ := C_surjective (Fin 0) F
    rw [Subsingleton.elim d 0]; exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | succ n ih =>
    intro F d
    let A : MvPolynomial (Fin n) ℂ := (finSuccEquiv ℂ n F).coeff (d 0)
    have hcoeff : F.coeff d = A.coeff d.tail := by
      have h := finSuccEquiv_coeff_coeff d.tail F (d 0); rw [Finsupp.cons_tail] at h; exact h.symm
    obtain ⟨z', hz', hA⟩ := ih A d.tail
    let q : ℂ[X] := (finSuccEquiv ℂ n F).map (eval z')
    obtain ⟨z₀, hz₀_mem, hq_max⟩ := q.exists_mem_sphere_norm_eval_eq_circleSupNorm
    refine ⟨Fin.cons z₀ z', Fin.cases (mem_sphere_zero_iff_norm.mp hz₀_mem) hz', ?_⟩
    calc
      ‖F.coeff d‖ = ‖A.coeff d.tail‖ := by rw [hcoeff]
      _ ≤ ‖eval z' A‖ := hA
      _ = ‖q.coeff (d 0)‖ := by rw [Polynomial.coeff_map]
      _ ≤ q.circleSupNorm := q.norm_coeff_le_circleSupNorm (d 0)
      _ = ‖q.eval z₀‖ := hq_max.symm
      _ = ‖eval (Fin.cons z₀ z') F‖ := by rw [eval_eq_eval_mv_eval']

/-- Pointwise Cauchy torus bound: for every index type `σ`, polynomial `F : MvPolynomial σ ℂ`,
and multi-index `d : σ →₀ ℕ`, there exists `z : σ → ℂ` with `∀ i, ‖z i‖ = 1` and
`‖F.coeff d‖ ≤ ‖eval z F‖`. -/
theorem exists_forall_norm_eq_one_norm_coeff_le_norm_eval {σ : Type*} (F : MvPolynomial σ ℂ)
    (d : σ →₀ ℕ) : ∃ z : σ → ℂ, (∀ i, ‖z i‖ = 1) ∧ ‖F.coeff d‖ ≤ ‖eval z F‖ := by
  classical
  let s : Finset σ := F.vars ∪ d.support
  have hmem : F ∈ (rename ((↑) : s → σ)).range := by
    rw [← supported_eq_range_rename, mem_supported]
    exact Finset.coe_subset.mpr Finset.subset_union_left
  obtain ⟨F₀, hF₀⟩ := hmem
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let f : Fin (Fintype.card s) → σ := ((↑) : s → σ) ∘ e.symm
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  let F₁ : MvPolynomial (Fin (Fintype.card s)) ℂ := rename e F₀
  have hF₁ : rename f F₁ = F := by
    dsimp only [f, F₁]
    rw [rename_rename, show (Subtype.val ∘ ⇑e.symm) ∘ ⇑e = Subtype.val by ext; simp]; exact hF₀
  let d₁ : Fin (Fintype.card s) →₀ ℕ := d.comapDomain f hf.injOn
  have hd_supp : (d.support : Set σ) ⊆ Set.range f := fun i hi ↦
    ⟨e ⟨i, Finset.mem_union_right _ hi⟩, by simp [f]⟩
  have hd_map : d₁.mapDomain f = d := Finsupp.mapDomain_comapDomain f hf d hd_supp
  obtain ⟨z₁, hz₁, hle₁⟩ := exists_forall_norm_eq_one_norm_coeff_le_norm_eval_fin _ F₁ d₁
  let z : σ → ℂ := Function.extend f z₁ (fun _ ↦ 1)
  have hz_comp : z ∘ f = z₁ := funext fun k ↦ hf.extend_apply z₁ (fun _ ↦ 1) k
  have hz_norm : ∀ i : σ, ‖z i‖ = 1 := fun i ↦ by
    by_cases hi : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := hi; rw [show z (f k) = z₁ k from hf.extend_apply z₁ (fun _ ↦ 1) k, hz₁ k]
    · rw [show z i = 1 from Function.extend_apply' z₁ (fun _ ↦ 1) i hi, norm_one]
  refine ⟨z, hz_norm, ?_⟩
  rw [← hF₁, ← hd_map, coeff_rename_mapDomain f hf F₁ d₁, eval_rename, hz_comp]; exact hle₁

/-- **Cauchy's torus coefficient inequality**: for every index type `σ`, polynomial
`F : MvPolynomial σ ℂ`, and multi-index `d : σ →₀ ℕ`, `‖F.coeff d‖ ≤ F.torusSupNorm`. -/
theorem norm_coeff_le_torusSupNorm {σ : Type*} (F : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    ‖F.coeff d‖ ≤ F.torusSupNorm :=
  let ⟨_, hz, hle⟩ := exists_forall_norm_eq_one_norm_coeff_le_norm_eval F d
  hle.trans (norm_eval_le_torusSupNorm_of_forall_norm_eq_one hz)

/-- **Definiteness of the torus supremum norm**: `F.torusSupNorm = 0` if and only if `F = 0`. -/
@[simp, grind =] theorem torusSupNorm_eq_zero_iff {σ : Type*} (F : MvPolynomial σ ℂ) :
    F.torusSupNorm = 0 ↔ F = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ torusSupNorm_zero⟩
  ext d
  simpa using norm_eq_zero.mp
    (le_antisymm ((norm_coeff_le_torusSupNorm F d).trans_eq h) (norm_nonneg _))

/-- The unit-torus supremum norm is strictly positive if and only if the polynomial is nonzero. -/
theorem torusSupNorm_pos_iff {σ : Type*} {F : MvPolynomial σ ℂ} :
    0 < F.torusSupNorm ↔ F ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, torusSupNorm_eq_zero_iff]
  exact ⟨And.right, fun h ↦ ⟨F.torusSupNorm_nonneg, h⟩⟩

end CauchyInequality

/-! ### Multivariate Sub-Littlewood Polynomials and Modulus Lower Bounds -/

section SubLittlewood

/-- A complex multivariate polynomial `F : MvPolynomial σ ℂ` is **sub-Littlewood** if every
monomial coefficient lies in `{-1, 0, 1}`. -/
@[expose] def IsSubLittlewood {σ : Type*} (F : MvPolynomial σ ℂ) : Prop :=
  ∀ d : σ →₀ ℕ, F.coeff d = -1 ∨ F.coeff d = 0 ∨ F.coeff d = 1

/-- Unfolding equation for `MvPolynomial.IsSubLittlewood`. -/
theorem isSubLittlewood_def {σ : Type*} (F : MvPolynomial σ ℂ) :
    F.IsSubLittlewood ↔ ∀ d : σ →₀ ℕ, F.coeff d = -1 ∨ F.coeff d = 0 ∨ F.coeff d = 1 := Iff.rfl

/-- Coefficient characterization of `MvPolynomial.IsSubLittlewood`. -/
theorem isSubLittlewood_iff {σ : Type*} {F : MvPolynomial σ ℂ} :
    F.IsSubLittlewood ↔ ∀ d : σ →₀ ℕ, F.coeff d = -1 ∨ F.coeff d = 0 ∨ F.coeff d = 1 := Iff.rfl

/-- The zero polynomial is sub-Littlewood. -/
theorem isSubLittlewood_zero {σ : Type*} : (0 : MvPolynomial σ ℂ).IsSubLittlewood :=
  fun _ ↦ Or.inr (Or.inl (by simp))

/-- The constant polynomial `1` is sub-Littlewood. -/
theorem isSubLittlewood_one {σ : Type*} : (1 : MvPolynomial σ ℂ).IsSubLittlewood := fun d ↦ by
  classical rw [coeff_one]; split_ifs <;> simp

/-- Negation preserves `MvPolynomial.IsSubLittlewood`. -/
theorem IsSubLittlewood.neg {σ : Type*} {F : MvPolynomial σ ℂ} (hF : F.IsSubLittlewood) :
    (-F).IsSubLittlewood := fun d ↦ by rw [coeff_neg]; rcases hF d with h | h | h <;> simp [h]

/-- Negation invariance of `MvPolynomial.IsSubLittlewood`. -/
theorem isSubLittlewood_neg_iff {σ : Type*} {F : MvPolynomial σ ℂ} :
    (-F).IsSubLittlewood ↔ F.IsSubLittlewood :=
  ⟨fun h ↦ neg_neg F ▸ h.neg, IsSubLittlewood.neg⟩

/-- Every indeterminate `X i` is sub-Littlewood. -/
theorem isSubLittlewood_X {σ : Type*} (i : σ) : (X i : MvPolynomial σ ℂ).IsSubLittlewood :=
  fun d ↦ by classical rw [X, coeff_monomial]; split_ifs <;> simp

/-- Every unit-coefficient monomial `monomial d 1` is sub-Littlewood. -/
theorem isSubLittlewood_monomial_one {σ : Type*} (d : σ →₀ ℕ) :
    (monomial d (1 : ℂ)).IsSubLittlewood := fun m ↦ by
  classical rw [coeff_monomial]; split_ifs <;> simp

/-- Variable renaming along an injective map `f : σ → τ` preserves
`MvPolynomial.IsSubLittlewood`. -/
theorem isSubLittlewood_rename {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {F : MvPolynomial σ ℂ} (hF : F.IsSubLittlewood) : (rename f F).IsSubLittlewood := fun d ↦ by
  by_cases hd : ∃ a : σ →₀ ℕ, a.mapDomain f = d
  · obtain ⟨a, rfl⟩ := hd; rw [coeff_rename_mapDomain f hf F a]; exact hF a
  · exact Or.inr (Or.inl (coeff_rename_eq_zero f F d fun a ha ↦ (hd ⟨a, ha⟩).elim))

/-- Variable renaming along an injective map `f : σ → τ` preserves and reflects
`MvPolynomial.IsSubLittlewood`. -/
theorem isSubLittlewood_rename_iff {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {F : MvPolynomial σ ℂ} : (rename f F).IsSubLittlewood ↔ F.IsSubLittlewood :=
  ⟨fun h a ↦ by simpa only [coeff_rename_mapDomain f hf F a] using h (a.mapDomain f),
    isSubLittlewood_rename hf⟩

/-- Every coefficient of a sub-Littlewood polynomial has modulus at most `1`. -/
theorem IsSubLittlewood.norm_coeff_le_one {σ : Type*} {F : MvPolynomial σ ℂ}
    (hL : F.IsSubLittlewood) (d : σ →₀ ℕ) : ‖F.coeff d‖ ≤ 1 := by
  rcases hL d with h | h | h <;> simp [h]

/-- Every nonzero coefficient of a sub-Littlewood polynomial has modulus equal to `1`. -/
theorem IsSubLittlewood.norm_coeff_eq_one_of_ne_zero {σ : Type*} {F : MvPolynomial σ ℂ}
    (hL : F.IsSubLittlewood) {d : σ →₀ ℕ} (hd : F.coeff d ≠ 0) : ‖F.coeff d‖ = 1 := by
  rcases hL d with h | h | h; · simp [h]
  · exact absurd h hd
  · simp [h]

/-- Every nonzero sub-Littlewood polynomial has at least one coefficient of modulus `1`. -/
theorem IsSubLittlewood.exists_norm_coeff_eq_one {σ : Type*} {F : MvPolynomial σ ℂ}
    (hL : F.IsSubLittlewood) (hF : F ≠ 0) : ∃ d : σ →₀ ℕ, ‖F.coeff d‖ = 1 :=
  let ⟨d, hd⟩ := support_nonempty.mpr hF
  ⟨d, hL.norm_coeff_eq_one_of_ne_zero (mem_support_iff.mp hd)⟩

/-- General large-coefficient torus lower bound: if `F` has at least one coefficient of modulus
at least `1`, then `1 ≤ F.torusSupNorm`. -/
theorem one_le_torusSupNorm_of_exists_one_le_norm_coeff {σ : Type*} {F : MvPolynomial σ ℂ}
    (h : ∃ d : σ →₀ ℕ, 1 ≤ ‖F.coeff d‖) : 1 ≤ F.torusSupNorm :=
  let ⟨d, hd⟩ := h; hd.trans (norm_coeff_le_torusSupNorm F d)

/-- Pointwise evaluation form of `one_le_torusSupNorm_of_exists_one_le_norm_coeff`: if `F` has at
least one coefficient of modulus at least `1`, there exists `z : σ → ℂ` on the distinguished torus
(`∀ i, ‖z i‖ = 1`) with `1 ≤ ‖eval z F‖`. -/
theorem exists_forall_norm_eq_one_one_le_norm_eval_of_exists_one_le_norm_coeff {σ : Type*}
    {F : MvPolynomial σ ℂ} (h : ∃ d : σ →₀ ℕ, 1 ≤ ‖F.coeff d‖) :
    ∃ z : σ → ℂ, (∀ i, ‖z i‖ = 1) ∧ 1 ≤ ‖eval z F‖ :=
  let ⟨d, hd⟩ := h
  let ⟨z, hz, hle⟩ := exists_forall_norm_eq_one_norm_coeff_le_norm_eval F d
  ⟨z, hz, hd.trans hle⟩

/-- **Sub-Littlewood torus lower bound**: every nonzero sub-Littlewood polynomial
`F : MvPolynomial σ ℂ` satisfies `1 ≤ F.torusSupNorm`. -/
theorem IsSubLittlewood.one_le_torusSupNorm {σ : Type*} {F : MvPolynomial σ ℂ}
    (hL : F.IsSubLittlewood) (hF : F ≠ 0) : 1 ≤ F.torusSupNorm :=
  let ⟨d, hd⟩ := hL.exists_norm_coeff_eq_one hF
  one_le_torusSupNorm_of_exists_one_le_norm_coeff ⟨d, hd.ge⟩

/-- **Sub-Littlewood torus attainment lower bound**: for every nonzero sub-Littlewood polynomial
`F : MvPolynomial σ ℂ`, there exists `z : σ → ℂ` with `∀ i, ‖z i‖ = 1` and `1 ≤ ‖eval z F‖`. -/
theorem IsSubLittlewood.exists_forall_norm_eq_one_one_le_norm_eval {σ : Type*}
    {F : MvPolynomial σ ℂ} (hL : F.IsSubLittlewood) (hF : F ≠ 0) :
    ∃ z : σ → ℂ, (∀ i, ‖z i‖ = 1) ∧ 1 ≤ ‖eval z F‖ :=
  let ⟨d, hd⟩ := hL.exists_norm_coeff_eq_one hF
  exists_forall_norm_eq_one_one_le_norm_eval_of_exists_one_le_norm_coeff ⟨d, hd.ge⟩

/-! ### Bivariate Non-Vacuity and Hypothesis-Sharpness Witnesses -/

private lemma isSubLittlewood_X_zero_sub_X_one :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℂ).IsSubLittlewood := fun d ↦ by
  have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h ↦ by
    simpa using Finsupp.ext_iff.mp h 0
  rw [coeff_sub, X, X, coeff_monomial, coeff_monomial]
  by_cases hd0 : Finsupp.single (0 : Fin 2) 1 = d
  · subst hd0; simp [h01.symm]
  · by_cases hd1 : Finsupp.single (1 : Fin 2) 1 = d
    · subst hd1; simp [h01]
    · simp [hd0, hd1]

private lemma X_zero_sub_X_one_ne_zero : (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun P : MvPolynomial (Fin 2) ℂ ↦ P.coeff (Finsupp.single 0 1)) h
  have h10 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := fun heq ↦ by
    simpa using Finsupp.ext_iff.mp heq 0
  simp only [coeff_sub, X, coeff_monomial, ite_true, ite_eq_right h10, sub_zero] at hc
  exact one_ne_zero (hc : (1 : ℂ) = 0)

/-- Positive non-vacuity witness on `MvPolynomial (Fin 2) ℂ`: `X 0 - X 1` is nonzero and
sub-Littlewood. -/
theorem exists_isSubLittlewood_ne_zero :
    ∃ F : MvPolynomial (Fin 2) ℂ, F ≠ 0 ∧ F.IsSubLittlewood :=
  ⟨X 0 - X 1, X_zero_sub_X_one_ne_zero, isSubLittlewood_X_zero_sub_X_one⟩

/-- Exact bivariate torus norm computation: `(X 0 - X 1 : MvPolynomial (Fin 2) ℂ).torusSupNorm = 2`,
strictly exceeding `1`. -/
theorem torusSupNorm_X_zero_sub_X_one :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℂ).torusSupNorm = 2 := by
  refine le_antisymm ((torusSupNorm_sub_le _ _).trans_eq (by norm_num [torusSupNorm_X])) ?_
  let z : Fin 2 → ℂ := Fin.cons 1 (fun _ ↦ -1)
  have hz : ∀ i : Fin 2, ‖z i‖ = 1 := fun i ↦ by fin_cases i <;> simp [z]
  have hle := norm_eval_le_torusSupNorm_of_forall_norm_eq_one
    (F := (X 0 - X 1 : MvPolynomial (Fin 2) ℂ)) hz
  have heval : eval z (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) = 2 := by simp [z]; norm_num
  rw [heval] at hle; norm_num at hle; exact hle

/-- Negative witness on `MvPolynomial (Fin 2) ℂ`: `C 2 * X 0` is not sub-Littlewood. -/
theorem exists_not_isSubLittlewood :
    ∃ F : MvPolynomial (Fin 2) ℂ, ¬ F.IsSubLittlewood := by
  refine ⟨C 2 * X 0, fun h ↦ ?_⟩
  have hc := h (Finsupp.single 0 1)
  rw [X, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl] at hc
  rcases hc with h2 | h2 | h2 <;> norm_num at h2

/-- Sharpness of the `F ≠ 0` hypothesis in `IsSubLittlewood.one_le_torusSupNorm`: the zero
polynomial in `MvPolynomial (Fin 2) ℂ` is sub-Littlewood yet has `torusSupNorm = 0 < 1`. -/
theorem torusSupNorm_zero_lt_one :
    (0 : MvPolynomial (Fin 2) ℂ).IsSubLittlewood ∧
      (0 : MvPolynomial (Fin 2) ℂ).torusSupNorm < 1 :=
  ⟨isSubLittlewood_zero, by simp⟩

/-- Sharpness of the `IsSubLittlewood` hypothesis in `IsSubLittlewood.one_le_torusSupNorm`:
`C (1 / 2) : MvPolynomial (Fin 2) ℂ` is nonzero yet has `torusSupNorm = 1 / 2 < 1`. -/
theorem C_half_ne_zero_and_torusSupNorm_lt_one :
    (C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) ≠ 0 ∧
      (C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ).torusSupNorm < 1 := by
  refine ⟨fun h ↦ ?_, by rw [torusSupNorm_C]; norm_num⟩
  have hc := congrArg (fun P : MvPolynomial (Fin 2) ℂ ↦ P.coeff 0) h
  simp at hc

end SubLittlewood

end MvPolynomial
