module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliAverage
public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellAlgebra
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Vanishing Ideals, Principal Generators, and Asymptotic Roots in `ℂ[z, w]`

Provides the algebraic and complex-analytic foundations for the curve obstruction in
Bharali–Stensønes bivariate bumping:

1. **`mvPolyFin2Equiv`**: the `ℂ`-algebra isomorphism
   `MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] (Polynomial ℂ)[X]` together with exact double-coefficient,
   degree, evaluation, and homogeneous-component formulas.
2. **Primality & principal generation (`exists_principal_gen_of_prime_mvPolyFin2`)**: any nonzero
   vanishing ideal `I` of a nonconstant analytic curve `f : ball 0 r → ℂ²` is prime and either
   `I = Ideal.span {X 1 - C c₁}` (vertical slice) or `I = Ideal.span {g}` with `g` irreducible,
   `1 ≤ (mvPolyFin2Equiv g).natDegree`, and a Bézout separability identity
   `u_sep * G + v_sep * G.derivative = C s_sep` (`s_sep ≠ 0`), proved via Gauss's Lemma over
   `FractionRing (Polynomial ℂ)`.
3. **Minimum-modulus root continuity (`exists_root_near_of_poly_tendsto`)**: elementary maximum-
   modulus proof (no Rouché/winding numbers) that roots persist under polynomial perturbations.
4. **Asymptotic harmonic lines**: roots of the top homogeneous component of `g` (including
   `![1, 0]` if `g_d(1, 0) = 0`, or the vertical slice case) yield harmonic complex lines for `P`.
-/

@[expose] public section

open Filter Metric Set Polynomial
open scoped BigOperators ComplexConjugate ContDiff Topology Polynomial

namespace Complex

section MvPolyFin2Equiv

/-- The forward `ℂ`-algebra map `ℂ[X₀, X₁] →ₐ[ℂ] (ℂ[X₁])[X₀]`. -/
noncomputable def mvPolyFin2ToPoly : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] (Polynomial ℂ)[X] :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X]

/-- The inverse `ℂ`-algebra map `(ℂ[X₁])[X₀] →ₐ[ℂ] ℂ[X₀, X₁]`. -/
noncomputable def polyToMvPolyFin2 : (Polynomial ℂ)[X] →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X 1)) (MvPolynomial.X 0)
    (fun _ ↦ Commute.all _ _)

/-- The `ℂ`-algebra equivalence `MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] (Polynomial ℂ)[X]`. -/
noncomputable def mvPolyFin2Equiv : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] (Polynomial ℂ)[X] :=
  AlgEquiv.ofAlgHom mvPolyFin2ToPoly polyToMvPolyFin2
    (by
      apply Polynomial.algHom_ext'
      · apply Polynomial.algHom_ext
        simp [mvPolyFin2ToPoly, polyToMvPolyFin2]
      · simp [mvPolyFin2ToPoly, polyToMvPolyFin2])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [mvPolyFin2ToPoly, polyToMvPolyFin2])

@[simp] theorem mvPolyFin2Equiv_X_zero :
    mvPolyFin2Equiv (MvPolynomial.X 0) = (Polynomial.X : (Polynomial ℂ)[X]) := by
  simp [mvPolyFin2Equiv, mvPolyFin2ToPoly]

@[simp] theorem mvPolyFin2Equiv_X_one :
    mvPolyFin2Equiv (MvPolynomial.X 1) = Polynomial.C (Polynomial.X : Polynomial ℂ) := by
  simp [mvPolyFin2Equiv, mvPolyFin2ToPoly]

@[simp] theorem mvPolyFin2Equiv_C (c : ℂ) :
    mvPolyFin2Equiv (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  change mvPolyFin2ToPoly (MvPolynomial.C c) = Polynomial.C (Polynomial.C c)
  rw [mvPolyFin2ToPoly, MvPolynomial.aeval_C]
  rfl

@[simp] theorem mvPolyFin2Equiv_symm_X :
    mvPolyFin2Equiv.symm (Polynomial.X : (Polynomial ℂ)[X]) = MvPolynomial.X 0 := by
  simp [mvPolyFin2Equiv, polyToMvPolyFin2]

@[simp] theorem mvPolyFin2Equiv_symm_C (p : Polynomial ℂ) :
    mvPolyFin2Equiv.symm (Polynomial.C p) = Polynomial.aeval (MvPolynomial.X 1) p := by
  simp [mvPolyFin2Equiv, polyToMvPolyFin2]

/-- Double exponent tuple `(i, j)` as a `Fin 2 →₀ ℕ`. -/
noncomputable def fin2Deg (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i, j]

@[simp] theorem fin2Deg_zero (i j : ℕ) : fin2Deg i j 0 = i := rfl

@[simp] theorem fin2Deg_one (i j : ℕ) : fin2Deg i j 1 = j := rfl

theorem fin2Deg_eq_single_add (i j : ℕ) :
    fin2Deg i j = Finsupp.single 0 i + Finsupp.single 1 j := by
  ext k; fin_cases k <;> simp [fin2Deg]

theorem fin2Deg_eq_iff (d : Fin 2 →₀ ℕ) : d = fin2Deg (d 0) (d 1) := by
  ext k; fin_cases k <;> simp [fin2Deg]

theorem mvPolyFin2Equiv_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) :
    mvPolyFin2Equiv (MvPolynomial.monomial d c) =
      Polynomial.C (Polynomial.C c * Polynomial.X ^ (d 1)) * Polynomial.X ^ (d 0) := by
  have hm : MvPolynomial.monomial d c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    ring
  rw [hm, map_mul, map_mul, map_pow, map_pow, mvPolyFin2Equiv_C, mvPolyFin2Equiv_X_zero,
    mvPolyFin2Equiv_X_one, ← Polynomial.C_pow]
  calc Polynomial.C (Polynomial.C c) * Polynomial.X ^ d 0 * Polynomial.C (Polynomial.X ^ d 1)
      = (Polynomial.C (Polynomial.C c) * Polynomial.C (Polynomial.X ^ d 1)) *
          Polynomial.X ^ d 0 := by ring
    _ = Polynomial.C (Polynomial.C c * Polynomial.X ^ d 1) * Polynomial.X ^ d 0 := by
          rw [← Polynomial.C_mul]

/-- Exact double-coefficient extraction through `mvPolyFin2Equiv`. -/
theorem coeff_coeff_mvPolyFin2Equiv (g : MvPolynomial (Fin 2) ℂ) (i j : ℕ) :
    ((mvPolyFin2Equiv g).coeff i).coeff j = g.coeff (fin2Deg i j) := by
  induction g using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [mvPolyFin2Equiv_monomial, Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i = d 0
    · subst hi
      rw [ite_eq_left rfl, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j = d 1
      · subst hj
        rw [ite_eq_left rfl, MvPolynomial.coeff_monomial, ite_eq_left (fin2Deg_eq_iff d)]
      · rw [ite_eq_right hj, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        exact hj (by simpa using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq).symm)
    · rw [ite_eq_right hi, Polynomial.coeff_zero, MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      exact hi (by simpa using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq).symm)
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

/-- Evaluation of `mvPolyFin2Equiv g` after specializing the inner polynomial at `w`. -/
theorem eval_map_mvPolyFin2Equiv (g : MvPolynomial (Fin 2) ℂ) (z w : ℂ) :
    ((mvPolyFin2Equiv g).map (Polynomial.evalRingHom w)).eval z = MvPolynomial.eval ![z, w] g := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    simp [mvPolyFin2Equiv_C]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [map_mul, hp]
    · simp [map_mul, hp]

/-- Evaluating `Polynomial.aeval (MvPolynomial.X 1) p` at `z : Fin 2 → ℂ` is `p.eval (z 1)`. -/
theorem eval_aeval_X_one (p : Polynomial ℂ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (Polynomial.aeval (MvPolynomial.X 1) p) = p.eval (z 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c => simp [Polynomial.aeval_monomial]

theorem coeff_coeff_eq_zero_of_totalDegree_lt {g : MvPolynomial (Fin 2) ℂ} {i j : ℕ}
    (h : g.totalDegree < i + j) : ((mvPolyFin2Equiv g).coeff i).coeff j = 0 := by
  rw [coeff_coeff_mvPolyFin2Equiv]
  by_contra hne
  have hmem : fin2Deg i j ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (fin2Deg i j).sum (fun _ k ↦ k) = i + j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; rfl
  omega

theorem coeff_mvPolyFin2Equiv_eq_zero_of_totalDegree_lt {g : MvPolynomial (Fin 2) ℂ} {i : ℕ}
    (h : g.totalDegree < i) : (mvPolyFin2Equiv g).coeff i = 0 := by
  ext j
  rw [Polynomial.coeff_zero]
  exact coeff_coeff_eq_zero_of_totalDegree_lt (by omega)

theorem natDegree_mvPolyFin2Equiv_le (g : MvPolynomial (Fin 2) ℂ) :
    (mvPolyFin2Equiv g).natDegree ≤ g.totalDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hi ↦
    coeff_mvPolyFin2Equiv_eq_zero_of_totalDegree_lt hi

theorem natDegree_coeff_mvPolyFin2Equiv_le (g : MvPolynomial (Fin 2) ℂ) (i : ℕ) :
    ((mvPolyFin2Equiv g).coeff i).natDegree ≤ g.totalDegree - i := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  by_cases hi : i ≤ g.totalDegree
  · exact coeff_coeff_eq_zero_of_totalDegree_lt (by omega)
  · rw [coeff_mvPolyFin2Equiv_eq_zero_of_totalDegree_lt (by omega), Polynomial.coeff_zero]

/-- Explicit expansion of `MvPolynomial.eval ![z, w] (homogeneousComponent d g)`. -/
theorem eval_homogeneousComponent_fin2 (g : MvPolynomial (Fin 2) ℂ) (d : ℕ) (z w : ℂ) :
    MvPolynomial.eval ![z, w] (MvPolynomial.homogeneousComponent d g) =
      ∑ i ∈ Finset.range (d + 1),
        (((mvPolyFin2Equiv g).coeff i).coeff (d - i)) * z ^ i * w ^ (d - i) := by
  rw [MvPolynomial.eval_eq']
  have hdeg_eq : ∀ e : Fin 2 →₀ ℕ, e.degree = e 0 + e 1 := fun e ↦ by
    change ∑ i ∈ e.support, e i = e 0 + e 1
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_two]
  have hsub : (MvPolynomial.homogeneousComponent d g).support ⊆
      (Finset.range (d + 1)).image (fun i ↦ fin2Deg i (d - i)) := by
    intro e he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at he
    split_ifs at he with hdeg
    · have hsum : e 0 + e 1 = d := (hdeg_eq e).symm.trans hdeg
      refine Finset.mem_image.mpr ⟨e 0, Finset.mem_range.mpr (by omega), ?_⟩
      ext k; fin_cases k <;> simp [fin2Deg]; omega
    · exact absurd rfl he
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hdeg : (fin2Deg i (d - i)).degree = d := by
        rw [hdeg_eq]; simp only [fin2Deg_zero, fin2Deg_one]; omega
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg,
        ← coeff_coeff_mvPolyFin2Equiv, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fin2Deg_zero, fin2Deg_one, mul_assoc]
    · intro i₁ _ i₂ _ heq
      simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
  · intro e _ hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

theorem eval_homogeneousComponent_one_zero (g : MvPolynomial (Fin 2) ℂ) (d : ℕ) :
    MvPolynomial.eval ![1, 0] (MvPolynomial.homogeneousComponent d g) =
      ((mvPolyFin2Equiv g).coeff d).coeff 0 := by
  rw [eval_homogeneousComponent_fin2, Finset.sum_eq_single d]
  · simp
  · intro i hi hne
    have hlt : i < d := by have := Finset.mem_range.mp hi; omega
    rw [zero_pow (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

theorem eval_homogeneousComponent_z_one (g : MvPolynomial (Fin 2) ℂ) (d : ℕ) (z : ℂ) :
    MvPolynomial.eval ![z, 1] (MvPolynomial.homogeneousComponent d g) =
      ∑ i ∈ Finset.range (d + 1), (((mvPolyFin2Equiv g).coeff i).coeff (d - i)) * z ^ i := by
  rw [eval_homogeneousComponent_fin2]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one]

theorem eval_homogeneousComponent_one_w (g : MvPolynomial (Fin 2) ℂ) (d : ℕ) (w : ℂ) :
    MvPolynomial.eval ![1, w] (MvPolynomial.homogeneousComponent d g) =
      ∑ j ∈ Finset.range (d + 1), (((mvPolyFin2Equiv g).coeff (d - j)).coeff j) * w ^ j := by
  rw [eval_homogeneousComponent_fin2]
  refine Finset.sum_nbij (fun i ↦ d - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
    (fun j hj ↦ ?_) (fun i hi ↦ ?_)
  · rw [Finset.mem_range] at hi ⊢; omega
  · rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂; dsimp only at h; omega
  · refine ⟨d - j, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range] at hj ⊢; omega
    · rw [Finset.mem_coe, Finset.mem_range] at hj; dsimp only; omega
  · have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [one_pow, mul_one, Nat.sub_sub_self hi']

/-- Scaling homogeneous components of `g : MvPolynomial (Fin 2) ℂ`. -/
theorem eval_smul_homogeneousComponent_fin2 (g : MvPolynomial (Fin 2) ℂ) (m : ℕ)
    (c : ℂ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval (c • z) (MvPolynomial.homogeneousComponent m g) =
      c ^ m * MvPolynomial.eval z (MvPolynomial.homogeneousComponent m g) := by
  have hz : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
  have hcz : c • z = ![c * z 0, c * z 1] := by ext i; fin_cases i <;> rfl
  rw [hcz, eval_homogeneousComponent_fin2]
  conv_rhs => rw [hz]
  rw [eval_homogeneousComponent_fin2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, mul_pow]
  have hcm : c ^ m = c ^ i * c ^ (m - i) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
  rw [hcm]; ring

/-- Decomposition `g = ∑_{m ≤ d} homogeneousComponent m g` whenever `g.totalDegree ≤ d`. -/
theorem eq_sum_homogeneousComponent_of_le {g : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hd : g.totalDegree ≤ d) :
    g = ∑ m ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent m g := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := g)]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd)) fun m _ hm ↦ ?_
  have hgt : g.totalDegree < m := by rw [Finset.mem_range] at hm; omega
  exact MvPolynomial.homogeneousComponent_eq_zero m g hgt

/-- Scaling identity expanding `τ ^ d * eval (fun i ↦ z i * τ⁻¹) g` by homogeneous components. -/
theorem pow_mul_eval_scale_eq_sum_homogeneousComponent {g : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hd : g.totalDegree ≤ d) {τ : ℂ} (hτ : τ ≠ 0) (z : Fin 2 → ℂ) :
    τ ^ d * MvPolynomial.eval (fun i ↦ z i * τ⁻¹) g =
      ∑ m ∈ Finset.range (d + 1),
        τ ^ (d - m) * MvPolynomial.eval z (MvPolynomial.homogeneousComponent m g) := by
  conv_lhs => rw [eq_sum_homogeneousComponent_of_le hd, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h1 : (fun i ↦ z i * τ⁻¹) = τ⁻¹ • z := by ext i; simp [mul_comm]
  rw [h1, eval_smul_homogeneousComponent_fin2, ← mul_assoc, inv_pow,
    show τ ^ d * (τ ^ m)⁻¹ = τ ^ (d - m) from by
      have hsplit : τ ^ d = τ ^ (d - m) * τ ^ m := by rw [← pow_add, Nat.sub_add_cancel hm_le]
      rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hτ), mul_one]]

/-- Scaling by a nonzero scalar `c`: expanding `eval (c • z) g` into homogeneous components. -/
theorem eval_smul_eq_sum_homogeneousComponent {g : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hd : g.totalDegree ≤ d) (c : ℂ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval (c • z) g =
      ∑ m ∈ Finset.range (d + 1),
        c ^ m * MvPolynomial.eval z (MvPolynomial.homogeneousComponent m g) := by
  conv_lhs => rw [eq_sum_homogeneousComponent_of_le hd, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ eval_smul_homogeneousComponent_fin2 g m c z

/-- The univariate polynomial slicing `homogeneousComponent d g` at `(1, w)` is nonzero when
`d = g.totalDegree` and `g ≠ 0`. -/
theorem poly_homogeneousComponent_one_w_ne_zero {g : MvPolynomial (Fin 2) ℂ} (hg : g ≠ 0) :
    let d := g.totalDegree
    (∑ j ∈ Finset.range (d + 1),
      Polynomial.C (((mvPolyFin2Equiv g).coeff (d - j)).coeff j) * Polynomial.X ^ j) ≠ 0 := by
  intro d h0
  have hne : g.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he; exact hg (MvPolynomial.support_eq_empty.mp he)
  obtain ⟨e, he_mem, he_max⟩ := Finset.exists_mem_eq_sup g.support hne
    (fun s : Fin 2 →₀ ℕ ↦ s.sum (fun _ k ↦ k))
  have hdeg_e : e 0 + e 1 = d := by
    have htd : d = g.support.sup (fun s : Fin 2 →₀ ℕ ↦ s.sum (fun _ k ↦ k)) := rfl
    rw [htd, he_max, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  have hj_le : e 1 ≤ d := by omega
  have hcoeff : ((∑ j ∈ Finset.range (d + 1),
      Polynomial.C (((mvPolyFin2Equiv g).coeff (d - j)).coeff j) * Polynomial.X ^ j)).coeff
      (e 1) = 0 := by rw [h0, Polynomial.coeff_zero]
  have hsum_coeff : (∑ j ∈ Finset.range (d + 1),
      Polynomial.C (((mvPolyFin2Equiv g).coeff (d - j)).coeff j) * Polynomial.X ^ j).coeff (e 1) =
      ∑ j ∈ Finset.range (d + 1),
        (Polynomial.C (((mvPolyFin2Equiv g).coeff (d - j)).coeff j) *
          Polynomial.X ^ j).coeff (e 1) :=
    map_sum (Polynomial.lcoeff ℂ (e 1)) _ _
  rw [hsum_coeff] at hcoeff
  rw [Finset.sum_eq_single (e 1)] at hcoeff
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, coeff_coeff_mvPolyFin2Equiv] at hcoeff
    have heq : fin2Deg (d - e 1) (e 1) = e := by
      ext k; fin_cases k <;> simp [fin2Deg]; omega
    rw [heq] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp he_mem) hcoeff
  · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

end MvPolyFin2Equiv

/-! ### Section 2: Vanishing Ideal Primality and Principal Generation via Gauss's Lemma -/

section IdealStructure

/-- A continuous function on `ball 0 r` taking values in the zero set of a nonzero univariate
polynomial `p : Polynomial ℂ` must be constant. -/
theorem const_of_vanish_nonzero_poly {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : ContinuousOn g (ball 0 r)) {p : Polynomial ℂ} (hp : p ≠ 0)
    (hvan : ∀ ζ ∈ ball (0 : ℂ) r, p.eval (g ζ) = 0) :
    ∀ ζ ∈ ball (0 : ℂ) r, g ζ = g 0 := by
  let S : Set ℂ := {x : ℂ | p.eval x = 0}
  have hS_fin : S.Finite := by
    refine Set.Finite.subset p.roots.toFinset.finite_toSet fun x hx ↦ ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  let a : ℂ := g 0
  have hconn : IsPreconnected (g '' ball 0 r) :=
    (convex_ball (0 : ℂ) r).isPreconnected.image g hg
  have hsub_S : g '' ball 0 r ⊆ S := by
    rintro _ ⟨ζ, hζ, rfl⟩; exact hvan ζ hζ
  intro ζ hζ
  by_contra hne
  let u : Set ℂ := (S \ {a})ᶜ
  let v : Set ℂ := ({a} : Set ℂ)ᶜ
  have hu : IsOpen u := (hS_fin.sdiff).isClosed.isOpen_compl
  have hv : IsOpen v := isClosed_singleton.isOpen_compl
  have hcov : g '' ball 0 r ⊆ u ∪ v := fun x _ ↦ by
    by_cases hxa : x = a
    · exact Or.inl (fun hx ↦ hx.2 hxa)
    · exact Or.inr hxa
  have hmem_a : (g '' ball 0 r ∩ u).Nonempty :=
    ⟨a, ⟨0, mem_ball_self hr, rfl⟩, fun hx ↦ hx.2 rfl⟩
  have hmem_z : (g '' ball 0 r ∩ v).Nonempty :=
    ⟨g ζ, ⟨ζ, hζ, rfl⟩, hne⟩
  obtain ⟨c, hc_img, hcu, hcv⟩ := hconn u v hu hv hcov hmem_a hmem_z
  have hcS : c ∈ S := hsub_S hc_img
  exact hcu ⟨hcS, hcv⟩

/-- The vanishing ideal of the image of an analytic curve on `ball 0 r` is prime. -/
theorem isPrime_vanishingIdeal_analytic {r : ℝ} (hr : 0 < r)
    {f : ℂ → EuclideanSpace ℂ (Fin 2)} (hf : AnalyticOnNhd ℂ f (ball 0 r)) :
    (MvPolynomial.vanishingIdeal ℂ ((fun ζ ↦ (f ζ).ofLp) '' ball (0 : ℂ) r)).IsPrime := by
  let S := (fun ζ ↦ (f ζ).ofLp) '' ball (0 : ℂ) r
  have hcoord : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun ζ ↦ (f ζ).ofLp i) (ball 0 r) := fun i ζ hζ ↦
    (EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt (f ζ) |>.comp (hf ζ hζ)
  have heval_an : ∀ p : MvPolynomial (Fin 2) ℂ,
      AnalyticOnNhd ℂ (fun ζ ↦ MvPolynomial.eval (f ζ).ofLp p) (ball 0 r) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro ζ _; simpa using analyticAt_const (𝕜 := ℂ) (v := c) (x := ζ)
    | add p q hp hq =>
      intro ζ hζ
      have heq : (fun w ↦ MvPolynomial.eval (f w).ofLp (p + q)) =
          fun w ↦ MvPolynomial.eval (f w).ofLp p + MvPolynomial.eval (f w).ofLp q :=
        funext fun w ↦ map_add _ _ _
      rw [heq]
      exact (hp ζ hζ).fun_add (hq ζ hζ)
    | mul_X p i hp =>
      intro ζ hζ
      have heq : (fun w ↦ MvPolynomial.eval (f w).ofLp (p * MvPolynomial.X i)) =
          fun w ↦ MvPolynomial.eval (f w).ofLp p * (f w).ofLp i :=
        funext fun w ↦ by rw [map_mul, MvPolynomial.eval_X]
      rw [heq]
      exact (hp ζ hζ).fun_mul (hcoord i ζ hζ)
  refine ⟨?_, fun {p q} hpq ↦ ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin 2) ℂ) ∈ MvPolynomial.vanishingIdeal ℂ S :=
      htop ▸ Submodule.mem_top
    have h0 := h1 (f 0).ofLp ⟨0, mem_ball_self hr, rfl⟩
    simp at h0
  · have hmul : ∀ ζ ∈ ball (0 : ℂ) r,
        MvPolynomial.eval (f ζ).ofLp p * MvPolynomial.eval (f ζ).ofLp q = 0 := fun ζ hζ ↦ by
      have h0 := hpq (f ζ).ofLp ⟨ζ, hζ, rfl⟩
      rw [MvPolynomial.aeval_eq_eval, map_mul] at h0
      exact h0
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (heval_an p) (heval_an q) hmul
      (convex_ball (0 : ℂ) r).isPreconnected with hp0 | hq0
    · left; rintro _ ⟨ζ, hζ, rfl⟩; rw [MvPolynomial.aeval_eq_eval]; exact hp0 ζ hζ
    · right; rintro _ ⟨ζ, hζ, rfl⟩; rw [MvPolynomial.aeval_eq_eval]; exact hq0 ζ hζ

/-- Clearing denominators in a Bézout identity over `FractionRing (Polynomial ℂ)`. -/
private lemma clear_denom_bezout {G H : (Polynomial ℂ)[X]}
    (hcop : IsCoprime (G.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))))
      (H.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))))) :
    ∃ (u v : (Polynomial ℂ)[X]) (s : Polynomial ℂ), s ≠ 0 ∧ u * G + v * H = Polynomial.C s := by
  let R := Polynomial ℂ
  let K := FractionRing R
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨c₁, hc₁_nz, hc₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨c₂, hc₂_nz, hc₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  have hc₁_ne : c₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc₁_nz
  have hc₂_ne : c₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc₂_nz
  refine ⟨Polynomial.C c₂ * IsLocalization.integerNormalization (nonZeroDivisors R) a,
    Polynomial.C c₁ * IsLocalization.integerNormalization (nonZeroDivisors R) b,
    c₁ * c₂, mul_ne_zero hc₁_ne hc₂_ne, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  have ha' : (IsLocalization.integerNormalization (nonZeroDivisors R) a).map (algebraMap R K) =
      Polynomial.C (algebraMap R K c₁) * a := by
    rw [hc₁, Algebra.smul_def]; rfl
  have hb' : (IsLocalization.integerNormalization (nonZeroDivisors R) b).map (algebraMap R K) =
      Polynomial.C (algebraMap R K c₂) * b := by
    rw [hc₂, Algebra.smul_def]; rfl
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha', hb']
  have hfactor :
      Polynomial.C (algebraMap R K c₂) * (Polynomial.C (algebraMap R K c₁) * a) *
          G.map (algebraMap R K) +
        Polynomial.C (algebraMap R K c₁) * (Polynomial.C (algebraMap R K c₂) * b) *
          H.map (algebraMap R K) =
      Polynomial.C (algebraMap R K (c₁ * c₂)) *
        (a * G.map (algebraMap R K) + b * H.map (algebraMap R K)) := by
    rw [map_mul, Polynomial.C_mul]; ring
  rw [hfactor, hab, mul_one]

/-- Every nonzero vanishing ideal of a nonconstant analytic curve `f : ball 0 r → ℂ²` is either
the vertical slice ideal `⟨X 1 - C c₁⟩` or a principal ideal `⟨g⟩` generated by an irreducible
polynomial `g` with `1 ≤ (mvPolyFin2Equiv g).natDegree` and an explicit Bézout separability
identity `u_sep * G + v_sep * G.derivative = C s_sep` (`s_sep ≠ 0`). -/
theorem exists_principal_gen_of_prime_mvPolyFin2 {r : ℝ} (hr : 0 < r)
    {f : ℂ → EuclideanSpace ℂ (Fin 2)} (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hf_nc : ∃ ζ₀ ∈ ball (0 : ℂ) r, f ζ₀ ≠ f 0)
    (hI_ne : MvPolynomial.vanishingIdeal ℂ
      ((fun ζ ↦ (f ζ).ofLp) '' ball (0 : ℂ) r) ≠ ⊥) :
    let I := MvPolynomial.vanishingIdeal ℂ ((fun ζ ↦ (f ζ).ofLp) '' ball (0 : ℂ) r)
    (∃ c₁ : ℂ, I = Ideal.span {MvPolynomial.X 1 - MvPolynomial.C c₁}) ∨
    (∃ g : MvPolynomial (Fin 2) ℂ,
      g ≠ 0 ∧ 1 ≤ g.totalDegree ∧ Irreducible g ∧ I = Ideal.span {g} ∧
      1 ≤ (mvPolyFin2Equiv g).natDegree ∧
      ∃ (u_sep v_sep : (Polynomial ℂ)[X]) (s_sep : Polynomial ℂ),
        s_sep ≠ 0 ∧
        u_sep * mvPolyFin2Equiv g + v_sep * (mvPolyFin2Equiv g).derivative =
          Polynomial.C s_sep) := by
  classical
  intro I
  have hI_prime : I.IsPrime := isPrime_vanishingIdeal_analytic hr hf
  have hI_ex : ∃ d : ℕ, ∃ g ∈ I, g ≠ 0 ∧ g.totalDegree = d := by
    by_contra h
    push Not at h
    apply hI_ne
    rw [Submodule.eq_bot_iff]
    intro g hg
    by_contra hg0
    exact h g.totalDegree g hg hg0 rfl
  let d_min : ℕ := Nat.find hI_ex
  obtain ⟨g, hgI, hg0, hgd⟩ := Nat.find_spec hI_ex
  have hmin : ∀ q ∈ I, q ≠ 0 → d_min ≤ q.totalDegree := fun q hqI hq0 ↦
    Nat.find_min' hI_ex ⟨q, hqI, hq0, rfl⟩
  have hg_nu : ¬ IsUnit g := fun hu ↦ hI_prime.ne_top (Ideal.eq_top_of_isUnit_mem I hgI hu)
  have hgd_pos : 1 ≤ g.totalDegree := by
    by_contra hlt
    have h0 : g.totalDegree = 0 := by omega
    have hgC : g = MvPolynomial.C (g.coeff 0) :=
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := g)).mp h0
    have hc0 : g.coeff 0 ≠ 0 := fun hc ↦ hg0 (by rw [hgC, hc, map_zero])
    exact hg_nu (hgC ▸ IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc0))
  have hg_irr : Irreducible g := by
    refine ⟨hg_nu, fun a b hab ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have ha0 : a ≠ 0 := fun h ↦ hg0 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h ↦ hg0 (by simp [hab, h])
    have ha_pos : 0 < a.totalDegree := by
      by_contra ha_le
      have h0 : a.totalDegree = 0 := by omega
      have haC : a = MvPolynomial.C (a.coeff 0) :=
        (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := a)).mp h0
      have hc0 : a.coeff 0 ≠ 0 := fun hc ↦ ha0 (by rw [haC, hc, map_zero])
      exact hnot.1 (haC ▸ IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc0))
    have hb_pos : 0 < b.totalDegree := by
      by_contra hb_le
      have h0 : b.totalDegree = 0 := by omega
      have hbC : b = MvPolynomial.C (b.coeff 0) :=
        (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := b)).mp h0
      have hc0 : b.coeff 0 ≠ 0 := fun hc ↦ hb0 (by rw [hbC, hc, map_zero])
      exact hnot.2 (hbC ▸ IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc0))
    have hdeg_mul : g.totalDegree = a.totalDegree + b.totalDegree := by
      rw [hab, MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0]
    rcases hI_prime.mem_or_mem (hab ▸ hgI) with haI | hbI
    · have := hmin a haI ha0; omega
    · have := hmin b hbI hb0; omega
  let G : (Polynomial ℂ)[X] := mvPolyFin2Equiv g
  have hG_irr : Irreducible G := hg_irr.map mvPolyFin2Equiv.toMulEquiv
  have hf_cont : ∀ i : Fin 2, ContinuousOn (fun ζ ↦ (f ζ).ofLp i) (ball 0 r) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_continuousOn hf.continuousOn)
  by_cases hG_deg : G.natDegree = 0
  · left
    have hG_eq : G = Polynomial.C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hG_deg
    let p : Polynomial ℂ := G.coeff 0
    have hp_nu : ¬ IsUnit p := fun hu ↦ hG_irr.not_isUnit (hG_eq ▸ hu.map Polynomial.C)
    have hp0 : p ≠ 0 := fun hpz ↦ hg0 (mvPolyFin2Equiv.injective (by
      change G = mvPolyFin2Equiv 0
      rw [map_zero, hG_eq, show G.coeff 0 = p from rfl, hpz, map_zero]))
    have hp_deg : 0 < p.natDegree := by
      by_contra hle
      have h0 : p.natDegree = 0 := by omega
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : p.coeff 0 ≠ 0 := fun hc ↦ hp0 (by rw [hpC, hc, map_zero])
      exact hp_nu (hpC ▸ (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
    obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree hp0]; exact_mod_cast hp_deg.ne')
    have hdvd_p : (Polynomial.X - Polynomial.C c₁) ∣ p := Polynomial.dvd_iff_isRoot.mpr hc₁
    have hlin_nu : ¬ IsUnit (Polynomial.X - Polynomial.C c₁ : Polynomial ℂ) := fun hu ↦ by
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp at hdeg
    have hCl_dvd : Polynomial.C (Polynomial.X - Polynomial.C c₁) ∣ G := by
      rw [hG_eq]; exact map_dvd Polynomial.C hdvd_p
    obtain ⟨q, hq⟩ := hCl_dvd
    have hq_unit : IsUnit q := by
      rcases hG_irr.isUnit_or_isUnit hq with hcu | hqu
      · exact absurd (Polynomial.isUnit_C.mp hcu) hlin_nu
      · exact hqu
    have hlin_mem : MvPolynomial.X 1 - MvPolynomial.C c₁ ∈ I := by
      have hsym : mvPolyFin2Equiv.symm (Polynomial.C (Polynomial.X - Polynomial.C c₁)) =
          MvPolynomial.X 1 - MvPolynomial.C c₁ := by
        simp [mvPolyFin2Equiv_symm_C]
      have hmul : g = (MvPolynomial.X 1 - MvPolynomial.C c₁) * mvPolyFin2Equiv.symm q := by
        have := congrArg mvPolyFin2Equiv.symm hq
        simpa [G, hsym] using this
      obtain ⟨u, hu⟩ := hq_unit.map mvPolyFin2Equiv.symm.toRingHom
      have hu' : (u : MvPolynomial (Fin 2) ℂ) = mvPolyFin2Equiv.symm q := hu
      have hinv : MvPolynomial.X 1 - MvPolynomial.C c₁ = g * (↑u⁻¹ : MvPolynomial (Fin 2) ℂ) := by
        rw [hmul, ← hu', mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [hinv]
      exact I.mul_mem_right _ hgI
    have hf1_eq : ∀ ζ ∈ ball (0 : ℂ) r, (f ζ).ofLp 1 = c₁ := fun ζ hζ ↦ by
      have h0 := hlin_mem (f ζ).ofLp ⟨ζ, hζ, rfl⟩
      rw [MvPolynomial.aeval_eq_eval] at h0
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h0
      exact h0
    refine ⟨c₁, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hlin_mem))⟩
    intro h hhI
    rw [Ideal.mem_span_singleton]
    by_contra hndvd
    let H : (Polynomial ℂ)[X] := mvPolyFin2Equiv h
    let q_poly : Polynomial ℂ := H.map (Polynomial.evalRingHom c₁)
    have hq_ne : q_poly ≠ 0 := by
      intro hq0
      have hcoeff_dvd : ∀ i, (Polynomial.X - Polynomial.C c₁) ∣ H.coeff i := fun i ↦ by
        rw [Polynomial.dvd_iff_isRoot]
        have hi := congrArg (fun t : Polynomial ℂ ↦ t.coeff i) hq0
        simpa [q_poly] using hi
      have hCH : Polynomial.C (Polynomial.X - Polynomial.C c₁) ∣ H :=
        (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr hcoeff_dvd
      obtain ⟨Q, hQ⟩ := hCH
      apply hndvd
      refine ⟨mvPolyFin2Equiv.symm Q, ?_⟩
      have := congrArg mvPolyFin2Equiv.symm hQ
      simpa [H, mvPolyFin2Equiv_symm_C] using this
    have hq_van : ∀ ζ ∈ ball (0 : ℂ) r, q_poly.eval ((f ζ).ofLp 0) = 0 := fun ζ hζ ↦ by
      have h0 : MvPolynomial.eval ![(f ζ).ofLp 0, c₁] h = 0 := by
        have hvec : ![(f ζ).ofLp 0, c₁] = (f ζ).ofLp := by
          ext i; fin_cases i
          · rfl
          · exact (hf1_eq ζ hζ).symm
        rw [hvec]
        exact hhI (f ζ).ofLp ⟨ζ, hζ, rfl⟩
      simpa [q_poly, H] using (eval_map_mvPolyFin2Equiv h ((f ζ).ofLp 0) c₁).trans h0
    have hf0_eq := const_of_vanish_nonzero_poly hr (hf_cont 0) hq_ne hq_van
    obtain ⟨ζ₀, hζ₀, hne⟩ := hf_nc
    apply hne
    ext i; fin_cases i
    · exact hf0_eq ζ₀ hζ₀
    · change (f ζ₀).ofLp 1 = (f 0).ofLp 1
      rw [hf1_eq ζ₀ hζ₀, hf1_eq 0 (mem_ball_self hr)]
  · right
    have hG_deg_pos : 1 ≤ G.natDegree := by omega
    have hG_prim : G.IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro p ⟨Q, hQ⟩
      rcases hG_irr.isUnit_or_isUnit hQ with hCu | hQu
      · exact Polynomial.isUnit_C.mp hCu
      · exfalso
        have hQdeg : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQu
        have hQ_eq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
        have hG0 : G.natDegree = 0 := by
          rw [hQ, hQ_eq, ← map_mul, Polynomial.natDegree_C]
        omega
    let R := Polynomial ℂ
    let K := FractionRing R
    have hG_K_irr : Irreducible (G.map (algebraMap R K)) :=
      hG_prim.irreducible_iff_irreducible_map_fraction_map.mp hG_irr
    have hI_eq : I = Ideal.span {g} := by
      refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgI))
      intro h hhI
      rw [Ideal.mem_span_singleton]
      by_contra hndvd
      let H : (Polynomial ℂ)[X] := mvPolyFin2Equiv h
      have hndvd_G : ¬ G ∣ H := fun ⟨Q, hQ⟩ ↦ hndvd ⟨mvPolyFin2Equiv.symm Q, by
        have := congrArg mvPolyFin2Equiv.symm hQ
        simpa [G, H] using this⟩
      have hndvd_K : ¬ G.map (algebraMap R K) ∣ H.map (algebraMap R K) := fun hd ↦
        hndvd_G (hG_prim.dvd_of_fraction_map_dvd_fraction_map hd)
      have hcop : IsCoprime (G.map (algebraMap R K)) (H.map (algebraMap R K)) :=
        hG_K_irr.coprime_iff_not_dvd.mpr hndvd_K
      obtain ⟨u, v, s, hs0, huv⟩ := clear_denom_bezout hcop
      have hs_mem : Polynomial.aeval (MvPolynomial.X 1) s ∈ I := by
        have hsym := congrArg mvPolyFin2Equiv.symm huv
        simp only [map_add, map_mul, mvPolyFin2Equiv_symm_C] at hsym
        have hsymG : mvPolyFin2Equiv.symm G = g := mvPolyFin2Equiv.symm_apply_apply g
        have hsymH : mvPolyFin2Equiv.symm H = h := mvPolyFin2Equiv.symm_apply_apply h
        rw [hsymG, hsymH] at hsym
        rw [← hsym]
        exact I.add_mem (I.mul_mem_left _ hgI) (I.mul_mem_left _ hhI)
      have hs_van : ∀ ζ ∈ ball (0 : ℂ) r, s.eval ((f ζ).ofLp 1) = 0 := fun ζ hζ ↦ by
        rw [← eval_aeval_X_one s (f ζ).ofLp]
        exact hs_mem (f ζ).ofLp ⟨ζ, hζ, rfl⟩
      have hf1_eq := const_of_vanish_nonzero_poly hr (hf_cont 1) hs0 hs_van
      let c_val : ℂ := (f 0).ofLp 1
      let q_poly : Polynomial ℂ := G.map (Polynomial.evalRingHom c_val)
      have hq_ne : q_poly ≠ 0 := by
        intro hq0
        have hcoeff_dvd : ∀ i, (Polynomial.X - Polynomial.C c_val) ∣ G.coeff i := fun i ↦ by
          rw [Polynomial.dvd_iff_isRoot]
          have hi := congrArg (fun t : Polynomial ℂ ↦ t.coeff i) hq0
          simpa [q_poly] using hi
        have hu := hG_prim (Polynomial.X - Polynomial.C c_val)
          ((Polynomial.C_dvd_iff_dvd_coeff _ _).mpr hcoeff_dvd)
        have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
        simp at hdeg
      have hq_van : ∀ ζ ∈ ball (0 : ℂ) r, q_poly.eval ((f ζ).ofLp 0) = 0 := fun ζ hζ ↦ by
        have h0 : MvPolynomial.eval ![(f ζ).ofLp 0, c_val] g = 0 := by
          have hvec : ![(f ζ).ofLp 0, c_val] = (f ζ).ofLp := by
            ext i; fin_cases i
            · rfl
            · exact (hf1_eq ζ hζ).symm
          rw [hvec]
          exact hgI (f ζ).ofLp ⟨ζ, hζ, rfl⟩
        simpa [q_poly, G] using (eval_map_mvPolyFin2Equiv g ((f ζ).ofLp 0) c_val).trans h0
      have hf0_eq := const_of_vanish_nonzero_poly hr (hf_cont 0) hq_ne hq_van
      obtain ⟨ζ₀, hζ₀, hne⟩ := hf_nc
      apply hne
      ext i; fin_cases i
      · exact hf0_eq ζ₀ hζ₀
      · exact hf1_eq ζ₀ hζ₀
    have hGK_deg : (G.map (algebraMap R K)).natDegree = G.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) G
    have hK_char0 : CharZero K := by
      refine ⟨fun m n hmn ↦ ?_⟩
      have h1 : (algebraMap R K) (m : R) = (algebraMap R K) (n : R) := by simpa using hmn
      exact Nat.cast_injective (IsFractionRing.injective R K h1)
    have hGK_deriv_ne : (G.map (algebraMap R K)).derivative ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : K[X] ↦ p.coeff (G.natDegree - 1)) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
        Nat.sub_add_cancel hG_deg_pos] at hcoeff
      have hcast_eq : ((G.natDegree - 1 : ℕ) : K) + 1 = (G.natDegree : K) := by
        exact_mod_cast Nat.sub_add_cancel hG_deg_pos
      rw [hcast_eq] at hcoeff
      have hlead : (G.map (algebraMap R K)).coeff G.natDegree ≠ 0 := by
        rw [← hGK_deg, Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr (hG_K_irr.ne_zero)
      have hcast_ne : ((G.natDegree : ℕ) : K) ≠ 0 := by
        intro hz
        have := hK_char0.cast_injective (by simpa using hz : ((G.natDegree : ℕ) : K) = (0 : ℕ))
        omega
      exact (mul_ne_zero hlead hcast_ne) hcoeff
    have hGK_ndvd : ¬ G.map (algebraMap R K) ∣ (G.map (algebraMap R K)).derivative := by
      intro hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd hGK_deriv_ne
      have hlt := Polynomial.natDegree_derivative_lt (by omega :
        (G.map (algebraMap R K)).natDegree ≠ 0)
      omega
    have hcop_sep : IsCoprime (G.map (algebraMap R K)) (G.derivative.map (algebraMap R K)) := by
      rw [← Polynomial.derivative_map]
      exact hG_K_irr.coprime_iff_not_dvd.mpr hGK_ndvd
    obtain ⟨u_sep, v_sep, s_sep, hs_ne, hbez⟩ := clear_denom_bezout hcop_sep
    exact ⟨g, hg0, hgd_pos, hg_irr, hI_eq, hG_deg_pos, u_sep, v_sep, s_sep, hs_ne, hbez⟩

end IdealStructure

/-! ### Section 3: Minimum-Modulus Root Continuity and Asymptotic Harmonic Lines -/

section AsymptoticHarmonic

/-- Elementary root persistence under polynomial perturbations (proved via the maximum modulus
principle applied to `(h τ ·)⁻¹`, avoiding Rouché's theorem). -/
theorem exists_root_near_of_poly_tendsto {d : ℕ} {q : ℕ → Polynomial ℂ}
    (hqd_ne : q d ≠ 0) {z₀ : ℂ} (hz₀ : (q d).eval z₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ τ : ℂ, ‖τ‖ < δ →
      ∃ z ∈ ball z₀ ε, ∑ m ∈ Finset.range (d + 1), τ ^ (d - m) * (q m).eval z = 0 := by
  let S_other : Finset ℂ := (q d).roots.toFinset.filter (fun z ↦ z ≠ z₀)
  let ρ : ℝ := if h : S_other.Nonempty then
      min (ε / 2) ((S_other.image (fun z ↦ ‖z - z₀‖)).min' (h.image _) / 2)
    else ε / 2
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    split_ifs with h
    · refine lt_min (half_pos hε) (half_pos ?_)
      obtain ⟨w, hw_img, hw_min⟩ := Finset.mem_image.mp
        (Finset.min'_mem (S_other.image fun z ↦ ‖z - z₀‖) (h.image _))
      have hw_ne : w ≠ z₀ := (Finset.mem_filter.mp hw_img).2
      rw [← hw_min]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne)
    · exact half_pos hε
  have hρ_lt : ρ < ε := by
    dsimp only [ρ]
    split_ifs with h
    · exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · exact half_lt_self hε
  have hqd_sph_ne : ∀ z ∈ sphere z₀ ρ, (q d).eval z ≠ 0 := by
    intro z hz heval
    have hnorm : ‖z - z₀‖ = ρ := by simpa [mem_sphere_iff_norm] using hz
    have hz_ne : z ≠ z₀ := fun heq ↦ hρ_pos.ne' (by simpa [heq] using hnorm.symm)
    have hz_mem : z ∈ S_other := by
      refine Finset.mem_filter.mpr ⟨?_, hz_ne⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hqd_ne]
      exact heval
    have hne : S_other.Nonempty := ⟨z, hz_mem⟩
    have hρ_le : ρ ≤ (S_other.image fun w ↦ ‖w - z₀‖).min' (hne.image _) / 2 := by
      dsimp only [ρ]
      split_ifs
      exact min_le_right _ _
    have hmin_le : (S_other.image fun w ↦ ‖w - z₀‖).min' (hne.image _) ≤ ‖z - z₀‖ :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz_mem)
    linarith
  have hsph_ne : (sphere z₀ ρ).Nonempty := ⟨z₀ + ρ, by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le]⟩
  obtain ⟨z_min, hz_min, hmin_prop⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn hsph_ne
    ((q d).continuous.norm.continuousOn)
  let m₀ : ℝ := ‖(q d).eval z_min‖
  have hm₀_pos : 0 < m₀ := norm_pos_iff.mpr (hqd_sph_ne z_min hz_min)
  have hm₀_le : ∀ z ∈ sphere z₀ ρ, m₀ ≤ ‖(q d).eval z‖ := fun z hz ↦ hmin_prop hz
  have hcb_bdd : ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ closedBall z₀ ρ, ∀ m ∈ Finset.range d, ‖(q m).eval z‖ ≤ M := by
    have hM_each : ∀ m : ℕ, ∃ M_m : ℝ, 0 ≤ M_m ∧
        ∀ z ∈ closedBall z₀ ρ, ‖(q m).eval z‖ ≤ M_m := fun m ↦ by
      obtain ⟨w, _, hw⟩ := (isCompact_closedBall z₀ ρ).exists_isMaxOn
        ⟨z₀, mem_closedBall_self hρ_pos.le⟩ (q m).continuous.norm.continuousOn
      exact ⟨‖(q m).eval w‖, norm_nonneg _, fun z hz ↦ hw hz⟩
    choose M_fn hM_nn hM_le using hM_each
    refine ⟨∑ m ∈ Finset.range d, M_fn m, Finset.sum_nonneg fun m _ ↦ hM_nn m, fun z hz m hm ↦ ?_⟩
    exact (hM_le m z hz).trans (Finset.single_le_sum (fun j _ ↦ hM_nn j) hm)
  obtain ⟨M, hM_nn, hM_le⟩ := hcb_bdd
  let C_tot : ℝ := (d : ℝ) * M + 1
  have hC_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  let δ : ℝ := min 1 (m₀ / (4 * C_tot))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ_pos, fun τ hτ ↦ ?_⟩
  have hτ_le1 : ‖τ‖ ≤ 1 := (hτ.trans_le (min_le_left _ _)).le
  let F : ℂ → ℂ := fun z ↦ ∑ m ∈ Finset.range (d + 1), τ ^ (d - m) * (q m).eval z
  have hF_split : ∀ z, F z - (q d).eval z =
      ∑ m ∈ Finset.range d, τ ^ (d - m) * (q m).eval z := fun z ↦ by
    dsimp only [F]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_sub_cancel_right]
  have hF_diff : ∀ z ∈ closedBall z₀ ρ, ‖F z - (q d).eval z‖ < m₀ / 2 := fun z hz ↦ by
    rw [hF_split]
    calc ‖∑ m ∈ Finset.range d, τ ^ (d - m) * (q m).eval z‖
        ≤ ∑ m ∈ Finset.range d, ‖τ ^ (d - m) * (q m).eval z‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range d, ‖τ‖ * M := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [norm_mul, norm_pow]
          have hdm : 1 ≤ d - m := by have := Finset.mem_range.mp hm; omega
          have hpow : ‖τ‖ ^ (d - m) ≤ ‖τ‖ := by
            calc ‖τ‖ ^ (d - m) = ‖τ‖ ^ (d - m - 1) * ‖τ‖ := by
                  rw [← pow_succ, Nat.sub_add_cancel hdm]
              _ ≤ 1 * ‖τ‖ := mul_le_mul_of_nonneg_right
                  (pow_le_one₀ (norm_nonneg _) hτ_le1) (norm_nonneg _)
              _ = ‖τ‖ := one_mul _
          exact mul_le_mul hpow (hM_le z hz m hm) (norm_nonneg _) (norm_nonneg _)
      _ = (d : ℝ) * (‖τ‖ * M) := by simp
      _ = ‖τ‖ * ((d : ℝ) * M) := by ring
      _ ≤ ‖τ‖ * C_tot := mul_le_mul_of_nonneg_left (by dsimp only [C_tot]; linarith) (norm_nonneg _)
      _ < (m₀ / (4 * C_tot)) * C_tot :=
          mul_lt_mul_of_pos_right (hτ.trans_le (min_le_right _ _)) hC_pos
      _ = m₀ / 4 := by field_simp [hC_pos.ne']
      _ < m₀ / 2 := by linarith
  have hF_z₀ : ‖F z₀‖ < m₀ / 2 := by
    have := hF_diff z₀ (mem_closedBall_self hρ_pos.le)
    rwa [hz₀, sub_zero] at this
  have hF_sph : ∀ z ∈ sphere z₀ ρ, m₀ / 2 ≤ ‖F z‖ := fun z hz ↦ by
    have hd := hF_diff z (sphere_subset_closedBall hz)
    have htri : ‖(q d).eval z‖ - ‖F z‖ ≤ ‖(q d).eval z - F z‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at htri
    linarith [hm₀_le z hz]
  by_contra hno
  push Not at hno
  have hF_ne_cb : ∀ z ∈ closedBall z₀ ρ, F z ≠ 0 := fun z hz ↦ by
    by_cases hs : z ∈ sphere z₀ ρ
    · exact norm_pos_iff.mp (by linarith [hF_sph z hs])
    · have hball : z ∈ ball z₀ ρ := by
        rw [mem_closedBall] at hz
        rw [mem_sphere] at hs
        exact lt_of_le_of_ne hz hs
      exact hno z (ball_subset_ball hρ_lt.le hball)
  have hF_diff_all : Differentiable ℂ F :=
    Differentiable.fun_sum fun m _ ↦ (differentiable_const _).mul (q m).differentiable
  have hinv_diff : DiffContOnCl ℂ (fun z ↦ (F z)⁻¹) (ball z₀ ρ) := by
    have hcl : closure (ball z₀ ρ) = closedBall z₀ ρ := closure_ball z₀ hρ_pos.ne'
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · exact (hF_diff_all.differentiableAt.inv
        (hF_ne_cb z (ball_subset_closedBall hz))).differentiableWithinAt
    · rw [hcl]
      exact (hF_diff_all.continuous.continuousOn).inv₀ hF_ne_cb
  have hbd_front : ∀ z ∈ frontier (ball z₀ ρ), ‖(F z)⁻¹‖ ≤ (m₀ / 2)⁻¹ := fun z hz ↦ by
    have hs : z ∈ sphere z₀ ρ := frontier_ball_subset_sphere hz
    rw [norm_inv]
    exact inv_anti₀ (half_pos hm₀_pos) (hF_sph z hs)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hinv_diff
    hbd_front (subset_closure (mem_ball_self hρ_pos))
  rw [norm_inv] at hmax
  have hFz₀_pos : 0 < ‖F z₀‖ := norm_pos_iff.mpr (hF_ne_cb z₀ (mem_closedBall_self hρ_pos.le))
  have hge : m₀ / 2 ≤ ‖F z₀‖ := (inv_le_inv₀ hFz₀_pos (half_pos hm₀_pos)).mp hmax
  linarith

/-- Public harmonic-on-complex-line criterion from `P (ζ • v) = (ζ ^ (2 * k) * α).re`. -/
theorem isHarmonicOnComplexLine_of_eq_re_pow_bharali {n k : ℕ}
    {P : EuclideanSpace ℂ (Fin n) → ℝ} {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0)
    (α : ℂ) (hEq : ∀ ζ : ℂ, P (ζ • v) = (ζ ^ (2 * k) * α).re) :
    IsHarmonicOnComplexLine n P v := by
  have hhol : Differentiable ℂ (fun ζ : ℂ ↦ ζ ^ (2 * k) * α) :=
    (differentiable_id.pow (2 * k)).mul (differentiable_const α)
  have hpsh1 : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (P (ζ • v) : EReal)) univ := by
    refine (isPlurisubharmonicOn_log_ofReal_norm isOpen_univ
      (Complex.differentiable_exp.comp hhol).differentiableOn).congr fun ζ _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.norm_exp, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, hEq ζ]
  have hpsh2 : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (-P (ζ • v) : EReal)) univ := by
    refine (isPlurisubharmonicOn_log_ofReal_norm isOpen_univ
      (Complex.differentiable_exp.comp hhol.neg).differentiableOn).congr fun ζ _ ↦ ?_
    dsimp only [Function.comp_apply, Pi.neg_apply]
    rw [Complex.norm_exp, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
      Complex.neg_re, hEq ζ, EReal.coe_neg]
  exact ⟨hv, hpsh1, hpsh2⟩

/-- A positively `2 * k`-homogeneous function (`k ≥ 1`) vanishes at `0`. -/
private lemma realHomogeneous_zero_eq_zero {n k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin n) → ℝ} (hP_hom : IsRealHomogeneous n (2 * k : ℝ) P) :
    P 0 = 0 := by
  have h2 := hP_hom 2 (by positivity) 0
  simp only [smul_zero] at h2
  have hpow : (2 : ℝ) ^ (2 * k : ℝ) ≠ 1 := by
    rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hmul : (1 - (2 : ℝ) ^ (2 * k : ℝ)) * P 0 = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hpow.symm)

/-- Extract a sequence of roots converging to `z₀` along `τ_n = (n * ζ)⁻¹` (`ζ ≠ 0`). -/
private lemma exists_root_seq_of_poly_tendsto {d : ℕ} {q : ℕ → Polynomial ℂ}
    (hqd_ne : q d ≠ 0) {z₀ ζ : ℂ} (hz₀ : (q d).eval z₀ = 0) (hζ : ζ ≠ 0) :
    ∃ w_seq : ℕ → ℂ, Tendsto w_seq atTop (𝓝 z₀) ∧
      ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
        ∑ j ∈ Finset.range (d + 1),
          ((((n : ℝ) : ℂ) * ζ)⁻¹) ^ (d - j) * (q j).eval (w_seq n) = 0 := by
  have hex_root : ∀ m : ℕ, ∃ δ > 0, ∀ τ : ℂ, ‖τ‖ < δ →
      ∃ w ∈ ball z₀ (1 / ((m : ℝ) + 1)),
        ∑ j ∈ Finset.range (d + 1), τ ^ (d - j) * (q j).eval w = 0 := fun m ↦
    exists_root_near_of_poly_tendsto hqd_ne hz₀ (by positivity)
  choose δ hδ_pos hδ_spec using hex_root
  let M_rad : ℕ → ℕ := fun n ↦
    if h : n = 0 then 0 else
      let τ := (((n : ℝ) : ℂ) * ζ)⁻¹
      let valid := (Finset.range (n + 1)).filter (fun m ↦ ‖τ‖ < δ m)
      if hv : valid.Nonempty then valid.max' hv else 0
  have hpick : ∀ n : ℕ, ∃ w : ℂ,
      (1 ≤ n ∧ ‖((((n : ℝ) : ℂ) * ζ)⁻¹)‖ < δ (M_rad n)) →
        w ∈ ball z₀ (1 / ((M_rad n : ℝ) + 1)) ∧
        ∑ j ∈ Finset.range (d + 1),
          ((((n : ℝ) : ℂ) * ζ)⁻¹) ^ (d - j) * (q j).eval w = 0 := fun n ↦ by
    by_cases hcond : 1 ≤ n ∧ ‖((((n : ℝ) : ℂ) * ζ)⁻¹)‖ < δ (M_rad n)
    · obtain ⟨w, hw1, hw2⟩ := hδ_spec (M_rad n) _ hcond.2
      exact ⟨w, fun _ ↦ ⟨hw1, hw2⟩⟩
    · exact ⟨z₀, fun h ↦ absurd h hcond⟩
  choose w_seq hw_prop using hpick
  have hM_tend : ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ ‖((((n : ℝ) : ℂ) * ζ)⁻¹)‖ < δ (M_rad n) ∧ m ≤ M_rad n := fun m ↦ by
    have hτ0 : Tendsto (fun n : ℕ ↦ ‖((((n : ℝ) : ℂ) * ζ)⁻¹)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * ‖ζ‖)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.Tendsto.atTop_mul_const (norm_pos_iff.mpr hζ) tendsto_natCast_atTop_atTop)
      exact h1.congr fun n ↦ by simp
    have hev := (tendsto_order.mp hτ0).2 (δ m) (hδ_pos m)
    filter_upwards [hev, eventually_ge_atTop (max m 1)] with n hn hge
    have hn1 : 1 ≤ n := (le_max_right m 1).trans hge
    have hmn : m ≤ n := (le_max_left m 1).trans hge
    have hn0 : n ≠ 0 := by omega
    let valid := (Finset.range (n + 1)).filter (fun k ↦ ‖((((n : ℝ) : ℂ) * ζ)⁻¹)‖ < δ k)
    have hm_val : m ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
    have hvn : valid.Nonempty := ⟨m, hm_val⟩
    have hM_eq : M_rad n = valid.max' hvn := by
      simp only [M_rad, hn0, ↓reduceDIte]
      split_ifs with hv
      · rfl
      · exact absurd hvn hv
    have hmax_mem : M_rad n ∈ valid := hM_eq ▸ Finset.max'_mem valid hvn
    exact ⟨hn1, (Finset.mem_filter.mp hmax_mem).2, hM_eq ▸ Finset.le_max' valid m hm_val⟩
  refine ⟨w_seq, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hM_tend m)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn1, hlt, hle⟩ := hN n hn
    have hw := (hw_prop n ⟨hn1, hlt⟩).1
    rw [mem_ball] at hw
    have hdiv : 1 / ((M_rad n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
    exact hw.trans_le (hdiv.trans hm.le)
  · filter_upwards [hM_tend 0] with n ⟨hn1, hlt, _⟩
    exact ⟨hn1, (hw_prop n ⟨hn1, hlt⟩).2⟩

/-- Asymptotic scaling limit along rays `(n : ℝ) • ζ • v_n`: if `v_n → v` and
`P ((n : ℝ) • (ζ • v_n)) = Re (w₀ ((n : ℝ) • (ζ • v_n)))` for all large `n`, then
`P (ζ • v) = (ζ ^ (2 * k) * eval v (homogeneousComponent (2 * k) w₀)).re`. -/
theorem eq_re_pow_of_ray_seq_tendsto {k : ℕ} {P : EuclideanSpace ℂ (Fin 2) → ℝ}
    (hP_cont : Continuous P) (hP_hom : IsRealHomogeneous 2 (2 * k : ℝ) P)
    {w₀ : MvPolynomial (Fin 2) ℂ} (hw₀_deg : w₀.totalDegree ≤ 2 * k)
    (ζ : ℂ) {v : Fin 2 → ℂ} {v_seq : ℕ → Fin 2 → ℂ}
    (hv_lim : Tendsto v_seq atTop (𝓝 v))
    (heq : ∀ᶠ n : ℕ in atTop,
      P (WithLp.toLp 2 ((((n : ℝ) : ℂ) * ζ) • v_seq n)) =
        (MvPolynomial.eval ((((n : ℝ) : ℂ) * ζ) • v_seq n) w₀).re) :
    P (ζ • WithLp.toLp 2 v) =
      (ζ ^ (2 * k) * MvPolynomial.eval v (MvPolynomial.homogeneousComponent (2 * k) w₀)).re := by
  have hcont_ev : ∀ q : MvPolynomial (Fin 2) ℂ,
      Continuous (fun z : Fin 2 → ℂ ↦ MvPolynomial.eval z q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c => simpa using continuous_const
    | add p q hp hq =>
      have heq : (fun z : Fin 2 → ℂ ↦ MvPolynomial.eval z (p + q)) =
          fun z ↦ MvPolynomial.eval z p + MvPolynomial.eval z q := funext fun z ↦ map_add _ _ _
      rw [heq]; exact hp.fun_add hq
    | mul_X p i hp =>
      have heq : (fun z : Fin 2 → ℂ ↦ MvPolynomial.eval z (p * MvPolynomial.X i)) =
          fun z ↦ MvPolynomial.eval z p * z i :=
        funext fun z ↦ by rw [map_mul, MvPolynomial.eval_X]
      rw [heq]; exact hp.fun_mul (continuous_apply i)
  have htoLp_lim : Tendsto (fun n : ℕ ↦ ζ • WithLp.toLp 2 (v_seq n)) atTop
      (𝓝 (ζ • WithLp.toLp 2 v)) :=
    tendsto_const_nhds.smul
      ((EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.continuousAt.tendsto.comp hv_lim)
  have hlim_lhs : Tendsto (fun n : ℕ ↦ P (ζ • WithLp.toLp 2 (v_seq n))) atTop
      (𝓝 (P (ζ • WithLp.toLp 2 v))) :=
    hP_cont.continuousAt.tendsto.comp htoLp_lim
  have hscale_eq : ∀ᶠ n : ℕ in atTop,
      P (ζ • WithLp.toLp 2 (v_seq n)) =
        (((n : ℝ) : ℂ)⁻¹ ^ (2 * k) *
          MvPolynomial.eval ((((n : ℝ) : ℂ) * ζ) • v_seq n) w₀).re := by
    filter_upwards [heq, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpt : WithLp.toLp 2 ((((n : ℝ) : ℂ) * ζ) • v_seq n) =
        (n : ℝ) • (ζ • WithLp.toLp 2 (v_seq n)) := by
      ext i
      simp [Complex.real_smul, mul_assoc]
    have hhom := hP_hom (n : ℝ) hn_pos.le (ζ • WithLp.toLp 2 (v_seq n))
    rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at hhom
    rw [hpt, hhom] at hn
    have hre : (((n : ℝ) : ℂ)⁻¹ ^ (2 * k) *
        MvPolynomial.eval ((((n : ℝ) : ℂ) * ζ) • v_seq n) w₀).re =
        ((n : ℝ) ^ (2 * k))⁻¹ *
          (MvPolynomial.eval ((((n : ℝ) : ℂ) * ζ) • v_seq n) w₀).re := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul, inv_pow]
    rw [hre, ← hn, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hn_pos.ne'), one_mul]
  have hlim_rhs_c : Tendsto (fun n : ℕ ↦
      ((n : ℝ) : ℂ)⁻¹ ^ (2 * k) *
        MvPolynomial.eval ((((n : ℝ) : ℂ) * ζ) • v_seq n) w₀) atTop
      (𝓝 (ζ ^ (2 * k) *
        MvPolynomial.eval v (MvPolynomial.homogeneousComponent (2 * k) w₀))) := by
    have hsum_eq : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) : ℂ)⁻¹ ^ (2 * k) * MvPolynomial.eval ((((n : ℝ) : ℂ) * ζ) • v_seq n) w₀ =
          ∑ m ∈ Finset.range (2 * k + 1),
            ((((n : ℝ) : ℂ)⁻¹ ^ (2 * k - m)) * ζ ^ m) *
              MvPolynomial.eval (v_seq n) (MvPolynomial.homogeneousComponent m w₀) := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
      rw [eval_smul_eq_sum_homogeneousComponent hw₀_deg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [mul_pow, ← mul_assoc, ← mul_assoc]
      congr 1
      have hpow : ((n : ℝ) : ℂ)⁻¹ ^ (2 * k) * ((n : ℝ) : ℂ) ^ m =
          ((n : ℝ) : ℂ)⁻¹ ^ (2 * k - m) := by
        have hsp : ((n : ℝ) : ℂ)⁻¹ ^ (2 * k) =
            ((n : ℝ) : ℂ)⁻¹ ^ (2 * k - m) * ((n : ℝ) : ℂ)⁻¹ ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hm_le]
        rw [hsp, mul_assoc, ← mul_pow, inv_mul_cancel₀ hn_ne, one_pow, mul_one]
      calc ((n : ℝ) : ℂ)⁻¹ ^ (2 * k) * ((n : ℝ) : ℂ) ^ m * ζ ^ m
          = (((n : ℝ) : ℂ)⁻¹ ^ (2 * k) * ((n : ℝ) : ℂ) ^ m) * ζ ^ m := by rfl
        _ = ((n : ℝ) : ℂ)⁻¹ ^ (2 * k - m) * ζ ^ m := by rw [hpow]
    refine Filter.Tendsto.congr' (hsum_eq.mono fun _ h ↦ h.symm) ?_
    have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ by
        simp [Complex.ofReal_inv]
    have hsum_tend : ∀ (s : Finset ℕ) (F : ℕ → ℕ → ℂ) (L : ℕ → ℂ),
        (∀ m ∈ s, Tendsto (F m) atTop (𝓝 (L m))) →
        Tendsto (fun n ↦ ∑ m ∈ s, F m n) atTop (𝓝 (∑ m ∈ s, L m)) := by
      intro s F L hFL
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have h1 : Tendsto (F a) atTop (𝓝 (L a)) := hFL a (Finset.mem_insert_self a s)
        have h2 := ih fun m hm ↦ hFL m (Finset.mem_insert_of_mem hm)
        simpa [Finset.sum_insert ha] using h1.add h2
    have hsum_lim : Tendsto (fun n : ℕ ↦
        ∑ m ∈ Finset.range (2 * k + 1),
          ((((n : ℝ) : ℂ)⁻¹ ^ (2 * k - m)) * ζ ^ m) *
            MvPolynomial.eval (v_seq n) (MvPolynomial.homogeneousComponent m w₀)) atTop
        (𝓝 (∑ m ∈ Finset.range (2 * k + 1),
          (if m = 2 * k then ζ ^ (2 * k) *
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent (2 * k) w₀) else 0))) := by
      refine hsum_tend _ _ _ fun m hm ↦ ?_
      have hm_le : m ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      by_cases hmk : m = 2 * k
      · subst hmk
        simp only [Nat.sub_self, pow_zero, one_mul, ite_true]
        exact tendsto_const_nhds.mul
          ((hcont_ev _).continuousAt.tendsto.comp hv_lim)
      · rw [ite_eq_right hmk]
        have hpos : 1 ≤ 2 * k - m := by omega
        have hp : Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹ ^ (2 * k - m)) atTop (𝓝 0) := by
          have := hinv_zero.pow (2 * k - m)
          rwa [zero_pow (by omega)] at this
        have hprod := (hp.mul (tendsto_const_nhds (x := ζ ^ m))).mul
          ((hcont_ev (MvPolynomial.homogeneousComponent m w₀)).continuousAt.tendsto.comp hv_lim)
        simpa using hprod
    simpa [Finset.sum_ite_eq'] using hsum_lim
  have hlim_rhs : Tendsto (fun n : ℕ ↦ P (ζ • WithLp.toLp 2 (v_seq n))) atTop
      (𝓝 ((ζ ^ (2 * k) *
        MvPolynomial.eval v (MvPolynomial.homogeneousComponent (2 * k) w₀)).re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hlim_rhs_c).congr'
      (hscale_eq.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Vertical-slice case: if `P` agrees with `Re w₀` on `{z | z 1 = c₁}`, then `![1, 0]` is a
harmonic complex line for `P`. -/
theorem isHarmonicOnComplexLine_one_zero_of_slice {k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin 2) → ℝ}
    (hP_cont : Continuous P) (hP_hom : IsRealHomogeneous 2 (2 * k : ℝ) P)
    {w₀ : MvPolynomial (Fin 2) ℂ} (hw₀_deg : w₀.totalDegree ≤ 2 * k)
    (c₁ : ℂ) (hslice : ∀ z : ℂ, P (WithLp.toLp 2 ![z, c₁]) = (MvPolynomial.eval ![z, c₁] w₀).re) :
    IsHarmonicOnComplexLine 2 P (WithLp.toLp 2 ![1, 0]) := by
  have hv_ne : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) h0
    simp at this
  refine isHarmonicOnComplexLine_of_eq_re_pow_bharali (k := k) hv_ne
    (MvPolynomial.eval ![1, 0] (MvPolynomial.homogeneousComponent (2 * k) w₀)) fun ζ ↦ ?_
  by_cases hζ : ζ = 0
  · subst hζ
    rw [zero_smul, realHomogeneous_zero_eq_zero hk hP_hom, zero_pow (by omega), zero_mul,
      Complex.zero_re]
  · let v_seq : ℕ → Fin 2 → ℂ := fun n ↦ ![1, c₁ / (((n : ℝ) : ℂ) * ζ)]
    have hv_lim : Tendsto v_seq atTop (𝓝 ![1, 0]) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · exact tendsto_const_nhds
      · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹) atTop (𝓝 0) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ by
            simp [Complex.ofReal_inv]
        have h1 : Tendsto (fun n : ℕ ↦ (c₁ / ζ) * ((n : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul hinv
        exact h1.congr fun n ↦ by simp [v_seq]; ring
    refine eq_re_pow_of_ray_seq_tendsto hP_cont hP_hom hw₀_deg ζ hv_lim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnz : (n : ℂ) * ζ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hζ
    have hvec : ((((n : ℝ) : ℂ) * ζ) • v_seq n) = ![((n : ℝ) : ℂ) * ζ, c₁] := by
      ext i; fin_cases i
      · simp [v_seq]
      · simp only [v_seq, Pi.smul_apply, smul_eq_mul, Complex.ofReal_natCast]
        exact mul_div_cancel₀ c₁ hnz
    rw [hvec]
    exact hslice (((n : ℝ) : ℂ) * ζ)

/-- If the top homogeneous component of `g ≠ 0` vanishes at `![1, 0]`, and `P = Re w₀` on
`{z | eval z g = 0}`, then `![1, 0]` is a harmonic complex line for `P`. -/
theorem isHarmonicOnComplexLine_one_zero_of_homogeneousComponent_zero {k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin 2) → ℝ}
    (hP_cont : Continuous P) (hP_hom : IsRealHomogeneous 2 (2 * k : ℝ) P)
    {w₀ g : MvPolynomial (Fin 2) ℂ} (hw₀_deg : w₀.totalDegree ≤ 2 * k)
    (hg : g ≠ 0)
    (hvan : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z g = 0 →
      P (WithLp.toLp 2 z) = (MvPolynomial.eval z w₀).re)
    (hzero : MvPolynomial.eval ![1, 0] (MvPolynomial.homogeneousComponent g.totalDegree g) = 0) :
    IsHarmonicOnComplexLine 2 P (WithLp.toLp 2 ![1, 0]) := by
  have hv_ne : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    intro h0; have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) h0; simp at this
  let d := g.totalDegree
  let q : ℕ → Polynomial ℂ := fun m ↦
    ∑ j ∈ Finset.range (m + 1),
      Polynomial.C (((mvPolyFin2Equiv g).coeff (m - j)).coeff j) * Polynomial.X ^ j
  have hq_eval : ∀ m w, (q m).eval w =
      MvPolynomial.eval ![1, w] (MvPolynomial.homogeneousComponent m g) := fun m w ↦ by
    dsimp only [q]
    rw [eval_homogeneousComponent_one_w,
      show Polynomial.eval w _ = (Polynomial.evalRingHom w) _ from rfl, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  have hqd_ne : q d ≠ 0 := poly_homogeneousComponent_one_w_ne_zero hg
  have hqd_zero : (q d).eval 0 = 0 := by rw [hq_eval]; exact hzero
  refine isHarmonicOnComplexLine_of_eq_re_pow_bharali (k := k) hv_ne
    (MvPolynomial.eval ![1, 0] (MvPolynomial.homogeneousComponent (2 * k) w₀)) fun ζ ↦ ?_
  by_cases hζ : ζ = 0
  · subst hζ
    rw [zero_smul, realHomogeneous_zero_eq_zero hk hP_hom, zero_pow (by omega), zero_mul,
      Complex.zero_re]
  · obtain ⟨s_seq, hs_lim, hs_eq⟩ := exists_root_seq_of_poly_tendsto hqd_ne hqd_zero hζ
    let v_seq : ℕ → Fin 2 → ℂ := fun n ↦ ![1, s_seq n]
    have hv_lim : Tendsto v_seq atTop (𝓝 ![1, 0]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_const_nhds
      · exact hs_lim
    refine eq_re_pow_of_ray_seq_tendsto hP_cont hP_hom hw₀_deg ζ hv_lim ?_
    filter_upwards [hs_eq] with n ⟨hn1, hsum0⟩
    have hτ_ne : ((((n : ℝ) : ℂ) * ζ)⁻¹) ≠ 0 :=
      inv_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hζ)
    have hpow_eq := pow_mul_eval_scale_eq_sum_homogeneousComponent (g := g) (le_refl d) hτ_ne
      ![1, s_seq n]
    have hsc : (fun i : Fin 2 ↦ (![1, s_seq n] : Fin 2 → ℂ) i * ((((n : ℝ) : ℂ) * ζ)⁻¹)⁻¹) =
        (((n : ℝ) : ℂ) * ζ) • v_seq n := by
      ext i; fin_cases i <;> simp [v_seq, mul_comm]
    rw [hsc] at hpow_eq
    have hrhs0 : ∑ m ∈ Finset.range (d + 1),
        ((((n : ℝ) : ℂ) * ζ)⁻¹) ^ (d - m) *
          MvPolynomial.eval ![1, s_seq n] (MvPolynomial.homogeneousComponent m g) = 0 := by
      simpa [hq_eval] using hsum0
    rw [hrhs0] at hpow_eq
    exact hvan _ ((mul_eq_zero.mp hpow_eq).resolve_left (pow_ne_zero d hτ_ne))

/-- If `g ≠ 0` has `eval ![1, 0] (homogeneousComponent d g) ≠ 0` (where `d = g.totalDegree`) and
`eval ![β, 1] (homogeneousComponent d g) = 0`, and `P = Re w₀` on `{z | eval z g = 0}`, then
`![β, 1]` is a harmonic complex line for `P`. -/
theorem isHarmonicOnComplexLine_of_homogeneousComponent_root {k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin 2) → ℝ}
    (hP_cont : Continuous P) (hP_hom : IsRealHomogeneous 2 (2 * k : ℝ) P)
    {w₀ g : MvPolynomial (Fin 2) ℂ} (hw₀_deg : w₀.totalDegree ≤ 2 * k)
    (htop_ne : MvPolynomial.eval ![1, 0] (MvPolynomial.homogeneousComponent g.totalDegree g) ≠ 0)
    (hvan : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z g = 0 →
      P (WithLp.toLp 2 z) = (MvPolynomial.eval z w₀).re)
    {β : ℂ}
    (hroot : MvPolynomial.eval ![β, 1] (MvPolynomial.homogeneousComponent g.totalDegree g) = 0) :
    IsHarmonicOnComplexLine 2 P (WithLp.toLp 2 ![β, 1]) := by
  have hv_ne : (WithLp.toLp 2 ![β, 1] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    intro h0; have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 1) h0; simp at this
  let d := g.totalDegree
  let q : ℕ → Polynomial ℂ := fun m ↦
    ∑ i ∈ Finset.range (m + 1),
      Polynomial.C (((mvPolyFin2Equiv g).coeff i).coeff (m - i)) * Polynomial.X ^ i
  have hq_eval : ∀ m w, (q m).eval w =
      MvPolynomial.eval ![w, 1] (MvPolynomial.homogeneousComponent m g) := fun m w ↦ by
    dsimp only [q]
    rw [eval_homogeneousComponent_z_one,
      show Polynomial.eval w _ = (Polynomial.evalRingHom w) _ from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hqd_ne : q d ≠ 0 := by
    intro h0
    have hc : (q d).coeff d = 0 := by rw [h0, Polynomial.coeff_zero]
    dsimp only [q] at hc
    have hsum_c : (∑ i ∈ Finset.range (d + 1),
        Polynomial.C (((mvPolyFin2Equiv g).coeff i).coeff (d - i)) *
          Polynomial.X ^ i).coeff d =
        ∑ i ∈ Finset.range (d + 1),
          (Polynomial.C (((mvPolyFin2Equiv g).coeff i).coeff (d - i)) *
            Polynomial.X ^ i).coeff d :=
      map_sum (Polynomial.lcoeff ℂ d) _ _
    rw [hsum_c] at hc
    rw [Finset.sum_eq_single d] at hc
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Nat.sub_self] at hc
      exact htop_ne (by rw [eval_homogeneousComponent_one_zero]; exact hc)
    · intro i _ hne; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  have hqd_zero : (q d).eval β = 0 := by rw [hq_eval]; exact hroot
  refine isHarmonicOnComplexLine_of_eq_re_pow_bharali (k := k) hv_ne
    (MvPolynomial.eval ![β, 1] (MvPolynomial.homogeneousComponent (2 * k) w₀)) fun ζ ↦ ?_
  by_cases hζ : ζ = 0
  · subst hζ
    rw [zero_smul, realHomogeneous_zero_eq_zero hk hP_hom, zero_pow (by omega), zero_mul,
      Complex.zero_re]
  · obtain ⟨w_seq, hw_lim, hw_eq⟩ := exists_root_seq_of_poly_tendsto hqd_ne hqd_zero hζ
    let v_seq : ℕ → Fin 2 → ℂ := fun n ↦ ![w_seq n, 1]
    have hv_lim : Tendsto v_seq atTop (𝓝 ![β, 1]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact hw_lim
      · exact tendsto_const_nhds
    refine eq_re_pow_of_ray_seq_tendsto hP_cont hP_hom hw₀_deg ζ hv_lim ?_
    filter_upwards [hw_eq] with n ⟨hn1, hsum0⟩
    have hτ_ne : ((((n : ℝ) : ℂ) * ζ)⁻¹) ≠ 0 :=
      inv_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hζ)
    have hpow_eq := pow_mul_eval_scale_eq_sum_homogeneousComponent (g := g) (le_refl d) hτ_ne
      ![w_seq n, 1]
    have hsc : (fun i : Fin 2 ↦ (![w_seq n, 1] : Fin 2 → ℂ) i * ((((n : ℝ) : ℂ) * ζ)⁻¹)⁻¹) =
        (((n : ℝ) : ℂ) * ζ) • v_seq n := by
      ext i; fin_cases i <;> simp [v_seq, mul_comm]
    rw [hsc] at hpow_eq
    have hrhs0 : ∑ m ∈ Finset.range (d + 1),
        ((((n : ℝ) : ℂ) * ζ)⁻¹) ^ (d - m) *
          MvPolynomial.eval ![w_seq n, 1] (MvPolynomial.homogeneousComponent m g) = 0 := by
      simpa [hq_eval] using hsum0
    rw [hrhs0] at hpow_eq
    exact hvan _ ((mul_eq_zero.mp hpow_eq).resolve_left (pow_ne_zero d hτ_ne))

end AsymptoticHarmonic

end Complex
