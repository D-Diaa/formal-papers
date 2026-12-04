module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Nullstellensatz

/-!
# Complex Phase-Space Equivalence and Analytic Taylor Power Series

Canonical continuous linear equivalence between complex phase space
`(\mathrm{Fin}\, n \to \mathbb{C}) \times (\mathrm{Fin}\, n \to \mathbb{C})` and
`(\mathrm{Fin}\, n \oplus \mathrm{Fin}\, n) \to \mathbb{C}`, homogeneous polynomial components
of multivariate formal power series, Taylor power series of complex-analytic germs at the origin
with ring-homomorphism and partial-derivative compatibilities, and radial leading-term limits
under differentiable maps fixing the origin.

## Main declarations

- `Dynamics.phaseEquiv`, `Dynamics.matToPhaseCLM`, `Dynamics.glToPhaseCLE`: canonical
  identification of phase space with $\mathbb{C}^{2n}$ and matrix actions as continuous linear
  maps and equivalences.
- `Dynamics.degFinset`, `Dynamics.homogPoly`, `Dynamics.homogPoly_mul_of_le_order`,
  `Dynamics.pderiv_homogPoly`: degree-$d$ homogeneous polynomial components of
  `MvPowerSeries σ ℂ`.
- `Dynamics.taylorSeries`, `Dynamics.aeval_homogPoly_taylorSeries`,
  `Dynamics.taylorSeries_eq_zero_iff`, `Dynamics.taylorSeries_add`,
  `Dynamics.taylorSeries_mul`, `Dynamics.taylorSeries_pderiv`: Taylor formal power series of
  analytic germs at $0$ and algebraic/differential compatibilities.
- `Dynamics.tendsto_radial_comp_homogPoly`: radial leading-term limit under a map fixing $0$
  with a given Fréchet derivative at $0$.
-/

@[expose] public section

namespace Dynamics

open scoped Topology ENNReal NNReal

section PhaseEquiv

/-- The canonical continuous linear equivalence identifying complex phase space
`(\mathrm{Fin}\, n \to \mathbb{C}) \times (\mathrm{Fin}\, n \to \mathbb{C})` with
`(\mathrm{Fin}\, n \oplus \mathrm{Fin}\, n) \to \mathbb{C}`, where `Sum.inl j` indexes momentum
$p_j$ and `Sum.inr j` indexes position $q_j$. -/
noncomputable def phaseEquiv (n : ℕ) :
    ((Fin n → ℂ) × (Fin n → ℂ)) ≃L[ℂ] (Fin n ⊕ Fin n → ℂ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℂ ℂ).symm.toContinuousLinearEquiv

@[simp]
lemma phaseEquiv_apply_inl {n : ℕ} (z : (Fin n → ℂ) × (Fin n → ℂ)) (j : Fin n) :
    phaseEquiv n z (Sum.inl j) = z.1 j := rfl

@[simp]
lemma phaseEquiv_apply_inr {n : ℕ} (z : (Fin n → ℂ) × (Fin n → ℂ)) (j : Fin n) :
    phaseEquiv n z (Sum.inr j) = z.2 j := rfl

@[simp]
lemma phaseEquiv_symm_apply {n : ℕ} (x : Fin n ⊕ Fin n → ℂ) :
    (phaseEquiv n).symm x = (fun j ↦ x (Sum.inl j), fun j ↦ x (Sum.inr j)) := rfl

lemma phaseEquiv_symm_single_inl {n : ℕ} (j : Fin n) :
    (phaseEquiv n).symm (Pi.single (Sum.inl j) (1 : ℂ)) = (Pi.single j (1 : ℂ), 0) := by
  ext i
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]

lemma phaseEquiv_symm_single_inr {n : ℕ} (j : Fin n) :
    (phaseEquiv n).symm (Pi.single (Sum.inr j) (1 : ℂ)) = (0, Pi.single j (1 : ℂ)) := by
  ext i
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]

/-- The continuous linear endomorphism of phase space induced by a $2n \times 2n$ matrix
acting on `Fin n ⊕ Fin n → ℂ`. -/
noncomputable def matToPhaseCLM {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    ((Fin n → ℂ) × (Fin n → ℂ)) →L[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)) :=
  (phaseEquiv n).symm.toContinuousLinearMap.comp
    ((Matrix.mulVecLin A).toContinuousLinearMap.comp (phaseEquiv n).toContinuousLinearMap)

@[simp]
lemma matToPhaseCLM_apply {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (z : (Fin n → ℂ) × (Fin n → ℂ)) :
    matToPhaseCLM A z = (phaseEquiv n).symm (A.mulVec (phaseEquiv n z)) := rfl

/-- The continuous linear equivalence of phase space induced by an invertible $2n \times 2n$
matrix. -/
noncomputable def glToPhaseCLE {n : ℕ} (A : GL (Fin n ⊕ Fin n) ℂ) :
    ((Fin n → ℂ) × (Fin n → ℂ)) ≃L[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)) :=
  ContinuousLinearEquiv.equivOfInverse (matToPhaseCLM A.val) (matToPhaseCLM (A⁻¹).val)
    (fun z ↦ by
      simp only [matToPhaseCLM_apply, ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec]
      have h1 : (A⁻¹).val * A.val = 1 := Units.inv_mul A
      rw [h1, Matrix.one_mulVec, ContinuousLinearEquiv.symm_apply_apply])
    (fun z ↦ by
      simp only [matToPhaseCLM_apply, ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec]
      have h1 : A.val * (A⁻¹).val = 1 := Units.mul_inv A
      rw [h1, Matrix.one_mulVec, ContinuousLinearEquiv.symm_apply_apply])

@[simp]
lemma glToPhaseCLE_toCLM {n : ℕ} (A : GL (Fin n ⊕ Fin n) ℂ) :
    (glToPhaseCLE A : ((Fin n → ℂ) × (Fin n → ℂ)) →L[ℂ] ((Fin n → ℂ) × (Fin n → ℂ))) =
      matToPhaseCLM A.val := by
  apply ContinuousLinearMap.ext
  intro z
  rfl

end PhaseEquiv

section HomogeneousPolynomialComponents

private lemma mvPoly_eq_zero_of_aeval_zero {σ : Type*} [Finite σ]
    {p : MvPolynomial σ ℂ} (hp : ∀ y : σ → ℂ, MvPolynomial.aeval y p = 0) : p = 0 := by
  have hmem : p ∈ MvPolynomial.vanishingIdeal ℂ
      (MvPolynomial.zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ))) := fun y _ ↦ hp y
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ)
    (⊥ : Ideal (MvPolynomial σ ℂ))] at hmem
  exact Ideal.mem_bot.mp hmem

/-- Polynomial identity over $\mathbb{C}$: two multivariate polynomials in finitely many variables
that agree at all complex points are equal. -/
lemma mvPoly_eq_of_aeval_eq {σ : Type*} [Finite σ] {p q : MvPolynomial σ ℂ}
    (h : ∀ y : σ → ℂ, MvPolynomial.aeval y p = MvPolynomial.aeval y q) : p = q := by
  refine sub_eq_zero.mp (mvPoly_eq_zero_of_aeval_zero fun y ↦ ?_)
  rw [map_sub, h y, sub_self]

/-- The finite set of all multi-indices `m : σ →₀ ℕ` of total degree `d`. -/
noncomputable def degFinset (σ : Type*) [Fintype σ] [DecidableEq σ] (d : ℕ) : Finset (σ →₀ ℕ) :=
  ((Finset.univ : Finset (σ → Fin (d + 1))).image
    (fun g ↦ Finsupp.equivFunOnFinite.symm fun i ↦ (g i).val)).filter
      (fun m ↦ m.degree = d)

@[simp]
lemma mem_degFinset {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ} {m : σ →₀ ℕ} :
    m ∈ degFinset σ d ↔ m.degree = d := by
  simp only [degFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hdeg
  have hle : ∀ i : σ, m i < d + 1 := fun i ↦ by
    have h1 : m i ≤ m.degree := by
      rw [Finsupp.degree]
      by_cases hi : i ∈ m.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]
        exact Nat.zero_le _
    omega
  refine ⟨fun i ↦ ⟨m i, hle i⟩, ?_⟩
  ext i
  simp

/-- The degree-`d` homogeneous polynomial component of a multivariate formal power series in
finitely many variables. -/
noncomputable def homogPoly {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ)
    (f : MvPowerSeries σ ℂ) : MvPolynomial σ ℂ :=
  ∑ m ∈ degFinset σ d, MvPolynomial.monomial m (MvPowerSeries.coeff m f)

@[simp]
lemma coeff_homogPoly {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ)
    (f : MvPowerSeries σ ℂ) (m : σ →₀ ℕ) :
    (homogPoly d f).coeff m =
      if m.degree = d then MvPowerSeries.coeff m f else 0 := by
  rw [homogPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m.degree = d
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [hkm]
    · intro hnot
      exact (hnot (mem_degFinset.mpr hm)).elim
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k ≠ m := fun h ↦ hm (h ▸ mem_degFinset.mp hk)
    simp [hkm]

lemma coe_homogPoly {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ) (f : MvPowerSeries σ ℂ) :
    (homogPoly d f : MvPowerSeries σ ℂ) = MvPowerSeries.homogeneousComponent d f := by
  ext m
  rw [MvPolynomial.coeff_coe, coeff_homogPoly, MvPowerSeries.coeff_homogeneousComponent]

lemma isHomogeneous_homogPoly {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ)
    (f : MvPowerSeries σ ℂ) : (homogPoly d f).IsHomogeneous d := by
  intro m hm
  rw [coeff_homogPoly] at hm
  split_ifs at hm with h
  · rwa [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  · exact (hm rfl).elim

lemma homogPoly_zero {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ) :
    homogPoly d (0 : MvPowerSeries σ ℂ) = 0 := by
  ext m; simp

lemma homogPoly_add {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ)
    (f g : MvPowerSeries σ ℂ) :
    homogPoly d (f + g) = homogPoly d f + homogPoly d g := by
  ext m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_homogPoly, map_add]
  by_cases h : m.degree = d <;> simp [h]

lemma homogPoly_sub {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ)
    (f g : MvPowerSeries σ ℂ) :
    homogPoly d (f - g) = homogPoly d f - homogPoly d g := by
  ext m
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_homogPoly, map_sub]
  by_cases h : m.degree = d <;> simp [h]

lemma homogPoly_neg {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ)
    (f : MvPowerSeries σ ℂ) :
    homogPoly d (-f) = -homogPoly d f := by
  ext m
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_homogPoly, map_neg]
  by_cases h : m.degree = d <;> simp [h]

lemma homogPoly_sum {σ ι : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ) (s : Finset ι)
    (f : ι → MvPowerSeries σ ℂ) :
    homogPoly d (∑ i ∈ s, f i) = ∑ i ∈ s, homogPoly d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homogPoly_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, homogPoly_add, ih, Finset.sum_insert ha]

lemma homogPoly_C_mul {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ) (c : ℂ)
    (f : MvPowerSeries σ ℂ) :
    homogPoly d (MvPowerSeries.C c * f) = MvPolynomial.C c * homogPoly d f := by
  ext m
  simp only [coeff_homogPoly, MvPolynomial.coeff_C_mul, MvPowerSeries.coeff_C_mul]
  by_cases h : m.degree = d <;> simp [h]

lemma homogPoly_of_lt_order {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : MvPowerSeries σ ℂ} {d : ℕ} (h : (d : ℕ∞) < f.order) : homogPoly d f = 0 := by
  apply MvPolynomial.coe_injective
  rw [coe_homogPoly, MvPolynomial.coe_zero]
  exact MvPowerSeries.homogeneousComponent_of_lt_order_eq_zero h

lemma homogPoly_order_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) : homogPoly f.order.toNat f ≠ 0 := by
  intro h0
  have h1 : MvPowerSeries.homogeneousComponent f.order.toNat f = 0 := by
    rw [← coe_homogPoly, h0, MvPolynomial.coe_zero]
  exact MvPowerSeries.homogeneousComponent_of_order
    ((MvPowerSeries.ne_zero_iff_order_finite).mp hf) h1

lemma homogPoly_mul_of_le_order {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f g : MvPowerSeries σ ℂ} {p q : ℕ}
    (hf : (p : ℕ∞) ≤ f.order) (hg : (q : ℕ∞) ≤ g.order) :
    homogPoly (p + q) (f * g) = homogPoly p f * homogPoly q g := by
  apply MvPolynomial.coe_injective
  rw [coe_homogPoly, MvPolynomial.coe_mul, coe_homogPoly, coe_homogPoly]
  exact MvPowerSeries.homogeneousComponent_mul_of_le_order hf hg

lemma homogPoly_mul {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ)
    (f g : MvPowerSeries σ ℂ) :
    homogPoly d (f * g) =
      ∑ ij ∈ Finset.antidiagonal d, homogPoly ij.1 f * homogPoly ij.2 g := by
  ext m
  rw [coeff_homogPoly, MvPowerSeries.coeff_mul, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, coeff_homogPoly]
  by_cases hm : m.degree = d
  · simp only [hm, ↓reduceIte]
    trans ∑ kl ∈ Finset.antidiagonal m,
        ∑ ij ∈ Finset.antidiagonal d,
          (if kl.1.degree = ij.1 then MvPowerSeries.coeff kl.1 f else 0) *
            (if kl.2.degree = ij.2 then MvPowerSeries.coeff kl.2 g else 0)
    · refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hsum : kl.1.degree + kl.2.degree = d := by
        rw [← map_add, Finset.mem_antidiagonal.mp hkl, hm]
      rw [Finset.sum_eq_single (kl.1.degree, kl.2.degree)]
      · simp
      · intro ij _ hne
        by_cases h1 : kl.1.degree = ij.1
        · have h2 : kl.2.degree ≠ ij.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
          simp [h1, h2]
        · simp [h1]
      · intro hnot
        exact (hnot (Finset.mem_antidiagonal.mpr hsum)).elim
    · rw [Finset.sum_comm]
  · simp only [hm, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun ij hij ↦ Finset.sum_eq_zero fun kl hkl ↦ ?_
    by_cases h1 : kl.1.degree = ij.1
    · by_cases h2 : kl.2.degree = ij.2
      · exfalso
        apply hm
        rw [← Finset.mem_antidiagonal.mp hkl, map_add, h1, h2, Finset.mem_antidiagonal.mp hij]
      · simp [h2]
    · simp [h1]

lemma pderiv_homogPoly {σ : Type*} [Fintype σ] [DecidableEq σ] (k : σ) (d : ℕ)
    (f : MvPowerSeries σ ℂ) :
    MvPolynomial.pderiv k (homogPoly (d + 1) f) = homogPoly d (MvPowerSeries.pderiv k f) := by
  ext m
  rw [MvPolynomial.coeff_pderiv, coeff_homogPoly, coeff_homogPoly, MvPowerSeries.coeff_pderiv]
  have hdeg : (m + Finsupp.single k 1).degree = m.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  rw [hdeg]
  by_cases h : m.degree = d <;> simp [h]

lemma mvPowerSeries_eq_of_homogPoly_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f g : MvPowerSeries σ ℂ} (h : ∀ d : ℕ, homogPoly d f = homogPoly d g) : f = g := by
  ext m
  have hm := congrArg (fun p : MvPolynomial σ ℂ ↦ p.coeff m) (h m.degree)
  simpa only [coeff_homogPoly, ↓reduceIte] using hm

end HomogeneousPolynomialComponents

section TaylorSeries

private lemma exists_pos_nnreal_lt_ennreal {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ R : ℝ≥0, 0 < (R : ℝ) ∧ (R : ℝ≥0∞) < r := by
  by_cases htop : r = ⊤
  · subst htop
    exact ⟨1, zero_lt_one, ENNReal.coe_lt_top⟩
  · have hpos : (0 : ℝ≥0) < r.toNNReal := ENNReal.toNNReal_pos hr.ne' htop
    refine ⟨r.toNNReal / 2, half_pos (NNReal.coe_pos.mpr hpos), ?_⟩
    rw [← ENNReal.coe_toNNReal htop]
    exact ENNReal.coe_lt_coe.mpr (half_lt_self hpos)

private noncomputable def multilinearToPoly {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ)
    (m : ContinuousMultilinearMap ℂ (fun _ : Fin d ↦ σ → ℂ) ℂ) : MvPolynomial σ ℂ :=
  ∑ g : Fin d → σ,
    MvPolynomial.monomial (∑ j : Fin d, Finsupp.single (g j) 1)
      (m fun j ↦ Pi.single (g j) (1 : ℂ))

private lemma aeval_multilinearToPoly {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ)
    (m : ContinuousMultilinearMap ℂ (fun _ : Fin d ↦ σ → ℂ) ℂ) (y : σ → ℂ) :
    MvPolynomial.aeval y (multilinearToPoly d m) = m (fun _ ↦ y) := by
  have hy : (fun _ : Fin d ↦ y) = fun _ ↦ ∑ k : σ, y k • Pi.single k (1 : ℂ) := by
    ext _ i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hy, ContinuousMultilinearMap.map_sum_finset]
  simp only [multilinearToPoly, map_sum, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
    RingHom.id_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
  congr 1
  have hprod : ∀ s : Finset (Fin d),
      (∑ j ∈ s, Finsupp.single (g j) 1).prod (fun k e ↦ y k ^ e) = ∏ j ∈ s, y (g j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        ih]
      simp [Finsupp.prod_single_index]
  exact hprod Finset.univ

private lemma isHomogeneous_multilinearToPoly {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ)
    (m : ContinuousMultilinearMap ℂ (fun _ : Fin d ↦ σ → ℂ) ℂ) :
    (multilinearToPoly d m).IsHomogeneous d := by
  rw [multilinearToPoly]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun g _ ↦ ?_
  intro k hk
  rw [MvPolynomial.coeff_monomial] at hk
  split_ifs at hk with heq
  · subst heq
    rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
    simp [map_sum, Finsupp.degree_single]
  · exact (hk rfl).elim

/-- The formal Taylor power series at $0$ associated to a formal multilinear series
`p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ`. -/
noncomputable def fmsToMvPowerSeries {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) : MvPowerSeries σ ℂ :=
  fun m ↦
    (∑ g : Fin m.degree → σ,
      MvPolynomial.monomial (∑ j : Fin m.degree, Finsupp.single (g j) 1)
        (p m.degree fun j ↦ Pi.single (g j) (1 : ℂ))).coeff m

private lemma homogPoly_fmsToMvPowerSeries {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (d : ℕ) :
    homogPoly d (fmsToMvPowerSeries p) = multilinearToPoly d (p d) := by
  ext m
  rw [coeff_homogPoly]
  split_ifs with h
  · subst h
    rw [MvPowerSeries.coeff_apply]
    rfl
  · symm
    by_contra hne
    have hdeg := isHomogeneous_multilinearToPoly d (p d) hne
    rw [Pi.one_def, ← Finsupp.degree_eq_weight_one] at hdeg
    exact h hdeg

lemma aeval_homogPoly_fmsToMvPowerSeries {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (d : ℕ) (y : σ → ℂ) :
    MvPolynomial.aeval y (homogPoly d (fmsToMvPowerSeries p)) = p d (fun _ ↦ y) := by
  rw [homogPoly_fmsToMvPowerSeries, aeval_multilinearToPoly]

private lemma radial_hasSum_and_tail_bound {σ : Type*} [Fintype σ]
    {g : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ} {r : ℝ≥0∞}
    (hr : HasFPowerSeriesOnBall g p 0 r) (R : ℝ≥0) (hR : (R : ℝ≥0∞) < r) :
    Summable (fun d : ℕ ↦ ‖p d‖ * (R : ℝ) ^ d) ∧
      ∀ x : σ → ℂ, ‖x‖ ≤ R → HasSum (fun d : ℕ ↦ p d (fun _ ↦ x)) (g x) := by
  have hRp : (R : ℝ≥0∞) < p.radius := hR.trans_le hr.r_le
  refine ⟨p.summable_norm_mul_pow hRp, fun x hx ↦ ?_⟩
  have hle : (‖x‖₊ : ℝ≥0∞) ≤ R := ENNReal.coe_le_coe.mpr hx
  have hx_ball : x ∈ Metric.eball (0 : σ → ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact lt_of_le_of_lt hle hR
  simpa only [zero_add] using hr.hasSum hx_ball

private lemma series_1d_coeff_eq {a b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (ha : Summable fun d ↦ ‖a d‖ * δ ^ d) (hb : Summable fun d ↦ ‖b d‖ * δ ^ d)
    (heq : ∀ t : ℂ, ‖t‖ < δ → (∑' d : ℕ, t ^ d * a d) = ∑' d : ℕ, t ^ d * b d) :
    ∀ d : ℕ, a d = b d := by
  have hsub : Summable fun d ↦ ‖a d - b d‖ * δ ^ d := by
    refine Summable.of_nonneg_of_le (fun d ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hδ.le _))
      (fun d ↦ ?_) (ha.add hb)
    calc
      ‖a d - b d‖ * δ ^ d ≤ (‖a d‖ + ‖b d‖) * δ ^ d :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hδ.le _)
      _ = ‖a d‖ * δ ^ d + ‖b d‖ * δ ^ d := add_mul _ _ _
  have hsum_zero : ∀ t : ℂ, ‖t‖ < δ → (∑' d : ℕ, t ^ d * (a d - b d)) = 0 := by
    intro t ht
    have hnorm_a : Summable fun d ↦ ‖t ^ d * a d‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) ha
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht.le _) (norm_nonneg _)
    have hnorm_b : Summable fun d ↦ ‖t ^ d * b d‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hb
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht.le _) (norm_nonneg _)
    have h1 : (∑' d : ℕ, t ^ d * (a d - b d)) =
        (∑' d : ℕ, t ^ d * a d) - (∑' d : ℕ, t ^ d * b d) := by
      simp_rw [mul_sub]
      exact Summable.tsum_sub hnorm_a.of_norm hnorm_b.of_norm
    rw [h1, heq t ht, sub_self]
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    apply sub_eq_zero.mp
    let c : ℕ → ℂ := fun k ↦ a k - b k
    have hc_lt : ∀ k < d, c k = 0 := fun k hk ↦ sub_eq_zero.mpr (ih k hk)
    let S : ℝ := ∑' k : ℕ, ‖c (k + d + 1)‖ * δ ^ k
    have htail_summ : Summable fun k : ℕ ↦ ‖c (k + d + 1)‖ * δ ^ k := by
      have hshift : Summable fun k : ℕ ↦ ‖c (k + d + 1)‖ * δ ^ (k + d + 1) :=
        (summable_nat_add_iff (d + 1)).mpr hsub
      have hdiv := hshift.mul_right ((δ ^ (d + 1))⁻¹)
      refine hdiv.congr fun k ↦ ?_
      rw [show k + d + 1 = k + (d + 1) by omega, pow_add, mul_assoc, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hδ.ne'), mul_one]
    have hbound : ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → ‖c d‖ ≤ ‖t‖ * S := by
      intro t ht0 htd
      have ht_ne : t ≠ 0 := norm_pos_iff.mp ht0
      have hnorm_c : Summable fun k ↦ ‖t ^ k * c k‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsub
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htd.le _) (norm_nonneg _)
      have hsplit := hnorm_c.of_norm.sum_add_tsum_nat_add (d + 1)
      have h0 : (∑' k : ℕ, t ^ k * c k) = 0 := hsum_zero t htd
      rw [h0] at hsplit
      have hfin : (∑ k ∈ Finset.range (d + 1), t ^ k * c k) = t ^ d * c d := by
        rw [Finset.sum_range_succ]
        have hz : (∑ k ∈ Finset.range d, t ^ k * c k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [hc_lt k (Finset.mem_range.mp hk), mul_zero]
        rw [hz, zero_add]
      rw [hfin] at hsplit
      have hcd : t ^ d * c d = -(∑' k : ℕ, t ^ (k + (d + 1)) * c (k + (d + 1))) :=
        eq_neg_of_add_eq_zero_left hsplit
      have hfactor : ∀ k : ℕ, t ^ (k + (d + 1)) * c (k + (d + 1)) =
          t ^ d * (t * (t ^ k * c (k + d + 1))) := fun k ↦ by
        rw [show k + (d + 1) = k + d + 1 by omega]
        rw [show k + d + 1 = d + 1 + k by omega, pow_add, pow_add, pow_one]
        ring
      simp_rw [hfactor] at hcd
      rw [tsum_mul_left, tsum_mul_left] at hcd
      have hcd' : c d = -(t * ∑' k : ℕ, t ^ k * c (k + d + 1)) := by
        apply mul_left_cancel₀ (pow_ne_zero d ht_ne)
        simpa [mul_neg] using hcd
      rw [hcd', norm_neg, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg t)
      have hsumm_tail : Summable fun k : ℕ ↦ ‖t ^ k * c (k + d + 1)‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) htail_summ
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htd.le _) (norm_nonneg _)
      calc
        ‖∑' k : ℕ, t ^ k * c (k + d + 1)‖ ≤ ∑' k : ℕ, ‖t ^ k * c (k + d + 1)‖ :=
          norm_tsum_le_tsum_norm hsumm_tail
        _ ≤ ∑' k : ℕ, ‖c (k + d + 1)‖ * δ ^ k := by
          refine hsumm_tail.tsum_le_tsum (fun k ↦ ?_) htail_summ
          rw [norm_mul, norm_pow, mul_comm]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) htd.le _) (norm_nonneg _)
    by_contra hne
    have hpos : 0 < ‖c d‖ := norm_pos_iff.mpr hne
    have hS0 : 0 ≤ S := tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hδ.le _)
    let ε : ℝ := min (δ / 2) (‖c d‖ / (2 * (S + 1)))
    have hε_pos : 0 < ε := lt_min (half_pos hδ) (div_pos hpos (by positivity))
    have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hle := hbound (ε : ℂ) (by simpa [Complex.norm_real, abs_of_pos hε_pos])
      (by simpa [Complex.norm_real, abs_of_pos hε_pos])
    rw [Complex.norm_real, Real.norm_of_nonneg hε_pos.le] at hle
    have hε_le : ε ≤ ‖c d‖ / (2 * (S + 1)) := min_le_right _ _
    have hcontra : ‖c d‖ ≤ ‖c d‖ / 2 := calc
      ‖c d‖ ≤ ε * S := hle
      _ ≤ (‖c d‖ / (2 * (S + 1))) * S := mul_le_mul_of_nonneg_right hε_le hS0
      _ ≤ (‖c d‖ / (2 * (S + 1))) * (S + 1) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hpos.le (by positivity))
      _ = ‖c d‖ / 2 := by field_simp [show S + 1 ≠ 0 by linarith]
    linarith

private lemma fmsToMvPowerSeries_eq_of_hasFPowerSeriesAt {σ : Type*} [Fintype σ] [DecidableEq σ]
    {g : (σ → ℂ) → ℂ} {p₁ p₂ : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hp₁ : HasFPowerSeriesAt g p₁ 0) (hp₂ : HasFPowerSeriesAt g p₂ 0) :
    fmsToMvPowerSeries p₁ = fmsToMvPowerSeries p₂ := by
  obtain ⟨r₁, hr₁⟩ := hp₁
  obtain ⟨r₂, hr₂⟩ := hp₂
  obtain ⟨R, hR_pos, hR_lt⟩ := exists_pos_nnreal_lt_ennreal (lt_min hr₁.r_pos hr₂.r_pos)
  obtain ⟨hs₁, hsum₁⟩ := radial_hasSum_and_tail_bound hr₁ R (hR_lt.trans_le (min_le_left _ _))
  obtain ⟨hs₂, hsum₂⟩ := radial_hasSum_and_tail_bound hr₂ R (hR_lt.trans_le (min_le_right _ _))
  refine mvPowerSeries_eq_of_homogPoly_eq fun d ↦ ?_
  refine mvPoly_eq_of_aeval_eq fun y ↦ ?_
  rw [aeval_homogPoly_fmsToMvPowerSeries, aeval_homogPoly_fmsToMvPowerSeries]
  let M : ℝ := ‖y‖ + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := (R : ℝ) / M
  have hδ_pos : 0 < δ := div_pos hR_pos hM_pos
  have hδ_mul : δ * ‖y‖ ≤ R := by
    dsimp [δ, M]
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    nlinarith [norm_nonneg y, show (0 : ℝ) ≤ R from R.coe_nonneg]
  have hnorm_le : ∀ (q : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (k : ℕ),
      ‖q k (fun _ ↦ y)‖ * δ ^ k ≤ ‖q k‖ * (R : ℝ) ^ k := fun q k ↦ by
    have hq : ‖q k (fun _ ↦ y)‖ ≤ ‖q k‖ * ‖y‖ ^ k := by
      simpa [Fin.prod_const] using (q k).le_opNorm (fun _ ↦ y)
    calc
      ‖q k (fun _ ↦ y)‖ * δ ^ k ≤ (‖q k‖ * ‖y‖ ^ k) * δ ^ k :=
        mul_le_mul_of_nonneg_right hq (pow_nonneg hδ_pos.le _)
      _ = ‖q k‖ * (δ * ‖y‖) ^ k := by rw [mul_pow]; ring
      _ ≤ ‖q k‖ * (R : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hδ_pos.le (norm_nonneg _)) hδ_mul _) (norm_nonneg _)
  have ha_s : Summable fun k ↦ ‖p₁ k (fun _ ↦ y)‖ * δ ^ k :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hδ_pos.le _))
      (fun k ↦ hnorm_le p₁ k) hs₁
  have hb_s : Summable fun k ↦ ‖p₂ k (fun _ ↦ y)‖ * δ ^ k :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hδ_pos.le _))
      (fun k ↦ hnorm_le p₂ k) hs₂
  refine series_1d_coeff_eq hδ_pos ha_s hb_s (fun t ht ↦ ?_) d
  have hty : ‖t • y‖ ≤ R := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right ht.le (norm_nonneg y)).trans hδ_mul
  have h1t : (∑' k : ℕ, t ^ k * p₁ k (fun _ ↦ y)) = g (t • y) := by
    rw [← (hsum₁ (t • y) hty).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Fin.prod_const]
  have h2t : (∑' k : ℕ, t ^ k * p₂ k (fun _ ↦ y)) = g (t • y) := by
    rw [← (hsum₂ (t • y) hty).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Fin.prod_const]
  rw [h1t, h2t]

/-- The formal Taylor power series at $0$ of a function `g : (σ → ℂ) → ℂ`, defined via a
chosen `HasFPowerSeriesAt g p 0` when `g` is analytic at $0$, and $0$ otherwise. -/
noncomputable def taylorSeries {σ : Type*} [Fintype σ] [DecidableEq σ]
    (g : (σ → ℂ) → ℂ) : MvPowerSeries σ ℂ :=
  by
    classical
    exact if h : AnalyticAt ℂ g 0 then fmsToMvPowerSeries h.choose else 0

private lemma taylorSeries_eq_fmsToMvPowerSeries {σ : Type*} [Fintype σ] [DecidableEq σ]
    {g : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hp : HasFPowerSeriesAt g p 0) :
    taylorSeries g = fmsToMvPowerSeries p := by
  classical
  have hg : AnalyticAt ℂ g 0 := ⟨p, hp⟩
  rw [taylorSeries, dite_eq_left hg]
  exact fmsToMvPowerSeries_eq_of_hasFPowerSeriesAt hg.choose_spec hp

lemma aeval_homogPoly_taylorSeries {σ : Type*} [Fintype σ] [DecidableEq σ]
    {g : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hp : HasFPowerSeriesAt g p 0) (d : ℕ) (y : σ → ℂ) :
    MvPolynomial.aeval y (homogPoly d (taylorSeries g)) = p d (fun _ ↦ y) := by
  rw [taylorSeries_eq_fmsToMvPowerSeries hp, aeval_homogPoly_fmsToMvPowerSeries]

lemma taylorSeries_congr {σ : Type*} [Fintype σ] [DecidableEq σ] {g₁ g₂ : (σ → ℂ) → ℂ}
    (h : g₁ =ᶠ[𝓝 0] g₂) : taylorSeries g₁ = taylorSeries g₂ := by
  classical
  by_cases h₁ : AnalyticAt ℂ g₁ 0
  · obtain ⟨p, hp⟩ := h₁
    have hp₂ : HasFPowerSeriesAt g₂ p 0 := hp.congr h
    rw [taylorSeries_eq_fmsToMvPowerSeries hp, taylorSeries_eq_fmsToMvPowerSeries hp₂]
  · have h₂ : ¬ AnalyticAt ℂ g₂ 0 := fun h₂ ↦ h₁ (h₂.congr h.symm)
    rw [taylorSeries, dite_eq_right h₁, taylorSeries, dite_eq_right h₂]

lemma taylorSeries_eq_zero_iff {σ : Type*} [Fintype σ] [DecidableEq σ] {g : (σ → ℂ) → ℂ}
    (hg : AnalyticAt ℂ g 0) : taylorSeries g = 0 ↔ g =ᶠ[𝓝 0] 0 := by
  obtain ⟨p, r, hr⟩ := hg
  have hp : HasFPowerSeriesAt g p 0 := ⟨r, hr⟩
  constructor
  · intro h0
    filter_upwards [Metric.eball_mem_nhds (0 : σ → ℂ) hr.r_pos] with y hy
    have hsum := hr.hasSum hy
    rw [zero_add] at hsum
    have hterm : ∀ d : ℕ, p d (fun _ ↦ y) = 0 := fun d ↦ by
      rw [← aeval_homogPoly_taylorSeries hp d y, h0, homogPoly_zero, map_zero]
    simp only [hterm] at hsum
    exact hsum.unique hasSum_zero
  · intro hev
    rw [taylorSeries_congr hev]
    have h0 : HasFPowerSeriesAt (0 : (σ → ℂ) → ℂ)
        (constFormalMultilinearSeries ℂ (σ → ℂ) (0 : ℂ)) 0 := hasFPowerSeriesAt_const
    rw [taylorSeries_eq_fmsToMvPowerSeries h0]
    refine mvPowerSeries_eq_of_homogPoly_eq fun d ↦ ?_
    refine mvPoly_eq_of_aeval_eq fun y ↦ ?_
    rw [aeval_homogPoly_fmsToMvPowerSeries, homogPoly_zero, map_zero]
    cases d <;> simp [constFormalMultilinearSeries]

lemma taylorSeries_const {σ : Type*} [Fintype σ] [DecidableEq σ] (c : ℂ) :
    taylorSeries (fun _ : σ → ℂ ↦ c) = MvPowerSeries.C c := by
  have hp : HasFPowerSeriesAt (fun _ : σ → ℂ ↦ c)
      (constFormalMultilinearSeries ℂ (σ → ℂ) c) 0 :=
    hasFPowerSeriesAt_const
  rw [taylorSeries_eq_fmsToMvPowerSeries hp]
  refine mvPowerSeries_eq_of_homogPoly_eq fun d ↦ ?_
  refine mvPoly_eq_of_aeval_eq fun y ↦ ?_
  rw [aeval_homogPoly_fmsToMvPowerSeries]
  cases d with
  | zero =>
    have hpoly : homogPoly 0 (MvPowerSeries.C c : MvPowerSeries σ ℂ) = MvPolynomial.C c := by
      ext m
      rw [coeff_homogPoly, MvPolynomial.coeff_C, MvPowerSeries.coeff_C]
      by_cases hm : m = 0
      · subst hm; simp
      · have hdeg : m.degree ≠ 0 := by
          intro h0
          apply hm
          ext i
          have hle : m i ≤ m.degree := by
            rw [Finsupp.degree]
            by_cases hi : i ∈ m.support
            · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
            · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
        simp [hdeg, Ne.symm hm]
    rw [hpoly]
    simp [constFormalMultilinearSeries]
  | succ d =>
    have hpoly : homogPoly (d + 1) (MvPowerSeries.C c : MvPowerSeries σ ℂ) = 0 := by
      ext m
      rw [coeff_homogPoly, AddMonoidAlgebra.coeff_zero, MvPowerSeries.coeff_C]
      split_ifs with h1 h2
      · subst h2; simp at h1
      · rfl
      · rfl
    rw [hpoly, map_zero]
    simp [constFormalMultilinearSeries]

lemma taylorSeries_add {σ : Type*} [Fintype σ] [DecidableEq σ] {g₁ g₂ : (σ → ℂ) → ℂ}
    (h₁ : AnalyticAt ℂ g₁ 0) (h₂ : AnalyticAt ℂ g₂ 0) :
    taylorSeries (fun x ↦ g₁ x + g₂ x) = taylorSeries g₁ + taylorSeries g₂ := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  have hsum : HasFPowerSeriesAt (fun x ↦ g₁ x + g₂ x) (p₁ + p₂) 0 := hp₁.add hp₂
  refine mvPowerSeries_eq_of_homogPoly_eq fun d ↦ ?_
  refine mvPoly_eq_of_aeval_eq fun y ↦ ?_
  rw [homogPoly_add, map_add, aeval_homogPoly_taylorSeries hsum,
    aeval_homogPoly_taylorSeries hp₁, aeval_homogPoly_taylorSeries hp₂]
  rfl

lemma taylorSeries_neg {σ : Type*} [Fintype σ] [DecidableEq σ] {g : (σ → ℂ) → ℂ}
    (hg : AnalyticAt ℂ g 0) :
    taylorSeries (fun x ↦ -g x) = -taylorSeries g := by
  obtain ⟨p, hp⟩ := hg
  have hneg : HasFPowerSeriesAt (fun x ↦ -g x) (-p) 0 := hp.neg
  refine mvPowerSeries_eq_of_homogPoly_eq fun d ↦ ?_
  refine mvPoly_eq_of_aeval_eq fun y ↦ ?_
  rw [homogPoly_neg, map_neg, aeval_homogPoly_taylorSeries hneg,
    aeval_homogPoly_taylorSeries hp]
  rfl

lemma taylorSeries_sub {σ : Type*} [Fintype σ] [DecidableEq σ] {g₁ g₂ : (σ → ℂ) → ℂ}
    (h₁ : AnalyticAt ℂ g₁ 0) (h₂ : AnalyticAt ℂ g₂ 0) :
    taylorSeries (fun x ↦ g₁ x - g₂ x) = taylorSeries g₁ - taylorSeries g₂ := by
  have heq : (fun x ↦ g₁ x - g₂ x) = (fun x ↦ g₁ x + -g₂ x) := by ext x; ring
  rw [heq, taylorSeries_add h₁ h₂.fun_neg, taylorSeries_neg h₂, sub_eq_add_neg]

private lemma summable_antidiagonal_mul_pow {a b : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (ha : Summable fun k ↦ ‖a k‖ * δ ^ k) (hb : Summable fun k ↦ ‖b k‖ * δ ^ k) :
    Summable fun k ↦ ‖∑ ij ∈ Finset.antidiagonal k, a ij.1 * b ij.2‖ * δ ^ k := by
  have ha' : Summable fun k ↦ ‖(δ : ℂ) ^ k * a k‖ := ha.congr fun k ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le, mul_comm]
  have hb' : Summable fun k ↦ ‖(δ : ℂ) ^ k * b k‖ := hb.congr fun k ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le, mul_comm]
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm ha' hb'
  refine h1.congr fun k ↦ ?_
  have hfac : (∑ ij ∈ Finset.antidiagonal k,
      ((δ : ℂ) ^ ij.1 * a ij.1) * ((δ : ℂ) ^ ij.2 * b ij.2)) =
      (δ : ℂ) ^ k * ∑ ij ∈ Finset.antidiagonal k, a ij.1 * b ij.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hij, pow_add]; ring
  rw [hfac, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le, mul_comm]

lemma taylorSeries_mul {σ : Type*} [Fintype σ] [DecidableEq σ] {g₁ g₂ : (σ → ℂ) → ℂ}
    (h₁ : AnalyticAt ℂ g₁ 0) (h₂ : AnalyticAt ℂ g₂ 0) :
    taylorSeries (fun x ↦ g₁ x * g₂ x) = taylorSeries g₁ * taylorSeries g₂ := by
  have h₁₂ : AnalyticAt ℂ (fun x ↦ g₁ x * g₂ x) 0 := h₁.mul h₂
  obtain ⟨p₁, r₁, hr₁⟩ := h₁
  obtain ⟨p₂, r₂, hr₂⟩ := h₂
  obtain ⟨p₁₂, r₁₂, hr₁₂⟩ := h₁₂
  have hp₁ : HasFPowerSeriesAt g₁ p₁ 0 := ⟨r₁, hr₁⟩
  have hp₂ : HasFPowerSeriesAt g₂ p₂ 0 := ⟨r₂, hr₂⟩
  have hp₁₂ : HasFPowerSeriesAt (fun x ↦ g₁ x * g₂ x) p₁₂ 0 := ⟨r₁₂, hr₁₂⟩
  refine mvPowerSeries_eq_of_homogPoly_eq fun d ↦ ?_
  refine mvPoly_eq_of_aeval_eq fun y ↦ ?_
  rw [homogPoly_mul, map_sum]
  simp_rw [map_mul, aeval_homogPoly_taylorSeries hp₁, aeval_homogPoly_taylorSeries hp₂]
  rw [aeval_homogPoly_taylorSeries hp₁₂]
  let r : ℝ≥0∞ := min (min r₁ r₂) r₁₂
  have hr_pos : 0 < r := lt_min (lt_min hr₁.r_pos hr₂.r_pos) hr₁₂.r_pos
  obtain ⟨R, hR_pos, hR_lt⟩ := exists_pos_nnreal_lt_ennreal hr_pos
  have hR₁ : (R : ℝ≥0∞) < r₁ :=
    hR_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hR₂ : (R : ℝ≥0∞) < r₂ :=
    hR_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hR₁₂ : (R : ℝ≥0∞) < r₁₂ := hR_lt.trans_le (min_le_right _ _)
  obtain ⟨hs₁, hsum₁⟩ := radial_hasSum_and_tail_bound hr₁ R hR₁
  obtain ⟨hs₂, hsum₂⟩ := radial_hasSum_and_tail_bound hr₂ R hR₂
  obtain ⟨hs₁₂, hsum₁₂⟩ := radial_hasSum_and_tail_bound hr₁₂ R hR₁₂
  let M : ℝ := ‖y‖ + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := (R : ℝ) / M
  have hδ_pos : 0 < δ := div_pos hR_pos hM_pos
  have hδ_mul : δ * ‖y‖ ≤ R := by
    dsimp [δ, M]
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    nlinarith [norm_nonneg y, show (0 : ℝ) ≤ R from R.coe_nonneg]
  let a : ℕ → ℂ := fun k ↦ p₁ k (fun _ ↦ y)
  let b : ℕ → ℂ := fun k ↦ p₂ k (fun _ ↦ y)
  let c : ℕ → ℂ := fun k ↦ p₁₂ k (fun _ ↦ y)
  have hnorm_le : ∀ (q : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (k : ℕ),
      ‖q k (fun _ ↦ y)‖ * δ ^ k ≤ ‖q k‖ * (R : ℝ) ^ k := fun q k ↦ by
    have hq : ‖q k (fun _ ↦ y)‖ ≤ ‖q k‖ * ‖y‖ ^ k := by
      simpa [Fin.prod_const] using q k |>.le_opNorm (fun _ ↦ y)
    calc
      ‖q k (fun _ ↦ y)‖ * δ ^ k ≤ (‖q k‖ * ‖y‖ ^ k) * δ ^ k :=
        mul_le_mul_of_nonneg_right hq (pow_nonneg hδ_pos.le _)
      _ = ‖q k‖ * (δ * ‖y‖) ^ k := by rw [mul_pow]; ring
      _ ≤ ‖q k‖ * (R : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hδ_pos.le (norm_nonneg _)) hδ_mul _) (norm_nonneg _)
  have ha_s : Summable fun k ↦ ‖a k‖ * δ ^ k :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hδ_pos.le _))
      (fun k ↦ hnorm_le p₁ k) hs₁
  have hb_s : Summable fun k ↦ ‖b k‖ * δ ^ k :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hδ_pos.le _))
      (fun k ↦ hnorm_le p₂ k) hs₂
  have hc_s : Summable fun k ↦ ‖c k‖ * δ ^ k :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hδ_pos.le _))
      (fun k ↦ hnorm_le p₁₂ k) hs₁₂
  have hconv_s : Summable fun k ↦ ‖∑ ij ∈ Finset.antidiagonal k, a ij.1 * b ij.2‖ * δ ^ k :=
    summable_antidiagonal_mul_pow hδ_pos ha_s hb_s
  refine series_1d_coeff_eq hδ_pos hc_s hconv_s (fun t ht ↦ ?_) d
  have hty : ‖t • y‖ ≤ R := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right ht.le (norm_nonneg y)).trans hδ_mul
  have h1t : (∑' k : ℕ, t ^ k * a k) = g₁ (t • y) := by
    rw [← (hsum₁ (t • y) hty).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [a, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Fin.prod_const]
  have h2t : (∑' k : ℕ, t ^ k * b k) = g₂ (t • y) := by
    rw [← (hsum₂ (t • y) hty).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [b, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Fin.prod_const]
  have h12t : (∑' k : ℕ, t ^ k * c k) = g₁ (t • y) * g₂ (t • y) := by
    rw [← (hsum₁₂ (t • y) hty).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [c, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Fin.prod_const]
  have hna : Summable fun k ↦ ‖t ^ k * a k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht.le _) (norm_nonneg _))
      ha_s
  have hnb : Summable fun k ↦ ‖t ^ k * b k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht.le _) (norm_nonneg _))
      hb_s
  rw [h12t, ← h1t, ← h2t, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hna hnb]
  refine tsum_congr fun k ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]; ring

lemma taylorSeries_pow {σ : Type*} [Fintype σ] [DecidableEq σ] {g : (σ → ℂ) → ℂ}
    (hg : AnalyticAt ℂ g 0) (m : ℕ) :
    taylorSeries (fun x ↦ g x ^ m) = taylorSeries g ^ m := by
  induction m with
  | zero => simp [taylorSeries_const]
  | succ m ih =>
    simp only [pow_succ]
    rw [taylorSeries_mul (hg.fun_pow m) hg, ih]

lemma taylorSeries_sum {σ ι : Type*} [Fintype σ] [DecidableEq σ] (s : Finset ι)
    {g : ι → (σ → ℂ) → ℂ} (hg : ∀ i ∈ s, AnalyticAt ℂ (g i) 0) :
    taylorSeries (fun x ↦ ∑ i ∈ s, g i x) = ∑ i ∈ s, taylorSeries (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorSeries_const]
  | insert a s ha ih =>
    have hga : AnalyticAt ℂ (g a) 0 := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, AnalyticAt ℂ (g i) 0 := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_an : AnalyticAt ℂ (fun x ↦ ∑ i ∈ s, g i x) 0 :=
      Finset.analyticAt_fun_sum s hgs
    simp_rw [Finset.sum_insert ha]
    rw [taylorSeries_add hga hsum_an, ih hgs]

lemma taylorSeries_prod {σ ι : Type*} [Fintype σ] [DecidableEq σ] (s : Finset ι)
    {g : ι → (σ → ℂ) → ℂ} (hg : ∀ i ∈ s, AnalyticAt ℂ (g i) 0) :
    taylorSeries (fun x ↦ ∏ i ∈ s, g i x) = ∏ i ∈ s, taylorSeries (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorSeries_const]
  | insert a s ha ih =>
    have hga : AnalyticAt ℂ (g a) 0 := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, AnalyticAt ℂ (g i) 0 := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hprod_an : AnalyticAt ℂ (fun x ↦ ∏ i ∈ s, g i x) 0 :=
      Finset.analyticAt_fun_prod s hgs
    simp_rw [Finset.prod_insert ha]
    rw [taylorSeries_mul hga hprod_an, ih hgs]

private lemma hasDerivAt_aeval_add_smul_single {σ : Type*} [DecidableEq σ]
    (y : σ → ℂ) (k : σ) (P : MvPolynomial σ ℂ) :
    HasDerivAt (fun s : ℂ ↦ MvPolynomial.aeval (y + s • Pi.single k (1 : ℂ)) P)
      (MvPolynomial.aeval y (MvPolynomial.pderiv k P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero]
    exact hasDerivAt_const 0 _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p a hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, map_add]
    have hX : HasDerivAt (fun s : ℂ ↦ y a + s * if a = k then (1 : ℂ) else 0)
        (if k = a then (1 : ℂ) else 0) 0 := by
      by_cases h : a = k
      · subst h
        simpa using (hasDerivAt_id (0 : ℂ)).const_add (y a)
      · have h' : k ≠ a := Ne.symm h
        simpa [h, h'] using hasDerivAt_const (0 : ℂ) (y a)
    have hprod := hp.mul hX
    have h0 : y + (0 : ℂ) • Pi.single k (1 : ℂ) = y := by simp
    have hval : (y a + (0 : ℂ) * if a = k then (1 : ℂ) else 0) = y a := by simp
    rw [h0, hval] at hprod
    convert hprod using 1
    by_cases h : k = a
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h, mul_comm]

private lemma hasDerivAt_multilinear_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (d : ℕ) (m : ContinuousMultilinearMap ℂ (fun _ : Fin (1 + d) ↦ E) ℂ) (y v : E) :
    HasDerivAt (fun s : ℂ ↦ m (fun _ ↦ y + s • v))
      (∑ s : { s : Finset (Fin (1 + d)) // s.card = d },
        m (s.1.piecewise (fun _ ↦ y) (fun _ ↦ v))) 0 := by
  have hexpand : (fun s : ℂ ↦ m (fun _ ↦ y + s • v)) =
      fun s : ℂ ↦ ∑ g : Fin (1 + d) → Bool,
        s ^ (Finset.univ.filter fun i ↦ g i = true).card *
          m (fun i ↦ if g i then v else y) := by
    ext s
    have hsum : (fun _ : Fin (1 + d) ↦ y + s • v) =
        fun _ ↦ ∑ b : Bool, if b then s • v else y := by
      ext _; simp [add_comm]
    rw [hsum, ContinuousMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hsmul : (fun i : Fin (1 + d) ↦ if g i then s • v else y) =
        fun i ↦ (if g i then s else (1 : ℂ)) • (if g i then v else y) := by
      ext i; cases g i <;> simp
    rw [hsmul, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (1 + d) ↦ g i = true)]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin (1 + d) ↦ g i = true),
        if g i then s else (1 : ℂ)) =
        s ^ (Finset.univ.filter fun i : Fin (1 + d) ↦ g i = true).card := by
      trans ∏ _i ∈ Finset.univ.filter (fun i : Fin (1 + d) ↦ g i = true), s
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      · simp
    have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin (1 + d) ↦ ¬g i = true),
        if g i then s else (1 : ℂ)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp [(Finset.mem_filter.mp hi).2]
    rw [h1, h2, mul_one]
  rw [hexpand]
  have hterm : ∀ g : Fin (1 + d) → Bool,
      HasDerivAt
        (fun s : ℂ ↦ s ^ (Finset.univ.filter fun i ↦ g i = true).card *
          m (fun i ↦ if g i then v else y))
        (if (Finset.univ.filter fun i ↦ g i = true).card = 1 then
          m (fun i ↦ if g i then v else y) else 0) 0 := by
    intro g
    generalize (Finset.univ.filter fun i ↦ g i = true).card = c
    cases c with
    | zero => simpa using hasDerivAt_const (0 : ℂ) (m fun i ↦ if g i then v else y)
    | succ c =>
      cases c with
      | zero => simpa using (hasDerivAt_id (0 : ℂ)).mul_const (m fun i ↦ if g i then v else y)
      | succ c =>
        have hp := (hasDerivAt_pow (c + 2) (0 : ℂ)).mul_const (m fun i ↦ if g i then v else y)
        simpa [zero_pow (Nat.succ_ne_zero c)] using hp
  have hderiv := HasDerivAt.fun_sum fun g (_ : g ∈ Finset.univ) ↦ hterm g
  convert hderiv using 1
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ ↦ fun j : Fin (1 + d) ↦ decide (j ∉ s.1)) ?_ ?_ ?_ ?_
  · intro s _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hfilt : (Finset.univ.filter fun j : Fin (1 + d) ↦ decide (j ∉ s.1) = true) = s.1ᶜ := by
      ext j; simp
    rw [hfilt, Finset.card_compl, Fintype.card_fin, s.2]
    omega
  · intro s₁ _ s₂ _ h
    apply Subtype.ext
    ext j
    have hj := congrFun h j
    by_cases h1 : j ∈ s₁.1 <;> by_cases h2 : j ∈ s₂.1 <;> simp [h1, h2] at hj ⊢
  · intro g hg
    rw [Finset.mem_filter] at hg
    have hcard : (Finset.univ.filter fun j : Fin (1 + d) ↦ g j = false).card = d := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (1 + d)))) (p := fun j ↦ g j = true)
      rw [Finset.card_univ, Fintype.card_fin, hg.2] at hsum
      have hfilt : (Finset.univ.filter fun j : Fin (1 + d) ↦ g j = false) =
          Finset.univ.filter fun j : Fin (1 + d) ↦ ¬g j = true := by
        ext j; cases g j <;> simp
      rw [hfilt]
      omega
    refine ⟨⟨Finset.univ.filter fun j : Fin (1 + d) ↦ g j = false, hcard⟩, Finset.mem_univ _, ?_⟩
    ext j
    cases hgj : g j <;> simp [hgj]
  · intro s _
    congr 1
    ext j
    by_cases hj : j ∈ s.1 <;> simp [Finset.piecewise, hj]

lemma taylorSeries_pderiv {σ : Type*} [Fintype σ] [DecidableEq σ] {g : (σ → ℂ) → ℂ}
    (hg : AnalyticAt ℂ g 0) (k : σ) :
    taylorSeries (fun x ↦ fderiv ℂ g x (Pi.single k 1)) =
      MvPowerSeries.pderiv k (taylorSeries g) := by
  obtain ⟨p, r, hr⟩ := hg
  have hp : HasFPowerSeriesAt g p 0 := ⟨r, hr⟩
  let ev : ((σ → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)
  have hdk : HasFPowerSeriesAt (fun x ↦ fderiv ℂ g x (Pi.single k 1))
      (ev.compFormalMultilinearSeries p.derivSeries) 0 :=
    ⟨r, ev.comp_hasFPowerSeriesOnBall hr.fderiv⟩
  refine mvPowerSeries_eq_of_homogPoly_eq fun d ↦ ?_
  rw [← pderiv_homogPoly k d (taylorSeries g)]
  refine mvPoly_eq_of_aeval_eq fun y ↦ ?_
  rw [aeval_homogPoly_taylorSeries hdk d y]
  have heval : ev.compFormalMultilinearSeries p.derivSeries d (fun _ ↦ y) =
      ∑ s : { s : Finset (Fin (1 + d)) // s.card = d },
        p (1 + d) (s.1.piecewise (fun _ ↦ y) (fun _ ↦ Pi.single k 1)) := by
    simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      FormalMultilinearSeries.derivSeries, ev, ContinuousLinearMap.apply_apply,
      FormalMultilinearSeries.changeOriginSeries, sum_apply]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (continuousMultilinearCurryFin1 ℂ (σ → ℂ) ℂ
      (p.changeOriginSeriesTerm 1 d s.1 s.2 fun _ ↦ y)) (Pi.single k 1) = _
    rw [continuousMultilinearCurryFin1_apply]
    have hsnoc : (Fin.snoc (α := fun _ : Fin 1 ↦ σ → ℂ) 0 (Pi.single k (1 : ℂ))) =
        fun _ ↦ Pi.single k 1 := by
      ext i j; fin_cases i; rfl
    rw [hsnoc, FormalMultilinearSeries.changeOriginSeriesTerm_apply]
  rw [heval]
  have hfun_eq : (fun s : ℂ ↦ p (1 + d) (fun _ ↦ y + s • Pi.single k 1)) =
      (fun s : ℂ ↦ MvPolynomial.aeval (y + s • Pi.single k 1)
        (homogPoly (d + 1) (taylorSeries g))) := by
    ext s
    rw [aeval_homogPoly_taylorSeries hp (d + 1) (y + s • Pi.single k 1)]
    exact congrArg (fun n ↦ p n (fun _ ↦ y + s • Pi.single k 1)) (Nat.add_comm 1 d)
  have hd1 := hasDerivAt_multilinear_diag d (p (1 + d)) y (Pi.single k 1)
  have hd2 := hasDerivAt_aeval_add_smul_single y k (homogPoly (d + 1) (taylorSeries g))
  rw [hfun_eq] at hd1
  exact hd1.unique hd2

private lemma continuous_aeval_mvPoly {σ : Type*} (P : MvPolynomial σ ℂ) :
    Continuous fun v : σ → ℂ ↦ MvPolynomial.aeval v P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.aeval_C] using continuous_const
  | add p q hp hq =>
    have heq : (fun v : σ → ℂ ↦ MvPolynomial.aeval v (p + q)) =
        (fun v ↦ MvPolynomial.aeval v p) + (fun v ↦ MvPolynomial.aeval v q) := by
      ext v; simp
    rw [heq]
    exact hp.add hq
  | mul_X p a hp =>
    have heq : (fun v : σ → ℂ ↦ MvPolynomial.aeval v (p * MvPolynomial.X a)) =
        (fun v ↦ MvPolynomial.aeval v p) * (fun v : σ → ℂ ↦ v a) := by
      ext v; simp
    rw [heq]
    exact hp.mul (continuous_apply a)

/-- Radial leading-term limit: if `g : (σ → ℂ) → ℂ` is analytic at $0$ with Taylor series of
order $\ge d$, and `ψ` fixes $0$ with Fréchet derivative `A` at $0$, then
$t^{-d} g(\psi(t y)) \to H_d(g)(Ay)$ as $t \to 0$ ($t \ne 0$). -/
theorem tendsto_radial_comp_homogPoly {σ : Type*} [Fintype σ] [DecidableEq σ]
    {g : (σ → ℂ) → ℂ} (hg : AnalyticAt ℂ g 0) {d : ℕ}
    (hd : (d : ℕ∞) ≤ (taylorSeries g).order)
    {ψ : (σ → ℂ) → (σ → ℂ)} {A : Matrix σ σ ℂ}
    (hψ0 : ψ 0 = 0)
    (hψd : HasFDerivAt ψ (Matrix.mulVecLin A).toContinuousLinearMap 0) (y : σ → ℂ) :
    Filter.Tendsto (fun t : ℂ ↦ (t ^ d)⁻¹ * g (ψ (t • y))) (𝓝[≠] 0)
      (𝓝 (MvPolynomial.aeval (A.mulVec y) (homogPoly d (taylorSeries g)))) := by
  obtain ⟨p, r, hr⟩ := hg
  have hp : HasFPowerSeriesAt g p 0 := ⟨r, hr⟩
  obtain ⟨R, hR_pos, hR_lt⟩ := exists_pos_nnreal_lt_ennreal hr.r_pos
  obtain ⟨hsR, hsumR⟩ := radial_hasSum_and_tail_bound hr R hR_lt
  let u : ℂ → (σ → ℂ) := fun t ↦ t⁻¹ • ψ (t • y)
  have hu_lim : Filter.Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 (A.mulVec y)) := by
    have h1 : HasDerivAt (fun t : ℂ ↦ t • y) y 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const y
    have hψd' : HasFDerivAt ψ (Matrix.mulVecLin A).toContinuousLinearMap ((0 : ℂ) • y) := by
      simpa using hψd
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hψd'.comp_hasDerivAt (0 : ℂ) h1)
    simpa [u, hψ0, sub_zero, Function.comp_def] using hslope
  have hpoly_cont : Continuous fun v : σ → ℂ ↦
      MvPolynomial.aeval v (homogPoly d (taylorSeries g)) :=
    continuous_aeval_mvPoly (homogPoly d (taylorSeries g))
  have hmain_lim : Filter.Tendsto
      (fun t : ℂ ↦ MvPolynomial.aeval (u t) (homogPoly d (taylorSeries g)))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (MvPolynomial.aeval (A.mulVec y) (homogPoly d (taylorSeries g)))) :=
    (hpoly_cont.tendsto (A.mulVec y)).comp hu_lim
  let B : ℝ := ‖A.mulVec y‖ + 1
  have hB_pos : 0 < B := by positivity
  let S : ℝ := ∑' k : ℕ, ‖p (k + d + 1)‖ * (R : ℝ) ^ (k + d + 1)
  have hS_summ : Summable fun k : ℕ ↦ ‖p (k + d + 1)‖ * (R : ℝ) ^ (k + d + 1) :=
    (summable_nat_add_iff (d + 1)).mpr hsR
  have htail_lim : Filter.Tendsto
      (fun t : ℂ ↦ (t ^ d)⁻¹ * g (ψ (t • y)) -
        MvPolynomial.aeval (u t) (homogPoly d (taylorSeries g)))
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hu_ev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖u t‖ ≤ B := by
      have hball : Metric.ball (A.mulVec y) 1 ∈ 𝓝 (A.mulVec y) :=
        Metric.ball_mem_nhds _ one_pos
      filter_upwards [hu_lim hball] with t ht
      have h1 : ‖u t - A.mulVec y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ht
      have h2 := norm_sub_norm_le (u t) (A.mulVec y)
      linarith
    have hC_pos : 0 < (B / (R : ℝ)) ^ (d + 1) * (S + 1) := by
      have hS0 : 0 ≤ S := tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg R.coe_nonneg _)
      positivity
    let δ : ℝ := min ((R : ℝ) / B) (ε / ((B / (R : ℝ)) ^ (d + 1) * (S + 1)))
    have hδ_pos : 0 < δ := lt_min (div_pos hR_pos hB_pos) (div_pos hε hC_pos)
    have ht_ev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 ∧ ‖t‖ < δ := by
      refine Filter.Eventually.and self_mem_nhdsWithin ?_
      refine nhdsWithin_le_nhds ?_
      exact Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hδ_pos) fun t ht ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using ht
    filter_upwards [hu_ev, ht_ev] with t huB ⟨ht0, htδ⟩
    rw [dist_zero_right]
    have htB_lt : ‖t‖ * B < R := by
      have h1 : ‖t‖ < (R : ℝ) / B := lt_of_lt_of_le htδ (min_le_left _ _)
      rwa [lt_div_iff₀ hB_pos] at h1
    have hψ_eq : ψ (t • y) = t • u t := by
      simp [u, smul_smul, mul_inv_cancel₀ ht0]
    have hψ_norm : ‖ψ (t • y)‖ ≤ R := by
      rw [hψ_eq, norm_smul]
      exact (mul_le_mul_of_nonneg_left huB (norm_nonneg t)).trans htB_lt.le
    have hsum := hsumR (ψ (t • y)) hψ_norm
    have hsumm_norm : Summable fun k : ℕ ↦ ‖p k (fun _ ↦ ψ (t • y))‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsR
      calc
        ‖p k (fun _ ↦ ψ (t • y))‖ ≤ ‖p k‖ * ‖ψ (t • y)‖ ^ k := by
          simpa [Fin.prod_const] using (p k).le_opNorm (fun _ ↦ ψ (t • y))
        _ ≤ ‖p k‖ * (R : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hψ_norm _) (norm_nonneg _)
    have hsplit := hsumm_norm.of_norm.sum_add_tsum_nat_add (d + 1)
    rw [hsum.tsum_eq] at hsplit
    have hlt : ∀ k < d, p k (fun _ ↦ ψ (t • y)) = 0 := fun k hk ↦ by
      rw [← aeval_homogPoly_taylorSeries hp k (ψ (t • y)),
        homogPoly_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hk) hd), map_zero]
    have hfin : (∑ k ∈ Finset.range (d + 1), p k (fun _ ↦ ψ (t • y))) =
        t ^ d * MvPolynomial.aeval (u t) (homogPoly d (taylorSeries g)) := by
      rw [Finset.sum_range_succ]
      have hz : (∑ k ∈ Finset.range d, p k (fun _ ↦ ψ (t • y))) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hlt k (Finset.mem_range.mp hk)
      rw [hz, zero_add, hψ_eq, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul,
        Fin.prod_const, aeval_homogPoly_taylorSeries hp d (u t)]
    rw [hfin] at hsplit
    have hdiff : (t ^ d)⁻¹ * g (ψ (t • y)) -
        MvPolynomial.aeval (u t) (homogPoly d (taylorSeries g)) =
        (t ^ d)⁻¹ * ∑' k : ℕ, p (k + (d + 1)) (fun _ ↦ ψ (t • y)) := by
      rw [← hsplit, mul_add, inv_mul_cancel_left₀ (pow_ne_zero d ht0), add_sub_cancel_left]
    rw [hdiff, norm_mul, norm_inv, norm_pow]
    have htail_summ : Summable fun k : ℕ ↦ ‖p (k + (d + 1)) (fun _ ↦ ψ (t • y))‖ :=
      (summable_nat_add_iff (d + 1)).mpr hsumm_norm
    have hratio : ‖t‖ * B / (R : ℝ) ≤ 1 := by
      rw [div_le_one hR_pos]
      exact htB_lt.le
    have hterm_le : ∀ k : ℕ,
        ‖p (k + (d + 1)) (fun _ ↦ ψ (t • y))‖ ≤
          (‖t‖ * B / (R : ℝ)) ^ (d + 1) * (‖p (k + d + 1)‖ * (R : ℝ) ^ (k + d + 1)) := by
      intro k
      have hidx : k + (d + 1) = k + d + 1 := by omega
      rw [hidx]
      have h1 : ‖p (k + d + 1) (fun _ ↦ ψ (t • y))‖ ≤
          ‖p (k + d + 1)‖ * (‖t‖ * B) ^ (k + d + 1) := by
        calc
          ‖p (k + d + 1) (fun _ ↦ ψ (t • y))‖ ≤ ‖p (k + d + 1)‖ * ‖ψ (t • y)‖ ^ (k + d + 1) := by
            simpa [Fin.prod_const] using (p (k + d + 1)).le_opNorm (fun _ ↦ ψ (t • y))
          _ ≤ ‖p (k + d + 1)‖ * (‖t‖ * B) ^ (k + d + 1) := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (norm_nonneg _)
            rw [hψ_eq, norm_smul]
            exact mul_le_mul_of_nonneg_left huB (norm_nonneg t)
      have hpow_le : (‖t‖ * B / (R : ℝ)) ^ (k + d + 1) ≤ (‖t‖ * B / (R : ℝ)) ^ (d + 1) := by
        rw [show k + d + 1 = (d + 1) + k by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg (by positivity) _)
          (pow_le_one₀ (by positivity) hratio)
      have heqR : (‖t‖ * B) ^ (k + d + 1) =
          (‖t‖ * B / (R : ℝ)) ^ (k + d + 1) * (R : ℝ) ^ (k + d + 1) := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hR_pos.ne')]
      calc
        ‖p (k + d + 1) (fun _ ↦ ψ (t • y))‖
            ≤ ‖p (k + d + 1)‖ * ((‖t‖ * B / (R : ℝ)) ^ (k + d + 1) * (R : ℝ) ^ (k + d + 1)) := by
              rwa [← heqR]
        _ ≤ ‖p (k + d + 1)‖ * ((‖t‖ * B / (R : ℝ)) ^ (d + 1) * (R : ℝ) ^ (k + d + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg R.coe_nonneg _)) (norm_nonneg _)
        _ = (‖t‖ * B / (R : ℝ)) ^ (d + 1) * (‖p (k + d + 1)‖ * (R : ℝ) ^ (k + d + 1)) := by ring
    have htsum_le : ‖∑' k : ℕ, p (k + (d + 1)) (fun _ ↦ ψ (t • y))‖ ≤
        (‖t‖ * B / (R : ℝ)) ^ (d + 1) * S := by
      calc
        ‖∑' k : ℕ, p (k + (d + 1)) (fun _ ↦ ψ (t • y))‖
            ≤ ∑' k : ℕ, ‖p (k + (d + 1)) (fun _ ↦ ψ (t • y))‖ :=
              norm_tsum_le_tsum_norm htail_summ
        _ ≤ ∑' k : ℕ, (‖t‖ * B / (R : ℝ)) ^ (d + 1) *
              (‖p (k + d + 1)‖ * (R : ℝ) ^ (k + d + 1)) :=
              htail_summ.tsum_le_tsum hterm_le (hS_summ.mul_left _)
        _ = (‖t‖ * B / (R : ℝ)) ^ (d + 1) * S := tsum_mul_left
    have ht_norm_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    have hS0 : 0 ≤ S := tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg R.coe_nonneg _)
    calc
      (‖t‖ ^ d)⁻¹ * ‖∑' k : ℕ, p (k + (d + 1)) (fun _ ↦ ψ (t • y))‖
          ≤ (‖t‖ ^ d)⁻¹ * ((‖t‖ * B / (R : ℝ)) ^ (d + 1) * S) :=
            mul_le_mul_of_nonneg_left htsum_le (by positivity)
      _ = ‖t‖ * ((B / (R : ℝ)) ^ (d + 1) * S) := by
            rw [mul_div_assoc, mul_pow, pow_succ]
            field_simp [ht_norm_pos.ne']
      _ ≤ ‖t‖ * ((B / (R : ℝ)) ^ (d + 1) * (S + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg t)
            refine mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by positivity) _)
      _ < δ * ((B / (R : ℝ)) ^ (d + 1) * (S + 1)) :=
            mul_lt_mul_of_pos_right htδ hC_pos
      _ ≤ (ε / ((B / (R : ℝ)) ^ (d + 1) * (S + 1))) * ((B / (R : ℝ)) ^ (d + 1) * (S + 1)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le
      _ = ε := div_mul_cancel₀ ε hC_pos.ne'
  have hsum_lim := htail_lim.add hmain_lim
  simpa only [sub_add_cancel, zero_add] using hsum_lim

end TaylorSeries

end Dynamics
