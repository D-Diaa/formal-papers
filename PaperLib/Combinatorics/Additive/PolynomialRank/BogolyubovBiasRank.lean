/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.PolynomialRank.AnalyticBias
public import PaperLib.Combinatorics.Additive.PolynomialRank.SchmidtRegularization
public import PaperLib.Combinatorics.Additive.AnalyticPartitionRank
public import PaperLib.RingTheory.MvPolynomial.SchmidtRank
public import PaperLib.Combinatorics.Additive.PartitionRank.Defs

import PaperLib.Combinatorics.Additive.PolynomialRank.GowersControl
import PaperLib.Combinatorics.Additive.Bohr
import PaperLib.Analysis.Fourier.ChangSpectrum
import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Bogolyubov–Chang and Green–Tao Bias-Implies-Low-Rank Theorems over Finite Fields

This module establishes the finite-field Bogolyubov–Chang subspace theorem on `F^n` and
quantitative bias-implies-low-rank theorems for multivariate polynomials
`P : MvPolynomial (Fin n) F` of total degree at most `d`, proved unconditionally under standard
Lean axioms:

1. **Finite-field Bogolyubov–Chang subspace theorem
   (`exists_submodule_subset_add_sub_add_of_dense`)**:
   any nonempty dense subset `A ⊆ Fin n → F` of density `α = #A / q^n` contains a linear subspace
   `V ≤ (Fin n → F)` of codimension `n - finrank F V ≤ ⌊4 α⁻¹ log(α⁻¹)⌋` inside
   `(A + A) - (A + A)`.
2. **Degree-`2` and degree-`3` bias-implies-low-rank theorems**:
   - `schmidtRank_homogeneousComponent_two_le_of_bias` and `polyRank_one_le_of_bias` over arbitrary
     finite fields (all characteristics, including `char F = 2`), with sharp odd-characteristic
     refinements `schmidtRank_homogeneousComponent_two_le_of_bias_of_char_ne_two` and
     `polyRank_one_le_of_bias_of_char_ne_two`;
   - `sliceRank_le_of_forall_matrix_rank_le` (Green–Tao bounded-rank subspace of matrices lemma over
     any field with at least `3` elements);
   - `bogolyubovChangRankBoundThree`, `partitionRank_polyToTensor_three_le_of_bias`,
     `schmidtRank_three_le_of_bias`, and `polyRank_two_le_of_bias` for degree `d = 3`.
3. **General classical-degree `2 ≤ d < char F` bias-to-strength and regularization**:
   - `schmidtRank_le_of_polyAnalyticRank`, `schmidtRank_le_of_polyBias`, `polyRank_le_of_polyBias`,
     and unconditional equidistribution regularization `exists_schmidtBiasReg_tuple`.

## References

* B. Green and T. Tao, *The distribution of polynomials over finite fields, with applications to
  the Gowers norms*, Contributions to Discrete Mathematics 4(2) (2009), 1–36,
  doi:10.11575/cdm.v4i2.62086.
* M.-C. Chang, *A polynomial bound in Freiman's theorem*, Duke Math. J. 113(3) (2002), 399–419,
  doi:10.1215/S0012-7094-02-11331-3.
* O. Janzer, *Polynomial bound for the partition rank vs the analytic rank of tensors*,
  Discrete Analysis (2020), Paper No. 7, 18 pp., doi:10.19086/da.12437.
* L. Milićević, *Polynomial bound for partition rank in terms of analytic rank*,
  Geom. Funct. Anal. 29(5) (2019), 1503–1530, doi:10.1007/s00039-019-00505-4.
-/

public section

open MvPolynomial Finset PaperLib.MvPolynomial PaperLib.Function
open scoped BigOperators Pointwise Matrix

namespace PaperLib.Combinatorics.PolynomialRank

/-! ### 1. Finite-Field Bogolyubov–Chang Subspace Theorem -/

section BogolyubovChang

/-- **Finite-field Bogolyubov–Chang subspace theorem**: for any finite field `F`, `n : ℕ`, and
nonempty subset `A : Finset (Fin n → F)` of density `α = #A / |F|^n`, there exists an `F`-linear
subspace `V : Submodule F (Fin n → F)` contained in `(A + A) - (A + A)` with codimension
`n - Module.finrank F V ≤ ⌊4 * α⁻¹ * Real.log (α⁻¹)⌋₊`. -/
theorem exists_submodule_subset_add_sub_add_of_dense {n : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (A : Finset (Fin n → F)) (hA : A.Nonempty) :
    let α : ℝ := (#A : ℝ) / (Fintype.card (Fin n → F) : ℝ)
    ∃ V : Submodule F (Fin n → F),
      (V : Set (Fin n → F)) ⊆ (((A + A) - (A + A) : Finset (Fin n → F)) : Set (Fin n → F)) ∧
      n - Module.finrank F V ≤ ⌊4 * α⁻¹ * Real.log (α⁻¹)⌋₊ := by
  intro α
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hG_pos : (0 : ℝ) < Fintype.card (Fin n → F) := Nat.cast_pos.mpr Fintype.card_pos
  have hα_pos : 0 < α := div_pos hA_pos hG_pos
  let η : ℝ := Real.sqrt (α / 2)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨Λ, _, hΛ_card, hΛ_clos⟩ :=
    AddChar.exists_subset_largeSpectrum_closure_sharp A hA hη_pos
  have hbound_eq :
      2 * η⁻¹ ^ 2 * Real.log ((Fintype.card (Fin n → F) : ℝ) / (#A : ℝ)) =
        4 * α⁻¹ * Real.log (α⁻¹) := by
    have hη2 : η ^ 2 = α / 2 := Real.sq_sqrt (by positivity)
    have hinv : η⁻¹ ^ 2 = 2 * α⁻¹ := by rw [inv_pow, hη2, inv_div]; ring
    rw [hinv, show (Fintype.card (Fin n → F) : ℝ) / (#A : ℝ) = α⁻¹ by simp only [α, inv_div]]
    ring
  rw [hbound_eq] at hΛ_card
  obtain ⟨ψ, hψ⟩ := TensorRank.exists_nontrivial_addChar F
  let ξ : AddChar (Fin n → F) ℂ → (Fin n → F) := (dualAddCharEquiv hψ).symm
  let L : (Fin n → F) →ₗ[F] (Λ → F) :=
    { toFun := fun x χ ↦ ξ χ.1 ⬝ᵥ x
      map_add' := fun _ _ ↦ by ext χ; simp [dotProduct_add]
      map_smul' := fun _ _ ↦ by ext χ; simp [dotProduct_smul, smul_eq_mul] }
  let V : Submodule F (Fin n → F) := LinearMap.ker L
  refine ⟨V, ?_, ?_⟩
  · intro x hx
    have hx_char : ∀ χ ∈ Λ, χ x = 1 := fun χ hχ ↦ by
      have hx_dot : ξ χ ⬝ᵥ x = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨χ, hχ⟩
      calc χ x = dualAddCharEquiv hψ (ξ χ) x := by rw [(dualAddCharEquiv hψ).apply_symm_apply χ]
        _ = ψ (ξ χ ⬝ᵥ x) := dualAddCharEquiv_apply hψ (ξ χ) x
        _ = 1 := by rw [hx_dot, AddChar.map_zero_eq_one]
    have hclos_sub : ∀ γ ∈ AddSubgroup.closure (Λ : Set (AddChar (Fin n → F) ℂ)), γ x = 1 :=
      fun γ hγ ↦ AddSubgroup.closure_induction (p := fun γ _ ↦ γ x = 1)
        (fun χ hχ ↦ hx_char χ hχ) (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb])
        (fun a _ ha ↦ by
          have h1 : (-a) x * a x = 1 := by
            rw [← AddChar.add_apply]; simp [neg_add_cancel a]
          simpa [ha] using h1) hγ
    refine AddChar.bogolyubov_bohrFinset_subset_add_sub_add hA
      (AddChar.mem_bohrFinset_iff.mpr fun γ hγ ↦ ?_)
    have hγ_spec : γ ∈ AddChar.largeSpectrum A η :=
      (AddChar.mem_largeSpectrum_iff).mpr ((AddChar.mem_bogolyubovSpectrum_iff).mp hγ).2
    rw [hclos_sub γ (hΛ_clos hγ_spec), sub_self, norm_zero]
    exact Real.sqrt_nonneg 2
  · have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    have hle_range : Module.finrank F (LinearMap.range L) ≤ #Λ :=
      (Submodule.finrank_le _).trans_eq
        ((@Module.finrank_fintype_fun_eq_card F Λ _ _ _).trans (Fintype.card_coe Λ))
    exact (show n - Module.finrank F V ≤ #Λ by
      change n - Module.finrank F (LinearMap.ker L) ≤ #Λ; omega).trans hΛ_card

end BogolyubovChang

/-! ### 2. Degree-2 and Degree-3 Bias-Implies-Low-Rank Theorems -/

private lemma fin_equiv_expand {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    {m : ℕ} (e : W ≃ₗ[F] (Fin m → F)) (x : W) :
    x = ∑ s : Fin m, e x s • e.symm (Pi.single s 1) := by
  apply e.injective
  rw [map_sum]
  ext t
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    LinearEquiv.apply_symm_apply, Pi.single_apply]
  rw [Finset.sum_eq_single t _ (by simp)]
  · simp
  · intro s _ hs; simp [hs.symm]

section DegreeTwo

private lemma isHomogeneous_sum_C_mul_X {σ K : Type*} [CommSemiring K] [Fintype σ]
    (c : σ → K) :
    (∑ i : σ, C (c i) * X i).IsHomogeneous 1 := by
  classical
  refine Finset.sum_induction (fun i ↦ C (c i) * X i) (fun p ↦ p.IsHomogeneous 1)
    (fun _ _ ha hb ↦ ha.add hb) (isHomogeneous_zero σ K 1) fun i _ ↦ ?_
  have hC : (C (c i) : MvPolynomial σ K).IsHomogeneous 0 := fun d hd ↦ by
    simp only [coeff_C] at hd
    split_ifs at hd with h0
    · subst h0; simp
    · exact absurd rfl hd
  rw [← zero_add 1]
  exact hC.mul (isHomogeneous_X K i)

private lemma rank_quadPolarMatrix_le_of_bias {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial σ F} (hP : P.totalDegree ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (hbias : δ ≤ ‖polyBias ψ P‖) :
    (quadPolarMatrix P).rank ≤ ⌊2 * (-Real.logb (Fintype.card F) δ)⌋₊ := by
  have hne : polyBias ψ P ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hbias
    linarith
  have hnorm := norm_polyBias_of_totalDegree_le_two_ne_zero hψ hP hne
  have hq : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hlog_le : Real.logb (Fintype.card F) δ ≤ Real.logb (Fintype.card F) ‖polyBias ψ P‖ :=
    Real.logb_le_logb_of_le hq hδ hbias
  have hlog_eq : Real.logb (Fintype.card F) ‖polyBias ψ P‖ =
      -((quadPolarMatrix P).rank : ℝ) / 2 := by
    rw [hnorm]
    exact Real.logb_rpow (zero_lt_one.trans hq) hq.ne'
  have hr_le : ((quadPolarMatrix P).rank : ℝ) ≤ 2 * (-Real.logb (Fintype.card F) δ) := by
    linarith
  exact Nat.le_floor hr_le

private lemma finsupp_degree_two_cases {σ : Type*} [Finite σ]
    {m : σ →₀ ℕ} (hm2 : m.degree = 2) :
    (∃ u : σ, m = Finsupp.single u 2) ∨
      (∃ u v : σ, u ≠ v ∧ m = Finsupp.single u 1 + Finsupp.single v 1) := by
  classical
  let := Fintype.ofFinite σ
  by_cases htwo : ∃ u : σ, 2 ≤ m u
  · obtain ⟨u, hu⟩ := htwo
    have hmu2 : m u = 2 := le_antisymm ((Finsupp.le_degree u m).trans_eq hm2) hu
    refine Or.inl ⟨u, Finsupp.ext fun v ↦ ?_⟩
    by_cases hvu : v = u
    · subst hvu; simp [hmu2]
    · have hsum : m u + m v ≤ m.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
          (Finset.mem_univ v) (Ne.symm hvu)
      simp [hvu, show m v = 0 by omega]
  · push Not at htwo
    have hle1 : ∀ u : σ, m u ≤ 1 := fun u ↦ Nat.lt_succ_iff.mp (htwo u)
    obtain ⟨u, hu⟩ : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hm0 ↦ by
      rw [hm0, map_zero] at hm2; omega
    have hmu : m u = 1 :=
      le_antisymm (hle1 u) (Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp hu |>.bot_lt))
    have hm_add : m = Finsupp.single u 1 + (m - Finsupp.single u 1) := by
      ext w; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases h : u = w
      · subst h; simp [hmu]
      · simp [h]
    have hrem : (m - Finsupp.single u 1).degree = 1 := by
      have hd := congrArg Finsupp.degree hm_add
      rw [hm2, map_add, Finsupp.degree_single] at hd; omega
    obtain ⟨v, hv⟩ : (m - Finsupp.single u 1).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦ by rw [h0, map_zero] at hrem; omega
    have huv : u ≠ v := fun h ↦ by
      subst h; exact (Finsupp.mem_support_iff.mp hv) (by simp [hmu])
    have hmv : m v = 1 := le_antisymm (hle1 v) (by
      have hpos : 0 < (m - Finsupp.single u 1 : σ →₀ ℕ) v :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      simp [Finsupp.tsub_apply, huv] at hpos; omega)
    refine Or.inr ⟨u, v, huv, Finsupp.ext fun w ↦ ?_⟩
    by_cases hwu : w = u
    · subst hwu; simp [hmu, huv.symm]
    · by_cases hwv : w = v
      · subst hwv; simp [hmv, huv]
      · have hsum : m u + m v + m w ≤ m.degree := by
          rw [Finsupp.degree_eq_sum]
          have h3 := Finset.sum_le_sum_of_subset (f := fun z ↦ m z)
            (s := ({u, v, w} : Finset σ)) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
          rw [Finset.sum_insert (by simp [huv, Ne.symm hwu]),
            Finset.sum_insert (by simp [Ne.symm hwv]), Finset.sum_singleton] at h3
          omega
        simp [show m w = 0 by omega, hwu, hwv]

private lemma single_two_eq_single_add_single_iff {σ : Type*} (u i j : σ) :
    Finsupp.single u 2 = Finsupp.single i 1 + Finsupp.single j 1 ↔ i = u ∧ j = u := by
  classical
  constructor
  · intro h
    have hi := congrArg (fun f : σ →₀ ℕ ↦ f i) h
    have hj := congrArg (fun f : σ →₀ ℕ ↦ f j) h
    simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at hi hj
    exact ⟨by by_contra hne; simp [Ne.symm hne] at hi; omega,
           by by_contra hne; simp [Ne.symm hne] at hj⟩
  · rintro ⟨rfl, rfl⟩
    ext w; simp [Finsupp.single_apply]; split_ifs <;> ring

private lemma single_add_single_eq_iff {σ : Type*} {u v : σ} (huv : u ≠ v) (i j : σ) :
    Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 1 + Finsupp.single j 1 ↔
      (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  classical
  constructor
  · intro h
    have mem_uv : ∀ k : σ,
        ((Finsupp.single i 1 + Finsupp.single j 1 : σ →₀ ℕ) k) ≠ 0 → k = u ∨ k = v := by
      intro k hk; have hk' := congrArg (fun f : σ →₀ ℕ ↦ f k) h; rw [← hk'] at hk
      by_contra hnot; push Not at hnot; simp [hnot.1.symm, hnot.2.symm] at hk
    rcases mem_uv i (by simp) with rfl | rfl <;> rcases mem_uv j (by simp) with rfl | rfl
    · have hv := congrArg (fun f : σ →₀ ℕ ↦ f v) h; simp [huv] at hv
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · have hu := congrArg (fun f : σ →₀ ℕ ↦ f u) h; simp [huv.symm] at hu
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact add_comm _ _]

private lemma sum_sum_eq_diag_add_lt {α M : Type*} [Fintype α] [LinearOrder α]
    [AddCommMonoid M] (f : α → α → M) :
    (∑ i : α, ∑ j : α, f i j) =
      (∑ i : α, ∑ j : α, if i < j then f i j + f j i else 0) + ∑ i : α, f i i := by
  have ht : ∀ i j : α, f i j = (if i = j then f i j else 0) +
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  have hsplit : (∑ i : α, ∑ j : α, f i j) =
      (∑ i : α, ∑ j : α, if i = j then f i j else 0) +
      (∑ i : α, ∑ j : α, if i < j then f i j else 0) +
      (∑ i : α, ∑ j : α, if j < i then f i j else 0) := by
    calc (∑ i : α, ∑ j : α, f i j)
        = ∑ i : α, ∑ j : α, ((if i = j then f i j else 0) +
            (if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ht i j
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hd : (∑ i : α, ∑ j : α, if i = j then f i j else 0) = ∑ i : α, f i i :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  have hcomb : (∑ i : α, ∑ j : α, if i < j then f i j else 0) +
      (∑ i : α, ∑ j : α, if i < j then f j i else 0) =
      ∑ i : α, ∑ j : α, if i < j then f i j + f j i else 0 := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hsplit, hd, Finset.sum_comm (f := fun i j ↦ if j < i then f i j else 0),
    add_assoc, hcomb, add_comm]

private lemma homogeneousTwo_eq_off_add_diag {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [LinearOrder σ] [CommRing F] (P : MvPolynomial σ F) :
    homogeneousComponent 2 P =
      (∑ i : σ, ∑ j : σ, if i < j then C (quadPolarMatrix P i j) * X i * X j else 0) +
      (∑ i : σ, C (P.coeff (Finsupp.single i 2)) * X i ^ 2) := by
  ext m
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hrhs1 :
      (∑ i : σ, ∑ j : σ, if i < j then C (quadPolarMatrix P i j) * X i * X j else 0).coeff m =
      ∑ i : σ, ∑ j : σ, if i < j ∧ m = Finsupp.single i 1 + Finsupp.single j 1
        then P.coeff (Finsupp.single i 1 + Finsupp.single j 1) else 0 := by
    simp only [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · have hXX : (X i * X j : MvPolynomial σ F) =
          monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
        change monomial (Finsupp.single i 1) (1 : F) * monomial (Finsupp.single j 1) 1 = _
        rw [monomial_mul_monomial, one_mul]
      simp only [hij, ↓reduceIte, mul_assoc, hXX, coeff_C_mul, coeff_monomial,
        quadPolarMatrix_apply, ne_of_lt hij, true_and]
      by_cases hm : m = Finsupp.single i 1 + Finsupp.single j 1
      · simp [hm]
      · simp [hm, show Finsupp.single i 1 + Finsupp.single j 1 ≠ m from fun e ↦ hm e.symm]
    · simp [hij]
  have hrhs2 : (∑ i : σ, C (P.coeff (Finsupp.single i 2)) * X i ^ 2).coeff m =
      ∑ i : σ, if m = Finsupp.single i 2 then P.coeff (Finsupp.single i 2) else 0 := by
    simp only [MvPolynomial.coeff_sum, coeff_C_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hX2 : (X i ^ 2 : MvPolynomial σ F) = monomial (Finsupp.single i 2) 1 := by
      rw [sq]; change monomial (Finsupp.single i 1) (1 : F) * monomial (Finsupp.single i 1) 1 = _
      rw [monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    rw [hX2, coeff_monomial]
    by_cases hm : m = Finsupp.single i 2
    · simp [hm]
    · simp [hm, show Finsupp.single i 2 ≠ m from fun e ↦ hm e.symm]
  rw [hrhs1, hrhs2]
  by_cases hm2 : m.degree = 2
  · simp only [hm2, ↓reduceIte]
    have hcases : (∃ u : σ, m = Finsupp.single u 2) ∨
        (∃ u v : σ, u < v ∧ m = Finsupp.single u 1 + Finsupp.single v 1) := by
      rcases finsupp_degree_two_cases hm2 with ⟨u, hu⟩ | ⟨u, v, huv, hform⟩
      · exact Or.inl ⟨u, hu⟩
      · rcases lt_or_gt_of_ne huv with h | h <;>
          [exact Or.inr ⟨u, v, h, hform⟩; exact Or.inr ⟨v, u, h, hform.trans (add_comm _ _)⟩]
    rcases hcases with ⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩
    · have s1 : (∑ i : σ, ∑ j : σ,
          if i < j ∧ Finsupp.single u 2 = Finsupp.single i 1 + Finsupp.single j 1
          then P.coeff (Finsupp.single i 1 + Finsupp.single j 1) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with hc
          · exact absurd (hc.2 |> (single_two_eq_single_add_single_iff u i j).mp |>.1 |>.trans
              ((single_two_eq_single_add_single_iff u i j).mp hc.2).2.symm) (ne_of_lt hc.1)
          · rfl
      have s2 : (∑ i : σ, if Finsupp.single u 2 = Finsupp.single i 2
          then P.coeff (Finsupp.single i 2) else 0) = P.coeff (Finsupp.single u 2) := by
        rw [Finset.sum_eq_single u _ (by simp)]
        · simp
        · intro i _ hi
          simp [show Finsupp.single u 2 ≠ Finsupp.single i 2 from fun h ↦ by
            have := congrArg (fun f : σ →₀ ℕ ↦ f i) h; simp [hi] at this]
      rw [s1, s2, zero_add]
    · have hoff : ∀ i j : σ, (i < j ∧ Finsupp.single u 1 + Finsupp.single v 1 =
          Finsupp.single i 1 + Finsupp.single j 1 ↔ i = u ∧ j = v) := fun i j ↦
        ⟨fun ⟨hij, h⟩ ↦ by
          rcases (single_add_single_eq_iff (ne_of_lt huv) i j).mp h with h1 | h2
          · exact h1
          · rw [h2.1, h2.2] at hij; exact absurd (lt_trans huv hij) (lt_irrefl _),
         fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ huv, h1 ▸ h2 ▸ rfl⟩⟩
      have s1 : (∑ i : σ, ∑ j : σ, if i < j ∧
            Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 1 + Finsupp.single j 1
          then P.coeff (Finsupp.single i 1 + Finsupp.single j 1) else 0) =
          P.coeff (Finsupp.single u 1 + Finsupp.single v 1) := by
        rw [Finset.sum_eq_single u _ (by simp)]
        · rw [Finset.sum_eq_single v _ (by simp)]
          · simp [huv]
          · intro j _ hj; split_ifs with hc <;> [exact absurd ((hoff u j).mp hc).2 hj; rfl]
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by
            split_ifs with hc <;> [exact absurd ((hoff i j).mp hc).1 hi; rfl]
      have s2 : (∑ i : σ, if Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 2
          then P.coeff (Finsupp.single i 2) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          split_ifs with hc
          · have h' := (single_two_eq_single_add_single_iff i u v).mp hc.symm
            exact absurd (h'.1.trans h'.2.symm) (ne_of_lt huv)
          · rfl
      rw [s1, s2, add_zero]
  · simp only [hm2, ↓reduceIte]
    have s1 : (∑ i : σ, ∑ j : σ, if i < j ∧ m = Finsupp.single i 1 + Finsupp.single j 1
        then P.coeff (Finsupp.single i 1 + Finsupp.single j 1) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hc
        · exact absurd (by simpa [map_add] using congrArg Finsupp.degree hc.2) hm2
        · rfl
    have s2 : (∑ i : σ, if m = Finsupp.single i 2 then P.coeff (Finsupp.single i 2) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with hc
        · exact absurd (by simpa using congrArg Finsupp.degree hc) hm2
        · rfl
    rw [s1, s2, add_zero]

private lemma two_smul_homogeneousTwo_eq {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [LinearOrder σ] [CommRing F] (P : MvPolynomial σ F) :
    (2 : F) • homogeneousComponent 2 P =
      ∑ i : σ, ∑ j : σ, C (quadPolarMatrix P i j) * X i * X j := by
  let f : σ → σ → MvPolynomial σ F := fun i j ↦ C (quadPolarMatrix P i j) * X i * X j
  rw [sum_sum_eq_diag_add_lt f, homogeneousTwo_eq_off_add_diag]
  have h2_add : ∀ x : MvPolynomial σ F, (2 : F) • x = x + x := fun x ↦ by
    rw [smul_eq_C_mul, map_ofNat, two_mul]
  rw [smul_add, h2_add, h2_add]
  have hdiag : (∑ i : σ, C (P.coeff (Finsupp.single i 2)) * X i ^ 2) +
      (∑ i : σ, C (P.coeff (Finsupp.single i 2)) * X i ^ 2) = ∑ i : σ, f i i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, quadPolarMatrix_apply, ↓reduceIte, map_mul, map_ofNat]; ring
  have hoff : (∑ i : σ, ∑ j : σ, if i < j then C (quadPolarMatrix P i j) * X i * X j else 0) +
      (∑ i : σ, ∑ j : σ, if i < j then C (quadPolarMatrix P i j) * X i * X j else 0) =
      ∑ i : σ, ∑ j : σ, if i < j then f i j + f j i else 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · have hsym : quadPolarMatrix P j i = quadPolarMatrix P i j :=
        ((quadPolarMatrix_isSymm P).apply j i).symm
      simp only [f, hsym]; ring
    · simp
  rw [hoff, hdiag]

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (h2 : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h
  have hchar : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp (by simpa using h)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hz
  · rcases (Nat.dvd_prime Nat.prime_two).mp hchar with h1 | h2'
    · exact hp.ne_one h1
    · exact h2 h2'
  · rw [hz, zero_dvd_iff] at hchar
    omega

private lemma schmidtRank_two_le_rank_quadPolarMatrix_of_char_ne_two {σ F : Type*}
    [Fintype σ] [DecidableEq σ] [LinearOrder σ] [Field F] (h2 : ringChar F ≠ 2)
    (P : MvPolynomial σ F) :
    schmidtRank 2 (homogeneousComponent 2 P) ≤ (quadPolarMatrix P).rank := by
  classical
  let B := quadPolarMatrix P; let r := B.rank; let Rsub := LinearMap.range B.mulVecLin
  have hr : Module.finrank F Rsub = r := by
    change Module.finrank F (LinearMap.range B.mulVecLin) = B.rank
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols]
  let e : Rsub ≃ₗ[F] (Fin r → F) :=
    LinearEquiv.ofFinrankEq Rsub (Fin r → F) (by rw [hr, Module.finrank_fin_fun])
  let w : Fin r → σ → F := fun k ↦ (e.symm (Pi.single k 1)).1
  let c : σ → Fin r → F := fun j k ↦ e ⟨B *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩ k
  have hB_eq : ∀ i j : σ, B i j = ∑ k : Fin r, w k i * c j k := fun i j ↦ by
    have hval := congrArg (fun v : Rsub ↦ v.1 i)
      (fin_equiv_expand e ⟨B *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩)
    change (B *ᵥ Pi.single j 1) i = _ at hval
    have hBi : (B *ᵥ Pi.single j 1) i = B i j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl]) (by simp)]; simp
    rw [← hBi, hval]; simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, w, c]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hpoly : (2 : F) • homogeneousComponent 2 P =
      ∑ k : Fin r, (∑ i : σ, C (w k i) * X i) * (∑ j : σ, C (c j k) * X j) := by
    rw [two_smul_homogeneousTwo_eq P]
    change (∑ i : σ, ∑ j : σ, C (B i j) * X i * X j) = _
    simp_rw [hB_eq, map_sum, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
  rw [← schmidtRank_smul_eq (two_ne_zero_of_ringChar_ne_two h2)]
  refine HasSchmidtRankLe.schmidtRank_le ?_
  rw [hasSchmidtRankLe_def]
  exact ⟨r, fun k ↦ (∑ i : σ, C (w k i) * X i) * (∑ j : σ, C (c j k) * X j), le_rfl, fun k ↦
    isSchmidtRankOne_iff.mpr ⟨1, _, _, le_rfl, by omega, isHomogeneous_sum_C_mul_X _,
      isHomogeneous_sum_C_mul_X _, rfl⟩, hpoly⟩

private lemma sum_C_mul_X_sq_of_two_eq_zero {σ F : Type*} [Fintype σ] [Field F]
    [Finite F] (h2 : (2 : F) = 0) (c : σ → F) :
    ∃ L : MvPolynomial σ F, L.IsHomogeneous 1 ∧ ∑ i : σ, C (c i) * X i ^ 2 = L * L := by
  classical
  let sqHom : F →+* F :=
    { toFun := fun x ↦ x ^ 2, map_one' := one_pow 2, map_mul' := fun x y ↦ mul_pow x y 2,
      map_zero' := zero_pow (by norm_num), map_add' := fun x y ↦ by
        rw [add_sq, show 2 * x * y = 0 by rw [h2]; ring, add_zero] }
  choose d hd using Finite.surjective_of_injective sqHom.injective
  refine ⟨∑ i : σ, C (d (c i)) * X i, isHomogeneous_sum_C_mul_X _, ?_⟩
  have hsq : ∀ p q : MvPolynomial σ F, (p + q) ^ 2 = p ^ 2 + q ^ 2 := fun p q ↦ by
    rw [add_sq, show (2 : MvPolynomial σ F) * p * q = 0 by
      rw [← map_ofNat C 2, h2, map_zero]; ring, add_zero]
  rw [← sq]
  have hsum_sq : (∑ i : σ, C (d (c i)) * X i) ^ 2 = ∑ i : σ, (C (d (c i)) * X i) ^ 2 := by
    induction (Finset.univ : Finset σ) using Finset.induction with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hsq, ih]
  rw [hsum_sq]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_pow, ← map_pow, show d (c i) ^ 2 = c i from hd (c i)]

private lemma schmidtRank_two_le_rank_quadPolarMatrix_add_one {n : ℕ} {F : Type*}
    [Field F] [Finite F] (P : MvPolynomial (Fin n) F) :
    schmidtRank 2 (homogeneousComponent 2 P) ≤ (quadPolarMatrix P).rank + 1 := by
  by_cases h2 : ringChar F ≠ 2
  · exact (schmidtRank_two_le_rank_quadPolarMatrix_of_char_ne_two h2 P).trans (Nat.le_succ _)
  · push Not at h2
    have h2F : (2 : F) = 0 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mpr (by rw [h2])
    classical
    let B := quadPolarMatrix P
    let r := B.rank
    let K := LinearMap.ker B.mulVecLin
    obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
    have hr_eq : Module.finrank F (LinearMap.range B.mulVecLin) = r := by
      change Module.finrank F (LinearMap.range B.mulVecLin) = B.rank
      rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols]
    have hfinW : Module.finrank F W = r := by
      have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      have h2' := Submodule.finrank_add_eq_of_isCompl hKW
      rw [hr_eq, Module.finrank_fin_fun] at h1
      change r + Module.finrank F K = n at h1
      rw [Module.finrank_fin_fun] at h2'
      omega
    let e : W ≃ₗ[F] (Fin r → F) :=
      LinearEquiv.ofFinrankEq W (Fin r → F) (by rw [hfinW, Module.finrank_fin_fun])
    let u : Fin r → Fin n → F := fun a ↦ (e.symm (Pi.single a 1)).1
    have hsplit : ∀ i : Fin n, ∃ (w : W) (k : K), Pi.single i (1 : F) = w.1 + k.1 := fun i ↦ by
      obtain ⟨k, hk, w, hw, hsum⟩ := Submodule.mem_sup.mp
        (by rw [hKW.sup_eq_top]; exact Submodule.mem_top : Pi.single i (1 : F) ∈ K ⊔ W)
      exact ⟨⟨w, hw⟩, ⟨k, hk⟩, by rw [← hsum, add_comm]⟩
    choose w_vec k_vec hsplit_eq using hsplit
    let α : Fin n → Fin r → F := fun i a ↦ e (w_vec i) a
    have hw_exp : ∀ i : Fin n, (w_vec i).1 = ∑ a : Fin r, α i a • u a := fun i ↦ by
      simpa [u, α] using congrArg Subtype.val (fin_equiv_expand e (w_vec i))
    let Cmat : Fin r → Fin r → F := fun a b ↦ u a ⬝ᵥ B *ᵥ u b
    have hB_sym : ∀ i j : Fin n, B i j = B j i := fun i j ↦
      ((quadPolarMatrix_isSymm P).apply i j).symm
    have hB_diag : ∀ i : Fin n, B i i = 0 := fun i ↦ by simp [B, quadPolarMatrix_apply, h2F]
    have hB_tr : Bᵀ = B := (quadPolarMatrix_isSymm P).eq
    have hC_sym : ∀ a b : Fin r, Cmat a b = Cmat b a := fun a b ↦ by
      simp only [Cmat]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_tr, dotProduct_comm]
    have hC_diag : ∀ a : Fin r, Cmat a a = 0 := fun a ↦ by
      have hcalc : Cmat a a = ∑ i : Fin n, ∑ j : Fin n, u a i * B i j * u a j := by
        simp [Cmat, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hcalc, sum_sum_eq_diag_add_lt]
      rw [Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        split_ifs
        · rw [hB_sym j i]
          have h0 : (2 : F) * (u a i * B i j * u a j) = 0 := by rw [h2F, zero_mul]
          linear_combination h0
        · rfl), Finset.sum_eq_zero (fun i _ ↦ by rw [hB_diag i]; ring), add_zero]
    have hB_exp : ∀ i j : Fin n, B i j = ∑ a : Fin r, ∑ b : Fin r, α i a * α j b * Cmat a b :=
      fun i j ↦ by
      have hk_mul : ∀ x : K, B *ᵥ x.1 = 0 := fun x ↦ x.2
      have hBi : B i j = Pi.single i (1 : F) ⬝ᵥ B *ᵥ Pi.single j 1 := by
        simp only [dotProduct, Matrix.mulVec]
        rw [Finset.sum_eq_single i _ (by simp)]
        · simp only [Pi.single_apply, ↓reduceIte, one_mul]
          rw [Finset.sum_eq_single j _ (by simp)] <;> [simp; exact fun l _ hl ↦ by simp [hl]]
        · exact fun k _ hk ↦ by simp [Pi.single_apply, hk]
      have hk_left : ∀ x : Fin n → F, (k_vec i).1 ⬝ᵥ B *ᵥ x = 0 := fun x ↦ by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_tr, hk_mul (k_vec i),
          zero_dotProduct]
      rw [hBi, hsplit_eq i, hsplit_eq j, Matrix.mulVec_add, hk_mul (k_vec j), add_zero,
        add_dotProduct, hk_left, add_zero, hw_exp i, hw_exp j]
      simp only [sum_dotProduct, dotProduct_sum, Matrix.mulVec_sum, smul_dotProduct,
        dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by simp [Cmat]; ring
    let Y : Fin r → MvPolynomial (Fin n) F := fun a ↦ ∑ i : Fin n, C (α i a) * X i
    let Q_cross : MvPolynomial (Fin n) F :=
      ∑ a : Fin r, Y a * (∑ b : Fin r, if a < b then C (Cmat a b) * Y b else 0)
    have h2_sum : ∀ z : F, z + z = 0 := fun z ↦ by
      simpa [two_mul] using (show (2 : F) * z = 0 by rw [h2F, zero_mul])
    have hexpand : Q_cross = ∑ i : Fin n, ∑ j : Fin n,
        C (∑ a : Fin r, ∑ b : Fin r, if a < b then Cmat a b * α i a * α j b else 0) *
          X i * X j := by
      have h1 : Q_cross = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin n, ∑ j : Fin n,
          (if a < b then C (Cmat a b * α i a * α j b) * X i * X j else 0) := by
        simp only [Q_cross, Y, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs
        · simp only [Finset.mul_sum, map_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        · simp
      rw [h1, Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
    let diagCoeff : Fin n → F := fun i ↦
      P.coeff (Finsupp.single i 2) +
        ∑ a : Fin r, ∑ b : Fin r, if a < b then Cmat a b * α i a * α i b else 0
    have hP2_eq : homogeneousComponent 2 P =
        Q_cross + ∑ i : Fin n, C (diagCoeff i) * X i ^ 2 := by
      rw [homogeneousTwo_eq_off_add_diag]
      have hsplit_Q : Q_cross = (∑ i : Fin n, ∑ j : Fin n,
            if i < j then C (B i j) * X i * X j else 0) +
          (∑ i : Fin n, C (∑ a : Fin r, ∑ b : Fin r,
            if a < b then Cmat a b * α i a * α i b else 0) * X i ^ 2) := by
        rw [hexpand]
        let f : Fin n → Fin n → MvPolynomial (Fin n) F := fun i j ↦
          C (∑ a : Fin r, ∑ b : Fin r, if a < b then Cmat a b * α i a * α j b else 0) * X i * X j
        rw [sum_sum_eq_diag_add_lt f]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hij
          · have hsc :
                (∑ a : Fin r, ∑ b : Fin r, if a < b then Cmat a b * α i a * α j b else 0) +
                (∑ a : Fin r, ∑ b : Fin r, if a < b then Cmat a b * α j a * α i b else 0) =
                  B i j := by
              rw [hB_exp i j]
              have hswap : (∑ a : Fin r, ∑ b : Fin r,
                    if a < b then Cmat a b * α j a * α i b else 0) =
                  ∑ a : Fin r, ∑ b : Fin r, if b < a then Cmat a b * α i a * α j b else 0 := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
                  split_ifs <;> [(rw [hC_sym b a]; ring); rfl]
              rw [hswap, ← Finset.sum_add_distrib]
              conv_lhs => arg 2; ext a; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              rcases lt_trichotomy a b with hlt | rfl | hgt
              · simp [hlt, not_lt_of_gt hlt]; ring
              · simp [hC_diag a]
              · simp [hgt, not_lt_of_gt hgt]; ring
            calc f i j + f j i = C ((∑ a : Fin r, ∑ b : Fin r,
                    if a < b then Cmat a b * α i a * α j b else 0) +
                  (∑ a : Fin r, ∑ b : Fin r,
                    if a < b then Cmat a b * α j a * α i b else 0)) * X i * X j := by
                  simp only [f, map_add]; ring
              _ = C (B i j) * X i * X j := by rw [hsc]
          · rfl
        · exact Finset.sum_congr rfl fun i _ ↦ by simp only [f, sq, mul_assoc]
      rw [hsplit_Q]
      have hsum_cancel : (∑ i : Fin n, C (P.coeff (Finsupp.single i 2)) * X i ^ 2) =
          (∑ i : Fin n, C (∑ a : Fin r, ∑ b : Fin r,
            if a < b then Cmat a b * α i a * α i b else 0) * X i ^ 2) +
          ∑ i : Fin n, C (diagCoeff i) * X i ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hzero : C (∑ a : Fin r, ∑ b : Fin r,
              if a < b then Cmat a b * α i a * α i b else 0) * X i ^ 2 +
            C (∑ a : Fin r, ∑ b : Fin r,
              if a < b then Cmat a b * α i a * α i b else 0) * X i ^ 2 = 0 := by
          rw [← add_mul, ← map_add, h2_sum, map_zero, zero_mul]
        simp only [diagCoeff, map_add]; linear_combination -hzero
      rw [hsum_cancel, add_assoc]
    obtain ⟨L, hL_hom, hL_eq⟩ := sum_C_mul_X_sq_of_two_eq_zero h2F diagCoeff
    have hL_rk : HasSchmidtRankLe 2 (L * L) 1 := by
      rw [hasSchmidtRankLe_def]
      exact ⟨1, fun _ ↦ L * L, le_rfl, fun _ ↦
        isSchmidtRankOne_iff.mpr ⟨1, L, L, le_rfl, by omega, hL_hom, hL_hom, rfl⟩, by simp⟩
    have hQ_rk : HasSchmidtRankLe 2 Q_cross r := by
      rw [hasSchmidtRankLe_def]
      refine ⟨r, fun a ↦ Y a * (∑ b : Fin r, if a < b then C (Cmat a b) * Y b else 0), le_rfl,
        fun a ↦ isSchmidtRankOne_iff.mpr
          ⟨1, Y a, _, le_rfl, by omega, isHomogeneous_sum_C_mul_X _, ?_, rfl⟩, rfl⟩
      refine Finset.sum_induction _ (fun p : MvPolynomial (Fin n) F ↦ p.IsHomogeneous 1)
        (fun _ _ ha hb ↦ ha.add hb) (isHomogeneous_zero _ _ _) fun b _ ↦ ?_
      split_ifs
      · have hC_hom : (C (Cmat a b) : MvPolynomial (Fin n) F).IsHomogeneous 0 := fun d hd ↦ by
          simp only [coeff_C] at hd; split_ifs at hd with h0
          · subst h0; simp
          · exact absurd rfl hd
        rw [← zero_add 1]; exact hC_hom.mul (isHomogeneous_sum_C_mul_X _)
      · exact isHomogeneous_zero _ _ _
    rw [hP2_eq, hL_eq]
    exact (hQ_rk.add hL_rk).schmidtRank_le

/-- **Degree-`2` bias-implies-low-rank theorem over arbitrary finite fields**:
if `P : MvPolynomial (Fin n) F` has `P.totalDegree ≤ 2` and `0 < δ ≤ ‖polyBias ψ P‖`, then
`schmidtRank 2 (homogeneousComponent 2 P) ≤ ⌊2 * (-Real.logb (Fintype.card F) δ)⌋₊ + 1` in all
characteristics (including `char F = 2`). -/
theorem schmidtRank_homogeneousComponent_two_le_of_bias {n : ℕ} {F : Type*}
    [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (hbias : δ ≤ ‖polyBias ψ P‖) :
    schmidtRank 2 (homogeneousComponent 2 P) ≤
      ⌊2 * (-Real.logb (Fintype.card F) δ)⌋₊ + 1 :=
  (schmidtRank_two_le_rank_quadPolarMatrix_add_one P).trans
    (Nat.add_le_add_right (rank_quadPolarMatrix_le_of_bias hψ hP hδ hbias) 1)

/-- Sharp odd-characteristic refinement of `schmidtRank_homogeneousComponent_two_le_of_bias`:
when `ringChar F ≠ 2`, `schmidtRank 2 (homogeneousComponent 2 P) ≤ ⌊2 * (-log_q δ)⌋₊`. -/
theorem schmidtRank_homogeneousComponent_two_le_of_bias_of_char_ne_two {n : ℕ} {F : Type*}
    [Field F] [Fintype F] (h2 : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (hbias : δ ≤ ‖polyBias ψ P‖) :
    schmidtRank 2 (homogeneousComponent 2 P) ≤
      ⌊2 * (-Real.logb (Fintype.card F) δ)⌋₊ :=
  (schmidtRank_two_le_rank_quadPolarMatrix_of_char_ne_two h2 P).trans
    (rank_quadPolarMatrix_le_of_bias hψ hP hδ hbias)

/-- **Degree-`2` Green–Tao polynomial rank bound over arbitrary finite fields**:
if `P : MvPolynomial (Fin n) F` has `P.totalDegree ≤ 2` and `0 < δ ≤ ‖polyBias ψ P‖`, then
`MvPolynomial.polyRank 1 P ≤ ⌊2 * (-Real.logb (Fintype.card F) δ)⌋₊ + 2` in all
characteristics (including `char F = 2`). -/
theorem polyRank_one_le_of_bias {n : ℕ} {F : Type*}
    [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (hbias : δ ≤ ‖polyBias ψ P‖) :
    MvPolynomial.polyRank 1 P ≤ ⌊2 * (-Real.logb (Fintype.card F) δ)⌋₊ + 2 := by
  have h1 : MvPolynomial.polyRank 1 P ≤ schmidtRank 2 (homogeneousComponent 2 P) + 1 :=
    polyRank_le_schmidtRank_homogeneousComponent_add_one (d := 2) le_rfl hP
  have h2 := schmidtRank_homogeneousComponent_two_le_of_bias hψ hP hδ hbias
  omega

/-- Sharp odd-characteristic refinement of `polyRank_one_le_of_bias`:
when `ringChar F ≠ 2`, `MvPolynomial.polyRank 1 P ≤ ⌊2 * (-log_q δ)⌋₊ + 1`. -/
theorem polyRank_one_le_of_bias_of_char_ne_two {n : ℕ} {F : Type*}
    [Field F] [Fintype F] (h2 : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (hbias : δ ≤ ‖polyBias ψ P‖) :
    MvPolynomial.polyRank 1 P ≤ ⌊2 * (-Real.logb (Fintype.card F) δ)⌋₊ + 1 := by
  have h1 : MvPolynomial.polyRank 1 P ≤ schmidtRank 2 (homogeneousComponent 2 P) + 1 :=
    polyRank_le_schmidtRank_homogeneousComponent_add_one (d := 2) le_rfl hP
  have h3 := schmidtRank_homogeneousComponent_two_le_of_bias_of_char_ne_two h2 hψ hP hδ hbias
  omega

end DegreeTwo

section MatSpace

private lemma exists_dual_vectors_of_linearIndependent {F U : Type*} [Field F]
    [AddCommGroup U] [Module F U] {r : ℕ} (ℓ : Fin r → (U →ₗ[F] F))
    (hli : LinearIndependent F ℓ) :
    ∃ v : Fin r → U, ∀ i j : Fin r, ℓ i (v j) = if i = j then 1 else 0 := by
  let ev : U →ₗ[F] (Fin r → F) :=
    { toFun := fun u i ↦ ℓ i u, map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  have hsurj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]; by_contra hlt
    obtain ⟨φ, hφ0, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hlt)
    have hsum0 : (∑ i : Fin r, φ (Pi.single i 1) • ℓ i) = 0 := by
      ext u; simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]
      have hφ_ev : φ (ev u) = 0 := LinearMap.mem_ker.mp (hφ_ker ⟨u, rfl⟩)
      have hev_exp : ev u = ∑ i : Fin r, (ℓ i u) • Pi.single i (1 : F) := by
        ext j; simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi.symm]) (by simp)]; simp
      rw [hev_exp, map_sum] at hφ_ev
      simp only [map_smul, smul_eq_mul] at hφ_ev; simpa [mul_comm] using hφ_ev
    have hcoeff0 : ∀ i : Fin r, φ (Pi.single i 1) = 0 := fun i ↦
      (linearIndependent_iff'.mp hli) Finset.univ (fun j ↦ φ (Pi.single j 1))
        (by simpa using hsum0) i (Finset.mem_univ i)
    apply hφ0; refine LinearMap.ext fun x ↦ ?_
    have hx_exp : x = ∑ i : Fin r, x i • Pi.single i (1 : F) := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi.symm]) (by simp)]; simp
    rw [hx_exp, map_sum]; simp [hcoeff0]
  choose v hv using fun j : Fin r ↦ hsurj (Pi.single j 1)
  exact ⟨v, fun i j ↦ by simpa [ev, Pi.single_apply, eq_comm] using congrFun (hv j) i⟩

private lemma isCompl_projections {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {A B : Submodule F V} (hAB : IsCompl A B) :
    ∃ (πA : V →ₗ[F] A) (πB : V →ₗ[F] B), ∀ z : V, (πA z).1 + (πB z).1 = z := by
  let addMap : ↥A × ↥B →ₗ[F] V :=
    { toFun := fun p ↦ p.1.1 + p.2.1
      map_add' := fun p q ↦ by simp; abel
      map_smul' := fun c p ↦ by simp [smul_add] }
  have hinj : Function.Injective addMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨a, b⟩ hab
    have hmem : a.1 ∈ A ⊓ B := ⟨a.2, by
      rw [eq_neg_of_add_eq_zero_left (hab : a.1 + b.1 = 0)]; exact B.neg_mem b.2⟩
    rw [hAB.inf_eq_bot] at hmem
    have hb0 : b = 0 := Subtype.ext (by have h0 : a.1 + b.1 = 0 := hab; rwa [hmem, zero_add] at h0)
    exact Prod.ext (Subtype.ext hmem) hb0
  have hsurj : Function.Surjective addMap := fun z ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
      (by rw [hAB.sup_eq_top]; exact Submodule.mem_top : z ∈ A ⊔ B)
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  let e := LinearEquiv.ofBijective addMap ⟨hinj, hsurj⟩
  exact ⟨(LinearMap.fst F ↥A ↥B).comp e.symm.toLinearMap,
    (LinearMap.snd F ↥A ↥B).comp e.symm.toLinearMap, fun z ↦ e.apply_symm_apply z⟩

/-- **Green–Tao bounded-rank subspace of matrices lemma (slice-rank form)**:
over any field `F` with `|F| ≥ 3` (`∃ a : F, a ≠ 0 ∧ a ≠ 1`), if `T : V →ₗ[F] U →ₗ[F] U →ₗ[F] F`
is a trilinear form on finite-dimensional `F`-vector spaces `V, U` in the same universe such that
every slice `T z` has matrix rank at most `R`, then `(p ↦ T (p 0) (p 1) (p 2))` admits a slice
decomposition of length at most `R ^ 2 + 2 * R`. -/
theorem hasSliceRankLe_of_forall_matrix_rank_le.{u, v} {F : Type u} {V U : Type v} [Field F]
    (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (T : V →ₗ[F] (U →ₗ[F] (U →ₗ[F] F))) {R : ℕ}
    (hR : ∀ z : V, Module.finrank F (LinearMap.range (T z)) ≤ R) :
    HasSliceRankLe (fun p : (i : Fin 3) → ![V, U, U] i ↦ T (p 0) (p 1) (p 2))
      (R ^ 2 + 2 * R) := by
  classical
  let rk : V → ℕ := fun z ↦ Module.finrank F (LinearMap.range (T z))
  let S : Finset ℕ := (Finset.range (R + 1)).filter (fun r ↦ ∃ z : V, rk z = r)
  have hS_ne : S.Nonempty := ⟨rk 0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hR 0)), 0, rfl⟩⟩
  let r₀ : ℕ := S.max' hS_ne
  obtain ⟨hmem_range, z₀, hz₀⟩ := Finset.mem_filter.mp (S.max'_mem hS_ne)
  have hr₀_le_R : r₀ ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem_range)
  have hrk_le : ∀ z : V, rk z ≤ r₀ := fun z ↦
    Finset.le_max' S (rk z) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hR z)), z, rfl⟩)
  let B₀ : U →ₗ[F] (U →ₗ[F] F) := T z₀
  have : Module.Free F ↥(LinearMap.range B₀) := Module.Free.of_divisionRing F ↥(LinearMap.range B₀)
  let eR : LinearMap.range B₀ ≃ₗ[F] (Fin r₀ → F) :=
    LinearEquiv.ofFinrankEq (LinearMap.range B₀) (Fin r₀ → F)
      (by rw [show Module.finrank F (LinearMap.range B₀) = r₀ from hz₀, Module.finrank_fin_fun])
  choose w hw_eq using fun i : Fin r₀ ↦ (eR.symm (Pi.single i 1)).2
  let ℓ : Fin r₀ → (U →ₗ[F] F) := fun i ↦ B₀ (w i)
  have hℓ_li : LinearIndependent F ℓ := by
    rw [linearIndependent_iff']; intro s c hsum i hi
    have hsum' : (∑ j ∈ s, c j • (eR.symm (Pi.single j 1))) = 0 :=
      Subtype.ext (by simpa [ℓ, hw_eq] using hsum)
    have hcoord := congrFun (congrArg eR hsum') i
    simp only [map_sum, map_zero, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      LinearEquiv.apply_symm_apply, Pi.single_apply, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single i _ (by simp [hi])] at hcoord
    · simpa using hcoord
    · intro j _ hj; simp [hj.symm]
  obtain ⟨v, hv⟩ := exists_dual_vectors_of_linearIndependent ℓ hℓ_li
  let l : Fin r₀ → U →ₗ[F] F := fun i ↦
    { toFun := fun u ↦ T z₀ u (v i), map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  let r_fun : Fin r₀ → U →ₗ[F] F := fun j ↦ ℓ j
  have hu_ker : ∀ u : U, B₀ (u - ∑ i : Fin r₀, l i u • w i) = 0 := fun u ↦ by
    have hmem : B₀ u ∈ LinearMap.range B₀ := ⟨u, rfl⟩
    let c := eR ⟨B₀ u, hmem⟩
    have hB₀u_val : B₀ u = ∑ i : Fin r₀, c i • ℓ i := by
      simpa [ℓ, hw_eq, c] using congrArg Subtype.val (fin_equiv_expand eR ⟨B₀ u, hmem⟩)
    have hc_eq : ∀ j : Fin r₀, c j = l j u := fun j ↦ by
      have hj := congrArg (fun f : U →ₗ[F] F ↦ f (v j)) hB₀u_val
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hj
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hv i j, hi]) (by simp)] at hj
      simpa [hv j j, l] using hj.symm
    rw [map_sub, map_sum]; simp only [map_smul]; rw [hB₀u_val]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hc_eq i], sub_self]
  let A : V →ₗ[F] (Fin r₀ × Fin r₀ → F) :=
    { toFun := fun z p ↦ T z (w p.1) (v p.2)
      map_add' := fun _ _ ↦ by ext p; simp
      map_smul' := fun _ _ ↦ by ext p; simp }
  let V' : Submodule F V := LinearMap.ker A
  have hker_vanish : ∀ z ∈ V', ∀ u' v' : U,
      B₀ u' = 0 → (∀ i : Fin r₀, r_fun i v' = 0) → T z u' v' = 0 := by
    intro z hz u' v' hu' hv'
    have hAz : ∀ i j : Fin r₀, T z (w i) (v j) = 0 := fun i j ↦
      congrFun (LinearMap.mem_ker.mp hz) (i, j)
    let us : Fin (r₀ + 1) → U := Fin.snoc w u'
    let vs : Fin (r₀ + 1) → U := Fin.snoc v v'
    have hus_cast : ∀ p : Fin r₀, us p.castSucc = w p := fun p ↦ by simp [us]
    have hus_last : us (Fin.last r₀) = u' := by simp [us]
    have hvs_cast : ∀ q : Fin r₀, vs q.castSucc = v q := fun q ↦ by simp [vs]
    have hvs_last : vs (Fin.last r₀) = v' := by simp [vs]
    let cvec : Fin r₀ → F := fun p ↦ T z (w p) v'
    let dvec : Fin r₀ → F := fun q ↦ T z u' (v q)
    let e_val : F := T z u' v'
    let S_sum : F := ∑ p : Fin r₀, dvec p * cvec p
    have hquad_eq : ∀ t : F, t * e_val = t ^ 2 * S_sum := fun t ↦ by
      let zt := z₀ + t • z
      let ψ_left : (Fin (r₀ + 1) → F) →ₗ[F] U :=
        { toFun := fun y ↦ ∑ p : Fin (r₀ + 1), y p • us p
          map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [mul_smul, ← Finset.smul_sum] }
      let ψ_right : (U →ₗ[F] F) →ₗ[F] (Fin (r₀ + 1) → F) :=
        { toFun := fun f q ↦ f (vs q), map_add' := fun _ _ ↦ by ext q; simp
          map_smul' := fun _ _ ↦ by ext q; simp }
      let Φ : (Fin (r₀ + 1) → F) →ₗ[F] (Fin (r₀ + 1) → F) := ψ_right.comp ((T zt).comp ψ_left)
      have hfin_range : Module.finrank F (LinearMap.range Φ) ≤ r₀ := by
        calc Module.finrank F (LinearMap.range Φ)
            = Module.finrank F (Submodule.map ψ_right (LinearMap.range ((T zt).comp ψ_left))) := by
              rw [LinearMap.range_comp]
          _ ≤ Module.finrank F (LinearMap.range ((T zt).comp ψ_left)) :=
              Submodule.finrank_map_le _ _
          _ ≤ Module.finrank F (LinearMap.range (T zt)) :=
              Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
          _ ≤ r₀ := hrk_le zt
      have hker_nontriv : LinearMap.ker Φ ≠ ⊥ := fun hbot ↦ by
        have hrk := LinearMap.finrank_range_add_finrank_ker Φ
        rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrk; omega
      obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
      have hy_expand : ∀ q : Fin (r₀ + 1), ∑ p : Fin (r₀ + 1), y p * T zt (us p) (vs q) = 0 :=
        fun q ↦ by
          have h := congrFun (LinearMap.mem_ker.mp hy_mem) q
          simpa [Φ, ψ_left, ψ_right, map_sum, map_smul, smul_eq_mul] using h
      have hT_cc : ∀ p q : Fin r₀, T zt (us p.castSucc) (vs q.castSucc) = if p = q then 1 else 0 :=
        fun p q ↦ by
          rw [hus_cast p, hvs_cast q]
          simp [zt, show T z₀ (w p) (v q) = ℓ p (v q) from rfl, hv p q, hAz p q]
      have hT_lc : ∀ q : Fin r₀, T zt (us (Fin.last r₀)) (vs q.castSucc) = t * dvec q :=
        fun q ↦ by
          rw [hus_last, hvs_cast q]
          have h0 : T z₀ u' (v q) = 0 := by simpa [B₀] using LinearMap.ext_iff.mp hu' (v q)
          simp [zt, h0, dvec]
      have hT_cl : ∀ p : Fin r₀, T zt (us p.castSucc) (vs (Fin.last r₀)) = t * cvec p :=
        fun p ↦ by
          rw [hus_cast p, hvs_last]
          have h0 : T z₀ (w p) v' = 0 := hv' p
          simp [zt, h0, cvec]
      have hT_ll : T zt (us (Fin.last r₀)) (vs (Fin.last r₀)) = t * e_val := by
        rw [hus_last, hvs_last]
        have h0 : T z₀ u' v' = 0 := by simpa [B₀] using LinearMap.ext_iff.mp hu' v'
        simp [zt, h0, e_val]
      have hy_cast : ∀ q : Fin r₀, y q.castSucc = - (y (Fin.last r₀) * (t * dvec q)) := fun q ↦ by
        have h := hy_expand q.castSucc; rw [Fin.sum_univ_castSucc] at h
        have hsum_q : (∑ p : Fin r₀, y p.castSucc * T zt (us p.castSucc) (vs q.castSucc)) =
            y q.castSucc := by
          simp_rw [hT_cc]; rw [Finset.sum_eq_single q (fun p _ hp ↦ by simp [hp]) (by simp)]; simp
        rw [hsum_q, hT_lc q] at h; exact eq_neg_of_add_eq_zero_left h
      have hy_last_ne : y (Fin.last r₀) ≠ 0 := fun hy0 ↦ hy_ne <| by
        ext i; refine Fin.lastCases hy0 (fun q ↦ by simp [hy_cast q, hy0]) i
      have hlast := hy_expand (Fin.last r₀)
      rw [Fin.sum_univ_castSucc] at hlast; simp_rw [hT_cl, hy_cast] at hlast; rw [hT_ll] at hlast
      have hfac : y (Fin.last r₀) * (t * e_val - t ^ 2 * S_sum) = 0 := by
        calc y (Fin.last r₀) * (t * e_val - t ^ 2 * S_sum)
            = (∑ p : Fin r₀, -(y (Fin.last r₀) * (t * dvec p)) * (t * cvec p)) +
                y (Fin.last r₀) * (t * e_val) := by
              simp only [S_sum, Finset.mul_sum, mul_sub, neg_mul, Finset.sum_neg_distrib]; ring_nf
          _ = 0 := hlast
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hy_last_ne)
    have h1 := hquad_eq 1; simp only [one_mul, one_pow] at h1
    obtain ⟨a, ha0, ha1⟩ := hF
    have ha := hquad_eq a; rw [← h1] at ha
    have hfac : a * (1 - a) * e_val = 0 := by linear_combination ha
    rcases mul_eq_zero.mp hfac with h0 | he0
    · rcases mul_eq_zero.mp h0 with rfl | h1a
      · exact absurd rfl ha0
      · exact absurd (sub_eq_zero.mp h1a).symm ha1
    · exact he0
  obtain ⟨C, hVC⟩ := Submodule.exists_isCompl V'
  obtain ⟨πV', πC, hπ_add⟩ := isCompl_projections hVC
  let m : ℕ := Module.finrank F C
  have hm_le : m ≤ R ^ 2 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hVC
    have h2 := LinearMap.finrank_range_add_finrank_ker A
    change Module.finrank F V' + m = Module.finrank F V at h1
    change Module.finrank F (LinearMap.range A) + Module.finrank F V' = Module.finrank F V at h2
    have hle_dom : Module.finrank F (LinearMap.range A) ≤
        Module.finrank F (Fin r₀ × Fin r₀ → F) := Submodule.finrank_le _
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at hle_dom
    have hmr : m ≤ r₀ ^ 2 := by rw [sq]; omega
    exact hmr.trans (Nat.pow_le_pow_left hr₀_le_R 2)
  have : Module.Free F ↥C := Module.Free.of_divisionRing F ↥C
  let eC : C ≃ₗ[F] (Fin m → F) :=
    LinearEquiv.ofFinrankEq C (Fin m → F) (by rw [Module.finrank_fin_fun])
  let cVec : Fin m → V := fun s ↦ (eC.symm (Pi.single s 1)).1
  have hC_exp : ∀ c_el : C, c_el.1 = ∑ s : Fin m, eC c_el s • cVec s := fun c_el ↦ by
    simpa [cVec] using congrArg Subtype.val (fin_equiv_expand eC c_el)
  let Xdom := (i : Fin 3) → ![V, U, U] i
  let p0 : Xdom → V := fun p ↦ p 0
  let p1 : Xdom → U := fun p ↦ p 1
  let p2 : Xdom → U := fun p ↦ p 2
  let T_full : Xdom → F := fun p ↦ T (p0 p) (p1 p) (p2 p)
  let T_C : Fin m → Xdom → F := fun s p ↦ eC (πC (p0 p)) s * T (cVec s) (p1 p) (p2 p)
  let T_left : Fin r₀ → Xdom → F := fun i p ↦ l i (p1 p) * T (πV' (p0 p)).1 (w i) (p2 p)
  let T_right : Fin r₀ → Xdom → F := fun j p ↦
    r_fun j (p2 p) * T (πV' (p0 p)).1 (p1 p - ∑ i : Fin r₀, l i (p1 p) • w i) (v j)
  have hT_C_slice : ∀ s : Fin m, HasSliceRankLe (T_C s) 1 := fun s ↦
    IsModeSlice.hasSliceRankLe_one (i := 0) ⟨fun x₀ ↦ eC (πC x₀) s,
      fun xrest ↦ T (cVec s) (xrest ⟨1, by decide⟩) (xrest ⟨2, by decide⟩), fun _ ↦ rfl⟩
  have hT_left_slice : ∀ i : Fin r₀, HasSliceRankLe (T_left i) 1 := fun i ↦
    IsModeSlice.hasSliceRankLe_one (i := 1) ⟨fun x₁ ↦ l i x₁,
      fun xrest ↦ T (πV' (xrest ⟨0, by decide⟩)).1 (w i) (xrest ⟨2, by decide⟩), fun _ ↦ rfl⟩
  have hT_right_slice : ∀ j : Fin r₀, HasSliceRankLe (T_right j) 1 := fun j ↦
    IsModeSlice.hasSliceRankLe_one (i := 2) ⟨fun x₂ ↦ r_fun j x₂, fun xrest ↦
      let x1 : U := xrest ⟨1, by decide⟩
      T (πV' (xrest ⟨0, by decide⟩)).1 (x1 - ∑ i : Fin r₀, l i x1 • w i) (v j), fun _ ↦ rfl⟩
  have hT_eq : T_full = (∑ s : Fin m, T_C s) + (∑ i : Fin r₀, T_left i) +
      (∑ j : Fin r₀, T_right j) := by
    ext p; simp only [T_full, T_C, T_left, T_right, Finset.sum_apply, Pi.add_apply]
    have hsplit_p0 : T (p0 p) (p1 p) (p2 p) =
        T (πV' (p0 p)).1 (p1 p) (p2 p) + T (πC (p0 p)).1 (p1 p) (p2 p) := by
      conv_lhs => rw [(hπ_add (p0 p)).symm, map_add, LinearMap.add_apply, LinearMap.add_apply]
    have hC_term : T (πC (p0 p)).1 (p1 p) (p2 p) =
        ∑ s : Fin m, eC (πC (p0 p)) s * T (cVec s) (p1 p) (p2 p) := by
      conv_lhs => rw [hC_exp (πC (p0 p))]
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        smul_eq_mul]
    let z' := (πV' (p0 p)).1
    let u' := p1 p - ∑ i : Fin r₀, l i (p1 p) • w i
    let v' := p2 p - ∑ j : Fin r₀, r_fun j (p2 p) • v j
    have hv'_ker : ∀ i : Fin r₀, r_fun i v' = 0 := fun i ↦ by
      simp only [v', map_sub, map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        simp [show r_fun i (v j) = ℓ i (v j) from rfl, hv i j, hj.symm]) (by simp)]
      simp [show r_fun i (v i) = ℓ i (v i) from rfl, hv i i]
    have hzero_u'v' : T z' u' v' = 0 :=
      hker_vanish z' (πV' (p0 p)).2 u' v' (hu_ker (p1 p)) hv'_ker
    have hV'_term : T z' (p1 p) (p2 p) =
        (∑ i : Fin r₀, l i (p1 p) * T z' (w i) (p2 p)) +
          ∑ j : Fin r₀, r_fun j (p2 p) * T z' u' (v j) := by
      calc T z' (p1 p) (p2 p) = T z' (u' + ∑ i : Fin r₀, l i (p1 p) • w i) (p2 p) := by
            conv_lhs => rw [show p1 p = u' + ∑ i : Fin r₀, l i (p1 p) • w i by simp [u']]
        _ = T z' u' (p2 p) + ∑ i : Fin r₀, l i (p1 p) * T z' (w i) (p2 p) := by
            simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
              LinearMap.smul_apply, smul_eq_mul]
        _ = T z' u' (v' + ∑ j : Fin r₀, r_fun j (p2 p) • v j) +
            ∑ i : Fin r₀, l i (p1 p) * T z' (w i) (p2 p) := by
            conv_lhs => arg 1; arg 2; rw [show p2 p = v' + ∑ j : Fin r₀, r_fun j (p2 p) • v j by
              simp [v']]
        _ = T z' u' v' + (∑ j : Fin r₀, r_fun j (p2 p) * T z' u' (v j)) +
            ∑ i : Fin r₀, l i (p1 p) * T z' (w i) (p2 p) := by
            simp only [map_add, map_sum, map_smul, smul_eq_mul]
        _ = (∑ i : Fin r₀, l i (p1 p) * T z' (w i) (p2 p)) +
            ∑ j : Fin r₀, r_fun j (p2 p) * T z' u' (v j) := by
            rw [hzero_u'v', zero_add, add_comm]
    rw [hsplit_p0, hC_term, hV'_term]; ring
  have hsum_rk : HasSliceRankLe T_full (m + r₀ + r₀) := by
    rw [hT_eq]
    have h1 := hasSliceRankLe_sum (Finset.univ : Finset (Fin m)) (fun s _ ↦ hT_C_slice s)
    have h2 := hasSliceRankLe_sum (Finset.univ : Finset (Fin r₀)) (fun i _ ↦ hT_left_slice i)
    have h3 := hasSliceRankLe_sum (Finset.univ : Finset (Fin r₀)) (fun j _ ↦ hT_right_slice j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      at h1 h2 h3
    exact (h1.add h2).add h3
  exact hsum_rk.mono (by omega)

/-- **Green–Tao bounded-rank subspace of matrices lemma (slice rank)**:
over any field `F` with `|F| ≥ 3` (`∃ a : F, a ≠ 0 ∧ a ≠ 1`), if `T : V →ₗ[F] U →ₗ[F] U →ₗ[F] F`
is a trilinear form on finite-dimensional `F`-vector spaces `V, U` in the same universe such that
every slice `T z` has matrix rank at most `R`, then
`sliceRank (fun p : (i : Fin 3) → ![V, U, U] i ↦ T (p 0) (p 1) (p 2)) ≤ R ^ 2 + 2 * R`. -/
theorem sliceRank_le_of_forall_matrix_rank_le.{u, v} {F : Type u} {V U : Type v} [Field F]
    (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (T : V →ₗ[F] (U →ₗ[F] (U →ₗ[F] F))) {R : ℕ}
    (hR : ∀ z : V, Module.finrank F (LinearMap.range (T z)) ≤ R) :
    sliceRank (fun p : (i : Fin 3) → ![V, U, U] i ↦ T (p 0) (p 1) (p 2)) ≤
      R ^ 2 + 2 * R :=
  (hasSliceRankLe_of_forall_matrix_rank_le hF T hR).sliceRank_le

end MatSpace

section DegreeThree

/-- Quantitative degree-`3` Bogolyubov–Chang / Green–Tao bias-to-rank bound `B_3(q, δ)`. -/
@[expose]
noncomputable def bogolyubovChangRankBoundThree (q : ℕ) (δ : ℝ) : ℕ :=
  let r : ℕ := ⌊2 * (-Real.logb q (δ ^ 2 / 2))⌋₊
  let R : ℕ := 4 * r
  ⌊8 * δ⁻¹ ^ 2 * Real.log (2 / δ ^ 2)⌋₊ + (R ^ 2 + 2 * R)

/-- Definitional unfolding of `bogolyubovChangRankBoundThree`. -/
theorem bogolyubovChangRankBoundThree_def (q : ℕ) (δ : ℝ) :
    bogolyubovChangRankBoundThree q δ =
      ⌊8 * δ⁻¹ ^ 2 * Real.log (2 / δ ^ 2)⌋₊ +
        ((4 * ⌊2 * (-Real.logb q (δ ^ 2 / 2))⌋₊) ^ 2 +
          2 * (4 * ⌊2 * (-Real.logb q (δ ^ 2 / 2))⌋₊)) :=
  rfl

private lemma exists_ne_zero_ne_one_of_three_le_card {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
  classical
  by_contra h; push Not at h
  have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := fun a _ ↦ by
    by_cases ha0 : a = 0 <;> simp [ha0, h]
  have hcard : Fintype.card F ≤ ({0, 1} : Finset F).card := Finset.card_le_card hsub
  have hcard2 : ({0, 1} : Finset F).card ≤ 2 := by
    have := Finset.card_insert_le (0 : F) ({1} : Finset F); simp at this ⊢
  omega

private lemma discreteDiff_comm' {n : ℕ} {R : Type*} [CommRing R] (u v : Fin n → R)
    (P : MvPolynomial (Fin n) R) :
    discreteDiff u (discreteDiff v P) = discreteDiff v (discreteDiff u P) := by
  let τ : (Fin n → R) → (MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R) :=
    fun a ↦ aeval (fun i ↦ X i + C (a i))
  have hτ : ∀ a Q, discreteDiff a Q = τ a Q - Q := fun _ _ ↦ rfl
  have hC : ∀ a : R, algebraMap R (MvPolynomial (Fin n) R) a = C a := fun _ ↦ rfl
  have hcomm : τ u (τ v P) = τ v (τ u P) := by
    change (τ u).comp (τ v) P = (τ v).comp (τ u) P; congr 1
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, τ, aeval_X, map_add, aeval_C, hC]; abel
  rw [hτ, hτ, hτ, hτ, map_sub, map_sub, hcomm]; abel

private lemma toMultilinearMap_polyToTensor_three_eq_quadPolarMatrix {n : ℕ} {F : Type*}
    [Field F] {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ 3)
    (y u v : Fin n → F) :
    TensorRank.toMultilinearMap (polyToTensor 3 P) ![y, u, v] =
      u ⬝ᵥ quadPolarMatrix (discreteDiff y P) *ᵥ v := by
  classical
  have hQdeg : (discreteDiff y P).totalDegree ≤ 2 := by
    have := totalDegree_discreteDiff_le y P; omega
  rw [← eval_polar_eq_dotProduct_quadPolarMatrix hQdeg u v]
  have hev_diff : eval (u + v) (discreteDiff y P) - eval u (discreteDiff y P) -
      eval v (discreteDiff y P) + eval 0 (discreteDiff y P) =
      eval 0 (discreteDiff u (discreteDiff v (discreteDiff y P))) := by
    simp only [eval_discreteDiff, zero_add]; ring
  have hiter_eq : iterDiscreteDiff ![y, u, v] P =
      discreteDiff u (discreteDiff v (discreteDiff y P)) := by
    change discreteDiff y (discreteDiff u (discreteDiff v P)) = _
    rw [discreteDiff_comm' y u (discreteDiff v P), discreteDiff_comm' y v P]
  rw [hev_diff, ← hiter_eq]; exact (eval_iterDiscreteDiff_eq_toMultilinearMap hP ![y, u, v] 0).symm

private lemma finrank_range_bilinear_eq_matrix_rank {n : ℕ} {F : Type*} [Field F]
    (B : (Fin n → F) →ₗ[F] ((Fin n → F) →ₗ[F] F)) (M : Matrix (Fin n) (Fin n) F)
    (hBM : ∀ u v : Fin n → F, B u v = u ⬝ᵥ M *ᵥ v) :
    Module.finrank F (LinearMap.range B) = M.rank := by
  classical
  let eDual : ((Fin n → F) →ₗ[F] F) ≃ₗ[F] (Fin n → F) :=
    { toFun := fun φ j ↦ φ (Pi.single j 1)
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp
      invFun := fun w ↦
        { toFun := fun v ↦ w ⬝ᵥ v, map_add' := fun _ _ ↦ by simp [dotProduct_add]
          map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
      left_inv := fun φ ↦ LinearMap.ext fun v ↦ by
        have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : F) := by
          ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp
        conv_rhs => rw [hv]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      right_inv := fun w ↦ by
        ext j; simp only [LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
        rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]; simp }
  have hcomp : eDual.toLinearMap.comp B = Mᵀ.mulVecLin := by
    refine LinearMap.ext fun u ↦ funext fun j ↦ ?_
    change B u (Pi.single j 1) = (Mᵀ *ᵥ u) j
    rw [hBM u (Pi.single j 1)]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single j (fun k _ hk ↦
      Finset.sum_eq_zero fun i _ ↦ by simp [hk]) (by simp)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hfin : Module.finrank F (LinearMap.range B) =
      Module.finrank F (LinearMap.range Mᵀ.mulVecLin) := by
    rw [← hcomp, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective eDual.toLinearMap eDual.injective
      (LinearMap.range B)).finrank_eq
  rw [hfin, Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose]

private def trilinearOfTensor3 {n : ℕ} {F : Type*} [Field F] (T : (Fin 3 → Fin n) → F) :
    (Fin n → F) →ₗ[F] ((Fin n → F) →ₗ[F] ((Fin n → F) →ₗ[F] F)) where
  toFun y :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ∑ idx : Fin 3 → Fin n, T idx * (y (idx 0) * u (idx 1) * v (idx 2))
          map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          add_mul, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trilinearOfTensor3_apply {n : ℕ} {F : Type*} [Field F]
    (T : (Fin 3 → Fin n) → F) (y u v : Fin n → F) :
    trilinearOfTensor3 T y u v = TensorRank.toMultilinearMap T ![y, u, v] := by
  simp [trilinearOfTensor3, TensorRank.toMultilinearMap_apply, Fin.prod_univ_three, mul_assoc]

/-- **Degree-`3` Bogolyubov–Chang / Green–Tao bias-implies-low-rank theorem**:
for any finite field `F` with `3 ≤ Fintype.card F`, nontrivial additive character `ψ ≠ 1`,
`P : MvPolynomial (Fin n) F` with `P.totalDegree ≤ 3`, and `0 < δ ≤ ‖polyBias ψ P‖`, both the
slice rank and the partition rank of `polyToTensor 3 P` are at most
`bogolyubovChangRankBoundThree (Fintype.card F) δ`. -/
theorem partitionRank_polyToTensor_three_le_of_bias {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ 3)
    {δ : ℝ} (hδ : 0 < δ) (hbias : δ ≤ ‖polyBias ψ P‖) :
    sliceRank (polyToTensor 3 P) ≤ bogolyubovChangRankBoundThree (Fintype.card F) δ ∧
      partitionRank (polyToTensor 3 P) ≤ bogolyubovChangRankBoundThree (Fintype.card F) δ := by
  classical
  have hsq_le : δ ^ 2 ≤ 𝔼 y : Fin n → F, ‖polyBias ψ (discreteDiff y P)‖ :=
    (by nlinarith : δ ^ 2 ≤ ‖polyBias ψ P‖ ^ 2).trans
      (norm_polyBias_sq_le_expect_norm_polyBias_discreteDiff ψ P)
  let A : Finset (Fin n → F) :=
    Finset.univ.filter (fun y ↦ δ ^ 2 / 2 ≤ ‖polyBias ψ (discreteDiff y P)‖)
  let N : ℕ := Fintype.card (Fin n → F)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hdensity : δ ^ 2 / 2 ≤ (#A : ℝ) / (N : ℝ) := by
    have hsplit := (Finset.sum_add_sum_compl A (fun y ↦ ‖polyBias ψ (discreteDiff y P)‖)).symm
    have hsum1 : (∑ y ∈ A, ‖polyBias ψ (discreteDiff y P)‖) ≤ (#A : ℝ) :=
      (Finset.sum_le_sum fun y _ ↦ norm_polyBias_le_one ψ (discreteDiff y P)).trans (by simp)
    have hsum2 : (∑ y ∈ Aᶜ, ‖polyBias ψ (discreteDiff y P)‖) ≤ (N : ℝ) * (δ ^ 2 / 2) := by
      have hle_c : (∑ y ∈ Aᶜ, ‖polyBias ψ (discreteDiff y P)‖) ≤ (#Aᶜ : ℝ) * (δ ^ 2 / 2) :=
        (Finset.sum_le_sum fun y hy ↦ by
          have hnot : y ∉ A := Finset.mem_compl.mp hy
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          exact hnot.le).trans (by simp)
      have hcard_c : (#Aᶜ : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ Aᶜ)
      exact hle_c.trans (mul_le_mul_of_nonneg_right hcard_c (by positivity))
    rw [Finset.expect_eq_sum_div_card] at hsq_le
    have h1 : δ ^ 2 * (N : ℝ) ≤ ∑ y : Fin n → F, ‖polyBias ψ (discreteDiff y P)‖ :=
      (le_div_iff₀ hN_pos).mp hsq_le
    exact (le_div_iff₀ hN_pos).mpr (by linarith)
  have hA_ne : A.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.card_empty, Nat.cast_zero, zero_div] at hdensity; nlinarith
  obtain ⟨V, hV_sub, hV_codim⟩ := exists_submodule_subset_add_sub_add_of_dense A hA_ne
  let α : ℝ := (#A : ℝ) / (N : ℝ)
  have hcodim_le : n - Module.finrank F V ≤ ⌊8 * δ⁻¹ ^ 2 * Real.log (2 / δ ^ 2)⌋₊ := by
    refine hV_codim.trans (Nat.floor_mono ?_)
    have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hdensity
    have hα_le_one : α ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast Finset.card_le_univ A)
    have hinv_le : α⁻¹ ≤ 2 / δ ^ 2 := by
      simpa [α, inv_div] using inv_anti₀ (by positivity : 0 < δ ^ 2 / 2) hdensity
    have hinv_ge : 1 ≤ α⁻¹ := (one_le_inv₀ hα_pos).mpr hα_le_one
    have hlog_le := Real.log_le_log (lt_of_lt_of_le zero_lt_one hinv_ge) hinv_le
    have hmul := mul_le_mul hinv_le hlog_le (Real.log_nonneg hinv_ge) (by positivity)
    calc 4 * α⁻¹ * Real.log (α⁻¹) = 4 * (α⁻¹ * Real.log (α⁻¹)) := by ring
      _ ≤ 4 * ((2 / δ ^ 2) * Real.log (2 / δ ^ 2)) := by linarith
      _ = 8 * δ⁻¹ ^ 2 * Real.log (2 / δ ^ 2) := by ring
  let T_map := trilinearOfTensor3 (polyToTensor 3 P)
  let r : ℕ := ⌊2 * (-Real.logb (Fintype.card F) (δ ^ 2 / 2))⌋₊
  have hA_rk : ∀ y ∈ A, Module.finrank F (LinearMap.range (T_map y)) ≤ r := fun y hy ↦ by
    have hdeg_y : (discreteDiff y P).totalDegree ≤ 2 := by
      have := totalDegree_discreteDiff_le y P; omega
    rw [finrank_range_bilinear_eq_matrix_rank (T_map y) (quadPolarMatrix (discreteDiff y P))
      (fun u v ↦ by rw [trilinearOfTensor3_apply]
                    exact toMultilinearMap_polyToTensor_three_eq_quadPolarMatrix hP y u v)]
    exact rank_quadPolarMatrix_le_of_bias hψ hdeg_y (by positivity) (by simpa [A] using hy)
  have hV_rk : ∀ z : ↥V, Module.finrank F (LinearMap.range (T_map z.1)) ≤ 4 * r := fun z ↦ by
    have hz_mem : z.1 ∈ ((A + A) - (A + A) : Finset (Fin n → F)) := hV_sub z.2
    obtain ⟨u₁, hu₁, u₂, hu₂, hsub_eq⟩ := Finset.mem_sub.mp hz_mem
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Finset.mem_add.mp hu₁
    obtain ⟨y₃, hy₃, y₄, hy₄, rfl⟩ := Finset.mem_add.mp hu₂
    have hT_eq : T_map z.1 = T_map y₁ + T_map y₂ + (-(T_map y₃) + -(T_map y₄)) := by
      rw [← hsub_eq, sub_eq_add_neg, map_add, map_add, map_neg, map_add]; abel
    have hfin_add : ∀ f g : (Fin n → F) →ₗ[F] ((Fin n → F) →ₗ[F] F),
        Module.finrank F (LinearMap.range (f + g)) ≤
          Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.range g) :=
      fun f g ↦ (Submodule.finrank_mono (show LinearMap.range (f + g) ≤
        LinearMap.range f ⊔ LinearMap.range g from fun _ ⟨x, hx⟩ ↦
          hx ▸ Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩)).trans (by
        have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
        omega)
    have hfin_neg : ∀ f : (Fin n → F) →ₗ[F] ((Fin n → F) →ₗ[F] F),
        Module.finrank F (LinearMap.range (-f)) = Module.finrank F (LinearMap.range f) :=
      fun f ↦ congrArg (fun S : Submodule F _ ↦ Module.finrank F S) (by
        ext φ; simp only [LinearMap.mem_range, LinearMap.neg_apply]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩⟩)
    have h1 := hfin_add (T_map y₁ + T_map y₂) (-(T_map y₃) + -(T_map y₄))
    have h2 := hfin_add (T_map y₁) (T_map y₂)
    have h3 := hfin_add (-(T_map y₃)) (-(T_map y₄))
    rw [hfin_neg, hfin_neg] at h3
    have := hA_rk y₁ hy₁; have := hA_rk y₂ hy₂; have := hA_rk y₃ hy₃; have := hA_rk y₄ hy₄
    rw [hT_eq]; omega
  let T_V : ↥V →ₗ[F] ((Fin n → F) →ₗ[F] ((Fin n → F) →ₗ[F] F)) := T_map.comp V.subtype
  have hTV_has := hasSliceRankLe_of_forall_matrix_rank_le
    (exists_ne_zero_ne_one_of_three_le_card hq) T_V hV_rk
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  obtain ⟨πV, πW, hπ_add⟩ := isCompl_projections hVW
  let m : ℕ := Module.finrank F W
  have hm_le : m ≤ ⌊8 * δ⁻¹ ^ 2 * Real.log (2 / δ ^ 2)⌋₊ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hVW; rw [Module.finrank_fin_fun] at h1
    change Module.finrank F V + m = n at h1
    exact (show m = n - Module.finrank F V by omega) ▸ hcodim_le
  have : Module.Free F ↥W := Module.Free.of_divisionRing F ↥W
  let eW : W ≃ₗ[F] (Fin m → F) :=
    LinearEquiv.ofFinrankEq W (Fin m → F) (by rw [Module.finrank_fin_fun])
  let wVec : Fin m → Fin n → F := fun s ↦ (eW.symm (Pi.single s 1)).1
  have hW_exp : ∀ w_el : W, w_el.1 = ∑ s : Fin m, eW w_el s • wVec s := fun w_el ↦ by
    simpa [wVec] using congrArg Subtype.val (fin_equiv_expand eW w_el)
  let Xdom := Fin 3 → Fin n → F
  let T_full : Xdom → F := fun p ↦ T_map (p 0) (p 1) (p 2)
  let T_partV : Xdom → F := fun p ↦ T_map (πV (p 0)).1 (p 1) (p 2)
  let T_partW : Xdom → F := fun p ↦ T_map (πW (p 0)).1 (p 1) (p 2)
  have hT_full_eq : T_full = T_partV + T_partW := by
    ext p; simp only [T_full, T_partV, T_partW, Pi.add_apply]; conv_lhs => rw [← hπ_add (p 0)]
    simp
  have hpartV_rk : HasSliceRankLe T_partV ((4 * r) ^ 2 + 2 * (4 * r)) := by
    let φ : (i : Fin 3) → (Fin n → F) → ![↥V, Fin n → F, Fin n → F] i := fun i ↦
      match i with | ⟨0, _⟩ => πV | ⟨1, _⟩ => id | ⟨2, _⟩ => id
    exact hTV_has.comp φ
  have hpartW_rk : HasSliceRankLe T_partW m := by
    let S_W : Fin m → Xdom → F := fun s p ↦ eW (πW (p 0)) s * T_map (wVec s) (p 1) (p 2)
    have hS_W : ∀ s : Fin m, HasSliceRankLe (S_W s) 1 := fun s ↦
      IsModeSlice.hasSliceRankLe_one (i := 0) ⟨fun x₀ ↦ eW (πW x₀) s,
        fun xrest ↦ T_map (wVec s) (xrest ⟨1, by decide⟩) (xrest ⟨2, by decide⟩), fun _ ↦ rfl⟩
    have hTW_eq : T_partW = ∑ s : Fin m, S_W s := by
      ext p; simp only [T_partW, S_W, Finset.sum_apply]; conv_lhs => rw [hW_exp (πW (p 0))]; simp
    rw [hTW_eq]
    simpa using hasSliceRankLe_sum (Finset.univ : Finset (Fin m)) fun s _ ↦ hS_W s
  have hT_full_rk : HasSliceRankLe T_full (bogolyubovChangRankBoundThree (Fintype.card F) δ) := by
    rw [hT_full_eq]
    suffices hle : m + ((4 * r) ^ 2 + 2 * (4 * r)) ≤
        bogolyubovChangRankBoundThree (Fintype.card F) δ from
      (hpartV_rk.add hpartW_rk).mono (by omega)
    rw [bogolyubovChangRankBoundThree_def]; exact Nat.add_le_add_right hm_le _
  have hpull : polyToTensor 3 P =
      fun idx : Fin 3 → Fin n ↦ T_full (fun i ↦ Pi.single (idx i) 1) := by
    ext idx
    have h1 : polyToTensor 3 P idx =
        TensorRank.ofMultilinearMap (TensorRank.toMultilinearMap (polyToTensor 3 P)) idx := by
      rw [TensorRank.ofMultilinearMap_toMultilinearMap]
    rw [h1, TensorRank.ofMultilinearMap_apply]
    simp only [T_full, T_map, trilinearOfTensor3_apply]
    congr 1; ext i; fin_cases i <;> rfl
  have hsr_le :
      sliceRank (polyToTensor 3 P) ≤ bogolyubovChangRankBoundThree (Fintype.card F) δ := by
    rw [hpull]; exact (hT_full_rk.comp (fun _ u ↦ Pi.single u 1)).sliceRank_le
  exact ⟨hsr_le, (partitionRank_le_sliceRank (by simp) (polyToTensor 3 P)).trans hsr_le⟩

private lemma three_le_card_of_three_lt_ringChar {F : Type*} [Field F] [Fintype F]
    (hchar : 3 < ringChar F) : 3 ≤ Fintype.card F := by
  have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  have : Fact (Nat.Prime (ringChar F)) := ⟨hp⟩
  have hinj : Function.Injective (ZMod.castHom (dvd_refl (ringChar F)) F) :=
    RingHom.injective _
  have hcard : ringChar F ≤ Fintype.card F := by
    simpa [ZMod.card] using Fintype.card_le_of_injective _ hinj
  omega

private lemma polyToTensor_homogeneousComponent {σ R : Type*} [Fintype σ] [CommSemiring R]
    (d : ℕ) (P : MvPolynomial σ R) :
    polyToTensor d (homogeneousComponent d P) = polyToTensor d P := by
  ext x
  simp only [polyToTensor_apply, coeff_homogeneousComponent]
  have hdeg : (tupleDeg x).degree = d := by
    simp [tupleDeg_def, map_sum, Finsupp.degree_single]
  simp [hdeg]

/-- **Degree-`3` Schmidt strength bound in characteristic `> 3`**:
when `3 < ringChar F`, `ψ ≠ 1`, `P.totalDegree ≤ 3`, and `0 < δ ≤ ‖polyBias ψ P‖`,
`schmidtRank 3 (homogeneousComponent 3 P) ≤ bogolyubovChangRankBoundThree (Fintype.card F) δ`. -/
theorem schmidtRank_three_le_of_bias {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hchar : 3 < ringChar F) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ 3)
    {δ : ℝ} (hδ : 0 < δ) (hbias : δ ≤ ‖polyBias ψ P‖) :
    schmidtRank 3 (homogeneousComponent 3 P) ≤
      bogolyubovChangRankBoundThree (Fintype.card F) δ := by
  have hq : 3 ≤ Fintype.card F := three_le_card_of_three_lt_ringChar hchar
  have hkz : schmidtRank 3 (homogeneousComponent 3 P) ≤
      partitionRank (polyToTensor 3 (homogeneousComponent 3 P)) :=
    schmidtRank_le_partitionRank_polyToTensor (d := 3) (by omega) (Or.inr hchar)
      (homogeneousComponent_isHomogeneous 3 P)
  rw [polyToTensor_homogeneousComponent] at hkz
  exact hkz.trans (partitionRank_polyToTensor_three_le_of_bias hq hψ hP hδ hbias).2

/-- **Degree-`3` Green–Tao polynomial rank bound in characteristic `> 3`**:
when `3 < ringChar F`, `ψ ≠ 1`, `P.totalDegree ≤ 3`, and `0 < δ ≤ ‖polyBias ψ P‖`,
`MvPolynomial.polyRank 2 P ≤ bogolyubovChangRankBoundThree (Fintype.card F) δ + 1`. -/
theorem polyRank_two_le_of_bias {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hchar : 3 < ringChar F) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ 3)
    {δ : ℝ} (hδ : 0 < δ) (hbias : δ ≤ ‖polyBias ψ P‖) :
    MvPolynomial.polyRank 2 P ≤ bogolyubovChangRankBoundThree (Fintype.card F) δ + 1 := by
  have h1 : MvPolynomial.polyRank 2 P ≤ schmidtRank 3 (homogeneousComponent 3 P) + 1 :=
    polyRank_le_schmidtRank_homogeneousComponent_add_one (d := 3) (by omega) hP
  exact h1.trans (Nat.add_le_add_right (schmidtRank_three_le_of_bias hchar hψ hP hδ hbias) 1)

end DegreeThree

/-! ### 3. General Classical-Degree `d < char F` Bias-to-Strength and Regularization -/

section GeneralDegree

/-- **General classical-degree analytic-rank-to-Schmidt-strength theorem**:
for `2 ≤ d < ringChar F`, nontrivial `ψ ≠ 1`, `P.totalDegree ≤ d`, and `polyBias ψ P ≠ 0`,
`schmidtRank d (homogeneousComponent d P)` is at most
`janzerMilicevicBound hd F (2 ^ d * polyAnalyticRank ψ P)`. -/
theorem schmidtRank_le_of_polyAnalyticRank {n d : ℕ} (hd : 2 ≤ d) {F : Type*}
    [Field F] [Fintype F] (hchar : d < ringChar F)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {P : MvPolynomial (Fin n) F}
    (hP : P.totalDegree ≤ d) (hbias : polyBias ψ P ≠ 0) :
    (schmidtRank d (homogeneousComponent d P) : ℝ) ≤
      TensorRank.janzerMilicevicBound hd F ((2 ^ d : ℝ) * polyAnalyticRank ψ P) := by
  have hkz : (schmidtRank d (homogeneousComponent d P) : ℝ) ≤
      (partitionRank (polyToTensor d (homogeneousComponent d P)) : ℝ) := by
    exact_mod_cast schmidtRank_le_partitionRank_polyToTensor hd (Or.inr hchar)
      (homogeneousComponent_isHomogeneous d P)
  rw [polyToTensor_homogeneousComponent] at hkz
  have hjm : (partitionRank (polyToTensor d P) : ℝ) ≤
      TensorRank.janzerMilicevicBound hd F (TensorRank.piAnalyticRank (polyToTensor d P)) :=
    TensorRank.partitionRank_le_janzerMilicevicBound hd F (polyToTensor d P)
  have har : TensorRank.piAnalyticRank (polyToTensor d P) ≤
      (2 ^ d : ℝ) * polyAnalyticRank ψ P :=
    piAnalyticRank_polyToTensor_le hd hψ hP hbias
  exact hkz.trans (hjm.trans (TensorRank.janzerMilicevicBound_mono hd F har))

/-- **General classical-degree bias-to-Schmidt-strength theorem**:
for `2 ≤ d < ringChar F`, `ψ ≠ 1`, `P.totalDegree ≤ d`, and `0 < δ ≤ ‖polyBias ψ P‖`,
`schmidtRank d (homogeneousComponent d P) ≤ janzerMilicevicBound hd F (2 ^ d * (-log_q δ))`. -/
theorem schmidtRank_le_of_polyBias {n d : ℕ} (hd : 2 ≤ d) {F : Type*}
    [Field F] [Fintype F] (hchar : d < ringChar F)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {P : MvPolynomial (Fin n) F}
    (hP : P.totalDegree ≤ d) {δ : ℝ} (hδ : 0 < δ) (hbias : δ ≤ ‖polyBias ψ P‖) :
    (schmidtRank d (homogeneousComponent d P) : ℝ) ≤
      TensorRank.janzerMilicevicBound hd F ((2 ^ d : ℝ) * (-Real.logb (Fintype.card F) δ)) := by
  have hne : polyBias ψ P ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hbias
    linarith
  have har : polyAnalyticRank ψ P ≤ -Real.logb (Fintype.card F) δ :=
    polyAnalyticRank_le_of_le_norm_polyBias ψ hδ hbias
  have hmul : (2 ^ d : ℝ) * polyAnalyticRank ψ P ≤
      (2 ^ d : ℝ) * (-Real.logb (Fintype.card F) δ) :=
    mul_le_mul_of_nonneg_left har (by positivity)
  exact (schmidtRank_le_of_polyAnalyticRank hd hchar hψ hP hne).trans
    (TensorRank.janzerMilicevicBound_mono hd F hmul)

/-- **General classical-degree Green–Tao polynomial rank bound**:
for `2 ≤ d < ringChar F`, `ψ ≠ 1`, `P.totalDegree ≤ d`, and `0 < δ ≤ ‖polyBias ψ P‖`,
`MvPolynomial.polyRank (d - 1) P ≤ janzerMilicevicBound hd F (2 ^ d * (-log_q δ)) + 1`. -/
theorem polyRank_le_of_polyBias {n d : ℕ} (hd : 2 ≤ d) {F : Type*}
    [Field F] [Fintype F] (hchar : d < ringChar F)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {P : MvPolynomial (Fin n) F}
    (hP : P.totalDegree ≤ d) {δ : ℝ} (hδ : 0 < δ) (hbias : δ ≤ ‖polyBias ψ P‖) :
    (MvPolynomial.polyRank (d - 1) P : ℝ) ≤
      TensorRank.janzerMilicevicBound hd F
        ((2 ^ d : ℝ) * (-Real.logb (Fintype.card F) δ)) + 1 := by
  have h1 : (MvPolynomial.polyRank (d - 1) P : ℝ) ≤
      (schmidtRank d (homogeneousComponent d P) : ℝ) + 1 := by
    exact_mod_cast polyRank_le_schmidtRank_homogeneousComponent_add_one hd hP
  linarith [schmidtRank_le_of_polyBias hd hchar hψ hP hδ hbias]

/-- `HighBiasSchmidtHyp ψ d` holds unconditionally whenever `d < ringChar F` or `d ≤ 2`
(all finite fields, including characteristic `2` at degree `≤ 2`). -/
theorem highBiasSchmidtHyp_of_lt_ringChar_or_le_two {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (hchar : d < ringChar F ∨ d ≤ 2) :
    HighBiasSchmidtHyp ψ d := by
  intro e he hed γ hγ
  rcases hchar with hlt | hle2
  · refine ⟨⌊TensorRank.janzerMilicevicBound he F
        ((2 ^ e : ℝ) * (-Real.logb (Fintype.card F) γ))⌋₊, ?_⟩
    intro n S hS hbias
    exact Nat.le_floor (schmidtRank_le_of_polyBias he (lt_of_le_of_lt hed hlt) hψ hS hγ hbias)
  · have he2 : e = 2 := by omega
    subst he2
    refine ⟨⌊2 * (-Real.logb (Fintype.card F) γ)⌋₊ + 1, ?_⟩
    intro n S hS hbias
    exact schmidtRank_homogeneousComponent_two_le_of_bias hψ hS hγ hbias

/-- **Unconditional Schmidt-bias equidistribution regularization**: for any finite field `F`,
nontrivial additive character `ψ ≠ 1`, `d ≥ 1` with `d < ringChar F ∨ d ≤ 2`, `m : ℕ`, rank
threshold `r₀ : ℕ`, and residual failure `η > 0`, every `m`-tuple of degree-`≤ d` polynomials
factors over an `r₀`-Schmidt-regular tuple `Q` of uniformly bounded size `M ≤ B'` whose fiber
distribution `tupleFiberProb Q v` is within `η` of uniform `|F| ^ (-M)`. -/
theorem exists_schmidtBiasReg_tuple {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (hd : 1 ≤ d)
    (hchar : d < ringChar F ∨ d ≤ 2) (m r₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ B' : ℕ, ∀ (n : ℕ) (P : Fin m → MvPolynomial (Fin n) F),
      (∀ i, (P i).totalDegree ≤ d) →
      ∃ (M : ℕ) (Q : Fin M → MvPolynomial (Fin n) F),
        M ≤ B' ∧ IsSchmidtRegularTuple (fun _ ↦ r₀) Q ∧ (∀ j, (Q j).totalDegree ≤ d) ∧
        (∀ i, ∃ G : MvPolynomial (Fin M) F,
          P i = MvPolynomial.aeval Q G ∧
          ∀ α ∈ G.support, ∑ j : Fin M, α j * (Q j).totalDegree ≤ (P i).totalDegree) ∧
        ∀ v : Fin M → F,
          |tupleFiberProb Q v - ((Fintype.card F : ℝ) ^ M)⁻¹| ≤ η :=
  exists_equidist_regular_tuple_of_biasRank hψ hd
    (highBiasSchmidtHyp_of_lt_ringChar_or_le_two hψ hchar) m r₀ hη

end GeneralDegree

/-! ### 4. Concrete Non-Vacuity Examples on `ZMod 3` -/

section Examples

private instance instFactPrimeThreeBogolyubovBiasRank : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Concrete non-vacuity example on `ZMod 3` exercising
`exists_submodule_subset_add_sub_add_of_dense` on `A = {fun _ ↦ 0, fun _ ↦ 1} ⊆ Fin 1 → ZMod 3`
and `schmidtRank_homogeneousComponent_two_le_of_bias` on `X 0 * X 1` in
`MvPolynomial (Fin 2) (ZMod 3)`. -/
example :
    (let A : Finset (Fin 1 → ZMod 3) := {fun _ ↦ 0, fun _ ↦ 1}
     let α : ℝ := (#A : ℝ) / (Fintype.card (Fin 1 → ZMod 3) : ℝ)
     ∃ V : Submodule (ZMod 3) (Fin 1 → ZMod 3),
       (V : Set (Fin 1 → ZMod 3)) ⊆
           (((A + A) - (A + A) : Finset (Fin 1 → ZMod 3)) : Set (Fin 1 → ZMod 3)) ∧
         1 - Module.finrank (ZMod 3) V ≤ ⌊4 * α⁻¹ * Real.log (α⁻¹)⌋₊) ∧
    (let P : MvPolynomial (Fin 2) (ZMod 3) := X 0 * X 1
     schmidtRank 2 (homogeneousComponent 2 P) ≤ ⌊2 * (-Real.logb 3 (1 / 3))⌋₊ + 1) := by
  refine ⟨?_, ?_⟩
  · let A : Finset (Fin 1 → ZMod 3) := {fun _ ↦ 0, fun _ ↦ 1}
    exact exists_submodule_subset_add_sub_add_of_dense A (by simp [A])
  · let P : MvPolynomial (Fin 2) (ZMod 3) := X 0 * X 1
    let ψ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar (N := 3)
    have hψ : ψ ≠ 1 := fun h ↦ AddChar.FiniteField.stdAddChar_ne_one (ZMod 3) <| by
      ext x; rw [AddChar.FiniteField.stdAddChar_zmod_apply]
      exact congrArg (fun χ : AddChar (ZMod 3) ℂ ↦ χ x) h
    have hdeg : P.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans_eq
      (by simp [MvPolynomial.totalDegree_X])
    have hbias_val : polyBias ψ P = (3 : ℂ)⁻¹ := by
      rw [polyBias_def, Finset.expect_eq_sum_div_card]
      let e : (ZMod 3 × ZMod 3) ≃ (Fin 2 → ZMod 3) :=
        { toFun := fun p ↦ ![p.1, p.2], invFun := fun x ↦ (x 0, x 1)
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun x ↦ by funext i; fin_cases i <;> rfl }
      rw [show (∑ x : Fin 2 → ZMod 3, ψ (eval x P)) = ∑ p : ZMod 3 × ZMod 3, ψ (p.1 * p.2) from
        (Fintype.sum_equiv e _ _ fun p ↦ by simp [e, P]).symm, Fintype.sum_prod_type]
      simp only [sum_addChar_mul_eq_ite hψ, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      norm_num
    have hbias : (1 / 3 : ℝ) ≤ ‖polyBias ψ P‖ := by rw [hbias_val]; norm_num
    simpa [ZMod.card] using
      schmidtRank_homogeneousComponent_two_le_of_bias hψ hdeg (by norm_num) hbias

end Examples

end PaperLib.Combinatorics.PolynomialRank
