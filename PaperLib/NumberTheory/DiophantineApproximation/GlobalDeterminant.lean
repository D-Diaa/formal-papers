module

public import PaperLib.NumberTheory.DiophantineApproximation.HilbertBezout
public import PaperLib.NumberTheory.DiophantineApproximation.LinearProjection
public import PaperLib.NumberTheory.DiophantineApproximation.SalbergerCovering

/-!
# Global Determinant Induction for Brunebarbe--Maculan Point Counting

This module assembles the effective Bézout decomposition
(`MvPolynomial.exists_minimalPrimes_bezout_decomp`), bounded-height linear projection
(`MvPolynomial.exists_bounded_linear_projection`), and Salberger determinant covering
(`NumberField.hypersurface_determinant_covering`) into the inductive proof of
`NumberField.brunebarbeMaculan_pointCounting_aux`.

## Main declarations

- `NumberField.absMulHeight_linearProj_le`, `NumberField.brunebarbeMaculan_pointCounting_aux`.
-/

public section

open scoped LinearAlgebra.Projectivization NumberField

attribute [local instance] MvPolynomial.gradedAlgebra

namespace NumberField

section LinearProjHeightAndAux

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private lemma gd_infinitePlace_natCast_le (w : InfinitePlace K) (k : ℕ) :
    w (k : K) ≤ (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    calc w ((k : K) + 1)
      _ ≤ w (k : K) + w 1 := w.1.add_le _ _
      _ ≤ (k : ℝ) + 1 := by rw [map_one]; linarith

private lemma gd_finitePlace_natCast_le_one (v : FinitePlace K) (k : ℕ) :
    v (k : K) ≤ 1 := by
  have hk : ((k : 𝓞 K) : K) = (k : K) := by simp
  rw [← hk]
  exact FinitePlace.apply_le_one v (k : 𝓞 K)

/-- Height transport under a bounded nonnegative-integer linear projection:
if `A i j ≤ B_A`, then `H([A x]) ≤ max 1 (M * B_A) * H([x])`. -/
theorem absMulHeight_linearProj_le {M m B_A : ℕ} (A : Fin m → Fin M → ℕ)
    (hA : ∀ i j, A i j ≤ B_A) {x : Fin M → K} (hx : x ≠ 0)
    (hy : (fun i ↦ MvPolynomial.eval x (MvPolynomial.natLinearForm (K := K) (A i))) ≠ 0) :
    (Projectivization.mk K
        (fun i ↦ MvPolynomial.eval x (MvPolynomial.natLinearForm (K := K) (A i)))
        hy).absMulHeight ≤
      max 1 ((M * B_A : ℕ) : ℝ) * (Projectivization.mk K x hx).absMulHeight := by
  let y : Fin m → K :=
    fun i ↦ MvPolynomial.eval x (MvPolynomial.natLinearForm (K := K) (A i))
  let C_A : ℝ := max 1 ((M * B_A : ℕ) : ℝ)
  have hCA1 : 1 ≤ C_A := le_max_left _ _
  have hCA_pos : 0 < C_A := zero_lt_one.trans_le hCA1
  have hCA_ge : ((M * B_A : ℕ) : ℝ) ≤ C_A := le_max_right _ _
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hinf : (∏ w : InfinitePlace K, (⨆ i : Fin m, w (y i)) ^ w.mult) ≤
      C_A ^ d * ∏ w : InfinitePlace K, (⨆ r : Fin M, w (x r)) ^ w.mult := by
    have hpt : ∀ w : InfinitePlace K,
        (⨆ i : Fin m, w (y i)) ≤ C_A * (⨆ r : Fin M, w (x r)) := fun w ↦ by
      refine Real.iSup_le (fun i ↦ ?_)
        (mul_nonneg hCA_pos.le (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _))
      have hyi : y i = ∑ j : Fin M, ((A i j : ℕ) : K) * x j :=
        MvPolynomial.eval_natLinearForm (K := K) (A i) x
      rw [hyi]
      calc w (∑ j : Fin M, ((A i j : ℕ) : K) * x j)
        _ ≤ ∑ j : Fin M, w (((A i j : ℕ) : K) * x j) := infinitePlace_sum_le w Finset.univ _
        _ ≤ ∑ _j : Fin M, (B_A : ℝ) * (⨆ r : Fin M, w (x r)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [map_mul]
            exact mul_le_mul
              (le_trans (gd_infinitePlace_natCast_le w (A i j)) (Nat.cast_le.mpr (hA i j)))
              (le_ciSup_of_le (Finite.bddAbove_range _) j le_rfl)
              (AbsoluteValue.nonneg w.1 _) (Nat.cast_nonneg B_A)
        _ = ((M * B_A : ℕ) : ℝ) * (⨆ r : Fin M, w (x r)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring
        _ ≤ C_A * (⨆ r : Fin M, w (x r)) :=
            mul_le_mul_of_nonneg_right hCA_ge
              (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _)
    calc ∏ w : InfinitePlace K, (⨆ i : Fin m, w (y i)) ^ w.mult
      _ ≤ ∏ w : InfinitePlace K, (C_A * (⨆ r : Fin M, w (x r))) ^ w.mult :=
          Finset.prod_le_prod₀
            (fun w _ ↦ pow_nonneg (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _) _)
            fun w _ ↦ pow_le_pow_left₀
              (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _) (hpt w) _
      _ = (∏ w : InfinitePlace K, C_A ^ w.mult) *
            ∏ w : InfinitePlace K, (⨆ r : Fin M, w (x r)) ^ w.mult := by
          simp_rw [mul_pow, Finset.prod_mul_distrib]
      _ = C_A ^ d * ∏ w : InfinitePlace K, (⨆ r : Fin M, w (x r)) ^ w.mult := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hfin : (∏ᶠ v : FinitePlace K, ⨆ i : Fin m, v (y i)) ≤
      ∏ᶠ v : FinitePlace K, ⨆ r : Fin M, v (x r) := by
    refine finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport_iSup hy)
      (fun v ↦ Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg v.1 _)
      (FinitePlace.hasFiniteMulSupport_iSup hx) fun v ↦ ?_
    refine Real.iSup_le (fun i ↦ ?_) (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg v.1 _)
    have hyi : y i = ∑ j : Fin M, ((A i j : ℕ) : K) * x j :=
      MvPolynomial.eval_natLinearForm (K := K) (A i) x
    rw [hyi]
    refine finitePlace_sum_le v Finset.univ _
      (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg v.1 _) fun j _ ↦ ?_
    rw [map_mul]
    calc v ((A i j : ℕ) : K) * v (x j)
      _ ≤ 1 * (⨆ r : Fin M, v (x r)) :=
          mul_le_mul (gd_finitePlace_natCast_le_one v (A i j))
            (le_ciSup_of_le (Finite.bddAbove_range _) j le_rfl)
            (AbsoluteValue.nonneg v.1 _) zero_le_one
      _ = ⨆ r : Fin M, v (x r) := one_mul _
  have hmul : Height.mulHeight y ≤ C_A ^ d * Height.mulHeight x := by
    rw [NumberField.mulHeight_eq hy, NumberField.mulHeight_eq hx]
    calc (∏ w : InfinitePlace K, (⨆ i, w (y i)) ^ w.mult) *
          ∏ᶠ v : FinitePlace K, ⨆ i, v (y i)
      _ ≤ (C_A ^ d * ∏ w : InfinitePlace K, (⨆ r, w (x r)) ^ w.mult) *
            ∏ᶠ v : FinitePlace K, ⨆ r, v (x r) :=
          mul_le_mul hinf hfin
            (finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg v.1 _)
            (mul_nonneg (pow_nonneg hCA_pos.le _)
              (Finset.prod_nonneg fun w _ ↦
                pow_nonneg (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _) _))
      _ = C_A ^ d * ((∏ w : InfinitePlace K, (⨆ r, w (x r)) ^ w.mult) *
            ∏ᶠ v : FinitePlace K, ⨆ r, v (x r)) := by ring
  have hrpow := Real.rpow_le_rpow (Height.mulHeight_pos y).le hmul
    (inv_nonneg.mpr (Nat.cast_nonneg d))
  rw [Real.mul_rpow (pow_nonneg hCA_pos.le d) (Height.mulHeight_pos x).le,
    Real.pow_rpow_inv_natCast hCA_pos.le hd_pos.ne'] at hrpow
  simpa only [Projectivization.absMulHeight_def, Projectivization.mulHeight_mk, y, C_A, d]
    using hrpow

omit [NumberField K] in
/-- If a polynomial in `K[Y_0, ..., Y_{n+1}]` is monic of degree `1` in `Y_0`, then its partial
derivative with respect to `Y_0` is identically `1`. -/
private lemma pderiv_zero_eq_one_of_monic_deg_one {n : ℕ}
    {f : MvPolynomial (Fin (n + 2)) K}
    (hf_monic : (MvPolynomial.finSuccEquiv K (n + 1) f).Monic)
    (hf_deg : (MvPolynomial.finSuccEquiv K (n + 1) f).natDegree = 1) :
    MvPolynomial.pderiv (0 : Fin (n + 2)) f = 1 := by
  let e := MvPolynomial.finSuccEquiv K (n + 1)
  apply e.injective
  rw [MvPolynomial.finSuccEquiv_pderiv_zero, map_one]
  let P : Polynomial (MvPolynomial (Fin (n + 1)) K) := e f
  have hP : P = Polynomial.X + Polynomial.C (P.coeff 0) := by
    apply AddMonoidAlgebra.ext; apply DFunLike.ext; intro k
    rcases k with _ | _ | k
    · simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
      change P.coeff 1 = Polynomial.X.coeff 1
      rw [Polynomial.coeff_X_one, show P.coeff 1 = P.leadingCoeff by
        rw [Polynomial.leadingCoeff, hf_deg], hf_monic.leadingCoeff]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_succ, add_zero]
      have hne : (1 : ℕ) ≠ k + 2 := by omega
      simp only [hne, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hf_deg]; omega)
  change P.derivative = 1
  rw [hP, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero]

omit [NumberField K] in
private lemma isHomogeneous_pderiv_zero {m δ : ℕ} {f : MvPolynomial (Fin (m + 1)) K}
    (hfh : f.IsHomogeneous δ) (hδ : 1 ≤ δ) :
    (MvPolynomial.pderiv (0 : Fin (m + 1)) f).IsHomogeneous (δ - 1) := by
  intro s hs
  have hmem : f.coeff (s + Finsupp.single 0 1) ≠ 0 := fun h0 ↦ by
    apply hs; rw [MvPolynomial.coeff_pderiv, h0, zero_mul]
  have hw := hfh hmem
  rw [Finsupp.weight_apply] at hw ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw ⊢
  rw [Finsupp.sum_fintype _ (fun _ a ↦ a) (fun _ ↦ rfl)] at hw ⊢
  simp_rw [Finsupp.add_apply] at hw
  rw [Finset.sum_add_distrib] at hw
  have h1 : (∑ j : Fin (m + 1), Finsupp.single (0 : Fin (m + 1)) 1 j) = 1 := by
    simp [Finsupp.single_apply]
  rw [h1] at hw
  omega

private lemma ncard_le_sum_of_subset_biUnion {α β : Type*} (F : Finset β)
    (g : β → Set α) (hg : ∀ b ∈ F, (g b).Finite) {S : Set α}
    (hsub : S ⊆ ⋃ b ∈ F, g b) :
    S.ncard ≤ ∑ b ∈ F, (g b).ncard := by
  classical
  induction F using Finset.induction_on generalizing S with
  | empty =>
    have hS0 : S = ∅ := Set.eq_empty_of_subset hsub (by simp)
    simp [hS0]
  | insert a s ha ih =>
    have hga : (g a).Finite := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ b ∈ s, (g b).Finite := fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    have hsub_diff : S \ g a ⊆ ⋃ b ∈ s, g b := by
      intro x ⟨hxS, hxa⟩
      have hx := hsub hxS
      simp only [Set.mem_iUnion, Finset.mem_insert] at hx ⊢
      rcases hx with ⟨b, rfl | hbs, hxb⟩
      · exact False.elim (hxa hxb)
      · exact ⟨b, hbs, hxb⟩
    have hfin_union : (⋃ b ∈ s, g b).Finite :=
      s.finite_toSet.biUnion fun b hb ↦ hgs b hb
    have hfin_diff : (S \ g a).Finite := hfin_union.subset hsub_diff
    have hsub_cov : S ⊆ g a ∪ (S \ g a) := fun x hx ↦
      by_cases (fun h : x ∈ g a ↦ Or.inl h) (fun h ↦ Or.inr ⟨hx, h⟩)
    rw [Finset.sum_insert ha]
    calc S.ncard
      _ ≤ (g a ∪ (S \ g a)).ncard := Set.ncard_le_ncard hsub_cov (hga.union hfin_diff)
      _ ≤ (g a).ncard + (S \ g a).ncard := Set.ncard_union_le _ _
      _ ≤ (g a).ncard + ∑ b ∈ s, (g b).ncard := add_le_add le_rfl (ih hgs hsub_diff)

end LinearProjHeightAndAux

section MainInduction

private lemma brunebarbeMaculan_step_main
    {K : Type*} [Field K] [NumberField K] {M n e D_all ρ₀ deg : ℕ}
    {I I_E : Ideal (MvPolynomial (Fin M) K)}
    {ε C_IH C_cov_max B₀_deg C_deg B : ℝ} {D_deg : ℕ}
    (hε : 0 < ε) (hρ₀ : 1 ≤ ρ₀)
    (hIHom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIRel : ∃ i : Fin M, MvPolynomial.X i ∉ I)
    (hIDimDeg : MvPolynomial.HasHilbertDimDeg I (n + 1) deg)
    (hdeg_le : deg ≤ e) (hIE_not_le : ¬ I_E ≤ I)
    (he_le_Dall : e ≤ D_all) (hD_le : D_deg ≤ D_all)
    (hCIH_pos : 0 < C_IH) (hCcov_pos : 0 < C_cov_max) (hC_deg_le : C_deg ≤ C_cov_max)
    (hB_gt : Real.exp ((Module.finrank ℚ K : ℝ) * ε) < B)
    (hB_ge_B0 : B₀_deg ≤ max 1 ((M * e ^ 2 : ℕ) : ℝ) * B)
    (hSlope : ∀ P : Ideal (MvPolynomial (Fin M) K),
      P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K) → P.IsPrime →
      (∃ i : Fin M, MvPolynomial.X i ∉ P) → I ≤ P → ¬ I_E ≤ P →
      MvPolynomial.HasAsymptoticDegreeAtLeast P (ρ₀ : ℝ))
    (hcov : ∀ (f : MvPolynomial (Fin (n + 3)) K),
      f.IsHomogeneous deg →
      (MvPolynomial.finSuccEquiv K (n + 2) f).Monic →
      (MvPolynomial.finSuccEquiv K (n + 2) f).natDegree = deg →
      ∀ (B' : ℝ), B₀_deg ≤ B' →
        ∃ Gset : Finset (MvPolynomial (Fin (n + 3)) K),
          (∀ G ∈ Gset, ∃ dG : ℕ, 1 ≤ dG ∧ dG ≤ D_deg ∧ G.IsHomogeneous dG ∧
            G ∉ Ideal.span {f}) ∧
          (Gset.card : ℝ) ≤ C_deg * B' ^ ((1 + ε) * (Module.finrank ℚ K : ℝ) *
            (((n + 1 : ℕ) : ℝ) + 1) / (deg : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) ∧
          ∀ (x : Fin (n + 3) → K) (hx : x ≠ 0),
            MvPolynomial.eval x f = 0 →
            (Projectivization.mk K x hx).absMulHeight ≤ B' →
            MvPolynomial.eval x (MvPolynomial.pderiv 0 f) ≠ 0 →
            ∃ G ∈ Gset, MvPolynomial.eval x G = 0)
    (hIH : ∀ (P : Ideal (MvPolynomial (Fin M) K)) (degP : ℕ),
      P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K) → P.IsPrime →
      (∃ i : Fin M, MvPolynomial.X i ∉ P) →
      MvPolynomial.HasHilbertDimDeg P n degP → degP ≤ e * D_all →
      (∀ Q : Ideal (MvPolynomial (Fin M) K),
        Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K) → Q.IsPrime →
        (∃ i : Fin M, MvPolynomial.X i ∉ Q) → P ≤ Q → ¬ I_E ≤ Q →
        MvPolynomial.HasAsymptoticDegreeAtLeast Q (ρ₀ : ℝ)) →
      ({p ∈ Projectivization.idealZeroLocus P \ Projectivization.idealZeroLocus I_E |
          p.absMulHeight ≤ B}.ncard : ℝ) ≤
        C_IH * B ^ ((1 + ε) * ((Module.finrank ℚ K : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2) /
          (ρ₀ : ℝ))) :
    ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
        p.absMulHeight ≤ B}.ncard : ℝ) ≤
      ((C_cov_max + 1) * (max 1 ((M * e ^ 2 : ℕ) : ℝ)) ^
          ((1 + ε) * (Module.finrank ℚ K : ℝ) * ((n : ℝ) + 2)) *
        ((e * D_all : ℕ) : ℝ) * C_IH) *
        B ^ ((1 + ε) * ((Module.finrank ℚ K : ℝ) * ((n + 1 : ℕ) : ℝ) *
          (((n + 1 : ℕ) : ℝ) + 3) / 2) / (ρ₀ : ℝ)) := by
  classical
  let d : ℕ := Module.finrank ℚ K
  let e' : ℕ := e * D_all
  let α_proj : ℝ := max 1 ((M * e ^ 2 : ℕ) : ℝ)
  have hα1 : 1 ≤ α_proj := le_max_left _ _
  have hB1 : 1 < B := lt_of_le_of_lt (Real.one_le_exp (by positivity)) hB_gt
  have hB_pos : 0 < B := zero_lt_one.trans hB1
  let γ : ℝ :=
    (1 + ε) * ((d : ℝ) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 3) / 2) / (ρ₀ : ℝ)
  have hdeg1 : 1 ≤ deg := hIDimDeg.one_le_deg
  -- Extract ρ₀ ≤ deg^(1/(n+1)) from HasAsymptoticDegreeAtLeast I ρ₀
  have hAsymp := hSlope I hIHom hIPrime hIRel le_rfl hIE_not_le
  have hρ_pow_le : (ρ₀ : ℝ) ^ (n + 1) ≤ (deg : ℝ) :=
    (hIDimDeg.hasAsymptoticDegreeAtLeast_iff (ρ₀ : ℝ)).mp hAsymp
  have hρ_pos : (0 : ℝ) < (ρ₀ : ℝ) := Nat.cast_pos.mpr hρ₀
  have hρ_le_rpow : (ρ₀ : ℝ) ≤ (deg : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hρ_pos.le (n + 1)) hρ_pow_le
      (inv_nonneg.mpr (Nat.cast_nonneg (n + 1)))
    rw [Real.pow_rpow_inv_natCast hρ_pos.le (Nat.succ_ne_zero n)] at h1
    simpa only [one_div] using h1
  -- Apply Theorem B: bounded linear projection to monic hypersurface V(f) ⊆ ℙ^{n+2}
  obtain ⟨A, f, hA_le, hfh, hf_monic, hf_deg, hcomap, hpderiv_not_mem, hbase_free⟩ :=
    MvPolynomial.exists_bounded_linear_projection hIHom hIPrime hIRel hIDimDeg
  have hA_le_e : ∀ i j, A i j ≤ e ^ 2 := fun i j ↦
    le_trans (hA_le i j) (Nat.pow_le_pow_left hdeg_le 2)
  -- Apply Theorem C at B' = α_proj * B
  let B' : ℝ := α_proj * B
  have hB'_ge_B : B ≤ B' := by
    calc B = 1 * B := (one_mul B).symm
      _ ≤ α_proj * B := mul_le_mul_of_nonneg_right hα1 hB_pos.le
  have hB'1 : 1 ≤ B' := le_trans hB1.le hB'_ge_B
  obtain ⟨Gset, hGset_props, hGset_card, hGset_cov⟩ :=
    hcov f hfh hf_monic hf_deg B' hB_ge_B0
  let Gset' : Finset (MvPolynomial (Fin (n + 3)) K) :=
    if 2 ≤ deg then insert (MvPolynomial.pderiv 0 f) Gset else Gset
  have hGset'_props : ∀ G ∈ Gset', ∃ dG : ℕ, 1 ≤ dG ∧ dG ≤ D_all ∧
      G.IsHomogeneous dG ∧ G ∉ Ideal.span {f} := by
    intro G hG
    by_cases h2 : 2 ≤ deg
    · simp only [Gset', h2, ↓reduceIte, Finset.mem_insert] at hG
      rcases hG with rfl | hG'
      · refine ⟨deg - 1, by omega, le_trans (by omega) (le_trans hdeg_le he_le_Dall),
          isHomogeneous_pderiv_zero hfh hdeg1, hpderiv_not_mem⟩
      · obtain ⟨dG, hd1, hd2, hd3, hd4⟩ := hGset_props G hG'
        exact ⟨dG, hd1, le_trans hd2 hD_le, hd3, hd4⟩
    · simp only [Gset', h2, ↓reduceIte] at hG
      obtain ⟨dG, hd1, hd2, hd3, hd4⟩ := hGset_props G hG
      exact ⟨dG, hd1, le_trans hd2 hD_le, hd3, hd4⟩
  have hGset'_card : (Gset'.card : ℝ) ≤
      (C_cov_max + 1) * B' ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2) / (ρ₀ : ℝ)) := by
    have hexp_le : (1 + ε) * (d : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) /
        (deg : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
        (1 + ε) * (d : ℝ) * ((n : ℝ) + 2) / (ρ₀ : ℝ) := by
      have hnum : (1 + ε) * (d : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) =
          (1 + ε) * (d : ℝ) * ((n : ℝ) + 2) := by push_cast; ring
      rw [hnum]
      exact div_le_div_of_nonneg_left (by positivity) hρ_pos hρ_le_rpow
    have h1B' : (1 : ℝ) ≤ B' ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2) / (ρ₀ : ℝ)) :=
      Real.one_le_rpow hB'1 (by positivity)
    have hcard_le : (Gset'.card : ℝ) ≤ (Gset.card : ℝ) + 1 := by
      by_cases h2 : 2 ≤ deg
      · simp only [Gset', h2, ↓reduceIte]
        exact_mod_cast Finset.card_insert_le _ _
      · simp only [Gset', h2, ↓reduceIte]; linarith
    calc (Gset'.card : ℝ)
      _ ≤ (Gset.card : ℝ) + 1 := hcard_le
      _ ≤ C_deg * B' ^ ((1 + ε) * (d : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) /
            (deg : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) + 1 := by linarith
      _ ≤ C_cov_max * B' ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2) / (ρ₀ : ℝ)) +
            1 * B' ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2) / (ρ₀ : ℝ)) := by
          refine add_le_add ?_ (by linarith)
          exact mul_le_mul hC_deg_le
            (Real.rpow_le_rpow_of_exponent_le hB'1 hexp_le)
            (Real.rpow_nonneg (zero_lt_one.trans_le hB'1).le _) hCcov_pos.le
      _ = (C_cov_max + 1) * B' ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2) / (ρ₀ : ℝ)) := by ring
  let S_all : Set (ℙ K (Fin M → K)) :=
    {p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
        p.absMulHeight ≤ B}
  let S_G : MvPolynomial (Fin (n + 3)) K → Set (ℙ K (Fin M → K)) := fun G ↦
    {p ∈ S_all | MvPolynomial.eval p.rep (MvPolynomial.linearProjAlgHom (K := K) A G) = 0}
  have hS_all_cov : S_all ⊆ ⋃ G ∈ Gset', S_G G := by
    intro p hp
    rcases hp with ⟨⟨hpI, hpNotE⟩, hpB⟩
    have hp_eval : ∀ g ∈ I, MvPolynomial.eval p.rep g = 0 :=
      (Projectivization.mem_idealZeroLocus_iff_eval_rep hIHom p).mp hpI
    let y : Fin (n + 3) → K :=
      fun i ↦ MvPolynomial.eval p.rep (MvPolynomial.natLinearForm (K := K) (A i))
    have hy_ne : y ≠ 0 := by
      obtain ⟨i, hi⟩ := hbase_free p.rep p.rep_ne_zero hp_eval
      intro h0; exact hi (congrFun h0 i)
    have hy_eval : ∀ G : MvPolynomial (Fin (n + 3)) K,
        MvPolynomial.eval y G =
          MvPolynomial.eval p.rep (MvPolynomial.linearProjAlgHom (K := K) A G) := fun G ↦ by
      rw [MvPolynomial.eval_linearProjAlgHom]
      have hy_eq : y = fun i ↦ ∑ j : Fin M, ((A i j : ℕ) : K) * p.rep j :=
        funext fun i ↦ MvPolynomial.eval_natLinearForm (K := K) (A i) p.rep
      rw [hy_eq]
    have hy_f : MvPolynomial.eval y f = 0 := by
      rw [hy_eval]
      have hf_in_I : MvPolynomial.linearProjAlgHom (K := K) A f ∈ I := by
        have hmem : f ∈ I.comap (MvPolynomial.linearProjAlgHom (K := K) A).toRingHom := by
          rw [hcomap]; exact Ideal.subset_span (Set.mem_singleton f)
        exact hmem
      exact hp_eval _ hf_in_I
    have hy_ht : (Projectivization.mk K y hy_ne).absMulHeight ≤ B' := by
      have hle := absMulHeight_linearProj_le A hA_le_e p.rep_ne_zero hy_ne
      rw [p.mk_rep] at hle
      exact le_trans hle (mul_le_mul_of_nonneg_left hpB (zero_lt_one.trans_le hα1).le)
    simp only [Set.mem_iUnion, S_G]
    by_cases hsm : MvPolynomial.eval y (MvPolynomial.pderiv 0 f) ≠ 0
    · obtain ⟨G, hG_mem, hG_eval⟩ := hGset_cov y hy_ne hy_f hy_ht hsm
      have hG'_mem : G ∈ Gset' := by
        by_cases h2 : 2 ≤ deg
        · simp only [Gset', h2, ↓reduceIte, Finset.mem_insert]; exact Or.inr hG_mem
        · simp only [Gset', h2, ↓reduceIte]; exact hG_mem
      exact ⟨G, hG'_mem, ⟨⟨hpI, hpNotE⟩, hpB⟩, by rw [← hy_eval]; exact hG_eval⟩
    · push Not at hsm
      have h2 : 2 ≤ deg := by
        by_contra hlt2
        have hdeg_eq1 : deg = 1 := by omega
        have hp1 := pderiv_zero_eq_one_of_monic_deg_one hf_monic (by rw [hf_deg, hdeg_eq1])
        rw [hp1, map_one] at hsm
        exact one_ne_zero hsm
      have hG'_mem : MvPolynomial.pderiv 0 f ∈ Gset' := by
        simp only [Gset', h2, ↓reduceIte, Finset.mem_insert, true_or]
      exact ⟨MvPolynomial.pderiv 0 f, hG'_mem, ⟨⟨hpI, hpNotE⟩, hpB⟩,
        by rw [← hy_eval]; exact hsm⟩
  -- Bound each S_G using Theorem BD (Bezout decomposition) + IH
  have hS_G_bound : ∀ G ∈ Gset', (S_G G).Finite ∧
      ((S_G G).ncard : ℝ) ≤ (e' : ℝ) * C_IH *
        B ^ ((1 + ε) * ((d : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2) / (ρ₀ : ℝ)) := by
    intro G hG
    have hSG_fin : (S_G G).Finite :=
      (Projectivization.finite_absMulHeight_le B).subset fun _ hp ↦ hp.1.2
    refine ⟨hSG_fin, ?_⟩
    obtain ⟨dG, _, hdG_le, hG_hom, hG_not_span⟩ := hGset'_props G hG
    let H : MvPolynomial (Fin M) K := MvPolynomial.linearProjAlgHom (K := K) A G
    have hH_hom : H.IsHomogeneous dG := MvPolynomial.isHomogeneous_linearProjAlgHom A hG_hom
    have hH_not_I : H ∉ I := by
      intro hmem
      apply hG_not_span
      rw [← hcomap]
      exact hmem
    obtain ⟨Pset, degOf, _, _, hP_props, hdeg_sum, hP_cov⟩ :=
      MvPolynomial.exists_minimalPrimes_bezout_decomp hIHom hIPrime hIRel hIDimDeg
        (Nat.succ_pos n) hH_hom hH_not_I
    let S_P : Ideal (MvPolynomial (Fin M) K) → Set (ℙ K (Fin M → K)) := fun P ↦
      {p ∈ Projectivization.idealZeroLocus P \ Projectivization.idealZeroLocus I_E |
          p.absMulHeight ≤ B}
    have hSG_sub : S_G G ⊆ ⋃ P ∈ Pset, S_P P := by
      intro p ⟨⟨⟨hpI, hpNotE⟩, hpB⟩, hpH⟩
      obtain ⟨P, hP_mem, hpP⟩ := hP_cov p hpI hpH
      exact Set.mem_biUnion hP_mem ⟨⟨hpP, hpNotE⟩, hpB⟩
    have hSP_fin : ∀ P ∈ Pset, (S_P P).Finite := fun P _ ↦
      (Projectivization.finite_absMulHeight_le B).subset fun _ hp ↦ hp.2
    have hnc_sum := ncard_le_sum_of_subset_biUnion Pset S_P hSP_fin hSG_sub
    have hsum_le : ∑ P ∈ Pset, degOf P ≤ e' :=
      le_trans hdeg_sum (Nat.mul_le_mul hdeg_le hdG_le)
    have hPcard_le : Pset.card ≤ e' := by
      calc Pset.card = ∑ _P ∈ Pset, 1 := by simp
        _ ≤ ∑ P ∈ Pset, degOf P :=
            Finset.sum_le_sum fun P hP ↦ (hP_props P hP).2.2.2.2.2.one_le_deg
        _ ≤ e' := hsum_le
    have hSP_bound : ∀ P ∈ Pset, ((S_P P).ncard : ℝ) ≤
        C_IH * B ^ ((1 + ε) * ((d : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2) / (ρ₀ : ℝ)) := by
      intro P hP
      obtain ⟨hPHom, hPPrime, hPRel, hIP, _, hPDimDeg⟩ := hP_props P hP
      have hdegP_le : degOf P ≤ e' :=
        le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hP) hsum_le
      have hPSlope : ∀ Q : Ideal (MvPolynomial (Fin M) K),
          Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K) → Q.IsPrime →
          (∃ i : Fin M, MvPolynomial.X i ∉ Q) → P ≤ Q → ¬ I_E ≤ Q →
          MvPolynomial.HasAsymptoticDegreeAtLeast Q (ρ₀ : ℝ) :=
        fun Q hQ1 hQ2 hQ3 hPQ hQ4 ↦ hSlope Q hQ1 hQ2 hQ3 (le_trans hIP hPQ) hQ4
      exact hIH P (degOf P) hPHom hPPrime hPRel hPDimDeg hdegP_le hPSlope
    calc ((S_G G).ncard : ℝ)
      _ ≤ ((∑ P ∈ Pset, (S_P P).ncard : ℕ) : ℝ) := by exact_mod_cast hnc_sum
      _ = ∑ P ∈ Pset, ((S_P P).ncard : ℝ) := by push_cast; rfl
      _ ≤ ∑ _P ∈ Pset,
            C_IH * B ^ ((1 + ε) * ((d : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2) / (ρ₀ : ℝ)) :=
          Finset.sum_le_sum hSP_bound
      _ = (Pset.card : ℝ) * (C_IH *
            B ^ ((1 + ε) * ((d : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2) / (ρ₀ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (e' : ℝ) * C_IH *
            B ^ ((1 + ε) * ((d : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2) / (ρ₀ : ℝ)) := by
          rw [mul_assoc (e' : ℝ)]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hPcard_le)
            (mul_nonneg hCIH_pos.le (Real.rpow_nonneg hB_pos.le _))
  -- Assemble global sum over G ∈ Gset'
  have hnc_all := ncard_le_sum_of_subset_biUnion Gset' S_G
    (fun G hG ↦ (hS_G_bound G hG).1) hS_all_cov
  have hexp_sum :
      (1 + ε) * (d : ℝ) * ((n : ℝ) + 2) / (ρ₀ : ℝ) +
        (1 + ε) * ((d : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2) / (ρ₀ : ℝ) = γ := by
    dsimp only [γ]; push_cast; ring
  have hα_exp_le :
      α_proj ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2) / (ρ₀ : ℝ)) ≤
        α_proj ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2)) := by
    refine Real.rpow_le_rpow_of_exponent_le hα1 ?_
    exact div_le_self (by positivity) (by exact_mod_cast hρ₀)
  calc (S_all.ncard : ℝ)
    _ ≤ ((∑ G ∈ Gset', (S_G G).ncard : ℕ) : ℝ) := by exact_mod_cast hnc_all
    _ = ∑ G ∈ Gset', ((S_G G).ncard : ℝ) := by push_cast; rfl
    _ ≤ ∑ _G ∈ Gset', (e' : ℝ) * C_IH *
          B ^ ((1 + ε) * ((d : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2) / (ρ₀ : ℝ)) :=
        Finset.sum_le_sum fun G hG ↦ (hS_G_bound G hG).2
    _ = (Gset'.card : ℝ) * ((e' : ℝ) * C_IH *
          B ^ ((1 + ε) * ((d : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2) / (ρ₀ : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((C_cov_max + 1) * B' ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2) / (ρ₀ : ℝ))) *
          ((e' : ℝ) * C_IH *
            B ^ ((1 + ε) * ((d : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2) / (ρ₀ : ℝ))) :=
        mul_le_mul_of_nonneg_right hGset'_card
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg e') hCIH_pos.le)
            (Real.rpow_nonneg hB_pos.le _))
    _ = ((C_cov_max + 1) * α_proj ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2) / (ρ₀ : ℝ)) *
          (e' : ℝ) * C_IH) *
          (B ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2) / (ρ₀ : ℝ)) *
            B ^ ((1 + ε) * ((d : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2) / (ρ₀ : ℝ))) := by
        dsimp only [B']
        rw [Real.mul_rpow (zero_lt_one.trans_le hα1).le hB_pos.le]
        ring
    _ = ((C_cov_max + 1) * α_proj ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2) / (ρ₀ : ℝ)) *
          (e' : ℝ) * C_IH) * B ^ γ := by
        rw [← Real.rpow_add hB_pos, hexp_sum]
    _ ≤ ((C_cov_max + 1) * α_proj ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2)) *
          (e' : ℝ) * C_IH) * B ^ γ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hB_pos.le _)
        refine mul_le_mul_of_nonneg_right ?_ hCIH_pos.le
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg e')
        exact mul_le_mul_of_nonneg_left hα_exp_le (by linarith)

/-- Main inductive Brunebarbe--Maculan point-counting theorem (taking the zero-dimensional base case
explicitly to avoid circular imports with `DeterminantPointCounting`). -/
theorem brunebarbeMaculan_pointCounting_aux
    {K : Type*} [Field K] [NumberField K] {M : ℕ}
    (hdim0 : ∀ (I I_E : Ideal (MvPolynomial (Fin M) K)) (deg : ℕ),
      I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K) →
      I.IsPrime → MvPolynomial.HasHilbertDimDeg I 0 deg → ∀ B : ℝ,
      ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
          p.absMulHeight ≤ B}.ncard : ℝ) ≤ 1)
    (n : ℕ) :
    ∀ {e : ℕ} (_he : 1 ≤ e) {I_E : Ideal (MvPolynomial (Fin M) K)}
      (_hIE : I_E.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
      {ε : ℝ} (_hε : 0 < ε),
      ∃ C : ℝ, 0 < C ∧
        ∀ (ρ₀ : ℕ), 1 ≤ ρ₀ →
          ∀ (I : Ideal (MvPolynomial (Fin M) K)) (deg : ℕ),
            I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K) →
            I.IsPrime →
            (∃ i : Fin M, MvPolynomial.X i ∉ I) →
            MvPolynomial.HasHilbertDimDeg I n deg →
            deg ≤ e →
            (∀ P : Ideal (MvPolynomial (Fin M) K),
              P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K) → P.IsPrime →
              (∃ i : Fin M, MvPolynomial.X i ∉ P) → I ≤ P → ¬ I_E ≤ P →
              MvPolynomial.HasAsymptoticDegreeAtLeast P (ρ₀ : ℝ)) →
            ∀ B : ℝ, Real.exp ((Module.finrank ℚ K : ℝ) * ε) < B →
              ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
                  p.absMulHeight ≤ B}.ncard : ℝ) ≤
                C * B ^ ((1 + ε) * ((Module.finrank ℚ K : ℝ) * (n : ℝ) *
                  ((n : ℝ) + 3) / 2) / (ρ₀ : ℝ)) := by
  classical
  let d : ℕ := Module.finrank ℚ K
  induction n with
  | zero =>
    intro e _ I_E _ ε _
    refine ⟨1, one_pos, fun ρ₀ _ I deg hIHom hIPrime _ hIDimDeg _ _ B _ ↦ ?_⟩
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.rpow_zero, mul_one]
    exact hdim0 I I_E deg hIHom hIPrime hIDimDeg B
  | succ n ih =>
    intro e he I_E hIE ε hε
    let covExists (δ : ℕ) (hδ : 1 ≤ δ) :=
      hypersurface_determinant_covering (K := K) (n := n + 1) (δ := δ) (Nat.succ_pos n) hδ hε
    let D_of : ℕ → ℕ := fun δ ↦ if hδ : 1 ≤ δ then (covExists δ hδ).choose else 1
    let B₀_of : ℕ → ℝ := fun δ ↦
      if hδ : 1 ≤ δ then (covExists δ hδ).choose_spec.choose else 2
    let C_of : ℕ → ℝ := fun δ ↦
      if hδ : 1 ≤ δ then (covExists δ hδ).choose_spec.choose_spec.choose else 1
    have hcov_spec : ∀ δ (hδ : 1 ≤ δ),
        δ ≤ D_of δ ∧ 1 < B₀_of δ ∧ 0 < C_of δ ∧
        ∀ (f : MvPolynomial (Fin (n + 3)) K),
          f.IsHomogeneous δ →
          (MvPolynomial.finSuccEquiv K (n + 2) f).Monic →
          (MvPolynomial.finSuccEquiv K (n + 2) f).natDegree = δ →
          ∀ (B' : ℝ), B₀_of δ ≤ B' →
            ∃ Gset : Finset (MvPolynomial (Fin (n + 3)) K),
              (∀ G ∈ Gset, ∃ dG : ℕ, 1 ≤ dG ∧ dG ≤ D_of δ ∧ G.IsHomogeneous dG ∧
                G ∉ Ideal.span {f}) ∧
              (Gset.card : ℝ) ≤ C_of δ * B' ^ ((1 + ε) * (d : ℝ) *
                (((n + 1 : ℕ) : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) ∧
              ∀ (x : Fin (n + 3) → K) (hx : x ≠ 0),
                MvPolynomial.eval x f = 0 →
                (Projectivization.mk K x hx).absMulHeight ≤ B' →
                MvPolynomial.eval x (MvPolynomial.pderiv 0 f) ≠ 0 →
                ∃ G ∈ Gset, MvPolynomial.eval x G = 0 := fun δ hδ ↦ by
      simpa only [D_of, B₀_of, C_of, hδ, ↓reduceDIte] using
        (covExists δ hδ).choose_spec.choose_spec.choose_spec
    let D_all : ℕ := max e ((Finset.Icc 1 e).sup D_of)
    have he_le_Dall : e ≤ D_all := le_max_left _ _
    have hDof_le : ∀ δ ∈ Finset.Icc 1 e, D_of δ ≤ D_all := fun δ hδ ↦
      le_trans (Finset.le_sup hδ) (le_max_right _ _)
    let e' : ℕ := e * D_all
    have he' : 1 ≤ e' := Nat.mul_pos he (le_trans he he_le_Dall)
    obtain ⟨C_IH, hCIH_pos, hIH⟩ := ih he' hIE hε
    let B₀_max : ℝ := 1 + ∑ δ ∈ Finset.Icc 1 e, B₀_of δ
    let C_cov_max : ℝ := 1 + ∑ δ ∈ Finset.Icc 1 e, C_of δ
    have hB0_le : ∀ δ ∈ Finset.Icc 1 e, B₀_of δ ≤ B₀_max := fun δ hδ ↦ by
      have hpos : ∀ t ∈ Finset.Icc 1 e, 0 ≤ B₀_of t := fun t ht ↦
        (zero_lt_one.trans (hcov_spec t (Finset.mem_Icc.mp ht).1).2.1).le
      have hsingle := Finset.single_le_sum hpos hδ
      dsimp only [B₀_max]; linarith
    have hCcov_le : ∀ δ ∈ Finset.Icc 1 e, C_of δ ≤ C_cov_max := fun δ hδ ↦ by
      have hpos : ∀ t ∈ Finset.Icc 1 e, 0 ≤ C_of t := fun t ht ↦
        (hcov_spec t (Finset.mem_Icc.mp ht).1).2.2.1.le
      have hsingle := Finset.single_le_sum hpos hδ
      dsimp only [C_cov_max]; linarith
    have hCcov_pos : 0 < C_cov_max := by
      have hsum_nn : 0 ≤ ∑ δ ∈ Finset.Icc 1 e, C_of δ :=
        Finset.sum_nonneg fun t ht ↦ (hcov_spec t (Finset.mem_Icc.mp ht).1).2.2.1.le
      dsimp only [C_cov_max]; linarith
    let α_proj : ℝ := max 1 ((M * e ^ 2 : ℕ) : ℝ)
    have hα1 : 1 ≤ α_proj := le_max_left _ _
    let B_thresh : ℝ := max B₀_max (Real.exp ((d : ℝ) * ε))
    have hfin_small : {p : ℙ K (Fin M → K) | p.absMulHeight ≤ B_thresh}.Finite :=
      Projectivization.finite_absMulHeight_le B_thresh
    let C_main : ℝ :=
      (C_cov_max + 1) * α_proj ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 2)) * (e' : ℝ) * C_IH
    let C : ℝ := max ((hfin_small.toFinset.card : ℝ) + 1) C_main
    have hC_pos : 0 < C :=
      lt_of_lt_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
        (le_max_left ((hfin_small.toFinset.card : ℝ) + 1) C_main)
    refine ⟨C, hC_pos,
      fun ρ₀ hρ₀ I deg hIHom hIPrime hIRel hIDimDeg hdeg_le hSlope B hB_gt ↦ ?_⟩
    have hB1 : 1 < B := lt_of_le_of_lt (Real.one_le_exp (by positivity)) hB_gt
    have hB_pos : 0 < B := zero_lt_one.trans hB1
    let γ : ℝ :=
      (1 + ε) * ((d : ℝ) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 3) / 2) / (ρ₀ : ℝ)
    have hγ_nn : 0 ≤ γ := by positivity
    by_cases hB_small : B ≤ B_thresh
    · have hsub : {p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
          p.absMulHeight ≤ B} ⊆ {p : ℙ K (Fin M → K) | p.absMulHeight ≤ B_thresh} :=
        fun _ hp ↦ le_trans hp.2 hB_small
      have hnc : ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
          p.absMulHeight ≤ B}.ncard : ℝ) ≤ (hfin_small.toFinset.card : ℝ) := by
        have hnat := Set.ncard_le_ncard hsub hfin_small
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        exact_mod_cast hnat
      have h1B : (1 : ℝ) ≤ B ^ γ := Real.one_le_rpow hB1.le hγ_nn
      have hcard_le : (hfin_small.toFinset.card : ℝ) ≤ C :=
        le_trans (by linarith) (le_max_left ((hfin_small.toFinset.card : ℝ) + 1) C_main)
      calc ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
              p.absMulHeight ≤ B}.ncard : ℝ)
        _ ≤ C * 1 := by linarith
        _ ≤ C * B ^ γ := mul_le_mul_of_nonneg_left h1B hC_pos.le
    · push Not at hB_small
      by_cases hIE_le : I_E ≤ I
      · have hempty :
            {p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
              p.absMulHeight ≤ B} = ∅ := by
          ext p
          simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hpI, hpNotE⟩, _⟩
          exact hpNotE (Projectivization.idealZeroLocus_anti hIE_le hpI)
        rw [hempty, Set.ncard_empty, Nat.cast_zero]
        exact mul_nonneg hC_pos.le (Real.rpow_nonneg hB_pos.le _)
      · have hdeg1 : 1 ≤ deg := hIDimDeg.one_le_deg
        have hdeg_mem : deg ∈ Finset.Icc 1 e := Finset.mem_Icc.mpr ⟨hdeg1, hdeg_le⟩
        have hB_ge_B0 : B₀_of deg ≤ α_proj * B := by
          have hB_ge_B0' : B₀_of deg ≤ B :=
            le_trans (hB0_le deg hdeg_mem) (le_trans (le_max_left _ _) hB_small.le)
          calc B₀_of deg ≤ B := hB_ge_B0'
            _ = 1 * B := (one_mul B).symm
            _ ≤ α_proj * B := mul_le_mul_of_nonneg_right hα1 hB_pos.le
        have hmain := brunebarbeMaculan_step_main hε hρ₀ hIHom hIPrime hIRel hIDimDeg
          hdeg_le hIE_le he_le_Dall (hDof_le deg hdeg_mem) hCIH_pos hCcov_pos
          (hCcov_le deg hdeg_mem) hB_gt hB_ge_B0 hSlope (hcov_spec deg hdeg1).2.2.2
          (fun P degP h1 h2 h3 h4 h5 h6 ↦ hIH ρ₀ hρ₀ P degP h1 h2 h3 h4 h5 h6 B hB_gt)
        exact le_trans hmain
          (mul_le_mul_of_nonneg_right (le_max_right _ C_main) (Real.rpow_nonneg hB_pos.le _))

end MainInduction

end NumberField
