module

public import PaperLib.Probability.RandomMatrix.HaarConjugateMoments

import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Uniform Expectation and Variance Bounds for Haar-Conjugate Matrix Moments

This module establishes the uniform large-dimension Weingarten approximation and variance decay
bounds for the empirical moments of Haar-conjugated positive semidefinite matrices
`A^{1/2} U D Uᴴ A^{1/2}` relative to the geodesic triple sum of free multiplicative convolution.

## Main definitions

* `PaperLib.ProbabilityTheory.altTraceGeodesicApprox`: continuous polynomial surrogate for
  `geodesicTripleSum γ μ_A μ_D` written directly via `permTrace`.

## Main results

* `PaperLib.ProbabilityTheory.geodesicTripleSum_permCongr`: conjugation invariance of
  `geodesicTripleSum` under equivalences.
* `PaperLib.ProbabilityTheory.altTraceGeodesicApprox_eq_geodesicTripleSum` and
  `PaperLib.ProbabilityTheory.continuous_altTraceGeodesicApprox`: spectral identification and
  continuity of `altTraceGeodesicApprox`.
* `PaperLib.ProbabilityTheory.exists_uniform_altTrace_geodesic_bound`,
  `PaperLib.ProbabilityTheory.exists_uniform_haar_conj_moment_expectation_bound`, and
  `PaperLib.ProbabilityTheory.exists_uniform_haar_conj_moment_variance_bound`: uniform `o(1)`
  large-dimension expectation and variance bounds over all uniformly bounded positive semidefinite
  matrices.

## References

* D. Voiculescu, *A strengthened asymptotic freeness result for random matrices with applications to
  free entropy*, Invent. Math. 132 (1998), 189–227.
* B. Collins, *Moments and cumulants of polynomial random variables on unitary groups, the
  Itzykson–Zuber integral, and free probability*, Int. Math. Res. Not. 2003 (2003), no. 17,
  953–982.
* B. Collins and P. Śniady, *Integration with respect to the Haar measure on unitary, orthogonal
  and symplectic group*, Comm. Math. Phys. 264 (2006), no. 3, 773–795.
* J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Inst. Monogr. 35,
  Springer (2017), Chapter 4.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
open PaperLib.Equiv.Perm (ReflectionLE ReflectionOrder ofReflectionOrder ofReflectionOrder_bot
  toReflectionOrder)

namespace PaperLib.ProbabilityTheory

private lemma cayleyLength_permCongr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (σ : Equiv.Perm α) :
    PaperLib.Perm.cayleyLength (e.permCongr σ) = PaperLib.Perm.cayleyLength σ := by
  rw [PaperLib.Perm.cayleyLength_def, PaperLib.Perm.cayleyLength_def, Fintype.card_congr e,
    Equiv.orbitCount_permCongr]

private lemma permCongr_mul_permCongr {α β : Type*} (e : α ≃ β) (σ τ : Equiv.Perm α) :
    e.permCongr σ * e.permCongr τ = e.permCongr (σ * τ) := by
  ext y; simp [Equiv.permCongr_apply]

private lemma permCongr_one {α β : Type*} (e : α ≃ β) :
    e.permCongr (1 : Equiv.Perm α) = 1 := by
  ext y; simp [Equiv.permCongr_apply]

private lemma permCongr_inv {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) :
    (e.permCongr σ)⁻¹ = e.permCongr σ⁻¹ :=
  inv_eq_of_mul_eq_one_left (by rw [permCongr_mul_permCongr, inv_mul_cancel, permCongr_one])

private def reflectionOrderCongr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    ReflectionOrder α ≃o ReflectionOrder β where
  toFun σ := toReflectionOrder (e.permCongr (ofReflectionOrder σ))
  invFun τ := toReflectionOrder (e.symm.permCongr (ofReflectionOrder τ))
  left_inv σ := ofReflectionOrder.injective <| by ext x; simp
  right_inv τ := ofReflectionOrder.injective <| by ext y; simp
  map_rel_iff' {σ₁ σ₂} := by
    change ReflectionLE (e.permCongr (ofReflectionOrder σ₁))
        (e.permCongr (ofReflectionOrder σ₂)) ↔
      ReflectionLE (ofReflectionOrder σ₁) (ofReflectionOrder σ₂)
    have hinv : (e.permCongr (ofReflectionOrder σ₁))⁻¹ *
          e.permCongr (ofReflectionOrder σ₂) =
        e.permCongr ((ofReflectionOrder σ₁)⁻¹ * ofReflectionOrder σ₂) := by
      rw [permCongr_inv, permCongr_mul_permCongr]
    rw [PaperLib.Perm.reflectionLE_iff_cayleyLength, PaperLib.Perm.reflectionLE_iff_cayleyLength,
      hinv, cayleyLength_permCongr, cayleyLength_permCongr, cayleyLength_permCongr]

private lemma mu_reflectionOrder_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    [LocallyFiniteOrder (ReflectionOrder α)]
    [LocallyFiniteOrder (ReflectionOrder β)]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder β)
        (toReflectionOrder (e.permCongr σ)) =
      IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder α)
        (toReflectionOrder σ) := by
  let iso := reflectionOrderCongr e
  have hbot : iso (⊥ : ReflectionOrder α) = ⊥ :=
    ofReflectionOrder.injective <| by
      change e.permCongr (ofReflectionOrder (⊥ : ReflectionOrder α)) =
        ofReflectionOrder (⊥ : ReflectionOrder β)
      rw [ofReflectionOrder_bot, ofReflectionOrder_bot, permCongr_one]
  have htop : iso (toReflectionOrder σ) =
      toReflectionOrder (e.permCongr σ) := rfl
  rw [← hbot, ← htop]
  exact OrderIso.mu_map (𝕜 := ℂ) iso ⊥ (toReflectionOrder σ)

/-- Conjugating a permutation along an equivalence preserves `geodesicTripleSum`. -/
theorem geodesicTripleSum_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (γ : Equiv.Perm α)
    [LocallyFiniteOrder (ReflectionOrder α)]
    [LocallyFiniteOrder (ReflectionOrder β)] (μ ν : Measure ℝ) :
    geodesicTripleSum (e.permCongr γ) μ ν = geodesicTripleSum γ μ ν := by
  rw [geodesicTripleSum_def, geodesicTripleSum_def]
  let ep : Equiv.Perm α ≃ Equiv.Perm β := Equiv.permCongr e
  refine (Fintype.sum_equiv ep
    (fun π₁ ↦ ∑ π₂ : Equiv.Perm α, ∑ π₃ : Equiv.Perm α,
      if π₁ * π₂ * π₃ = γ ∧
          PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
            PaperLib.Perm.cayleyLength π₃ = PaperLib.Perm.cayleyLength γ then
        ((permProdMoment μ π₁ : ℝ) : ℂ) *
          IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder α)
            (toReflectionOrder π₂) *
          ((permProdMoment ν π₃ : ℝ) : ℂ)
      else 0)
    (fun π₁' ↦ ∑ π₂' : Equiv.Perm β, ∑ π₃' : Equiv.Perm β,
      if π₁' * π₂' * π₃' = e.permCongr γ ∧
          PaperLib.Perm.cayleyLength π₁' + PaperLib.Perm.cayleyLength π₂' +
            PaperLib.Perm.cayleyLength π₃' = PaperLib.Perm.cayleyLength (e.permCongr γ) then
        ((permProdMoment μ π₁' : ℝ) : ℂ) *
          IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder β)
            (toReflectionOrder π₂') *
          ((permProdMoment ν π₃' : ℝ) : ℂ)
      else 0)
    fun π₁ ↦ ?_).symm
  refine Fintype.sum_equiv ep
    (fun π₂ ↦ ∑ π₃ : Equiv.Perm α,
      if π₁ * π₂ * π₃ = γ ∧
          PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
            PaperLib.Perm.cayleyLength π₃ = PaperLib.Perm.cayleyLength γ then
        ((permProdMoment μ π₁ : ℝ) : ℂ) *
          IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder α)
            (toReflectionOrder π₂) *
          ((permProdMoment ν π₃ : ℝ) : ℂ)
      else 0)
    (fun π₂' ↦ ∑ π₃' : Equiv.Perm β,
      if ep π₁ * π₂' * π₃' = e.permCongr γ ∧
          PaperLib.Perm.cayleyLength (ep π₁) + PaperLib.Perm.cayleyLength π₂' +
            PaperLib.Perm.cayleyLength π₃' = PaperLib.Perm.cayleyLength (e.permCongr γ) then
        ((permProdMoment μ (ep π₁) : ℝ) : ℂ) *
          IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder β)
            (toReflectionOrder π₂') *
          ((permProdMoment ν π₃' : ℝ) : ℂ)
      else 0)
    fun π₂ ↦ ?_
  refine Fintype.sum_equiv ep
    (fun π₃ ↦
      if π₁ * π₂ * π₃ = γ ∧
          PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
            PaperLib.Perm.cayleyLength π₃ = PaperLib.Perm.cayleyLength γ then
        ((permProdMoment μ π₁ : ℝ) : ℂ) *
          IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder α)
            (toReflectionOrder π₂) *
          ((permProdMoment ν π₃ : ℝ) : ℂ)
      else 0)
    (fun π₃' ↦
      if ep π₁ * ep π₂ * π₃' = e.permCongr γ ∧
          PaperLib.Perm.cayleyLength (ep π₁) + PaperLib.Perm.cayleyLength (ep π₂) +
            PaperLib.Perm.cayleyLength π₃' = PaperLib.Perm.cayleyLength (e.permCongr γ) then
        ((permProdMoment μ (ep π₁) : ℝ) : ℂ) *
          IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder β)
            (toReflectionOrder (ep π₂)) *
          ((permProdMoment ν π₃' : ℝ) : ℂ)
      else 0)
    fun π₃ ↦ ?_
  have hmul : π₁ * π₂ * π₃ = γ ↔ ep π₁ * ep π₂ * ep π₃ = e.permCongr γ := by
    change π₁ * π₂ * π₃ = γ ↔ e.permCongr π₁ * e.permCongr π₂ * e.permCongr π₃ = e.permCongr γ
    rw [permCongr_mul_permCongr, permCongr_mul_permCongr]
    exact (Equiv.permCongr e).injective.eq_iff.symm
  change (if π₁ * π₂ * π₃ = γ ∧ _ then _ else 0) =
    if ep π₁ * ep π₂ * ep π₃ = e.permCongr γ ∧ _ then _ else 0
  simp only [ep, hmul, cayleyLength_permCongr, permProdMoment_permCongr,
    mu_reflectionOrder_permCongr]

private lemma im_mu_eq_zero {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    (x y : P) : (IncidenceAlgebra.mu ℂ x y).im = 0 := by
  induction hn : (Finset.Icc x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy, Complex.neg_im, Complex.im_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hz' := Finset.mem_Ico.mp hz
    have hlt := Finset.card_lt_card
      (Finset.Icc_ssubset_Icc_right (hz'.1.trans hz'.2.le) le_rfl hz'.2)
    exact ih _ (hn ▸ hlt) z rfl

private lemma im_geodesicTripleSum_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (γ : Equiv.Perm α) [LocallyFiniteOrder (ReflectionOrder α)] (μ ν : Measure ℝ) :
    (geodesicTripleSum γ μ ν).im = 0 := by
  rw [geodesicTripleSum_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun π₁ _ ↦ ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun π₂ _ ↦ ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun π₃ _ ↦ ?_
  split_ifs
  · have him : (IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder α)
        (toReflectionOrder π₂)).im = 0 := im_mu_eq_zero _ _
    simp [Complex.mul_im, him]
  · simp

/-- Algebraic polynomial surrogate for `geodesicTripleSum γ μ_A μ_D` written directly via
`permTrace`, avoiding `spectralMeasure` measurability in random-matrix integrals. -/
def altTraceGeodesicApprox {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (γ : Equiv.Perm α) [LocallyFiniteOrder (ReflectionOrder α)]
    (A D : Matrix ι ι ℂ) : ℂ :=
  ∑ π₁ : Equiv.Perm α, ∑ π₂ : Equiv.Perm α, ∑ π₃ : Equiv.Perm α,
    if π₁ * π₂ * π₃ = γ ∧
        PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
          PaperLib.Perm.cayleyLength π₃ = PaperLib.Perm.cayleyLength γ then
      ((Fintype.card ι : ℂ)⁻¹ ^ TauCeti.orbitCount π₁ * permTrace A π₁) *
        IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder α)
          (toReflectionOrder π₂) *
        ((Fintype.card ι : ℂ)⁻¹ ^ TauCeti.orbitCount π₃ * permTrace D π₃)
    else 0

/-- For Hermitian matrices `A, D` on a nonempty index type, `altTraceGeodesicApprox γ A D` equals
`geodesicTripleSum γ (A.spectralMeasure hA) (D.spectralMeasure hD)`. -/
theorem altTraceGeodesicApprox_eq_geodesicTripleSum {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : Equiv.Perm α)
    [LocallyFiniteOrder (ReflectionOrder α)] {A D : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    altTraceGeodesicApprox γ A D =
      geodesicTripleSum γ (A.spectralMeasure hA : Measure ℝ)
        (D.spectralMeasure hD : Measure ℝ) := by
  rw [altTraceGeodesicApprox, geodesicTripleSum_def]
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine Fintype.sum_congr _ _ fun π₁ ↦ Fintype.sum_congr _ _ fun π₂ ↦
    Fintype.sum_congr _ _ fun π₃ ↦ ?_
  have hcancel : ∀ (k : ℕ) (x : ℂ),
      (Fintype.card ι : ℂ)⁻¹ ^ k * ((Fintype.card ι : ℂ) ^ k * x) = x := fun k x ↦ by
    rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hcard), one_mul]
  split_ifs
  · rw [permTrace_eq_pow_mul_permProdMoment hA π₁, permTrace_eq_pow_mul_permProdMoment hD π₃,
      hcancel, hcancel]
  · rfl

/-- Continuity of `A ↦ permTrace A σ` on `Matrix ι ι ℂ`. -/
@[fun_prop]
theorem continuous_permTrace {α ι : Type*} [Fintype α] [Fintype ι] (σ : Equiv.Perm α) :
    Continuous fun A : Matrix ι ι ℂ ↦ permTrace A σ := by
  classical
  simp_rw [permTrace_def]
  refine continuous_finsetSum Finset.univ fun f _ ↦
    continuous_finsetProd Finset.univ fun r _ ↦ ?_
  exact Continuous.matrix_elem continuous_id (f r) (f (σ r))

/-- Continuity of `A ↦ altTraceGeodesicApprox γ A D` on `Matrix ι ι ℂ`. -/
@[fun_prop]
theorem continuous_altTraceGeodesicApprox {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (γ : Equiv.Perm α) [LocallyFiniteOrder (ReflectionOrder α)] (D : Matrix ι ι ℂ) :
    Continuous fun A : Matrix ι ι ℂ ↦ altTraceGeodesicApprox γ A D := by
  unfold altTraceGeodesicApprox
  refine continuous_finsetSum Finset.univ fun π₁ _ ↦
    continuous_finsetSum Finset.univ fun π₂ _ ↦
    continuous_finsetSum Finset.univ fun π₃ _ ↦ ?_
  split_ifs
  · exact ((continuous_const.mul (continuous_permTrace π₁)).mul continuous_const).mul
      continuous_const
  · exact continuous_const

private lemma abs_permProdMoment_spectralMeasure_le {n m : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) {R : ℝ} (hR : 0 ≤ R)
    (hnM : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ R) (σ : Equiv.Perm (Fin m)) :
    |permProdMoment (M.spectralMeasure hM.isHermitian : Measure ℝ) σ| ≤ R ^ m := by
  have hcomp := spectralMeasure_compl_Icc_eq_zero_of_posSemidef hM hR hnM
  simpa only [Fintype.card_fin] using abs_permProdMoment_le hR (ae_iff.mpr hcomp) σ

/-- **Uniform Weingarten–geodesic approximation bound**: for any `m : ℕ` and
`γ : Equiv.Perm (Fin m)`, the normalized Haar expectation
`n^{-κ(γ)} ∫ altTrace A (U D Uᴴ) γ dU` approaches `geodesicTripleSum γ μ_A μ_D` at a uniform
rate `δ(n) * R_A^m * R_D^m` (`δ(n) → 0`) over all `A, D ≥ 0` with `‖A‖ ≤ R_A` and `‖D‖ ≤ R_D`. -/
theorem exists_uniform_altTrace_geodesic_bound (m : ℕ)
    [LocallyFiniteOrder (ReflectionOrder (Fin m))] (γ : Equiv.Perm (Fin m)) :
    ∃ (N : ℕ) (δ : ℕ → ℝ),
      Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, [NeZero n] → N ≤ n →
        ∀ {A D : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef),
        ∀ {R_A R_D : ℝ}, 0 ≤ R_A → 0 ≤ R_D →
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ R_A →
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) D‖ ≤ R_D →
          ‖(n : ℂ)⁻¹ ^ TauCeti.orbitCount γ *
                (∫ U, altTrace A (U.1 * D * U.1ᴴ) γ ∂Matrix.unitaryHaarMeasure (Fin n)) -
              geodesicTripleSum γ (A.spectralMeasure hA.isHermitian : Measure ℝ)
                (D.spectralMeasure hD.isHermitian : Measure ℝ)‖ ≤
            δ n * (R_A ^ m * R_D ^ m) := by
  have hwg := fun π₂ : Equiv.Perm (Fin m) ↦
    PaperLib.Weingarten.exists_norm_weingartenFun_le_mul_pow m π₂
  choose C_wg hC_nn hC_le using hwg
  let δ : ℕ → ℝ := fun n ↦
    ∑ π₁ : Equiv.Perm (Fin m), ∑ π₂ : Equiv.Perm (Fin m), ∑ π₃ : Equiv.Perm (Fin m),
      if π₁ * π₂ * π₃ = γ then
        if PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
            PaperLib.Perm.cayleyLength π₃ = PaperLib.Perm.cayleyLength γ then
          ‖(n : ℂ) ^ (m + PaperLib.Perm.cayleyLength π₂) *
              _root_.Weingarten.weingartenFun (n : ℂ) π₂ -
            IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin m))
              (toReflectionOrder π₂)‖
        else C_wg π₂ * (n : ℝ)⁻¹
      else 0
  refine ⟨max 1 (2 * m.factorial), δ, ?_, ?_⟩
  · have h0 : (0 : ℝ) =
        ∑ _π₁ : Equiv.Perm (Fin m), ∑ _π₂ : Equiv.Perm (Fin m), ∑ _π₃ : Equiv.Perm (Fin m), 0 := by
      simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun π₁ _ ↦
      tendsto_finsetSum Finset.univ fun π₂ _ ↦
      tendsto_finsetSum Finset.univ fun π₃ _ ↦ ?_
    split_ifs
    · have hlim := PaperLib.Weingarten.tendsto_pow_mul_weingartenFun m π₂
      simpa only [sub_self, norm_zero] using
        (hlim.sub (tendsto_const_nhds (x :=
          IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin m))
            (toReflectionOrder π₂)))).norm
    · simpa only [mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (C_wg π₂)
    · exact tendsto_const_nhds
  · intro n _ hn A D hA hD R_A R_D hRA hRD hnA hnD
    have hn_pos : 0 < n := NeZero.pos n
    have hwg_n : 2 * m.factorial ≤ n := le_trans (le_max_right _ _) hn
    have hz_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hnR_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    rw [integral_altTrace_unitaryHaarMeasure, Finset.mul_sum]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [geodesicTripleSum_def, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun π₁ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun π₂ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun π₃ _ ↦ ?_
    by_cases hmul : π₁ * π₂ * π₃ = γ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmul h, ite_eq_left_iff.mpr fun h ↦ absurd hmul h]
      have ha_bd : ‖((permProdMoment (A.spectralMeasure hA.isHermitian : Measure ℝ) π₁ : ℝ) : ℂ)‖ ≤
          R_A ^ m := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_permProdMoment_spectralMeasure_le hA hRA hnA π₁
      have hd_bd : ‖((permProdMoment (D.spectralMeasure hD.isHermitian : Measure ℝ) π₃ : ℝ) : ℂ)‖ ≤
          R_D ^ m := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_permProdMoment_spectralMeasure_le hD hRD hnD π₃
      have hfactor :
          (n : ℂ)⁻¹ ^ TauCeti.orbitCount γ *
              (permTrace A π₁ * _root_.Weingarten.weingartenFun (n : ℂ) π₂ * permTrace D π₃) =
            ((permProdMoment (A.spectralMeasure hA.isHermitian : Measure ℝ) π₁ : ℝ) : ℂ) *
              ((permProdMoment (D.spectralMeasure hD.isHermitian : Measure ℝ) π₃ : ℝ) : ℂ) *
              ((n : ℂ) ^ (-(TauCeti.orbitCount γ : ℤ) + (TauCeti.orbitCount π₁ : ℤ) +
                  (TauCeti.orbitCount π₃ : ℤ)) * _root_.Weingarten.weingartenFun (n : ℂ) π₂) := by
        rw [permTrace_eq_pow_mul_permProdMoment hA.isHermitian π₁,
          permTrace_eq_pow_mul_permProdMoment hD.isHermitian π₃]
        simp only [Fintype.card_fin]
        have hz_inv : (n : ℂ)⁻¹ ^ TauCeti.orbitCount γ =
            (n : ℂ) ^ (-(TauCeti.orbitCount γ : ℤ)) := by
          rw [zpow_neg, zpow_natCast, inv_pow]
        rw [hz_inv, ← zpow_natCast (n : ℂ) (TauCeti.orbitCount π₁),
          ← zpow_natCast (n : ℂ) (TauCeti.orbitCount π₃),
          zpow_add₀ hz_ne, zpow_add₀ hz_ne]
        ring
      have horb_le : ∀ σ : Equiv.Perm (Fin m), TauCeti.orbitCount σ ≤ m := fun σ ↦ by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using σ.orbitCount_le_card
      have hexp_eq :
          -(TauCeti.orbitCount γ : ℤ) + (TauCeti.orbitCount π₁ : ℤ) +
              (TauCeti.orbitCount π₃ : ℤ) =
            (m : ℤ) + (PaperLib.Perm.cayleyLength γ : ℤ) -
              (PaperLib.Perm.cayleyLength π₁ : ℤ) - (PaperLib.Perm.cayleyLength π₃ : ℤ) := by
        have hγ := horb_le γ; have h1 := horb_le π₁; have h3 := horb_le π₃
        rw [PaperLib.Perm.cayleyLength_def γ, PaperLib.Perm.cayleyLength_def π₁,
          PaperLib.Perm.cayleyLength_def π₃, Fintype.card_fin]
        omega
      by_cases hlen : PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
          PaperLib.Perm.cayleyLength π₃ = PaperLib.Perm.cayleyLength γ
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmul, hlen⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd hlen h]
        have hexp_geo :
            -(TauCeti.orbitCount γ : ℤ) + (TauCeti.orbitCount π₁ : ℤ) +
                (TauCeti.orbitCount π₃ : ℤ) =
              ((m + PaperLib.Perm.cayleyLength π₂ : ℕ) : ℤ) := by
          rw [hexp_eq]; omega
        rw [hfactor, hexp_geo, zpow_natCast]
        have hdiff :
            ((permProdMoment (A.spectralMeasure hA.isHermitian : Measure ℝ) π₁ : ℝ) : ℂ) *
                ((permProdMoment (D.spectralMeasure hD.isHermitian : Measure ℝ) π₃ : ℝ) : ℂ) *
                ((n : ℂ) ^ (m + PaperLib.Perm.cayleyLength π₂) *
                  _root_.Weingarten.weingartenFun (n : ℂ) π₂) -
              ((permProdMoment (A.spectralMeasure hA.isHermitian : Measure ℝ) π₁ : ℝ) : ℂ) *
                IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin m))
                  (toReflectionOrder π₂) *
                ((permProdMoment (D.spectralMeasure hD.isHermitian : Measure ℝ) π₃ : ℝ) : ℂ) =
              ((permProdMoment (A.spectralMeasure hA.isHermitian : Measure ℝ) π₁ : ℝ) : ℂ) *
                ((permProdMoment (D.spectralMeasure hD.isHermitian : Measure ℝ) π₃ : ℝ) : ℂ) *
                ((n : ℂ) ^ (m + PaperLib.Perm.cayleyLength π₂) *
                    _root_.Weingarten.weingartenFun (n : ℂ) π₂ -
                  IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin m))
                    (toReflectionOrder π₂)) := by ring
        rw [hdiff, norm_mul, norm_mul, mul_comm _ (R_A ^ m * R_D ^ m)]
        gcongr
      · have hnot : ¬ (π₁ * π₂ * π₃ = γ ∧ PaperLib.Perm.cayleyLength π₁ +
            PaperLib.Perm.cayleyLength π₂ + PaperLib.Perm.cayleyLength π₃ =
            PaperLib.Perm.cayleyLength γ) := fun h ↦ hlen h.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
          ite_eq_right_iff.mpr fun h ↦ absurd h hlen, sub_zero, hfactor,
          norm_mul, norm_mul, norm_mul, norm_zpow, Complex.norm_natCast]
        have htri : PaperLib.Perm.cayleyLength γ ≤ PaperLib.Perm.cayleyLength π₁ +
            PaperLib.Perm.cayleyLength π₂ + PaperLib.Perm.cayleyLength π₃ := by
          rw [← hmul]
          exact (PaperLib.Perm.cayleyLength_mul_le (π₁ * π₂) π₃).trans
            (by gcongr; exact PaperLib.Perm.cayleyLength_mul_le π₁ π₂)
        have hwg_bd := hC_le π₂ n hwg_n
        have hmid :
            (n : ℝ) ^ (-(TauCeti.orbitCount γ : ℤ) + (TauCeti.orbitCount π₁ : ℤ) +
                (TauCeti.orbitCount π₃ : ℤ)) * ‖_root_.Weingarten.weingartenFun (n : ℂ) π₂‖ ≤
              C_wg π₂ * (n : ℝ)⁻¹ := by
          calc (n : ℝ) ^ (-(TauCeti.orbitCount γ : ℤ) + (TauCeti.orbitCount π₁ : ℤ) +
                  (TauCeti.orbitCount π₃ : ℤ)) * ‖_root_.Weingarten.weingartenFun (n : ℂ) π₂‖
              ≤ (n : ℝ) ^ (-(TauCeti.orbitCount γ : ℤ) + (TauCeti.orbitCount π₁ : ℤ) +
                    (TauCeti.orbitCount π₃ : ℤ)) *
                  (C_wg π₂ * (n : ℝ) ^ (-((m + PaperLib.Perm.cayleyLength π₂ : ℕ) : ℤ))) :=
                mul_le_mul_of_nonneg_left hwg_bd (by positivity)
            _ = C_wg π₂ * ((n : ℝ) ^ (-(TauCeti.orbitCount γ : ℤ) + (TauCeti.orbitCount π₁ : ℤ) +
                    (TauCeti.orbitCount π₃ : ℤ)) *
                  (n : ℝ) ^ (-((m + PaperLib.Perm.cayleyLength π₂ : ℕ) : ℤ))) := by ring
            _ = C_wg π₂ * (n : ℝ) ^ ((-(TauCeti.orbitCount γ : ℤ) + (TauCeti.orbitCount π₁ : ℤ) +
                    (TauCeti.orbitCount π₃ : ℤ)) +
                  (-((m + PaperLib.Perm.cayleyLength π₂ : ℕ) : ℤ))) := by
                rw [← zpow_add₀ hnR_pos.ne']
            _ ≤ C_wg π₂ * (n : ℝ) ^ (-1 : ℤ) := by
                refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hnR_ge ?_) (hC_nn π₂)
                rw [hexp_eq]; omega
            _ = C_wg π₂ * (n : ℝ)⁻¹ := by rw [zpow_neg_one]
        rw [mul_comm (C_wg π₂ * (n : ℝ)⁻¹) (R_A ^ m * R_D ^ m)]
        exact mul_le_mul (mul_le_mul ha_bd hd_bd (norm_nonneg _) (pow_nonneg hRA _)) hmid
          (mul_nonneg (by positivity) (norm_nonneg _))
          (mul_nonneg (pow_nonneg hRA _) (pow_nonneg hRD _))
    · have hnot : ¬ (π₁ * π₂ * π₃ = γ ∧ PaperLib.Perm.cayleyLength π₁ +
          PaperLib.Perm.cayleyLength π₂ + PaperLib.Perm.cayleyLength π₃ =
          PaperLib.Perm.cayleyLength γ) := fun h ↦ hmul h.1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmul,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        ite_eq_right_iff.mpr fun h ↦ absurd h hmul, sub_zero, norm_zero, zero_mul]

/-- **Uniform expectation bound for moments of `A^{1/2} U D Uᴴ A^{1/2}`**. -/
theorem exists_uniform_haar_conj_moment_expectation_bound (p : ℕ) (hp : p ≠ 0)
    [LocallyFiniteOrder (ReflectionOrder (Fin p))] :
    ∃ (N : ℕ) (δ : ℕ → ℝ),
      Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, [NeZero n] → N ≤ n →
        ∀ {A D : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef),
        ∀ {R_A R_D : ℝ}, 0 ≤ R_A → 0 ≤ R_D →
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ R_A →
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) D‖ ≤ R_D →
          ‖(n : ℂ)⁻¹ *
                (∫ U, ((CFC.sqrt A * U.1 * D * U.1ᴴ * CFC.sqrt A) ^ p).trace
                  ∂Matrix.unitaryHaarMeasure (Fin n)) -
              geodesicTripleSum (finRotate p) (A.spectralMeasure hA.isHermitian : Measure ℝ)
                (D.spectralMeasure hD.isHermitian : Measure ℝ)‖ ≤
            δ n * (R_A ^ p * R_D ^ p) := by
  obtain ⟨N, δ, hlim, hbd⟩ := exists_uniform_altTrace_geodesic_bound p (finRotate p)
  refine ⟨N, δ, hlim, fun n _ hn A D hA hD R_A R_D hRA hRD hnA hnD ↦ ?_⟩
  have h1 : TauCeti.orbitCount (finRotate p) = 1 := by
    rw [TauCeti.orbitCount_finRotate, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
  have htr : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
      ((CFC.sqrt A * U.1 * D * U.1ᴴ * CFC.sqrt A) ^ p).trace =
        altTrace A (U.1 * D * U.1ᴴ) (finRotate p) := fun U ↦ by
    rw [trace_sqrt_mul_conj_pow hA U hp, altTrace_finRotate _ _ hp]
  simp_rw [htr]
  have hspec := hbd n hn hA hD hRA hRD hnA hnD
  rwa [h1, pow_one] at hspec

private lemma im_trace_pow_altTrace_eq_zero {n p : ℕ} (hp : p ≠ 0)
    {A D : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (altTrace A (U.1 * D * U.1ᴴ) (finRotate p)).im = 0 := by
  rw [altTrace_finRotate _ _ hp, ← trace_sqrt_mul_conj_pow hA U hp]
  have hh : (CFC.sqrt A).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
  have hB : (CFC.sqrt A * U.1 * D * U.1ᴴ * CFC.sqrt A).PosSemidef := by
    have hmul := hD.mul_mul_conjTranspose_same (CFC.sqrt A * U.1)
    simpa only [Matrix.conjTranspose_mul, hh.eq, Matrix.mul_assoc] using hmul
  have hBp : ((CFC.sqrt A * U.1 * D * U.1ᴴ * CFC.sqrt A) ^ p).IsHermitian := hB.isHermitian.pow p
  rw [Matrix.trace, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Complex.conj_eq_iff_im.mp ?_
  simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hBp.eq i) i

/-- **Uniform variance bound for moments of `A^{1/2} U D Uᴴ A^{1/2}`**:
for any `p ≠ 0`,
`∫ U, ‖(1/n) Tr((A^{1/2} U D Uᴴ A^{1/2})^p) - geodesicTripleSum (finRotate p) μ_A μ_D‖^2 dU`
is uniformly bounded by `δ(n) * (R_A^p * R_D^p)^2` with `δ(n) → 0`. -/
theorem exists_uniform_haar_conj_moment_variance_bound (p : ℕ) (hp : p ≠ 0)
    [LocallyFiniteOrder (ReflectionOrder (Fin p))] :
    ∃ (N : ℕ) (δ : ℕ → ℝ),
      Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, [NeZero n] → N ≤ n →
        ∀ {A D : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef),
        ∀ {R_A R_D : ℝ}, 0 ≤ R_A → 0 ≤ R_D →
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ R_A →
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) D‖ ≤ R_D →
          ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
              ‖(n : ℂ)⁻¹ * ((CFC.sqrt A * U.1 * D * U.1ᴴ * CFC.sqrt A) ^ p).trace -
                  geodesicTripleSum (finRotate p) (A.spectralMeasure hA.isHermitian : Measure ℝ)
                    (D.spectralMeasure hD.isHermitian : Measure ℝ)‖ ^ 2
                ∂Matrix.unitaryHaarMeasure (Fin n) ≤
            δ n * (R_A ^ p * R_D ^ p) ^ 2 := by
  classical
  let _ : LocallyFiniteOrder (ReflectionOrder (Fin p ⊕ Fin p)) :=
    Fintype.toLocallyFiniteOrder
  let _ : LocallyFiniteOrder (ReflectionOrder (Fin (p + p))) :=
    Fintype.toLocallyFiniteOrder
  let γ₂ : Equiv.Perm (Fin (p + p)) :=
    finSumFinEquiv.permCongr (Equiv.sumCongr (finRotate p) (finRotate p))
  obtain ⟨N₁, δ₁, hlim₁, hbd₁⟩ := exists_uniform_altTrace_geodesic_bound p (finRotate p)
  obtain ⟨N₂, δ₂, hlim₂, hbd₂⟩ := exists_uniform_altTrace_geodesic_bound (p + p) γ₂
  let C_g : ℝ := ∑ π₁ : Equiv.Perm (Fin p), ∑ π₂ : Equiv.Perm (Fin p), ∑ π₃ : Equiv.Perm (Fin p),
    if π₁ * π₂ * π₃ = finRotate p ∧
        PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
          PaperLib.Perm.cayleyLength π₃ = PaperLib.Perm.cayleyLength (finRotate p) then
      ‖IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
        (toReflectionOrder π₂)‖
    else 0
  refine ⟨max N₁ N₂, fun n ↦ δ₂ n + 2 * C_g * δ₁ n, ?_, ?_⟩
  · simpa using hlim₂.add (hlim₁.const_mul (2 * C_g))
  · intro n _ hn A D hA hD R_A R_D hRA hRD hnA hnD
    have hN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hN₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have h1 := hbd₁ n hN₁ hA hD hRA hRD hnA hnD
    have h2 := hbd₂ n hN₂ hA hD hRA hRD hnA hnD
    have horb₁ : TauCeti.orbitCount (finRotate p) = 1 := by
      rw [TauCeti.orbitCount_finRotate, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    have horb₂ : TauCeti.orbitCount γ₂ = 2 := by
      rw [Equiv.orbitCount_permCongr, Equiv.Perm.orbitCount_sumCongr,
        TauCeti.orbitCount_finRotate, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    rw [horb₁, pow_one] at h1
    rw [horb₂] at h2
    let X : Matrix.unitaryGroup (Fin n) ℂ → ℂ :=
      fun U ↦ (n : ℂ)⁻¹ * altTrace A (U.1 * D * U.1ᴴ) (finRotate p)
    let g : ℂ := geodesicTripleSum (finRotate p)
      (A.spectralMeasure hA.isHermitian : Measure ℝ)
      (D.spectralMeasure hD.isHermitian : Measure ℝ)
    have htr : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
        ((CFC.sqrt A * U.1 * D * U.1ᴴ * CFC.sqrt A) ^ p).trace =
          altTrace A (U.1 * D * U.1ᴴ) (finRotate p) := fun U ↦ by
      rw [trace_sqrt_mul_conj_pow hA U hp, altTrace_finRotate _ _ hp]
    have hX_im : ∀ U : Matrix.unitaryGroup (Fin n) ℂ, (X U).im = 0 := fun U ↦ by
      simp [X, Complex.mul_im, im_trace_pow_altTrace_eq_zero hp hA hD U]
    have hg_im : g.im = 0 := im_geodesicTripleSum_eq_zero _ _ _
    have hX_cont : Continuous X := by
      have hU : ∀ a b : Fin n, Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ ↦ U.1 a b :=
        fun a b ↦ Continuous.matrix_elem continuous_subtype_val a b
      have hB : ∀ b c : Fin n, Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
          (U.1 * D * U.1ᴴ) b c := fun b c ↦ by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
        exact continuous_finsetSum Finset.univ fun k _ ↦
          (continuous_finsetSum Finset.univ fun l _ ↦ (hU b l).mul continuous_const).mul
            (Complex.continuous_conj.comp (hU c k))
      have halt : Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
          altTrace A (U.1 * D * U.1ᴴ) (finRotate p) := by
        simp_rw [altTrace_def]
        exact continuous_finsetSum Finset.univ fun a _ ↦
          continuous_finsetSum Finset.univ fun b _ ↦
            continuous_finsetProd Finset.univ fun r _ ↦
              continuous_const.mul (hB (b r) (a (finRotate p r)))
      exact continuous_const.mul halt
    have hX_real : ∀ U : Matrix.unitaryGroup (Fin n) ℂ, X U = ((X U).re : ℂ) :=
      fun U ↦ Complex.ext rfl (hX_im U)
    have hg_real : g = (g.re : ℂ) := Complex.ext rfl hg_im
    have hsq_eq : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
        ‖(n : ℂ)⁻¹ * ((CFC.sqrt A * U.1 * D * U.1ᴴ * CFC.sqrt A) ^ p).trace - g‖ ^ 2 =
          (X U ^ 2 - 2 * g * X U + g ^ 2).re := fun U ↦ by
      rw [htr U]
      change ‖X U - g‖ ^ 2 = _
      rw [hX_real U, hg_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      norm_cast
      ring
    have hint_sq :
        (∫ U : Matrix.unitaryGroup (Fin n) ℂ,
          ‖(n : ℂ)⁻¹ * ((CFC.sqrt A * U.1 * D * U.1ᴴ * CFC.sqrt A) ^ p).trace - g‖ ^ 2
            ∂Matrix.unitaryHaarMeasure (Fin n)) =
        ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
          (X U ^ 2 - 2 * g * X U + g ^ 2).re ∂Matrix.unitaryHaarMeasure (Fin n) :=
      integral_congr_ae (ae_of_all _ hsq_eq)
    rw [hint_sq]
    have hF_int : Integrable (fun U ↦ X U ^ 2 - 2 * g * X U + g ^ 2)
        (Matrix.unitaryHaarMeasure (Fin n)) :=
      ((hX_cont.pow 2).sub (continuous_const.mul hX_cont) |>.add
        continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hX_int : Integrable X (Matrix.unitaryHaarMeasure (Fin n)) :=
      hX_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hX2_int : Integrable (fun U ↦ X U ^ 2) (Matrix.unitaryHaarMeasure (Fin n)) :=
      (hX_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_re :
        (∫ U : Matrix.unitaryGroup (Fin n) ℂ,
          (X U ^ 2 - 2 * g * X U + g ^ 2).re ∂Matrix.unitaryHaarMeasure (Fin n)) =
          (∫ U : Matrix.unitaryGroup (Fin n) ℂ,
            (X U ^ 2 - 2 * g * X U + g ^ 2) ∂Matrix.unitaryHaarMeasure (Fin n)).re := by
      simpa only [RCLike.re_to_complex] using integral_re hF_int
    rw [hint_re]
    have hX_mul_int : Integrable (fun U ↦ 2 * g * X U) (Matrix.unitaryHaarMeasure (Fin n)) :=
      hX_int.const_mul (2 * g)
    have hX_sub_int : Integrable (fun U ↦ X U ^ 2 - 2 * g * X U)
        (Matrix.unitaryHaarMeasure (Fin n)) := hX2_int.sub hX_mul_int
    have hint_alg :
        ∫ U, (X U ^ 2 - 2 * g * X U + g ^ 2) ∂Matrix.unitaryHaarMeasure (Fin n) =
          (∫ U, X U ^ 2 ∂Matrix.unitaryHaarMeasure (Fin n) - g ^ 2) -
            2 * g * (∫ U, X U ∂Matrix.unitaryHaarMeasure (Fin n) - g) := by
      have h1_int := integral_add hX_sub_int (integrable_const (g ^ 2))
      have h2_int := integral_sub hX2_int hX_mul_int
      have h3_int : ∫ U, (2 * g * X U) ∂Matrix.unitaryHaarMeasure (Fin n) =
          (2 * g) * ∫ U, X U ∂Matrix.unitaryHaarMeasure (Fin n) :=
        integral_const_mul (2 * g) X
      have h4_int : ∫ _U : Matrix.unitaryGroup (Fin n) ℂ, g ^ 2 ∂Matrix.unitaryHaarMeasure (Fin n) =
          g ^ 2 := by
        rw [integral_const, probReal_univ, one_smul]
      change ∫ U, (fun U ↦ X U ^ 2 - 2 * g * X U) U + (fun _ ↦ g ^ 2) U
          ∂Matrix.unitaryHaarMeasure (Fin n) = _
      rw [h1_int]
      change (∫ U, (fun U ↦ X U ^ 2) U - (fun U ↦ 2 * g * X U) U
          ∂Matrix.unitaryHaarMeasure (Fin n)) + _ = _
      rw [h2_int, h3_int, h4_int]
      ring
    rw [hint_alg]
    have halt_congr : ∀ (B : Matrix (Fin n) (Fin n) ℂ)
        (e : Fin p ⊕ Fin p ≃ Fin (p + p)) (γ : Equiv.Perm (Fin p ⊕ Fin p)),
        altTrace A B (e.permCongr γ) = altTrace A B γ := fun B e γ ↦ by
      rw [altTrace_def, altTrace_def]
      let ef : (Fin p ⊕ Fin p → Fin n) ≃ (Fin (p + p) → Fin n) :=
        { toFun := fun f y ↦ f (e.symm y)
          invFun := fun f x ↦ f (e x)
          left_inv := fun f ↦ funext fun x ↦ congrArg f (e.symm_apply_apply x)
          right_inv := fun f ↦ funext fun y ↦ congrArg f (e.apply_symm_apply y) }
      refine (Fintype.sum_equiv ef _ _ fun a ↦ Fintype.sum_equiv ef _ _ fun b ↦ ?_).symm
      exact Fintype.prod_equiv e _ _ fun r ↦ by
        simp [ef, Equiv.permCongr_apply]
    have hX2_alt : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
        X U ^ 2 = (n : ℂ)⁻¹ ^ 2 * altTrace A (U.1 * D * U.1ᴴ) γ₂ := fun U ↦ by
      dsimp only [X, γ₂]
      rw [halt_congr _ finSumFinEquiv _, altTrace_sumCongr]
      ring
    have hg2_eq : g ^ 2 =
        geodesicTripleSum γ₂ (A.spectralMeasure hA.isHermitian : Measure ℝ)
          (D.spectralMeasure hD.isHermitian : Measure ℝ) := by
      dsimp only [g, γ₂]
      rw [geodesicTripleSum_permCongr, geodesicTripleSum_sumCongr, sq]
    have hg_bd : ‖g‖ ≤ C_g * (R_A ^ p * R_D ^ p) := by
      dsimp only [g, C_g]
      rw [geodesicTripleSum_def, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π₁ _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π₂ _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π₃ _ ↦ ?_)
      split_ifs
      · have ha : ‖((permProdMoment (A.spectralMeasure hA.isHermitian : Measure ℝ) π₁ : ℝ) : ℂ)‖ ≤
            R_A ^ p := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_permProdMoment_spectralMeasure_le hA hRA hnA π₁
        have hd : ‖((permProdMoment (D.spectralMeasure hD.isHermitian : Measure ℝ) π₃ : ℝ) : ℂ)‖ ≤
            R_D ^ p := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_permProdMoment_spectralMeasure_le hD hRD hnD π₃
        rw [norm_mul, norm_mul]
        calc _ ≤ R_A ^ p * ‖IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
                (toReflectionOrder π₂)‖ * R_D ^ p := by gcongr
          _ = _ := by ring
      · simp
    calc ((∫ U, X U ^ 2 ∂Matrix.unitaryHaarMeasure (Fin n) - g ^ 2) -
            2 * g * (∫ U, X U ∂Matrix.unitaryHaarMeasure (Fin n) - g)).re
        ≤ ‖(∫ U, X U ^ 2 ∂Matrix.unitaryHaarMeasure (Fin n) - g ^ 2) -
            2 * g * (∫ U, X U ∂Matrix.unitaryHaarMeasure (Fin n) - g)‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖∫ U, X U ^ 2 ∂Matrix.unitaryHaarMeasure (Fin n) - g ^ 2‖ +
            ‖2 * g * (∫ U, X U ∂Matrix.unitaryHaarMeasure (Fin n) - g)‖ := norm_sub_le _ _
      _ ≤ δ₂ n * (R_A ^ (p + p) * R_D ^ (p + p)) +
            2 * (C_g * (R_A ^ p * R_D ^ p)) * (δ₁ n * (R_A ^ p * R_D ^ p)) := by
          simp_rw [hX2_alt, hg2_eq]
          rw [integral_const_mul]
          refine add_le_add h2 ?_
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          have hC_nonneg : 0 ≤ C_g := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
          have h1' : ‖∫ U, X U ∂Matrix.unitaryHaarMeasure (Fin n) - g‖ ≤
              δ₁ n * (R_A ^ p * R_D ^ p) := by
            have hXint : ∫ U, X U ∂Matrix.unitaryHaarMeasure (Fin n) =
                (n : ℂ)⁻¹ * ∫ U, altTrace A (U.1 * D * U.1ᴴ) (finRotate p)
                  ∂Matrix.unitaryHaarMeasure (Fin n) := integral_const_mul (n : ℂ)⁻¹ _
            rw [hXint]
            exact h1
          have hmul1 : 2 * ‖g‖ ≤ 2 * (C_g * (R_A ^ p * R_D ^ p)) := by linarith [hg_bd]
          exact mul_le_mul hmul1 h1' (norm_nonneg _) (by positivity)
      _ = (δ₂ n + 2 * C_g * δ₁ n) * (R_A ^ p * R_D ^ p) ^ 2 := by
          rw [pow_add, pow_add]; ring

end PaperLib.ProbabilityTheory
