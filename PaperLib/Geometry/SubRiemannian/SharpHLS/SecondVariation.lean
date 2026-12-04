module

public import PaperLib.Geometry.SubRiemannian.SharpHLS.SphericalRieszPairing

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Frank–Lieb Spectral Positivity and Second-Variation Rigidity on $S^{2n+1}$

This module establishes the Frank–Lieb spectral positivity of the second-variation kernel
$(\mathrm{Re}\,\langle \zeta, \zeta' \rangle - (p_{n, d} - 1)) K_\gamma(\zeta, \zeta')$ on
$L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$ and proves the second-variation rigidity theorem: every
nonnegative centered maximizer in $L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$ ($0 < d < Q_n$) is almost
everywhere equal to a positive constant. All results are proved solely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SharpHLS.secondVarEigenvalue`: exact bigraded second-variation spectral multiplier
  $c_{j, k}$ on $\mathcal{H}_{j, k}(n + 1)$.

## Main results

* `PaperLib.SharpHLS.secondVarEigenvalue_zero_zero`, `PaperLib.SharpHLS.secondVarEigenvalue_comm`,
  `PaperLib.SharpHLS.secondVarEigenvalue_pos`: vanishing on the constant mode $(0, 0)$, bidegree
  symmetry, and strict positivity on all $(j, k) \neq (0, 0)$.
* `PaperLib.SharpHLS.biharmonic_mul_coord_split`: Frank–Lieb biharmonic coordinate splitting
  $z_r P = Q_1 + \|z\|^2 Q_2$.
* `PaperLib.SharpHLS.integral_re_inner_sub_sphericalRieszKernel_mul_realFolded`,
  `PaperLib.SharpHLS.spectralPositivity_secondVariation`: pointwise eigenvalue identity and
  $L^{p_{n, d}}$ spectral positivity of the second-variation quadratic form.
* `PaperLib.SharpHLS.secondVariation_coord_ineq`,
  `PaperLib.SharpHLS.secondVariation_centered_maximizer_const`: single-direction second-variation
  inequality and rigidity of nonnegative centered maximizers on $S^{2n+1} \subset \mathbb{C}^{n+1}$.

## References

* R. L. Frank and E. H. Lieb, *Sharp constants in several inequalities on the Heisenberg group*,
  Ann. of Math. (2) **176** (2012), no. 1, 349–381.
* E. H. Lieb, *Sharp constants in the Hardy–Littlewood–Sobolev and related inequalities*,
  Ann. of Math. (2) **118** (1983), no. 2, 349–374.
* T. P. Branson, L. Fontana, and C. Morpurgo, *Moser–Trudinger and Beckner–Onofri's inequalities on
  the CR sphere*, Ann. of Math. (2) **177** (2013), no. 1, 1–52.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Nat NNReal ComplexConjugate

namespace PaperLib.SharpHLS

local notation "CSp " m:max => Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1
local notation "CVol " m:max =>
  Measure.toSphere (volume : Measure (EuclideanSpace ℂ (Fin m)))

private lemma homogDim_eq_sv (n : ℕ) : (CRHeisenberg.homogDim n : ℝ) = 2 * ((n : ℝ) + 1) := by
  rw [CRHeisenberg.homogDim_def]; push_cast; ring

/-! ### Section 1: Frank–Lieb Spectral Positivity of the Second-Variation Kernel -/

section SpectralPositivity

/-- Exact bigraded second-variation spectral multiplier $c_{j, k}$ of the operator with kernel
$(\mathrm{Re}\,\langle \zeta, \zeta' \rangle - (p_{n, d} - 1)) K_\gamma(\zeta, \zeta')$ on
$\mathcal{H}_{j, k}(n + 1)$. -/
noncomputable def secondVarEigenvalue (n : ℕ) (d : ℝ) (j k : ℕ) : ℝ :=
  if j = 0 ∧ k = 0 then 0
  else
    let γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
    let α : ℝ := ((n + 1 : ℝ) + γ) / 2
    let β : ℝ := ((n + 1 : ℝ) - γ) / 2
    let μ : ℕ → ℕ → ℝ := fun a b ↦
      MvPolynomial.sphericalRieszConst n γ / Real.bigradedGammaEigenvalue α β a b
    (((n + j : ℕ) : ℝ) * μ (j + 1) k + (k : ℝ) * μ j (k - 1) +
      ((n + k : ℕ) : ℝ) * μ j (k + 1) + (j : ℝ) * μ (j - 1) k) /
      (2 * ((n + j + k : ℕ) : ℝ)) - (CRHeisenberg.hlsExp n d - 1) * μ j k

/-- Definitional unfolding of `secondVarEigenvalue`. -/
theorem secondVarEigenvalue_def (n : ℕ) (d : ℝ) (j k : ℕ) :
    secondVarEigenvalue n d j k =
      if j = 0 ∧ k = 0 then 0
      else
        let γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
        let α : ℝ := ((n + 1 : ℝ) + γ) / 2
        let β : ℝ := ((n + 1 : ℝ) - γ) / 2
        let μ : ℕ → ℕ → ℝ := fun a b ↦
          MvPolynomial.sphericalRieszConst n γ / Real.bigradedGammaEigenvalue α β a b
        (((n + j : ℕ) : ℝ) * μ (j + 1) k + (k : ℝ) * μ j (k - 1) +
          ((n + k : ℕ) : ℝ) * μ j (k + 1) + (j : ℝ) * μ (j - 1) k) /
          (2 * ((n + j + k : ℕ) : ℝ)) - (CRHeisenberg.hlsExp n d - 1) * μ j k := by
  unfold secondVarEigenvalue; rfl

/-- The constant mode $(0, 0)$ lies in the kernel of the second-variation operator. -/
theorem secondVarEigenvalue_zero_zero (n : ℕ) (d : ℝ) : secondVarEigenvalue n d 0 0 = 0 := by
  simp [secondVarEigenvalue_def]

/-- Symmetry of `secondVarEigenvalue` in its bidegree indices. -/
theorem secondVarEigenvalue_comm (n : ℕ) (d : ℝ) (j k : ℕ) :
    secondVarEigenvalue n d j k = secondVarEigenvalue n d k j := by
  rw [secondVarEigenvalue_def, secondVarEigenvalue_def]
  by_cases h : j = 0 ∧ k = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (k = 0 ∧ j = 0) := fun ⟨hk, hj⟩ ↦ h ⟨hj, hk⟩
    simp only [h, h', ↓reduceIte]
    have hcomm (a b : ℕ) : Real.bigradedGammaEigenvalue
        (((n + 1 : ℝ) + ((CRHeisenberg.homogDim n : ℝ) - d) / 2) / 2)
        (((n + 1 : ℝ) - ((CRHeisenberg.homogDim n : ℝ) - d) / 2) / 2) a b =
      Real.bigradedGammaEigenvalue
        (((n + 1 : ℝ) + ((CRHeisenberg.homogDim n : ℝ) - d) / 2) / 2)
        (((n + 1 : ℝ) - ((CRHeisenberg.homogDim n : ℝ) - d) / 2) / 2) b a :=
      Real.bigradedGammaEigenvalue_comm _ _ a b
    rw [hcomm k (j + 1), hcomm (k - 1) j, hcomm (k + 1) j, hcomm k (j - 1), hcomm k j,
      show n + k + j = n + j + k by omega]; ring

/-- **Strict positivity of `secondVarEigenvalue`** on every non-constant bidegree $(j, k) \neq
(0, 0)$ for $0 < d < Q_n$. -/
theorem secondVarEigenvalue_pos {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {j k : ℕ} (hjk : (j, k) ≠ (0, 0)) :
    0 < secondVarEigenvalue n d j k := by
  have hne : ¬ (j = 0 ∧ k = 0) := fun ⟨hj, hk⟩ ↦ hjk (Prod.ext hj hk)
  rw [secondVarEigenvalue_def]; simp only [hne, ↓reduceIte]
  set γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
  set α : ℝ := ((n + 1 : ℝ) + γ) / 2
  set β : ℝ := ((n + 1 : ℝ) - γ) / 2
  have hQ := homogDim_eq_sv n
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < (n + 1 : ℝ) := by dsimp [γ]; linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβα : β < α := by dsimp [α, β]; linarith
  have hp_sub : CRHeisenberg.hlsExp n d - 1 = β / α := by
    rw [CRHeisenberg.hlsExp_def, sub_eq_iff_eq_add,
      show β / α + 1 = (β + α) / α by field_simp [hα.ne'],
      div_eq_div_iff (by rw [hQ]; linarith) hα.ne']
    dsimp only [α, β, γ]; rw [hQ]; ring
  set μ : ℕ → ℕ → ℝ := fun a b ↦
    MvPolynomial.sphericalRieszConst n γ / Real.bigradedGammaEigenvalue α β a b
  have hμ_pos (a b : ℕ) : 0 < μ a b :=
    div_pos (MvPolynomial.sphericalRieszConst_pos hγ0 hγ1)
      (Real.bigradedGammaEigenvalue_pos hα hβ _ _)
  have hstep1 (a b : ℕ) : μ (a + 1) b = ((β + a) / (α + a)) * μ a b := by
    dsimp only [μ]; rw [Real.bigradedGammaEigenvalue_def, Real.bigradedGammaEigenvalue_def,
      Nat.cast_add, Nat.cast_one, Real.shiftedGammaRatio_add_one (by positivity) (by positivity)]
    have h1 := (Real.shiftedGammaRatio_pos (a := α) (b := β) (x := a)
      (by positivity) (by positivity)).ne'
    have h2 := (Real.shiftedGammaRatio_pos (a := α) (b := β) (x := b)
      (by positivity) (by positivity)).ne'
    field_simp [h1, h2, (by positivity : α + (a : ℝ) ≠ 0), (by positivity : β + (a : ℝ) ≠ 0)]
  have hstep2 (a b : ℕ) : μ a (b + 1) = ((β + b) / (α + b)) * μ a b := by
    rw [show μ a (b + 1) = μ (b + 1) a by simp [μ, Real.bigradedGammaEigenvalue_comm], hstep1,
      show μ b a = μ a b by simp [μ, Real.bigradedGammaEigenvalue_comm]]
  have hhalf (a b : ℕ) :
      ((n + a : ℕ) : ℝ) * μ (a + 1) b + (b : ℝ) * μ a (b - 1) >
        ((n + a + b : ℕ) : ℝ) * (β / α) * μ a b ↔
      ((n + a : ℕ) : ℝ) * ((β + a) / (α + a) - β / α) +
        (if b = 0 then 0 else (b : ℝ) * ((α + (b - 1 : ℕ)) / (β + (b - 1 : ℕ)) - β / α)) > 0 := by
    have hprev : (b : ℝ) * μ a (b - 1) =
        (if b = 0 then 0 else (b : ℝ) * ((α + (b - 1 : ℕ)) / (β + (b - 1 : ℕ)))) * μ a b := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · simp only [hb.ne', ↓reduceIte]
        have hs := hstep2 a (b - 1); rw [Nat.sub_add_cancel hb] at hs
        have hinv : μ a (b - 1) = ((α + (b - 1 : ℕ)) / (β + (b - 1 : ℕ))) * μ a b := by
          rw [hs]; field_simp [(by positivity : α + (b - 1 : ℕ) ≠ 0),
            (by positivity : β + (b - 1 : ℕ) ≠ 0)]
        rw [hinv]; ring
    rw [hstep1, hprev]
    have hsum_cast : ((n + a + b : ℕ) : ℝ) = ((n + a : ℕ) : ℝ) + (b : ℝ) := by push_cast; ring
    have heq : ((n + a : ℕ) : ℝ) * ((β + a) / (α + a) * μ a b) +
        (if b = 0 then 0 else (b : ℝ) * ((α + (b - 1 : ℕ)) / (β + (b - 1 : ℕ)))) * μ a b -
        ((n + a + b : ℕ) : ℝ) * (β / α) * μ a b =
        (((n + a : ℕ) : ℝ) * ((β + a) / (α + a) - β / α) +
          (if b = 0 then 0 else (b : ℝ) * ((α + (b - 1 : ℕ)) / (β + (b - 1 : ℕ)) - β / α))) *
          μ a b := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp; ring
      · simp only [hb.ne', ↓reduceIte, hsum_cast]; ring
    constructor <;> intro h
    · exact pos_of_mul_pos_left (by linarith) (hμ_pos a b).le
    · linarith [mul_pos h (hμ_pos a b)]
  have hgt (a b : ℕ) (hpos : 0 < a ∨ 0 < b) :
      0 < ((n + a : ℕ) : ℝ) * ((β + a) / (α + a) - β / α) +
        (if b = 0 then 0 else (b : ℝ) * ((α + (b - 1 : ℕ)) / (β + (b - 1 : ℕ)) - β / α)) := by
    rcases hpos with ha | hb
    · refine add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr (by omega)) ?_) ?_
      · rw [sub_pos, div_lt_div_iff₀ hα (by positivity)]
        have : (0 : ℝ) < a := Nat.cast_pos.mpr ha; nlinarith
      · split_ifs with hb0
        · exact le_rfl
        · refine mul_nonneg (Nat.cast_nonneg _) ?_
          rw [sub_nonneg, div_le_div_iff₀ hα (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) (b - 1)]
    · refine add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) ?_) ?_
      · rw [sub_nonneg, div_le_div_iff₀ hα (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) a]
      · simp only [hb.ne', ↓reduceIte]; refine mul_pos (Nat.cast_pos.mpr hb) ?_
        rw [sub_pos, div_lt_div_iff₀ hα (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (b - 1)]
  have hden : (0 : ℝ) < 2 * ((n + j + k : ℕ) : ℝ) := by
    have : 0 < n + j + k := by omega
    positivity
  have h1 := (hhalf j k).mpr (hgt j k (by omega))
  have h2 := (hhalf k j).mpr (hgt k j (by omega))
  rw [show μ (k + 1) j = μ j (k + 1) by simp [μ, Real.bigradedGammaEigenvalue_comm],
    show μ k (j - 1) = μ (j - 1) k by simp [μ, Real.bigradedGammaEigenvalue_comm],
    show μ k j = μ j k by simp [μ, Real.bigradedGammaEigenvalue_comm],
    show n + k + j = n + j + k by omega] at h2
  rw [hp_sub, sub_pos, lt_div_iff₀ hden]; linarith

private lemma sum_X_inr_mul_pderiv_inr {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : MvPolynomial.IsBihomogeneous j k P) :
    ∑ r : Fin m, MvPolynomial.X (Sum.inr r) * MvPolynomial.pderiv (Sum.inr r) P = (k : ℂ) • P := by
  rw [P.as_sum, Finset.smul_sum]
  simp_rw [map_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : (∑ r : Fin m, (s (Sum.inr r) : ℂ)) = (k : ℂ) := by
    have h := (hP s hs).2; rw [MvPolynomial.antiHoloDeg_def] at h; exact_mod_cast h
  have hterm (r : Fin m) : MvPolynomial.X (Sum.inr r) *
      MvPolynomial.pderiv (Sum.inr r) (MvPolynomial.monomial s (P.coeff s)) =
      (s (Sum.inr r) : ℂ) • MvPolynomial.monomial s (P.coeff s) := by
    rw [MvPolynomial.pderiv_monomial]
    by_cases h0 : s (Sum.inr r) = 0
    · rw [h0, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero, mul_zero, zero_smul]
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_comm (s (Sum.inr r) : ℂ)]
      refine congrArg (fun t ↦ MvPolynomial.monomial t _) ?_
      ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hi
      · subst hi; omega
      · omega
  simp_rw [hterm, ← Finset.sum_smul, hdeg]

private lemma complexLaplacian_X_inl_mul {m : ℕ} (r : Fin m)
    (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    MvPolynomial.complexLaplacian m (MvPolynomial.X (Sum.inl r) * P) =
      MvPolynomial.pderiv (Sum.inr r) P +
        MvPolynomial.X (Sum.inl r) * MvPolynomial.complexLaplacian m P := by
  rw [MvPolynomial.complexLaplacian_apply, MvPolynomial.complexLaplacian_apply, Finset.mul_sum]
  have hterm (s : Fin m) : MvPolynomial.pderiv (Sum.inl s)
      (MvPolynomial.pderiv (Sum.inr s) (MvPolynomial.X (Sum.inl r) * P)) =
      (if s = r then MvPolynomial.pderiv (Sum.inr r) P else 0) +
        MvPolynomial.X (Sum.inl r) *
          MvPolynomial.pderiv (Sum.inl s) (MvPolynomial.pderiv (Sum.inr s) P) := by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by simp), zero_mul, zero_add,
      MvPolynomial.pderiv_mul]
    by_cases hsr : s = r
    · subst hsr; simp
    · simp [hsr]
  simp_rw [hterm]; simp [Finset.sum_add_distrib]

/-- **Biharmonic coordinate splitting** (Frank–Lieb Lemma 3.3): for `P ∈ H_{j, k}(n + 1)` and
`r : Fin (n + 1)`, `z_r P = Q₁ + ‖z‖² Q₂` with `Q₁ ∈ H_{j+1, k}` and `Q₂ ∈ H_{j, k-1}` (and
`Q₂ = 0` when `k = 0`). -/
theorem biharmonic_mul_coord_split {n j k : ℕ} {P : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hP : P ∈ MvPolynomial.biharmonicSubmodule (n + 1) j k) (r : Fin (n + 1)) :
    ∃ Q₁ : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ,
      Q₁ ∈ MvPolynomial.biharmonicSubmodule (n + 1) (j + 1) k ∧
      (k = 0 → MvPolynomial.X (Sum.inl r) * P = Q₁) ∧
      (∀ k', k = k' + 1 →
        let Q₂ := ((n + 1 + j + k' : ℕ) : ℂ)⁻¹ • MvPolynomial.pderiv (Sum.inr r) P
        Q₂ ∈ MvPolynomial.biharmonicSubmodule (n + 1) j k' ∧
        MvPolynomial.X (Sum.inl r) * P = Q₁ + MvPolynomial.normSqPoly (n + 1) * Q₂) := by
  rcases MvPolynomial.mem_biharmonicSubmodule_iff.mp hP with ⟨hbi, hΔ⟩
  rcases k with _ | k'
  · have hbi' : MvPolynomial.IsBihomogeneous (j + 1) 0 (MvPolynomial.X (Sum.inl r) * P) := by
      simpa [add_comm] using (MvPolynomial.isBihomogeneous_X_inl r).mul hbi
    refine ⟨MvPolynomial.X (Sum.inl r) * P, MvPolynomial.mem_biharmonicSubmodule_iff.mpr
      ⟨hbi', hbi'.complexLaplacian_eq_zero_of_right_zero⟩, fun _ ↦ rfl, fun _ h ↦ by omega⟩
  · let Q₂ := ((n + 1 + j + k' : ℕ) : ℂ)⁻¹ • MvPolynomial.pderiv (Sum.inr r) P
    let Q₁ := MvPolynomial.X (Sum.inl r) * P - MvPolynomial.normSqPoly (n + 1) * Q₂
    have hQ₂_bi : MvPolynomial.IsBihomogeneous j k' Q₂ :=
      MvPolynomial.mem_bihomogeneousSubmodule_iff.mp (Submodule.smul_mem _ _
        (MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr (by simpa using hbi.pderiv_inr r)))
    have hΔ_pderiv :
        MvPolynomial.complexLaplacian (n + 1) (MvPolynomial.pderiv (Sum.inr r) P) = 0 := by
      rw [show MvPolynomial.complexLaplacian (n + 1) (MvPolynomial.pderiv (Sum.inr r) P) =
          MvPolynomial.pderiv (Sum.inr r) (MvPolynomial.complexLaplacian (n + 1) P) by
        simp only [MvPolynomial.complexLaplacian_apply, map_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by
          rw [MvPolynomial.pderiv_comm (Sum.inr s) (Sum.inr r),
            MvPolynomial.pderiv_comm (Sum.inl s) (Sum.inr r)], hΔ, map_zero]
    have hQ₂_mem : Q₂ ∈ MvPolynomial.biharmonicSubmodule (n + 1) j k' :=
      MvPolynomial.mem_biharmonicSubmodule_iff.mpr ⟨hQ₂_bi, by simp [Q₂, map_smul, hΔ_pderiv]⟩
    have hQ₁_bi : MvPolynomial.IsBihomogeneous (j + 1) (k' + 1) Q₁ := by
      have h1 : MvPolynomial.X (Sum.inl r) * P ∈
          MvPolynomial.bihomogeneousSubmodule (n + 1) (j + 1) (k' + 1) :=
        MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr (by
          simpa [add_comm] using (MvPolynomial.isBihomogeneous_X_inl r).mul hbi)
      have h2 : MvPolynomial.normSqPoly (n + 1) * Q₂ ∈
          MvPolynomial.bihomogeneousSubmodule (n + 1) (j + 1) (k' + 1) :=
        MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr (by
          simpa [add_comm] using (MvPolynomial.isBihomogeneous_normSqPoly (n + 1)).mul hQ₂_bi)
      exact MvPolynomial.mem_bihomogeneousSubmodule_iff.mp (Submodule.sub_mem _ h1 h2)
    have hQ₁_Δ : MvPolynomial.complexLaplacian (n + 1) Q₁ = 0 := by
      rw [show Q₁ = MvPolynomial.X (Sum.inl r) * P - MvPolynomial.normSqPoly (n + 1) * Q₂ from rfl,
        map_sub, complexLaplacian_X_inl_mul, hΔ, mul_zero, add_zero,
        MvPolynomial.complexLaplacian_normSqPoly_mul hQ₂_bi,
        (MvPolynomial.mem_biharmonicSubmodule_iff.mp hQ₂_mem).2, mul_zero, zero_add]
      dsimp only [Q₂]
      rw [smul_smul, show ((n + 1 : ℕ) + (j : ℂ) + (k' : ℂ)) = ((n + 1 + j + k' : ℕ) : ℂ) by
          push_cast; ring,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul, sub_self]
    refine ⟨Q₁, MvPolynomial.mem_biharmonicSubmodule_iff.mpr ⟨hQ₁_bi, hQ₁_Δ⟩, fun h ↦ by omega,
      fun k'' hk'' ↦ ?_⟩
    have : k'' = k' := by omega
    subst this; exact ⟨hQ₂_mem, by dsimp [Q₁]; ring⟩

private lemma sum_star_integral_coord_biharmonic {n j k : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {P : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hP : P ∈ MvPolynomial.biharmonicSubmodule (n + 1) j k) (ζ : CSp (n + 1)) :
    ∑ r : Fin (n + 1), starRingEnd ℂ (ζ.1 r) *
        (∫ ζ' : CSp (n + 1),
          ((MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' :
            ℝ) : ℂ) * ζ'.1 r * MvPolynomial.complexSphereEval (n + 1) P ζ' ∂CVol (n + 1)) =
      (if k = 0 then
        ((MvPolynomial.sphericalRieszConst n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) /
          Real.bigradedGammaEigenvalue
            (((n + 1 : ℝ) + ((CRHeisenberg.homogDim n : ℝ) - d) / 2) / 2)
            (((n + 1 : ℝ) - ((CRHeisenberg.homogDim n : ℝ) - d) / 2) / 2) (j + 1) 0 : ℝ) : ℂ)
      else
        ((((n + j : ℕ) : ℝ) * (MvPolynomial.sphericalRieszConst n
              (((CRHeisenberg.homogDim n : ℝ) - d) / 2) /
            Real.bigradedGammaEigenvalue
              (((n + 1 : ℝ) + ((CRHeisenberg.homogDim n : ℝ) - d) / 2) / 2)
              (((n + 1 : ℝ) - ((CRHeisenberg.homogDim n : ℝ) - d) / 2) / 2) (j + 1) k) +
          (k : ℝ) * (MvPolynomial.sphericalRieszConst n
              (((CRHeisenberg.homogDim n : ℝ) - d) / 2) /
            Real.bigradedGammaEigenvalue
              (((n + 1 : ℝ) + ((CRHeisenberg.homogDim n : ℝ) - d) / 2) / 2)
              (((n + 1 : ℝ) - ((CRHeisenberg.homogDim n : ℝ) - d) / 2) / 2) j (k - 1))) /
          ((n + j + k : ℕ) : ℝ) : ℝ)) * MvPolynomial.complexSphereEval (n + 1) P ζ := by
  let γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < (n + 1 : ℝ) := by dsimp [γ]; rw [homogDim_eq_sv]; linarith
  let μ : ℕ → ℕ → ℝ := fun a b ↦ MvPolynomial.sphericalRieszConst n γ /
    Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) a b
  have hnorm1 : ∑ r : Fin (n + 1), starRingEnd ℂ (ζ.1 r) * ζ.1 r = 1 := by
    have h1 : inner ℂ ζ.1 ζ.1 = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere ζ]; simp
    rw [PiLp.inner_apply] at h1
    rw [← h1]; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Complex.conj_mul']; simp
  rcases k with _ | k'
  · simp only [↓reduceIte]
    have hterm (r : Fin (n + 1)) :
        ∫ ζ' : CSp (n + 1), ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) * ζ'.1 r *
            MvPolynomial.complexSphereEval (n + 1) P ζ' ∂CVol (n + 1) =
          (μ (j + 1) 0 : ℂ) * (ζ.1 r * MvPolynomial.complexSphereEval (n + 1) P ζ) := by
      obtain ⟨Q₁, hQ₁, h0, _⟩ := biharmonic_mul_coord_split hP r
      have hQ := MvPolynomial.integral_sphericalRieszKernel_biharmonic hγ0 hγ1 hQ₁ ζ
      rw [← h0 rfl] at hQ
      have hmul (ζ' : CSp (n + 1)) :
          MvPolynomial.complexSphereEval (n + 1) (MvPolynomial.X (Sum.inl r) * P) ζ' =
            ζ'.1 r * MvPolynomial.complexSphereEval (n + 1) P ζ' := by
        simp [MvPolynomial.complexSphereEval_apply]
      simp_rw [hmul] at hQ; simpa only [μ, mul_assoc] using hQ
    calc ∑ r : Fin (n + 1), starRingEnd ℂ (ζ.1 r) *
            ∫ ζ' : CSp (n + 1), ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) * ζ'.1 r *
              MvPolynomial.complexSphereEval (n + 1) P ζ' ∂CVol (n + 1)
        = (μ (j + 1) 0 : ℂ) * (∑ r : Fin (n + 1), starRingEnd ℂ (ζ.1 r) * ζ.1 r) *
            MvPolynomial.complexSphereEval (n + 1) P ζ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [hterm r]; ring
      _ = (μ (j + 1) 0 : ℂ) * MvPolynomial.complexSphereEval (n + 1) P ζ := by
          rw [hnorm1, mul_one]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hQ₂_sum : ∑ r : Fin (n + 1), starRingEnd ℂ (ζ.1 r) *
        MvPolynomial.complexSphereEval (n + 1) (((n + 1 + j + k' : ℕ) : ℂ)⁻¹ •
          MvPolynomial.pderiv (Sum.inr r) P) ζ =
        (((k' + 1 : ℕ) : ℂ) / ((n + 1 + j + k' : ℕ) : ℂ)) *
          MvPolynomial.complexSphereEval (n + 1) P ζ := by
      have heul := congrArg (MvPolynomial.evalComplexConj ζ.1)
        (sum_X_inr_mul_pderiv_inr (MvPolynomial.mem_biharmonicSubmodule_iff.mp hP).1)
      simp only [map_sum, map_mul, map_smul, MvPolynomial.evalComplexConj_X_inr, Complex.star_def,
        smul_eq_mul] at heul
      calc ∑ r : Fin (n + 1), starRingEnd ℂ (ζ.1 r) *
              MvPolynomial.complexSphereEval (n + 1) (((n + 1 + j + k' : ℕ) : ℂ)⁻¹ •
                MvPolynomial.pderiv (Sum.inr r) P) ζ
          = ((n + 1 + j + k' : ℕ) : ℂ)⁻¹ *
              ∑ r : Fin (n + 1), starRingEnd ℂ (ζ.1 r) *
                MvPolynomial.evalComplexConj ζ.1 (MvPolynomial.pderiv (Sum.inr r) P) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [MvPolynomial.complexSphereEval_apply, map_smul, smul_eq_mul]; ring
        _ = ((n + 1 + j + k' : ℕ) : ℂ)⁻¹ *
              (((k' + 1 : ℕ) : ℂ) * MvPolynomial.complexSphereEval (n + 1) P ζ) := by
            rw [heul, MvPolynomial.complexSphereEval_apply]
        _ = (((k' + 1 : ℕ) : ℂ) / ((n + 1 + j + k' : ℕ) : ℂ)) *
              MvPolynomial.complexSphereEval (n + 1) P ζ := by rw [div_eq_inv_mul]; ring
    have hterm (r : Fin (n + 1)) :
        ∫ ζ' : CSp (n + 1), ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) * ζ'.1 r *
            MvPolynomial.complexSphereEval (n + 1) P ζ' ∂CVol (n + 1) =
          (μ (j + 1) (k' + 1) : ℂ) * (ζ.1 r * MvPolynomial.complexSphereEval (n + 1) P ζ) +
          ((μ j k' : ℂ) - (μ (j + 1) (k' + 1) : ℂ)) *
            MvPolynomial.complexSphereEval (n + 1) (((n + 1 + j + k' : ℕ) : ℂ)⁻¹ •
              MvPolynomial.pderiv (Sum.inr r) P) ζ := by
      obtain ⟨Q₁, hQ₁, _, hsucc⟩ := biharmonic_mul_coord_split hP r
      obtain ⟨hQ₂, hsplit⟩ := hsucc k' rfl
      set Q₂ := ((n + 1 + j + k' : ℕ) : ℂ)⁻¹ • MvPolynomial.pderiv (Sum.inr r) P
      have h1 := MvPolynomial.integral_sphericalRieszKernel_biharmonic hγ0 hγ1 hQ₁ ζ
      have h2 := MvPolynomial.integral_sphericalRieszKernel_biharmonic hγ0 hγ1 hQ₂ ζ
      have hint (R : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) :
          Integrable (fun ζ' : CSp (n + 1) ↦
            ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
              MvPolynomial.complexSphereEval (n + 1) R ζ') (CVol (n + 1)) := by
        obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
          (MvPolynomial.complexSphereEval (n + 1) R).continuous.continuousOn
        exact ((MvPolynomial.integrable_sphericalRieszKernel hγ0 hγ1 ζ).norm.mul_const B).mono'
          (((((by fun_prop : Continuous fun ζ' : CSp (n + 1) ↦
            ‖(1 : ℂ) - inner ℂ ζ.1 ζ'.1‖).measurable.pow_const
              _).complex_ofReal).aestronglyMeasurable).mul
            (MvPolynomial.complexSphereEval (n + 1) R).continuous.aestronglyMeasurable)
          (.of_forall fun ζ' ↦ by
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_left (hB ζ' trivial) (norm_nonneg _))
      have hpt (ζ' : CSp (n + 1)) : ζ'.1 r * MvPolynomial.complexSphereEval (n + 1) P ζ' =
          MvPolynomial.complexSphereEval (n + 1) Q₁ ζ' +
            MvPolynomial.complexSphereEval (n + 1) Q₂ ζ' := by
        have hs := congrArg (MvPolynomial.evalComplexConj ζ'.1) hsplit
        simp only [map_mul, map_add, MvPolynomial.evalComplexConj_X_inl,
          MvPolynomial.evalComplexConj_normSqPoly, norm_eq_of_mem_sphere ζ', one_pow,
          Complex.ofReal_one, one_mul] at hs
        simpa only [MvPolynomial.complexSphereEval_apply] using hs
      rw [show (fun ζ' : CSp (n + 1) ↦ ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
            ζ'.1 r * MvPolynomial.complexSphereEval (n + 1) P ζ') =
          fun ζ' ↦ ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
              MvPolynomial.complexSphereEval (n + 1) Q₁ ζ' +
            ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
              MvPolynomial.complexSphereEval (n + 1) Q₂ ζ' from
        funext fun ζ' ↦ by rw [mul_assoc, hpt ζ', mul_add],
        integral_add (hint Q₁) (hint Q₂), h1, h2,
        show MvPolynomial.complexSphereEval (n + 1) Q₁ ζ =
            ζ.1 r * MvPolynomial.complexSphereEval (n + 1) P ζ -
              MvPolynomial.complexSphereEval (n + 1) Q₂ ζ by linear_combination -(hpt ζ)]
      dsimp only [μ]; ring
    have hsum_step : ∑ r : Fin (n + 1), starRingEnd ℂ (ζ.1 r) *
        ∫ ζ' : CSp (n + 1), ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) * ζ'.1 r *
          MvPolynomial.complexSphereEval (n + 1) P ζ' ∂CVol (n + 1) =
        (μ (j + 1) (k' + 1) : ℂ) * (∑ r : Fin (n + 1), starRingEnd ℂ (ζ.1 r) * ζ.1 r) *
          MvPolynomial.complexSphereEval (n + 1) P ζ +
        ((μ j k' : ℂ) - (μ (j + 1) (k' + 1) : ℂ)) *
          ∑ r : Fin (n + 1), starRingEnd ℂ (ζ.1 r) *
            MvPolynomial.complexSphereEval (n + 1) (((n + 1 + j + k' : ℕ) : ℂ)⁻¹ •
              MvPolynomial.pderiv (Sum.inr r) P) ζ := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hterm r]; ring
    rw [hsum_step, hnorm1, mul_one, hQ₂_sum]
    have hne : ((n : ℂ) + (j : ℂ) + ((k' : ℂ) + 1)) ≠ 0 := by
      have : ((n + j + (k' + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [Nat.cast_add] using this
    have heq_den : ((n + 1 + j + k' : ℕ) : ℂ) = ((n + j + (k' + 1) : ℕ) : ℂ) := by
      congr 1; omega
    rw [heq_den]; dsimp only [μ, γ]; push_cast; field_simp [hne]; ring

/-- **Pointwise spectral action of the second-variation kernel** on every folded real biharmonic
$e \in \mathcal{H}_{j, k}^{\mathbb{R}}(n + 1)$ for $0 < d < Q_n$. -/
theorem integral_re_inner_sub_sphericalRieszKernel_mul_realFolded {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {q : {r : ℕ × ℕ // r.1 ≤ r.2}} {e : C(CSp (n + 1), ℝ)}
    (he : e ∈ MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) q) (ζ : CSp (n + 1)) :
    ∫ ζ' : CSp (n + 1),
      ((inner ℂ ζ.1 ζ'.1).re - (CRHeisenberg.hlsExp n d - 1)) *
        MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' *
        e ζ' ∂CVol (n + 1) =
      secondVarEigenvalue n d q.1.1 q.1.2 * e ζ := by
  rcases MvPolynomial.mem_realFoldedBiharmonicSubmodule_iff.mp he with ⟨P, hP, rfl⟩
  let γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < (n + 1 : ℝ) := by dsimp [γ]; rw [homogDim_eq_sv]; linarith
  let j := q.1.1; let k := q.1.2
  have h1 := sum_star_integral_coord_biharmonic hd0 hdQ hP ζ
  have h2 := congrArg (starRingEnd ℂ) (sum_star_integral_coord_biharmonic hd0 hdQ
    (MvPolynomial.conjPoly_mem_biharmonicSubmodule hP) ζ)
  have h2' : ∑ r : Fin (n + 1), ζ.1 r *
      (∫ ζ' : CSp (n + 1), ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
        starRingEnd ℂ (ζ'.1 r) * MvPolynomial.complexSphereEval (n + 1) P ζ' ∂CVol (n + 1)) =
      (if j = 0 then
        ((MvPolynomial.sphericalRieszConst n γ / Real.bigradedGammaEigenvalue
          (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) (k + 1) 0 : ℝ) : ℂ)
      else
        ((((n + k : ℕ) : ℝ) * (MvPolynomial.sphericalRieszConst n γ / Real.bigradedGammaEigenvalue
            (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) (k + 1) j) +
          (j : ℝ) * (MvPolynomial.sphericalRieszConst n γ / Real.bigradedGammaEigenvalue
            (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) k (j - 1))) /
          ((n + k + j : ℕ) : ℝ) : ℝ)) * MvPolynomial.complexSphereEval (n + 1) P ζ := by
    rw [map_sum, map_mul] at h2
    simp_rw [map_mul, Complex.conj_conj, ← integral_conj, map_mul, Complex.conj_ofReal,
      MvPolynomial.complexSphereEval_apply, MvPolynomial.evalComplexConj_conjPoly,
      Complex.star_def, Complex.conj_conj, ← MvPolynomial.complexSphereEval_apply] at h2
    dsimp only [γ, j, k]
    refine h2.trans ?_; congr 1
    by_cases hj : q.1.1 = 0 <;> simp [hj, Complex.conj_ofReal]
  have hint_c (g : CSp (n + 1) → ℂ) (hg : Continuous g) :
      Integrable (fun ζ' : CSp (n + 1) ↦
        ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) * g ζ') (CVol (n + 1)) := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact ((MvPolynomial.integrable_sphericalRieszKernel hγ0 hγ1 ζ).norm.mul_const B).mono'
      (((((by fun_prop : Continuous fun ζ' : CSp (n + 1) ↦
        ‖(1 : ℂ) - inner ℂ ζ.1 ζ'.1‖).measurable.pow_const
          _).complex_ofReal).aestronglyMeasurable).mul
        hg.aestronglyMeasurable) (.of_forall fun ζ' ↦ by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (hB ζ' trivial) (norm_nonneg _))
  have hint_r1 (r : Fin (n + 1)) :
      Integrable (fun ζ' : CSp (n + 1) ↦ starRingEnd ℂ (ζ.1 r) *
        (((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) * ζ'.1 r *
          MvPolynomial.complexSphereEval (n + 1) P ζ')) (CVol (n + 1)) := by
    have h := (hint_c (fun ζ' ↦ ζ'.1 r * MvPolynomial.complexSphereEval (n + 1) P ζ')
      (by fun_prop)).const_mul (starRingEnd ℂ (ζ.1 r))
    exact h.congr (.of_forall fun ζ' ↦ by ring)
  have hint_r2 (r : Fin (n + 1)) :
      Integrable (fun ζ' : CSp (n + 1) ↦ ζ.1 r *
        (((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) * starRingEnd ℂ (ζ'.1 r) *
          MvPolynomial.complexSphereEval (n + 1) P ζ')) (CVol (n + 1)) := by
    have h := (hint_c (fun ζ' ↦ starRingEnd ℂ (ζ'.1 r) *
        MvPolynomial.complexSphereEval (n + 1) P ζ')
      (by fun_prop)).const_mul (ζ.1 r)
    exact h.congr (.of_forall fun ζ' ↦ by ring)
  have hsum_int : ∫ ζ' : CSp (n + 1), (((inner ℂ ζ.1 ζ'.1).re : ℝ) : ℂ) *
        ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
        MvPolynomial.complexSphereEval (n + 1) P ζ' ∂CVol (n + 1) =
      (2⁻¹ : ℂ) * ((∑ r : Fin (n + 1), starRingEnd ℂ (ζ.1 r) *
        (∫ ζ' : CSp (n + 1), ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) * ζ'.1 r *
          MvPolynomial.complexSphereEval (n + 1) P ζ' ∂CVol (n + 1))) +
        (∑ r : Fin (n + 1), ζ.1 r *
        (∫ ζ' : CSp (n + 1), ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
          starRingEnd ℂ (ζ'.1 r) *
            MvPolynomial.complexSphereEval (n + 1) P ζ' ∂CVol (n + 1)))) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ (fun r _ ↦ hint_r1 r),
      ← integral_finsetSum Finset.univ (fun r _ ↦ hint_r2 r),
      ← integral_add (integrable_finsetSum _ fun r _ ↦ hint_r1 r)
        (integrable_finsetSum _ fun r _ ↦ hint_r2 r),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ' ↦ ?_)
    have hre : (2 : ℂ) * ((inner ℂ ζ.1 ζ'.1).re : ℂ) =
        ∑ r : Fin (n + 1), (starRingEnd ℂ (ζ.1 r) * ζ'.1 r + ζ.1 r * starRingEnd ℂ (ζ'.1 r)) := by
      rw [show (2 : ℂ) * ((inner ℂ ζ.1 ζ'.1).re : ℂ) =
          inner ℂ ζ.1 ζ'.1 + starRingEnd ℂ (inner ℂ ζ.1 ζ'.1) by
        rw [Complex.add_conj]; push_cast; ring,
        PiLp.inner_apply, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by simp; ring
    simp only [← Finset.sum_add_distrib]
    calc (((inner ℂ ζ.1 ζ'.1).re : ℝ) : ℂ) *
            ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
            MvPolynomial.complexSphereEval (n + 1) P ζ'
        = (2⁻¹ : ℂ) * (((2 : ℂ) * ((inner ℂ ζ.1 ζ'.1).re : ℂ)) *
            ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
            MvPolynomial.complexSphereEval (n + 1) P ζ') := by ring
      _ = (2⁻¹ : ℂ) * ∑ r : Fin (n + 1), (starRingEnd ℂ (ζ.1 r) *
            (((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) * ζ'.1 r *
              MvPolynomial.complexSphereEval (n + 1) P ζ') +
            ζ.1 r * (((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
              starRingEnd ℂ (ζ'.1 r) * MvPolynomial.complexSphereEval (n + 1) P ζ')) := by
          congr 1; rw [hre, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
  have h0 := MvPolynomial.integral_sphericalRieszKernel_biharmonic hγ0 hγ1 hP ζ
  have hcplx : ∫ ζ' : CSp (n + 1),
        ((((inner ℂ ζ.1 ζ'.1).re - (CRHeisenberg.hlsExp n d - 1)) *
          MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
          MvPolynomial.complexSphereEval (n + 1) P ζ' ∂CVol (n + 1) =
      (secondVarEigenvalue n d j k : ℂ) * MvPolynomial.complexSphereEval (n + 1) P ζ := by
    have hint1 : Integrable (fun ζ' : CSp (n + 1) ↦ (((inner ℂ ζ.1 ζ'.1).re : ℝ) : ℂ) *
        ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
        MvPolynomial.complexSphereEval (n + 1) P ζ') (CVol (n + 1)) :=
      (hint_c (fun ζ' ↦ (((inner ℂ ζ.1 ζ'.1).re : ℝ) : ℂ) *
        MvPolynomial.complexSphereEval (n + 1) P ζ') (by fun_prop)).congr
        (.of_forall fun ζ' ↦ by ring)
    rw [show (fun ζ' : CSp (n + 1) ↦
        ((((inner ℂ ζ.1 ζ'.1).re - (CRHeisenberg.hlsExp n d - 1)) *
          MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
          MvPolynomial.complexSphereEval (n + 1) P ζ') =
        fun ζ' ↦ (((inner ℂ ζ.1 ζ'.1).re : ℝ) : ℂ) *
            ((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
            MvPolynomial.complexSphereEval (n + 1) P ζ' -
          ((CRHeisenberg.hlsExp n d - 1 : ℝ) : ℂ) *
            (((MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
              MvPolynomial.complexSphereEval (n + 1) P ζ') from
      funext fun ζ' ↦ by push_cast; ring,
      integral_sub hint1
        ((hint_c _ (MvPolynomial.complexSphereEval (n + 1) P).continuous).const_mul _),
      integral_const_mul, hsum_int, h1, h2', h0, secondVarEigenvalue_def]
    have hcomm (a b : ℕ) : Real.bigradedGammaEigenvalue
        (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) a b =
      Real.bigradedGammaEigenvalue
        (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) b a :=
      Real.bigradedGammaEigenvalue_comm _ _ a b
    dsimp only [γ, j, k] at hcomm ⊢
    by_cases hjk : q.1.1 = 0 ∧ q.1.2 = 0
    · rcases hjk with ⟨hj0, hk0⟩
      simp only [hj0, hk0, and_self, ↓reduceIte, hcomm 1 0]
      have hp_sub : CRHeisenberg.hlsExp n d - 1 =
          (((n + 1 : ℝ) - γ) / 2) / (((n + 1 : ℝ) + γ) / 2) := by
        have hα_pos : 0 < ((n + 1 : ℝ) + γ) / 2 := by linarith
        have hQ := homogDim_eq_sv n
        rw [CRHeisenberg.hlsExp_def, sub_eq_iff_eq_add,
          show (((n + 1 : ℝ) - γ) / 2) / (((n + 1 : ℝ) + γ) / 2) + 1 =
            ((((n + 1 : ℝ) - γ) / 2) + (((n + 1 : ℝ) + γ) / 2)) / (((n + 1 : ℝ) + γ) / 2) by
            field_simp [hα_pos.ne'],
          div_eq_div_iff (by rw [hQ]; linarith) hα_pos.ne']
        dsimp only [γ]; rw [hQ]; ring
      have hrat : Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) 0 1 =
          ((((n + 1 : ℝ) + γ) / 2) / (((n + 1 : ℝ) - γ) / 2)) *
            Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) 0 0 :=
        Real.bigradedGammaEigenvalue_zero_one (by linarith) (by linarith)
      have hpos1 : (((n + 1 : ℝ) + γ) / 2) ≠ 0 := by linarith
      have hpos2 : (((n + 1 : ℝ) - γ) / 2) ≠ 0 := by linarith
      have hpos3 := (Real.bigradedGammaEigenvalue_pos (a := ((n + 1 : ℝ) + γ) / 2)
        (b := ((n + 1 : ℝ) - γ) / 2) (by linarith) (by linarith) 0 0).ne'
      have hsc0 : MvPolynomial.sphericalRieszConst n γ /
          Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) 0 1 =
          (((n + 1 : ℝ) - γ) / 2) / (((n + 1 : ℝ) + γ) / 2) *
          (MvPolynomial.sphericalRieszConst n γ /
            Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) 0 0) := by
        rw [hrat]; field_simp [hpos1, hpos2, hpos3]
      dsimp only [γ] at hp_sub hsc0
      rw [hp_sub, hsc0]; push_cast; ring
    · simp only [hjk, ↓reduceIte]
      rw [hcomm (q.1.2 + 1) q.1.1, hcomm q.1.2 (q.1.1 - 1),
        show n + q.1.2 + q.1.1 = n + q.1.1 + q.1.2 by omega]
      by_cases hk0 : q.1.2 = 0 <;> by_cases hj0 : q.1.1 = 0
      · exact (hjk ⟨hj0, hk0⟩).elim
      · simp only [hk0, hj0, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
        have hden' : ((n : ℂ) + (q.1.1 : ℂ)) ≠ 0 := by
          have : ((n + q.1.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simpa [Nat.cast_add] using this
        push_cast; field_simp [hden']; ring
      · simp only [hk0, hj0, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, hcomm (q.1.2 + 1) 0]
        have hden' : ((n : ℂ) + (q.1.2 : ℂ)) ≠ 0 := by
          have : ((n + q.1.2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simpa [Nat.cast_add] using this
        push_cast; field_simp [hden']
      · simp only [hk0, hj0, ↓reduceIte]
        have hden' : ((n : ℂ) + (q.1.1 : ℂ) + (q.1.2 : ℂ)) ≠ 0 := by
          have : ((n + q.1.1 + q.1.2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simpa [Nat.cast_add] using this
        push_cast; field_simp [hden']; ring
  have hre_eq := congrArg Complex.re hcplx
  have hre_int : Integrable (fun ζ' : CSp (n + 1) ↦
      ((((inner ℂ ζ.1 ζ'.1).re - (CRHeisenberg.hlsExp n d - 1)) *
        MvPolynomial.sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
        MvPolynomial.complexSphereEval (n + 1) P ζ') (CVol (n + 1)) :=
    (hint_c (fun ζ' ↦ (((inner ℂ ζ.1 ζ'.1).re - (CRHeisenberg.hlsExp n d - 1) : ℝ) : ℂ) *
      MvPolynomial.complexSphereEval (n + 1) P ζ') (by fun_prop)).congr
      (.of_forall fun ζ' ↦ by push_cast; ring)
  change Complex.reCLM _ = _ at hre_eq
  rw [← Complex.reCLM.integral_comp_comm hre_int] at hre_eq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre_eq
  dsimp only [j, k] at hre_eq
  rw [show (MvPolynomial.reComplexSphereEval (n + 1) P) ζ =
      ((MvPolynomial.complexSphereEval (n + 1) P) ζ).re from rfl, ← hre_eq]
  refine integral_congr_ae (.of_forall fun ζ' ↦ ?_)
  simp [Complex.reCLM_apply, Complex.mul_re, γ]

private noncomputable def secondVarForm (n : ℕ) (d : ℝ) (F : CSp (n + 1) → ℝ) : ℝ :=
  (∑ r : Fin (n + 1),
    (sphericalRieszPairing n d (fun ζ ↦ (ζ.1 r).re * F ζ) (fun ζ ↦ (ζ.1 r).re * F ζ) +
      sphericalRieszPairing n d (fun ζ ↦ (ζ.1 r).im * F ζ) (fun ζ ↦ (ζ.1 r).im * F ζ))) -
    (CRHeisenberg.hlsExp n d - 1) * sphericalRieszPairing n d F F

private lemma memLp_coord_mul {n : ℕ} {p : ℝ≥0∞} {F : CSp (n + 1) → ℝ}
    (hF : MemLp F p (CVol (n + 1))) (u : CSp (n + 1) → ℝ) (hu_cont : Continuous u)
    (hu_bd : ∀ ζ, |u ζ| ≤ 1) : MemLp (fun ζ ↦ u ζ * F ζ) p (CVol (n + 1)) :=
  hF.norm.mono' (hu_cont.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (.of_forall fun ζ ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hu_bd ζ))

private lemma abs_coord_re_le_one {n : ℕ} (r : Fin (n + 1)) (ζ : CSp (n + 1)) :
    |(ζ.1 r).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans ((PiLp.norm_apply_le ζ.1 r).trans_eq (norm_eq_of_mem_sphere ζ))

private lemma abs_coord_im_le_one {n : ℕ} (r : Fin (n + 1)) (ζ : CSp (n + 1)) :
    |(ζ.1 r).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans ((PiLp.norm_apply_le ζ.1 r).trans_eq (norm_eq_of_mem_sphere ζ))

private lemma secondVarForm_eq_integral {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {F : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) :
    secondVarForm n d F =
      ∫ ζ, (∫ ζ', ((inner ℂ ζ.1 ζ'.1).re - (CRHeisenberg.hlsExp n d - 1)) *
          MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' *
          F ζ * F ζ' ∂CVol (n + 1)) ∂CVol (n + 1) := by
  let γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
  have hre (r : Fin (n + 1)) := integrable_sphericalRieszPairing_prod hd0 hdQ
    (memLp_coord_mul hF _ (by fun_prop) (abs_coord_re_le_one r))
    (memLp_coord_mul hF _ (by fun_prop) (abs_coord_re_le_one r))
  have him (r : Fin (n + 1)) := integrable_sphericalRieszPairing_prod hd0 hdQ
    (memLp_coord_mul hF _ (by fun_prop) (abs_coord_im_le_one r))
    (memLp_coord_mul hF _ (by fun_prop) (abs_coord_im_le_one r))
  have h0 := integrable_sphericalRieszPairing_prod hd0 hdQ hF hF
  have hin (x : CSp (n + 1) × CSp (n + 1)) : (inner ℂ x.1.1 x.2.1).re =
      ∑ r : Fin (n + 1), ((x.1.1 r).re * (x.2.1 r).re + (x.1.1 r).im * (x.2.1 r).im) := by
    rw [PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Complex.mul_re]; ring
  have hsum_int : Integrable (fun x : CSp (n + 1) × CSp (n + 1) ↦ ∑ r : Fin (n + 1),
      (MvPolynomial.sphericalRieszKernel n γ x.1 x.2 * ((x.1.1 r).re * F x.1) *
          ((x.2.1 r).re * F x.2) +
        MvPolynomial.sphericalRieszKernel n γ x.1 x.2 * ((x.1.1 r).im * F x.1) *
          ((x.2.1 r).im * F x.2))) ((CVol (n + 1)).prod (CVol (n + 1))) :=
    integrable_finsetSum Finset.univ fun r _ ↦ (hre r).add (him r)
  have hW_int : Integrable (fun x : CSp (n + 1) × CSp (n + 1) ↦
      ((inner ℂ x.1.1 x.2.1).re - (CRHeisenberg.hlsExp n d - 1)) *
        MvPolynomial.sphericalRieszKernel n γ x.1 x.2 * F x.1 * F x.2)
      ((CVol (n + 1)).prod (CVol (n + 1))) :=
    (hsum_int.sub (h0.const_mul (CRHeisenberg.hlsExp n d - 1))).congr (.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]
      simp only [hin x, sub_mul, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun r _ ↦ by ring
      · ring)
  rw [← integral_prod _ hW_int, secondVarForm]
  simp_rw [sphericalRieszPairing_def]
  rw [← integral_prod _ h0, ← integral_const_mul]
  have hsum_eq : ∑ r : Fin (n + 1),
      ((∫ ζ, ∫ ζ', MvPolynomial.sphericalRieszKernel n γ ζ ζ' * ((ζ.1 r).re * F ζ) *
          ((ζ'.1 r).re * F ζ') ∂CVol (n + 1) ∂CVol (n + 1)) +
        ∫ ζ, ∫ ζ', MvPolynomial.sphericalRieszKernel n γ ζ ζ' * ((ζ.1 r).im * F ζ) *
          ((ζ'.1 r).im * F ζ') ∂CVol (n + 1) ∂CVol (n + 1)) =
      ∫ x : CSp (n + 1) × CSp (n + 1), ∑ r : Fin (n + 1),
        (MvPolynomial.sphericalRieszKernel n γ x.1 x.2 * ((x.1.1 r).re * F x.1) *
            ((x.2.1 r).re * F x.2) +
          MvPolynomial.sphericalRieszKernel n γ x.1 x.2 * ((x.1.1 r).im * F x.1) *
            ((x.2.1 r).im * F x.2)) ∂((CVol (n + 1)).prod (CVol (n + 1))) := by
    rw [integral_finsetSum (f := fun r (x : CSp (n + 1) × CSp (n + 1)) ↦
        MvPolynomial.sphericalRieszKernel n γ x.1 x.2 * ((x.1.1 r).re * F x.1) *
          ((x.2.1 r).re * F x.2) +
        MvPolynomial.sphericalRieszKernel n γ x.1 x.2 * ((x.1.1 r).im * F x.1) *
          ((x.2.1 r).im * F x.2)) Finset.univ fun r _ ↦ (hre r).add (him r)]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← integral_prod _ (hre r), ← integral_prod _ (him r), ← integral_add (hre r) (him r)]
  rw [hsum_eq, ← integral_sub hsum_int (h0.const_mul _)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [Pi.sub_apply]
  simp only [hin x, sub_mul, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun r _ ↦ by ring
  · ring

private lemma tendsto_secondVarForm {ι : Type*} {l : Filter ι} {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : ι → CSp (n + 1) → ℝ} {G : CSp (n + 1) → ℝ}
    (hF : ∀ i, MemLp (F i) (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hG : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (ht : Tendsto (fun i ↦ (eLpNorm (F i - G) (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
      (CVol (n + 1))).toReal) l (𝓝 0)) :
    Tendsto (fun i ↦ secondVarForm n d (F i)) l (𝓝 (secondVarForm n d G)) := by
  have ht_mul (u : CSp (n + 1) → ℝ) (hu_cont : Continuous u) (hu_bd : ∀ ζ, |u ζ| ≤ 1) :
      Tendsto (fun i ↦ sphericalRieszPairing n d (fun ζ ↦ u ζ * F i ζ) (fun ζ ↦ u ζ * F i ζ))
        l (𝓝 (sphericalRieszPairing n d (fun ζ ↦ u ζ * G ζ) (fun ζ ↦ u ζ * G ζ))) := by
    refine tendsto_sphericalRieszPairing_self hd0 hdQ
      (fun i ↦ memLp_coord_mul (hF i) u hu_cont hu_bd) (memLp_coord_mul hG u hu_cont hu_bd)
      (squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun i ↦ ?_) ht)
    refine ENNReal.toReal_mono ((hF i).sub hG).eLpNorm_lt_top.ne (eLpNorm_mono_eNorm
      ((memLp_coord_mul (hF i) u hu_cont hu_bd).sub
        (memLp_coord_mul hG u hu_cont hu_bd)).aestronglyMeasurable fun ζ ↦ ?_)
    change ‖u ζ * F i ζ - u ζ * G ζ‖ₑ ≤ ‖F i ζ - G ζ‖ₑ
    rw [← mul_sub, eNorm_mul]
    exact mul_le_of_le_one_left zero_le
      (by simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_one.mpr (hu_bd ζ))
  refine (tendsto_finsetSum Finset.univ fun r _ ↦
    (ht_mul _ (by fun_prop) (abs_coord_re_le_one r)).add
      (ht_mul _ (by fun_prop) (abs_coord_im_le_one r))).sub
    ((tendsto_sphericalRieszPairing_self hd0 hdQ hF hG ht).const_mul _)

/-- **Frank–Lieb spectral positivity of the second-variation quadratic form** on
$L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$ ($0 < d < Q_n$): for every folded bigraded mode $q = (j, k)$
and every unit-$L^2$-norm $e \in \mathcal{H}_q^{\mathbb{R}}(n + 1)$,
`secondVarEigenvalue n d j k * (∫ F e)^2 ≤ ∑ r, (I(Re ζ_r F) + I(Im ζ_r F)) - (p - 1) I(F)`. -/
theorem spectralPositivity_secondVariation {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {F : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    {q : {r : ℕ × ℕ // r.1 ≤ r.2}} {e : C(CSp (n + 1), ℝ)}
    (he : e ∈ MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) q)
    (he_norm : ∫ ζ, e ζ ^ 2 ∂CVol (n + 1) = 1) :
    secondVarEigenvalue n d q.1.1 q.1.2 * (∫ ζ, F ζ * e ζ ∂CVol (n + 1)) ^ 2 ≤
      (∑ r : Fin (n + 1),
        (sphericalRieszPairing n d (fun ζ ↦ (ζ.1 r).re * F ζ) (fun ζ ↦ (ζ.1 r).re * F ζ) +
          sphericalRieszPairing n d (fun ζ ↦ (ζ.1 r).im * F ζ) (fun ζ ↦ (ζ.1 r).im * F ζ))) -
        (CRHeisenberg.hlsExp n d - 1) * sphericalRieszPairing n d F F :=
  weightedSphericalRiesz_ge_realFolded_proj hd0 hdQ
    (W := fun ζ ζ' ↦ (inner ℂ ζ.1 ζ'.1).re - (CRHeisenberg.hlsExp n d - 1)) (by fun_prop)
    (Q := secondVarForm n d)
    (fun G hG ↦ secondVarForm_eq_integral hd0 hdQ hG)
    (fun F' G' hF' hG' ht ↦ tendsto_secondVarForm hd0 hdQ hF' hG' ht)
    (w := fun r ↦ secondVarEigenvalue n d r.1.1 r.1.2)
    (fun r ↦ by
      by_cases h0 : (r.1.1, r.1.2) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨h1, h2⟩; rw [h1, h2, secondVarEigenvalue_zero_zero]
      · exact (secondVarEigenvalue_pos hd0 hdQ h0).le)
    (fun r e' he' ζ ↦ integral_re_inner_sub_sphericalRieszKernel_mul_realFolded hd0 hdQ he' ζ)
    hF he he_norm

end SpectralPositivity

/-! ### Section 2: Second-Variation Rigidity for Centered Maximizers on $S^{2n+1}$ -/

section SecondVariationRigidity

private lemma exists_rpow_one_add_le_quadratic {p η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ s : ℝ, |s| ≤ δ →
      (1 + s) ^ p ≤ 1 + p * s + (p * (p - 1) / 2 + η) * s ^ 2 := by
  let h : ℝ → ℝ := fun s ↦ (1 + s) ^ p - 1 - p * s - (p * (p - 1) / 2 + η) * s ^ 2
  let h' : ℝ → ℝ := fun s ↦ p * (1 + s) ^ (p - 1) - p - (p * (p - 1) + 2 * η) * s
  let h'' : ℝ → ℝ := fun s ↦ p * (p - 1) * (1 + s) ^ (p - 2) - (p * (p - 1) + 2 * η)
  have hcont2 : ContinuousAt h'' 0 :=
    ((ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id)
      (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))).const_mul _).sub continuousAt_const
  have h0'' : h'' 0 < 0 := by dsimp [h'']; norm_num; linarith
  obtain ⟨δ₀, hδ₀, hneg⟩ := Metric.eventually_nhds_iff.mp (hcont2.eventually (gt_mem_nhds h0''))
  let δ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  refine ⟨δ, hδ_pos, hδ_le, fun s hs ↦ ?_⟩
  have hpos1 (t : ℝ) (ht : t ∈ Icc (-δ) δ) : 0 < 1 + t := by linarith [ht.1, hδ_le]
  have hd1 (t : ℝ) (ht : t ∈ Icc (-δ) δ) : HasDerivAt h (h' t) t := by
    have h1 := ((hasDerivAt_id t).const_add 1).rpow_const (p := p) (Or.inl (hpos1 t ht).ne')
    have h2 := (hasDerivAt_id t).const_mul p
    have h3 := ((hasDerivAt_id t).pow 2).const_mul (p * (p - 1) / 2 + η)
    refine (((h1.sub (hasDerivAt_const t (1 : ℝ))).sub h2).sub h3).congr_deriv ?_
    dsimp only [h', id_eq]; norm_num; ring
  have hd2 (t : ℝ) (ht : t ∈ Icc (-δ) δ) : HasDerivAt h' (h'' t) t := by
    have h1 := (((hasDerivAt_id t).const_add 1).rpow_const (p := p - 1)
      (Or.inl (hpos1 t ht).ne')).const_mul p
    have h2 := (hasDerivAt_id t).const_mul (p * (p - 1) + 2 * η)
    refine ((h1.sub (hasDerivAt_const t p)).sub h2).congr_deriv ?_
    dsimp only [h'', id_eq]; rw [show p - 1 - 1 = p - 2 by ring]; ring
  have hanti' : AntitoneOn h' (Icc (-δ) δ) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun t ht ↦ (hd2 t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd2 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hd2 t (interior_subset ht)).deriv]
      have hdist : dist t 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        have hlt := min_le_left (δ₀ / 2) (1 / 2)
        have ht' := interior_subset ht
        constructor <;> linarith [ht'.1, ht'.2]
      exact (hneg hdist).le)
  have hh0 : h 0 = 0 := by simp [h]
  have hh'0 : h' 0 = 0 := by simp [h']
  have hhs : h s ≤ 0 := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have hanti : AntitoneOn h (Icc 0 δ) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t ht ↦ (hd1 t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd1 t ⟨by linarith [(interior_subset ht).1],
          (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht' := interior_subset ht
          rw [(hd1 t ⟨by linarith [ht'.1], ht'.2⟩).deriv, ← hh'0]
          exact hanti' ⟨by linarith, by linarith⟩ ⟨by linarith [ht'.1], ht'.2⟩ ht'.1)
      rw [← hh0]; exact hanti ⟨le_rfl, hδ_pos.le⟩ ⟨hs0, (abs_le.mp hs).2⟩ hs0
    · have hmono : MonotoneOn h (Icc (-δ) 0) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht ↦ (hd1 t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd1 t ⟨(interior_subset ht).1,
          by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht' := interior_subset ht
          rw [(hd1 t ⟨ht'.1, by linarith [ht'.2]⟩).deriv, ← hh'0]
          exact hanti' ⟨ht'.1, by linarith [ht'.2]⟩ ⟨by linarith, by linarith⟩ ht'.2)
      rw [← hh0]; exact hmono ⟨(abs_le.mp hs).1, hs0.le⟩ ⟨by linarith, le_rfl⟩ hs0.le
  dsimp only [h] at hhs; linarith

private lemma integrable_rpow_of_memLp_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    {H : CSp (n + 1) → ℝ} (hH : MemLp H (ENNReal.ofReal p) (CVol (n + 1)))
    (hH_nn : ∀ᵐ ζ ∂CVol (n + 1), 0 ≤ H ζ) :
    Integrable (fun ζ ↦ H ζ ^ p) (CVol (n + 1)) := by
  have h1 : Integrable (fun ζ ↦ |H ζ| ^ p) (CVol (n + 1)) := by
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hH.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  exact h1.congr (hH_nn.mono fun ζ hζ ↦ by dsimp only []; rw [abs_of_nonneg hζ])

/-- **Single-direction second-variation inequality** for a nonnegative maximizer $G \in
L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$ along any bounded continuous test weight $u$ with $|u| \le 1$
and $\int u G^p = 0$. -/
theorem secondVariation_coord_ineq {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {G : CSp (n + 1) → ℝ}
    (hG_mem : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hG_nonneg : ∀ᵐ ζ ∂CVol (n + 1), 0 ≤ G ζ) (hG_nz : ¬ G =ᵐ[CVol (n + 1)] 0)
    (hG_max : ∀ F : CSp (n + 1) → ℝ,
      MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) →
      sphericalRieszPairing n d F F *
          (eLpNorm G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal ^ 2 ≤
        sphericalRieszPairing n d G G *
          (eLpNorm F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal ^ 2)
    {u : CSp (n + 1) → ℝ} (hu_cont : Continuous u) (hu_bd : ∀ ζ, |u ζ| ≤ 1)
    (hu_orth : ∫ ζ, u ζ * G ζ ^ CRHeisenberg.hlsExp n d ∂CVol (n + 1) = 0) :
    sphericalRieszPairing n d (fun ζ ↦ u ζ * G ζ) (fun ζ ↦ u ζ * G ζ) *
        (∫ ζ, G ζ ^ CRHeisenberg.hlsExp n d ∂CVol (n + 1)) ≤
      (CRHeisenberg.hlsExp n d - 1) * sphericalRieszPairing n d G G *
        (∫ ζ, u ζ ^ 2 * G ζ ^ CRHeisenberg.hlsExp n d ∂CVol (n + 1)) := by
  let σ := CVol (n + 1); let p := CRHeisenberg.hlsExp n d
  have hp1 := CRHeisenberg.one_lt_hlsExp hd0 hdQ; have hp0 := zero_lt_one.trans hp1
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hGp_int : Integrable (fun ζ ↦ G ζ ^ p) σ :=
    integrable_rpow_of_memLp_nonneg hp0 hG_mem hG_nonneg
  have hA_pos : 0 < ∫ ζ, G ζ ^ p ∂σ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae (hG_nonneg.mono fun ζ hζ ↦
      Real.rpow_nonneg hζ p)) (Ne.symm fun hz ↦ hG_nz ?_)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (hG_nonneg.mono fun ζ hζ ↦
      Real.rpow_nonneg hζ p) hGp_int).mp hz, hG_nonneg] with ζ hζ hnn
    exact (Real.rpow_eq_zero hnn hp0.ne').mp hζ
  let A := ∫ ζ, G ζ ^ p ∂σ; let B := ∫ ζ, u ζ ^ 2 * G ζ ^ p ∂σ
  have hB0 : 0 ≤ B := integral_nonneg_of_ae (hG_nonneg.mono fun ζ hζ ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hζ p))
  have hI0 : 0 < sphericalRieszPairing n d G G := lt_of_le_of_ne
    (sphericalRieszPairing_nonneg hd0 hdQ hG_mem)
    (Ne.symm fun h ↦ hG_nz ((sphericalRieszPairing_eq_zero_iff hd0 hdQ hG_mem).mp h))
  have heLp_sq (H : CSp (n + 1) → ℝ) (hH : MemLp H (ENNReal.ofReal p) σ)
      (hH_nn : ∀ᵐ ζ ∂σ, 0 ≤ H ζ) :
      (eLpNorm H (ENNReal.ofReal p) σ).toReal ^ 2 = (∫ ζ, H ζ ^ p ∂σ) ^ (2 / p) := by
    have hintH := integrable_rpow_of_memLp_nonneg hp0 hH hH_nn
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hH.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg,
      show 1 / p * (2 : ℕ) = 2 / p by push_cast; ring]
    congr 1
    rw [← ENNReal.toReal_ofReal (integral_nonneg_of_ae (hH_nn.mono fun _ h ↦
        Real.rpow_nonneg h p)),
      ofReal_integral_eq_lintegral_ofReal hintH (hH_nn.mono fun _ h ↦ Real.rpow_nonneg h p)]
    congr 1; refine lintegral_congr_ae (hH_nn.mono fun ζ hζ ↦ ?_)
    dsimp only []
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hζ, ENNReal.ofReal_rpow_of_nonneg hζ hp0.le]
  have huG := memLp_coord_mul hG_mem u hu_cont hu_bd
  have hI_sym (ε : ℝ) :
      sphericalRieszPairing n d (fun ζ ↦ (1 + ε * u ζ) * G ζ) (fun ζ ↦ (1 + ε * u ζ) * G ζ) +
        sphericalRieszPairing n d (fun ζ ↦ (1 - ε * u ζ) * G ζ) (fun ζ ↦ (1 - ε * u ζ) * G ζ) =
      2 * (sphericalRieszPairing n d G G +
        ε ^ 2 * sphericalRieszPairing n d (fun ζ ↦ u ζ * G ζ) (fun ζ ↦ u ζ * G ζ)) := by
    have h1 := sphericalRieszPairing_sub_smul_expand hd0 hdQ hG_mem huG (-ε)
    have h2 := sphericalRieszPairing_sub_smul_expand hd0 hdQ hG_mem huG ε
    rw [show (fun ζ ↦ (1 + ε * u ζ) * G ζ) = fun ζ ↦ G ζ - (-ε) * (u ζ * G ζ) from
        funext fun ζ ↦ by ring,
      show (fun ζ ↦ (1 - ε * u ζ) * G ζ) = fun ζ ↦ G ζ - ε * (u ζ * G ζ) from
        funext fun ζ ↦ by ring, h1, h2]; ring
  suffices hη : ∀ η > 0, sphericalRieszPairing n d (fun ζ ↦ u ζ * G ζ) (fun ζ ↦ u ζ * G ζ) * A ≤
      (p - 1 + 2 * η / p) * sphericalRieszPairing n d G G * B by
    change sphericalRieszPairing n d (fun ζ ↦ u ζ * G ζ) (fun ζ ↦ u ζ * G ζ) * A ≤
      (p - 1) * sphericalRieszPairing n d G G * B
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases hB0.eq_or_lt with hB_eq | hB_pos
    · have h0 := hη 1 zero_lt_one; rw [← hB_eq, mul_zero] at h0 ⊢; linarith
    · have h := hη (ε * p / (2 * sphericalRieszPairing n d G G * B)) (by positivity)
      have hp0' : p ≠ 0 := hp0.ne'; have hI0' : sphericalRieszPairing n d G G ≠ 0 := hI0.ne'
      have hB0' : B ≠ 0 := hB_pos.ne'
      have heq : (p - 1 + 2 * (ε * p / (2 * sphericalRieszPairing n d G G * B)) / p) *
          sphericalRieszPairing n d G G * B =
          (p - 1) * sphericalRieszPairing n d G G * B + ε := by
        field_simp [hp0', hI0', hB0']
      linarith
  intro η hη
  obtain ⟨δ, hδ_pos, hδ_le, hquad⟩ := exists_rpow_one_add_le_quadratic (p := p) hη
  let c := (p * (p - 1) / 2 + η) * (B / A)
  have hc0 : 0 ≤ c := mul_nonneg (by nlinarith) (div_nonneg hB0 hA_pos.le)
  have hmem_s (s : ℝ) : MemLp (fun ζ ↦ (1 + s * u ζ) * G ζ) (ENNReal.ofReal p) σ :=
    (hG_mem.add (huG.const_mul s)).ae_eq (.of_forall fun ζ ↦ by dsimp [Pi.add_apply]; ring)
  have hstep (ε : ℝ) (hε0 : 0 < ε) (hεδ : ε ≤ δ) :
      sphericalRieszPairing n d (fun ζ ↦ u ζ * G ζ) (fun ζ ↦ u ζ * G ζ) ≤
        sphericalRieszPairing n d G G * (((1 + c * ε ^ 2) ^ (2 / p) - 1) / ε ^ 2) := by
    have hN_le (s : ℝ) (hs : |s| ≤ δ) :
        (eLpNorm (fun ζ ↦ (1 + s * u ζ) * G ζ) (ENNReal.ofReal p) σ).toReal ^ 2 ≤
          A ^ (2 / p) * (1 + c * s ^ 2) ^ (2 / p) := by
      have h1s (ζ : CSp (n + 1)) : 0 < 1 + s * u ζ := by
        have : |s * u ζ| ≤ 1 / 2 := by
          rw [abs_mul]; exact (mul_le_mul hs (hu_bd ζ) (abs_nonneg _) hδ_pos.le).trans
            (by linarith)
        linarith [(abs_le.mp this).1]
      rw [heLp_sq _ (hmem_s s) (hG_nonneg.mono fun ζ hζ ↦ mul_nonneg (h1s ζ).le hζ),
        ← Real.mul_rpow hA_pos.le (by positivity)]
      refine Real.rpow_le_rpow (integral_nonneg_of_ae (hG_nonneg.mono fun ζ hζ ↦
        Real.rpow_nonneg (mul_nonneg (h1s ζ).le hζ) p)) ?_ (div_pos two_pos hp0).le
      have hbound : ∀ᵐ ζ ∂σ, ((1 + s * u ζ) * G ζ) ^ p ≤
          G ζ ^ p + (p * s) * (u ζ * G ζ ^ p) +
            ((p * (p - 1) / 2 + η) * s ^ 2) * (u ζ ^ 2 * G ζ ^ p) := by
        filter_upwards [hG_nonneg] with ζ hζ
        rw [Real.mul_rpow (h1s ζ).le hζ]
        have hq := hquad (s * u ζ) (by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hu_bd ζ) (abs_nonneg _)).trans
            (by simpa using hs))
        calc (1 + s * u ζ) ^ p * G ζ ^ p
            ≤ (1 + p * (s * u ζ) + (p * (p - 1) / 2 + η) * (s * u ζ) ^ 2) * G ζ ^ p :=
              mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hζ p)
          _ = _ := by ring
      have hu1 : Integrable (fun ζ ↦ u ζ * G ζ ^ p) σ :=
        hGp_int.norm.mono' (hu_cont.aestronglyMeasurable.mul hGp_int.aestronglyMeasurable)
          (.of_forall fun ζ ↦ by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (hu_bd ζ))
      have hu2 : Integrable (fun ζ ↦ u ζ ^ 2 * G ζ ^ p) σ :=
        hGp_int.norm.mono' ((hu_cont.pow 2).aestronglyMeasurable.mul hGp_int.aestronglyMeasurable)
          (.of_forall fun ζ ↦ by
            rw [norm_mul, Real.norm_eq_abs, abs_pow]
            exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [hu_bd ζ, abs_nonneg (u ζ)]))
      have hLHS_int := integrable_rpow_of_memLp_nonneg hp0 (hmem_s s)
        (hG_nonneg.mono fun ζ hζ ↦ mul_nonneg (h1s ζ).le hζ)
      have hRHS_eq : ∫ ζ, (G ζ ^ p + (p * s) * (u ζ * G ζ ^ p) +
            ((p * (p - 1) / 2 + η) * s ^ 2) * (u ζ ^ 2 * G ζ ^ p)) ∂σ =
          A + (p * s) * (∫ ζ, u ζ * G ζ ^ p ∂σ) + ((p * (p - 1) / 2 + η) * s ^ 2) * B := by
        rw [integral_add (f := fun ζ ↦ G ζ ^ p + (p * s) * (u ζ * G ζ ^ p))
            (g := fun ζ ↦ ((p * (p - 1) / 2 + η) * s ^ 2) * (u ζ ^ 2 * G ζ ^ p))
            (hGp_int.add (hu1.const_mul (p * s)))
            (hu2.const_mul ((p * (p - 1) / 2 + η) * s ^ 2)),
          integral_add (f := fun ζ ↦ G ζ ^ p) (g := fun ζ ↦ (p * s) * (u ζ * G ζ ^ p))
            hGp_int (hu1.const_mul (p * s)), integral_const_mul, integral_const_mul]
      calc ∫ ζ, ((1 + s * u ζ) * G ζ) ^ p ∂σ
          ≤ ∫ ζ, (G ζ ^ p + (p * s) * (u ζ * G ζ ^ p) +
              ((p * (p - 1) / 2 + η) * s ^ 2) * (u ζ ^ 2 * G ζ ^ p)) ∂σ :=
            integral_mono_ae hLHS_int ((hGp_int.add (hu1.const_mul _)).add (hu2.const_mul _)) hbound
        _ = A + (p * s) * (∫ ζ, u ζ * G ζ ^ p ∂σ) + ((p * (p - 1) / 2 + η) * s ^ 2) * B := hRHS_eq
        _ = A * (1 + c * s ^ 2) := by
            rw [hu_orth, mul_zero, add_zero]
            have hA0 : A ≠ 0 := hA_pos.ne'
            dsimp only [c]; field_simp [hA0]
    have hmax1 := hG_max _ (hmem_s ε)
    have hmax2 := hG_max (fun ζ ↦ (1 - ε * u ζ) * G ζ)
      ((hmem_s (-ε)).ae_eq (.of_forall fun ζ ↦ by ring))
    have hG_sq := heLp_sq G hG_mem hG_nonneg
    have hN1 := hN_le ε (by rwa [abs_of_pos hε0])
    have hN2 := hN_le (-ε) (by rwa [abs_neg, abs_of_pos hε0])
    rw [show (fun ζ ↦ (1 + (-ε) * u ζ) * G ζ) = fun ζ ↦ (1 - ε * u ζ) * G ζ from
      funext fun ζ ↦ by ring, neg_sq] at hN2
    have hAp : 0 < A ^ (2 / p) := Real.rpow_pos_of_pos hA_pos _
    have hcomb : 2 * (sphericalRieszPairing n d G G +
        ε ^ 2 * sphericalRieszPairing n d (fun ζ ↦ u ζ * G ζ) (fun ζ ↦ u ζ * G ζ)) * A ^ (2 / p) ≤
        2 * sphericalRieszPairing n d G G * (A ^ (2 / p) * (1 + c * ε ^ 2) ^ (2 / p)) := by
      rw [← hI_sym ε, add_mul]; rw [hG_sq] at hmax1 hmax2
      linarith [mul_le_mul_of_nonneg_left hN1 hI0.le, mul_le_mul_of_nonneg_left hN2 hI0.le]
    have hcancel : ε ^ 2 * sphericalRieszPairing n d (fun ζ ↦ u ζ * G ζ) (fun ζ ↦ u ζ * G ζ) ≤
        sphericalRieszPairing n d G G * ((1 + c * ε ^ 2) ^ (2 / p) - 1) := by nlinarith
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hε0)]; linarith
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + c * t) ^ (2 / p)) (2 / p * c) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1).rpow_const (p := 2 / p)
      (Or.inl (by norm_num))
    simpa [mul_comm, mul_assoc] using h1
  have hlim : Tendsto (fun m : ℕ ↦ sphericalRieszPairing n d G G *
      (((1 + c * (δ / ((m : ℝ) + 1)) ^ 2) ^ (2 / p) - 1) / (δ / ((m : ℝ) + 1)) ^ 2))
      atTop (𝓝 (sphericalRieszPairing n d G G * (2 / p * c))) := by
    have h0_tend : Tendsto (fun m : ℕ ↦ (δ / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ δ / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h1.pow 2
    have hsq : Tendsto (fun m : ℕ ↦ (δ / ((m : ℝ) + 1)) ^ 2) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0_tend
        (.of_forall fun m ↦ (sq_pos_of_pos (div_pos hδ_pos (by positivity))).ne')
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp hsq
    simpa [slope_def_field] using hsl.const_mul (sphericalRieszPairing n d G G)
  have hle_lim : sphericalRieszPairing n d (fun ζ ↦ u ζ * G ζ) (fun ζ ↦ u ζ * G ζ) ≤
      sphericalRieszPairing n d G G * (2 / p * c) :=
    ge_of_tendsto hlim (.of_forall fun m : ℕ ↦ hstep (δ / ((m : ℝ) + 1))
      (div_pos hδ_pos (by positivity))
      (div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])))
  have hfinal := mul_le_mul_of_nonneg_right hle_lim hA_pos.le
  rw [show sphericalRieszPairing n d G G * (2 / p * c) * A =
      (p - 1 + 2 * η / p) * sphericalRieszPairing n d G G * B by
    have hp0' : p ≠ 0 := hp0.ne'; have hA0' : A ≠ 0 := hA_pos.ne'
    dsimp only [c]; field_simp [hp0', hA0']] at hfinal
  exact hfinal

/-- **Frank–Lieb Second-Variation Rigidity Theorem** (Frank–Lieb 2012, Proposition 3.4): every
nonnegative centered maximizer $G \in L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$ ($0 < d < Q_n$) is
almost everywhere equal to a positive constant. -/
theorem secondVariation_centered_maximizer_const {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {G : CSp (n + 1) → ℝ}
    (hG_mem : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hG_nonneg : ∀ᵐ ζ ∂CVol (n + 1), 0 ≤ G ζ) (hG_nz : ¬ G =ᵐ[CVol (n + 1)] 0)
    (hG_centered : ∀ r : Fin (n + 1),
      ∫ ζ, ζ.1 r * ((G ζ ^ CRHeisenberg.hlsExp n d : ℝ) : ℂ) ∂CVol (n + 1) = 0)
    (hG_max : ∀ F : CSp (n + 1) → ℝ,
      MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) →
      sphericalRieszPairing n d F F *
          (eLpNorm G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal ^ 2 ≤
        sphericalRieszPairing n d G G *
          (eLpNorm F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal ^ 2) :
    ∃ c : ℝ, 0 < c ∧ G =ᵐ[CVol (n + 1)] fun _ ↦ c := by
  let σ := CVol (n + 1); let p := CRHeisenberg.hlsExp n d
  have hp1 := CRHeisenberg.one_lt_hlsExp hd0 hdQ; have hp0 := zero_lt_one.trans hp1
  have hGp_int : Integrable (fun ζ ↦ G ζ ^ p) σ :=
    integrable_rpow_of_memLp_nonneg hp0 hG_mem hG_nonneg
  have hA_pos : 0 < ∫ ζ, G ζ ^ p ∂σ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae (hG_nonneg.mono fun ζ hζ ↦
      Real.rpow_nonneg hζ p)) (Ne.symm fun hz ↦ hG_nz ?_)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (hG_nonneg.mono fun ζ hζ ↦
      Real.rpow_nonneg hζ p) hGp_int).mp hz, hG_nonneg] with ζ hζ hnn
    exact (Real.rpow_eq_zero hnn hp0.ne').mp hζ
  have hcoord_int (r : Fin (n + 1)) :
      Integrable (fun ζ : CSp (n + 1) ↦ ζ.1 r * ((G ζ ^ p : ℝ) : ℂ)) σ :=
    hGp_int.norm.mono'
      (((by fun_prop : Continuous fun ζ : CSp (n + 1) ↦ ζ.1 r).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hGp_int.aestronglyMeasurable))
      (.of_forall fun ζ ↦ by
        dsimp only []; rw [norm_mul, Complex.norm_real]
        exact mul_le_of_le_one_left (norm_nonneg _)
          ((PiLp.norm_apply_le ζ.1 r).trans_eq (norm_eq_of_mem_sphere ζ)))
  have hre_orth (r : Fin (n + 1)) : ∫ ζ, (ζ.1 r).re * G ζ ^ p ∂σ = 0 := by
    have h := congrArg Complex.re (hG_centered r)
    change Complex.reCLM (∫ ζ, ζ.1 r * ((G ζ ^ p : ℝ) : ℂ) ∂σ) = 0 at h
    rw [← Complex.reCLM.integral_comp_comm (hcoord_int r)] at h
    simpa [Complex.reCLM_apply, Complex.mul_re] using h
  have him_orth (r : Fin (n + 1)) : ∫ ζ, (ζ.1 r).im * G ζ ^ p ∂σ = 0 := by
    have h := congrArg Complex.im (hG_centered r)
    change Complex.imCLM (∫ ζ, ζ.1 r * ((G ζ ^ p : ℝ) : ℂ) ∂σ) = 0 at h
    rw [← Complex.imCLM.integral_comp_comm (hcoord_int r)] at h
    simpa [Complex.imCLM_apply, Complex.mul_im] using h
  have hsum_le : secondVarForm n d G * (∫ ζ, G ζ ^ p ∂σ) ≤ 0 := by
    have hi_sq (r : Fin (n + 1)) :
        Integrable (fun ζ : CSp (n + 1) ↦ ((ζ.1 r).re ^ 2 + (ζ.1 r).im ^ 2) * G ζ ^ p) σ :=
      hGp_int.norm.mono' ((by fun_prop : Continuous fun ζ : CSp (n + 1) ↦
        ((ζ.1 r).re ^ 2 + (ζ.1 r).im ^ 2)).aestronglyMeasurable.mul hGp_int.aestronglyMeasurable)
        (.of_forall fun ζ ↦ by
          dsimp only []; rw [norm_mul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (by rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
                have h := (PiLp.norm_apply_le ζ.1 r).trans_eq (norm_eq_of_mem_sphere ζ)
                nlinarith [norm_nonneg (ζ.1 r)]))
    have hterm (r : Fin (n + 1)) :
        (sphericalRieszPairing n d (fun ζ ↦ (ζ.1 r).re * G ζ) (fun ζ ↦ (ζ.1 r).re * G ζ) +
          sphericalRieszPairing n d (fun ζ ↦ (ζ.1 r).im * G ζ) (fun ζ ↦ (ζ.1 r).im * G ζ)) *
          (∫ ζ, G ζ ^ p ∂σ) ≤
        (p - 1) * sphericalRieszPairing n d G G *
          (∫ ζ, ((ζ.1 r).re ^ 2 + (ζ.1 r).im ^ 2) * G ζ ^ p ∂σ) := by
      have h1 := secondVariation_coord_ineq hd0 hdQ hG_mem hG_nonneg hG_nz hG_max
        (by fun_prop) (abs_coord_re_le_one r) (hre_orth r)
      have h2 := secondVariation_coord_ineq hd0 hdQ hG_mem hG_nonneg hG_nz hG_max
        (by fun_prop) (abs_coord_im_le_one r) (him_orth r)
      have hi1 : Integrable (fun ζ ↦ (ζ.1 r).re ^ 2 * G ζ ^ p) σ :=
        hGp_int.norm.mono' ((by fun_prop : Continuous fun ζ : CSp (n + 1) ↦
          (ζ.1 r).re ^ 2).aestronglyMeasurable.mul hGp_int.aestronglyMeasurable)
          (.of_forall fun ζ ↦ by
            dsimp only []; rw [norm_mul, Real.norm_eq_abs, abs_pow]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (by nlinarith [abs_coord_re_le_one r ζ, abs_nonneg (ζ.1 r).re]))
      have hi2 : Integrable (fun ζ ↦ (ζ.1 r).im ^ 2 * G ζ ^ p) σ :=
        hGp_int.norm.mono' ((by fun_prop : Continuous fun ζ : CSp (n + 1) ↦
          (ζ.1 r).im ^ 2).aestronglyMeasurable.mul hGp_int.aestronglyMeasurable)
          (.of_forall fun ζ ↦ by
            dsimp only []; rw [norm_mul, Real.norm_eq_abs, abs_pow]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (by nlinarith [abs_coord_im_le_one r ζ, abs_nonneg (ζ.1 r).im]))
      rw [show (fun ζ ↦ ((ζ.1 r).re ^ 2 + (ζ.1 r).im ^ 2) * G ζ ^ p) =
          fun ζ ↦ (ζ.1 r).re ^ 2 * G ζ ^ p + (ζ.1 r).im ^ 2 * G ζ ^ p from
        funext fun ζ ↦ by ring, integral_add hi1 hi2]; linarith
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hterm r
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← integral_finsetSum Finset.univ fun r _ ↦ hi_sq r]
      at hsum
    have hsq1 (ζ : CSp (n + 1)) :
        ∑ r : Fin (n + 1), ((ζ.1 r).re ^ 2 + (ζ.1 r).im ^ 2) * G ζ ^ p = G ζ ^ p := by
      rw [← Finset.sum_mul]
      have h1 : ∑ r : Fin (n + 1), ((ζ.1 r).re ^ 2 + (ζ.1 r).im ^ 2) = 1 := by
        have hs := norm_eq_of_mem_sphere ζ
        rw [PiLp.norm_eq_of_L2] at hs
        have hsq := congrArg (· ^ 2) hs
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
        refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hsq
        rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      rw [h1, one_mul]
    simp_rw [hsq1] at hsum; dsimp only [secondVarForm]; linarith
  have hQ_nonpos : secondVarForm n d G ≤ 0 := nonpos_of_mul_nonpos_left hsum_le hA_pos
  have hzero_ne (q : {r : ℕ × ℕ // r.1 ≤ r.2}) (hq : (q.1.1, q.1.2) ≠ (0, 0))
      (e : C(CSp (n + 1), ℝ)) (he : e ∈ MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) q) :
      ∫ ζ, G ζ * e ζ ∂σ = 0 := by
    by_cases he0 : e = 0
    · subst he0; simp
    · have hnp : 0 < ∫ ζ, e ζ ^ 2 ∂σ := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _)
        (Ne.symm fun hz ↦ he0 <| by
          have hEq := ((e.continuous.pow 2).ae_eq_iff_eq σ continuous_const).mp
            ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
              ((e.continuous.pow 2).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))).mp hz)
          ext ζ; exact sq_eq_zero_iff.mp (congrFun hEq ζ))
      let a := Real.sqrt (∫ ζ, e ζ ^ 2 ∂σ); have ha := Real.sqrt_pos.mpr hnp
      have hnorm : ∫ ζ, (a⁻¹ • e) ζ ^ 2 ∂σ = 1 := by
        rw [show (fun ζ ↦ (a⁻¹ • e) ζ ^ 2) = fun ζ ↦ (a ^ 2)⁻¹ * e ζ ^ 2 from funext fun ζ ↦ by
          simp [mul_pow, inv_pow], integral_const_mul, Real.sq_sqrt hnp.le, inv_mul_cancel₀ hnp.ne']
      have h1 : ∫ ζ, G ζ * (a⁻¹ • e) ζ ∂σ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right
          ((spectralPositivity_secondVariation hd0 hdQ hG_mem (Submodule.smul_mem _ _ he)
            hnorm).trans hQ_nonpos) (secondVarEigenvalue_pos hd0 hdQ hq)) (sq_nonneg _))
      rw [show ∫ ζ, G ζ * (a⁻¹ • e) ζ ∂σ = a⁻¹ * ∫ ζ, G ζ * e ζ ∂σ by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by simp; ring)] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero ha.ne')
  have hvol : 0 < σ.real Set.univ := by
    rw [Measure.real_def]; refine ENNReal.toReal_pos ?_ (measure_ne_top σ _)
    dsimp only [σ]; rw [Measure.toSphere_apply_univ]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℂ (Fin (n + 1))) zero_lt_one).ne'
  have hG1 : Integrable G σ := (hG_mem.mono_exponent (by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp1.le)).integrable le_rfl
  have hintG_pos : 0 < ∫ ζ, G ζ ∂σ := lt_of_le_of_ne (integral_nonneg_of_ae hG_nonneg)
    (Ne.symm fun hz ↦ hG_nz ((integral_eq_zero_iff_of_nonneg_ae hG_nonneg hG1).mp hz))
  let c := (∫ ζ, G ζ ∂σ) / σ.real Set.univ
  refine ⟨c, div_pos hintG_pos hvol, ?_⟩
  have hH_zero : (fun ζ ↦ G ζ - c) =ᵐ[σ] 0 :=
    ae_eq_zero_of_forall_integral_realFolded_eq_zero hd0 hdQ
      (hG_mem.sub (memLp_const c)) fun q e he ↦ by
        have hsub : ∫ ζ, (G ζ - c) * e ζ ∂σ = ∫ ζ, G ζ * e ζ ∂σ - c * ∫ ζ, e ζ ∂σ := by
          obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn e.continuous.continuousOn
          have hGe : Integrable (fun ζ ↦ G ζ * e ζ) σ :=
            (hG1.norm.mul_const B).mono' (hG_mem.aestronglyMeasurable.mul
              e.continuous.aestronglyMeasurable) (.of_forall fun ζ ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (hB ζ trivial) (norm_nonneg _))
          rw [show (fun ζ ↦ (G ζ - c) * e ζ) = fun ζ ↦ G ζ * e ζ - c * e ζ from
              funext fun ζ ↦ by ring,
            integral_sub hGe ((e.continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).const_mul c), integral_const_mul]
        rw [hsub]
        by_cases hq : (q.1.1, q.1.2) = (0, 0)
        · have hq0 : q = ⟨(0, 0), le_rfl⟩ :=
            Subtype.ext (Prod.ext (Prod.mk.inj hq).1 (Prod.mk.inj hq).2)
          subst hq0; rw [MvPolynomial.realFoldedBiharmonicSubmodule_zero_zero] at he
          rcases Submodule.mem_span_singleton.mp he with ⟨a, rfl⟩
          simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one,
            integral_mul_const, integral_const, c]
          field_simp [hvol.ne']; ring
        · have he0 : ∫ ζ, e ζ ∂σ = 0 := by
            have h1_mem : (1 : C(CSp (n + 1), ℝ)) ∈
                MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) ⟨(0, 0), le_rfl⟩ := by
              rw [MvPolynomial.realFoldedBiharmonicSubmodule_zero_zero]
              exact Submodule.subset_span (Set.mem_singleton _)
            let eLp : Lp ℝ 2 (CVol (n + 1)) := ContinuousMap.toLp 2 (CVol (n + 1)) ℝ e
            let oneLp : Lp ℝ 2 (CVol (n + 1)) := ContinuousMap.toLp 2 (CVol (n + 1)) ℝ 1
            have horth : inner ℝ eLp oneLp = 0 :=
              MvPolynomial.orthogonalFamily_realFoldedBiharmonicLpSubmodule (n + 1)
                (show q ≠ ⟨(0, 0), le_rfl⟩ from fun h ↦ hq (by rw [h]))
                ⟨eLp, ⟨e, he, rfl⟩⟩ ⟨oneLp, ⟨1, h1_mem, rfl⟩⟩
            rw [L2.inner_def] at horth
            refine (integral_congr_ae ?_).trans horth
            filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := CVol (n + 1)) (𝕜 := ℝ) e,
              ContinuousMap.coeFn_toLp (p := 2) (μ := CVol (n + 1)) (𝕜 := ℝ)
                (1 : C(CSp (n + 1), ℝ))] with ζ h1 h2
            dsimp only [eLp, oneLp]; rw [h1, h2]; simp
          rw [hzero_ne q hq e he, he0, mul_zero, sub_self]
  filter_upwards [hH_zero] with ζ hζ; exact sub_eq_zero.mp hζ

end SecondVariationRigidity

end PaperLib.SharpHLS
