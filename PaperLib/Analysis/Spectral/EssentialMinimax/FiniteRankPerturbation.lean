/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.EssentialMinimax.UpperMinimax
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Spectrum

/-!
# Finite-Rank Perturbation Eigenvalue Bounds Above and Below Essential Spectrum

Finite-rank stability of Courant--Fischer--Weyl minimax values and the combined Reed--Simon IV
(p. 85) discrete eigenvalue multiplicity bound `eigenvalueCountBelow (T + V) +
eigenvalueCountAbove (T + V) ≤ finrank (range V)` when `T` has no spectrum outside
`[essentialInf T, essentialSup T]`.

## Main declarations

* `ContinuousLinearMap.courantMinimax_add_eq_essentialInf_of_finrank_range_le`
* `ContinuousLinearMap.eigenvalueCountBelow_add_le_finrank_range`
* `ContinuousLinearMap.courantMax_add_eq_essentialSup_of_finrank_range_le`
* `ContinuousLinearMap.eigenvalueCountAbove_add_le_finrank_range`
* `ContinuousLinearMap.eigenvalueCountBelow_add_eigenvalueCountAbove_le_finrank_range`
-/

public section

noncomputable section

open Filter Set Submodule Function
open scoped Topology ENNReal NNReal InnerProductSpace

namespace ContinuousLinearMap

section FiniteRankBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma mem_ker_of_mem_orthogonal_range_selfAdjoint {V : H →L[ℂ] H}
    (hV : IsSelfAdjoint V) {x : H} (hx : x ∈ (LinearMap.range (V : H →ₗ[ℂ] H))ᗮ) :
    V x = 0 := by
  have hinner : ⟪V x, V x⟫_ℂ = 0 := by
    have hsym : ⟪V (V x), x⟫_ℂ = ⟪V x, V x⟫_ℂ := (isSelfAdjoint_iff_isSymmetric.mp hV) (V x) x
    have h0 : ⟪V (V x), x⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hx (V (V x)) ⟨V x, rfl⟩
    exact hsym.symm.trans h0
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp hinner

private lemma eigenvalueCountBelow_eq_of_eq {T₁ T₂ : H →L[ℂ] H}
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) (heq : T₁ = T₂) :
    eigenvalueCountBelow T₁ h₁ = eigenvalueCountBelow T₂ h₂ := by
  subst heq; rfl

/-- **Finite-rank lower stability of `courantMinimax`**: if `V` is self-adjoint of rank at most `r`
and `essentialInf T ≤ rayleighInf T`, then `courantMinimax (T + V) r = essentialInf (T + V)`. -/
theorem courantMinimax_add_eq_essentialInf_of_finrank_range_le (hH : ¬ FiniteDimensional ℂ H)
    {T V : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V)
    (hVfin : (V : H →ₗ[ℂ] H).HasFiniteRange)
    (hTlow : essentialInf T ≤ rayleighInf T) {r : ℕ}
    (hr : Module.finrank ℂ (LinearMap.range (V : H →ₗ[ℂ] H)) ≤ r) :
    courantMinimax (T + V) r = essentialInf (T + V) := by
  have hTV : IsSelfAdjoint (T + V) := hT.add hV
  have hVcomp : IsCompactOperator V := hVfin.isCompactOperator
  have hess : essentialInf (T + V) = essentialInf T :=
    essentialInf_add_of_isCompactOperator T hVcomp
  have : FiniteDimensional ℂ (LinearMap.range (V : H →ₗ[ℂ] H)) := .of_fg hVfin
  refine le_antisymm (courantMinimax_le_essentialInf hH hTV r) ?_
  rw [hess]
  have hne : (LinearMap.range (V : H →ₗ[ℂ] H))ᗮ ≠ ⊥ := by
    have : CompleteSpace (LinearMap.range (V : H →ₗ[ℂ] H)) := FiniteDimensional.completeSpace ℂ _
    intro hbot
    have hc := Submodule.isCompl_orthogonal (K := LinearMap.range (V : H →ₗ[ℂ] H))
    have htop : LinearMap.range (V : H →ₗ[ℂ] H) = ⊤ := by
      rw [hbot] at hc; simpa using hc.codisjoint.eq_top
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ inferInstance
    exact hH (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := H)))
  have hsub : essentialInf T ≤ subspaceRayleighInf (T + V)
      (LinearMap.range (V : H →ₗ[ℂ] H))ᗮ := by
    refine le_subspaceRayleighInf hne fun x hx hx1 ↦ ?_
    have hVx := mem_ker_of_mem_orthogonal_range_selfAdjoint hV hx
    have heq : (T + V) x = T x := by simp [hVx]
    rw [heq]
    exact hTlow.trans (rayleighInf_le_re_inner T hx1)
  exact hsub.trans (le_courantMinimax_of_subspace (T + V) inferInstance hr)

/-- **Finite-rank bound below `essentialInf`**: if `V` is finite-rank self-adjoint and
`essentialInf T ≤ rayleighInf T`, then `eigenvalueCountBelow (T + V) ≤ rank V`. -/
theorem eigenvalueCountBelow_add_le_finrank_range (hH : ¬ FiniteDimensional ℂ H)
    {T V : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V)
    (hVfin : (V : H →ₗ[ℂ] H).HasFiniteRange) (hTlow : essentialInf T ≤ rayleighInf T) :
    eigenvalueCountBelow (T + V) (hT.add hV) ≤
      (Module.finrank ℂ (LinearMap.range (V : H →ₗ[ℂ] H)) : ℕ∞) :=
  eigenvalueCountBelow_le_of_courantMinimax_eq hH (hT.add hV)
    (courantMinimax_add_eq_essentialInf_of_finrank_range_le hH hT hV hVfin hTlow le_rfl)

omit [CompleteSpace H] in
private lemma range_neg_eq (V : H →L[ℂ] H) :
    LinearMap.range ((-V : H →L[ℂ] H) : H →ₗ[ℂ] H) = LinearMap.range (V : H →ₗ[ℂ] H) := by
  ext y
  simp only [LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩⟩

omit [CompleteSpace H] in
private lemma hasFiniteRange_neg {V : H →L[ℂ] H} (hV : (V : H →ₗ[ℂ] H).HasFiniteRange) :
    ((-V : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range, range_neg_eq]
  exact LinearMap.hasFiniteRange_iff_range.mp hV

/-- **Finite-rank upper stability of `courantMax`**: if `V` is self-adjoint of rank at most `r`
and `rayleighSup T ≤ essentialSup T`, then `courantMax (T + V) r = essentialSup (T + V)`. -/
theorem courantMax_add_eq_essentialSup_of_finrank_range_le (hH : ¬ FiniteDimensional ℂ H)
    {T V : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V)
    (hVfin : (V : H →ₗ[ℂ] H).HasFiniteRange)
    (hThi : rayleighSup T ≤ essentialSup T) {r : ℕ}
    (hr : Module.finrank ℂ (LinearMap.range (V : H →ₗ[ℂ] H)) ≤ r) :
    courantMax (T + V) r = essentialSup (T + V) := by
  have hlow : essentialInf (-T) ≤ rayleighInf (-T) := by
    rw [essentialInf_neg, rayleighInf_neg]; linarith
  have hdim_eq : Module.finrank ℂ (LinearMap.range ((-V : H →L[ℂ] H) : H →ₗ[ℂ] H)) =
      Module.finrank ℂ (LinearMap.range (V : H →ₗ[ℂ] H)) :=
    congrArg (fun S : Submodule ℂ H ↦ Module.finrank ℂ S) (range_neg_eq V)
  have hcm := courantMinimax_add_eq_essentialInf_of_finrank_range_le hH hT.neg hV.neg
    (hasFiniteRange_neg hVfin) hlow (hdim_eq.symm ▸ hr)
  rw [courantMax_def, show -(T + V) = -T + -V from neg_add T V, hcm,
    show essentialInf (-T + -V) = essentialInf (-(T + V)) from
      congrArg essentialInf (neg_add T V).symm, essentialInf_neg, neg_neg]

/-- **Finite-rank bound above `essentialSup`**: if `V` is finite-rank self-adjoint and
`rayleighSup T ≤ essentialSup T`, then `eigenvalueCountAbove (T + V) ≤ rank V`. -/
theorem eigenvalueCountAbove_add_le_finrank_range (hH : ¬ FiniteDimensional ℂ H)
    {T V : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V)
    (hVfin : (V : H →ₗ[ℂ] H).HasFiniteRange) (hThi : rayleighSup T ≤ essentialSup T) :
    eigenvalueCountAbove (T + V) (hT.add hV) ≤
      (Module.finrank ℂ (LinearMap.range (V : H →ₗ[ℂ] H)) : ℕ∞) := by
  have hlow : essentialInf (-T) ≤ rayleighInf (-T) := by
    rw [essentialInf_neg, rayleighInf_neg]; linarith
  have hle := eigenvalueCountBelow_add_le_finrank_range hH hT.neg hV.neg
    (hasFiniteRange_neg hVfin) hlow
  have heq : eigenvalueCountAbove (T + V) (hT.add hV) =
      eigenvalueCountBelow (-T + -V) (hT.neg.add hV.neg) := by
    rw [eigenvalueCountAbove_def]
    exact eigenvalueCountBelow_eq_of_eq (hT.add hV).neg (hT.neg.add hV.neg) (neg_add T V)
  rw [heq, ← range_neg_eq V]; exact hle

private lemma opNorm_sub_center_le_half_diam {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hH : ¬ FiniteDimensional ℂ H) (hTlow : essentialInf T ≤ rayleighInf T)
    (hThi : rayleighSup T ≤ essentialSup T) :
    ‖T - (((essentialInf T + essentialSup T) / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)‖ ≤
      (essentialSup T - essentialInf T) / 2 := by
  let c : ℝ := (essentialInf T + essentialSup T) / 2
  let R : ℝ := (essentialSup T - essentialInf T) / 2
  let S : H →L[ℂ] H := T - (c : ℂ) • (1 : H →L[ℂ] H)
  have hinf_sup : essentialInf T ≤ essentialSup T :=
    (isLeast_realEssentialSpectrum_essentialInf hH hT).2
      (isGreatest_realEssentialSpectrum_essentialSup hH hT).1
  have hR_nn : 0 ≤ R := by dsimp [R]; linarith
  have hS : IsSelfAdjoint S := by
    rw [isSelfAdjoint_iff, star_sub, hT.star_eq, star_smul, star_one, Complex.star_def,
      Complex.conj_ofReal]
  have hS_bound : ∀ v : H, |(⟪S v, v⟫_ℂ).re| ≤ R * ‖v‖ ^ 2 := fun v ↦ by
    have hlo : essentialInf T * ‖v‖ ^ 2 ≤ (⟪T v, v⟫_ℂ).re :=
      (mul_le_mul_of_nonneg_right hTlow (sq_nonneg _)).trans
        (rayleighInf_mul_norm_sq_le_re_inner T v)
    have hhi : (⟪T v, v⟫_ℂ).re ≤ essentialSup T * ‖v‖ ^ 2 :=
      (re_inner_le_rayleighSup_mul_norm_sq T v).trans
        (mul_le_mul_of_nonneg_right hThi (sq_nonneg _))
    have hre : (⟪S v, v⟫_ℂ).re = (⟪T v, v⟫_ℂ).re - c * ‖v‖ ^ 2 := by
      simp only [S, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hre]; exact abs_le.mpr ⟨by dsimp [c, R]; linarith, by dsimp [c, R]; linarith⟩
  refine ContinuousLinearMap.opNorm_le_bound S hR_nn fun x ↦ ?_
  by_cases hSx : S x = 0
  · rw [hSx, norm_zero]; exact mul_nonneg hR_nn (norm_nonneg x)
  · have hx0 : x ≠ 0 := fun hx ↦ hSx (by simp [hx])
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hSxpos : 0 < ‖S x‖ := norm_pos_iff.mpr hSx
    let t : ℝ := ‖x‖ / ‖S x‖
    have ht_nn : 0 ≤ t := div_nonneg hxpos.le hSxpos.le
    let u : H := (t : ℂ) • S x
    have hu_norm : ‖u‖ = ‖x‖ := by
      dsimp only [u]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
      dsimp only [t]; exact div_mul_cancel₀ _ hSxpos.ne'
    have hsym : (⟪S u, x⟫_ℂ).re = (⟪S x, u⟫_ℂ).re := by
      have hs : ⟪S u, x⟫_ℂ = ⟪u, S x⟫_ℂ := (isSelfAdjoint_iff_isSymmetric.mp hS) u x
      rw [hs, ← inner_conj_symm, Complex.conj_re]
    have hdiff : (⟪S (x + u), x + u⟫_ℂ).re - (⟪S (x - u), x - u⟫_ℂ).re =
        4 * (⟪S x, u⟫_ℂ).re := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        Complex.add_re, Complex.sub_re]
      linarith
    have hinner_val : (⟪S x, u⟫_ℂ).re = ‖x‖ * ‖S x‖ := by
      change (⟪S x, (t : ℂ) • S x⟫_ℂ).re = ‖x‖ * ‖S x‖
      rw [inner_smul_right, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
      dsimp only [t]; field_simp [hSxpos.ne']
    have hpara : ‖x + u‖ ^ 2 + ‖x - u‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
      have hp := parallelogram_law_with_norm ℂ x u
      rw [hu_norm] at hp; linarith [sq (‖x + u‖), sq (‖x - u‖), sq (‖x‖)]
    have hbd1 := (abs_le.mp (hS_bound (x + u))).2
    have hbd2 := (abs_le.mp (hS_bound (x - u))).1
    have hcomb : 4 * (‖x‖ * ‖S x‖) ≤ 4 * (R * ‖x‖ ^ 2) := by
      calc 4 * (‖x‖ * ‖S x‖)
          = (⟪S (x + u), x + u⟫_ℂ).re - (⟪S (x - u), x - u⟫_ℂ).re := by
              rw [hdiff, hinner_val]
        _ ≤ R * ‖x + u‖ ^ 2 + R * ‖x - u‖ ^ 2 := by linarith
        _ = R * (‖x + u‖ ^ 2 + ‖x - u‖ ^ 2) := by ring
        _ = 4 * (R * ‖x‖ ^ 2) := by rw [hpara]; ring
    have hmul : ‖x‖ * ‖S x‖ ≤ ‖x‖ * (R * ‖x‖) := by
      linarith [show R * ‖x‖ ^ 2 = ‖x‖ * (R * ‖x‖) by ring]
    exact le_of_mul_le_mul_left hmul hxpos

omit [CompleteSpace H] in
private lemma neg_mem_spec_of_mem {T : H →L[ℂ] H} {z : ℂ} :
    -z ∈ spectrum ℂ (-T) ↔ z ∈ spectrum ℂ T := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, neg_smul, sub_neg_eq_add]
  rw [show -(z • (1 : H →L[ℂ] H)) + T = -(z • 1 - T) by abel, IsUnit.neg_iff]

omit [CompleteSpace H] in
private lemma ker_neg_sub_eq_sub_neg (T : H →L[ℂ] H) (μ : ℝ) :
    (-T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker =
      (T - ((-μ : ℝ) : ℂ) • (1 : H →L[ℂ] H)).ker := by
  have heq : (-T - (μ : ℂ) • (1 : H →L[ℂ] H)) =
      -(T - ((-μ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
    ext x; simp [Complex.ofReal_neg, neg_smul, sub_neg_eq_add]; abel
  rw [heq]; ext x; simp only [LinearMap.mem_ker]
  change -((T - ((-μ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) x) = 0 ↔ _
  exact neg_eq_zero

private lemma eigenvalueCountBelow_eq_finrank_spectralSubspaceBelow_of_finite
    (hH : ¬ FiniteDimensional ℂ H) {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) {k : ℕ}
    (hk : eigenvalueCountBelow S hS = (k : ℕ∞)) :
    ∃ a : ℝ, a < essentialInf S ∧ k ≤ Module.finrank ℂ (spectralSubspaceBelow S hS a) := by
  have hs : (discreteEigenvaluesBelow S).Finite := by
    by_contra hinf
    exact ENat.natCast_ne_top k
      (hk.symm.trans ((eigenvalueCountBelow_eq_top_iff_infinite hH hS).mpr hinf))
  let a : ℝ := if hne : hs.toFinset.Nonempty then
      (hs.toFinset.max' hne + essentialInf S) / 2 else essentialInf S - 1
  have ha_lt : a < essentialInf S := by
    dsimp only [a]; split_ifs with hne
    · linarith [(mem_discreteEigenvaluesBelow_iff.mp (hs.mem_toFinset.mp
        (Finset.max'_mem _ hne))).2]
    · linarith
  refine ⟨a, ha_lt, ?_⟩
  have heq : eigenvalueCountBelow S hS =
      (Module.finrank ℂ (spectralSubspaceBelow S hS a) : ℕ∞) := by
    refine le_antisymm ?_ (finrank_spectralSubspaceBelow_le_eigenvalueCountBelow S hS ha_lt)
    rw [eigenvalueCountBelow_def]; refine iSup_le fun ⟨x, hx⟩ ↦ Nat.cast_le.mpr ?_
    have hgap : ∀ μ ∈ realEssentialSpectrum S, x < μ := fun μ hμ ↦
      hx.trans_le ((isLeast_realEssentialSpectrum_essentialInf hH hS).2 hμ)
    have hgap_a : ∀ μ ∈ realEssentialSpectrum S, a < μ := fun μ hμ ↦
      ha_lt.trans_le ((isLeast_realEssentialSpectrum_essentialInf hH hS).2 hμ)
    have hfinxa : (realSpectrum S ∩ Set.Iio x).Finite :=
      (finite_realSpectrum_inter_Iic_of_forall_lt hS hgap).subset
        (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
    have hfina : (realSpectrum S ∩ Set.Iio a).Finite :=
      (finite_realSpectrum_inter_Iic_of_forall_lt hS hgap_a).subset
        (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
    rw [finrank_spectralSubspaceBelow_eq_sum_finrank_ker hS hgap hfinxa,
      finrank_spectralSubspaceBelow_eq_sum_finrank_ker hS hgap_a hfina]
    refine Finset.sum_le_sum_of_subset fun μ hμ ↦ ?_
    rw [Set.Finite.mem_toFinset] at hμ ⊢
    have hdisc : μ ∈ hs.toFinset := hs.mem_toFinset.mpr (by
      rw [mem_discreteEigenvaluesBelow_iff, mem_realDiscreteSpectrum_iff, mem_discreteSpectrum_iff]
      exact ⟨⟨mem_realSpectrum_iff.mp hμ.1, fun hess ↦ not_lt.mpr (Set.mem_Iio.mp hμ.2).le
        (hx.trans_le ((isLeast_realEssentialSpectrum_essentialInf hH hS).2
          (mem_realEssentialSpectrum_iff.mpr hess)))⟩, hμ.2.trans hx⟩)
    have hne : hs.toFinset.Nonempty := ⟨μ, hdisc⟩
    have hmax := Finset.le_max' hs.toFinset μ hdisc
    have hmax_lt := (mem_discreteEigenvaluesBelow_iff.mp (hs.mem_toFinset.mp
      (Finset.max'_mem hs.toFinset hne))).2
    exact ⟨hμ.1, Set.mem_Iio.mpr (by dsimp [a]; simp only [hne, ↓reduceDIte]; linarith)⟩
  rw [hk] at heq; exact (Nat.cast_inj.mp heq).le

private lemma eigenvalueCountAbove_eq_finrank_spectralSubspaceAbove_of_finite
    (hH : ¬ FiniteDimensional ℂ H) {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) {k : ℕ}
    (hk : eigenvalueCountAbove S hS = (k : ℕ∞)) :
    ∃ b : ℝ, essentialSup S < b ∧ k ≤ Module.finrank ℂ (spectralSubspaceAbove S hS b) := by
  have hs : (discreteEigenvaluesAbove S).Finite := by
    by_contra hinf
    have hinf' : (discreteEigenvaluesBelow (-S)).Infinite := by
      rw [discreteEigenvaluesBelow_neg]
      exact Set.Infinite.image neg_injective.injOn hinf
    have htop := (eigenvalueCountBelow_eq_top_iff_infinite hH hS.neg).mpr hinf'
    rw [← eigenvalueCountAbove_def S hS] at htop
    exact ENat.natCast_ne_top k (hk.symm.trans htop)
  let b : ℝ := if hne : hs.toFinset.Nonempty then
      (hs.toFinset.min' hne + essentialSup S) / 2 else essentialSup S + 1
  have hb_gt : essentialSup S < b := by
    dsimp only [b]; split_ifs with hne
    · linarith [(mem_discreteEigenvaluesAbove_iff.mp (hs.mem_toFinset.mp
        (Finset.min'_mem _ hne))).2]
    · linarith
  refine ⟨b, hb_gt, ?_⟩
  have hfin_above := finiteDimensional_spectralSubspaceAbove_of_essentialSup_lt hH hS hb_gt
  by_contra hlt; push Not at hlt
  have heq : eigenvalueCountAbove S hS ≤
      (Module.finrank ℂ (spectralSubspaceAbove S hS b) : ℕ∞) := by
    have hsum : ∀ x, essentialSup S < x →
        Module.finrank ℂ (spectralSubspaceAbove S hS x) ≤
          Module.finrank ℂ (spectralSubspaceAbove S hS b) := by
      intro x hx
      have hsub : spectralSubspaceAbove S hS x ≤ spectralSubspaceAbove S hS b := by
        have hmono : ∀ y ∈ realSpectrum S, x < y → b < y := fun y hy hxy ↦ by
          have hdisc : y ∈ hs.toFinset := hs.mem_toFinset.mpr (by
            rw [mem_discreteEigenvaluesAbove_iff, mem_realDiscreteSpectrum_iff,
              mem_discreteSpectrum_iff]
            exact ⟨⟨mem_realSpectrum_iff.mp hy, fun hess ↦ not_lt.mpr
              ((isGreatest_realEssentialSpectrum_essentialSup hH hS).2
                (mem_realEssentialSpectrum_iff.mpr hess)) (hx.trans hxy)⟩,
              hx.trans hxy⟩)
          have hne : hs.toFinset.Nonempty := ⟨y, hdisc⟩
          have hmin := Finset.min'_le hs.toFinset y hdisc
          dsimp [b]; simp only [hne, ↓reduceDIte]; linarith
        have := hS.isStarNormal
        intro v hv
        have hproj_sub : (S.realSpectralPVM hS).proj (Set.Ioi x) measurableSet_Ioi =
            (S.realSpectralPVM hS).proj (Set.Ioi x ∩ Set.Ioi b)
              (measurableSet_Ioi.inter measurableSet_Ioi) := by
          rw [realSpectralPVM_proj S hS _ measurableSet_Ioi,
            realSpectralPVM_proj S hS _ (measurableSet_Ioi.inter measurableSet_Ioi)]
          refine S.spectralPVM.proj_congr ?_ _ _
          ext z; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi]
          have hz : (z : ℂ).re ∈ realSpectrum S := by
            rw [mem_realSpectrum_iff, ← hS.mem_spectrum_eq_re z.2]; exact z.2
          exact ⟨fun h1 ↦ ⟨h1, hmono _ hz h1⟩, fun h1 ↦ h1.1⟩
        rw [spectralSubspaceAbove_def, hproj_sub] at hv
        rw [spectralSubspaceAbove_def]
        exact (S.realSpectralPVM hS).range_proj_mono Set.inter_subset_right
          (measurableSet_Ioi.inter measurableSet_Ioi) measurableSet_Ioi hv
      exact Submodule.finrank_mono hsub
    rw [eigenvalueCountAbove_def, eigenvalueCountBelow_def]; refine iSup_le fun ⟨x, hx⟩ ↦ ?_
    have hx' : essentialSup S < -x := by rw [essentialInf_neg] at hx; linarith
    have hgap_neg : ∀ μ ∈ realEssentialSpectrum (-S), x < μ := fun μ hμ ↦
      hx.trans_le ((isLeast_realEssentialSpectrum_essentialInf hH hS.neg).2 hμ)
    have hfin_neg : (realSpectrum (-S) ∩ Set.Iio x).Finite :=
      (finite_realSpectrum_inter_Iic_of_forall_lt hS.neg hgap_neg).subset
        (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
    have hfin_pos : (realSpectrum S ∩ Set.Ioi (-x)).Finite := by
      refine Set.Finite.of_finite_image (f := Neg.neg) ?_ neg_injective.injOn
      refine hfin_neg.subset fun μ ⟨y, hy, hyx⟩ ↦ ?_
      rw [← hyx]
      exact ⟨mem_realSpectrum_iff.mpr (by
          rw [Complex.ofReal_neg]
          exact neg_mem_spec_of_mem.mpr (mem_realSpectrum_iff.mp hy.1)),
        Set.mem_Iio.mpr (by linarith [Set.mem_Ioi.mp hy.2])⟩
    have heq_dim : Module.finrank ℂ (spectralSubspaceBelow (-S) hS.neg x) =
        Module.finrank ℂ (spectralSubspaceAbove S hS (-x)) := by
      rw [finrank_spectralSubspaceBelow_eq_sum_finrank_ker hS.neg hgap_neg hfin_neg,
        finrank_spectralSubspaceAbove_eq_sum_finrank_ker hH hS hx' hfin_pos]
      refine Finset.sum_bij (fun μ _ ↦ -μ) (fun μ hμ ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun μ hμ ↦ ⟨-μ, ?_, neg_neg μ⟩) (fun μ _ ↦ ?_)
      · rw [Set.Finite.mem_toFinset] at hμ ⊢
        refine ⟨?_, Set.mem_Ioi.mpr (by linarith [Set.mem_Iio.mp hμ.2])⟩
        have h := mem_realSpectrum_iff.mp hμ.1
        have h2 : -((-μ : ℝ) : ℂ) ∈ spectrum ℂ (-S) := by simpa [Complex.ofReal_neg] using h
        exact mem_realSpectrum_iff.mpr (neg_mem_spec_of_mem.mp h2)
      · rw [Set.Finite.mem_toFinset] at hμ ⊢
        exact ⟨mem_realSpectrum_iff.mpr (by
            rw [Complex.ofReal_neg]
            exact neg_mem_spec_of_mem.mpr (mem_realSpectrum_iff.mp hμ.1)),
          Set.mem_Iio.mpr (by linarith [Set.mem_Ioi.mp hμ.2])⟩
      · rw [ker_neg_sub_eq_sub_neg]
    rw [heq_dim]; exact Nat.cast_le.mpr (hsum (-x) hx')
  rw [hk] at heq; exact not_lt.mpr (Nat.cast_le.mp heq) hlt

omit [CompleteSpace H] in
private lemma norm_sq_sub_smul_gt_of_lt_re_inner {S : H →L[ℂ] H} {c R a : ℝ}
    (hR_nn : 0 ≤ R) (hgap_R : R < c - a) {x : H} (hx0 : x ≠ 0)
    (hlt : (⟪S x, x⟫_ℂ).re < a * ‖x‖ ^ 2) :
    R ^ 2 * ‖x‖ ^ 2 < ‖(S - (c : ℂ) • (1 : H →L[ℂ] H)) x‖ ^ 2 := by
  have hre : (⟪(S - (c : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ).re =
      (⟪S x, x⟫_ℂ).re - c * ‖x‖ ^ 2 := by
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hgap : R * ‖x‖ < ‖(S - (c : ℂ) • (1 : H →L[ℂ] H)) x‖ := by
    have hpos : (c - a) * ‖x‖ ^ 2 > R * ‖x‖ ^ 2 := by
      have : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      nlinarith
    have hcs : -(⟪(S - (c : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ).re ≤
        ‖(S - (c : ℂ) • (1 : H →L[ℂ] H)) x‖ * ‖x‖ :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    exact lt_of_mul_lt_mul_right (by linarith : R * ‖x‖ * ‖x‖ <
      ‖(S - (c : ℂ) • (1 : H →L[ℂ] H)) x‖ * ‖x‖) (norm_nonneg x)
  have hpow := pow_lt_pow_left₀ hgap (mul_nonneg hR_nn (norm_nonneg x)) (by norm_num : 2 ≠ 0)
  linarith [show (R * ‖x‖) ^ 2 = R ^ 2 * ‖x‖ ^ 2 by ring]

omit [CompleteSpace H] in
private lemma norm_sq_sub_smul_gt_of_re_inner_gt {S : H →L[ℂ] H} {c R b : ℝ}
    (hR_nn : 0 ≤ R) (hgap_R : R < b - c) {x : H} (hx0 : x ≠ 0)
    (hgt : b * ‖x‖ ^ 2 < (⟪S x, x⟫_ℂ).re) :
    R ^ 2 * ‖x‖ ^ 2 < ‖(S - (c : ℂ) • (1 : H →L[ℂ] H)) x‖ ^ 2 := by
  have hre : (⟪(S - (c : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ).re =
      (⟪S x, x⟫_ℂ).re - c * ‖x‖ ^ 2 := by
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hgap : R * ‖x‖ < ‖(S - (c : ℂ) • (1 : H →L[ℂ] H)) x‖ := by
    have hpos : (b - c) * ‖x‖ ^ 2 > R * ‖x‖ ^ 2 := by
      have : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      nlinarith
    have hcs : (⟪(S - (c : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ).re ≤
        ‖(S - (c : ℂ) • (1 : H →L[ℂ] H)) x‖ * ‖x‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    exact lt_of_mul_lt_mul_right (by linarith : R * ‖x‖ * ‖x‖ <
      ‖(S - (c : ℂ) • (1 : H →L[ℂ] H)) x‖ * ‖x‖) (norm_nonneg x)
  have hpow := pow_lt_pow_left₀ hgap (mul_nonneg hR_nn (norm_nonneg x)) (by norm_num : 2 ≠ 0)
  linarith [show (R * ‖x‖) ^ 2 = R ^ 2 * ‖x‖ ^ 2 by ring]

/-- **Combined finite-rank bound (Reed--Simon IV, p. 85)**: if `T, V` are self-adjoint on an
infinite-dimensional Hilbert space, `V` has finite rank, and
`essentialInf T ≤ rayleighInf T` and `rayleighSup T ≤ essentialSup T` (i.e. `T` has no spectrum
outside `[essentialInf T, essentialSup T]`), then the total number of discrete eigenvalues of
`T + V` outside `[essentialInf (T + V), essentialSup (T + V)]` (counting multiplicities) is at
most `rank V`: `eigenvalueCountBelow (T + V) + eigenvalueCountAbove (T + V) ≤ rank V`. -/
theorem eigenvalueCountBelow_add_eigenvalueCountAbove_le_finrank_range
    (hH : ¬ FiniteDimensional ℂ H) {T V : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V) (hVfin : (V : H →ₗ[ℂ] H).HasFiniteRange)
    (hTlow : essentialInf T ≤ rayleighInf T) (hThi : rayleighSup T ≤ essentialSup T) :
    eigenvalueCountBelow (T + V) (hT.add hV) + eigenvalueCountAbove (T + V) (hT.add hV) ≤
      (Module.finrank ℂ (LinearMap.range (V : H →ₗ[ℂ] H)) : ℕ∞) := by
  have hTV : IsSelfAdjoint (T + V) := hT.add hV
  have hlt1 := eigenvalueCountBelow_add_le_finrank_range hH hT hV hVfin hTlow
  have hlt2 := eigenvalueCountAbove_add_le_finrank_range hH hT hV hVfin hThi
  obtain ⟨k1, hk1⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hlt1)
  obtain ⟨k2, hk2⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hlt2)
  rw [← hk1, ← hk2, ← Nat.cast_add, Nat.cast_le]
  by_contra hgt; push Not at hgt
  obtain ⟨a, ha_lt, hk1_le⟩ :=
    eigenvalueCountBelow_eq_finrank_spectralSubspaceBelow_of_finite hH hTV hk1.symm
  obtain ⟨b, hb_gt, hk2_le⟩ :=
    eigenvalueCountAbove_eq_finrank_spectralSubspaceAbove_of_finite hH hTV hk2.symm
  let L1 := spectralSubspaceBelow (T + V) hTV a
  let L2 := spectralSubspaceAbove (T + V) hTV b
  have hL1_fd := finiteDimensional_spectralSubspaceBelow_of_lt_essentialInf hH hTV ha_lt
  have hL2_fd := finiteDimensional_spectralSubspaceAbove_of_essentialSup_lt hH hTV hb_gt
  have hL12_orth : ∀ u ∈ L1, ∀ v ∈ L2, ⟪u, v⟫_ℂ = 0 := fun u hu v hv ↦ by
    have hinf_le_sup : essentialInf (T + V) ≤ essentialSup (T + V) :=
      (isLeast_realEssentialSpectrum_essentialInf hH hTV).2
        (isGreatest_realEssentialSpectrum_essentialSup hH hTV).1
    have hle_le : L1 ≤ spectralSubspaceLE (T + V) hTV b :=
      (spectralSubspaceBelow_le_spectralSubspaceLE (T + V) hTV a).trans
        (spectralSubspaceLE_mono (T + V) hTV (by linarith))
    have hv' : v ∈ (spectralSubspaceLE (T + V) hTV b)ᗮ := by
      rw [← spectralSubspaceAbove_eq_orthogonal_spectralSubspaceLE]; exact hv
    exact (Submodule.mem_orthogonal _ _).mp hv' u (hle_le hu)
  have hL12_disj : L1 ⊓ L2 = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp (hL12_orth x hx1 x hx2)
  have hL12_dim : Module.finrank ℂ (L1 ⊔ L2 : Submodule ℂ H) =
      Module.finrank ℂ L1 + Module.finrank ℂ L2 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L1 L2
    rw [hL12_disj, finrank_bot, add_zero] at hadd; exact hadd
  have : FiniteDimensional ℂ (LinearMap.range (V : H →ₗ[ℂ] H)) := .of_fg hVfin
  let φ : (L1 ⊔ L2 : Submodule ℂ H) →ₗ[ℂ] LinearMap.range (V : H →ₗ[ℂ] H) :=
    (V : H →ₗ[ℂ] H).rangeRestrict.comp (L1 ⊔ L2).subtype
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hL12_dim] at hrk
    have hrg : Module.finrank ℂ (LinearMap.range φ) ≤
        Module.finrank ℂ (LinearMap.range (V : H →ₗ[ℂ] H)) := Submodule.finrank_le _
    have hk1' : k1 ≤ Module.finrank ℂ L1 := hk1_le
    have hk2' : k2 ≤ Module.finrank ℂ L2 := hk2_le
    omega
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨⟨x, hx_sup⟩, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hx0 : x ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
  have hVx : V x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx_ker)
  obtain ⟨x1, hx1, x2, hx2, hx_eq⟩ := Submodule.mem_sup.mp hx_sup
  let c : ℝ := (essentialInf T + essentialSup T) / 2
  let R : ℝ := (essentialSup T - essentialInf T) / 2
  have ha_lt_T : a < essentialInf T :=
    essentialInf_add_of_isCompactOperator T hVfin.isCompactOperator ▸ ha_lt
  have hb_gt_T : essentialSup T < b :=
    essentialSup_add_of_isCompactOperator T hVfin.isCompactOperator ▸ hb_gt
  have hR_nn : 0 ≤ R := by
    have hle := (isLeast_realEssentialSpectrum_essentialInf hH hT).2
      (isGreatest_realEssentialSpectrum_essentialSup hH hT).1
    dsimp [R]; linarith
  have hT_bd : ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) x‖ ^ 2 ≤ R ^ 2 * ‖x‖ ^ 2 := by
    have hnorm := ((T - (c : ℂ) • (1 : H →L[ℂ] H)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (opNorm_sub_center_le_half_diam hT hH hTlow hThi) (norm_nonneg x))
    calc ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) x‖ ^ 2
        ≤ (R * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = R ^ 2 * ‖x‖ ^ 2 := by ring
  have h_eq : (T - (c : ℂ) • (1 : H →L[ℂ] H)) x =
      ((T + V) - (c : ℂ) • (1 : H →L[ℂ] H)) x1 +
        ((T + V) - (c : ℂ) • (1 : H →L[ℂ] H)) x2 := by
    calc (T - (c : ℂ) • (1 : H →L[ℂ] H)) x
        = T x + V x - (c : ℂ) • x := by simp [sub_apply, hVx]
      _ = T (x1 + x2) + V (x1 + x2) - (c : ℂ) • (x1 + x2) := by rw [← hx_eq]
      _ = ((T + V) - (c : ℂ) • (1 : H →L[ℂ] H)) x1 +
          ((T + V) - (c : ℂ) • (1 : H →L[ℂ] H)) x2 := by
        simp [add_apply, sub_apply, map_add, smul_add]; abel
  have h1_mem : ((T + V) - (c : ℂ) • (1 : H →L[ℂ] H)) x1 ∈ L1 :=
    L1.sub_mem (mapsTo_spectralSubspaceBelow (T + V) hTV a hx1) (L1.smul_mem _ hx1)
  have h2_mem : ((T + V) - (c : ℂ) • (1 : H →L[ℂ] H)) x2 ∈ L2 :=
    L2.sub_mem (mapsTo_spectralSubspaceAbove (T + V) hTV b hx2) (L2.smul_mem _ hx2)
  have hnorm_orth : ‖x‖ ^ 2 = ‖x1‖ ^ 2 + ‖x2‖ ^ 2 := by
    rw [← hx_eq, sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x1 x2 (hL12_orth x1 hx1 x2 hx2)
  have hnorm_op_orth : ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) x‖ ^ 2 =
      ‖((T + V) - (c : ℂ) • (1 : H →L[ℂ] H)) x1‖ ^ 2 +
        ‖((T + V) - (c : ℂ) • (1 : H →L[ℂ] H)) x2‖ ^ 2 := by
    rw [h_eq, sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hL12_orth _ h1_mem _ h2_mem)
  have hb1 : R ^ 2 * ‖x1‖ ^ 2 ≤ ‖((T + V) - (c : ℂ) • (1 : H →L[ℂ] H)) x1‖ ^ 2 ∧
      (x1 ≠ 0 → R ^ 2 * ‖x1‖ ^ 2 < ‖((T + V) - (c : ℂ) • (1 : H →L[ℂ] H)) x1‖ ^ 2) := by
    by_cases h1 : x1 = 0
    · simp [h1]
    · have hsq := norm_sq_sub_smul_gt_of_lt_re_inner hR_nn
        (by dsimp [c, R]; linarith : R < c - a) h1
        (re_inner_lt_of_mem_spectralSubspaceBelow (T + V) hTV a hx1 h1)
      exact ⟨hsq.le, fun _ ↦ hsq⟩
  have hb2 : R ^ 2 * ‖x2‖ ^ 2 ≤ ‖((T + V) - (c : ℂ) • (1 : H →L[ℂ] H)) x2‖ ^ 2 ∧
      (x2 ≠ 0 → R ^ 2 * ‖x2‖ ^ 2 < ‖((T + V) - (c : ℂ) • (1 : H →L[ℂ] H)) x2‖ ^ 2) := by
    by_cases h2 : x2 = 0
    · simp [h2]
    · have hsq := norm_sq_sub_smul_gt_of_re_inner_gt hR_nn
        (by dsimp [c, R]; linarith : R < b - c) h2
        (lt_re_inner_of_mem_spectralSubspaceAbove (T + V) hTV b hx2 h2)
      exact ⟨hsq.le, fun _ ↦ hsq⟩
  have hstrict : R ^ 2 * ‖x‖ ^ 2 < ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) x‖ ^ 2 := by
    rw [hnorm_orth, hnorm_op_orth, mul_add]
    by_cases h1 : x1 = 0
    · have h2 : x2 ≠ 0 := fun h2 ↦ hx0 (by rw [← hx_eq, h1, h2, add_zero])
      linarith [hb1.1, hb2.2 h2]
    · linarith [hb1.2 h1, hb2.1]
  linarith

end FiniteRankBounds

end ContinuousLinearMap
