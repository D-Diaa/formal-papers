/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.TraceClass
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum

/-!
# Spectral Triple Eigenbasis Calculus and Landau Summability

Action of `S.resolventWeight`, `S.invSqrtOneAddSq`, `S.boundedTransform`, `S.absDirac`,
`S.diracKernelProj`, `S.diracNegComplexPower`, and `S.laplacian` on eigenvectors of `S.dirac`,
together with spectral finiteness, spectral gap, and Landau summability for all `s > p`.
-/

public section
noncomputable section

open Complex Filter Topology ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder lp

namespace TauCeti
namespace ConnesMoscovici

/-! ### 3. Eigenbasis Action of Spectral Triple Operators and Landau's Theorem -/

section SpectralTripleEigenbasis

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Resolvent of `S.dirac` on an eigenvector `v`. -/
theorem dirac_resolvent_apply_eigenvector (S : SpectralTriple A H)
    {v : H} {μ : ℝ} (hv : v ∈ S.dirac.domain) (heig : S.dirac ⟨v, hv⟩ = (μ : ℂ) • v)
    {z : ℂ} (hz : z ∈ S.dirac.resolventSet) :
    S.dirac.resolvent z v = (z - (μ : ℂ))⁻¹ • v := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hne : z - (μ : ℂ) ≠ 0 := by
    intro h0
    have hzv : z • v - S.dirac ⟨v, hv⟩ = 0 := by
      rw [heig, ← sub_smul, h0, zero_smul]
    have h1 := S.dirac.resolvent_smul_sub_apply hz ⟨v, hv⟩
    rw [hzv, map_zero] at h1
    exact hv0 h1.symm
  have hsub : z • v - S.dirac ⟨v, hv⟩ = (z - (μ : ℂ)) • v := by rw [heig, sub_smul]
  have h2 := S.dirac.resolvent_smul_sub_apply hz ⟨v, hv⟩
  rw [hsub, map_smul] at h2
  have h3 := congrArg ((z - (μ : ℂ))⁻¹ • ·) h2
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3

/-- `S.resolventWeight` on an eigenvector of `S.dirac`. -/
theorem resolventWeight_apply_eigenvector (S : SpectralTriple A H)
    {v : H} {μ : ℝ} (hv : v ∈ S.dirac.domain) (heig : S.dirac ⟨v, hv⟩ = (μ : ℂ) • v) :
    S.resolventWeight v = (((1 + μ ^ 2)⁻¹ : ℝ) : ℂ) • v := by
  rw [SpectralTriple.resolventWeight_def, LinearPMap.invOneAddSq_def, comp_apply,
    dirac_resolvent_apply_eigenvector S hv heig S.isSelfAdjoint_dirac.I_mem_resolventSet,
    map_smul,
    dirac_resolvent_apply_eigenvector S hv heig S.isSelfAdjoint_dirac.neg_I_mem_resolventSet,
    smul_smul]
  congr 1
  have hden : (-I - (μ : ℂ)) * (I - (μ : ℂ)) = ((1 + μ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_inv, mul_comm (I - (μ : ℂ)), hden, Complex.ofReal_inv]

/-- `S.invSqrtOneAddSq` on a unit eigenvector of `S.dirac`. -/
theorem invSqrtOneAddSq_apply_eigenvector (S : SpectralTriple A H)
    {v : H} (hn : ‖v‖ = 1) {μ : ℝ} (hv : v ∈ S.dirac.domain)
    (heig : S.dirac ⟨v, hv⟩ = (μ : ℂ) • v) :
    PaperLib.SpectralTriple.invSqrtOneAddSq S v = (Real.sqrt (1 + μ ^ 2)⁻¹ : ℂ) • v := by
  rw [PaperLib.SpectralTriple.invSqrtOneAddSq_def]
  have hpos : 0 ≤ S.resolventWeight :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr S.isPositive_resolventWeight
  exact cfc_sqrt_apply_of_apply_eq_smul hpos hn (by positivity)
    (resolventWeight_apply_eigenvector S hv heig)

/-- `S.boundedTransform` on a unit eigenvector of `S.dirac`. -/
theorem boundedTransform_apply_eigenvector (S : SpectralTriple A H)
    {v : H} (hn : ‖v‖ = 1) {μ : ℝ} (hv : v ∈ S.dirac.domain)
    (heig : S.dirac ⟨v, hv⟩ = (μ : ℂ) • v) :
    PaperLib.SpectralTriple.boundedTransform S v =
      ((μ * Real.sqrt (1 + μ ^ 2)⁻¹ : ℝ) : ℂ) • v := by
  rw [PaperLib.SpectralTriple.boundedTransform_apply_domain S ⟨v, hv⟩, heig, map_smul,
    invSqrtOneAddSq_apply_eigenvector S hn hv heig, smul_smul, Complex.ofReal_mul]

/-- `S.absDirac` on a unit eigenvector of `S.dirac`: `|D| v = |μ| • v`. -/
theorem absDirac_apply_eigenvector (S : SpectralTriple A H)
    {v : H} (hn : ‖v‖ = 1) {μ : ℝ} (hv : v ∈ S.dirac.domain)
    (heig : S.dirac ⟨v, hv⟩ = (μ : ℂ) • v) :
    PaperLib.SpectralTriple.absDirac S ⟨v, hv⟩ = ((|μ| : ℝ) : ℂ) • v := by
  rw [show (⟨v, hv⟩ : (PaperLib.SpectralTriple.absDirac S).domain) =
      (⟨v, hv⟩ : S.dirac.domain) from rfl,
    PaperLib.SpectralTriple.absDirac_apply, heig, map_smul,
    invSqrtOneAddSq_apply_eigenvector S hn hv heig,
    boundedTransform_apply_eigenvector S hn hv heig, smul_smul, ← add_smul, map_smul]
  have h1sub_pos : 0 ≤ (1 : H →L[ℂ] H) - S.resolventWeight := by
    rw [sub_nonneg]
    have hnorm : ‖S.resolventWeight‖ ≤ 1 := by
      rw [SpectralTriple.resolventWeight_def, S.isSelfAdjoint_dirac.invOneAddSq_eq_adjoint_comp]
      have hRI : ‖S.dirac.resolvent I‖ ≤ 1 := by
        simpa using S.isSelfAdjoint_dirac.norm_resolvent_le (z := I) (by simp)
      calc ‖(S.dirac.resolvent I).adjoint ∘L S.dirac.resolvent I‖
          ≤ ‖(S.dirac.resolvent I).adjoint‖ * ‖S.dirac.resolvent I‖ := opNorm_comp_le _ _
        _ = ‖S.dirac.resolvent I‖ * ‖S.dirac.resolvent I‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ 1 * 1 := mul_le_mul hRI hRI (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      S.isPositive_resolventWeight).isSelfAdjoint.le_algebraMap_norm_self.trans
      (by
        rw [Algebra.algebraMap_eq_smul_one]
        have : ‖S.resolventWeight‖ • (1 : H →L[ℂ] H) ≤ (1 : ℝ) • (1 : H →L[ℂ] H) :=
          smul_le_smul_of_nonneg_right hnorm zero_le_one
        simpa using this)
  have heig1 : ((1 : H →L[ℂ] H) - S.resolventWeight) v =
      ((1 - (1 + μ ^ 2)⁻¹ : ℝ) : ℂ) • v := by
    rw [sub_apply, one_apply_eq_self, resolventWeight_apply_eigenvector S hv heig,
      Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hnn : 0 ≤ 1 - (1 + μ ^ 2)⁻¹ := by
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg μ])
  rw [cfc_sqrt_apply_of_apply_eq_smul h1sub_pos hn hnn heig1, smul_smul]
  congr 1
  have hpos : 0 < 1 + μ ^ 2 := by positivity
  have hsub_eq : 1 - (1 + μ ^ 2)⁻¹ = μ ^ 2 * (1 + μ ^ 2)⁻¹ := by field_simp [hpos.ne']; ring
  rw [hsub_eq, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq_eq_abs]
  norm_cast
  have hsq : Real.sqrt (1 + μ ^ 2)⁻¹ * Real.sqrt (1 + μ ^ 2)⁻¹ = (1 + μ ^ 2)⁻¹ :=
    Real.mul_self_sqrt (by positivity)
  calc (Real.sqrt (1 + μ ^ 2)⁻¹ + μ * (μ * Real.sqrt (1 + μ ^ 2)⁻¹)) *
        (|μ| * Real.sqrt (1 + μ ^ 2)⁻¹)
      = |μ| * ((1 + μ ^ 2) * (Real.sqrt (1 + μ ^ 2)⁻¹ * Real.sqrt (1 + μ ^ 2)⁻¹)) := by ring
    _ = |μ| * ((1 + μ ^ 2) * (1 + μ ^ 2)⁻¹) := by rw [hsq]
    _ = |μ| := by rw [mul_inv_cancel₀ hpos.ne', mul_one]

/-- `S.diracKernelProj` on an eigenvector of `S.dirac`. -/
theorem diracKernelProj_apply_eigenvector (S : SpectralTriple A H)
    {v : H} {μ : ℝ} (hv : v ∈ S.dirac.domain) (heig : S.dirac ⟨v, hv⟩ = (μ : ℂ) • v) :
    PaperLib.SpectralTriple.diracKernelProj S v = if μ = 0 then v else 0 := by
  split_ifs with hμ
  · subst hμ
    have hmem : v ∈ S.dirac.ker := by
      refine ⟨⟨v, hv⟩, ?_, rfl⟩
      simp [heig]
    exact PaperLib.SpectralTriple.diracKernelProj_apply_mem S hmem
  · have horth : v ∈ S.dirac.kerᗮ := by
      intro w hw
      obtain ⟨⟨u, hu⟩, hu0, rfl⟩ := hw
      have hu0' : S.dirac ⟨u, hu⟩ = 0 := LinearMap.mem_ker.mp hu0
      have h1 : ⟪S.dirac ⟨v, hv⟩, u⟫_ℂ = ⟪v, S.dirac ⟨u, hu⟩⟫_ℂ :=
        S.isSelfAdjoint_dirac.isFormalAdjoint ⟨v, hv⟩ ⟨u, hu⟩
      rw [heig, inner_smul_left, Complex.conj_ofReal, hu0', inner_zero_right] at h1
      have h0 : ⟪v, u⟫_ℂ = 0 :=
        (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hμ)
      change ⟪u, v⟫_ℂ = 0
      rw [← inner_conj_symm, h0, map_zero]
    exact PaperLib.SpectralTriple.diracKernelProj_apply_orthogonal S horth

/-- `S.laplacian` on an eigenvector of `S.dirac`. -/
theorem laplacian_apply_eigenvector (S : SpectralTriple A H)
    {v : H} {μ : ℝ} (hv : v ∈ S.dirac.domain) (heig : S.dirac ⟨v, hv⟩ = (μ : ℂ) • v) :
    ∃ hvl : v ∈ (PaperLib.SpectralTriple.laplacian S).domain,
      PaperLib.SpectralTriple.laplacian S ⟨v, hvl⟩ = ((μ ^ 2 : ℝ) : ℂ) • v := by
  rw [PaperLib.SpectralTriple.laplacian_def]
  have hadj : S.dirac.adjoint = S.dirac := LinearPMap.isSelfAdjoint_def.mp S.isSelfAdjoint_dirac
  have hDv_dom : S.dirac ⟨v, hv⟩ ∈ S.dirac.domain := by
    rw [heig]; exact S.dirac.domain.smul_mem _ hv
  have hDv : S.dirac ⟨v, hv⟩ ∈ S.dirac.adjoint.domain := by
    rw [hadj]; exact hDv_dom
  have hvl : v ∈ S.dirac.adjointComp.domain :=
    LinearPMap.mem_adjointComp_domain.mpr ⟨hv, hDv⟩
  refine ⟨hvl, ?_⟩
  rw [LinearPMap.adjointComp_apply]
  have hpmap : ∀ {T₁ T₂ : H →ₗ.[ℂ] H}, T₁ = T₂ →
      ∀ {x : T₁.domain} {y : T₂.domain}, (x : H) = y → T₁ x = T₂ y := by
    rintro T₁ _ rfl x y hxy; congr 1; exact Subtype.ext hxy
  have h1 : S.dirac.adjoint ⟨S.dirac ⟨v, LinearPMap.adjointComp_domain_le S.dirac hvl⟩,
      (LinearPMap.mem_adjointComp_domain.mp hvl).choose_spec⟩ =
      S.dirac ⟨S.dirac ⟨v, hv⟩, hDv_dom⟩ :=
    hpmap hadj rfl
  rw [h1]
  have hsub : (⟨S.dirac ⟨v, hv⟩, hDv_dom⟩ : S.dirac.domain) = (μ : ℂ) • ⟨v, hv⟩ :=
    Subtype.ext heig
  rw [hsub, LinearPMap.map_smul, heig, smul_smul]
  push_cast; ring_nf

/-- For a compact spectral triple `S`, the set of eigenbasis indices with `|λ_k| ≤ M` is finite. -/
theorem finite_abs_eigenvalues_le {κ : Type*} (S : SpectralTriple A H) (hc : S.IsCompact)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (M : ℝ) : {k : κ | |lam k| ≤ M}.Finite := by
  have hcomp : IsCompactOperator S.resolventWeight := by
    rw [SpectralTriple.resolventWeight_def]
    exact hc.isCompactOperator_invOneAddSq S.isSelfAdjoint_dirac.I_mem_resolventSet
  have hnull := b.orthonormal.tendsto_norm_apply_cofinite hcomp
  have hε : 0 < (1 + max M 0 ^ 2)⁻¹ := by positivity
  have hfin : {k : κ | (1 + max M 0 ^ 2)⁻¹ ≤ ‖S.resolventWeight (b k)‖}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using hnull.eventually_lt_const hε
  refine hfin.subset fun k (hk : |lam k| ≤ M) ↦ ?_
  obtain ⟨hkd, hke⟩ := heig k
  rw [Set.mem_ofPred_eq, resolventWeight_apply_eigenvector S hkd hke, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), b.orthonormal.1 k, mul_one]
  have hsq : lam k ^ 2 ≤ max M 0 ^ 2 := by
    have h1 : |lam k| ≤ max M 0 := hk.trans (le_max_left M 0)
    nlinarith [sq_abs (lam k), abs_nonneg (lam k), le_max_right M 0]
  exact inv_anti₀ (by positivity) (by linarith)

/-- Spectral gap for nonzero eigenvalues of a compact spectral triple. -/
theorem exists_spectral_gap {κ : Type*} (S : SpectralTriple A H) (hc : S.IsCompact)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : κ, lam k ≠ 0 → δ ≤ |lam k| := by
  classical
  have hfin := finite_abs_eigenvalues_le S hc b lam heig 1
  let s := hfin.toFinset.filter (fun k ↦ lam k ≠ 0)
  by_cases hs : s.Nonempty
  · let m := s.inf' hs (fun k ↦ |lam k|)
    have hm : 0 < m := (Finset.lt_inf'_iff hs).mpr fun k hk ↦
      abs_pos.mpr (Finset.mem_filter.mp hk).2
    refine ⟨min m 1, lt_min hm zero_lt_one, fun k hk ↦ ?_⟩
    by_cases h1 : |lam k| ≤ 1
    · exact (min_le_left m 1).trans
        (Finset.inf'_le (fun j ↦ |lam j|) (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr h1, hk⟩))
    · exact (min_le_right m 1).trans (le_of_not_ge h1)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
    by_contra! hlt
    have hmem : k ∈ s := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hlt.le, hk⟩
    rw [hs] at hmem
    exact Finset.notMem_empty k hmem

/-- `S.dirac.ker` is finite-dimensional for a compact spectral triple. -/
theorem finiteDimensional_dirac_ker (S : SpectralTriple A H) (hc : S.IsCompact) :
    FiniteDimensional ℂ S.dirac.ker := by
  have hle : S.dirac.ker ≤ Module.End.eigenspace (S.dirac.invOneAddSq : Module.End ℂ H) 1 := by
    intro x hx
    obtain ⟨⟨u, hu⟩, hu0, rfl⟩ := hx
    rw [Module.End.mem_eigenspace_iff, one_smul]
    change S.dirac.invOneAddSq u = u
    rw [← SpectralTriple.resolventWeight_def]
    have hu0' : S.dirac ⟨u, hu⟩ = ((0 : ℝ) : ℂ) • u := by
      simpa using (LinearMap.mem_ker.mp hu0)
    simpa using resolventWeight_apply_eigenvector S hu hu0'
  have hfd := hc.finiteDimensional_eigenspace_invOneAddSq
    S.isSelfAdjoint_dirac.I_mem_resolventSet one_ne_zero
  exact Submodule.finiteDimensional_of_le hle

/-- `S.diracNegComplexPower w` acts diagonally on the eigenbasis `b` when `0 < w.re`. -/
theorem diracNegComplexPower_apply_eigenvector {κ : Type*} (S : SpectralTriple A H)
    (hc : S.IsCompact) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {w : ℂ} (hw : 0 < w.re) (k : κ) :
    PaperLib.SpectralTriple.diracNegComplexPower S w (b k) =
      if lam k = 0 then 0 else (((|lam k| : ℝ) : ℂ) ^ (-w)) • b k := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_spectral_gap S hc b lam heig
  -- Express `S.resolventWeight` as `hilbertDiag` to compute its spectrum.
  let d : ℓ^∞(κ, ℂ) := mkLinfty (fun j ↦ (((1 + lam j ^ 2)⁻¹ : ℝ) : ℂ)) (M := 1) fun j ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (lam j)])
  have hW_eq : S.resolventWeight = hilbertDiag b d := by
    refine ext_on_hilbertBasis b fun j ↦ ?_
    obtain ⟨hjd, hje⟩ := heig j
    rw [resolventWeight_apply_eigenvector S hjd hje, hilbertDiag_apply_basis]
    rfl
  have hspec_sub : spectrum ℂ S.resolventWeight ⊆
      insert (1 : ℂ) {z : ℂ | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ (1 + δ ^ 2)⁻¹} := by
    rw [hW_eq, hilbertDiag_def]
    change spectrum ℂ (b.repr.symm.conjStarAlgEquiv.toAlgEquiv (lp.diagonalCLM d)) ⊆ _
    rw [AlgEquiv.spectrum_eq, lp.spectrum_diagonalCLM]
    have hcl : IsClosed (insert (1 : ℂ) {z : ℂ | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ (1 + δ ^ 2)⁻¹}) := by
      rw [Set.insert_eq]
      exact isClosed_singleton.union <|
        (isClosed_eq Complex.continuous_im continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_re).inter
            (isClosed_le Complex.continuous_re continuous_const))
    refine hcl.closure_subset_iff.mpr ?_
    rintro _ ⟨j, rfl⟩
    change (((1 + lam j ^ 2)⁻¹ : ℝ) : ℂ) ∈ _
    by_cases hj : lam j = 0
    · left; simp [hj]
    · right
      refine ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity, ?_⟩
      simp only [Complex.ofReal_re]
      have hsq : δ ^ 2 ≤ lam j ^ 2 := by
        have := hδ j hj
        nlinarith [sq_abs (lam j), abs_nonneg (lam j)]
      exact inv_anti₀ (by positivity) (by linarith)
  let f : ℂ → ℂ := fun z ↦
    if 0 < z.re ∧ z.re < 1 then ((z.re / (1 - z.re) : ℝ) : ℂ) ^ (w / 2) else 0
  have hcont : ContinuousOn f (spectrum ℂ S.resolventWeight) := by
    intro z hz
    have hgap : (1 + δ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
    have hmem := hspec_sub hz
    rcases Set.mem_insert_iff.mp hmem with rfl | ⟨_, hz0, hzle⟩
    · -- Isolated point `1`: neighborhood `{u | (1 + δ^2)⁻¹ < u.re}` meets spectrum only at `1`.
      have hnhds : {u : ℂ | (1 + δ ^ 2)⁻¹ < u.re} ∈ 𝓝 (1 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hgap)
      refine (continuousWithinAt_const (b := (0 : ℂ))).congr_of_eventuallyEq ?_ (by simp [f])
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with u hu hspec
      rcases Set.mem_insert_iff.mp (hspec_sub hspec) with rfl | ⟨_, _, hule⟩
      · simp [f]
      · exact absurd (hu.trans_le hule) (lt_irrefl _)
    · by_cases hzpos : 0 < z.re
      · -- Interior point `0 < z.re ≤ (1 + δ^2)⁻¹ < 1`.
        have hzlt1 : z.re < 1 := hzle.trans_lt hgap
        have hopen : IsOpen {u : ℂ | 0 < u.re ∧ u.re < 1} :=
          (isOpen_lt continuous_const Complex.continuous_re).inter
            (isOpen_lt Complex.continuous_re continuous_const)
        have hbase_pos : 0 < z.re / (1 - z.re) := div_pos hzpos (sub_pos.mpr hzlt1)
        have hcont_at : ContinuousAt
            (fun u : ℂ ↦ ((u.re / (1 - u.re) : ℝ) : ℂ) ^ (w / 2)) z := by
          have h1 : ContinuousAt (fun u : ℂ ↦ (u.re / (1 - u.re) : ℝ)) z :=
            Complex.continuous_re.continuousAt.div
              (continuous_const.sub Complex.continuous_re).continuousAt (sub_ne_zero.mpr hzlt1.ne')
          have h2 : ContinuousAt (fun u : ℂ ↦ ((u.re / (1 - u.re) : ℝ) : ℂ)) z :=
            Complex.continuous_ofReal.continuousAt.comp h1
          exact h2.cpow continuousAt_const (Or.inl (by rw [Complex.ofReal_re]; exact hbase_pos))
        refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [f, hzpos, hzlt1])
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hzpos, hzlt1⟩)] with u hu
        simp [f, hu.1, hu.2]
      · -- `z.re = 0`: `f u → 0` since `0 < w.re`.
        have hzre0 : z.re = 0 := le_antisymm (not_lt.mp hzpos) hz0
        rw [ContinuousWithinAt, show f z = 0 by simp [f, hzre0]]
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hw2 : 0 < w.re / 2 := half_pos hw
        -- Choose `η` small enough so `0 ≤ u.re < η` gives `(u.re / (1 - u.re)) ^ (w.re / 2) < ε`.
        let t0 := min (1 / 2) (ε ^ (2 / w.re) / (2 * (1 + ε ^ (2 / w.re))))
        have ht0_pos : 0 < t0 := lt_min (by norm_num) (by positivity)
        refine ⟨t0, ht0_pos, fun u _ hu ↦ ?_⟩
        rw [dist_zero_right]
        dsimp only [f]
        split_ifs with hcond
        · have hu_re : u.re < t0 := by
            have h1 := Complex.abs_re_le_norm (u - z)
            rw [Complex.sub_re, hzre0, sub_zero, abs_of_pos hcond.1] at h1
            rw [dist_eq_norm] at hu
            exact h1.trans_lt hu
          have hbase : u.re / (1 - u.re) < ε ^ (2 / w.re) := by
            have hu_half : u.re < 1 / 2 := hu_re.trans_le (min_le_left _ _)
            have h1sub : 1 / 2 < 1 - u.re := by linarith
            have hu_b : u.re < ε ^ (2 / w.re) / (2 * (1 + ε ^ (2 / w.re))) :=
              hu_re.trans_le (min_le_right _ _)
            have hdiv : u.re / (1 - u.re) < 2 * u.re := by
              rw [div_lt_iff₀ (by linarith)]; nlinarith [hcond.1]
            have h2u : 2 * u.re < ε ^ (2 / w.re) := by
              have hposE : 0 < 1 + ε ^ (2 / w.re) := by positivity
              have hlt1 : ε ^ (2 / w.re) / (1 + ε ^ (2 / w.re)) < ε ^ (2 / w.re) := by
                rw [div_lt_iff₀ hposE]
                nlinarith [Real.rpow_pos_of_pos hε (2 / w.re)]
              calc 2 * u.re < 2 * (ε ^ (2 / w.re) / (2 * (1 + ε ^ (2 / w.re)))) := by linarith
                _ = ε ^ (2 / w.re) / (1 + ε ^ (2 / w.re)) := by field_simp [hposE.ne']
                _ < ε ^ (2 / w.re) := hlt1
            exact hdiv.trans h2u
          have hbp : 0 < u.re / (1 - u.re) := div_pos hcond.1 (sub_pos.mpr hcond.2)
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hbp, Complex.div_ofNat_re]
          calc (u.re / (1 - u.re)) ^ (w.re / 2)
              < (ε ^ (2 / w.re)) ^ (w.re / 2) :=
                Real.rpow_lt_rpow hbp.le hbase hw2
            _ = ε := by
                rw [← Real.rpow_mul hε.le, show (2 / w.re) * (w.re / 2) = 1 by field_simp [hw.ne'],
                  Real.rpow_one]
        · simpa using hε
  obtain ⟨hkd, hke⟩ := heig k
  have hsa : IsSelfAdjoint S.resolventWeight :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr S.isPositive_resolventWeight).isSelfAdjoint
  have hact := cfc_apply_of_apply_eq_smul hsa (b.orthonormal.1 k)
    (resolventWeight_apply_eigenvector S hkd hke) f hcont
  rw [PaperLib.SpectralTriple.diracNegComplexPower_def, hact]
  dsimp only [f]
  by_cases hlk : lam k = 0
  · simp [hlk]
  · have hpos : 0 < (1 + lam k ^ 2)⁻¹ := by positivity
    have hlt1 : (1 + lam k ^ 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by nlinarith [sq_pos_of_ne_zero hlk])
    have hcond : 0 < (((1 + lam k ^ 2)⁻¹ : ℝ) : ℂ).re ∧ (((1 + lam k ^ 2)⁻¹ : ℝ) : ℂ).re < 1 :=
      ⟨by rw [Complex.ofReal_re]; exact hpos, by rw [Complex.ofReal_re]; exact hlt1⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), ite_eq_right_of_eq_false _ _ (eq_false hlk)]
    congr 1
    have hratio : ((1 + lam k ^ 2)⁻¹ / (1 - (1 + lam k ^ 2)⁻¹) : ℝ) = (|lam k| ^ (-2 : ℝ)) := by
      have hden : 1 + lam k ^ 2 ≠ 0 := by positivity
      have hsq : |lam k| ^ (2 : ℝ) = lam k ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      rw [Real.rpow_neg (abs_nonneg _), hsq]
      field_simp [hden, sq_pos_of_ne_zero hlk |>.ne']
      ring
    simp only [Complex.ofReal_re, hratio]
    have habs : 0 < |lam k| := abs_pos.mpr hlk
    have hrpow_pos : 0 < |lam k| ^ (-2 : ℝ) := Real.rpow_pos_of_pos habs _
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hrpow_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr habs.ne'),
      ← Complex.ofReal_log hrpow_pos.le, ← Complex.ofReal_log habs.le,
      Real.log_rpow habs]
    push_cast; ring_nf

/-- **Landau's summability theorem for spectral triples with discrete dimension spectrum**:
for every `s > p` (including `0 ≤ p < 2`), the nonzero eigenvalues satisfy
`∑_{λ_k ≠ 0} |λ_k|^{-s} < ∞`. -/
theorem summable_eigenvalue_rpow_neg {κ : Type*} (S : SpectralTriple A H)
    {p : ℝ} {spec : Set ℂ} {extra : Set (H →L[ℂ] H)}
    (hdisc : PaperLib.SpectralTriple.HasDiscreteDimensionSpectrum S p spec extra)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {s : ℝ} (hs : p < s) :
    Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)) := by
  classical
  rw [PaperLib.SpectralTriple.hasDiscreteDimensionSpectrum_iff S p spec extra] at hdisc
  have hc : S.IsCompact :=
    ((PaperLib.SpectralTriple.hasSpectralDimensionLe_iff _ _).mp hdisc.2.1).2.1
  let P1 : H →ₗ.[ℂ] H := (((1 : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤)
  have hQ1 : pmapMaxComp P1 P1 = P1 := by
    rw [pmapMaxComp_toPMap_top, mul_one]
  have hzeta := hdisc.2.2.2.2 (P := P1) (r := 0)
    (PaperLib.SpectralTriple.HasPsiOrderLe.ofSmooth
      PaperLib.SpectralTriple.InSmoothCMAlgebra.one)
    (B := 1) PaperLib.SpectralTriple.InSmoothCMAlgebra.one
  rw [hQ1] at hzeta
  set f := PaperLib.SpectralTriple.spectralZeta S P1
  obtain ⟨_, R, hR⟩ := (PaperLib.SpectralTriple.isSpectralZetaContinuation_iff _ _ _).mp hzeta.1
  have hf_an : ∀ w : ℂ, p < w.re → AnalyticAt ℂ f w := fun w hw ↦
    hzeta.2.2 w (by simpa using hw)
  -- For `w.re > max R 0`, `f w = ∑'_{lam k ≠ 0} |lam k|^{-w}`.
  have hf_dirichlet : ∀ w : ℂ, max R 0 < w.re →
      Summable (fun k : κ ↦ ‖if lam k = 0 then (0 : ℂ) else ((|lam k| : ℝ) : ℂ) ^ (-w)‖) ∧
      f w = ∑' k : κ, if lam k = 0 then (0 : ℂ) else ((|lam k| : ℝ) : ℂ) ^ (-w) := by
    intro w hw
    have hwR : R < w.re := (le_max_left R 0).trans_lt hw
    have hw0 : 0 < w.re := (le_max_right R 0).trans_lt hw
    obtain ⟨_, K, hKtc, hKeq, hKtr⟩ := hR w hwR
    have hKb : ∀ k : κ, K (b k) =
        if lam k = 0 then 0 else (((|lam k| : ℝ) : ℂ) ^ (-w)) • b k := by
      intro k
      obtain ⟨_, hKv⟩ := hKeq (b k)
      change K (b k) = (1 - PaperLib.SpectralTriple.diracKernelProj S)
        (PaperLib.SpectralTriple.diracNegComplexPower S w (b k)) at hKv
      rw [hKv, diracNegComplexPower_apply_eigenvector S hc b lam heig hw0 k]
      split_ifs with hlk
      · simp
      · obtain ⟨hkd, hke⟩ := heig k
        rw [map_smul, sub_apply, one_apply_eq_self,
          diracKernelProj_apply_eigenvector S hkd hke]
        simp [hlk]
    have hinner : ∀ k : κ, ⟪b k, K (b k)⟫_ℂ =
        if lam k = 0 then 0 else ((|lam k| : ℝ) : ℂ) ^ (-w) := by
      intro k
      rw [hKb k]
      split_ifs with hlk
      · simp
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; simp
    have hsumm : Summable (fun k ↦ ‖⟪b k, K (b k)⟫_ℂ‖) := isTraceClass_summable_norm_inner hKtc b
    have hfw : f w = operatorTraceOn b K := by
      let b0 := (exists_hilbertBasis ℂ H).choose_spec.choose
      have h0 := (hKtr _ b0).2
      change PaperLib.SpectralTriple.spectralZeta S P1 w = operatorTraceOn b K
      rw [h0, operatorTraceOn_eq_hilbertTrace hKtc b0, ← operatorTraceOn_eq_hilbertTrace hKtc b]
    refine ⟨by simpa only [hinner] using hsumm, ?_⟩
    rw [hfw, operatorTraceOn_def]
    exact tsum_congr hinner
  -- Split indices into finite `{0 < |λ| < 1}` and `S_ge = {1 ≤ |λ|}`.
  have hfin_lt : {k : κ | lam k ≠ 0 ∧ |lam k| < 1}.Finite :=
    (finite_abs_eigenvalues_le S hc b lam heig 1).subset fun _ h ↦ h.2.le
  let S_lt := hfin_lt.toFinset
  let S_ge : Set κ := {k : κ | 1 ≤ |lam k|}
  let g : ℂ → ℂ := fun w ↦ ∑ k ∈ S_lt, ((|lam k| : ℝ) : ℂ) ^ (-w)
  let F : ℂ → ℂ := fun w ↦ f w - g w
  have hg_diff : Differentiable ℂ g := by
    refine Differentiable.fun_sum fun k hk ↦ ?_
    have hpos : 0 < |lam k| := abs_pos.mpr (hfin_lt.mem_toFinset.mp hk).1
    have hne : ((|lam k| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hrew : (fun w : ℂ ↦ ((|lam k| : ℝ) : ℂ) ^ (-w)) =
        fun w : ℂ ↦ Complex.exp (Complex.log ((|lam k| : ℝ) : ℂ) * (-w)) := by
      ext w; rw [Complex.cpow_def_of_ne_zero hne]
    rw [hrew]
    exact (differentiable_const _ |>.mul differentiable_id.neg).cexp
  have hF_an : ∀ w : ℂ, p < w.re → AnalyticAt ℂ F w := fun w hw ↦
    (hf_an w hw).sub (hg_diff.analyticAt w)
  let x₀ : ℝ := max (max R p) 0 + 2
  have hx₀_gt_R0 : max R 0 < x₀ - 1 := by
    have : max R 0 ≤ max (max R p) 0 := max_le_max_right 0 (le_max_left R p)
    linarith
  have hx₀_gt_p : p < x₀ := by
    have : p ≤ max (max R p) 0 := (le_max_right R p).trans (le_max_left _ 0)
    linarith
  -- Summability on `S_ge` at `x₀ - 1`.
  have hsumm_x0m1 : Summable (fun k : S_ge ↦ |lam k.1| ^ (-(x₀ - 1))) := by
    have h1 := (hf_dirichlet ((x₀ - 1 : ℝ) : ℂ) (by simpa using hx₀_gt_R0)).1
    have h2 : Summable (fun k : S_ge ↦
        ‖if lam k.1 = 0 then (0 : ℂ) else ((|lam k.1| : ℝ) : ℂ) ^ (-((x₀ - 1 : ℝ) : ℂ))‖) :=
      h1.comp_injective Subtype.val_injective
    refine h2.congr fun k ↦ ?_
    have hk_ge : 1 ≤ |lam k.1| := k.2
    have hkne : lam k.1 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hk_ge; linarith
    simp only [hkne, ↓reduceIte]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < |lam k.1|)]
    simp
  -- On `Metric.ball (x₀ : ℂ) (1 / 2)`, `F w = ∑' k : S_ge, cexp (-(log |λ_k|) * w)`.
  have hF_eq_ge : ∀ w : ℂ, w ∈ Metric.ball (x₀ : ℂ) (1 / 2) →
      F w = ∑' k : S_ge, Complex.exp (-(Real.log |lam k.1| : ℂ) * w) := by
    intro w hw
    have hw_re : x₀ - 1 < w.re := by
      have h1 := Complex.abs_re_le_norm (w - (x₀ : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at h1
      have h2 : ‖w - (x₀ : ℂ)‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      linarith [(abs_le.mp (h1.trans h2.le)).1]
    obtain ⟨hsumm, hfw⟩ := hf_dirichlet w (hx₀_gt_R0.trans hw_re)
    have hsumm_c : Summable (fun k : κ ↦
        if lam k = 0 then (0 : ℂ) else ((|lam k| : ℝ) : ℂ) ^ (-w)) :=
      hsumm.of_norm
    have hsplit' : f w - g w = ∑' k : S_ge, ((|lam k.1| : ℝ) : ℂ) ^ (-w) := by
      rw [hfw]
      have h1 := hsumm_c.sum_add_tsum_compl (s := S_lt)
      have hsum_lt : ∑ k ∈ S_lt,
          (if lam k = 0 then (0 : ℂ) else ((|lam k| : ℝ) : ℂ) ^ (-w)) = g w :=
        Finset.sum_congr rfl fun k hk ↦ by simp [(hfin_lt.mem_toFinset.mp hk).1]
      rw [← h1, hsum_lt, add_sub_cancel_left]
      have hsupp : Function.support (fun k : κ ↦
          if k ∈ S_lt then (0 : ℂ)
          else if lam k = 0 then 0 else ((|lam k| : ℝ) : ℂ) ^ (-w)) ⊆ S_ge := by
        intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        by_contra hnge
        have hlt : |lam k| < 1 := lt_of_not_ge hnge
        by_cases h0 : lam k = 0
        · simp [h0] at hk
        · have hmem : k ∈ S_lt := hfin_lt.mem_toFinset.mpr ⟨h0, hlt⟩
          simp [hmem] at hk
      have hge_compl : ∑' k : ↥((S_lt : Set κ)ᶜ),
            (if lam k.1 = 0 then (0 : ℂ) else ((|lam k.1| : ℝ) : ℂ) ^ (-w)) =
          ∑' k : κ, (if k ∈ S_lt then (0 : ℂ)
            else if lam k = 0 then 0 else ((|lam k| : ℝ) : ℂ) ^ (-w)) := by
        rw [tsum_subtype ((S_lt : Set κ)ᶜ)
          (fun k : κ ↦ if lam k = 0 then (0 : ℂ) else ((|lam k| : ℝ) : ℂ) ^ (-w))]
        refine tsum_congr fun k ↦ ?_
        by_cases hk : k ∈ S_lt <;> simp [Set.indicator, hk]
      rw [hge_compl, ← tsum_subtype_eq_of_support_subset hsupp]
      refine tsum_congr fun k ↦ ?_
      have hk_ge : 1 ≤ |lam k.1| := k.2
      have hkne : lam k.1 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hk_ge; linarith
      have hnot : k.1 ∉ S_lt := fun hm ↦ not_lt.mpr hk_ge (hfin_lt.mem_toFinset.mp hm).2
      simp [hnot, hkne]
    change f w - g w = _
    rw [hsplit']
    refine tsum_congr fun k ↦ ?_
    have hk_ge : 1 ≤ |lam k.1| := k.2
    have hpos : 0 < |lam k.1| := by linarith
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le]
    ring_nf
  -- Helper bound: for `u ≥ 1` and `m : ℕ`, `(log u)^m ≤ C_m * u^(1/2)`.
  have hlog_bound : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u →
      (Real.log u) ^ m ≤ C * u ^ (1 / 2 : ℝ) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · refine ⟨1, zero_le_one, fun u hu ↦ ?_⟩
      rw [pow_zero, one_mul]
      exact Real.one_le_rpow hu (by norm_num)
    · refine ⟨((2 * m : ℝ) ^ m), by positivity, fun u hu ↦ ?_⟩
      have hmpos : (0 : ℝ) < 2 * m := by positivity
      have hy : 0 < u ^ (1 / (2 * m : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
      have h1 := Real.log_le_sub_one_of_pos hy
      rw [Real.log_rpow (by linarith)] at h1
      have h2 : Real.log u ≤ (2 * m : ℝ) * u ^ (1 / (2 * m : ℝ)) := by
        have h2a := mul_le_mul_of_nonneg_left
          (by linarith : (1 / (2 * m : ℝ)) * Real.log u ≤ u ^ (1 / (2 * m : ℝ))) hmpos.le
        rwa [← mul_assoc, mul_one_div_cancel hmpos.ne', one_mul] at h2a
      have h3 := pow_le_pow_left₀ (Real.log_nonneg hu) h2 m
      rw [mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul (by linarith)] at h3
      have hexp : (1 / (2 * m : ℝ)) * (m : ℝ) = 1 / 2 := by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        field_simp [hm0]
      rwa [hexp] at h3
  -- Termwise iterated derivative of `F` on `Metric.ball (x₀ : ℂ) (1 / 2)`.
  have hiter_deriv : ∀ m : ℕ, ∀ w ∈ Metric.ball (x₀ : ℂ) (1 / 2),
      iteratedDeriv m F w =
        ∑' k : S_ge, (-(Real.log |lam k.1| : ℂ)) ^ m *
          Complex.exp (-(Real.log |lam k.1| : ℂ) * w) := by
    intro m
    induction m with
    | zero =>
        intro w hw
        simpa [iteratedDeriv_zero] using hF_eq_ge w hw
    | succ m ih =>
        intro w hw
        obtain ⟨C, hC0, hC⟩ := hlog_bound (m + 1)
        let u : S_ge → ℝ := fun k ↦ C * |lam k.1| ^ (-(x₀ - 1))
        have hu : Summable u := hsumm_x0m1.mul_left C
        let g_term : S_ge → ℂ → ℂ := fun k z ↦
          (-(Real.log |lam k.1| : ℂ)) ^ m * Complex.exp (-(Real.log |lam k.1| : ℂ) * z)
        let g'_term : S_ge → ℂ → ℂ := fun k z ↦
          (-(Real.log |lam k.1| : ℂ)) ^ (m + 1) * Complex.exp (-(Real.log |lam k.1| : ℂ) * z)
        have hderiv_term : ∀ (k : S_ge) (z : ℂ), z ∈ Metric.ball (x₀ : ℂ) (1 / 2) →
            HasDerivAt (g_term k) (g'_term k z) z := by
          intro k z _
          have h1 : HasDerivAt (fun z : ℂ ↦ -(Real.log |lam k.1| : ℂ) * z)
              (-(Real.log |lam k.1| : ℂ)) z := by
            simpa using (hasDerivAt_id z).const_mul (-(Real.log |lam k.1| : ℂ))
          have h2 := h1.cexp.const_mul ((-(Real.log |lam k.1| : ℂ)) ^ m)
          convert h2 using 1
          simp only [g'_term, pow_succ]; ring
        have hbound_term : ∀ (k : S_ge) (z : ℂ), z ∈ Metric.ball (x₀ : ℂ) (1 / 2) →
            ‖g'_term k z‖ ≤ u k := by
          intro k z hz
          have hk_ge : 1 ≤ |lam k.1| := k.2
          have hz_re : x₀ - 1 / 2 ≤ z.re := by
            have h1 := Complex.abs_re_le_norm (z - (x₀ : ℂ))
            rw [Complex.sub_re, Complex.ofReal_re] at h1
            have h2 : ‖z - (x₀ : ℂ)‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            linarith [(abs_le.mp (h1.trans h2.le)).1]
          have hexp_norm : ‖Complex.exp (-(Real.log |lam k.1| : ℂ) * z)‖ =
              |lam k.1| ^ (-z.re) := by
            rw [Complex.norm_exp]
            have hre : (-(Real.log |lam k.1| : ℂ) * z).re = -Real.log |lam k.1| * z.re := by
              simp
            rw [hre, Real.rpow_def_of_pos (by linarith : 0 < |lam k.1|)]
            congr 1; ring
          rw [show ‖g'_term k z‖ = (Real.log |lam k.1|) ^ (m + 1) * |lam k.1| ^ (-z.re) by
            simp only [g'_term, norm_mul, norm_pow, norm_neg, Complex.norm_real,
              Real.norm_of_nonneg (Real.log_nonneg hk_ge), hexp_norm]]
          have hpow_le : |lam k.1| ^ (-z.re) ≤ |lam k.1| ^ (-(x₀ - 1 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hk_ge (by linarith)
          calc (Real.log |lam k.1|) ^ (m + 1) * |lam k.1| ^ (-z.re)
              ≤ (C * |lam k.1| ^ (1 / 2 : ℝ)) * |lam k.1| ^ (-(x₀ - 1 / 2)) :=
                mul_le_mul (hC _ hk_ge) hpow_le (by positivity) (by positivity)
            _ = C * (|lam k.1| ^ (1 / 2 : ℝ) * |lam k.1| ^ (-(x₀ - 1 / 2))) := by ring
            _ = u k := by
                rw [← Real.rpow_add (by linarith : 0 < |lam k.1|)]
                congr 2; ring
        have hsumm_x0 : Summable (fun k : S_ge ↦ g_term k (x₀ : ℂ)) := by
          obtain ⟨C', _, hC'⟩ := hlog_bound m
          refine Summable.of_norm_bounded (hsumm_x0m1.mul_left C') fun k ↦ ?_
          have hk_ge : 1 ≤ |lam k.1| := k.2
          have hexp_norm : ‖Complex.exp (-(Real.log |lam k.1| : ℂ) * (x₀ : ℂ))‖ =
              |lam k.1| ^ (-x₀) := by
            rw [Complex.norm_exp]
            have hre : (-(Real.log |lam k.1| : ℂ) * (x₀ : ℂ)).re = -Real.log |lam k.1| * x₀ := by
              simp
            rw [hre, Real.rpow_def_of_pos (by linarith : 0 < |lam k.1|)]
            congr 1; ring
          rw [show ‖g_term k (x₀ : ℂ)‖ = (Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀) by
            simp only [g_term, norm_mul, norm_pow, norm_neg, Complex.norm_real,
              Real.norm_of_nonneg (Real.log_nonneg hk_ge), hexp_norm]]
          have hle1 : |lam k.1| ^ (-x₀) ≤ |lam k.1| ^ (-(x₀ - 1 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hk_ge (by linarith)
          calc (Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀)
              ≤ (C' * |lam k.1| ^ (1 / 2 : ℝ)) * |lam k.1| ^ (-(x₀ - 1 / 2)) :=
                mul_le_mul (hC' _ hk_ge) hle1 (by positivity) (by positivity)
            _ = C' * |lam k.1| ^ (-(x₀ - 1)) := by
                rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < |lam k.1|)]
                congr 2; ring
        have hhasD := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
          (convex_ball (x₀ : ℂ) (1 / 2)).isPreconnected hderiv_term hbound_term
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) hsumm_x0 hw
        have heq_ev : iteratedDeriv m F =ᶠ[𝓝 w] fun z ↦ ∑' k : S_ge, g_term k z := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
          exact ih z hz
        rw [iteratedDeriv_succ, heq_ev.deriv_eq, hhasD.deriv]
  -- Now prove summability on `S_ge` at `s` (split `s < x₀` vs `x₀ ≤ s`).
  have hsumm_ge_s : Summable (fun k : S_ge ↦ |lam k.1| ^ (-s)) := by
    by_cases hsx : x₀ ≤ s
    · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsumm_x0m1
      exact Real.rpow_le_rpow_of_exponent_le k.2 (by linarith)
    · have hsx : s < x₀ := lt_of_not_ge hsx
      -- Pick radius `r` with `x₀ - s < r < x₀ - p`.
      let r : ℝ≥0 := ⟨(x₀ - s + (x₀ - p)) / 2, by linarith⟩
      have hr0 : (0 : ℝ) < r := by change 0 < (x₀ - s + (x₀ - p)) / 2; linarith
      have hr_lt : (r : ℝ) < x₀ - p := by change (x₀ - s + (x₀ - p)) / 2 < x₀ - p; linarith
      have hxs_lt_r : x₀ - s < (r : ℝ) := by change x₀ - s < (x₀ - s + (x₀ - p)) / 2; linarith
      have hdiff_on : DifferentiableOn ℂ F (Metric.closedBall (x₀ : ℂ) r) := by
        intro w hw
        have hw_re : p < w.re := by
          have h1 := Complex.abs_re_le_norm (w - (x₀ : ℂ))
          rw [Complex.sub_re, Complex.ofReal_re] at h1
          have h2 : ‖w - (x₀ : ℂ)‖ ≤ (r : ℝ) := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hw
          linarith [(abs_le.mp (h1.trans h2)).1]
        exact (hF_an w hw_re).differentiableAt.differentiableWithinAt
      have hfps := hdiff_on.hasFPowerSeriesOnBall hr0
      have hmem_ball : ((s : ℂ) - (x₀ : ℂ)) ∈ Metric.eball (0 : ℂ) r := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_coe_iff]
        · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
          linarith
        · exact norm_nonneg _
      have hhasSum_F := hfps.hasSum_iteratedFDeriv hmem_ball
      rw [add_sub_cancel] at hhasSum_F
      -- Simplify the Taylor terms of `F` at `x₀`.
      have hterm_eq : ∀ m : ℕ,
          ((m.factorial : ℂ)⁻¹ •
              iteratedFDeriv ℂ m F (x₀ : ℂ) fun _ ↦ (s : ℂ) - (x₀ : ℂ)) =
            (((((x₀ - s) ^ m / (m.factorial : ℝ)) *
              ∑' k : S_ge, (Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀)) : ℝ) : ℂ) := by
        intro m
        have hiterF : iteratedFDeriv ℂ m F (x₀ : ℂ) (fun _ ↦ (s : ℂ) - (x₀ : ℂ)) =
            ((s : ℂ) - (x₀ : ℂ)) ^ m * iteratedDeriv m F (x₀ : ℂ) := by
          rw [iteratedDeriv_eq_iteratedFDeriv]
          simpa [Finset.prod_const, smul_eq_mul] using
            (iteratedFDeriv ℂ m F (x₀ : ℂ)).map_smul_univ
              (fun _ : Fin m ↦ (s : ℂ) - (x₀ : ℂ)) (fun _ : Fin m ↦ (1 : ℂ))
        rw [smul_eq_mul, hiterF,
          hiter_deriv m (x₀ : ℂ) (Metric.mem_ball_self (by norm_num))]
        have hcast : ∑' k : S_ge, (-(Real.log |lam k.1| : ℂ)) ^ m *
            Complex.exp (-(Real.log |lam k.1| : ℂ) * (x₀ : ℂ)) =
            (-1 : ℂ) ^ m *
              ((∑' k : S_ge, (Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀) : ℝ) : ℂ) := by
          rw [Complex.ofReal_tsum, ← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          have hk_ge : 1 ≤ |lam k.1| := k.2
          have hpos : 0 < |lam k.1| := by linarith
          have hexp : Complex.exp (-(Real.log |lam k.1| : ℂ) * (x₀ : ℂ)) =
              ((|lam k.1| ^ (-x₀) : ℝ) : ℂ) := by
            rw [Real.rpow_def_of_pos hpos, Complex.ofReal_exp]
            congr 1; push_cast; ring
          rw [hexp, show -(Real.log |lam k.1| : ℂ) = (-1 : ℂ) * (Real.log |lam k.1| : ℂ) by ring,
            mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
        rw [hcast]
        have hsub : (s : ℂ) - (x₀ : ℂ) = (-1 : ℂ) * ((x₀ - s : ℝ) : ℂ) := by push_cast; ring
        rw [hsub, mul_pow]
        have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
          rw [← mul_pow]; norm_num
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
        calc (m.factorial : ℂ)⁻¹ *
              (((-1 : ℂ) ^ m * ((x₀ - s : ℝ) : ℂ) ^ m) *
                ((-1 : ℂ) ^ m * ↑(∑' k : S_ge, Real.log |lam k.1| ^ m * |lam k.1| ^ (-x₀))))
            = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
              ((((x₀ - s : ℝ) : ℂ) ^ m / (m.factorial : ℂ)) *
                ↑(∑' k : S_ge, Real.log |lam k.1| ^ m * |lam k.1| ^ (-x₀))) := by ring
          _ = _ := by rw [hsign, one_mul]
      have hhasSum_re : HasSum
          (fun m : ℕ ↦ ((x₀ - s) ^ m / (m.factorial : ℝ)) *
            ∑' k : S_ge, (Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀)) (F (s : ℂ)).re := by
        have h1 := hhasSum_F.map Complex.reCLM.toLinearMap.toAddMonoidHom Complex.reCLM.continuous
        refine h1.congr_fun fun m ↦ ?_
        change _ = (((m.factorial : ℂ)⁻¹ •
          iteratedFDeriv ℂ m F (x₀ : ℂ) fun _ ↦ (s : ℂ) - (x₀ : ℂ)).re)
        rw [hterm_eq m, Complex.ofReal_re]
      -- Double sum in `ℝ≥0∞` via `tsum_comm`.
      let a : ℕ → S_ge → ℝ≥0∞ := fun m k ↦
        ENNReal.ofReal (((x₀ - s) ^ m / (m.factorial : ℝ)) *
          ((Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀)))
      have ha_k : ∀ k : S_ge, ∑' m : ℕ, a m k = ENNReal.ofReal (|lam k.1| ^ (-s)) := by
        intro k
        have hk_ge : 1 ≤ |lam k.1| := k.2
        have hpos : 0 < |lam k.1| := by linarith
        have hnn : ∀ m : ℕ, 0 ≤ ((x₀ - s) ^ m / (m.factorial : ℝ)) *
            ((Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀)) := fun m ↦ by
          have : 0 ≤ Real.log |lam k.1| := Real.log_nonneg hk_ge
          have : 0 ≤ x₀ - s := by linarith
          positivity
        have hhs : HasSum (fun m : ℕ ↦ ((x₀ - s) ^ m / (m.factorial : ℝ)) *
            ((Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀))) (|lam k.1| ^ (-s)) := by
          have hexp0 : HasSum (fun m : ℕ ↦ ((x₀ - s) * Real.log |lam k.1|) ^ m / (m.factorial : ℝ))
              (Real.exp ((x₀ - s) * Real.log |lam k.1|)) := by
            simpa only [← Real.exp_eq_exp_ℝ] using
              NormedSpace.expSeries_div_hasSum_exp ((x₀ - s) * Real.log |lam k.1|)
          have hexp := hexp0.mul_right (|lam k.1| ^ (-x₀))
          have hrhs : Real.exp ((x₀ - s) * Real.log |lam k.1|) * |lam k.1| ^ (-x₀) =
              |lam k.1| ^ (-s) := by
            rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hpos, ← Real.exp_add]
            congr 1; ring
          rw [hrhs] at hexp
          refine hexp.congr_fun fun m ↦ ?_
          rw [mul_pow]; ring
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhs.summable, hhs.tsum_eq]
      have ha_m : ∀ m : ℕ, ∑' k : S_ge, a m k =
          ENNReal.ofReal (((x₀ - s) ^ m / (m.factorial : ℝ)) *
            ∑' k : S_ge, (Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀)) := by
        intro m
        obtain ⟨C, _, hC⟩ := hlog_bound m
        have hsm : Summable (fun k : S_ge ↦ (Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀)) := by
          refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg (Real.log_nonneg k.2) _)
            (by positivity)) (fun k ↦ ?_) (hsumm_x0m1.mul_left C)
          have hk_ge : 1 ≤ |lam k.1| := k.2
          have hle1 : |lam k.1| ^ (-x₀) ≤ |lam k.1| ^ (-(x₀ - 1 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hk_ge (by linarith)
          calc (Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀)
              ≤ (C * |lam k.1| ^ (1 / 2 : ℝ)) * |lam k.1| ^ (-(x₀ - 1 / 2)) :=
                mul_le_mul (hC _ hk_ge) hle1 (by positivity) (by positivity)
            _ = C * |lam k.1| ^ (-(x₀ - 1)) := by
                rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < |lam k.1|)]
                congr 2; ring
        have hnn : ∀ k : S_ge, 0 ≤ ((x₀ - s) ^ m / (m.factorial : ℝ)) *
            ((Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀)) := fun k ↦ by
          have : 0 ≤ Real.log |lam k.1| := Real.log_nonneg k.2
          have : 0 ≤ x₀ - s := by linarith
          positivity
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsm.mul_left _), tsum_mul_left]
      have hfin_ge : ∑' k : S_ge, ENNReal.ofReal (|lam k.1| ^ (-s)) ≠ ∞ := by
        calc ∑' k : S_ge, ENNReal.ofReal (|lam k.1| ^ (-s))
            = ∑' k : S_ge, ∑' m : ℕ, a m k := tsum_congr fun k ↦ (ha_k k).symm
          _ = ∑' m : ℕ, ∑' k : S_ge, a m k := tsum_comm
          _ = ∑' m : ℕ, ENNReal.ofReal (((x₀ - s) ^ m / (m.factorial : ℝ)) *
                ∑' k : S_ge, (Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀)) := tsum_congr ha_m
          _ = ENNReal.ofReal (F (s : ℂ)).re := by
                have hcoeff_nn : ∀ m : ℕ, 0 ≤ ((x₀ - s) ^ m / (m.factorial : ℝ)) *
                    ∑' k : S_ge, (Real.log |lam k.1|) ^ m * |lam k.1| ^ (-x₀) := fun m ↦ by
                  have hxs0 : 0 ≤ x₀ - s := by linarith
                  refine mul_nonneg (div_nonneg (pow_nonneg hxs0 m) (Nat.cast_nonneg _))
                    (tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (Real.log_nonneg k.2) _)
                      (by positivity))
                rw [← ENNReal.ofReal_tsum_of_nonneg hcoeff_nn hhasSum_re.summable,
                  hhasSum_re.tsum_eq]
          _ ≠ ∞ := ENNReal.ofReal_ne_top
      have hnn_summ : Summable (fun k : S_ge ↦ Real.toNNReal (|lam k.1| ^ (-s))) :=
        ENNReal.tsum_coe_ne_top_iff_summable.mp hfin_ge
      exact (NNReal.summable_coe.mpr hnn_summ).congr fun k ↦ Real.coe_toNNReal _ (by positivity)
  -- Combine `S_ge` and the finite set `S_lt`.
  have h1 : Summable (fun k : κ ↦ if k ∈ S_ge then |lam k| ^ (-s) else (0 : ℝ)) := by
    have h1' : Summable (S_ge.indicator fun k : κ ↦ |lam k| ^ (-s)) :=
      (summable_subtype_iff_indicator (s := S_ge)).mp hsumm_ge_s
    exact h1'.congr fun k ↦ by simp [Set.indicator]
  have h2 : Summable (fun k : κ ↦ if k ∈ S_lt then |lam k| ^ (-s) else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := S_lt) fun k hk ↦ by simp [hk]
  refine (h1.add h2).congr fun k ↦ ?_
  by_cases h0 : lam k = 0
  · have hnge : k ∉ S_ge := fun h ↦ by
      simp only [S_ge, Set.mem_ofPred_eq, h0, abs_zero] at h
      linarith
    have hnlt : k ∉ S_lt := fun h ↦ (hfin_lt.mem_toFinset.mp h).1 h0
    simp [h0, hnge, hnlt]
  · by_cases hge : 1 ≤ |lam k|
    · have hnlt : k ∉ S_lt := fun h ↦ not_lt.mpr hge (hfin_lt.mem_toFinset.mp h).2
      simp [S_ge, h0, hge, hnlt]
    · have hlt : k ∈ S_lt := hfin_lt.mem_toFinset.mpr ⟨h0, lt_of_not_ge hge⟩
      simp [S_ge, h0, hge, hlt]

end SpectralTripleEigenbasis

end ConnesMoscovici
end TauCeti
