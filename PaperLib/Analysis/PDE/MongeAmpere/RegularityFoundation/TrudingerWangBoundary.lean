module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.DirichletExistence
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.OneDim
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Classical

import PaperLib.Analysis.PDE.MongeAmpere.GlobalHolder
import PaperLib.Analysis.PDE.MongeAmpere.GlobalRegularity

/-!
# Global Boundary Regularity and Classical Solvability for the Real Monge–Ampère Equation

Foundational global up-to-the-boundary regularity, uniform ellipticity, and classical Dirichlet
solvability theorems for convex solutions of the real Monge–Ampère equation on bounded uniformly
convex domains `Ω ⊆ ℝⁿ` (`n ≥ 1`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external regularity axioms.

## Main results

- `PaperLib.MongeAmpere.Regularity.trudingerWang_global_c2alpha_dim_one`
- `PaperLib.MongeAmpere.Regularity.mongeAmpere_global_c1alpha_c3_domain`
- `PaperLib.MongeAmpere.Regularity.mongeAmpere_global_w2_one_plus_eps_c3_domain`
- `PaperLib.MongeAmpere.Regularity.mongeAmpere_global_c2gamma_c5_domain`
- `PaperLib.MongeAmpere.Regularity.mongeAmpere_global_uniformlyElliptic_c4_domain`
- `PaperLib.MongeAmpere.Regularity.mongeAmpere_dirichlet_c4alpha_existsUnique_c5_domain`

## References

- N. S. Trudinger and X.-J. Wang, *Boundary regularity for the Monge–Ampère and affine maximal
  surface equations*, Ann. of Math. (2) 167 (2008), 993–1028.
- O. Savin, *Pointwise $C^{2,\alpha}$ estimates at the boundary for the Monge–Ampère equation*,
  J. Amer. Math. Soc. 26 (2013), 63–99.
- A. Figalli, *The Monge–Ampère Equation and Its Applications*, European Mathematical Society,
  2017, Chapter 3.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass det_mongeAmpereCofactor
  det_mongeAmpereHessian dotProduct_mongeAmpereHessian_mulVec isUniformlyConvexDomainOfClass_ball
  isUniformlyConvexDomainOfClass_iff mongeAmpereCofactor mongeAmpereCofactor_isSymm
  mongeAmpereCofactor_mongeAmpereBowl mongeAmpereDet mongeAmpereDet_apply
  mongeAmpereDet_mongeAmpereBowl mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_isSymm mongeAmpereHessian_mongeAmpereBowl)
open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open TauCeti TauCeti.PDE TauCeti.PDE.MongeAmpere
open scoped ContDiff ENNReal Gradient Laplacian Matrix NNReal RealInnerProductSpace

namespace PaperLib.MongeAmpere.Regularity

section Helpers

private lemma oneDim_hessian_eq_det_smul_one
    (u : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    mongeAmpereHessian u x = mongeAmpereDet u x • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  change mongeAmpereHessian u x 0 0 =
    (mongeAmpereDet u x • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    ← det_mongeAmpereHessian, Matrix.det_fin_one]

private lemma oneDim_norm_iteratedFDeriv_two_eq_abs_det
    (u : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖iteratedFDeriv ℝ 2 u x‖ = |mongeAmpereDet u x| := by
  let g : ℝ → ℝ := u ∘ PDE.oneDimEquiv.symm
  have hu : u = g ∘ PDE.oneDimEquiv := funext fun z ↦ by
    dsimp only [g, Function.comp_def]; rw [PDE.oneDimEquiv.symm_apply_apply]
  rw [hu, PDE.norm_iteratedFDeriv_comp_oneDimEquiv 2 g x,
    PDE.mongeAmpereDet_comp_oneDimEquiv g x, iteratedDeriv_succ, iteratedDeriv_one,
    Real.norm_eq_abs]

private lemma oneDim_edist_iteratedFDeriv_two_eq_edist_det
    (u : EuclideanSpace ℝ (Fin 1) → ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    edist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) =
      edist (mongeAmpereDet u x) (mongeAmpereDet u y) := by
  let g : ℝ → ℝ := u ∘ PDE.oneDimEquiv.symm
  have hu : u = g ∘ PDE.oneDimEquiv := funext fun z ↦ by
    dsimp only [g, Function.comp_def]; rw [PDE.oneDimEquiv.symm_apply_apply]
  rw [hu, PDE.edist_iteratedFDeriv_comp_oneDimEquiv 2 g x y,
    PDE.mongeAmpereDet_comp_oneDimEquiv g x, PDE.mongeAmpereDet_comp_oneDimEquiv g y,
    iteratedDeriv_succ, iteratedDeriv_one]

private lemma laplacian_memLp_and_eLpNorm_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : ℝ≥0∞} {C₀ : ℝ}
    (hmem : MemLp (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω))
    (hnorm : eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ≤ ENNReal.ofReal C₀) :
    MemLp (Δ u) q (volume.restrict Ω) ∧
      eLpNorm (Δ u) q (volume.restrict Ω) ≤ ENNReal.ofReal ((n : ℝ) * C₀) := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ ![b i, b i]
  have hL_eq : Δ u = L ∘ iteratedFDeriv ℝ 2 u := funext fun x ↦
    TauCeti.laplacian_eq_traceL_iteratedFDeriv u x
  have hL_bound : ∀ H, ‖L H‖ ≤ (n : ℝ) * ‖H‖ := fun H ↦ by
    have hsum : ‖L H‖ ≤ ∑ i, ‖H ![b i, b i]‖ := by
      simpa only [L, FunLike.coe_sum, Finset.sum_apply,
        ContinuousMultilinearMap.apply_apply] using norm_sum_le _ _
    refine hsum.trans ?_
    calc ∑ i, ‖H ![b i, b i]‖
        ≤ ∑ _i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))), ‖H‖ := Finset.sum_le_sum fun i _ ↦ by
          have hle := H.le_opNorm ![b i, b i]
          simpa [Fin.prod_univ_two, b.norm_eq_one] using hle
      _ = (n : ℝ) * ‖H‖ := by simp
  have hmeasΔ : AEStronglyMeasurable (Δ u) (volume.restrict Ω) := by
    rw [hL_eq]; exact L.continuous.comp_aestronglyMeasurable hmem.aestronglyMeasurable
  have hnormΔ : eLpNorm (Δ u) q (volume.restrict Ω) ≤ ENNReal.ofReal ((n : ℝ) * C₀) := by
    have hpt : ∀ x, ‖Δ u x‖ₑ ≤ ‖((n : ℝ) • iteratedFDeriv ℝ 2 u) x‖ₑ := fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), hL_eq]
      exact hL_bound (iteratedFDeriv ℝ 2 u x)
    have h1 : eLpNorm (Δ u) q (volume.restrict Ω) ≤
        ENNReal.ofReal (n : ℝ) * eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) := by
      calc eLpNorm (Δ u) q (volume.restrict Ω)
          ≤ eLpNorm ((n : ℝ) • iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) :=
            eLpNorm_mono_eNorm hmeasΔ hpt
        _ = ‖(n : ℝ)‖ₑ * eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) :=
            eLpNorm_const_smul (n : ℝ) (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω)
        _ = ENNReal.ofReal (n : ℝ) * eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) := by
            rw [← ofReal_norm, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    calc eLpNorm (Δ u) q (volume.restrict Ω)
        ≤ ENNReal.ofReal (n : ℝ) * eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) := h1
      _ ≤ ENNReal.ofReal (n : ℝ) * ENNReal.ofReal C₀ :=
          mul_le_mul_of_nonneg_left hnorm zero_le
      _ = ENNReal.ofReal ((n : ℝ) * C₀) := (ENNReal.ofReal_mul (Nat.cast_nonneg n)).symm
  exact ⟨lt_of_le_of_lt hnormΔ ENNReal.ofReal_lt_top, hnormΔ⟩

end Helpers

/-! ### Section 1: Exact 1D Trudinger–Wang global `C^{2,β₀}` boundary regularity -/

section OneDimGlobalC2Alpha

/-- **Exact 1D Trudinger–Wang global `C^{2,β₀}` boundary regularity** on bounded uniformly convex
`C³` domains `Ω ⊆ ℝ¹`: combines global `C^{1,α}` bounds with the exact 1D Hessian-determinant
identification `iteratedFDeriv ℝ 2 u ↔ mongeAmpereDet u` and unit cofactor
`mongeAmpereCofactor u = 1` under standard Lean axioms. -/
theorem trudingerWang_global_c2alpha_dim_one
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Kf Mφ : ℝ} {β₀ : ℝ≥0}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin 1) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        HolderOnWith Kf.toNNReal β₀ (mongeAmpereDet u) Ω →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, |u x| ≤ C₂ ∧ ‖∇ u x‖ ≤ C₂ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₂) ∧
        HolderOnWith C₂.toNNReal β₀ (iteratedFDeriv ℝ 2 u) Ω ∧
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam Lam ∧
        UniformlyEllipticOn Ω (mongeAmpereCofactor u) 1 1 := by
  obtain ⟨hn, hopen, hbdd, hne, hconv, W, ρ, c, hW, hclW, _, hρ3, hc, hsign, hfr, hhess⟩ :=
    (isUniformlyConvexDomainOfClass_iff 3 Ω).mp hΩ
  obtain ⟨_, C₁, _, _, hC₁, hc1⟩ :=
    mongeAmpere_global_c1alpha_proved hn hopen hbdd hne hconv hW hclW hρ3 hc
      hlam hlamLam hMφ hsign hfr hhess
  refine ⟨max C₁ (max Lam Kf), lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun {u φ} hu_c hu_cd hu_conv hdet hhol hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  have hdet' : ∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam :=
    fun x hx ↦ by simpa only [← mongeAmpereDet_apply] using hdet x hx
  obtain ⟨hbds, _⟩ := hc1 hu_c hu_cd hu_conv hdet' hφ_c hφ_cd hφ_b hbdry
  have hC1_le : C₁ ≤ max C₁ (max Lam Kf) := le_max_left _ _
  have hLam_le : Lam ≤ max C₁ (max Lam Kf) := (le_max_left _ _).trans (le_max_right _ _)
  have hKf_le : Kf ≤ max C₁ (max Lam Kf) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_, ?_, ?_⟩
  · refine ⟨(hbds x hx).1.trans hC1_le, (hbds x hx).2.trans hC1_le, ?_⟩
    rw [oneDim_norm_iteratedFDeriv_two_eq_abs_det,
      abs_of_pos (lt_of_lt_of_le hlam (hdet x hx).1)]
    exact (hdet x hx).2.trans hLam_le
  · rw [oneDim_edist_iteratedFDeriv_two_eq_edist_det]
    exact (hhol x hx y hy).trans
      (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal hKf_le))
        zero_le)
  · exact (uniformlyEllipticOn_congr (fun x _ ↦ oneDim_hessian_eq_det_smul_one u x)).mpr
      (uniformlyEllipticOn_smul_one Ω (mongeAmpereDet u) hlam hlamLam fun x hx ↦ hdet x hx)
  · exact (uniformlyEllipticOn_congr (fun x _ ↦ PDE.mongeAmpereCofactor_oneDim u x)).mpr
      (uniformlyEllipticOn_const_one_one Ω)

end OneDimGlobalC2Alpha

/-! ### Section 2: Global `C^{1,α}` and `W^{2, 1+ε}` regularity on uniformly convex `C³` domains -/

section GlobalC3Regularity

/-- **Global `C^{1,α}` boundary regularity** on a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ`
(`n ≥ 1`), unpacking `IsUniformlyConvexDomainOfClass 3 Ω` into `mongeAmpere_global_c1alpha_proved`
under standard Lean axioms. -/
theorem mongeAmpere_global_c1alpha_c3_domain {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (α₀ : ℝ≥0) (C₁ : ℝ), 0 < α₀ ∧ α₀ < 1 ∧ 0 < C₁ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, |u x| ≤ C₁ ∧ ‖∇ u x‖ ≤ C₁) ∧ HolderOnWith C₁.toNNReal α₀ (∇ u) Ω := by
  obtain ⟨hn, hopen, hbdd, hne, hconv, W, ρ, c, hW, hclW, _, hρ3, hc, hsign, hfr, hhess⟩ :=
    (isUniformlyConvexDomainOfClass_iff 3 Ω).mp hΩ
  obtain ⟨α₀, C₁, hα₀, hα₀1, hC₁, hc1⟩ :=
    mongeAmpere_global_c1alpha_proved hn hopen hbdd hne hconv hW hclW hρ3 hc
      hlam hlamLam hMφ hsign hfr hhess
  refine ⟨α₀, C₁, hα₀, hα₀1, hC₁, fun {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  exact hc1 hu_c hu_cd hu_conv
    (fun x hx ↦ by simpa only [← mongeAmpereDet_apply] using hdet x hx)
    hφ_c hφ_cd hφ_b hbdry

/-- **Global `W^{2, 1+ε}` boundary regularity** on a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ`
(`n ≥ 1`), unpacking `IsUniformlyConvexDomainOfClass 3 Ω` into `exists_global_w2_one_plus_eps` and
yielding uniform `L^q` Hessian, Laplacian, and Sobolev `W^{2,q}` bounds for `q ∈ (1, ∞)` under
standard Lean axioms. -/
theorem mongeAmpere_global_w2_one_plus_eps_c3_domain {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (q : ℝ≥0∞) (C₀ : ℝ), 1 < q ∧ q ≠ ⊤ ∧ 0 < C₀ ∧
      ∀ [Fact (1 ≤ q)], ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        MemLp (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ∧
          eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ≤ ENNReal.ofReal C₀ ∧
          MemLp (Δ u) q (volume.restrict Ω) ∧
          eLpNorm (Δ u) q (volume.restrict Ω) ≤ ENNReal.ofReal C₀ ∧
          ∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ q 2,
            (Wkp.value 2 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
            ‖uW‖ ≤ C₀ := by
  obtain ⟨hn, hopen, hbdd, hne, hconv, W, ρ, c, hW, hclW, _, hρ3, hc, hsign, hfr, hhess⟩ :=
    (isUniformlyConvexDomainOfClass_iff 3 Ω).mp hΩ
  obtain ⟨q, C₀, hq1, hq_top, hC₀, hw2⟩ :=
    exists_global_w2_one_plus_eps hn hopen hbdd hne hconv hW hclW hρ3 hc hsign hfr hhess
      hlam hlamLam hMφ
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC₀_le : C₀ ≤ (n : ℝ) * C₀ := by nlinarith
  refine ⟨q, (n : ℝ) * C₀, hq1, hq_top, mul_pos (Nat.cast_pos.mpr hn) hC₀,
    fun [Fact (1 ≤ q)] {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  obtain ⟨hmem, hnorm, uW, huW_ae, huW_norm⟩ :=
    hw2 hu_c hu_cd hu_conv
      (fun x hx ↦ by simpa only [← mongeAmpereDet_apply] using hdet x hx)
      hφ_c hφ_cd hφ_b hbdry
  obtain ⟨hmemΔ, hnormΔ⟩ := laplacian_memLp_and_eLpNorm_le hmem hnorm
  exact ⟨hmem, hnorm.trans (ENNReal.ofReal_le_ofReal hC₀_le), hmemΔ, hnormΔ, uW, huW_ae,
    huW_norm.trans hC₀_le⟩

end GlobalC3Regularity

/-! ### Section 3: General `n ≥ 1` global `C^{2,γ}`, uniform ellipticity & `C^{4,α}` existence -/

section GeneralHigherRegularity

/-- **Global up-to-the-boundary `C^{2,γ}` regularity on uniformly convex `C⁵` domains** (`n ≥ 1`):
provides a universal Hölder exponent `γ ∈ (0, 1)`, global `C²` and `C^{2,γ}` Hessian bounds, and
uniform ellipticity of both `mongeAmpereHessian u` and `mongeAmpereCofactor u` under standard Lean
axioms. -/
theorem mongeAmpere_global_c2gamma_c5_domain {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {c_g C_g K_g Mφ : ℝ}
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg : 0 ≤ K_g) (hMφ : 0 ≤ Mφ) :
    ∃ (γ C₂ : ℝ≥0) (M₂ lam_H Lam_H lam_U Lam_U : ℝ),
      0 < γ ∧ γ < 1 ∧ 0 < M₂ ∧ 0 < lam_H ∧ lam_H ≤ Lam_H ∧ 0 < lam_U ∧ lam_U ≤ Lam_U ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
        {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
        {D2u : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
        (∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ j ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M₂) ∧
        HolderOnWith C₂ γ (iteratedFDeriv ℝ 2 u) Ω ∧
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H ∧
        UniformlyEllipticOn Ω (mongeAmpereCofactor u) lam_U Lam_U :=
  exists_mongeAmpere_c2gamma_bound hΩ hc_g hCg hKg hMφ

/-- **Global `C²` estimate and uniform ellipticity on uniformly convex `C⁴` domains** (`n ≥ 1`):
bounds `iteratedFDeriv ℝ m u` (`m ≤ 2`) and establishes `UniformlyEllipticOn` for both
`mongeAmpereHessian u` and `mongeAmpereCofactor u` under standard Lean axioms. -/
theorem mongeAmpere_global_uniformlyElliptic_c4_domain {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 4 Ω)
    {c_g C_g K_g Mφ : ℝ}
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg : 0 ≤ K_g) (hMφ : 0 ≤ Mφ) :
    ∃ (M₂ lam_H Lam_H lam_U Lam_U : ℝ),
      0 < M₂ ∧ 0 < lam_H ∧ lam_H ≤ Lam_H ∧ 0 < lam_U ∧ lam_U ≤ Lam_U ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
        {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
        {D2u : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
        (∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ m ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M₂) ∧
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H ∧
        UniformlyEllipticOn Ω (mongeAmpereCofactor u) lam_U Lam_U :=
  exists_mongeAmpere_c2_bound_of_g_bounds hΩ hc_g hCg hKg hMφ

/-- **Global `C^{4,α}` existence and uniqueness for the Monge–Ampère Dirichlet problem** on every
bounded uniformly convex `C⁵` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), valid for arbitrary `n` via `hΩ.dim_pos`
under standard Lean axioms. -/
theorem mongeAmpere_dirichlet_c4alpha_existsUnique_c5_domain {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (g : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) {c_g : ℝ} (hc_g : 0 < c_g)
    (hg_pos : ∀ x (hx : x ∈ Ω), c_g ≤ g ⟨x, subset_closure hx⟩) :
    ∃! u : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ,
      ConvexOn ℝ Ω u.toAmbientFun ∧
      (∀ z (hz : z ∈ frontier Ω), u ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
      (∀ x (hx : x ∈ Ω), mongeAmpereDet u.toAmbientFun x = g ⟨x, subset_closure hx⟩) := by
  rcases n with _ | m
  · exact absurd hΩ.dim_pos (Nat.not_lt_zero 0)
  · exact existsUnique_mongeAmpere_dirichlet_c4alpha hΩ hα hα1 hMφ hφ_cont hφ_cd hφ_bdd g
      hc_g hg_pos

end GeneralHigherRegularity

/-! ### Section 4: Non-degenerate radial, 1D, and degenerate sharpness witnesses -/

section Witnesses

/-- **Non-degenerate radial witness**: on `ball x₀ R ⊆ ℝⁿ` (`n ≥ 1`, `R > 0`, `α > 0`), the radial
Dirichlet bowl `u(x) = (α / 2) (‖x - x₀‖² - R²)` satisfies global `C^{2,β}` estimates for every
`β : ℝ≥0`, exact determinant `αⁿ`, and uniform ellipticity of both Hessian (`α, α`) and cofactor
(`α^{n-1}, α^{n-1}`). -/
private theorem boundaryRegularityC2Alpha_radialBowl_witness {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R α : ℝ} (hR : 0 < R) (hα : 0 < α) (β : ℝ≥0) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ R
    let u : EuclideanSpace ℝ (Fin n) → ℝ := mongeAmpereBowl α x₀ R
    IsUniformlyConvexDomainOfClass ⊤ Ω ∧
      ContinuousOn u (closure Ω) ∧ ContDiff ℝ ⊤ u ∧ ConvexOn ℝ Ω u ∧
      (∀ z ∈ frontier Ω, u z = 0) ∧ (∀ x ∈ Ω, mongeAmpereDet u x = α ^ n) ∧
      (∀ x ∈ Ω, |u x| ≤ (α / 2) * R ^ 2 ∧ ‖∇ u x‖ ≤ α * R ∧ ‖iteratedFDeriv ℝ 2 u x‖ = α) ∧
      HolderOnWith 0 β (iteratedFDeriv ℝ 2 u) Ω ∧
      UniformlyEllipticOn Ω (mongeAmpereHessian u) α α ∧
      UniformlyEllipticOn Ω (mongeAmpereCofactor u) (α ^ (n - 1)) (α ^ (n - 1)) := by
  intro Ω u
  have hu_eq : u = mongeAmpereParaboloid α x₀ 0 (-(α / 2 * R ^ 2)) :=
    mongeAmpereBowl_eq_mongeAmpereParaboloid α x₀ R
  have hu_cd : ContDiff ℝ ⊤ u := hu_eq ▸ contDiff_mongeAmpereParaboloid α x₀ 0 _
  have hu_conv : ConvexOn ℝ Ω u :=
    hu_eq ▸ (convexOn_mongeAmpereParaboloid hα.le x₀ 0 _).subset (subset_univ Ω) (convex_ball x₀ R)
  have hu_grad : ∀ x, ∇ u x = α • (x - x₀) := fun x ↦ by
    rw [hu_eq, gradient_mongeAmpereParaboloid]; simp
  have hu_d2 : ∀ x m, iteratedFDeriv ℝ 2 u x m = α * ⟪m 0, m 1⟫_ℝ := fun x m ↦ by
    have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
    rw [hm, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← dotProduct_mongeAmpereHessian_mulVec, mongeAmpereHessian_mongeAmpereBowl,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have hu_d2_eq : ∀ x y, iteratedFDeriv ℝ 2 u x = iteratedFDeriv ℝ 2 u y := fun x y ↦ by
    ext m; rw [hu_d2 x m, hu_d2 y m]
  have hu_d2_norm : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ = α := fun x ↦ by
    refine le_antisymm ?_ ?_
    · refine ContinuousMultilinearMap.opNorm_le_bound hα.le fun m ↦ ?_
      rw [hu_d2, Real.norm_eq_abs, abs_mul, abs_of_pos hα, Fin.prod_univ_two]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (m 0) (m 1)) hα.le
    · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
      have hle := (iteratedFDeriv ℝ 2 u x).le_opNorm ![e₀, e₀]
      simpa [hu_d2, real_inner_self_eq_norm_sq, he₀, abs_of_pos hα, Fin.prod_univ_two] using hle
  refine ⟨isUniformlyConvexDomainOfClass_ball hn ⊤ x₀ hR, hu_cd.continuous.continuousOn, hu_cd,
    hu_conv, fun z hz ↦ mongeAmpereBowl_eq_zero_of_mem_sphere (frontier_ball x₀ hR.ne' ▸ hz),
    fun x _ ↦ mongeAmpereDet_mongeAmpereBowl α x₀ R x, fun x hx ↦ ?_, fun x _ y _ ↦ ?_, ?_, ?_⟩
  · have hxn : ‖x - x₀‖ < R := by simpa [Ω, mem_ball, dist_eq_norm] using hx
    have hsq_le : ‖x - x₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
    refine ⟨?_, ?_, hu_d2_norm x⟩
    · dsimp only [u]
      rw [mongeAmpereBowl_apply, abs_mul, abs_of_pos (half_pos hα),
        abs_of_nonpos (sub_nonpos.mpr hsq_le)]
      nlinarith [sq_nonneg ‖x - x₀‖]
    · rw [hu_grad x, norm_smul, Real.norm_eq_abs, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left hxn.le hα.le
  · rw [hu_d2_eq x y, edist_self]; exact zero_le
  · exact (uniformlyEllipticOn_congr (fun x _ ↦ mongeAmpereHessian_mongeAmpereBowl α x₀ R x)).mpr
      (uniformlyEllipticOn_const_smul_one_self Ω hα)
  · exact (uniformlyEllipticOn_congr
      (fun x _ ↦ mongeAmpereCofactor_mongeAmpereBowl α x₀ R x)).mpr
      (uniformlyEllipticOn_const_smul_one_self Ω (pow_pos hα (n - 1)))

/-- **Non-trivial 1D boundary regularity witness**: on the open interval
`PDE.oneDimEquiv ⁻¹' Ioo a b` (`a < b`, `c > 0`), the quadratic Dirichlet solution
`u(x) = (c / 2) (x 0 - a) (x 0 - b)` vanishes on the boundary, satisfies `mongeAmpereDet u = c`,
`‖iteratedFDeriv ℝ 2 u‖ = c`, `HolderOnWith 0 β (iteratedFDeriv ℝ 2 u) Ω`, and uniform ellipticity
of both Hessian and cofactor. -/
private theorem boundaryRegularityC2Alpha_oneDim_witness {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    (β : ℝ≥0) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := PDE.oneDimEquiv ⁻¹' Ioo a b
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (c / 2) * (x 0 - a) * (x 0 - b)
    IsUniformlyConvexDomainOfClass ⊤ Ω ∧
      ContinuousOn u (closure Ω) ∧ ContDiff ℝ ⊤ u ∧ ConvexOn ℝ Ω u ∧
      (∀ z ∈ frontier Ω, u z = 0) ∧ (∀ x ∈ Ω, mongeAmpereDet u x = c) ∧
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ = c) ∧
      HolderOnWith 0 β (iteratedFDeriv ℝ 2 u) Ω ∧
      UniformlyEllipticOn Ω (mongeAmpereHessian u) c c ∧
      UniformlyEllipticOn Ω (mongeAmpereCofactor u) 1 1 := by
  intro Ω u
  let x₀ : EuclideanSpace ℝ (Fin 1) := PDE.oneDimEquiv.symm ((a + b) / 2)
  let R : ℝ := (b - a) / 2
  have hR : 0 < R := half_pos (sub_pos.mpr hab)
  have hΩ_eq : Ω = ball x₀ R := by
    ext x
    simp only [Ω, mem_preimage, mem_Ioo, PDE.oneDimEquiv_apply, mem_ball, dist_eq_norm, x₀, R]
    have hnorm : ‖x - PDE.oneDimEquiv.symm ((a + b) / 2)‖ = |x 0 - (a + b) / 2| := by
      rw [← PDE.oneDimEquiv.norm_map, map_sub, PDE.oneDimEquiv_apply,
        LinearIsometryEquiv.apply_symm_apply, Real.norm_eq_abs]
    rw [hnorm, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith
  have hu_eq : u = mongeAmpereBowl c x₀ R := funext fun x ↦ by
    have hnorm : ‖x - x₀‖ ^ 2 = (x 0 - (a + b) / 2) ^ 2 := by
      have h1 : ‖x - x₀‖ = |x 0 - (a + b) / 2| := by
        rw [← PDE.oneDimEquiv.norm_map, map_sub, PDE.oneDimEquiv_apply,
          show PDE.oneDimEquiv x₀ = (a + b) / 2 from LinearIsometryEquiv.apply_symm_apply _ _,
          Real.norm_eq_abs]
      rw [h1, sq_abs]
    simp only [u, mongeAmpereBowl_apply, hnorm, R]
    ring
  obtain ⟨hdom, hcont, hcd, hconv, hfr, hdet, hbds, hhol, hH, hU⟩ :=
    boundaryRegularityC2Alpha_radialBowl_witness Nat.one_pos x₀ hR hc β
  rw [← hΩ_eq] at hdom hcont hconv hfr hdet hbds hhol hH hU
  rw [← hu_eq] at hcont hcd hconv hfr hdet hbds hhol hH hU
  refine ⟨hdom, hcont, hcd, hconv, hfr, fun x hx ↦ by simpa using hdet x hx,
    fun x hx ↦ (hbds x hx).2.2, hhol, hH, by simpa using hU⟩

/-- **Degenerate sharpness witness**: on `ball 0 1 ⊆ ℝ²`, the smooth convex function
`u(x) = (x 0)² / 2` satisfies `mongeAmpereDet u = 0` everywhere on `Ω`, and neither
`mongeAmpereHessian u` nor `mongeAmpereCofactor u` is uniformly elliptic on `Ω` for any
constants `lam, Lam : ℝ`. -/
private theorem boundaryRegularityC2Alpha_degenerate_sharpness_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 / 2
    IsUniformlyConvexDomainOfClass ⊤ Ω ∧
      ContinuousOn u (closure Ω) ∧ ContDiff ℝ ⊤ u ∧ ConvexOn ℝ Ω u ∧
      (∀ x ∈ Ω, mongeAmpereDet u x = 0) ∧
      (∀ lam Lam : ℝ, ¬ UniformlyEllipticOn Ω (mongeAmpereHessian u) lam Lam) ∧
      (∀ lam Lam : ℝ, ¬ UniformlyEllipticOn Ω (mongeAmpereCofactor u) lam Lam) := by
  intro Ω u
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hdom : IsUniformlyConvexDomainOfClass ⊤ Ω :=
    isUniformlyConvexDomainOfClass_ball (by norm_num) ⊤ 0 zero_lt_one
  have hcd : ContDiff ℝ ⊤ u := (p₀.contDiff.pow 2).div_const 2
  have hcont : ContinuousOn u (closure Ω) := hcd.continuous.continuousOn
  have hconv : ConvexOn ℝ Ω u := by
    have hsq : ConvexOn ℝ (univ : Set ℝ) (fun t : ℝ ↦ t ^ 2 / 2) := by
      simpa [div_eq_inv_mul] using (even_two.convexOn_pow).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact (hsq.comp_linearMap p₀.toLinearMap).subset (subset_univ Ω) (convex_ball 0 1)
  have hu_fderiv : fderiv ℝ u = fun x ↦ (x 0) • p₀ := funext fun x ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (p₀ y) ^ 2) ((2 * p₀ x) • p₀) x := by
      simpa [Function.comp_def, pow_one] using
        (hasDerivAt_pow 2 (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
    have hd : HasFDerivAt u _ x := (h1.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [u, p₀]; ring)
    rw [hd.fderiv]; ext w; simp [p₀]; ring
  have hdet : ∀ x ∈ Ω, mongeAmpereDet u x = 0 := fun x _ ↦ by
    have hd2 : fderiv ℝ (fderiv ℝ u) x = p₀.smulRight p₀ := by
      rw [hu_fderiv]; exact (p₀.hasFDerivAt.smul_const p₀).fderiv
    have hhess : mongeAmpereHessian u x =
        Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
      ext i j; rw [mongeAmpereHessian_apply, hd2, ContinuousLinearMap.smulRight_apply]
      simp only [smul_apply, smul_eq_mul, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> simp [p₀]
    rw [← det_mongeAmpereHessian, hhess, Matrix.det_fin_two]; simp
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := mem_ball_self zero_lt_one
  have hu_cd2 : ContDiffAt ℝ 2 u 0 := (hcd.of_le (by norm_num)).contDiffAt
  refine ⟨hdom, hcont, hcd, hconv, hdet, fun lam Lam hH ↦ ?_, fun lam Lam hU ↦ ?_⟩
  · have hpow := hH.pow_card_le_det h0_mem (mongeAmpereHessian_isSymm hu_cd2)
    rw [det_mongeAmpereHessian, hdet 0 h0_mem, Fintype.card_fin] at hpow
    have hpos : 0 < lam ^ 2 := pow_pos hH.pos 2
    linarith
  · have hpow := hU.pow_card_le_det h0_mem (mongeAmpereCofactor_isSymm hu_cd2)
    rw [det_mongeAmpereCofactor, hdet 0 h0_mem, Fintype.card_fin] at hpow
    norm_num at hpow
    exact hU.pos.ne' hpow

end Witnesses

end PaperLib.MongeAmpere.Regularity
