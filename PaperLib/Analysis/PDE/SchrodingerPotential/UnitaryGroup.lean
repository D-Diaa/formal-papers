module

public import PaperLib.Analysis.PDE.SchrodingerPotential.Laplacian
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich
public import TauCeti.Analysis.Normed.Operator.LinearPMap.RelativeBound
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Kato–Rellich Self-Adjointness and Stone's Unitary Group for Semiclassical Hamiltonians

Constructs the self-adjoint semiclassical Schrödinger Hamiltonian
`H^ε_V = -(ε² / 2) Δ + V` on `L²(E, ℂ)` with exact domain `H²(E, ℂ)` and its unitary propagator
`exp(-i t H^ε_V / ε)` via Kato–Rellich perturbation and Stone's theorem, proved entirely under
standard Lean axioms:

1. **Self-adjoint semiclassical Hamiltonian**: `0`-relative boundedness
   `isRelativelyBounded_potentialPMap`, self-adjointness `isSelfAdjoint_kineticPMap` of
   `(-(ε² / 2)) • laplacianPMap` for `ε ≠ 0`, Kato–Rellich self-adjointness
   `isSelfAdjoint_semiclassicalHamiltonian` of `semiclassicalHamiltonian ε V hV`, and quadratic-form
   semiboundedness `re_inner_semiclassicalHamiltonian_ge`.
2. **Unitary `C₀`-group and Cauchy uniqueness**: `schrodingerPotentialGroup` via Stone's theorem,
   unitarity and uniqueness, exact `L²`-norm and inner-product conservation, generator
   characterization, exact `H²` domain invariance, operator commutation
   `semiclassicalHamiltonian_schrodingerPotentialGroup`, the strong Cauchy equation
   `i ε ∂_t ψ = H^ε_V ψ`, and uniqueness of strong solutions on `ℝ` and `[0, T]`
   (`eq_schrodingerPotentialGroup_of_hasDerivAt`, `eq_schrodingerPotentialGroup_of_hasDerivAt_Icc`).
3. **Non-vacuity and sharpness witnesses**: nontrivial Gaussian evolution on `ℝ` with
   `(1 + x²)⁻¹`, and failure of symmetry, self-adjointness, unitarity, and `L²`-norm
   conservation for the imaginary potential `V = i`.

## Main declarations

* `PDE.isRelativelyBounded_potentialPMap`, `PDE.isSelfAdjoint_kineticPMap`,
  `PDE.semiclassicalHamiltonian`, `PDE.semiclassicalHamiltonian_def`,
  `PDE.semiclassicalHamiltonian_domain`, `PDE.semiclassicalHamiltonian_apply`,
  `PDE.semiclassicalHamiltonian_apply_sobolevToLp2`,
  `PDE.isSelfAdjoint_semiclassicalHamiltonian`, `PDE.re_inner_semiclassicalHamiltonian_ge`.
* `PDE.schrodingerPotentialGroup`, `PDE.isUnitary_schrodingerPotentialGroup`,
  `PDE.complexGenerator_schrodingerPotentialGroup`, `PDE.schrodingerPotentialGroup_eq`,
  `PDE.norm_schrodingerPotentialGroup_apply`, `PDE.inner_schrodingerPotentialGroup_apply`,
  `PDE.schrodingerPotentialGroup_mem_domain`, `PDE.hasDerivAt_schrodingerPotentialGroup`,
  `PDE.hasDerivAt_I_mul_schrodingerPotentialGroup`,
  `PDE.I_mul_deriv_schrodingerPotentialGroup`,
  `PDE.semiclassicalHamiltonian_schrodingerPotentialGroup`,
  `PDE.eq_schrodingerPotentialGroup_of_hasDerivAt`,
  `PDE.eq_schrodingerPotentialGroup_of_hasDerivAt_Icc`.
* `PDE.exists_nontrivial_schrodingerPotentialGroup_real`,
  `PDE.exists_imagPotential_not_selfAdjoint_not_norm_preserving`.
-/

public section

noncomputable section

open MeasureTheory TauCeti PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped ENNReal SchwartzMap BesselPotentialSpace InnerProductSpace
open scoped LinearPMap BoundedContinuousFunction

namespace PDE

/-! ### Part 1: Self-adjoint semiclassical Hamiltonian `-(ε² / 2) Δ + V` -/

section SemiclassicalHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `potentialPMap V hV` is relatively bounded with respect to any partial linear map `A` with
relative bound `b = 0` and constant `a = ‖potentialMulCLM V hV‖`. -/
theorem isRelativelyBounded_potentialPMap (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (A : Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E)) :
    (potentialPMap (E := E) V hV).IsRelativelyBounded A ‖potentialMulCLM (E := E) V hV‖ 0 := by
  rw [potentialPMap_def]
  exact (potentialMulCLM V hV).isRelativelyBounded_toPMap le_top

/-- For every `ε ≠ 0`, the rescaled kinetic operator `(-(ε² / 2)) • laplacianPMap` is self-adjoint
on the exact `H²(E, ℂ)` domain. -/
theorem isSelfAdjoint_kineticPMap {ε : ℝ} (hε : ε ≠ 0) :
    IsSelfAdjoint ((-(ε ^ 2 / 2 : ℝ) : ℂ) • laplacianPMap (E := E)) := by
  have hc : ((-(ε ^ 2 / 2 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr (by positivity : (ε ^ 2 / 2 : ℝ) ≠ 0)
  rw [LinearPMap.isSelfAdjoint_def, LinearPMap.adjoint_smul _ hc, map_neg, Complex.conj_ofReal,
    LinearPMap.isSelfAdjoint_def.mp isSelfAdjoint_laplacianPMap]

/-- The **semiclassical Schrödinger Hamiltonian** `H^ε_V = -(ε² / 2) Δ + V` on `L²(E, ℂ)` with
exact domain `H²(E, ℂ)`. -/
def semiclassicalHamiltonian (ε : ℝ) (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
  ((-(ε ^ 2 / 2 : ℝ) : ℂ) • laplacianPMap) + potentialPMap V hV

/-- Definitional formula for `semiclassicalHamiltonian`. -/
theorem semiclassicalHamiltonian_def (ε : ℝ) (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    semiclassicalHamiltonian (E := E) ε V hV =
      ((-(ε ^ 2 / 2 : ℝ) : ℂ) • laplacianPMap) + potentialPMap V hV := by rfl

/-- The domain of `semiclassicalHamiltonian ε V hV` is `range (sobolevToLp2 _) ≃ H²(E, ℂ)`. -/
@[simp] theorem semiclassicalHamiltonian_domain (ε : ℝ) (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) :
    (semiclassicalHamiltonian (E := E) ε V hV).domain =
      (sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap.range := by
  rw [semiclassicalHamiltonian_def, LinearPMap.add_domain, LinearPMap.smul_domain,
    laplacianPMap_domain, potentialPMap_domain, inf_top_eq]

/-- Pointwise evaluation of `semiclassicalHamiltonian` on its domain. -/
theorem semiclassicalHamiltonian_apply (ε : ℝ) (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (ψ : (semiclassicalHamiltonian (E := E) ε V hV).domain) :
    semiclassicalHamiltonian ε V hV ψ =
      (-(ε ^ 2 / 2 : ℝ) : ℂ) • laplacianPMap ⟨(ψ : Lp ℂ 2 (volume : Measure E)), by
        have h := ψ.2; simpa [semiclassicalHamiltonian_domain] using h⟩ +
        potentialMulCLM V hV (ψ : Lp ℂ 2 (volume : Measure E)) := by
  change ((-(ε ^ 2 / 2 : ℝ) : ℂ) • laplacianPMap) ⟨ψ.1, _⟩ + potentialPMap V hV ⟨ψ.1, _⟩ = _
  rw [LinearPMap.smul_apply, potentialPMap_apply]

/-- Evaluation of `semiclassicalHamiltonian` on a Sobolev element `sobolevToLp2 _ u`. -/
@[simp, grind =] theorem semiclassicalHamiltonian_apply_sobolevToLp2 (ε : ℝ) (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) (u : H^{2}(E, ℂ))
    (hx : sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u ∈
      (semiclassicalHamiltonian (E := E) ε V hV).domain) :
    semiclassicalHamiltonian ε V hV ⟨sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u, hx⟩ =
      (-(ε ^ 2 / 2 : ℝ) : ℂ) • (laplacianH (E := E) ℂ 0 (u.copy (0 + 2) (zero_add 2).symm)).toLp +
        potentialMulCLM V hV (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u) := by
  rw [semiclassicalHamiltonian_apply, laplacianPMap_apply_sobolevToLp2]

/-- **Self-adjointness of `semiclassicalHamiltonian`**: for every `ε ≠ 0` and every real potential
`V ∈ L^∞(E, ℝ)`, `H^ε_V` is self-adjoint on `H²(E, ℂ)` by the Kato–Rellich theorem. -/
theorem isSelfAdjoint_semiclassicalHamiltonian {ε : ℝ} (hε : ε ≠ 0) (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) :
    IsSelfAdjoint (semiclassicalHamiltonian (E := E) ε V hV) := by
  rw [semiclassicalHamiltonian_def]
  exact (isSelfAdjoint_kineticPMap hε).add_of_isRelativelyBounded
    (isFormalAdjoint_potentialPMap V hV) (isRelativelyBounded_potentialPMap V hV _) zero_lt_one

/-- **Semiboundedness of `semiclassicalHamiltonian`**:
`-(eLpNorm V ∞ volume).toReal * ‖ψ‖² ≤ Re ⟪ψ, semiclassicalHamiltonian ε V hV ψ⟫_ℂ`. -/
theorem re_inner_semiclassicalHamiltonian_ge (ε : ℝ) (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E))
    (ψ : (semiclassicalHamiltonian (E := E) ε V hV).domain) :
    -(eLpNorm V ∞ (volume : Measure E)).toReal * ‖(ψ : Lp ℂ 2 (volume : Measure E))‖ ^ 2 ≤
      (⟪(ψ : Lp ℂ 2 (volume : Measure E)), semiclassicalHamiltonian ε V hV ψ⟫_ℂ).re := by
  have hlap : (ψ : Lp ℂ 2 (volume : Measure E)) ∈ (laplacianPMap (E := E)).domain := by
    simpa [semiclassicalHamiltonian_domain] using ψ.2
  rw [semiclassicalHamiltonian_apply, inner_add_right, inner_smul_right, Complex.add_re,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero]
  have hkin : 0 ≤ -(ε ^ 2 / 2) *
      (⟪(ψ : Lp ℂ 2 (volume : Measure E)),
        laplacianPMap ⟨(ψ : Lp ℂ 2 (volume : Measure E)), hlap⟩⟫_ℂ).re :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity))
      (re_inner_laplacianPMap_nonpos ⟨(ψ : Lp ℂ 2 (volume : Measure E)), hlap⟩)
  have habs := (Complex.abs_re_le_norm _).trans
    (norm_inner_potentialMulCLM_self_le V hV (ψ : Lp ℂ 2 (volume : Measure E)))
  linarith [(abs_le.mp habs).1]

end SemiclassicalHamiltonian

/-! ### Part 2: Unitary `C₀`-group and Cauchy evolution via Stone's theorem -/

section SchrodingerGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem isSelfAdjoint_inv_smul_semiclassicalHamiltonian {ε : ℝ} (hε : ε ≠ 0) (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) :
    IsSelfAdjoint ((-(1 / ε : ℝ) : ℂ) • semiclassicalHamiltonian (E := E) ε V hV) := by
  have hc : ((-(1 / ε : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr (one_div_ne_zero hε)
  rw [LinearPMap.isSelfAdjoint_def, LinearPMap.adjoint_smul _ hc, map_neg, Complex.conj_ofReal,
    LinearPMap.isSelfAdjoint_def.mp (isSelfAdjoint_semiclassicalHamiltonian hε V hV)]

/-- The **unitary semiclassical Schrödinger propagator** `exp(-i t H^ε_V / ε)` on `L²(E, ℂ)` with
complex generator `i (-(1 / ε) • H^ε_V)` via Stone's theorem. -/
def schrodingerPotentialGroup (ε : ℝ) (hε : ε ≠ 0) (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) :
    Semigroups.StronglyContinuousGroup (Lp ℂ 2 (volume : Measure E)) :=
  (isSelfAdjoint_inv_smul_semiclassicalHamiltonian hε V hV
    |>.existsUnique_isUnitary_complexGenerator_eq_I_smul).exists.choose

/-- `schrodingerPotentialGroup` is unitary on `L²(E, ℂ)`. -/
theorem isUnitary_schrodingerPotentialGroup (ε : ℝ) (hε : ε ≠ 0) (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) :
    (schrodingerPotentialGroup (E := E) ε hε V hV).IsUnitary :=
  (isSelfAdjoint_inv_smul_semiclassicalHamiltonian hε V hV
    |>.existsUnique_isUnitary_complexGenerator_eq_I_smul).exists.choose_spec.choose

/-- The complex generator of `schrodingerPotentialGroup` is `i • (-(1 / ε) • H^ε_V)`. -/
theorem complexGenerator_schrodingerPotentialGroup (ε : ℝ) (hε : ε ≠ 0) (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) :
    (schrodingerPotentialGroup (E := E) ε hε V hV).complexGenerator
        (isUnitary_schrodingerPotentialGroup ε hε V hV) =
      Complex.I • ((-(1 / ε : ℝ) : ℂ) • semiclassicalHamiltonian (E := E) ε V hV) :=
  (isSelfAdjoint_inv_smul_semiclassicalHamiltonian hε V hV
    |>.existsUnique_isUnitary_complexGenerator_eq_I_smul).exists.choose_spec.choose_spec

/-- Uniqueness of `schrodingerPotentialGroup`: any unitary `C₀`-group with complex generator
`i • (-(1 / ε) • H^ε_V)` equals `schrodingerPotentialGroup ε hε V hV`. -/
theorem schrodingerPotentialGroup_eq {ε : ℝ} (hε : ε ≠ 0) {V : E → ℝ}
    (hV : MemLp V ∞ (volume : Measure E))
    {U : Semigroups.StronglyContinuousGroup (Lp ℂ 2 (volume : Measure E))} (hU : U.IsUnitary)
    (hgen : U.complexGenerator hU =
      Complex.I • ((-(1 / ε : ℝ) : ℂ) • semiclassicalHamiltonian (E := E) ε V hV)) :
    U = schrodingerPotentialGroup ε hε V hV :=
  Semigroups.StronglyContinuousGroup.eq_of_complexGenerator_eq hU
    (isUnitary_schrodingerPotentialGroup ε hε V hV)
    (hgen.trans (complexGenerator_schrodingerPotentialGroup ε hε V hV).symm)

/-- **`L²`-norm conservation**: `‖schrodingerPotentialGroup ε hε V hV t ψ₀‖ = ‖ψ₀‖`. -/
@[simp] theorem norm_schrodingerPotentialGroup_apply (ε : ℝ) (hε : ε ≠ 0) (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) (t : ℝ) (ψ₀ : Lp ℂ 2 (volume : Measure E)) :
    ‖schrodingerPotentialGroup (E := E) ε hε V hV t ψ₀‖ = ‖ψ₀‖ :=
  (isUnitary_schrodingerPotentialGroup ε hε V hV).norm_map t ψ₀

/-- Inner-product preservation for `schrodingerPotentialGroup`. -/
@[simp] theorem inner_schrodingerPotentialGroup_apply (ε : ℝ) (hε : ε ≠ 0) (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) (t : ℝ) (ψ₁ ψ₂ : Lp ℂ 2 (volume : Measure E)) :
    ⟪schrodingerPotentialGroup (E := E) ε hε V hV t ψ₁,
        schrodingerPotentialGroup (E := E) ε hε V hV t ψ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ :=
  (isUnitary_schrodingerPotentialGroup ε hε V hV).inner_map_map t ψ₁ ψ₂

private theorem mem_groupDomain_iff_mem_hamiltonianDomain {ε : ℝ} (hε : ε ≠ 0) {V : E → ℝ}
    (hV : MemLp V ∞ (volume : Measure E)) (ψ : Lp ℂ 2 (volume : Measure E)) :
    ψ ∈ (schrodingerPotentialGroup (E := E) ε hε V hV).domain ↔
      ψ ∈ (semiclassicalHamiltonian (E := E) ε V hV).domain := by
  have hU := isUnitary_schrodingerPotentialGroup (E := E) ε hε V hV
  have h1 := ((schrodingerPotentialGroup (E := E) ε hε V hV).mem_complexDomain_iff hU ψ).symm
  have h2 : ψ ∈ (schrodingerPotentialGroup (E := E) ε hε V hV).complexDomain hU ↔
      ψ ∈ (semiclassicalHamiltonian (E := E) ε V hV).domain := by
    rw [← (schrodingerPotentialGroup (E := E) ε hε V hV).complexGenerator_domain hU,
      complexGenerator_schrodingerPotentialGroup, LinearPMap.smul_domain, LinearPMap.smul_domain]
  exact h1.trans h2

/-- **Invariance of the `H²` domain**: if `ψ₀ ∈ dom(H^ε_V)`, then
`schrodingerPotentialGroup ε hε V hV t ψ₀ ∈ dom(H^ε_V)` for all `t ∈ ℝ`. -/
theorem schrodingerPotentialGroup_mem_domain {ε : ℝ} (hε : ε ≠ 0) {V : E → ℝ}
    (hV : MemLp V ∞ (volume : Measure E)) {ψ₀ : Lp ℂ 2 (volume : Measure E)}
    (hψ₀ : ψ₀ ∈ (semiclassicalHamiltonian (E := E) ε V hV).domain) (t : ℝ) :
    schrodingerPotentialGroup (E := E) ε hε V hV t ψ₀ ∈
      (semiclassicalHamiltonian (E := E) ε V hV).domain := by
  set U := schrodingerPotentialGroup (E := E) ε hε V hV
  have hUdom : ψ₀ ∈ U.domain := (mem_groupDomain_iff_mem_hamiltonianDomain hε hV ψ₀).2 hψ₀
  exact (mem_groupDomain_iff_mem_hamiltonianDomain hε hV _).1 (U.map_mem_domain ⟨ψ₀, hUdom⟩ t)

private theorem I_mul_neg_I_div_eq_one {ε : ℝ} (hε : ε ≠ 0) :
    (Complex.I * (ε : ℂ)) * (-(Complex.I / (ε : ℂ))) = 1 := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  calc (Complex.I * (ε : ℂ)) * (-(Complex.I / (ε : ℂ)))
      = -(Complex.I * Complex.I) * ((ε : ℂ) / (ε : ℂ)) := by ring
    _ = 1 := by rw [Complex.I_mul_I, div_self hεC]; ring

/-- **Cauchy evolution on `H²(E, ℂ)`**: for `ψ₀ ∈ dom(H^ε_V)`, the orbit
`t ↦ schrodingerPotentialGroup ε hε V hV t ψ₀` is everywhere differentiable in `L²(E, ℂ)` with
derivative `-(i / ε) H^ε_V (ψ(t))`. -/
theorem hasDerivAt_schrodingerPotentialGroup {ε : ℝ} (hε : ε ≠ 0) {V : E → ℝ}
    (hV : MemLp V ∞ (volume : Measure E))
    (ψ₀ : (semiclassicalHamiltonian (E := E) ε V hV).domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerPotentialGroup (E := E) ε hε V hV s
        (ψ₀ : Lp ℂ 2 (volume : Measure E)))
      ((-(Complex.I / (ε : ℂ))) • semiclassicalHamiltonian (E := E) ε V hV
        ⟨schrodingerPotentialGroup (E := E) ε hε V hV t (ψ₀ : Lp ℂ 2 (volume : Measure E)),
          schrodingerPotentialGroup_mem_domain hε hV ψ₀.2 t⟩) t := by
  set U := schrodingerPotentialGroup (E := E) ε hε V hV
  have hU := isUnitary_schrodingerPotentialGroup (E := E) ε hε V hV
  have hψ₀U : (ψ₀ : Lp ℂ 2 (volume : Measure E)) ∈ U.domain :=
    (mem_groupDomain_iff_mem_hamiltonianDomain hε hV ψ₀).2 ψ₀.2
  let x₀ : U.domain := ⟨ψ₀, hψ₀U⟩
  have hderiv := U.hasDerivAt x₀ t; have hmap := U.generator_map x₀ t
  have hUtC : U t (ψ₀ : Lp ℂ 2 (volume : Measure E)) ∈ (U.complexGenerator hU).domain := by
    rw [U.complexGenerator_domain hU, U.mem_complexDomain_iff hU]; exact U.map_mem_domain x₀ t
  have hUtH : U t (ψ₀ : Lp ℂ 2 (volume : Measure E)) ∈
      (semiclassicalHamiltonian (E := E) ε V hV).domain :=
    schrodingerPotentialGroup_mem_domain hε hV ψ₀.2 t
  have hcg := U.complexGenerator_apply hU ⟨U t (ψ₀ : Lp ℂ 2 (volume : Measure E)), hUtC⟩
  dsimp only at hcg
  have hUtS : U t (ψ₀ : Lp ℂ 2 (volume : Measure E)) ∈
      (Complex.I • ((-(1 / ε : ℝ) : ℂ) • semiclassicalHamiltonian (E := E) ε V hV)).domain := by
    rw [LinearPMap.smul_domain, LinearPMap.smul_domain]; exact hUtH
  have hcg_eq : U.complexGenerator hU =
      Complex.I • ((-(1 / ε : ℝ) : ℂ) • semiclassicalHamiltonian (E := E) ε V hV) :=
    complexGenerator_schrodingerPotentialGroup ε hε V hV
  have hgen : U.complexGenerator hU ⟨U t (ψ₀ : Lp ℂ 2 (volume : Measure E)), hUtC⟩ =
      (Complex.I • ((-(1 / ε : ℝ) : ℂ) • semiclassicalHamiltonian (E := E) ε V hV))
        ⟨U t (ψ₀ : Lp ℂ 2 (volume : Measure E)), hUtS⟩ := by
    apply (LinearPMap.ext_iff.mp hcg_eq).2
  have hcgen : U t (U.generator ⟨(x₀ : Lp ℂ 2 (volume : Measure E)), by
      rw [U.generator_domain]; exact x₀.property⟩) = (-(Complex.I / (ε : ℂ))) •
        semiclassicalHamiltonian (E := E) ε V hV ⟨U t (ψ₀ : Lp ℂ 2 volume), hUtH⟩ := by
    rw [← hmap]
    calc U.generator ⟨U t (x₀ : Lp ℂ 2 (volume : Measure E)), _⟩
        = U.complexGenerator hU ⟨U t (ψ₀ : Lp ℂ 2 (volume : Measure E)), hUtC⟩ := hcg.symm
      _ = (Complex.I • ((-(1 / ε : ℝ) : ℂ) • semiclassicalHamiltonian (E := E) ε V hV))
            ⟨U t (ψ₀ : Lp ℂ 2 (volume : Measure E)), hUtS⟩ := hgen
      _ = _ := by
          rw [LinearPMap.smul_apply, LinearPMap.smul_apply, smul_smul]; congr 1; push_cast; ring
  simpa only [hcgen] using hderiv

/-- **Semiclassical Schrödinger PDE form**: for `ψ₀ ∈ dom(H^ε_V)` and all `t ∈ ℝ`,
`d/dt (i ε ψ(t)) = H^ε_V (ψ(t))`. -/
theorem hasDerivAt_I_mul_schrodingerPotentialGroup {ε : ℝ} (hε : ε ≠ 0) {V : E → ℝ}
    (hV : MemLp V ∞ (volume : Measure E))
    (ψ₀ : (semiclassicalHamiltonian (E := E) ε V hV).domain) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (Complex.I * (ε : ℂ)) • schrodingerPotentialGroup (E := E) ε hε V hV s
        (ψ₀ : Lp ℂ 2 (volume : Measure E)))
      (semiclassicalHamiltonian (E := E) ε V hV
        ⟨schrodingerPotentialGroup (E := E) ε hε V hV t (ψ₀ : Lp ℂ 2 (volume : Measure E)),
          schrodingerPotentialGroup_mem_domain hε hV ψ₀.2 t⟩) t := by
  let L : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    ((Complex.I * (ε : ℂ)) • ContinuousLinearMap.id ℂ _).restrictScalars ℝ
  simpa only [Function.comp_def, L, ContinuousLinearMap.coe_restrictScalars', smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, I_mul_neg_I_div_eq_one hε, one_smul] using
    L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_schrodingerPotentialGroup hε hV ψ₀ t)

/-- **Differential equation identity** `i ε ∂_t ψ(t) = H^ε_V (ψ(t))` on `H²(E, ℂ)`. -/
theorem I_mul_deriv_schrodingerPotentialGroup {ε : ℝ} (hε : ε ≠ 0) {V : E → ℝ}
    (hV : MemLp V ∞ (volume : Measure E))
    (ψ₀ : (semiclassicalHamiltonian (E := E) ε V hV).domain) (t : ℝ) :
    (Complex.I * (ε : ℂ)) • deriv (fun s : ℝ ↦ schrodingerPotentialGroup (E := E) ε hε V hV s
          (ψ₀ : Lp ℂ 2 (volume : Measure E))) t =
      semiclassicalHamiltonian (E := E) ε V hV
        ⟨schrodingerPotentialGroup (E := E) ε hε V hV t (ψ₀ : Lp ℂ 2 (volume : Measure E)),
          schrodingerPotentialGroup_mem_domain hε hV ψ₀.2 t⟩ := by
  rw [(hasDerivAt_schrodingerPotentialGroup hε hV ψ₀ t).deriv, smul_smul,
    I_mul_neg_I_div_eq_one hε, one_smul]

/-- **Commutation of `H^ε_V` and `schrodingerPotentialGroup` on `H²(E, ℂ)`**:
`H^ε_V (U^ε_V(t) ψ₀) = U^ε_V(t) (H^ε_V ψ₀)` for every `ψ₀ ∈ dom(H^ε_V)` and `t ∈ ℝ`. -/
theorem semiclassicalHamiltonian_schrodingerPotentialGroup {ε : ℝ} (hε : ε ≠ 0) {V : E → ℝ}
    (hV : MemLp V ∞ (volume : Measure E))
    (ψ₀ : (semiclassicalHamiltonian (E := E) ε V hV).domain) (t : ℝ) :
    semiclassicalHamiltonian (E := E) ε V hV
      ⟨schrodingerPotentialGroup (E := E) ε hε V hV t (ψ₀ : Lp ℂ 2 (volume : Measure E)),
        schrodingerPotentialGroup_mem_domain hε hV ψ₀.2 t⟩ =
      schrodingerPotentialGroup (E := E) ε hε V hV t
        (semiclassicalHamiltonian (E := E) ε V hV ψ₀) := by
  set U := schrodingerPotentialGroup (E := E) ε hε V hV
  have hU : U.IsUnitary := isUnitary_schrodingerPotentialGroup (E := E) ε hε V hV
  let Φ : ℝ → Lp ℂ 2 (volume : Measure E) :=
    fun s ↦ (Complex.I * (ε : ℂ)) • U s (ψ₀ : Lp ℂ 2 (volume : Measure E))
  have hd_shift : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have hd1 := (hasDerivAt_I_mul_schrodingerPotentialGroup hε hV ψ₀ (t + 0)).hasFDerivAt
    |>.comp_hasDerivAt 0 hd_shift
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd1
  have hsub0 : (⟨schrodingerPotentialGroup (E := E) ε hε V hV 0
      (ψ₀ : Lp ℂ 2 (volume : Measure E)),
      schrodingerPotentialGroup_mem_domain hε hV ψ₀.2 0⟩ :
      (semiclassicalHamiltonian (E := E) ε V hV).domain) = ψ₀ :=
    Subtype.ext (by simp)
  have hd0 : HasDerivAt Φ (semiclassicalHamiltonian (E := E) ε V hV ψ₀) 0 := by
    have h := hasDerivAt_I_mul_schrodingerPotentialGroup hε hV ψ₀ 0
    rwa [hsub0] at h
  have hd2 := (U t).hasFDerivAt.comp_hasDerivAt 0 hd0
  have hfun : (Φ ∘ fun s : ℝ ↦ t + s) = U t ∘ Φ := by
    ext1 s
    dsimp only [Function.comp_apply, Φ]
    rw [U.map_add t s, ContinuousLinearMap.comp_apply]
    exact (hU.map_smul t (Complex.I * (ε : ℂ)) (U s (ψ₀ : Lp ℂ 2 (volume : Measure E)))).symm
  have heq := hd1.unique (hfun ▸ hd2)
  have hsubt : (⟨schrodingerPotentialGroup (E := E) ε hε V hV (t + 0)
      (ψ₀ : Lp ℂ 2 (volume : Measure E)),
      schrodingerPotentialGroup_mem_domain hε hV ψ₀.2 (t + 0)⟩ :
      (semiclassicalHamiltonian (E := E) ε V hV).domain) =
      ⟨schrodingerPotentialGroup (E := E) ε hε V hV t (ψ₀ : Lp ℂ 2 (volume : Measure E)),
        schrodingerPotentialGroup_mem_domain hε hV ψ₀.2 t⟩ :=
    Subtype.ext (by simp)
  rwa [hsubt] at heq

private theorem hasDerivAt_norm_sub_schrodingerPotentialGroup_sq_zero {ε : ℝ} (hε : ε ≠ 0)
    {V : E → ℝ} (hV : MemLp V ∞ (volume : Measure E))
    (ψ₀ : (semiclassicalHamiltonian (E := E) ε V hV).domain)
    {w : ℝ → Lp ℂ 2 (volume : Measure E)} {s : ℝ} {w's : Lp ℂ 2 (volume : Measure E)}
    (hw_dom : w s ∈ (semiclassicalHamiltonian (E := E) ε V hV).domain)
    (hdw : HasDerivAt w w's s)
    (hpde : (Complex.I * (ε : ℂ)) • w's =
      semiclassicalHamiltonian (E := E) ε V hV ⟨w s, hw_dom⟩) :
    HasDerivAt (fun r : ℝ ↦ ‖w r - schrodingerPotentialGroup (E := E) ε hε V hV r
      (ψ₀ : Lp ℂ 2 (volume : Measure E))‖ ^ 2) 0 s := by
  let v : ℝ → Lp ℂ 2 (volume : Measure E) :=
    fun r ↦ schrodingerPotentialGroup (E := E) ε hε V hV r (ψ₀ : Lp ℂ 2 (volume : Measure E))
  have hw'_eq : w's = (-(Complex.I / (ε : ℂ))) •
      semiclassicalHamiltonian (E := E) ε V hV ⟨w s, hw_dom⟩ := by
    calc w's = ((-(Complex.I / (ε : ℂ))) * (Complex.I * (ε : ℂ))) • w's := by
            rw [mul_comm, I_mul_neg_I_div_eq_one hε, one_smul]
      _ = _ := by rw [← smul_smul, hpde]
  let δs := w s - v s
  have hδ_dom : δs ∈ (semiclassicalHamiltonian (E := E) ε V hV).domain :=
    Submodule.sub_mem _ hw_dom (schrodingerPotentialGroup_mem_domain hε hV ψ₀.2 s)
  let δ' := (-(Complex.I / (ε : ℂ))) • semiclassicalHamiltonian (E := E) ε V hV ⟨δs, hδ_dom⟩
  have hsub_d : HasDerivAt (fun r ↦ w r - v r) δ' s := by
    have hd := (hw'_eq ▸ hdw).sub (hasDerivAt_schrodingerPotentialGroup hε hV ψ₀ s)
    have hlin : (-(Complex.I / (ε : ℂ))) • semiclassicalHamiltonian (E := E) ε V hV ⟨w s, hw_dom⟩ -
        (-(Complex.I / (ε : ℂ))) • semiclassicalHamiltonian (E := E) ε V hV
          ⟨v s, schrodingerPotentialGroup_mem_domain hε hV ψ₀.2 s⟩ = δ' := by
      rw [← smul_sub, ← LinearPMap.map_sub]; rfl
    have hfun_sub : w - v = fun r ↦ w r - v r := rfl
    rwa [hfun_sub, hlin] at hd
  let : InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure E)) := InnerProductSpace.complexToReal
  have hsq_d : HasDerivAt (fun r ↦ ‖w r - v r‖ ^ 2) (2 * (⟪δs, δ'⟫_ℂ).re) s := by
    simpa [real_inner_eq_re_inner (𝕜 := ℂ)] using HasDerivAt.norm_sq hsub_d
  have hsa := (isSelfAdjoint_semiclassicalHamiltonian hε V hV).isFormalAdjoint
    ⟨δs, hδ_dom⟩ ⟨δs, hδ_dom⟩
  have him0 : (⟪δs, semiclassicalHamiltonian (E := E) ε V hV ⟨δs, hδ_dom⟩⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪δs, semiclassicalHamiltonian (E := E) ε V hV ⟨δs, hδ_dom⟩⟫_ℂ =
        ⟪δs, semiclassicalHamiltonian (E := E) ε V hV ⟨δs, hδ_dom⟩⟫_ℂ := by
      rw [inner_conj_symm]; exact hsa
    have him := congrArg Complex.im hconj; rw [Complex.conj_im] at him; linarith
  have hre0 : 2 * (⟪δs, δ'⟫_ℂ).re = 0 := by
    simp only [δ', inner_smul_right]
    have hdiv : -(Complex.I / (ε : ℂ)) = -Complex.I * ((ε⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, mul_assoc]; simp [Complex.mul_re, him0]
  rwa [hre0] at hsq_d

/-- **Uniqueness of strong Cauchy solutions on `ℝ`**: any everywhere differentiable curve
`w : ℝ → L²(E, ℂ)` taking values in `dom(H^ε_V)` with `w 0 = ψ₀` and `i ε w'(t) = H^ε_V (w t)`
coincides identically with `schrodingerPotentialGroup ε hε V hV · ψ₀`. -/
theorem eq_schrodingerPotentialGroup_of_hasDerivAt {ε : ℝ} (hε : ε ≠ 0) {V : E → ℝ}
    (hV : MemLp V ∞ (volume : Measure E))
    (ψ₀ : (semiclassicalHamiltonian (E := E) ε V hV).domain)
    {w w' : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hw_dom : ∀ t : ℝ, w t ∈ (semiclassicalHamiltonian (E := E) ε V hV).domain)
    (hw0 : w 0 = (ψ₀ : Lp ℂ 2 (volume : Measure E)))
    (hderiv : ∀ t : ℝ, HasDerivAt w (w' t) t)
    (hpde : ∀ t : ℝ, (Complex.I * (ε : ℂ)) • w' t =
      semiclassicalHamiltonian (E := E) ε V hV ⟨w t, hw_dom t⟩) (t : ℝ) :
    w t = schrodingerPotentialGroup (E := E) ε hε V hV t (ψ₀ : Lp ℂ 2 (volume : Measure E)) := by
  have h0 := fun s ↦ hasDerivAt_norm_sub_schrodingerPotentialGroup_sq_zero hε hV ψ₀
    (hw_dom s) (hderiv s) (hpde s)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (h0 s).differentiableAt)
    (fun s ↦ (h0 s).deriv) t 0
  rw [hw0, (schrodingerPotentialGroup (E := E) ε hε V hV).map_zero,
    ContinuousLinearMap.id_apply, sub_self, norm_zero, zero_pow two_ne_zero] at hconst
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hconst))

/-- **Uniqueness of strong Cauchy solutions on `[0, T]`**: any curve `w : ℝ → L²(E, ℂ)` continuous
on `[0, T]` and differentiable on `(0, T)` into `dom(H^ε_V)` with `w 0 = ψ₀` and
`i ε w'(t) = H^ε_V (w t)` on `(0, T)` agrees with `schrodingerPotentialGroup` on `[0, T]`. -/
theorem eq_schrodingerPotentialGroup_of_hasDerivAt_Icc {ε T : ℝ} (hε : ε ≠ 0)
    {V : E → ℝ} (hV : MemLp V ∞ (volume : Measure E))
    (ψ₀ : (semiclassicalHamiltonian (E := E) ε V hV).domain)
    {w w' : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hw_dom : ∀ t ∈ Set.Ioo 0 T, w t ∈ (semiclassicalHamiltonian (E := E) ε V hV).domain)
    (hw0 : w 0 = (ψ₀ : Lp ℂ 2 (volume : Measure E)))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt w (w' t) t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Set.Ioo 0 T), (Complex.I * (ε : ℂ)) • w' t =
      semiclassicalHamiltonian (E := E) ε V hV ⟨w t, hw_dom t ht⟩)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    w t = schrodingerPotentialGroup (E := E) ε hε V hV t (ψ₀ : Lp ℂ 2 (volume : Measure E)) := by
  let U := schrodingerPotentialGroup (E := E) ε hε V hV
  let f : ℝ → ℝ := fun r ↦ ‖w r - U r (ψ₀ : Lp ℂ 2 (volume : Measure E))‖ ^ 2
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hw0, U.map_zero, ContinuousLinearMap.id_apply]
  · have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
      ((hw_cont.mono hsub).sub (U.continuous_orbit _).continuousOn).norm.pow 2
    have hf_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt f 0 s := fun s hs ↦
      hasDerivAt_norm_sub_schrodingerPotentialGroup_sq_zero hε hV ψ₀
        (hw_dom s ⟨hs.1, hs.2.trans_le ht.2⟩) (hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩)
        (hpde s ⟨hs.1, hs.2.trans_le ht.2⟩)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) ht_pos hf_cont
      fun s hs ↦ hf_deriv s hs
    have hf0 : f 0 = 0 := by
      simp [f, hw0, U]
    rw [hf0, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hslope
    have hft : f t = 0 := hslope.resolve_right ht_pos.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hft))

end SchrodingerGroup

/-! ### Part 3: Non-vacuity and sharpness witnesses -/

section Witnesses

private theorem norm_gaussian_lp_pos :
    0 < ‖((SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by simp)).toLp 2 :
      Lp ℂ 2 (volume : Measure ℝ))‖ := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by simp)
  have hg2_re : (fun x : ℝ ↦ Real.exp (-2 * x ^ 2)) =
      fun x : ℝ ↦ ((SchwartzMap.gaussian (V := ℝ) (b := (2 : ℂ)) (by simp) : 𝓢(ℝ, ℂ)) x).re := by
    ext x; simp only [SchwartzMap.gaussian_apply]
    rw [show -(2 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-2 * x ^ 2 : ℝ) : ℂ) by
        rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]; push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hint_pos : 0 < ∫ x : ℝ, Real.exp (-2 * x ^ 2) := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) (by fun_prop) ?_
      (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).ne'
    rw [hg2_re]; exact (SchwartzMap.gaussian (V := ℝ) (b := (2 : ℂ)) (by simp)).integrable.re
  have hsq : ‖g.toLp 2‖ ^ 2 = ∫ x : ℝ, Real.exp (-2 * x ^ 2) := by
    have hin : (⟪g.toLp 2, g.toLp 2⟫_ℂ).re = ‖g.toLp 2‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hint_ae : (fun x : ℝ ↦ ⟪(g.toLp 2 : Lp ℂ 2 volume) x,
          (g.toLp 2 : Lp ℂ 2 volume) x⟫_ℂ) =ᵐ[volume]
        fun x : ℝ ↦ ((Real.exp (-2 * x ^ 2) : ℝ) : ℂ) := by
      filter_upwards [g.coeFn_toLp 2 volume] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      simp only [g, SchwartzMap.gaussian_apply, Complex.norm_exp]
      have hre : (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2).re = -x ^ 2 := by
        rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs,
          show -(1 : ℂ) * ((x ^ 2 : ℝ) : ℂ) = ((-x ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
      rw [hre, sq, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [← hin, L2.inner_def, integral_congr_ae hint_ae, integral_complex_ofReal,
      Complex.ofReal_re]
  nlinarith [norm_nonneg (g.toLp 2)]

/-- **Positive nontrivial witness on `ℝ`**: with the continuous bounded potential
`V(x) = (1 + x²)⁻¹` (`V ≠ 0`, `‖potentialMulBCF V‖ = 1`) and the Gaussian `ψ₀ ∈ H²(ℝ, ℂ)`,
the Hamiltonian `H¹_V` is self-adjoint and nontrivial (`H¹_V ψ₀ ≠ 0`), while the unitary group
`schrodingerPotentialGroup` preserves the `H²` domain, preserves the strictly positive `L²` norm,
and solves `i ∂_t ψ = H¹_V ψ`. -/
theorem exists_nontrivial_schrodingerPotentialGroup_real :
    ∃ (V : ℝ →ᵇ ℝ) (ψ₀ : (semiclassicalHamiltonian (E := ℝ) 1 V
        (BoundedContinuousFunction.memLp_top (μ := (volume : Measure ℝ)) V)).domain),
      V ≠ 0 ∧ ‖potentialMulBCF (E := ℝ) V‖ = 1 ∧
      0 < ‖(ψ₀ : Lp ℂ 2 (volume : Measure ℝ))‖ ∧
      IsSelfAdjoint (semiclassicalHamiltonian (E := ℝ) 1 V
        (BoundedContinuousFunction.memLp_top (μ := (volume : Measure ℝ)) V)) ∧
      semiclassicalHamiltonian (E := ℝ) 1 V
        (BoundedContinuousFunction.memLp_top (μ := (volume : Measure ℝ)) V) ψ₀ ≠ 0 ∧
      ∀ t : ℝ,
        ‖schrodingerPotentialGroup (E := ℝ) 1 one_ne_zero V
          (BoundedContinuousFunction.memLp_top (μ := (volume : Measure ℝ)) V) t
          (ψ₀ : Lp ℂ 2 (volume : Measure ℝ))‖ = ‖(ψ₀ : Lp ℂ 2 (volume : Measure ℝ))‖ ∧
        HasDerivAt
          (fun s : ℝ ↦ Complex.I • schrodingerPotentialGroup (E := ℝ) 1 one_ne_zero V
            (BoundedContinuousFunction.memLp_top (μ := (volume : Measure ℝ)) V) s
            (ψ₀ : Lp ℂ 2 (volume : Measure ℝ)))
          (semiclassicalHamiltonian (E := ℝ) 1 V
            (BoundedContinuousFunction.memLp_top (μ := (volume : Measure ℝ)) V)
            ⟨schrodingerPotentialGroup (E := ℝ) 1 one_ne_zero V
              (BoundedContinuousFunction.memLp_top (μ := (volume : Measure ℝ)) V) t
              (ψ₀ : Lp ℂ 2 (volume : Measure ℝ)),
              schrodingerPotentialGroup_mem_domain one_ne_zero
                (BoundedContinuousFunction.memLp_top (μ := (volume : Measure ℝ)) V)
                ψ₀.2 t⟩) t := by
  have hcont_V : Continuous fun x : ℝ ↦ (1 + x ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x ↦ (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)
  let V : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)
    hcont_V 1 fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  have hV_ne : V ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun f : ℝ →ᵇ ℝ ↦ f 0) h0; simp [V] at hval
  have hV_norm : ‖V‖ = 1 := le_antisymm
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _)
    (by simpa [V] using V.norm_coe_le_norm 0)
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by simp)
  let u : H^{2}(ℝ, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM 2 2 g
  let ψLp : Lp ℂ 2 (volume : Measure ℝ) := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u
  have hψLp_eq : ψLp = g.toLp 2 :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure ℝ)) (p := 2)) (by
      simp [ψLp, u, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        Lp.toTemperedDistribution_toLp_eq])
  have hψLp_pos : 0 < ‖ψLp‖ := hψLp_eq ▸ norm_gaussian_lp_pos
  let hV := BoundedContinuousFunction.memLp_top (μ := (volume : Measure ℝ)) V
  have hmem : ψLp ∈ (semiclassicalHamiltonian (E := ℝ) 1 V hV).domain := by
    rw [semiclassicalHamiltonian_domain]; exact ⟨u, rfl⟩
  let ψ₀ : (semiclassicalHamiltonian (E := ℝ) 1 V hV).domain := ⟨ψLp, hmem⟩
  have hlap_mem : ψLp ∈ (laplacianPMap (E := ℝ)).domain := by
    rw [laplacianPMap_domain]; exact ⟨u, rfl⟩
  have hkin_re : 0 ≤ ((-(1 ^ 2 / 2 : ℝ) : ℂ) * ⟪ψLp, laplacianPMap ⟨ψLp, hlap_mem⟩⟫_ℂ).re := by
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    have hnonpos := re_inner_laplacianPMap_nonpos (E := ℝ) ⟨ψLp, hlap_mem⟩
    dsimp only at hnonpos
    linarith
  have hcoe_ψ : (ψLp : ℝ → ℂ) =ᵐ[volume] g := by rw [hψLp_eq]; exact g.coeFn_toLp 2 volume
  have hpot_ae : (fun x : ℝ ↦ ⟪ψLp x, (potentialMulCLM V hV ψLp) x⟫_ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (((1 + x ^ 2)⁻¹ * (Real.exp (-x ^ 2)) ^ 2 : ℝ) : ℂ) := by
    filter_upwards [potentialMulCLM_ae V hV ψLp, hcoe_ψ] with x hmul hx
    rw [hmul, hx]
    simp only [V, BoundedContinuousFunction.coe_ofNormedAddCommGroup, RCLike.inner_apply',
      g, SchwartzMap.gaussian_apply]
    have hcexp : Complex.exp (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2) = ((Real.exp (-x ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs,
        show -(1 : ℂ) * ((x ^ 2 : ℝ) : ℂ) = ((-x ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hcexp, Complex.conj_ofReal]; push_cast; ring
  have hpot_re : 0 < (⟪ψLp, potentialMulCLM V hV ψLp⟫_ℂ).re := by
    have hinner : (⟪ψLp, potentialMulCLM V hV ψLp⟫_ℂ).re =
        ∫ x : ℝ, (1 + x ^ 2)⁻¹ * (Real.exp (-x ^ 2)) ^ 2 := by
      rw [L2.inner_def, integral_congr_ae hpot_ae, integral_complex_ofReal, Complex.ofReal_re]
    have hint_int : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹ * (Real.exp (-x ^ 2)) ^ 2) :=
      (L2.integrable_inner (𝕜 := ℂ) ψLp (potentialMulCLM V hV ψLp)).re.congr
        (hpot_ae.mono fun _ hx ↦ by
          simpa only [RCLike.re_to_complex, Complex.ofReal_re] using congrArg RCLike.re hx)
    rw [hinner]; exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
      (hcont_V.mul (by fun_prop)) hint_int (fun _ ↦ by positivity) (by norm_num)
  have hH_ne : semiclassicalHamiltonian (E := ℝ) 1 V hV ψ₀ ≠ 0 := by
    intro h0
    have hzero : ⟪ψLp, semiclassicalHamiltonian (E := ℝ) 1 V hV ψ₀⟫_ℂ = 0 := by
      rw [h0, inner_zero_right]
    have hsplit : ⟪ψLp, semiclassicalHamiltonian (E := ℝ) 1 V hV ψ₀⟫_ℂ = (-(1 ^ 2 / 2 : ℝ) : ℂ) *
        ⟪ψLp, laplacianPMap ⟨ψLp, hlap_mem⟩⟫_ℂ + ⟪ψLp, potentialMulCLM V hV ψLp⟫_ℂ := by
      rw [semiclassicalHamiltonian_apply, inner_add_right, inner_smul_right]
    have hre_pos : 0 < (⟪ψLp, semiclassicalHamiltonian (E := ℝ) 1 V hV ψ₀⟫_ℂ).re := by
      rw [hsplit, Complex.add_re]; linarith
    rw [hzero, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  refine ⟨V, ψ₀, hV_ne, by rw [norm_potentialMulBCF, hV_norm], hψLp_pos,
    isSelfAdjoint_semiclassicalHamiltonian one_ne_zero V hV, hH_ne, fun t ↦
      ⟨norm_schrodingerPotentialGroup_apply 1 one_ne_zero V hV t ψLp, by
        simpa only [Complex.ofReal_one, mul_one] using
          hasDerivAt_I_mul_schrodingerPotentialGroup one_ne_zero hV ψ₀ t⟩⟩

/-- **Negative sharpness witness**: the bounded imaginary potential operator `H_I = i • id` on
`L²(ℝ, ℂ)` fails self-adjointness and formal symmetry, and its Cauchy evolution
`U_I(t) f = exp(t) • f` solving `i ∂_t ψ = H_I ψ` fails unitarity and `L²`-norm conservation for
every nonzero initial datum and every `t ≠ 0`. -/
theorem exists_imagPotential_not_selfAdjoint_not_norm_preserving :
    ∃ (H : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
      (U : Semigroups.StronglyContinuousGroup (Lp ℂ 2 (volume : Measure ℝ)))
      (f : Lp ℂ 2 (volume : Measure ℝ)),
      f ≠ 0 ∧ ¬ IsSelfAdjoint H ∧
      ¬ (H.toLinearMap.toPMap ⊤).IsFormalAdjoint (H.toLinearMap.toPMap ⊤) ∧
      ¬ IsSelfAdjoint (H.toLinearMap.toPMap ⊤) ∧ ¬ U.IsUnitary ∧
      (∀ t : ℝ, U t f = Real.exp t • f ∧
        HasDerivAt (fun s : ℝ ↦ Complex.I • U s f) (H (U t f)) t) ∧
      (∀ t : ℝ, t ≠ 0 → ‖U t f‖ ≠ ‖f‖) := by
  let H : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    Complex.I • ContinuousLinearMap.id ℂ _
  let U : Semigroups.StronglyContinuousGroup (Lp ℂ 2 (volume : Measure ℝ)) :=
    { toFun := fun t ↦ Real.exp t • ContinuousLinearMap.id ℝ _
      map_zero' := by simp
      map_add' := fun s t ↦ by
        ext1 x
        simp only [smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
          Real.exp_add, mul_smul]
      continuousAt_zero' := fun _ ↦ (Real.continuous_exp.smul continuous_const).continuousAt }
  let f : Lp ℂ 2 (volume : Measure ℝ) :=
    (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by simp)).toLp 2
  have hf_pos : 0 < ‖f‖ := norm_gaussian_lp_pos; have hf_ne : f ≠ 0 := norm_pos_iff.mp hf_pos
  have hnot_sym : ¬ (H.toLinearMap.toPMap ⊤).IsFormalAdjoint (H.toLinearMap.toPMap ⊤) := by
    intro hsym; have h := hsym ⟨f, trivial⟩ ⟨f, trivial⟩
    have hval : (H.toLinearMap.toPMap ⊤) ⟨f, trivial⟩ = Complex.I • f := rfl
    rw [hval, inner_smul_left, inner_smul_right, Complex.conj_I] at h
    have hf2 : (‖f‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hf_pos 2).ne'
    have hin : ⟪f, f⟫_ℂ = (‖f‖ ^ 2 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    rw [hin] at h
    have h2I : (-Complex.I - Complex.I) * (‖f‖ ^ 2 : ℂ) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2I with hI | hnorm
    · exact absurd (congrArg Complex.im hI) (by norm_num)
    · exact hf2 hnorm
  have hnot_sa_pmap : ¬ IsSelfAdjoint (H.toLinearMap.toPMap ⊤) :=
    fun h ↦ hnot_sym h.isFormalAdjoint
  have hnot_sa_clm : ¬ IsSelfAdjoint H :=
    fun h ↦ hnot_sa_pmap (LinearPMap.isSelfAdjoint_toPMap_top h)
  have hU_apply : ∀ t : ℝ, U t f = Real.exp t • f := fun _ ↦ rfl
  have hU_norm : ∀ t : ℝ, t ≠ 0 → ‖U t f‖ ≠ ‖f‖ := fun t ht heq ↦ by
    rw [hU_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le] at heq
    exact ht (Real.exp_injective (by rw [Real.exp_zero]; nlinarith [hf_pos]))
  have hU_not_unitary : ¬ U.IsUnitary := fun hU ↦ hU_norm 1 one_ne_zero (hU.norm_map 1 f)
  have hU_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.I • U s f) (H (U t f)) t := fun t ↦ by
    have hfun : (fun s : ℝ ↦ Complex.I • U s f) =
        fun s : ℝ ↦ Real.exp s • (Complex.I • f) := by ext s; rw [hU_apply, smul_comm]
    rw [hfun, hU_apply]
    have hH : H (Real.exp t • f) = Real.exp t • (Complex.I • f) := by
      dsimp only [H]; rw [smul_apply, ContinuousLinearMap.id_apply, smul_comm]
    rw [hH]; exact (Real.hasDerivAt_exp t).smul_const (Complex.I • f)
  exact ⟨H, U, f, hf_ne, hnot_sa_clm, hnot_sym, hnot_sa_pmap, hU_not_unitary,
    fun t ↦ ⟨hU_apply t, hU_deriv t⟩, hU_norm⟩

end Witnesses

end PDE

end
