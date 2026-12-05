module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.BesselPoincareOrbital

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Unitary Bessel–Poincaré Relative Trace Decomposition and Bruhat Gram Parameters

This module develops the exact finite-group Bruhat double-coset relative trace decomposition for
unitary Bessel–Poincaré Gram matrices atop
`PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.BesselPoincareOrbital`, together with the
data-only parameter carrier `BruhatGramScale` (reducible alias `BruhatGramDatum`) and standalone
entrywise stratum predicates (`HasIdentityCellOrthogonality`, `HasDegenerateStratumControl`,
`HasBruhatOpenCellKloostermanSaving`) governing quantitative Gram concentration
(Jacquet–Rallis 2011; Zhang 2014; Sauvageot 1997). All results are proved unconditionally under
standard Lean axioms.

1. **Cross-convolution, Bessel–Poincaré Gram matrices, and relative orbital integrals
   (`groupConvCross`, `besselIsotypicVector`, `besselPoincareVector`, `besselPoincareGram`,
   `besselIsotypicMatrixCoeff`, `besselOrbitalIntegral`, `bruhatStabilizer`)**: transparent
   (`@[expose]`) finite-group kernels using Mathlib's sesquilinearity convention (conjugate-linear
   in the first inner-product slot, `ℂ`-linear in the second), `(H, ψ; H, ψ)`-bi-equivariance
   `W(h₁ g h₂) = ψ(h₁) W(g) ψ(h₂)`, character-incompatibility vanishing, and strict-module
   interoperability bridges to `SauvageotPlancherel.relativeOrbitalIntegral` and
   `SauvageotPlancherel.cellStabilizer` under strict module encapsulation.
2. **Exact Bruhat double-coset tripartition (`besselPoincareIdCell`, `besselPoincareDegCell`,
   `besselPoincareOpenCell`, `globalBesselPoincare_bruhat_trace_decomposition`,
   `sum_group_mul_relativeOrbital_bruhat_tripartition`)**: separation of `H \ G / H` into the
   representative-free identity term `|H|⁻¹ ‖P_{H, ψ} v‖² J₁(f₁^* ⋆ f₂)`, the relevant degenerate
   non-identity Bruhat strata, and the regular open Bruhat cells (`|Stab| = 1`), plus a direct
   tripartition on upstream `SauvageotPlancherel.relativeOrbitalIntegral` / `cellStabilizer`.
3. **Data-only `BruhatGramDatum` and entrywise stratum predicates (`BruhatGramScale`,
   `BruhatGramDatum`, `HasBruhatGramDecomposition`, `HasIdentityCellOrthogonality`,
   `HasDegenerateStratumControl`, `HasBruhatOpenCellKloostermanSaving`)**: data-only parameter
   record `(wIdx, etaDiag, etaDeg, bArch, tU, dStar)` with zero `Prop` fields and standalone
   entrywise uniform stratum predicates.
4. **Left-regular unitary realization, `GL₂` regularity bridge, `S₃` ground evaluation, and
   drop-one sharpness**: triviality of `bruhatStabilizer` on the `GL₂(R)` long Weyl cell,
   concrete `0`-binder non-abelian `S₃ ≅ GL₂(𝔽₂)` evaluation (`id = 4, deg = 0, open = 2,
   gram = 6`), actual-Gram stabilizer-weight necessity on `ℤ/2ℤ`, and universal off-diagonal
   refutation of `HasIdentityCellOrthogonality`.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.GlobalBessel.groupConvCross`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.besselIsotypicVector`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.besselPoincareVector`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.besselPoincareGram`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.besselIsotypicMatrixCoeff`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.besselOrbitalIntegral`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.bruhatStabilizer`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.BruhatQuotient`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.besselPoincareIdCell`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.besselPoincareDegCell`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.besselPoincareOpenCell`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.BruhatGramScale`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.BruhatGramDatum`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.HasBruhatGramDecomposition`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.HasIdentityCellOrthogonality`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.HasDegenerateStratumControl`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.HasBruhatOpenCellKloostermanSaving`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.leftRegularUnitaryRep`

## Main results

* `PaperLib.NumberTheory.Automorphic.GlobalBessel.besselIsotypicMatrixCoeff_biEquivariant`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.besselPoincareGram_eq_group_sum`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.besselOrbitalIntegral_eq_zero_of_not_relevant`
* `GlobalBessel.besselOrbitalIntegral_eq_relativeOrbitalIntegral_of_regular_single`
* `GlobalBessel.besselOrbitalIntegral_eq_relativeOrbitalIntegral_of_not_relevant`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.bruhatStabilizer_eq_bot_iff`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.globalBesselPoincare_bruhat_trace_decomposition`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.sum_group_mul_relativeOrbital_bruhat_tripartition`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.hasBruhatGramDecomposition_besselPoincare`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.bruhatStabilizer_weylLongGL2`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.exists_nonabelian_s3_bruhat_trace_evaluation`
* `GlobalBessel.not_bruhatOpenCell_without_stabilizer_on_degenerate`
* `GlobalBessel.not_hasIdentityCellOrthogonality_of_offDiag_nonzero`
* `GlobalBessel.exists_diagClose_not_hasIdentityCellOrthogonality`

## References

* H. Jacquet and S. Rallis, *On the Gross–Prasad conjecture for unitary groups*, in *On Certain
  L-Functions*, Clay Mathematics Proceedings **13**, American Mathematical Society (2011),
  205–264, ISBN 978-0-8218-5204-0, MR2767518.
* W. Zhang, *Fourier transform and the global Gan–Gross–Prasad conjecture for unitary groups*,
  Annals of Mathematics (2) **180** (2014), no. 3, 971–1049, doi:10.4007/annals.2014.180.3.4,
  MR3245011.
* F. Sauvageot, *Principe de densité pour les groupes réductifs*, Compositio Mathematica **108**
  (1997), no. 2, 151–184, doi:10.1023/A:1000216412619, MR1468833.

## Tags

relative trace formula, Bessel-Poincare series, Bruhat decomposition, Gram matrix,
unitary group, relative orbital integral, double coset
-/

public section

namespace PaperLib.NumberTheory.Automorphic.GlobalBessel

open PaperLib.NumberTheory.Automorphic.SauvageotPlancherel
open scoped BigOperators

/-! ### 1. Cross-Convolution, Bessel–Poincaré Gram Matrices, and Relative Orbital Integrals -/

section CrossConvolutionAndGram

private lemma circle_star_coe (z : Circle) : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := by
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj]

private lemma circle_coe_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [circle_star_coe, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

variable {G V : Type*} [Group G]

private lemma unitary_inner_left_inv [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : UnitaryGroupRep G V) (g : G) (v₁ v₂ : V) :
    inner ℂ (π g v₁) v₂ = inner ℂ v₁ (π g⁻¹ v₂) := by
  have hcancel : π g (π g⁻¹ v₂) = v₂ := by
    change (π g * π g⁻¹) v₂ = v₂; rw [← map_mul, mul_inv_cancel, map_one]; rfl
  conv_lhs => rw [← hcancel]
  exact (π g).inner_map_map v₁ (π g⁻¹ v₂)

/-- Cross-convolution `(f₁^* ⋆ f₂)(g) = ∑_{x ∈ G} bar(f₁(x)) f₂(x g)` on a finite group `G`. -/
@[expose] def groupConvCross [Fintype G] (f₁ f₂ : G → ℂ) (g : G) : ℂ :=
  ∑ x : G, star (f₁ x) * f₂ (x * g)

/-- Pointwise evaluation of `groupConvCross`. -/
@[simp] theorem groupConvCross_apply [Fintype G] (f₁ f₂ : G → ℂ) (g : G) :
    groupConvCross f₁ f₂ g = ∑ x : G, star (f₁ x) * f₂ (x * g) := rfl

/-- Hermitian involution symmetry `groupConvCross f₂ f₁ g⁻¹ = star (groupConvCross f₁ f₂ g)`. -/
theorem groupConvCross_inv_conj [Fintype G] (f₁ f₂ : G → ℂ) (g : G) :
    groupConvCross f₂ f₁ g⁻¹ = star (groupConvCross f₁ f₂ g) := by
  simp only [groupConvCross_apply, star_sum, star_mul', star_star]
  exact (Fintype.sum_bijective (fun x : G ↦ x * g) (Group.mulRight_bijective g)
    _ _ fun x ↦ by rw [mul_inv_cancel_right, mul_comm]).symm

/-- Left-zero vanishing of `groupConvCross`. -/
theorem groupConvCross_zero_left [Fintype G] (f₂ : G → ℂ) (g : G) :
    groupConvCross 0 f₂ g = 0 := by simp [groupConvCross_apply]

/-- Right-zero vanishing of `groupConvCross`. -/
theorem groupConvCross_zero_right [Fintype G] (f₁ : G → ℂ) (g : G) :
    groupConvCross f₁ 0 g = 0 := by simp [groupConvCross_apply]

/-- Left delta identity `groupConvCross (Pi.single 1 1) f₂ = f₂`. -/
theorem groupConvCross_single_one_left [Fintype G] [DecidableEq G] (f₂ : G → ℂ) (g : G) :
    groupConvCross (Pi.single (1 : G) (1 : ℂ)) f₂ g = f₂ g := by
  rw [groupConvCross_apply, Finset.sum_eq_single (1 : G)]
  · simp
  · intro x _ hne; simp [Pi.single_eq_of_ne hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

section UnitaryBesselVectors
variable {H : Subgroup G} [Fintype H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Bessel `(H, ψ)`-isotypic vector `P_{H, ψ} v = ∑_{h ∈ H} ψ(h) • π(h) v` in `(π, V)`. -/
@[expose] def besselIsotypicVector (π : UnitaryGroupRep G V) (ψ : H →* Circle) (v : V) : V :=
  ∑ h : H, (ψ h : ℂ) • π (h : G) v

/-- Unfolding formula for `besselIsotypicVector`. -/
theorem besselIsotypicVector_eq (π : UnitaryGroupRep G V) (ψ : H →* Circle) (v : V) :
    besselIsotypicVector π ψ v = ∑ h : H, (ψ h : ℂ) • π (h : G) v := rfl

/-- Additivity of `besselIsotypicVector` in `v`. -/
theorem besselIsotypicVector_add (π : UnitaryGroupRep G V) (ψ : H →* Circle) (v₁ v₂ : V) :
    besselIsotypicVector π ψ (v₁ + v₂) =
      besselIsotypicVector π ψ v₁ + besselIsotypicVector π ψ v₂ := by
  simp only [besselIsotypicVector_eq, map_add, smul_add, Finset.sum_add_distrib]

/-- Left `(H, ψ⁻¹)`-equivariance `π(h) (P_{H, ψ} v) = bar(ψ(h)) • P_{H, ψ} v`. -/
theorem besselIsotypicVector_map_mul (π : UnitaryGroupRep G V) (ψ : H →* Circle) (v : V) (h : H) :
    π (h : G) (besselIsotypicVector π ψ v) = star (ψ h : ℂ) • besselIsotypicVector π ψ v := by
  simp only [besselIsotypicVector_eq, map_sum, Finset.smul_sum]
  refine (Fintype.sum_bijective (fun k : H ↦ h⁻¹ * k) (Group.mulLeft_bijective h⁻¹)
    _ _ fun k ↦ ?_).symm
  rw [map_smul]
  have hact : π (h : G) (π ((h⁻¹ * k : H) : G) v) = π (k : G) v := by
    change (π (h : G) * π ((h⁻¹ * k : H) : G)) v = π (k : G) v
    rw [← map_mul]; congr 1; simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  rw [hact, map_mul, map_inv, Circle.coe_mul, ← circle_star_coe, smul_smul]

/-- Bessel–Poincaré vector `π(f) (P_{H, ψ} v) = ∑_{g ∈ G} f(g) • π(g) (P_{H, ψ} v)`. -/
@[expose] def besselPoincareVector [Fintype G] (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    (v : V) (f : G → ℂ) : V :=
  ∑ g : G, f g • π g (besselIsotypicVector π ψ v)

/-- Unfolding formula for `besselPoincareVector`. -/
theorem besselPoincareVector_eq [Fintype G] (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    (v : V) (f : G → ℂ) :
    besselPoincareVector π ψ v f = ∑ g : G, f g • π g (besselIsotypicVector π ψ v) := rfl

/-- Spectral Bessel–Poincaré Gram entry `⟨π(f₁) P_{H, ψ} v, π(f₂) P_{H, ψ} v⟩` (conjugate-linear
in the first slot, `ℂ`-linear in the second). -/
@[expose] def besselPoincareGram [Fintype G] (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    (v : V) (f₁ f₂ : G → ℂ) : ℂ :=
  inner ℂ (besselPoincareVector π ψ v f₁) (besselPoincareVector π ψ v f₂)

/-- Definitional formula for `besselPoincareGram`. -/
theorem besselPoincareGram_eq [Fintype G] (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    (v : V) (f₁ f₂ : G → ℂ) :
    besselPoincareGram π ψ v f₁ f₂ =
      inner ℂ (besselPoincareVector π ψ v f₁) (besselPoincareVector π ψ v f₂) := rfl

/-- Conjugate symmetry `star (G(f₁, f₂)) = G(f₂, f₁)` of `besselPoincareGram`. -/
theorem besselPoincareGram_conj_symm [Fintype G] (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    (v : V) (f₁ f₂ : G → ℂ) :
    star (besselPoincareGram π ψ v f₁ f₂) = besselPoincareGram π ψ v f₂ f₁ := by
  rw [besselPoincareGram_eq, besselPoincareGram_eq, Complex.star_def, inner_conj_symm]

/-- Diagonal positivity identity `G(f, f) = ‖π(f) P_{H, ψ} v‖²`. -/
theorem besselPoincareGram_self_eq_norm_sq [Fintype G] (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    (v : V) (f : G → ℂ) :
    besselPoincareGram π ψ v f f = ((‖besselPoincareVector π ψ v f‖ ^ 2 : ℝ) : ℂ) := by
  rw [besselPoincareGram_eq, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Bessel-isotypic diagonal matrix coefficient `W(g) = ⟨π(g) P_{H, ψ} v, P_{H, ψ} v⟩` (conjugate-
linear in the first slot, `ℂ`-linear in the second). -/
@[expose] def besselIsotypicMatrixCoeff (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    (v : V) (g : G) : ℂ :=
  inner ℂ (π g (besselIsotypicVector π ψ v)) (besselIsotypicVector π ψ v)

/-- Pointwise evaluation of `besselIsotypicMatrixCoeff`. -/
@[simp] theorem besselIsotypicMatrixCoeff_apply (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    (v : V) (g : G) :
    besselIsotypicMatrixCoeff π ψ v g =
      inner ℂ (π g (besselIsotypicVector π ψ v)) (besselIsotypicVector π ψ v) := rfl

/-- Identity evaluation `W(1) = ‖P_{H, ψ} v‖²`. -/
theorem besselIsotypicMatrixCoeff_one (π : UnitaryGroupRep G V) (ψ : H →* Circle) (v : V) :
    besselIsotypicMatrixCoeff π ψ v 1 = ((‖besselIsotypicVector π ψ v‖ ^ 2 : ℝ) : ℂ) := by
  rw [besselIsotypicMatrixCoeff_apply, map_one]
  change inner ℂ (besselIsotypicVector π ψ v) (besselIsotypicVector π ψ v) = _
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- Automatic `(H, ψ; H, ψ)`-bi-equivariance of `besselIsotypicMatrixCoeff π ψ v`:
`W(h₁ g h₂) = ψ(h₁) W(g) ψ(h₂)` for all `h₁, h₂ ∈ H` and `g ∈ G`. -/
theorem besselIsotypicMatrixCoeff_biEquivariant (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    (v : V) (h₁ : H) (g : G) (h₂ : H) :
    besselIsotypicMatrixCoeff π ψ v ((h₁ : G) * g * (h₂ : G)) =
      (ψ h₁ : ℂ) * besselIsotypicMatrixCoeff π ψ v g * (ψ h₂ : ℂ) := by
  rw [besselIsotypicMatrixCoeff_apply, besselIsotypicMatrixCoeff_apply]
  have hmul : π ((h₁ : G) * g * (h₂ : G)) (besselIsotypicVector π ψ v) =
      π (h₁ : G) (π g (π (h₂ : G) (besselIsotypicVector π ψ v))) := by
    change (π ((h₁ : G) * g * (h₂ : G))) (besselIsotypicVector π ψ v) =
      (π (h₁ : G) * (π g * π (h₂ : G))) (besselIsotypicVector π ψ v)
    rw [← map_mul, ← map_mul, mul_assoc]
  rw [hmul, unitary_inner_left_inv, ← Subgroup.coe_inv, besselIsotypicVector_map_mul,
    besselIsotypicVector_map_mul, map_smul, inner_smul_left, inner_smul_right,
    ← Complex.star_def, star_star, map_inv, ← circle_star_coe, star_star]
  ring

/-- **Group-Pairing Gram Identity**: `besselPoincareGram π ψ v f₁ f₂` equals the finite group
pairing of `groupConvCross f₁ f₂` against `star (besselIsotypicMatrixCoeff π ψ v)`. -/
theorem besselPoincareGram_eq_group_sum [Fintype G] (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    (v : V) (f₁ f₂ : G → ℂ) :
    besselPoincareGram π ψ v f₁ f₂ =
      ∑ g : G, groupConvCross f₁ f₂ g * star (besselIsotypicMatrixCoeff π ψ v g) := by
  set u : V := besselIsotypicVector π ψ v
  have hlhs : besselPoincareGram π ψ v f₁ f₂ =
      ∑ x : G, ∑ y : G, star (f₁ x) * f₂ y * inner ℂ u (π (x⁻¹ * y) u) := by
    rw [besselPoincareGram_eq, besselPoincareVector_eq, besselPoincareVector_eq, sum_inner]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, ← Complex.star_def, unitary_inner_left_inv]
    have hmul : π x⁻¹ (π y u) = π (x⁻¹ * y) u := by
      change (π x⁻¹ * π y) u = (π (x⁻¹ * y)) u; rw [← map_mul]
    rw [hmul]; ring
  rw [hlhs]
  have hstar : ∀ g : G, star (besselIsotypicMatrixCoeff π ψ v g) = inner ℂ u (π g u) := fun g ↦ by
    rw [besselIsotypicMatrixCoeff_apply, Complex.star_def, inner_conj_symm]
  simp_rw [hstar, groupConvCross_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦
    (Fintype.sum_bijective (fun g : G ↦ x * g) (Group.mulLeft_bijective x) _ _ fun g ↦ by
      rw [inv_mul_cancel_left]).symm

end UnitaryBesselVectors

/-- Transparent finite relative Bessel orbital integral
`J_γ(f) = ∑_{h₁ ∈ H₁} ∑_{h₂ ∈ H₂} f(h₁⁻¹ γ h₂) ψ₁(h₁) bar(ψ₂(h₂))`, matching
`SauvageotPlancherel.relativeOrbitalIntegral` with `@[expose]` transparency for strict modules. -/
@[expose] def besselOrbitalIntegral {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G) (f : G → ℂ) : ℂ :=
  ∑ h₁ : H₁, ∑ h₂ : H₂, f ((h₁ : G)⁻¹ * γ * (h₂ : G)) * (ψ₁ h₁ : ℂ) * star (ψ₂ h₂ : ℂ)

/-- Unfolding formula for `besselOrbitalIntegral`. -/
theorem besselOrbitalIntegral_eq {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (γ : G) (f : G → ℂ) :
    besselOrbitalIntegral ψ₁ ψ₂ γ f =
      ∑ h₁ : H₁, ∑ h₂ : H₂,
        f ((h₁ : G)⁻¹ * γ * (h₂ : G)) * (ψ₁ h₁ : ℂ) * star (ψ₂ h₂ : ℂ) := rfl

/-- `(H₁, ψ₁; H₂, ψ₂)`-bi-equivariance `J_{u₁ γ u₂}(f) = ψ₁(u₁) J_γ(f) ψ₂(u₂)`. -/
theorem besselOrbitalIntegral_biEquivariant {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) (f : G → ℂ) (u₁ : H₁) (γ : G) (u₂ : H₂) :
    besselOrbitalIntegral ψ₁ ψ₂ ((u₁ : G) * γ * (u₂ : G)) f =
      (ψ₁ u₁ : ℂ) * besselOrbitalIntegral ψ₁ ψ₂ γ f * (ψ₂ u₂ : ℂ) := by
  simp only [besselOrbitalIntegral_eq, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_bijective (fun h₁ : H₁ ↦ u₁⁻¹ * h₁) (Group.mulLeft_bijective u₁⁻¹)
    _ _ fun h₁ ↦ ?_
  refine Fintype.sum_bijective (fun h₂ : H₂ ↦ u₂ * h₂) (Group.mulLeft_bijective u₂)
    _ _ fun h₂ ↦ ?_
  have harg : ((u₁⁻¹ * h₁ : H₁) : G)⁻¹ * γ * ((u₂ * h₂ : H₂) : G) =
      (h₁ : G)⁻¹ * ((u₁ : G) * γ * (u₂ : G)) * (h₂ : G) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  rw [harg, map_mul, map_mul, map_inv, Circle.coe_mul, Circle.coe_mul, star_mul',
    ← circle_star_coe]
  calc
    f ((h₁ : G)⁻¹ * ((u₁ : G) * γ * (u₂ : G)) * (h₂ : G)) * (ψ₁ h₁ : ℂ) * star (ψ₂ h₂ : ℂ)
      = ((ψ₁ u₁ : ℂ) * star (ψ₁ u₁ : ℂ)) * ((ψ₂ u₂ : ℂ) * star (ψ₂ u₂ : ℂ)) *
          (f ((h₁ : G)⁻¹ * ((u₁ : G) * γ * (u₂ : G)) * (h₂ : G)) * (ψ₁ h₁ : ℂ) *
            star (ψ₂ h₂ : ℂ)) := by
        rw [circle_coe_mul_star, circle_coe_mul_star, one_mul, one_mul]
    _ = (ψ₁ u₁ : ℂ) *
          (f ((h₁ : G)⁻¹ * ((u₁ : G) * γ * (u₂ : G)) * (h₂ : G)) *
            (star (ψ₁ u₁ : ℂ) * (ψ₁ h₁ : ℂ)) * (star (ψ₂ u₂ : ℂ) * star (ψ₂ h₂ : ℂ))) *
          (ψ₂ u₂ : ℂ) := by ring

/-- Character-incompatibility vanishing of `besselOrbitalIntegral` on irrelevant double cosets. -/
theorem besselOrbitalIntegral_eq_zero_of_not_relevant {H₁ H₂ : Subgroup G}
    [Fintype H₁] [Fintype H₂] {ψ₁ : H₁ →* Circle} {ψ₂ : H₂ →* Circle} {γ : G}
    (hirrel : ¬ IsRelevantCell ψ₁ ψ₂ γ) (f : G → ℂ) :
    besselOrbitalIntegral ψ₁ ψ₂ γ f = 0 := by
  obtain ⟨h₁, h₂, hcomm, hne⟩ := not_isRelevantCell_iff.mp hirrel
  have harg : (h₁ : G) * γ * ((h₂⁻¹ : H₂) : G) = γ := by
    change (h₁ : G) * γ * (h₂ : G)⁻¹ = γ; rw [hcomm, mul_inv_cancel_right]
  have heq : besselOrbitalIntegral ψ₁ ψ₂ γ f =
      ((ψ₁ h₁ * (ψ₂ h₂)⁻¹ : Circle) : ℂ) * besselOrbitalIntegral ψ₁ ψ₂ γ f := by
    calc besselOrbitalIntegral ψ₁ ψ₂ γ f
        = besselOrbitalIntegral ψ₁ ψ₂ ((h₁ : G) * γ * ((h₂⁻¹ : H₂) : G)) f := by rw [harg]
      _ = (ψ₁ h₁ : ℂ) * besselOrbitalIntegral ψ₁ ψ₂ γ f * (ψ₂ h₂⁻¹ : ℂ) :=
          besselOrbitalIntegral_biEquivariant ψ₁ ψ₂ f h₁ γ h₂⁻¹
      _ = ((ψ₁ h₁ : ℂ) * (((ψ₂ h₂)⁻¹ : Circle) : ℂ)) * besselOrbitalIntegral ψ₁ ψ₂ γ f := by
          rw [map_inv]; ring
      _ = ((ψ₁ h₁ * (ψ₂ h₂)⁻¹ : Circle) : ℂ) * besselOrbitalIntegral ψ₁ ψ₂ γ f := by
          rw [Circle.coe_mul]
  have hdiff : (((ψ₁ h₁ * (ψ₂ h₂)⁻¹ : Circle) : ℂ) - 1) * besselOrbitalIntegral ψ₁ ψ₂ γ f = 0 := by
    rw [sub_mul, one_mul, ← heq, sub_self]
  refine (mul_eq_zero.mp hdiff).resolve_left fun hzero ↦ hne ?_
  exact mul_inv_eq_one.mp (Circle.ext (by simpa only [Circle.coe_one] using sub_eq_zero.mp hzero))

/-- **Upstream Interoperability Bridge (Irrelevant Cells)**: on every character-incompatible cell
`¬ IsRelevantCell ψ₁ ψ₂ γ`, `besselOrbitalIntegral` equals upstream
`SauvageotPlancherel.relativeOrbitalIntegral` (both vanish). -/
theorem besselOrbitalIntegral_eq_relativeOrbitalIntegral_of_not_relevant {H₁ H₂ : Subgroup G}
    [Fintype H₁] [Fintype H₂] {ψ₁ : H₁ →* Circle} {ψ₂ : H₂ →* Circle} {γ : G}
    (hirrel : ¬ IsRelevantCell ψ₁ ψ₂ γ) (f : G → ℂ) :
    besselOrbitalIntegral ψ₁ ψ₂ γ f = relativeOrbitalIntegral ψ₁ ψ₂ γ f := by
  rw [besselOrbitalIntegral_eq_zero_of_not_relevant hirrel f,
    relativeOrbitalIntegral_eq_zero_of_incompatible (not_isRelevantCell_iff.mp hirrel) f]

/-- **Upstream Interoperability Bridge (Regular Cells)**: on every regular cell
`IsRegularCell H₁ H₂ γ` and every orbit point-mass `Pi.single (u₁⁻¹ γ u₂) c`,
`besselOrbitalIntegral` equals upstream `SauvageotPlancherel.relativeOrbitalIntegral`. -/
theorem besselOrbitalIntegral_eq_relativeOrbitalIntegral_of_regular_single {H₁ H₂ : Subgroup G}
    [Fintype H₁] [Fintype H₂] [DecidableEq G] (ψ₁ : H₁ →* Circle) (ψ₂ : H₂ →* Circle) {γ : G}
    (hreg : IsRegularCell H₁ H₂ γ) (u₁ : H₁) (u₂ : H₂) (c : ℂ) :
    besselOrbitalIntegral ψ₁ ψ₂ γ (Pi.single ((u₁ : G)⁻¹ * γ * (u₂ : G)) c) =
      relativeOrbitalIntegral ψ₁ ψ₂ γ (Pi.single ((u₁ : G)⁻¹ * γ * (u₂ : G)) c) := by
  rw [relativeOrbitalIntegral_regular_single ψ₁ ψ₂ hreg u₁ u₂ c, besselOrbitalIntegral_eq]
  let f₀ : G → ℂ := Pi.single ((u₁ : G)⁻¹ * γ * (u₂ : G)) c
  have hprod : (∑ h₁ : H₁, ∑ h₂ : H₂,
        f₀ ((h₁ : G)⁻¹ * γ * (h₂ : G)) * (ψ₁ h₁ : ℂ) * star (ψ₂ h₂ : ℂ)) =
      ∑ p : H₁ × H₂,
        f₀ ((p.1 : G)⁻¹ * γ * (p.2 : G)) * (ψ₁ p.1 : ℂ) * star (ψ₂ p.2 : ℂ) :=
    (Fintype.sum_prod_type fun p : H₁ × H₂ ↦
      f₀ ((p.1 : G)⁻¹ * γ * (p.2 : G)) * (ψ₁ p.1 : ℂ) * star (ψ₂ p.2 : ℂ)).symm
  change (∑ h₁ : H₁, ∑ h₂ : H₂,
    f₀ ((h₁ : G)⁻¹ * γ * (h₂ : G)) * (ψ₁ h₁ : ℂ) * star (ψ₂ h₂ : ℂ)) = _
  rw [hprod, Finset.sum_eq_single (u₁, u₂)]
  · simp only [f₀, Pi.single_eq_same]
  · intro p _ hp_ne
    have hval_ne : (p.1 : G)⁻¹ * γ * (p.2 : G) ≠ (u₁ : G)⁻¹ * γ * (u₂ : G) := fun heq ↦ by
      have hcomm : ((u₁ * p.1⁻¹ : H₁) : G) * γ = γ * ((u₂ * p.2⁻¹ : H₂) : G) := by
        change (u₁ : G) * (p.1 : G)⁻¹ * γ = γ * ((u₂ : G) * (p.2 : G)⁻¹)
        calc (u₁ : G) * (p.1 : G)⁻¹ * γ
            = (u₁ : G) * ((p.1 : G)⁻¹ * γ * (p.2 : G)) * (p.2 : G)⁻¹ := by group
          _ = (u₁ : G) * ((u₁ : G)⁻¹ * γ * (u₂ : G)) * (p.2 : G)⁻¹ := by rw [heq]
          _ = γ * ((u₂ : G) * (p.2 : G)⁻¹) := by group
      obtain ⟨h1, h2⟩ := isRegularCell_iff.mp hreg (u₁ * p.1⁻¹) (u₂ * p.2⁻¹) hcomm
      exact hp_ne (Prod.ext (mul_inv_eq_one.mp h1).symm (mul_inv_eq_one.mp h2).symm)
    simp only [f₀, Pi.single_eq_of_ne hval_ne, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Transparent double-coset stabilizer subgroup `H₁ ⊓ (γ H₂ γ⁻¹) ≤ G`, matching
`SauvageotPlancherel.cellStabilizer` with explicit membership API and `@[expose]`. -/
@[expose] def bruhatStabilizer (H₁ H₂ : Subgroup G) (γ : G) : Subgroup G :=
  H₁ ⊓ H₂.map (MulAut.conj γ).toMonoidHom

/-- Membership characterization for `bruhatStabilizer`. -/
theorem mem_bruhatStabilizer_iff {H₁ H₂ : Subgroup G} {γ x : G} :
    x ∈ bruhatStabilizer H₁ H₂ γ ↔ x ∈ H₁ ∧ ∃ h₂ ∈ H₂, γ * h₂ * γ⁻¹ = x := by
  unfold bruhatStabilizer; rw [Subgroup.mem_inf, Subgroup.mem_map]; rfl

/-- `bruhatStabilizer H₁ H₂ γ = ⊥` iff `SauvageotPlancherel.IsRegularCell H₁ H₂ γ`. -/
theorem bruhatStabilizer_eq_bot_iff {H₁ H₂ : Subgroup G} {γ : G} :
    bruhatStabilizer H₁ H₂ γ = ⊥ ↔ IsRegularCell H₁ H₂ γ := by
  rw [isRegularCell_iff, eq_bot_iff]
  constructor
  · intro hbot h₁ h₂ hcomm
    have hmem : (h₁ : G) ∈ bruhatStabilizer H₁ H₂ γ :=
      mem_bruhatStabilizer_iff.mpr ⟨h₁.2, h₂, h₂.2, by rw [← hcomm, mul_inv_cancel_right]⟩
    have hh₁ : (h₁ : G) = 1 := Subgroup.mem_bot.mp (hbot hmem)
    have hh₂ : (h₂ : G) = 1 :=
      mul_left_cancel (by rw [← hcomm, hh₁, one_mul, mul_one] : γ * (h₂ : G) = γ * 1)
    exact ⟨Subtype.ext hh₁, Subtype.ext hh₂⟩
  · intro htriv x hx
    rcases mem_bruhatStabilizer_iff.mp hx with ⟨hx₁, y, hy₂, hconj⟩
    have hcomm : x * γ = γ * y := by rw [← hconj, inv_mul_cancel_right]
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (htriv ⟨x, hx₁⟩ ⟨y, hy₂⟩ hcomm).1)

end CrossConvolutionAndGram

/-! ### 2. Bruhat Double-Coset Tripartition and Global Trace Decomposition -/

section BruhatTripartition

variable {G : Type*} [Group G]

private lemma card_fiber_bruhatMap {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    [DecidableEq G] (γ : G) [Fintype (bruhatStabilizer H₁ H₂ γ)] {g : G}
    (hg : DoubleCoset.mk H₁ H₂ g = DoubleCoset.mk H₁ H₂ γ) :
    (Finset.univ.filter (fun p : H₁ × H₂ ↦ (p.1 : G)⁻¹ * γ * (p.2 : G) = g)).card =
      Fintype.card (bruhatStabilizer H₁ H₂ γ) := by
  obtain ⟨a, ha, b, hb, hgab⟩ := DoubleCoset.eq.mp hg.symm
  let u₁ : H₁ := ⟨a⁻¹, H₁.inv_mem ha⟩; let u₂ : H₂ := ⟨b, hb⟩
  have hu : (u₁ : G)⁻¹ * γ * (u₂ : G) = g := by change (a⁻¹)⁻¹ * γ * b = g; rw [inv_inv, hgab]
  have hs₂_mem : ∀ s : bruhatStabilizer H₁ H₂ γ, γ⁻¹ * (s : G) * γ ∈ H₂ := fun s ↦ by
    rcases (mem_bruhatStabilizer_iff.mp s.2).2 with ⟨k, hk, hconj⟩
    rwa [show γ⁻¹ * (s : G) * γ = k by rw [← hconj]; group]
  have hto_mem : ∀ p : {p : H₁ × H₂ // (p.1 : G)⁻¹ * γ * (p.2 : G) = g},
      (p.1.1 : G) * (u₁ : G)⁻¹ ∈ bruhatStabilizer H₁ H₂ γ := fun p ↦ by
    rw [mem_bruhatStabilizer_iff]
    refine ⟨H₁.mul_mem p.1.1.2 (H₁.inv_mem u₁.2), (p.1.2 * u₂⁻¹ : H₂), (p.1.2 * u₂⁻¹).2, ?_⟩
    have hp : (p.1.1 : G)⁻¹ * γ * (p.1.2 : G) = (u₁ : G)⁻¹ * γ * (u₂ : G) := p.2.trans hu.symm
    change γ * ((p.1.2 : G) * (u₂ : G)⁻¹) * γ⁻¹ = (p.1.1 : G) * (u₁ : G)⁻¹
    calc γ * ((p.1.2 : G) * (u₂ : G)⁻¹) * γ⁻¹
        = (p.1.1 : G) * ((p.1.1 : G)⁻¹ * γ * (p.1.2 : G)) * (u₂ : G)⁻¹ * γ⁻¹ := by group
      _ = (p.1.1 : G) * ((u₁ : G)⁻¹ * γ * (u₂ : G)) * (u₂ : G)⁻¹ * γ⁻¹ := by rw [hp]
      _ = (p.1.1 : G) * (u₁ : G)⁻¹ := by group
  have hinv_mem : ∀ s : bruhatStabilizer H₁ H₂ γ,
      (((⟨(s : G), (mem_bruhatStabilizer_iff.mp s.2).1⟩ : H₁) * u₁ : H₁) : G)⁻¹ * γ *
        (((⟨γ⁻¹ * (s : G) * γ, hs₂_mem s⟩ : H₂) * u₂ : H₂) : G) = g := fun s ↦ by
    change ((s : G) * (u₁ : G))⁻¹ * γ * ((γ⁻¹ * (s : G) * γ) * (u₂ : G)) = g
    calc ((s : G) * (u₁ : G))⁻¹ * γ * ((γ⁻¹ * (s : G) * γ) * (u₂ : G))
        = (u₁ : G)⁻¹ * γ * (u₂ : G) := by group
      _ = g := hu
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun p ↦ ⟨(p.1.1 : G) * (u₁ : G)⁻¹, hto_mem p⟩
      invFun := fun s ↦ ⟨((⟨(s : G), (mem_bruhatStabilizer_iff.mp s.2).1⟩ : H₁) * u₁,
        (⟨γ⁻¹ * (s : G) * γ, hs₂_mem s⟩ : H₂) * u₂), hinv_mem s⟩
      left_inv := fun ⟨⟨h₁, h₂⟩, hp⟩ ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext; change ((h₁ : G) * (u₁ : G)⁻¹) * (u₁ : G) = (h₁ : G); group
        · apply Subtype.ext
          have hp' : (h₁ : G)⁻¹ * γ * (h₂ : G) = (u₁ : G)⁻¹ * γ * (u₂ : G) := hp.trans hu.symm
          change (γ⁻¹ * ((h₁ : G) * (u₁ : G)⁻¹) * γ) * (u₂ : G) = (h₂ : G)
          calc (γ⁻¹ * ((h₁ : G) * (u₁ : G)⁻¹) * γ) * (u₂ : G)
              = γ⁻¹ * (h₁ : G) * ((u₁ : G)⁻¹ * γ * (u₂ : G)) := by group
            _ = γ⁻¹ * (h₁ : G) * ((h₁ : G)⁻¹ * γ * (h₂ : G)) := by rw [← hp']
            _ = (h₂ : G) := by group
      right_inv := fun s ↦ Subtype.ext (by
        change ((s : G) * (u₁ : G)) * (u₁ : G)⁻¹ = (s : G); group) }

private lemma sum_group_mul_biEquivariant_eq_bruhat_sum [Fintype G]
    {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    {ψ₁ : H₁ →* Circle} {ψ₂ : H₂ →* Circle} {W : G → ℂ}
    (hW : ∀ (h₁ : H₁) (g : G) (h₂ : H₂),
      W ((h₁ : G) * g * (h₂ : G)) = (ψ₁ h₁ : ℂ) * W g * (ψ₂ h₂ : ℂ))
    [Fintype (DoubleCoset.Quotient (H₁ : Set G) H₂)]
    [∀ c : DoubleCoset.Quotient (H₁ : Set G) H₂, Fintype (bruhatStabilizer H₁ H₂ c.out)]
    (f : G → ℂ) :
    (∑ g : G, f g * star (W g)) =
      ∑ c : DoubleCoset.Quotient (H₁ : Set G) H₂,
        (Fintype.card (bruhatStabilizer H₁ H₂ c.out) : ℂ)⁻¹ *
          star (W c.out) * besselOrbitalIntegral ψ₁ ψ₂ c.out f := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun g : G ↦ DoubleCoset.mk H₁ H₂ g)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  set γ : G := c.out
  have hout : DoubleCoset.mk H₁ H₂ γ = c := DoubleCoset.out_eq' c
  let phi : H₁ × H₂ → G := fun p ↦ (p.1 : G)⁻¹ * γ * (p.2 : G)
  have hmaps : ∀ p ∈ (Finset.univ : Finset (H₁ × H₂)),
      phi p ∈ Finset.univ.filter (fun g : G ↦ DoubleCoset.mk H₁ H₂ g = c) := fun p _ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, phi]
    have h₁_inv : (p.1 : G)⁻¹ = ((p.1⁻¹ : H₁) : G) := rfl
    rw [h₁_inv, DoubleCoset.mk_mul_mem, DoubleCoset.mk_mem_mul, hout]
  have horb : star (W γ) * besselOrbitalIntegral ψ₁ ψ₂ γ f =
      ∑ p : H₁ × H₂, f (phi p) * star (W (phi p)) := by
    rw [besselOrbitalIntegral_eq, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    refine (Fintype.sum_prod_type fun p : H₁ × H₂ ↦
      star (W γ) * (f (phi p) * (ψ₁ p.1 : ℂ) * star (ψ₂ p.2 : ℂ))).symm.trans
      (Finset.sum_congr rfl fun p _ ↦ ?_)
    have hWp : W (phi p) = (ψ₁ p.1⁻¹ : ℂ) * W γ * (ψ₂ p.2 : ℂ) := hW p.1⁻¹ γ p.2
    rw [hWp]; simp only [map_inv, star_mul', ← circle_star_coe (ψ₁ p.1), star_star]; ring
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at horb
  have hfib_sum : (∑ g ∈ Finset.univ.filter (fun g : G ↦ DoubleCoset.mk H₁ H₂ g = c),
        ∑ p ∈ Finset.univ.filter (fun p : H₁ × H₂ ↦ phi p = g),
          f (phi p) * star (W (phi p))) =
      (Fintype.card (bruhatStabilizer H₁ H₂ γ) : ℂ) *
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ DoubleCoset.mk H₁ H₂ g = c),
          f g * star (W g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hgc : DoubleCoset.mk H₁ H₂ g = DoubleCoset.mk H₁ H₂ γ :=
      (Finset.mem_filter.mp hg).2.trans hout.symm
    have hcongr : (∑ p ∈ Finset.univ.filter (fun p : H₁ × H₂ ↦ phi p = g),
          f (phi p) * star (W (phi p))) =
        ∑ _p ∈ Finset.univ.filter (fun p : H₁ × H₂ ↦ phi p = g), f g * star (W g) :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, card_fiber_bruhatMap γ hgc, nsmul_eq_mul]
  rw [hfib_sum] at horb
  have hcard_ne : (Fintype.card (bruhatStabilizer H₁ H₂ γ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    (∑ g ∈ Finset.univ.filter (fun g : G ↦ DoubleCoset.mk H₁ H₂ g = c), f g * star (W g))
      = (Fintype.card (bruhatStabilizer H₁ H₂ γ) : ℂ)⁻¹ *
          ((Fintype.card (bruhatStabilizer H₁ H₂ γ) : ℂ) *
            ∑ g ∈ Finset.univ.filter (fun g : G ↦ DoubleCoset.mk H₁ H₂ g = c),
              f g * star (W g)) := by rw [inv_mul_cancel_left₀ hcard_ne]
    _ = (Fintype.card (bruhatStabilizer H₁ H₂ γ) : ℂ)⁻¹ *
          star (W γ) * besselOrbitalIntegral ψ₁ ψ₂ γ f := by rw [← horb, mul_assoc]

/-- Double-coset Bruhat quotient `H \ G / H` for a subgroup `H ≤ G`. -/
abbrev BruhatQuotient (H : Subgroup G) : Type _ := DoubleCoset.Quotient (H : Set G) H

section BruhatStrata
variable {V : Type*} [Fintype G] {H : Subgroup G} [Fintype H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Representative-independent identity-cell contribution `|H|⁻¹ ‖P_{H, ψ} v‖² J₁(f₁^* ⋆ f₂)`. -/
@[expose] noncomputable def besselPoincareIdCell (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    (v : V) (f₁ f₂ : G → ℂ) : ℂ :=
  (Fintype.card H : ℂ)⁻¹ * ((‖besselIsotypicVector π ψ v‖ ^ 2 : ℝ) : ℂ) *
    besselOrbitalIntegral ψ ψ 1 (groupConvCross f₁ f₂)

/-- Definitional formula for `besselPoincareIdCell`. -/
theorem besselPoincareIdCell_eq (π : UnitaryGroupRep G V) (ψ : H →* Circle) (v : V)
    (f₁ f₂ : G → ℂ) :
    besselPoincareIdCell π ψ v f₁ f₂ =
      (Fintype.card H : ℂ)⁻¹ * ((‖besselIsotypicVector π ψ v‖ ^ 2 : ℝ) : ℂ) *
        besselOrbitalIntegral ψ ψ 1 (groupConvCross f₁ f₂) := rfl

variable [Fintype (BruhatQuotient H)] [DecidableEq (BruhatQuotient H)]
  [DecidablePred (fun c : BruhatQuotient H ↦ IsRegularCell H H c.out)]

/-- Degenerate Bruhat-strata contribution: sum over relevant non-identity non-regular cells. -/
@[expose] noncomputable def besselPoincareDegCell
    [∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out)]
    (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    [DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out)]
    (v : V) (f₁ f₂ : G → ℂ) : ℂ :=
  ∑ c ∈ Finset.univ.filter (fun c : BruhatQuotient H ↦
      c ≠ DoubleCoset.mk H H 1 ∧ ¬ IsRegularCell H H c.out ∧ IsRelevantCell ψ ψ c.out),
    (Fintype.card (bruhatStabilizer H H c.out) : ℂ)⁻¹ *
      star (besselIsotypicMatrixCoeff π ψ v c.out) *
      besselOrbitalIntegral ψ ψ c.out (groupConvCross f₁ f₂)

/-- Definitional formula for `besselPoincareDegCell`. -/
theorem besselPoincareDegCell_eq [∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out)]
    (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    [DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out)]
    (v : V) (f₁ f₂ : G → ℂ) :
    besselPoincareDegCell π ψ v f₁ f₂ =
      ∑ c ∈ Finset.univ.filter (fun c : BruhatQuotient H ↦
          c ≠ DoubleCoset.mk H H 1 ∧ ¬ IsRegularCell H H c.out ∧ IsRelevantCell ψ ψ c.out),
        (Fintype.card (bruhatStabilizer H H c.out) : ℂ)⁻¹ *
          star (besselIsotypicMatrixCoeff π ψ v c.out) *
          besselOrbitalIntegral ψ ψ c.out (groupConvCross f₁ f₂) := rfl

/-- Open regular Bruhat-cell contribution: sum over regular non-identity double cosets. -/
@[expose] noncomputable def besselPoincareOpenCell (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    (v : V) (f₁ f₂ : G → ℂ) : ℂ :=
  ∑ c ∈ Finset.univ.filter (fun c : BruhatQuotient H ↦
      c ≠ DoubleCoset.mk H H 1 ∧ IsRegularCell H H c.out),
    star (besselIsotypicMatrixCoeff π ψ v c.out) *
      besselOrbitalIntegral ψ ψ c.out (groupConvCross f₁ f₂)

/-- Definitional formula for `besselPoincareOpenCell`. -/
theorem besselPoincareOpenCell_eq (π : UnitaryGroupRep G V) (ψ : H →* Circle) (v : V)
    (f₁ f₂ : G → ℂ) :
    besselPoincareOpenCell π ψ v f₁ f₂ =
      ∑ c ∈ Finset.univ.filter (fun c : BruhatQuotient H ↦
          c ≠ DoubleCoset.mk H H 1 ∧ IsRegularCell H H c.out),
        star (besselIsotypicMatrixCoeff π ψ v c.out) *
          besselOrbitalIntegral ψ ψ c.out (groupConvCross f₁ f₂) := rfl

/-- **Global Unitary Bessel–Poincaré Bruhat Relative Trace Decomposition**: exact tripartition of
`besselPoincareGram` into identity cell, relevant degenerate Bruhat strata, and regular open
Bruhat cells. -/
theorem globalBesselPoincare_bruhat_trace_decomposition
    [∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out)]
    (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    [DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out)]
    (v : V) (f₁ f₂ : G → ℂ) :
    besselPoincareGram π ψ v f₁ f₂ =
      besselPoincareIdCell π ψ v f₁ f₂ +
        besselPoincareDegCell π ψ v f₁ f₂ +
        besselPoincareOpenCell π ψ v f₁ f₂ := by
  let W := besselIsotypicMatrixCoeff π ψ v
  let F := groupConvCross f₁ f₂
  let term : DoubleCoset.Quotient (H : Set G) H → ℂ := fun c ↦
    (Fintype.card (bruhatStabilizer H H c.out) : ℂ)⁻¹ *
      star (W c.out) * besselOrbitalIntegral ψ ψ c.out F
  rw [besselPoincareGram_eq_group_sum,
    sum_group_mul_biEquivariant_eq_bruhat_sum (besselIsotypicMatrixCoeff_biEquivariant π ψ v) F]
  set c₁ : DoubleCoset.Quotient (H : Set G) H := DoubleCoset.mk H H 1
  change (∑ c : DoubleCoset.Quotient (H : Set G) H, term c) = _
  rw [← Finset.add_sum_erase Finset.univ term (Finset.mem_univ c₁)]
  have herase : Finset.univ.erase c₁ =
      Finset.univ.filter (fun c : DoubleCoset.Quotient (H : Set G) H ↦ c ≠ c₁) := by
    ext c; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
  rw [herase, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun c ↦ c ≠ c₁)) (fun c ↦ IsRegularCell H H c.out)]
  have hid_eq : term c₁ = besselPoincareIdCell π ψ v f₁ f₂ := by
    obtain ⟨a, ha, b, hb, hrel⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' c₁).symm
    have hc_mem : c₁.out ∈ H := by rw [hrel, mul_one]; exact H.mul_mem ha hb
    let h₀ : H := ⟨c₁.out, hc_mem⟩
    have hcard : Fintype.card (bruhatStabilizer H H c₁.out) = Fintype.card H :=
      Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, (mem_bruhatStabilizer_iff.mp x.2).1⟩
          invFun := fun x ↦ ⟨x.1, mem_bruhatStabilizer_iff.mpr ⟨x.2, c₁.out⁻¹ * x.1 * c₁.out,
            H.mul_mem (H.mul_mem (H.inv_mem hc_mem) x.2) hc_mem, by group⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
    have hW_c : W c₁.out = (ψ h₀ : ℂ) * W 1 := by
      simpa only [Subgroup.coe_one, mul_one, map_one, Circle.coe_one, h₀] using
        besselIsotypicMatrixCoeff_biEquivariant π ψ v h₀ 1 1
    have hJ_c : besselOrbitalIntegral ψ ψ c₁.out F =
        (ψ h₀ : ℂ) * besselOrbitalIntegral ψ ψ 1 F := by
      simpa only [Subgroup.coe_one, mul_one, map_one, Circle.coe_one, h₀] using
        besselOrbitalIntegral_biEquivariant ψ ψ F h₀ 1 1
    have hW1 : star (W 1) = ((‖besselIsotypicVector π ψ v‖ ^ 2 : ℝ) : ℂ) := by
      simp only [W, besselIsotypicMatrixCoeff_one, Complex.star_def, Complex.conj_ofReal]
    rw [besselPoincareIdCell_eq]; dsimp only [term]; rw [hcard, hW_c, hJ_c, star_mul', hW1]
    calc (Fintype.card H : ℂ)⁻¹ *
            (star (ψ h₀ : ℂ) * ((‖besselIsotypicVector π ψ v‖ ^ 2 : ℝ) : ℂ)) *
            ((ψ h₀ : ℂ) * besselOrbitalIntegral ψ ψ 1 F)
        = ((ψ h₀ : ℂ) * star (ψ h₀ : ℂ)) * ((Fintype.card H : ℂ)⁻¹ *
            ((‖besselIsotypicVector π ψ v‖ ^ 2 : ℝ) : ℂ) * besselOrbitalIntegral ψ ψ 1 F) := by
          ring
      _ = (Fintype.card H : ℂ)⁻¹ * ((‖besselIsotypicVector π ψ v‖ ^ 2 : ℝ) : ℂ) *
            besselOrbitalIntegral ψ ψ 1 F := by rw [circle_coe_mul_star, one_mul]
  have hopen_eq :
      (∑ c ∈ (Finset.univ.filter (fun c ↦ c ≠ c₁)).filter (fun c ↦ IsRegularCell H H c.out),
        term c) = besselPoincareOpenCell π ψ v f₁ f₂ := by
    rw [besselPoincareOpenCell_eq, Finset.filter_filter]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hbot : bruhatStabilizer H H c.out = ⊥ :=
      bruhatStabilizer_eq_bot_iff.mpr (Finset.mem_filter.mp hc).2.2
    have : Unique (bruhatStabilizer H H c.out) :=
      ⟨⟨1⟩, fun x ↦ Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ x.2))⟩
    dsimp only [term]; rw [Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
  have hdeg_eq :
      (∑ c ∈ (Finset.univ.filter (fun c ↦ c ≠ c₁)).filter (fun c ↦ ¬ IsRegularCell H H c.out),
        term c) = besselPoincareDegCell π ψ v f₁ f₂ := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun c ↦ IsRelevantCell ψ ψ c.out)]
    have hirrel_zero :
        (∑ c ∈ ((Finset.univ.filter (fun c ↦ c ≠ c₁)).filter
            (fun c ↦ ¬ IsRegularCell H H c.out)).filter (fun c ↦ ¬ IsRelevantCell ψ ψ c.out),
          term c) = 0 := Finset.sum_eq_zero fun c hc ↦ by
      dsimp only [term]
      rw [besselOrbitalIntegral_eq_zero_of_not_relevant (Finset.mem_filter.mp hc).2 F, mul_zero]
    rw [hirrel_zero, add_zero, besselPoincareDegCell_eq, Finset.filter_filter, Finset.filter_filter]
  rw [hid_eq, hopen_eq, hdeg_eq]; ring

end BruhatStrata

/-- **Upstream Bruhat Tripartition Bridge**: direct three-stratum splitting of
`SauvageotPlancherel.sum_group_mul_besselBiEquivariant_eq_doubleCoset_sum` formulated directly on
upstream `SauvageotPlancherel.relativeOrbitalIntegral` and `SauvageotPlancherel.cellStabilizer`
under strict module encapsulation. -/
theorem sum_group_mul_relativeOrbital_bruhat_tripartition [Fintype G]
    {H : Subgroup G} [Fintype H] (ψ : H →* Circle) (φ f : G → ℂ)
    [Fintype (BruhatQuotient H)] [DecidableEq (BruhatQuotient H)]
    [∀ c : BruhatQuotient H, Fintype (cellStabilizer H H c.out)]
    [DecidablePred (fun c : BruhatQuotient H ↦ IsRegularCell H H c.out)]
    [DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out)] :
    (∑ g : G, f g * star (relativeOrbitalIntegral ψ ψ g φ)) =
      (Fintype.card (cellStabilizer H H (DoubleCoset.mk H H 1).out) : ℂ)⁻¹ *
        star (relativeOrbitalIntegral ψ ψ (DoubleCoset.mk H H 1).out φ) *
        relativeOrbitalIntegral ψ ψ (DoubleCoset.mk H H 1).out f +
      (∑ c ∈ Finset.univ.filter (fun c : BruhatQuotient H ↦
          c ≠ DoubleCoset.mk H H 1 ∧ ¬ IsRegularCell H H c.out ∧ IsRelevantCell ψ ψ c.out),
        (Fintype.card (cellStabilizer H H c.out) : ℂ)⁻¹ *
          star (relativeOrbitalIntegral ψ ψ c.out φ) *
          relativeOrbitalIntegral ψ ψ c.out f) +
      (∑ c ∈ Finset.univ.filter (fun c : BruhatQuotient H ↦
          c ≠ DoubleCoset.mk H H 1 ∧ IsRegularCell H H c.out),
        (Fintype.card (cellStabilizer H H c.out) : ℂ)⁻¹ *
          star (relativeOrbitalIntegral ψ ψ c.out φ) *
          relativeOrbitalIntegral ψ ψ c.out f) := by
  let term : BruhatQuotient H → ℂ := fun c ↦
    (Fintype.card (cellStabilizer H H c.out) : ℂ)⁻¹ *
      star (relativeOrbitalIntegral ψ ψ c.out φ) * relativeOrbitalIntegral ψ ψ c.out f
  rw [sum_group_mul_besselBiEquivariant_eq_doubleCoset_sum
    (isBesselBiEquivariant_relativeOrbitalIntegral ψ ψ φ) f]
  set c₁ : BruhatQuotient H := DoubleCoset.mk H H 1
  change (∑ c : BruhatQuotient H, term c) = _
  rw [← Finset.add_sum_erase Finset.univ term (Finset.mem_univ c₁)]
  have herase : Finset.univ.erase c₁ =
      Finset.univ.filter (fun c : BruhatQuotient H ↦ c ≠ c₁) := by
    ext c; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
  rw [herase, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun c ↦ c ≠ c₁)) (fun c ↦ IsRegularCell H H c.out)]
  have hdeg : (∑ c ∈ (Finset.univ.filter (fun c ↦ c ≠ c₁)).filter
        (fun c ↦ ¬ IsRegularCell H H c.out), term c) =
      ∑ c ∈ Finset.univ.filter (fun c : BruhatQuotient H ↦
        c ≠ c₁ ∧ ¬ IsRegularCell H H c.out ∧ IsRelevantCell ψ ψ c.out), term c := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun c ↦ IsRelevantCell ψ ψ c.out)]
    have hirrel : (∑ c ∈ ((Finset.univ.filter (fun c ↦ c ≠ c₁)).filter
          (fun c ↦ ¬ IsRegularCell H H c.out)).filter (fun c ↦ ¬ IsRelevantCell ψ ψ c.out),
        term c) = 0 := Finset.sum_eq_zero fun c hc ↦ by
      dsimp only [term]
      rw [relativeOrbitalIntegral_eq_zero_of_incompatible
        (not_isRelevantCell_iff.mp (Finset.mem_filter.mp hc).2) f, mul_zero]
    rw [hirrel, add_zero, Finset.filter_filter, Finset.filter_filter]
  rw [hdeg, Finset.filter_filter]; ring

end BruhatTripartition

/-! ### 3. Data-Only `BruhatGramDatum` and Standalone Bruhat Stratum Predicates -/

section BruhatGramDatumAndPredicates

/-- Data-only Bruhat–Gram scale and tolerance parameters
`(wIdx, etaDiag, etaDeg, bArch, tU, dStar)` governing a finite test family indexed by
`wIdx ⊆ ι`. Contains strictly data fields (no `Prop` fields). -/
@[ext]
structure BruhatGramScale (ι : Type*) where
  /-- Finite indexing set `wIdx ⊆ ι`. -/
  wIdx : Finset ι
  /-- Diagonal identity-cell tolerance `η_diag`. -/
  etaDiag : ℝ
  /-- Entrywise uniform degenerate-stratum tolerance `η_deg`. -/
  etaDeg : ℝ
  /-- Entrywise open-cell numerator constant `bArch`. -/
  bArch : ℝ
  /-- Positive level parameter `tU` governing open-cell `1 / √tU` decay. -/
  tU : ℝ
  /-- Plancherel normalization scale `dStar`. -/
  dStar : ℝ

/-- Canonical data-only Bruhat–Gram parameter carrier (`BruhatGramDatum`), reducible to
`BruhatGramScale`. -/
abbrev BruhatGramDatum (ι : Type*) : Type _ := BruhatGramScale ι

variable {ι : Type*}

/-- Three-stratum Bruhat Gram decomposition predicate on `D.wIdx × D.wIdx`. -/
@[expose] def HasBruhatGramDecomposition (D : BruhatGramDatum ι)
    (gram idCell degCell openCell : ι → ι → ℂ) : Prop :=
  ∀ w ∈ D.wIdx, ∀ w' ∈ D.wIdx, gram w w' = idCell w w' + degCell w w' + openCell w w'

/-- Quantifier unfolding of `HasBruhatGramDecomposition`. -/
theorem hasBruhatGramDecomposition_iff {D : BruhatGramDatum ι}
    {gram idCell degCell openCell : ι → ι → ℂ} :
    HasBruhatGramDecomposition D gram idCell degCell openCell ↔
      ∀ w ∈ D.wIdx, ∀ w' ∈ D.wIdx, gram w w' = idCell w w' + degCell w w' + openCell w w' :=
  Iff.rfl

/-- Every finite-group Bessel–Poincaré test family `f : ι → G → ℂ` satisfies
`HasBruhatGramDecomposition` with its canonical Bruhat strata. -/
theorem hasBruhatGramDecomposition_besselPoincare {G V : Type*} [Group G] [Fintype G]
    {H : Subgroup G} [Fintype H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype (BruhatQuotient H)] [DecidableEq (BruhatQuotient H)]
    [∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out)]
    [DecidablePred (fun c : BruhatQuotient H ↦ IsRegularCell H H c.out)]
    (D : BruhatGramDatum ι) (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    [DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out)]
    (v : V) (f : ι → G → ℂ) :
    HasBruhatGramDecomposition D
      (fun w w' ↦ besselPoincareGram π ψ v (f w) (f w'))
      (fun w w' ↦ besselPoincareIdCell π ψ v (f w) (f w'))
      (fun w w' ↦ besselPoincareDegCell π ψ v (f w) (f w'))
      (fun w w' ↦ besselPoincareOpenCell π ψ v (f w) (f w')) :=
  fun w _ w' _ ↦ globalBesselPoincare_bruhat_trace_decomposition π ψ v (f w) (f w')

/-- **Identity-Cell Orthogonality Predicate**: `idCell` approximates `D.dStar` within `D.etaDiag`
on the diagonal of `D.wIdx` and vanishes on distinct pairs `w ≠ w'` in `D.wIdx`. -/
@[expose] def HasIdentityCellOrthogonality (D : BruhatGramDatum ι) (idCell : ι → ι → ℂ) : Prop :=
  0 ≤ D.etaDiag ∧
    (∀ w ∈ D.wIdx, ‖idCell w w - (D.dStar : ℂ)‖ ≤ D.etaDiag) ∧
    (∀ w ∈ D.wIdx, ∀ w' ∈ D.wIdx, w ≠ w' → idCell w w' = 0)

/-- Quantifier unfolding of `HasIdentityCellOrthogonality`. -/
theorem hasIdentityCellOrthogonality_iff {D : BruhatGramDatum ι} {idCell : ι → ι → ℂ} :
    HasIdentityCellOrthogonality D idCell ↔
      0 ≤ D.etaDiag ∧
        (∀ w ∈ D.wIdx, ‖idCell w w - (D.dStar : ℂ)‖ ≤ D.etaDiag) ∧
        (∀ w ∈ D.wIdx, ∀ w' ∈ D.wIdx, w ≠ w' → idCell w w' = 0) := Iff.rfl

/-- Nonnegativity of `D.etaDiag` extracted from `HasIdentityCellOrthogonality`. -/
theorem HasIdentityCellOrthogonality.eta_diag_nonneg {D : BruhatGramDatum ι} {idCell : ι → ι → ℂ}
    (h : HasIdentityCellOrthogonality D idCell) : 0 ≤ D.etaDiag := h.1

/-- Diagonal deviation bound extracted from `HasIdentityCellOrthogonality`. -/
theorem HasIdentityCellOrthogonality.diag_sub_norm_le {D : BruhatGramDatum ι} {idCell : ι → ι → ℂ}
    (h : HasIdentityCellOrthogonality D idCell) {w : ι} (hw : w ∈ D.wIdx) :
    ‖idCell w w - (D.dStar : ℂ)‖ ≤ D.etaDiag := h.2.1 w hw

/-- Off-diagonal vanishing extracted from `HasIdentityCellOrthogonality`. -/
theorem HasIdentityCellOrthogonality.offDiag_eq_zero {D : BruhatGramDatum ι} {idCell : ι → ι → ℂ}
    (h : HasIdentityCellOrthogonality D idCell) {w w' : ι} (hw : w ∈ D.wIdx) (hw' : w' ∈ D.wIdx)
    (hne : w ≠ w') : idCell w w' = 0 := h.2.2 w hw w' hw' hne

/-- The scalar diagonal matrix `w w' ↦ if w = w' then D.dStar else 0` satisfies
`HasIdentityCellOrthogonality` for every `0 ≤ D.etaDiag`. -/
theorem hasIdentityCellOrthogonality_diagScale [DecidableEq ι] (D : BruhatGramDatum ι)
    (hη : 0 ≤ D.etaDiag) :
    HasIdentityCellOrthogonality D (fun w w' ↦ if w = w' then (D.dStar : ℂ) else 0) :=
  ⟨hη, fun _ _ ↦ by simp only [↓reduceIte, sub_self, norm_zero, hη],
    fun _ _ _ _ hne ↦ by simp [hne]⟩

/-- Group-theoretic criterion for `HasIdentityCellOrthogonality` on `besselPoincareIdCell`. -/
theorem hasIdentityCellOrthogonality_besselPoincare {G V : Type*} [Group G] [Fintype G]
    {H : Subgroup G} [Fintype H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : BruhatGramDatum ι) (π : UnitaryGroupRep G V) (ψ : H →* Circle) (v : V)
    (f : ι → G → ℂ) (hη : 0 ≤ D.etaDiag)
    (hdiag : ∀ w ∈ D.wIdx, ‖besselPoincareIdCell π ψ v (f w) (f w) - (D.dStar : ℂ)‖ ≤ D.etaDiag)
    (hoff : ∀ w ∈ D.wIdx, ∀ w' ∈ D.wIdx, w ≠ w' →
      besselOrbitalIntegral ψ ψ 1 (groupConvCross (f w) (f w')) = 0) :
    HasIdentityCellOrthogonality D (fun w w' ↦ besselPoincareIdCell π ψ v (f w) (f w')) :=
  ⟨hη, hdiag, fun w hw w' hw' hne ↦ by
    dsimp only; rw [besselPoincareIdCell_eq, hoff w hw w' hw' hne, mul_zero]⟩

/-- **Degenerate Bruhat-Stratum Entrywise Bound Predicate**: uniform entrywise bound
`‖degCell w w'‖ ≤ D.etaDeg` (`0 ≤ D.etaDeg`) on `D.wIdx × D.wIdx`. -/
@[expose] def HasDegenerateStratumControl (D : BruhatGramDatum ι) (degCell : ι → ι → ℂ) : Prop :=
  0 ≤ D.etaDeg ∧ ∀ w ∈ D.wIdx, ∀ w' ∈ D.wIdx, ‖degCell w w'‖ ≤ D.etaDeg

/-- Quantifier unfolding of `HasDegenerateStratumControl`. -/
theorem hasDegenerateStratumControl_iff {D : BruhatGramDatum ι} {degCell : ι → ι → ℂ} :
    HasDegenerateStratumControl D degCell ↔
      0 ≤ D.etaDeg ∧ ∀ w ∈ D.wIdx, ∀ w' ∈ D.wIdx, ‖degCell w w'‖ ≤ D.etaDeg := Iff.rfl

/-- Nonnegativity of `D.etaDeg` extracted from `HasDegenerateStratumControl`. -/
theorem HasDegenerateStratumControl.eta_deg_nonneg {D : BruhatGramDatum ι} {degCell : ι → ι → ℂ}
    (h : HasDegenerateStratumControl D degCell) : 0 ≤ D.etaDeg := h.1

/-- Entrywise norm bound extracted from `HasDegenerateStratumControl`. -/
theorem HasDegenerateStratumControl.norm_le {D : BruhatGramDatum ι} {degCell : ι → ι → ℂ}
    (h : HasDegenerateStratumControl D degCell) {w w' : ι} (hw : w ∈ D.wIdx) (hw' : w' ∈ D.wIdx) :
    ‖degCell w w'‖ ≤ D.etaDeg := h.2 w hw w' hw'

/-- The zero degenerate stratum satisfies `HasDegenerateStratumControl` for `0 ≤ D.etaDeg`. -/
theorem hasDegenerateStratumControl_zero (D : BruhatGramDatum ι) (hη : 0 ≤ D.etaDeg) :
    HasDegenerateStratumControl D (fun _ _ ↦ 0) :=
  ⟨hη, fun _ _ _ _ ↦ by simpa only [norm_zero]⟩

/-- **Open-Cell Entrywise Square-Root Decay Predicate (`HasBruhatOpenCellKloostermanSaving`)**: at
level `D.tU > 0` with numerator constant `D.bArch ≥ 0`, every open regular Bruhat-cell entry
satisfies the uniform entrywise bound `‖openCell w w'‖ ≤ D.bArch / √D.tU` on
`D.wIdx × D.wIdx` (an abstract entrywise hypothesis motivated by open-cell Kloosterman
cancellation; no arithmetic exponential-sum bound is assumed or claimed here). -/
@[expose] def HasBruhatOpenCellKloostermanSaving (D : BruhatGramDatum ι)
    (openCell : ι → ι → ℂ) : Prop :=
  0 < D.tU ∧ 0 ≤ D.bArch ∧
    ∀ w ∈ D.wIdx, ∀ w' ∈ D.wIdx, ‖openCell w w'‖ ≤ D.bArch / Real.sqrt D.tU

/-- Quantifier unfolding of `HasBruhatOpenCellKloostermanSaving`. -/
theorem hasBruhatOpenCellKloostermanSaving_iff {D : BruhatGramDatum ι} {openCell : ι → ι → ℂ} :
    HasBruhatOpenCellKloostermanSaving D openCell ↔
      0 < D.tU ∧ 0 ≤ D.bArch ∧
        ∀ w ∈ D.wIdx, ∀ w' ∈ D.wIdx, ‖openCell w w'‖ ≤ D.bArch / Real.sqrt D.tU := Iff.rfl

/-- Positivity of `D.tU` extracted from `HasBruhatOpenCellKloostermanSaving`. -/
theorem HasBruhatOpenCellKloostermanSaving.T_u_pos {D : BruhatGramDatum ι} {openCell : ι → ι → ℂ}
    (h : HasBruhatOpenCellKloostermanSaving D openCell) : 0 < D.tU := h.1

/-- Nonnegativity of `D.bArch` extracted from `HasBruhatOpenCellKloostermanSaving`. -/
theorem HasBruhatOpenCellKloostermanSaving.B_arch_nonneg {D : BruhatGramDatum ι}
    {openCell : ι → ι → ℂ} (h : HasBruhatOpenCellKloostermanSaving D openCell) : 0 ≤ D.bArch :=
  h.2.1

/-- Entrywise open-cell bound extracted from `HasBruhatOpenCellKloostermanSaving`. -/
theorem HasBruhatOpenCellKloostermanSaving.norm_le {D : BruhatGramDatum ι} {openCell : ι → ι → ℂ}
    (h : HasBruhatOpenCellKloostermanSaving D openCell) {w w' : ι} (hw : w ∈ D.wIdx)
    (hw' : w' ∈ D.wIdx) : ‖openCell w w'‖ ≤ D.bArch / Real.sqrt D.tU := h.2.2 w hw w' hw'

/-- Monotonicity of `HasBruhatOpenCellKloostermanSaving` under shrinking `wIdx`, enlarging
`bArch`, or lowering the level parameter `0 < tU' ≤ tU`. -/
theorem HasBruhatOpenCellKloostermanSaving.mono_params {D D' : BruhatGramDatum ι}
    {openCell : ι → ι → ℂ} (h : HasBruhatOpenCellKloostermanSaving D openCell)
    (hW : D'.wIdx ⊆ D.wIdx) (hB : D.bArch ≤ D'.bArch)
    (hT_pos : 0 < D'.tU) (hT_le : D'.tU ≤ D.tU) :
    HasBruhatOpenCellKloostermanSaving D' openCell := by
  refine ⟨hT_pos, h.B_arch_nonneg.trans hB, fun w hw w' hw' ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt D'.tU := Real.sqrt_pos.mpr hT_pos
  have h2 : D.bArch / Real.sqrt D.tU ≤ D.bArch / Real.sqrt D'.tU :=
    div_le_div_of_nonneg_left h.B_arch_nonneg hsqrt_pos (Real.sqrt_le_sqrt hT_le)
  have h3 : D.bArch / Real.sqrt D'.tU ≤ D'.bArch / Real.sqrt D'.tU :=
    div_le_div_of_nonneg_right hB hsqrt_pos.le
  exact (h.norm_le (hW hw) (hW hw')).trans (h2.trans h3)

end BruhatGramDatumAndPredicates

/-! ### 4. Left-Regular Unitary Realization, `GL₂` Bridge, `S₃`/`ℤ/4ℤ` Evaluations, and Sharpness -/

section ConcreteRealizationsAndSharpness

/-- Left-regular unitary representation `(L(g) f)(x) = f(g⁻¹ x)` of a finite group `G` on
`EuclideanSpace ℂ G`. -/
@[expose] noncomputable def leftRegularUnitaryRep (G : Type*) [Group G] [Fintype G] :
    UnitaryGroupRep G (EuclideanSpace ℂ G) where
  toFun g :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun x : G ↦ v.ofLp (g⁻¹ * x))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ WithLp.toLp 2 (fun x : G ↦ v.ofLp (g * x))
      left_inv := fun v ↦ by
        ext x; change v.ofLp (g⁻¹ * (g * x)) = v.ofLp x; rw [inv_mul_cancel_left]
      right_inv := fun v ↦ by
        ext x; change v.ofLp (g * (g⁻¹ * x)) = v.ofLp x; rw [mul_inv_cancel_left]
      norm_map' := fun v ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
        exact Fintype.sum_bijective (fun x : G ↦ g⁻¹ * x) (Group.mulLeft_bijective g⁻¹)
          _ _ fun _ ↦ rfl }
  map_one' := by ext v x; change v.ofLp ((1 : G)⁻¹ * x) = v.ofLp x; rw [inv_one, one_mul]
  map_mul' g₁ g₂ := by
    ext v x; change v.ofLp ((g₁ * g₂)⁻¹ * x) = v.ofLp (g₂⁻¹ * (g₁⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

/-- Coordinate evaluation of `leftRegularUnitaryRep G g v`. -/
@[simp] theorem leftRegularUnitaryRep_apply {G : Type*} [Group G] [Fintype G]
    (g : G) (v : EuclideanSpace ℂ G) (x : G) :
    (leftRegularUnitaryRep G g v).ofLp x = v.ofLp (g⁻¹ * x) := rfl

/-- **GL₂ Bruhat Regularity Bridge**: for every commutative ring `R`, the long Weyl element
`SauvageotPlancherel.weylLongGL2 R` has trivial `bruhatStabilizer` with respect to
`SauvageotPlancherel.unipotentUpperSubgroup R`. -/
theorem bruhatStabilizer_weylLongGL2 (R : Type*) [CommRing R] :
    bruhatStabilizer (unipotentUpperSubgroup R) (unipotentUpperSubgroup R) (weylLongGL2 R) = ⊥ :=
  bruhatStabilizer_eq_bot_iff.mpr (isRegularCell_weylLongGL2 R)

private abbrev s3Flip : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1

private abbrev s3Weyl : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2

private lemma s3_univ_eq :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, s3Weyl, s3Flip, s3Flip * s3Weyl, s3Weyl * s3Flip, s3Flip * s3Weyl * s3Flip} := by decide

private lemma s3_sum_eq (φ : Equiv.Perm (Fin 3) → ℂ) :
    (∑ x : Equiv.Perm (Fin 3), φ x) =
      φ 1 + φ s3Weyl + φ s3Flip + φ (s3Flip * s3Weyl) + φ (s3Weyl * s3Flip) +
        φ (s3Flip * s3Weyl * s3Flip) := by
  rw [s3_univ_eq]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (1 : Equiv.Perm (Fin 3)) ≠ s3Weyl by decide,
    show (1 : Equiv.Perm (Fin 3)) ≠ s3Flip by decide,
    show (1 : Equiv.Perm (Fin 3)) ≠ s3Flip * s3Weyl by decide,
    show (1 : Equiv.Perm (Fin 3)) ≠ s3Weyl * s3Flip by decide,
    show (1 : Equiv.Perm (Fin 3)) ≠ s3Flip * s3Weyl * s3Flip by decide,
    show s3Weyl ≠ s3Flip by decide, show s3Weyl ≠ s3Flip * s3Weyl by decide,
    show s3Weyl ≠ s3Weyl * s3Flip by decide, show s3Weyl ≠ s3Flip * s3Weyl * s3Flip by decide,
    show s3Flip ≠ s3Flip * s3Weyl by decide, show s3Flip ≠ s3Weyl * s3Flip by decide,
    show s3Flip ≠ s3Flip * s3Weyl * s3Flip by decide,
    show s3Flip * s3Weyl ≠ s3Weyl * s3Flip by decide,
    show s3Flip * s3Weyl ≠ s3Flip * s3Weyl * s3Flip by decide,
    show s3Weyl * s3Flip ≠ s3Flip * s3Weyl * s3Flip by decide,
    or_self, not_false_eq_true]
  ring

private def s3Unipotent : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {g | g = 1 ∨ g = s3Flip}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)

private noncomputable def s3GenericChar : s3Unipotent →* Circle where
  toFun h := if h.1 = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hne : s3Flip ≠ 1 := by decide
    have hsq : s3Flip * s3Flip = 1 := by decide
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp
    · simp [hne]
    · simp [hne]
    · change (if s3Flip * s3Flip = 1 then (1 : Circle) else -1) = _; simp [hsq, hne]

private lemma s3Weyl_isRegular : IsRegularCell s3Unipotent s3Unipotent s3Weyl := by
  rw [isRegularCell_iff]
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hcomm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact False.elim ((by decide : (1 : Equiv.Perm (Fin 3)) * s3Weyl ≠ s3Weyl * s3Flip) hcomm)
  · exact False.elim ((by decide : s3Flip * s3Weyl ≠ s3Weyl * 1) hcomm)
  · exact False.elim ((by decide : s3Flip * s3Weyl ≠ s3Weyl * s3Flip) hcomm)

private def s3UnipotentEquivBool : Bool ≃ s3Unipotent where
  toFun b := if b then ⟨s3Flip, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
  invFun h := decide (h.1 ≠ 1)
  left_inv b := by cases b <;> decide
  right_inv := by rintro ⟨a, ha⟩; rcases ha with rfl | rfl <;> exact Subtype.ext (by decide)

private lemma s3_doubleCoset_dichotomy (g : Equiv.Perm (Fin 3)) :
    DoubleCoset.mk s3Unipotent s3Unipotent g = DoubleCoset.mk s3Unipotent s3Unipotent 1 ∨
    DoubleCoset.mk s3Unipotent s3Unipotent g = DoubleCoset.mk s3Unipotent s3Unipotent s3Weyl := by
  have hcases : (g = 1 ∨ g = s3Flip) ∨
      (g = s3Weyl ∨ g = s3Flip * s3Weyl ∨ g = s3Weyl * s3Flip ∨
        g = s3Flip * s3Weyl * s3Flip) := by decide +revert
  let fH : s3Unipotent := ⟨s3Flip, Or.inr rfl⟩
  rcases hcases with (rfl | rfl) | (rfl | rfl | rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inl (by
      simpa only [mul_one] using DoubleCoset.mk_mem_mul (K := s3Unipotent) fH (1 : _))
  · exact Or.inr rfl
  · exact Or.inr (DoubleCoset.mk_mem_mul (K := s3Unipotent) fH s3Weyl)
  · exact Or.inr (DoubleCoset.mk_mul_mem (H := s3Unipotent) fH s3Weyl)
  · exact Or.inr (by
      rw [DoubleCoset.mk_mul_mem (H := s3Unipotent) fH (s3Flip * s3Weyl),
        DoubleCoset.mk_mem_mul (K := s3Unipotent) fH s3Weyl])

/-- **Concrete `0`-Binder Non-Abelian `S₃ ≅ GL₂(𝔽₂)` Bruhat Trace Evaluation**: on
`Equiv.Perm (Fin 3)`, there exist `H ≠ ⊥`, `ψ ≠ 1`, `v`, and `(f₁, f₂)` whose Bruhat strata
evaluate to identity `4`, degenerate `0`, open regular `2`, and total Gram `6`. -/
theorem exists_nonabelian_s3_bruhat_trace_evaluation :
    ∃ (H : Subgroup (Equiv.Perm (Fin 3)))
      (ψ : H →* Circle)
      (v : EuclideanSpace ℂ (Equiv.Perm (Fin 3)))
      (f₁ f₂ : Equiv.Perm (Fin 3) → ℂ),
      let : Fintype H := Fintype.ofFinite H
      let : Finite (BruhatQuotient H) := Quotient.finite _
      let : Fintype (BruhatQuotient H) := Fintype.ofFinite _
      let : DecidableEq (BruhatQuotient H) := Classical.decEq _
      let : ∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out) :=
        fun _ ↦ Fintype.ofFinite _
      let : DecidablePred (fun c : BruhatQuotient H ↦ IsRegularCell H H c.out) :=
        Classical.decPred _
      let : DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out) :=
        Classical.decPred _
      H ≠ ⊥ ∧ ψ ≠ 1 ∧
      besselPoincareIdCell (leftRegularUnitaryRep _) ψ v f₁ f₂ = 4 ∧
      besselPoincareDegCell (leftRegularUnitaryRep _) ψ v f₁ f₂ = 0 ∧
      besselPoincareOpenCell (leftRegularUnitaryRep _) ψ v f₁ f₂ = 2 ∧
      besselPoincareGram (leftRegularUnitaryRep _) ψ v f₁ f₂ = 6 := by
  let G := Equiv.Perm (Fin 3)
  let H := s3Unipotent; let ψ := s3GenericChar; let w : G := s3Weyl
  let π := leftRegularUnitaryRep G
  let v : EuclideanSpace ℂ G := WithLp.toLp 2 (Pi.single (1 : G) (1 : ℂ) + Pi.single w 1)
  let f₁ : G → ℂ := Pi.single (1 : G) (1 : ℂ)
  let f₂ : G → ℂ := Pi.single (1 : G) (1 : ℂ) + Pi.single w 1
  refine ⟨H, ψ, v, f₁, f₂, ?_⟩
  let : Fintype H := Fintype.ofFinite H
  let : Finite (BruhatQuotient H) := Quotient.finite _
  let : Fintype (BruhatQuotient H) := Fintype.ofFinite _
  let : DecidableEq (BruhatQuotient H) := Classical.decEq _
  let : ∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out) := fun _ ↦ Fintype.ofFinite _
  let : DecidablePred (fun c : BruhatQuotient H ↦ IsRegularCell H H c.out) := Classical.decPred _
  let : DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out) := Classical.decPred _
  have hH_ne : H ≠ ⊥ := fun hbot ↦
    (by decide : s3Flip ≠ 1) (Subgroup.mem_bot.mp (hbot ▸ (Or.inr rfl : s3Flip ∈ H)))
  have hcardH : Fintype.card H = 2 := by
    rw [← Fintype.card_congr s3UnipotentEquivBool, Fintype.card_bool]
  have hψ1 : (ψ ⟨1, Or.inl rfl⟩ : ℂ) = 1 := by
    change ((if (1 : G) = 1 then (1 : Circle) else -1 : Circle) : ℂ) = 1; simp
  have hψf : (ψ ⟨s3Flip, Or.inr rfl⟩ : ℂ) = -1 := by
    have hne : s3Flip ≠ 1 := by decide
    change ((if s3Flip = 1 then (1 : Circle) else -1 : Circle) : ℂ) = -1; simp [hne]
  have hψ_ne : ψ ≠ 1 := fun h1 ↦ by
    have hv : (ψ ⟨s3Flip, Or.inr rfl⟩ : ℂ) = 1 := by rw [h1]; rfl
    rw [hψf] at hv; norm_num at hv
  have hsumH : ∀ φ : H → ℂ, (∑ h : H, φ h) = φ ⟨1, Or.inl rfl⟩ + φ ⟨s3Flip, Or.inr rfl⟩ :=
    fun φ ↦ by rw [← Equiv.sum_comp s3UnipotentEquivBool, Fintype.sum_bool, add_comm]; rfl
  let u : EuclideanSpace ℂ G := besselIsotypicVector π ψ v
  have hu_at : ∀ x : G, u.ofLp x =
      (if x = 1 then (1 : ℂ) else 0) + (if x = w then 1 else 0) -
      (if s3Flip * x = 1 then 1 else 0) - (if s3Flip * x = w then 1 else 0) := fun x ↦ by
    change (besselIsotypicVector π ψ v).ofLp x = _
    rw [besselIsotypicVector_eq, WithLp.ofLp_sum, Finset.sum_apply, hsumH]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, π, leftRegularUnitaryRep_apply,
      hψ1, hψf, one_mul, neg_one_mul, v, Pi.add_apply, Pi.single_apply, inv_one,
      show s3Flip⁻¹ = s3Flip by decide]; ring
  have hu1 : u.ofLp 1 = 1 := by rw [hu_at]; simp [show (1 : G) ≠ w by decide,
    show s3Flip ≠ (1 : G) by decide, show s3Flip ≠ w by decide]
  have huw : u.ofLp w = 1 := by rw [hu_at]; simp [show w ≠ (1 : G) by decide,
    show s3Flip * w ≠ (1 : G) by decide, show s3Flip * w ≠ w by decide]
  have huf : u.ofLp s3Flip = -1 := by rw [hu_at]; simp [show s3Flip ≠ (1 : G) by decide,
    show s3Flip ≠ w by decide, show s3Flip * s3Flip = 1 by decide, show (1 : G) ≠ w by decide]
  have hufw : u.ofLp (s3Flip * w) = -1 := by
    rw [hu_at]; simp [show s3Flip * w ≠ (1 : G) by decide, show s3Flip * w ≠ w by decide,
      show s3Flip * (s3Flip * w) = w by decide, show w ≠ (1 : G) by decide]
  have huwf : u.ofLp (w * s3Flip) = 0 := by
    rw [hu_at]; simp [show w * s3Flip ≠ (1 : G) by decide, show w * s3Flip ≠ w by decide,
      show s3Flip * (w * s3Flip) ≠ 1 by decide, show s3Flip * (w * s3Flip) ≠ w by decide]
  have hufwf : u.ofLp (s3Flip * w * s3Flip) = 0 := by
    rw [hu_at]; simp [show s3Flip * w * s3Flip ≠ (1 : G) by decide,
      show s3Flip * w * s3Flip ≠ w by decide, show s3Flip * (s3Flip * w * s3Flip) ≠ 1 by decide,
      show s3Flip * (s3Flip * w * s3Flip) ≠ w by decide]
  have hu_normSq : ((‖u‖ ^ 2 : ℝ) : ℂ) = 4 := by
    have hinner : inner ℂ u u = 4 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      change (∑ x : G, u.ofLp x * star (u.ofLp x)) = 4
      rw [s3_sum_eq, hu1, huw, huf, hufw, huwf, hufwf]; norm_num
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hinner; rw [Complex.ofReal_pow]; exact hinner
  have hW_w : besselIsotypicMatrixCoeff π ψ v w = 2 := by
    rw [besselIsotypicMatrixCoeff_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change (∑ x : G, u.ofLp x * star ((π w u).ofLp x)) = 2
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [leftRegularUnitaryRep_apply, show w⁻¹ = w by decide]]
    rw [s3_sum_eq, mul_one, show w * w = 1 by decide, show w * (s3Flip * w) = s3Flip * w * s3Flip
      by decide, show w * (w * s3Flip) = s3Flip by decide,
      show w * (s3Flip * w * s3Flip) = s3Flip * w by decide, hu1, huw, huf, hufw, huwf, hufwf]
    norm_num
  have hconv : ∀ g : G, groupConvCross f₁ f₂ g =
      (if g = 1 then (1 : ℂ) else 0) + (if g = w then 1 else 0) := fun g ↦ by
    rw [groupConvCross_single_one_left]; simp only [f₂, Pi.add_apply, Pi.single_apply]
  have hJ1 : besselOrbitalIntegral ψ ψ 1 (groupConvCross f₁ f₂) = 2 := by
    rw [besselOrbitalIntegral_eq, hsumH, hsumH, hsumH]
    simp only [hψ1, hψf, hconv, star_one, star_neg, mul_one, one_mul, inv_one,
      show s3Flip⁻¹ = s3Flip by decide, show s3Flip * s3Flip = 1 by decide]
    simp [show (1 : G) ≠ w by decide, show s3Flip ≠ (1 : G) by decide, show s3Flip ≠ w by decide]
    norm_num
  have hJw : besselOrbitalIntegral ψ ψ w (groupConvCross f₁ f₂) = 1 := by
    rw [besselOrbitalIntegral_eq, hsumH, hsumH, hsumH]
    simp only [hψ1, hψf, hconv, star_one, star_neg, mul_one, one_mul, inv_one,
      show s3Flip⁻¹ = s3Flip by decide]
    simp [show w ≠ (1 : G) by decide, show w * s3Flip ≠ (1 : G) by decide,
      show w * s3Flip ≠ w by decide, show s3Flip * w ≠ (1 : G) by decide,
      show s3Flip * w ≠ w by decide, show s3Flip * w * s3Flip ≠ (1 : G) by decide,
      show s3Flip * w * s3Flip ≠ w by decide]
  have hid_val : besselPoincareIdCell π ψ v f₁ f₂ = 4 := by
    rw [besselPoincareIdCell_eq, hcardH, hu_normSq, hJ1]; norm_num
  have hcw_ne : DoubleCoset.mk H H w ≠ DoubleCoset.mk H H 1 := fun heq ↦ by
    obtain ⟨a, ha, b, hb, hrel⟩ := DoubleCoset.eq.mp heq.symm
    rcases (by rw [hrel, mul_one]; exact H.mul_mem ha hb : w ∈ H) with h | h
    · exact (by decide : s3Weyl ≠ 1) h
    · exact (by decide : s3Weyl ≠ s3Flip) h
  have hcw_reg : IsRegularCell H H (DoubleCoset.mk H H w).out := by
    obtain ⟨a, ha, b, hb, hrel⟩ :=
      DoubleCoset.eq.mp (DoubleCoset.out_eq' (DoubleCoset.mk H H w)).symm
    rw [isRegularCell_iff]; intro h₁ h₂ heq; rw [hrel] at heq
    have heq' : (⟨a⁻¹ * (h₁ : G) * a, H.mul_mem (H.mul_mem (H.inv_mem ha) h₁.2) ha⟩ : H).1 * w =
        w * (⟨b * (h₂ : G) * b⁻¹, H.mul_mem (H.mul_mem hb h₂.2) (H.inv_mem hb)⟩ : H).1 := by
      change a⁻¹ * (h₁ : G) * a * w = w * (b * (h₂ : G) * b⁻¹)
      calc a⁻¹ * (h₁ : G) * a * w = a⁻¹ * ((h₁ : G) * (a * w * b)) * b⁻¹ := by group
        _ = a⁻¹ * (a * w * b * (h₂ : G)) * b⁻¹ := by rw [heq]
        _ = w * (b * (h₂ : G) * b⁻¹) := by group
    have htriv := (isRegularCell_iff.mp s3Weyl_isRegular) _ _ heq'
    have h1' : a⁻¹ * (h₁ : G) * a = 1 := congrArg Subtype.val htriv.1
    have h2' : b * (h₂ : G) * b⁻¹ = 1 := congrArg Subtype.val htriv.2
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · calc (h₁ : G) = a * (a⁻¹ * (h₁ : G) * a) * a⁻¹ := by group
        _ = 1 := by rw [h1']; group
    · calc (h₂ : G) = b⁻¹ * (b * (h₂ : G) * b⁻¹) * b := by group
        _ = 1 := by rw [h2']; group
  have hdeg_val : besselPoincareDegCell π ψ v f₁ f₂ = 0 := by
    rw [besselPoincareDegCell_eq]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hc_cases := s3_doubleCoset_dichotomy c.out; rw [DoubleCoset.out_eq' c] at hc_cases
    rcases hc_cases with rfl | rfl
    · exact False.elim ((Finset.mem_filter.mp hc).2.1 rfl)
    · exact False.elim ((Finset.mem_filter.mp hc).2.2.1 hcw_reg)
  have hopen_val : besselPoincareOpenCell π ψ v f₁ f₂ = 2 := by
    rw [besselPoincareOpenCell_eq]
    set cw : BruhatQuotient H := DoubleCoset.mk H H w
    have hmem : cw ∈ Finset.univ.filter (fun c : BruhatQuotient H ↦
        c ≠ DoubleCoset.mk H H 1 ∧ IsRegularCell H H c.out) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ cw, hcw_ne, hcw_reg⟩
    rw [Finset.sum_eq_single cw]
    · obtain ⟨a, ha, b, hb, hrel⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' cw).symm
      rw [hrel, besselIsotypicMatrixCoeff_biEquivariant π ψ v ⟨a, ha⟩ w ⟨b, hb⟩,
        besselOrbitalIntegral_biEquivariant ψ ψ (groupConvCross f₁ f₂) ⟨a, ha⟩ w ⟨b, hb⟩,
        hW_w, hJw, star_mul', star_mul', show star (2 : ℂ) = 2 by simp]
      calc (star (ψ ⟨a, ha⟩ : ℂ) * 2 * star (ψ ⟨b, hb⟩ : ℂ)) *
              ((ψ ⟨a, ha⟩ : ℂ) * 1 * (ψ ⟨b, hb⟩ : ℂ))
          = 2 * ((ψ ⟨a, ha⟩ : ℂ) * star (ψ ⟨a, ha⟩ : ℂ)) *
              ((ψ ⟨b, hb⟩ : ℂ) * star (ψ ⟨b, hb⟩ : ℂ)) := by ring
        _ = 2 := by rw [circle_coe_mul_star, circle_coe_mul_star, mul_one, mul_one]
    · intro c hc hne
      have hc_cases := s3_doubleCoset_dichotomy c.out; rw [DoubleCoset.out_eq' c] at hc_cases
      rcases hc_cases with rfl | rfl
      · exact False.elim ((Finset.mem_filter.mp hc).2.1 rfl)
      · exact False.elim (hne rfl)
    · intro habs; exact False.elim (habs hmem)
  have hgram_val : besselPoincareGram π ψ v f₁ f₂ = 6 := by
    rw [globalBesselPoincare_bruhat_trace_decomposition, hid_val, hdeg_val, hopen_val]; norm_num
  exact ⟨hH_ne, hψ_ne, hid_val, hdeg_val, hopen_val, hgram_val⟩

/-- **Drop-One Regularity Sharpness Counterexample (Actual Gram Comparison)**: on
`Multiplicative (ZMod 2)` with `H = ⊤` (`|H| = 2`), `ψ = 1`, `π = leftRegularUnitaryRep G`,
`v = e₁`, and `f₁ = f₂ = δ₁`, the identity double coset `c₁ = [1]` is non-regular, the weighted
double-coset summand equals `besselPoincareGram = 2`, while omitting `|bruhatStabilizer|⁻¹` yields
`4 ≠ 2`. -/
theorem not_bruhatOpenCell_without_stabilizer_on_degenerate :
    ∃ (H : Subgroup (Multiplicative (ZMod 2))) (ψ : H →* Circle)
      (v : EuclideanSpace ℂ (Multiplicative (ZMod 2)))
      (f₁ f₂ : Multiplicative (ZMod 2) → ℂ),
      let π := leftRegularUnitaryRep (Multiplicative (ZMod 2))
      let c₁ : BruhatQuotient H := DoubleCoset.mk H H 1
      let : Fintype H := Fintype.ofFinite H
      let : Fintype (bruhatStabilizer H H c₁.out) := Fintype.ofFinite _
      ¬ IsRegularCell H H c₁.out ∧
        (Fintype.card (bruhatStabilizer H H c₁.out) : ℂ)⁻¹ *
            star (besselIsotypicMatrixCoeff π ψ v c₁.out) *
            besselOrbitalIntegral ψ ψ c₁.out (groupConvCross f₁ f₂) =
          besselPoincareGram π ψ v f₁ f₂ ∧
        star (besselIsotypicMatrixCoeff π ψ v c₁.out) *
            besselOrbitalIntegral ψ ψ c₁.out (groupConvCross f₁ f₂) ≠
          besselPoincareGram π ψ v f₁ f₂ := by
  let G := Multiplicative (ZMod 2)
  let H : Subgroup G := ⊤; let ψ : H →* Circle := 1; let π := leftRegularUnitaryRep G
  let v : EuclideanSpace ℂ G := WithLp.toLp 2 (Pi.single (1 : G) (1 : ℂ))
  let f₁ : G → ℂ := Pi.single (1 : G) (1 : ℂ)
  refine ⟨H, ψ, v, f₁, f₁, ?_⟩
  let c₁ : BruhatQuotient H := DoubleCoset.mk H H 1
  let : Fintype H := Fintype.ofFinite H
  let : Fintype (bruhatStabilizer H H c₁.out) := Fintype.ofFinite _
  have hcardG : Fintype.card G = 2 := by rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hcardH : Fintype.card H = 2 :=
    (Fintype.card_congr Subgroup.topEquiv.toEquiv).trans hcardG
  have hnotreg : ¬ IsRegularCell H H c₁.out := fun hreg ↦ by
    have h1 := (isRegularCell_iff.mp hreg) ⟨Multiplicative.ofAdd (1 : ZMod 2), trivial⟩
      ⟨Multiplicative.ofAdd (1 : ZMod 2), trivial⟩ (mul_comm _ _)
    exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2) : G) ≠ 1) (congrArg Subtype.val h1.1)
  have hcardS : Fintype.card (bruhatStabilizer H H c₁.out) = 2 :=
    (Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (mem_bruhatStabilizer_iff.mp x.2).1⟩
        invFun := fun x ↦ ⟨x.1, mem_bruhatStabilizer_iff.mpr
          ⟨x.2, c₁.out⁻¹ * x.1 * c₁.out, trivial, by group⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }).trans hcardH
  have hu_const : ∀ x : G, (besselIsotypicVector π ψ v).ofLp x = 1 := fun x ↦ by
    rw [besselIsotypicVector_eq, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_eq_single (⟨x, trivial⟩ : H)]
    · simp [π, ψ, v]
    · intro h _ hne
      have hne' : (h : G)⁻¹ * x ≠ 1 := fun heq ↦ hne (Subtype.ext (inv_mul_eq_one.mp heq))
      simp [π, ψ, v, hne']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hW_c : besselIsotypicMatrixCoeff π ψ v c₁.out = 2 := by
    rw [besselIsotypicMatrixCoeff_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hterm : ∀ x : G, (besselIsotypicVector π ψ v).ofLp x *
        star ((π c₁.out (besselIsotypicVector π ψ v)).ofLp x) = 1 := fun x ↦ by
      rw [leftRegularUnitaryRep_apply, hu_const, hu_const, star_one, mul_one]
    change (∑ x : G, (besselIsotypicVector π ψ v).ofLp x *
      star ((π c₁.out (besselIsotypicVector π ψ v)).ofLp x)) = 2
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, hcardG, nsmul_eq_mul]; norm_num
  have hJ_c : besselOrbitalIntegral ψ ψ c₁.out (groupConvCross f₁ f₁) = 2 := by
    rw [besselOrbitalIntegral_eq]
    have hinner : ∀ h₁ : H, (∑ h₂ : H,
        groupConvCross f₁ f₁ ((h₁ : G)⁻¹ * c₁.out * (h₂ : G)) *
          (ψ h₁ : ℂ) * star (ψ h₂ : ℂ)) = 1 := fun h₁ ↦ by
      rw [Finset.sum_eq_single (⟨c₁.out⁻¹ * (h₁ : G), trivial⟩ : H)]
      · have harg : (h₁ : G)⁻¹ * c₁.out * (c₁.out⁻¹ * (h₁ : G)) = 1 := by group
        rw [groupConvCross_single_one_left, harg]; simp [f₁, ψ]
      · intro h₂ _ hne
        have harg_ne : (h₁ : G)⁻¹ * c₁.out * (h₂ : G) ≠ 1 := fun heq ↦ by
          apply hne; apply Subtype.ext; change (h₂ : G) = c₁.out⁻¹ * (h₁ : G)
          calc (h₂ : G) = c₁.out⁻¹ * (h₁ : G) * ((h₁ : G)⁻¹ * c₁.out * (h₂ : G)) := by group
            _ = c₁.out⁻¹ * (h₁ : G) := by rw [heq, mul_one]
        rw [groupConvCross_single_one_left]; simp [f₁, Pi.single_eq_of_ne harg_ne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcardH, nsmul_eq_mul]; norm_num
  have hgram : besselPoincareGram π ψ v f₁ f₁ = 2 := by
    rw [besselPoincareGram_eq, besselPoincareVector_eq]
    have hp : (∑ g : G, f₁ g • π g (besselIsotypicVector π ψ v)) = besselIsotypicVector π ψ v := by
      rw [Finset.sum_eq_single (1 : G)]
      · simp [f₁]
      · intro g _ hne; simp [f₁, Pi.single_eq_of_ne hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hterm : ∀ x : G, (besselIsotypicVector π ψ v).ofLp x *
        star ((besselIsotypicVector π ψ v).ofLp x) = 1 := fun x ↦ by
      rw [hu_const, star_one, mul_one]
    simp only [Pi.star_apply, hterm, Finset.sum_const, Finset.card_univ, hcardG, nsmul_eq_mul]
    norm_num
  refine ⟨hnotreg, ?_, ?_⟩
  · rw [hcardS, hW_c, hJ_c, hgram, show star (2 : ℂ) = 2 by simp]; norm_num
  · rw [hW_c, hJ_c, hgram, show star (2 : ℂ) = 2 by simp]; norm_num

/-- **Universal Off-Diagonal Refutation of `HasIdentityCellOrthogonality`**: on any finite index
set `D.wIdx` containing distinct elements `w₀ ≠ w₁`, a nonzero off-diagonal entry
`idCell w₀ w₁ ≠ 0` refutes `HasIdentityCellOrthogonality D idCell`. -/
theorem not_hasIdentityCellOrthogonality_of_offDiag_nonzero {ι : Type*}
    (D : BruhatGramDatum ι) (idCell : ι → ι → ℂ) {w₀ w₁ : ι}
    (hw₀ : w₀ ∈ D.wIdx) (hw₁ : w₁ ∈ D.wIdx) (hne : w₀ ≠ w₁) (hval : idCell w₀ w₁ ≠ 0) :
    ¬ HasIdentityCellOrthogonality D idCell :=
  fun h ↦ hval (h.offDiag_eq_zero hw₀ hw₁ hne)

/-- **Concrete `0`-Binder Diagonal-Closeness Sharpness Evaluation**: diagonal exactness alone
(`0 ≤ D.etaDiag`, `∀ w ∈ D.wIdx, ‖idCell w w - dStar‖ ≤ D.etaDiag` with `D.wIdx = Finset.univ`
and `0 < D.dStar`) does not imply `HasIdentityCellOrthogonality D idCell`. -/
theorem exists_diagClose_not_hasIdentityCellOrthogonality :
    ∃ (D : BruhatGramDatum (Fin 2)) (idCell : Fin 2 → Fin 2 → ℂ),
      D.wIdx = Finset.univ ∧ 0 < D.dStar ∧ 0 ≤ D.etaDiag ∧
      (∀ w ∈ D.wIdx, ‖idCell w w - (D.dStar : ℂ)‖ ≤ D.etaDiag) ∧
      ¬ HasIdentityCellOrthogonality D idCell := by
  let D : BruhatGramDatum (Fin 2) :=
    { wIdx := Finset.univ, etaDiag := 0, etaDeg := 0, bArch := 0, tU := 1, dStar := 1 }
  refine ⟨D, fun _ _ ↦ 1, rfl, by norm_num [D], le_rfl, fun w _ ↦ by simp [D], ?_⟩
  exact not_hasIdentityCellOrthogonality_of_offDiag_nonzero D (fun _ _ ↦ 1)
    (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2)) (by decide) one_ne_zero

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.GlobalBessel
end
