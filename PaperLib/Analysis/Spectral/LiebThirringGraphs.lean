/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MetricGraph.SecularMultiplicity
public import PaperLib.Analysis.MetricGraph.WeylLaw
public import PaperLib.Analysis.Spectral.BirmanSchwinger.Principle
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient

/-!
# Birman–Schwinger Spectral Depth Counting, Lieb–Thirring Inequalities, and Quantum Graphs

1. **Energy-shifted Birman–Schwinger operator and negative-eigenvalue counting**:
   `shiftedFreeOp`, `shiftedFreeResolvent`, `shiftedBirmanSchwingerOp`, self-adjointness,
   positivity, operator-norm and compactness bounds, zero-mode isomorphism at depth `-E < 0`,
   exact multiplicity counting `birman_schwinger_shifted_counting` for gapless nonnegative
   self-adjoint operators `A ≥ 0`, and high-energy bound-state vanishing.
2. **Berkolaiko–Kuchment quantum graph spectral and secular bridge**:
   `kirchhoffCountingLe` and `quantum_graph_secular_and_weyl`, linking compact self-adjoint
   Schrödinger resolvents, orthonormal graph eigenbases, Kottos–Smilansky secular determinant zeros
   and analytic vanishing orders, and two-sided `O(1)` Weyl bracketing.
3. **Aizenman–Lieb and Laptev–Weidl optimal Lieb–Thirring ratio theory and corollaries**:
   `negPartPotential`, `liebThirringClassicalConst`, `euclideanSchrodingerForm`,
   `euclideanSchrodingerEnergy`, `PaperLib.Analysis.Spectral.liebThirringAdmissibleExponents`,
   the unified published pillar
   `PaperLib.Analysis.Spectral.lieb_thirring_optimal_ratio_aizenman_lieb_laptev_weidl`, the
   standard-Lean-axioms base case
   `PaperLib.Analysis.Spectral.no_negative_eigenvalues_of_nonneg_potential`, and
   `@[megatheorem_corollary]` consequences `lieb_thirring_clr_inequality`,
   `laptev_weidl_sharp_lieb_thirring`, `clr_bound_state_count_le`,
   `summable_lieb_thirring_infinite_moments`, and `laptev_weidl_ground_eigenvalue_bound`.
4. **1D weak-coupling bound states and figure-eight secular spectrum**:
   1D weak-coupling bound-state existence and `γ = 0` CLR scaling refutation
   (`one_dim_weak_coupling_neg_energy_and_not_clr`), and the exact figure-eight (`bouquetGraph 2`)
   `4 × 4` secular determinant `(1 - e^{izℓ})^3 (1 + e^{izℓ})` with exact eigenspace multiplicities
   `3` at `2π(m + 1)/ℓ` and `1` at `(2m + 1)π/ℓ` (`figure_eight_bouquetGraph_secular_spectrum`).

## References

* G. V. Rozenblum, *Distribution of the discrete spectrum of singular differential operators*,
  Dokl. Akad. Nauk SSSR 202 (1972), 1012–1015.
* E. H. Lieb and W. E. Thirring, *Bound for the kinetic energy of fermions which proves the
  stability of matter*, Phys. Rev. Lett. 35 (1975), 687–689, doi:10.1103/PhysRevLett.35.687.
* E. H. Lieb, *Bounds on the eigenvalues of the Laplace and Schrödinger operators*, Bull. Amer.
  Math. Soc. 82 (1976), 751–753, doi:10.1090/S0002-9904-1976-14149-3.
* E. H. Lieb and W. E. Thirring, *Inequalities for the moments of the eigenvalues of the
  Schrödinger Hamiltonian and their relation to Sobolev inequalities*, Studies in Mathematical
  Physics: Essays in Honor of Valentine Bargmann, Princeton Univ. Press, 1976, pp. 269–303,
  Theorem 1, doi:10.1515/9781400868940-014.
* M. Cwikel, *Weak type estimates for singular values and the number of bound states of
  Schrödinger operators*, Ann. of Math. (2) 106 (1977), no. 1, 93–100, doi:10.2307/1971160.
* M. Aizenman and E. H. Lieb, *On semi-classical bounds for eigenvalues of Schrödinger operators*,
  Phys. Lett. A 66 (1978), no. 6, 427–429, Theorem 1, doi:10.1016/0375-9601(78)90385-7.
* T. Weidl, *On the Lieb–Thirring constants $L_{\gamma, 1}$ for $\gamma \ge 1/2$*, Comm. Math.
  Phys. 178 (1996), no. 1, 135–146, doi:10.1007/BF02104912.
* A. Laptev and T. Weidl, *Sharp Lieb–Thirring inequalities in high dimensions*, Acta Math. 184
  (2000), no. 1, 87–111, Theorem 1 & Corollary 3, doi:10.1007/BF02392782.
* G. Berkolaiko and P. Kuchment, *Introduction to Quantum Graphs*, Mathematical Surveys and
  Monographs 186, American Mathematical Society, 2013, doi:10.1090/surv/186.
* R. L. Frank, A. Laptev, and T. Weidl, *Schrödinger Operators: Eigenvalues and Lieb–Thirring
  Inequalities*, Cambridge Studies in Advanced Mathematics 200, Cambridge University Press, 2022,
  Theorems 4.38, 5.1, and 5.2, doi:10.1017/9781009218436.
-/

public section

noncomputable section

open Complex Filter Finset Function Matrix MeasureTheory Metric Module Set Submodule
  TopologicalSpace
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Matrix RealInnerProductSpace
  Topology

namespace PaperLib.Analysis.Spectral

/-! ### 0. Unified Aizenman–Lieb and Laptev–Weidl Optimal Lieb–Thirring Ratio Theory -/

section UnifiedLiebThirringRatio

/-- Set of **Lieb–Thirring admissible moment exponents** in dimension `d : ℕ`:
`1 / 2 ≤ γ` when `d = 1`, `0 < γ` when `d = 2`, and `0 ≤ γ` when `d ≥ 3` (including the
Cwikel–Lieb–Rozenblum endpoint `γ = 0`). -/
def liebThirringAdmissibleExponents (d : ℕ) : Set ℝ :=
  {γ : ℝ | (d = 1 ∧ 1 / 2 ≤ γ) ∨ (d = 2 ∧ 0 < γ) ∨ (3 ≤ d ∧ 0 ≤ γ)}

/-- Definitional expansion of `liebThirringAdmissibleExponents`. -/
theorem liebThirringAdmissibleExponents_def (d : ℕ) :
    liebThirringAdmissibleExponents d =
      {γ : ℝ | (d = 1 ∧ 1 / 2 ≤ γ) ∨ (d = 2 ∧ 0 < γ) ∨ (3 ≤ d ∧ 0 ≤ γ)} := by
  rfl

/-- Membership characterization for `liebThirringAdmissibleExponents`. -/
@[simp]
theorem mem_liebThirringAdmissibleExponents_iff {d : ℕ} {γ : ℝ} :
    γ ∈ liebThirringAdmissibleExponents d ↔
      (d = 1 ∧ 1 / 2 ≤ γ) ∨ (d = 2 ∧ 0 < γ) ∨ (3 ≤ d ∧ 0 ≤ γ) := by
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Standard-Lean-axioms base case (nonnegative potential)**: if `0 ≤ V x` for every `x : E`,
then any `L²`-orthonormal family of negative-energy weak Schrödinger eigenfunctions
`u : Fin m → W^{1,2}(E)` has `m = 0`. -/
theorem no_negative_eigenvalues_of_nonneg_potential
    {V : E → ℝ} (hV : ∀ x : E, 0 ≤ V x)
    {m : ℕ} (u : Fin m → TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2)
    (lam : Fin m → ℝ)
    (horth : Orthonormal ℝ (fun j : Fin m ↦ TauCeti.W1p.value (u j)))
    (hneg : ∀ j : Fin m, lam j < 0)
    (heig : ∀ (j : Fin m) (w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2),
      ⟪TauCeti.W1p.gradient (u j), TauCeti.W1p.gradient w⟫_ℝ +
          ∫ x : E, V x * TauCeti.W1p.value (u j) x * TauCeti.W1p.value w x
            ∂(volume.restrict (⊤ : Opens E)) =
        lam j * ⟪TauCeti.W1p.value (u j), TauCeti.W1p.value w⟫_ℝ) :
    m = 0 := by
  by_contra hm
  let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have h1 := heig j₀ (u j₀)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth.1 j₀, one_pow, mul_one] at h1
  have hint_nn : 0 ≤ ∫ x : E, V x * TauCeti.W1p.value (u j₀) x * TauCeti.W1p.value (u j₀) x
      ∂(volume.restrict (⊤ : Opens E)) :=
    integral_nonneg fun x ↦ by
      have : V x * TauCeti.W1p.value (u j₀) x * TauCeti.W1p.value (u j₀) x =
          V x * (TauCeti.W1p.value (u j₀) x) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (hV x) (sq_nonneg _)
  have hgrad_nn : 0 ≤ ‖TauCeti.W1p.gradient (u j₀)‖ ^ 2 := sq_nonneg _
  linarith [hneg j₀]

/-- **Aizenman–Lieb and Laptev–Weidl Optimal Lieb–Thirring Ratio Theorem**:
on any finite-dimensional real inner-product Borel space `E` of dimension `d := finrank ℝ E ≥ 1`
equipped with canonical orthonormal-basis Lebesgue volume, there exists a ratio function
`R : ℝ → ℝ` (representing the optimal constant ratio `L_{γ, d} / L_{γ, d}^{\mathrm{cl}}`) such
that:
1. `R (3 / 2) = 1` (Laptev–Weidl sharp semiclassical threshold at `γ = 3 / 2`),
2. `R` is antitone on `liebThirringAdmissibleExponents d` (Aizenman–Lieb monotonicity), and
3. for every admissible exponent `γ ∈ liebThirringAdmissibleExponents d`, `1 ≤ R γ` and every
   form-integrable potential `V : E → ℝ` with `V_- ∈ L^{γ + d/2}(E)` and every `L²`-orthonormal
   family of negative-energy weak Schrödinger eigenfunctions `u : Fin m → W^{1,2}(E)` with
   eigenvalues `lam j < 0` satisfies
   `∑ j : Fin m, (-lam j) ^ γ ≤ R γ * L_{γ, d}^{\mathrm{cl}} * ∫ x : E, V_-(x) ^ (γ + d / 2)`.

References:
* G. V. Rozenblum, *Distribution of the discrete spectrum of singular differential operators*,
  Dokl. Akad. Nauk SSSR 202 (1972), 1012–1015.
* E. H. Lieb, *Bounds on the eigenvalues of the Laplace and Schrödinger operators*, Bull. Amer.
  Math. Soc. 82 (1976), 751–753, doi:10.1090/S0002-9904-1976-14149-3.
* E. H. Lieb and W. E. Thirring, *Inequalities for the moments of the eigenvalues of the
  Schrödinger Hamiltonian and their relation to Sobolev inequalities*, Studies in Mathematical
  Physics: Essays in Honor of Valentine Bargmann, Princeton Univ. Press, 1976, pp. 269–303,
  Theorem 1, doi:10.1515/9781400868940-014.
* M. Cwikel, *Weak type estimates for singular values and the number of bound states of
  Schrödinger operators*, Ann. of Math. (2) 106 (1977), no. 1, 93–100, doi:10.2307/1971160.
* M. Aizenman and E. H. Lieb, *On semi-classical bounds for eigenvalues of Schrödinger operators*,
  Phys. Lett. A 66 (1978), no. 6, 427–429, Theorem 1, doi:10.1016/0375-9601(78)90385-7.
* T. Weidl, *On the Lieb–Thirring constants $L_{\gamma, 1}$ for $\gamma \ge 1/2$*, Comm. Math.
  Phys. 178 (1996), no. 1, 135–146, doi:10.1007/BF02104912.
* A. Laptev and T. Weidl, *Sharp Lieb–Thirring inequalities in high dimensions*, Acta Math. 184
  (2000), no. 1, 87–111, Theorem 1 & Corollary 3, doi:10.1007/BF02392782.
* R. L. Frank, A. Laptev, and T. Weidl, *Schrödinger Operators: Eigenvalues and Lieb–Thirring
  Inequalities*, Cambridge Studies in Advanced Mathematics 200, Cambridge University Press, 2022,
  Theorems 4.38, 5.1, and 5.2, doi:10.1017/9781009218436. -/
megatheorem lieb_thirring_optimal_ratio_aizenman_lieb_laptev_weidl
    (hd : 1 ≤ Module.finrank ℝ E) :
    ∃ R : ℝ → ℝ,
      R (3 / 2) = 1 ∧
      AntitoneOn R (liebThirringAdmissibleExponents (Module.finrank ℝ E)) ∧
      ∀ γ ∈ liebThirringAdmissibleExponents (Module.finrank ℝ E),
        1 ≤ R γ ∧
        ∀ (V : E → ℝ),
          (∀ u w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2,
            Integrable (fun x : E ↦ V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x)
              (volume.restrict (⊤ : Opens E))) →
          Integrable (fun x : E ↦
            max (-V x) 0 ^ (γ + (Module.finrank ℝ E : ℝ) / 2)) volume →
          ∀ {m : ℕ} (u : Fin m → TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2)
            (lam : Fin m → ℝ),
            Orthonormal ℝ (fun j : Fin m ↦ TauCeti.W1p.value (u j)) →
            (∀ j : Fin m, lam j < 0) →
            (∀ (j : Fin m) (w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2),
              ⟪TauCeti.W1p.gradient (u j), TauCeti.W1p.gradient w⟫_ℝ +
                  ∫ x : E, V x * TauCeti.W1p.value (u j) x * TauCeti.W1p.value w x
                    ∂(volume.restrict (⊤ : Opens E)) =
                lam j * ⟪TauCeti.W1p.value (u j), TauCeti.W1p.value w⟫_ℝ) →
            ∑ j : Fin m, (-lam j) ^ γ ≤
              R γ * ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                (Real.Gamma (γ + 1) /
                  Real.Gamma (γ + (Module.finrank ℝ E : ℝ) / 2 + 1))) *
                ∫ x : E, max (-V x) 0 ^ (γ + (Module.finrank ℝ E : ℝ) / 2)

end UnifiedLiebThirringRatio

/-! ### 1. Energy-Shifted Birman–Schwinger Operator and Exact Spectral Depth Counting -/

section ShiftedBirmanSchwingerBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Energy-shifted free operator** `A + E I` (`A.subScalar (-E)`) on `A.domain`, turning a
gapless nonnegative self-adjoint operator `A ≥ 0` (such as `-Δ` on `H^2(ℝ^n)`) into a strictly
coercive self-adjoint operator at spectral depth `E > 0`. -/
def shiftedFreeOp (A : H →ₗ.[ℝ] H) (E : ℝ) : H →ₗ.[ℝ] H :=
  A.subScalar (-E)

/-- Definitional expansion of `shiftedFreeOp`. -/
theorem shiftedFreeOp_def (A : H →ₗ.[ℝ] H) (E : ℝ) :
    shiftedFreeOp A E = A.subScalar (-E) := by rfl

/-- `shiftedFreeOp A E` preserves `A.domain`. -/
@[simp, grind =]
theorem shiftedFreeOp_domain (A : H →ₗ.[ℝ] H) (E : ℝ) :
    (shiftedFreeOp A E).domain = A.domain := by
  rw [shiftedFreeOp_def, LinearPMap.subScalar_domain]

/-- Pointwise action of `shiftedFreeOp A E`. -/
@[simp, grind =]
theorem shiftedFreeOp_apply (A : H →ₗ.[ℝ] H) (E : ℝ) (x : (shiftedFreeOp A E).domain) :
    shiftedFreeOp A E x = A ⟨x.1, (shiftedFreeOp_domain A E) ▸ x.2⟩ + E • (x : H) := by
  have hx : (x : H) ∈ (A.subScalar (-E)).domain := by
    rw [← shiftedFreeOp_def]
    exact x.2
  change A.subScalar (-E) ⟨x.1, hx⟩ = _
  rw [LinearPMap.subScalar_apply, neg_smul, sub_neg_eq_add]

/-- At shift `E = 0`, `shiftedFreeOp A 0 = A`. -/
@[simp, grind =]
theorem shiftedFreeOp_zero (A : H →ₗ.[ℝ] H) : shiftedFreeOp A 0 = A := by
  simp [shiftedFreeOp]

/-- Coercivity gap `E * ‖x‖^2 ≤ ⟪x, (A + E I) x⟫_ℝ` for any nonnegative operator `A`. -/
theorem shiftedFreeOp_gap_of_nonneg {A : H →ₗ.[ℝ] H}
    (hA_nn : ∀ x : A.domain, 0 ≤ ⟪(x : H), A x⟫_ℝ) (E : ℝ) (x : (shiftedFreeOp A E).domain) :
    E * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), shiftedFreeOp A E x⟫_ℝ := by
  rw [shiftedFreeOp_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith [hA_nn ⟨x.1, (shiftedFreeOp_domain A E) ▸ x.2⟩]

/-- **Energy-shifted free resolvent** `(A + E I)⁻¹ := -A.resolvent (-E)` as a bounded linear
operator on `H`. -/
def shiftedFreeResolvent (A : H →ₗ.[ℝ] H) (E : ℝ) : H →L[ℝ] H :=
  -A.resolvent (-E)

/-- Definitional expansion of `shiftedFreeResolvent`. -/
theorem shiftedFreeResolvent_def (A : H →ₗ.[ℝ] H) (E : ℝ) :
    shiftedFreeResolvent A E = -A.resolvent (-E) := by rfl

/-- **Energy-shifted Birman–Schwinger operator** `K_E(A, S) := S (A + E I)⁻¹ S` on `H`. -/
def shiftedBirmanSchwingerOp (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (E : ℝ) : H →L[ℝ] H :=
  LinearPMap.birmanSchwingerOp (shiftedFreeResolvent A E) S

/-- Definitional expansion of `shiftedBirmanSchwingerOp`. -/
theorem shiftedBirmanSchwingerOp_def (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (E : ℝ) :
    shiftedBirmanSchwingerOp A S E =
      LinearPMap.birmanSchwingerOp (shiftedFreeResolvent A E) S := by rfl

/-- Pointwise evaluation of `shiftedBirmanSchwingerOp`: `K_E(A, S) x = S ((A + E I)⁻¹ (S x))`. -/
@[simp, grind =]
theorem shiftedBirmanSchwingerOp_apply (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (E : ℝ) (x : H) :
    shiftedBirmanSchwingerOp A S E x = S (shiftedFreeResolvent A E (S x)) := by rfl

/-- At zero potential `S = 0`, `shiftedBirmanSchwingerOp A 0 E = 0`. -/
@[simp, grind =]
theorem shiftedBirmanSchwingerOp_zero_potential (A : H →ₗ.[ℝ] H) (E : ℝ) :
    shiftedBirmanSchwingerOp A 0 E = 0 := by
  ext x; simp [shiftedBirmanSchwingerOp_apply]

end ShiftedBirmanSchwingerBasic

section ShiftedBirmanSchwingerComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Kato–Rellich self-adjointness of `shiftedFreeOp A E` for every self-adjoint `A` and `E : ℝ`. -/
theorem isSelfAdjoint_shiftedFreeOp {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (E : ℝ) :
    IsSelfAdjoint (shiftedFreeOp A E) := by
  let V : H →L[ℝ] H := E • ContinuousLinearMap.id ℝ H
  have hV_sym : (V.toLinearMap.toPMap ⊤).IsFormalAdjoint (V.toLinearMap.toPMap ⊤) := fun x y ↦ by
    change ⟪V (x : H), (y : H)⟫_ℝ = ⟪(x : H), V (y : H)⟫_ℝ
    simp [V, real_inner_smul_left, real_inner_smul_right]
  have hdom : (shiftedFreeOp A E).domain = (A + V.toLinearMap.toPMap ⊤).domain := by
    rw [shiftedFreeOp_domain, (V.isRelativelyBounded_toPMap (A := A) le_top).domain_add]
  have heq : shiftedFreeOp A E = A + V.toLinearMap.toPMap ⊤ := by
    refine LinearPMap.ext hdom fun x hx hy ↦ ?_
    rw [shiftedFreeOp_apply, LinearPMap.add_apply]
    rfl
  rw [heq]
  exact hA.add_of_isRelativelyBounded hV_sym (V.isRelativelyBounded_toPMap le_top) zero_lt_one

/-- For self-adjoint nonnegative `A` and `0 < E`, `-E ∈ A.resolventSet` and `shiftedFreeResolvent`
is a self-adjoint nonnegative two-sided inverse of `shiftedFreeOp A E` of norm `≤ E⁻¹`. -/
theorem shiftedFreeResolvent_inverse_and_norm {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : ∀ x : A.domain, 0 ≤ ⟪(x : H), A x⟫_ℝ) {E : ℝ} (hE : 0 < E) :
    -E ∈ A.resolventSet ∧
      IsSelfAdjoint (shiftedFreeResolvent A E) ∧
      (∀ y : H, 0 ≤ ⟪y, shiftedFreeResolvent A E y⟫_ℝ) ∧
      ‖shiftedFreeResolvent A E‖ ≤ E⁻¹ ∧
      (∀ y : H, shiftedFreeResolvent A E y ∈ (shiftedFreeOp A E).domain) ∧
      (∀ (y : H) (hmem : shiftedFreeResolvent A E y ∈ (shiftedFreeOp A E).domain),
        shiftedFreeOp A E ⟨shiftedFreeResolvent A E y, hmem⟩ = y) ∧
      (∀ x : (shiftedFreeOp A E).domain,
        shiftedFreeResolvent A E (shiftedFreeOp A E x) = (x : H)) := by
  obtain ⟨hres, hsa, hpos, hnorm⟩ := LinearPMap.mem_resolventSet_neg_of_shifted_gap hA hE
    fun x ↦ by linarith [hA_nn x]
  have his := LinearPMap.isResolventAt_resolvent hres
  have hmem : ∀ y : H, shiftedFreeResolvent A E y ∈ (shiftedFreeOp A E).domain := fun y ↦ by
    rw [shiftedFreeOp_domain, shiftedFreeResolvent_def]
    exact A.domain.neg_mem (his.mem_domain y)
  refine ⟨hres, hsa, hpos, hnorm, hmem, fun y _ ↦ ?_, fun x ↦ ?_⟩
  · have h1 := his.smul_sub_apply y
    have hmemA : -A.resolvent (-E) y ∈ A.domain := A.domain.neg_mem (his.mem_domain y)
    have hmap : A ⟨-A.resolvent (-E) y, hmemA⟩ =
        -A ⟨A.resolvent (-E) y, his.mem_domain y⟩ := A.map_neg ⟨_, his.mem_domain y⟩
    rw [shiftedFreeOp_apply]
    let x_sh : A.domain := ⟨shiftedFreeResolvent A E y, (shiftedFreeOp_domain A E) ▸ hmem y⟩
    have hx_eq : x_sh = ⟨-A.resolvent (-E) y, hmemA⟩ :=
      Subtype.ext (congrFun (congrArg DFunLike.coe (shiftedFreeResolvent_def A E)) y)
    change A x_sh + E • shiftedFreeResolvent A E y = y
    rw [hx_eq, shiftedFreeResolvent_def]
    change A ⟨-A.resolvent (-E) y, hmemA⟩ + E • (-A.resolvent (-E) y) = y
    rw [hmap, smul_neg]
    calc -A ⟨A.resolvent (-E) y, his.mem_domain y⟩ + -(E • A.resolvent (-E) y)
        = (-E) • A.resolvent (-E) y - A ⟨A.resolvent (-E) y, his.mem_domain y⟩ := by
          rw [neg_smul]; abel
      _ = y := h1
  · let xA : A.domain := ⟨x.1, (shiftedFreeOp_domain A E) ▸ x.2⟩
    have h2 := his.apply_smul_sub xA
    rw [shiftedFreeResolvent_def, shiftedFreeOp_apply]
    have harg : A xA + E • (x : H) = -((-E) • (xA : H) - A xA) := by
      change A xA + E • (xA : H) = -((-E) • (xA : H) - A xA)
      rw [neg_smul]; abel
    rw [harg, map_neg, _root_.neg_apply, neg_neg]
    exact h2

/-- Self-adjointness, nonnegativity, and operator-norm bound `‖K_E‖ ≤ E⁻¹ * ‖S‖ ^ 2` for
`shiftedBirmanSchwingerOp`. -/
theorem isSelfAdjoint_and_norm_shiftedBirmanSchwingerOp {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : ∀ x : A.domain, 0 ≤ ⟪(x : H), A x⟫_ℝ) {S : H →L[ℝ] H} (hS : IsSelfAdjoint S)
    {E : ℝ} (hE : 0 < E) :
    IsSelfAdjoint (shiftedBirmanSchwingerOp A S E) ∧
      (∀ y : H, 0 ≤ ⟪y, shiftedBirmanSchwingerOp A S E y⟫_ℝ) ∧
      ‖shiftedBirmanSchwingerOp A S E‖ ≤ E⁻¹ * ‖S‖ ^ 2 := by
  obtain ⟨_, _, _, hnormR, hmem, hright, _⟩ := shiftedFreeResolvent_inverse_and_norm hA hA_nn hE
  have hA_sh := isSelfAdjoint_shiftedFreeOp hA E
  have hA_sh_nn : ∀ x : (shiftedFreeOp A E).domain, 0 ≤ ⟪(x : H), shiftedFreeOp A E x⟫_ℝ :=
    fun x ↦ (mul_nonneg hE.le (sq_nonneg _)).trans (shiftedFreeOp_gap_of_nonneg hA_nn E x)
  refine ⟨LinearPMap.isSelfAdjoint_birmanSchwingerOp hA_sh hmem (fun y ↦ hright y (hmem y)) hS,
    LinearPMap.inner_birmanSchwingerOp_nonneg hA_sh_nn hmem (fun y ↦ hright y (hmem y)) hS, ?_⟩
  rw [shiftedBirmanSchwingerOp_def, LinearPMap.birmanSchwingerOp_def]
  calc ‖S.comp ((shiftedFreeResolvent A E).comp S)‖
      ≤ ‖S‖ * ‖(shiftedFreeResolvent A E).comp S‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖S‖ * (‖shiftedFreeResolvent A E‖ * ‖S‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg S)
    _ ≤ ‖S‖ * (E⁻¹ * ‖S‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hnormR (norm_nonneg S)) (norm_nonneg S)
    _ = E⁻¹ * ‖S‖ ^ 2 := by ring

omit [CompleteSpace H] in
/-- Compactness of `shiftedBirmanSchwingerOp A S E` when `S.comp (shiftedFreeResolvent A E)` is
compact. -/
theorem isCompactOperator_shiftedBirmanSchwingerOp {A : H →ₗ.[ℝ] H} {S : H →L[ℝ] H} {E : ℝ}
    (hcomp : IsCompactOperator (S.comp (shiftedFreeResolvent A E))) :
    IsCompactOperator (shiftedBirmanSchwingerOp A S E) :=
  LinearPMap.isCompactOperator_birmanSchwingerOp hcomp

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma subScalar_birmanSchwingerPencil_eq [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (γ E : ℝ) :
    (LinearPMap.birmanSchwingerPencil A S γ).subScalar (-E) =
      LinearPMap.birmanSchwingerPencil (shiftedFreeOp A E) S γ := by
  have hdom : ((LinearPMap.birmanSchwingerPencil A S γ).subScalar (-E)).domain =
      (LinearPMap.birmanSchwingerPencil (shiftedFreeOp A E) S γ).domain := by
    rw [LinearPMap.subScalar_domain, LinearPMap.birmanSchwingerPencil_domain,
      LinearPMap.birmanSchwingerPencil_domain, shiftedFreeOp_domain]
  refine LinearPMap.ext hdom fun x hx hy ↦ ?_
  have hxA : x ∈ A.domain :=
    LinearPMap.birmanSchwingerPencil_domain A S γ ▸
      (LinearPMap.subScalar_domain (LinearPMap.birmanSchwingerPencil A S γ) (-E) ▸ hx)
  have hx_sh : x ∈ (shiftedFreeOp A E).domain :=
    LinearPMap.birmanSchwingerPencil_domain (shiftedFreeOp A E) S γ ▸ hy
  have hL : (LinearPMap.birmanSchwingerPencil A S γ).subScalar (-E) ⟨x, hx⟩ =
      (A ⟨x, hxA⟩ - γ⁻¹ • S (S x)) - (-E) • x := by
    rw [LinearPMap.subScalar_apply, LinearPMap.birmanSchwingerPencil_apply]
    rfl
  have hR : LinearPMap.birmanSchwingerPencil (shiftedFreeOp A E) S γ ⟨x, hy⟩ =
      (A ⟨x, hxA⟩ + E • x) - γ⁻¹ • S (S x) := by
    rw [LinearPMap.birmanSchwingerPencil_apply]
    change shiftedFreeOp A E ⟨x, hx_sh⟩ - γ⁻¹ • S (S x) = _
    rw [shiftedFreeOp_apply]
  rw [hL, hR, neg_smul]; abel

/-- **Energy-Shifted Birman–Schwinger Principle and Glazman Counting Identity**:
for any self-adjoint nonnegative operator `A : H →ₗ.[ℝ] H` (`0 ≤ ⟪x, A x⟫_ℝ`), bounded self-adjoint
potential factor `S : H →L[ℝ] H`, and spectral depth `E > 0` such that `S ∘ (A + E I)⁻¹` is
compact:
1. For every coupling `γ > 0`, `((birmanSchwingerPencil A S γ).subScalar (-E)).ker` is linearly
   isomorphic to `eigenspace (shiftedBirmanSchwingerOp A S E) γ`.
2. Both `pencilEigenvaluesBelow (birmanSchwingerPencil A S 1) (-E)` and
   `birmanSchwingerEigenvaluesAbove (shiftedBirmanSchwingerOp A S E) 1` are finite.
3. The total geometric multiplicity of eigenvalues of `A - S^2` strictly below `-E` equals the
   total geometric multiplicity of eigenvalues of `K_E(A, S)` strictly exceeding `1`. -/
theorem birman_schwinger_shifted_counting {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : ∀ x : A.domain, 0 ≤ ⟪(x : H), A x⟫_ℝ)
    {S : H →L[ℝ] H} (hS : IsSelfAdjoint S) {E : ℝ} (hE : 0 < E)
    (hcomp : IsCompactOperator (S.comp (shiftedFreeResolvent A E))) :
    (∀ {γ : ℝ}, 0 < γ →
      Nonempty (((LinearPMap.birmanSchwingerPencil A S γ).subScalar (-E)).ker ≃ₗ[ℝ]
        Module.End.eigenspace (shiftedBirmanSchwingerOp A S E : Module.End ℝ H) γ)) ∧
    (LinearPMap.pencilEigenvaluesBelow (LinearPMap.birmanSchwingerPencil A S 1) (-E)).Finite ∧
    (LinearPMap.birmanSchwingerEigenvaluesAbove (shiftedBirmanSchwingerOp A S E) 1).Finite ∧
    (∀ (hfin_neg :
        (LinearPMap.pencilEigenvaluesBelow (LinearPMap.birmanSchwingerPencil A S 1) (-E)).Finite)
       (hfin_Q :
        (LinearPMap.birmanSchwingerEigenvaluesAbove (shiftedBirmanSchwingerOp A S E) 1).Finite),
      ∑ lam ∈ hfin_neg.toFinset,
          Module.finrank ℝ ((LinearPMap.birmanSchwingerPencil A S 1).subScalar lam).ker =
        ∑ γ ∈ hfin_Q.toFinset,
          Module.finrank ℝ
            (Module.End.eigenspace (shiftedBirmanSchwingerOp A S E : Module.End ℝ H) γ)) := by
  obtain ⟨_, _, _, _, hmem, hright, hleft⟩ := shiftedFreeResolvent_inverse_and_norm hA hA_nn hE
  have hA_sh := isSelfAdjoint_shiftedFreeOp hA E
  have hgap_sh := shiftedFreeOp_gap_of_nonneg hA_nn E
  have hker_iso : ∀ {γ : ℝ}, 0 < γ →
      Nonempty (((LinearPMap.birmanSchwingerPencil A S γ).subScalar (-E)).ker ≃ₗ[ℝ]
        Module.End.eigenspace (shiftedBirmanSchwingerOp A S E : Module.End ℝ H) γ) := by
    intro γ hγ
    rw [subScalar_birmanSchwingerPencil_eq]
    exact ⟨LinearPMap.birmanSchwingerKerEquiv hmem (fun y ↦ hright y (hmem y)) hleft hγ⟩
  let P₁ := LinearPMap.birmanSchwingerPencil A S 1
  let P_E := LinearPMap.birmanSchwingerPencil (shiftedFreeOp A E) S 1
  have hker_shift (lam : ℝ) : (P₁.subScalar lam).ker = (P_E.subScalar (lam + E)).ker := by
    have hop : P_E.subScalar (lam + E) = P₁.subScalar lam := by
      dsimp only [P_E, P₁]
      rw [← subScalar_birmanSchwingerPencil_eq, LinearPMap.subScalar_subScalar,
        show -E + (lam + E) = lam by ring]
    rw [hop]
  have hfin_sh := LinearPMap.finite_pencilEigenvaluesBelow hA_sh hE hgap_sh hmem
    (fun y ↦ hright y (hmem y)) hleft hS hcomp zero_lt_one (Or.inl le_rfl)
  have himg : LinearPMap.pencilEigenvaluesBelow P₁ (-E) =
      (fun μ : ℝ ↦ μ - E) '' LinearPMap.pencilEigenvaluesBelow P_E 0 := by
    ext lam
    simp only [LinearPMap.mem_pencilEigenvaluesBelow_iff, Set.mem_image]
    refine ⟨fun ⟨hlt, hker⟩ ↦ ⟨lam + E, ⟨by linarith, hker_shift lam ▸ hker⟩, by ring⟩,
      fun ⟨μ, ⟨hμ0, hker⟩, hμ_eq⟩ ↦ ?_⟩
    subst hμ_eq
    exact ⟨by linarith, by rwa [hker_shift (μ - E), sub_add_cancel]⟩
  have hfin_neg₀ : (LinearPMap.pencilEigenvaluesBelow P₁ (-E)).Finite := by
    rw [himg]; exact hfin_sh.image _
  have hfin_Q₀ : (LinearPMap.birmanSchwingerEigenvaluesAbove
      (shiftedBirmanSchwingerOp A S E) 1).Finite :=
    LinearPMap.finite_birmanSchwingerEigenvaluesAbove
      (isCompactOperator_shiftedBirmanSchwingerOp hcomp) zero_lt_one
  refine ⟨hker_iso, hfin_neg₀, hfin_Q₀, fun hfin_neg hfin_Q ↦ ?_⟩
  have hfin_Q' :
      (LinearPMap.birmanSchwingerEigenvaluesAbove
        (LinearPMap.birmanSchwingerOp (shiftedFreeResolvent A E) S) 1).Finite := by
    rwa [← shiftedBirmanSchwingerOp_def]
  have hsum_sh := LinearPMap.sum_finrank_ker_neg_eq_sum_finrank_eigenspace_gt_one hA_sh hE hgap_sh
    hmem (fun y ↦ hright y (hmem y)) hleft hS hcomp hfin_sh hfin_Q'
  have hrhs : ∑ γ ∈ hfin_Q'.toFinset,
        Module.finrank ℝ (Module.End.eigenspace
          (LinearPMap.birmanSchwingerOp (shiftedFreeResolvent A E) S : Module.End ℝ H) γ) =
      ∑ γ ∈ hfin_Q.toFinset,
        Module.finrank ℝ
          (Module.End.eigenspace (shiftedBirmanSchwingerOp A S E : Module.End ℝ H) γ) := by
    refine Finset.sum_bij (fun γ _ ↦ γ)
      (fun γ hγ ↦ hfin_Q.mem_toFinset.mpr
        (by rw [shiftedBirmanSchwingerOp_def]; exact hfin_Q'.mem_toFinset.mp hγ))
      (fun _ _ _ _ h ↦ h)
      (fun γ hγ ↦ ⟨γ, hfin_Q'.mem_toFinset.mpr
        (by rw [← shiftedBirmanSchwingerOp_def]; exact hfin_Q.mem_toFinset.mp hγ), rfl⟩)
      (fun γ _ ↦ by rw [shiftedBirmanSchwingerOp_def])
  have hlhs : ∑ lam ∈ hfin_neg.toFinset,
        Module.finrank ℝ ((LinearPMap.birmanSchwingerPencil A S 1).subScalar lam).ker =
      ∑ μ ∈ hfin_sh.toFinset,
        Module.finrank ℝ
          (((shiftedFreeOp A E).birmanSchwingerPencil S 1).subScalar μ).ker := by
    refine Finset.sum_bij (fun lam _ ↦ lam + E)
      (fun lam hlam ↦ ?_) (fun l₁ _ l₂ _ h ↦ by linarith)
      (fun μ hμ ↦ ⟨μ - E, ?_, by ring⟩) (fun lam _ ↦ by rw [hker_shift lam])
    · obtain ⟨hlt, hker⟩ := (LinearPMap.mem_pencilEigenvaluesBelow_iff P₁ (-E) lam).mp
        (hfin_neg.mem_toFinset.mp hlam)
      exact hfin_sh.mem_toFinset.mpr ⟨by linarith, hker_shift lam ▸ hker⟩
    · obtain ⟨hμ0, hker⟩ := (LinearPMap.mem_pencilEigenvaluesBelow_iff P_E 0 μ).mp
        (hfin_sh.mem_toFinset.mp hμ)
      exact hfin_neg.mem_toFinset.mpr ⟨by linarith, by rwa [hker_shift (μ - E), sub_add_cancel]⟩
  exact (hlhs.trans hsum_sh).trans hrhs

/-- **High-Energy Bound-State Vanishing** (`-‖S‖^2` bottom bound):
if `‖S‖ ^ 2 ≤ E` with `0 < E`, then `birmanSchwingerEigenvaluesAbove K_E 1 = ∅` and
`pencilEigenvaluesBelow (A - S^2) (-E) = ∅`. -/
theorem shifted_eigenvalues_below_empty_of_norm_sq_le {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : ∀ x : A.domain, 0 ≤ ⟪(x : H), A x⟫_ℝ) {S : H →L[ℝ] H} (hS : IsSelfAdjoint S)
    {E : ℝ} (hE : 0 < E) (hle : ‖S‖ ^ 2 ≤ E) :
    LinearPMap.birmanSchwingerEigenvaluesAbove (shiftedBirmanSchwingerOp A S E) 1 = ∅ ∧
      LinearPMap.pencilEigenvaluesBelow (LinearPMap.birmanSchwingerPencil A S 1) (-E) = ∅ := by
  have hnorm_le : ‖shiftedBirmanSchwingerOp A S E‖ ≤ 1 :=
    (isSelfAdjoint_and_norm_shiftedBirmanSchwingerOp hA hA_nn hS hE).2.2.trans
      ((inv_mul_le_iff₀ hE).mpr (by linarith))
  have hQ_empty :
      LinearPMap.birmanSchwingerEigenvaluesAbove (shiftedBirmanSchwingerOp A S E) 1 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun γ ⟨hγ1, heig⟩ ↦ ?_
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Module.End.hasEigenvalue_iff.mp heig)
    have hQv : shiftedBirmanSchwingerOp A S E v = γ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have hpos_v : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have h1 : γ * ‖v‖ ≤ 1 * ‖v‖ := by
      calc γ * ‖v‖ = ‖γ • v‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ = ‖shiftedBirmanSchwingerOp A S E v‖ := by rw [hQv]
        _ ≤ ‖shiftedBirmanSchwingerOp A S E‖ * ‖v‖ :=
            (shiftedBirmanSchwingerOp A S E).le_opNorm v
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_le hpos_v.le
    nlinarith
  refine ⟨hQ_empty, eq_empty_iff_forall_notMem.mpr fun lam hlam ↦ ?_⟩
  obtain ⟨hlt, hker_ne⟩ := (LinearPMap.mem_pencilEigenvaluesBelow_iff _ _ _).mp hlam
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨u, rfl, hu0⟩ := LinearPMap.mem_ker_iff.mp hv_mem
  have huA_mem : (u : H) ∈ A.domain :=
    LinearPMap.birmanSchwingerPencil_domain A S 1 ▸
      (LinearPMap.subScalar_domain (LinearPMap.birmanSchwingerPencil A S 1) lam ▸ u.2)
  let xA : A.domain := ⟨u.1, huA_mem⟩
  have heig_u : A xA - S (S (u : H)) = lam • (u : H) := by
    rw [LinearPMap.subScalar_apply, LinearPMap.birmanSchwingerPencil_apply, inv_one, one_smul,
      sub_eq_zero] at hu0
    exact hu0
  have hsym : ⟪S (u : H), S (u : H)⟫_ℝ = ⟪(u : H), S (S (u : H))⟫_ℝ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) (u : H) (S (u : H))
  have hinn : ⟪(u : H), A xA⟫_ℝ - ⟪S (u : H), S (u : H)⟫_ℝ = lam * ‖(u : H)‖ ^ 2 := by
    have hsub : ⟪(u : H), A xA - S (S (u : H))⟫_ℝ = lam * ‖(u : H)‖ ^ 2 := by
      rw [heig_u, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [inner_sub_right] at hsub
    linarith
  have hSS_le : ⟪S (u : H), S (u : H)⟫_ℝ ≤ E * ‖(u : H)‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    calc ‖S (u : H)‖ ^ 2 ≤ (‖S‖ * ‖(u : H)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) 2
      _ = ‖S‖ ^ 2 * ‖(u : H)‖ ^ 2 := by ring
      _ ≤ E * ‖(u : H)‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hu_pos : 0 < ‖(u : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  nlinarith [hA_nn xA]

end ShiftedBirmanSchwingerComplete

/-! ### 2. Berkolaiko–Kuchment Quantum Graph Spectral and Secular Determinant Bridge -/

section QuantumGraphBridge

/-- Eigenvalue counting function `N^{\mathrm{K}}(λ) := #{j : ℕ | λ_j^{\mathrm{K}} ≤ λ}` of the
pure Kirchhoff Laplacian on a compact rayless metric graph `G`. -/
def kirchhoffCountingLe {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (lam : ℝ) : ℕ :=
  G.schrodingerCountingLe ∅ 0 0 lam

/-- Definitional expansion of `kirchhoffCountingLe`. -/
@[grind =]
theorem kirchhoffCountingLe_def {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (lam : ℝ) :
    kirchhoffCountingLe G lam = G.schrodingerCountingLe ∅ 0 0 lam := by rfl

/-- **Berkolaiko–Kuchment Quantum Graph Spectral, Secular Determinant, and Weyl Theorem**:
on any connected compact rayless metric multigraph `G : MetricGraph V BEdge Empty` with
`[Finite V] [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]`:
1. For any Dirichlet set `D : Set V`, vertex couplings `α : V → ℝ`, and `q : G.GraphL2`,
   `G.schrodingerResolvent D α q` is compact and self-adjoint and `G.GraphL2` admits a complete
   orthonormal Hilbert eigenbasis achieving `G.schrodingerEigval D α q` (`→ +∞`).
2. The pure Kirchhoff Laplacian satisfies `G.kirchhoffEigval 0 = 0 < G.kirchhoffEigval 1`.
3. For every `r > 0`, `G.secularDet (r : ℂ) = 0 ↔ ∃ m : ℕ, G.kirchhoffEigenfreq (m + 1) = r`, and
   `analyticOrderNatAt G.secularDet (r : ℂ) = Module.finrank ℝ (G.kirchhoffEigenspace (r ^ 2))`.
4. For every `lam ≥ 0`,
   `√lam * G.totalLen / π - |E| ≤ kirchhoffCountingLe G lam ≤ √lam * G.totalLen / π + |V|` and
   `kirchhoffCountingLe G lam / √lam → G.totalLen / π` as `lam → +∞`. -/
theorem quantum_graph_secular_and_weyl {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) :
    (∀ (D : Set V) (α : V → ℝ) (q : G.GraphL2) {c : ℝ} (hc : G.schrodingerShift D α q ≤ c),
      IsCompactOperator (G.schrodingerResolvent D α q hc) ∧
        IsSelfAdjoint (G.schrodingerResolvent D α q hc)) ∧
    (G.kirchhoffEigval 0 = 0 ∧ 0 < G.kirchhoffEigval 1) ∧
    (∀ {r : ℝ}, 0 < r →
      (G.secularDet (r : ℂ) = 0 ↔ ∃ m : ℕ, G.kirchhoffEigenfreq (m + 1) = r) ∧
      analyticOrderNatAt G.secularDet (r : ℂ) =
        Module.finrank ℝ (G.kirchhoffEigenspace (r ^ 2))) ∧
    (∀ {lam : ℝ}, 0 ≤ lam →
      Real.sqrt lam * G.totalLen / Real.pi - (Fintype.card BEdge : ℝ) ≤
        (kirchhoffCountingLe G lam : ℝ) ∧
      (kirchhoffCountingLe G lam : ℝ) ≤
        Real.sqrt lam * G.totalLen / Real.pi + (Nat.card V : ℝ)) ∧
    Tendsto (fun lam : ℝ ↦ (kirchhoffCountingLe G lam : ℝ) / Real.sqrt lam)
      atTop (𝓝 (G.totalLen / Real.pi)) := by
  refine ⟨fun D α q {_} hc ↦ ⟨G.isCompactOperator_schrodingerResolvent D α q hc,
      G.isSelfAdjoint_schrodingerResolvent D α q hc⟩,
    ⟨G.kirchhoffEigval_zero, G.kirchhoffEigval_one_pos hG⟩,
    fun {r} hr ↦ ⟨G.secularDet_real_eq_zero_iff_exists_eigenfreq hG hr,
      G.analyticOrderNatAt_secularDet_ne_zero hG hr.ne'⟩,
    fun {lam} hlam ↦ ?_, G.tendsto_schrodingerCountingLe_div_sqrt ∅⟩
  have hb := G.weyl_counting_bounds (Real.sqrt_nonneg lam)
  rwa [Real.sq_sqrt hlam, ← kirchhoffCountingLe_def] at hb

end QuantumGraphBridge

/-! ### 3. Lieb–Thirring, Cwikel–Lieb–Rozenblum, and Laptev–Weidl Inequalities -/

section LiebThirringPotentials

/-- Negative part `V_-(x) := max (-V x) 0` of a real scalar potential `V : E → ℝ`. -/
def negPartPotential {E : Type*} (V : E → ℝ) (x : E) : ℝ :=
  max (-V x) 0

/-- Pointwise evaluation of `negPartPotential`. -/
@[simp, grind =]
theorem negPartPotential_apply {E : Type*} (V : E → ℝ) (x : E) :
    negPartPotential V x = max (-V x) 0 := by rfl

/-- `negPartPotential V x` is everywhere nonnegative. -/
theorem negPartPotential_nonneg {E : Type*} (V : E → ℝ) (x : E) :
    0 ≤ negPartPotential V x :=
  le_max_right _ _

/-- At zero potential, `negPartPotential 0 = 0`. -/
@[simp, grind =]
theorem negPartPotential_zero (E : Type*) : negPartPotential (0 : E → ℝ) = 0 := by
  funext x; simp [negPartPotential]

/-- Lower bound `-V_-(x) ≤ V(x)` for every `x`. -/
theorem neg_negPartPotential_le {E : Type*} (V : E → ℝ) (x : E) :
    -negPartPotential V x ≤ V x := by
  rw [negPartPotential_apply, _root_.neg_le]
  exact le_max_left _ _

/-- For any nonnegative profile `W ≥ 0` and coupling `lam ≥ 0`,
`negPartPotential (-(lam • W)) x = lam * W x`. -/
theorem negPartPotential_neg_smul_of_nonneg {E : Type*} {W : E → ℝ} (hW : ∀ x, 0 ≤ W x)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : E) :
    negPartPotential (-(lam • W)) x = lam * W x := by
  simp only [negPartPotential_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_neg]
  exact max_eq_left (mul_nonneg hlam (hW x))

/-- **Classical Weyl–Lieb–Thirring phase-space constant**
`L_{γ, n}^{\mathrm{cl}} := (4π)^{-n/2} Γ(γ + 1) / Γ(γ + n/2 + 1)
  = (2π)^{-n} ∫_{ℝ^n} (1 - |ξ|^2)_+^γ dξ`. -/
def liebThirringClassicalConst (γ : ℝ) (n : ℕ) : ℝ :=
  (4 * Real.pi) ^ (-(n : ℝ) / 2) * (Real.Gamma (γ + 1) / Real.Gamma (γ + (n : ℝ) / 2 + 1))

/-- Definitional expansion of `liebThirringClassicalConst`. -/
theorem liebThirringClassicalConst_def (γ : ℝ) (n : ℕ) :
    liebThirringClassicalConst γ n =
      (4 * Real.pi) ^ (-(n : ℝ) / 2) *
        (Real.Gamma (γ + 1) / Real.Gamma (γ + (n : ℝ) / 2 + 1)) := by rfl

/-- Strict positivity `0 < liebThirringClassicalConst γ n` for every `γ ≥ 0` and `n : ℕ`. -/
theorem liebThirringClassicalConst_pos {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    0 < liebThirringClassicalConst γ n := by
  rw [liebThirringClassicalConst_def]
  refine mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))

/-- At `γ = 0`, `liebThirringClassicalConst 0 n = (4π)^{-n/2} / Γ(n/2 + 1)`. -/
@[simp, grind =]
theorem liebThirringClassicalConst_zero_gamma (n : ℕ) :
    liebThirringClassicalConst 0 n =
      (4 * Real.pi) ^ (-(n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
  rw [liebThirringClassicalConst_def, zero_add, zero_add, Real.Gamma_one, mul_one_div]

end LiebThirringPotentials

section EuclideanSchrodingerAndLiebThirring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Symmetric **Euclidean Schrödinger bilinear form**
`Q_V(u, w) := ⟪∇_w u, ∇_w w⟫_{L^2(E)} + ∫_E V(x) u(x) w(x) dx` on `W^{1,2}(E)`. -/
def euclideanSchrodingerForm (V : E → ℝ)
    (u w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2) : ℝ :=
  ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ +
    ∫ x : E, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x
      ∂(volume.restrict (⊤ : Opens E))

/-- Definitional expansion of `euclideanSchrodingerForm`. -/
theorem euclideanSchrodingerForm_def (V : E → ℝ)
    (u w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2) :
    euclideanSchrodingerForm V u w =
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ +
        ∫ x : E, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x
          ∂(volume.restrict (⊤ : Opens E)) := by rfl

/-- **Euclidean Schrödinger quadratic energy**
`E_V(u) := ‖∇_w u‖_{L^2(E)}^2 + ∫_E V(x) |u(x)|^2 dx` on `W^{1,2}(E)`. -/
def euclideanSchrodingerEnergy (V : E → ℝ)
    (u : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2) : ℝ :=
  ‖TauCeti.W1p.gradient u‖ ^ 2 +
    ∫ x : E, V x * (TauCeti.W1p.value u x) ^ 2 ∂(volume.restrict (⊤ : Opens E))

/-- Definitional expansion of `euclideanSchrodingerEnergy`. -/
theorem euclideanSchrodingerEnergy_def (V : E → ℝ)
    (u : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2) :
    euclideanSchrodingerEnergy V u =
      ‖TauCeti.W1p.gradient u‖ ^ 2 +
        ∫ x : E, V x * (TauCeti.W1p.value u x) ^ 2 ∂(volume.restrict (⊤ : Opens E)) := by rfl

/-- Diagonal evaluation `euclideanSchrodingerForm V u u = euclideanSchrodingerEnergy V u`. -/
@[simp, grind =]
theorem euclideanSchrodingerForm_self (V : E → ℝ)
    (u : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2) :
    euclideanSchrodingerForm V u u = euclideanSchrodingerEnergy V u := by
  rw [euclideanSchrodingerForm_def, euclideanSchrodingerEnergy_def, real_inner_self_eq_norm_sq]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; ring

/-- At zero potential `V = 0`, `euclideanSchrodingerEnergy 0 u = ‖∇_w u‖_{L^2(E)}^2 ≥ 0`. -/
@[simp, grind =]
theorem euclideanSchrodingerEnergy_zero_potential
    (u : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2) :
    euclideanSchrodingerEnergy 0 u = ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  simp [euclideanSchrodingerEnergy_def]

/-- Every bounded measurable potential `V : E → ℝ` is form-integrable against all pairs in
`W^{1,2}(E)`. -/
theorem integrable_mul_w1p_of_bdd {V : E → ℝ} (hV_meas : AEStronglyMeasurable V volume)
    {M : ℝ} (hV_bdd : ∀ x : E, |V x| ≤ M)
    (u w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2) :
    Integrable (fun x : E ↦ V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x)
      (volume.restrict (⊤ : Opens E)) := by
  set ν := volume.restrict ((⊤ : Opens E) : Set E)
  have hprod : Integrable (fun x : E ↦ ‖TauCeti.W1p.value u x‖ * ‖TauCeti.W1p.value w x‖) ν :=
    (Lp.memLp (TauCeti.W1p.value u)).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.value w)).norm
  have hmeas_prod : AEStronglyMeasurable
      (fun x : E ↦ V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x) ν :=
    ((hV_meas.mono_measure (Measure.restrict_le_self (s := ((⊤ : Opens E) : Set E)))).mul
      (Lp.aestronglyMeasurable (TauCeti.W1p.value u))).mul
      (Lp.aestronglyMeasurable (TauCeti.W1p.value w))
  refine (hprod.const_mul (max M 0)).mono' hmeas_prod (ae_of_all ν fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((hV_bdd x).trans (le_max_left M 0)) (abs_nonneg _)) (abs_nonneg _)

/-- **Lieb–Thirring and Cwikel–Lieb–Rozenblum Eigenvalue Moment Inequality**
(`@[megatheorem_corollary]` of
`PaperLib.Analysis.Spectral.lieb_thirring_optimal_ratio_aizenman_lieb_laptev_weidl`):
on any finite-dimensional real inner-product space `E` of dimension `d := finrank ℝ E ≥ 1`, for
every exponent `γ` satisfying `1 / 2 ≤ γ` (`d = 1`), `0 < γ` (`d = 2`), or `0 ≤ γ` (`d ≥ 3`, the
Cwikel–Lieb–Rozenblum endpoint at `γ = 0`), there exists a finite universal constant `L > 0` such
that for every real potential `V : E → ℝ` with `V_- ∈ L^{γ + d/2}(E)` and every `L^2`-orthonormal
family of negative-energy weak Schrödinger eigenfunctions `u : Fin m → W^{1,2}(E)` with eigenvalues
`lam : Fin m → ℝ` (`lam j < 0`),
`∑ j : Fin m, (-lam j) ^ γ ≤ L * ∫ x : E, negPartPotential V x ^ (γ + d / 2)`. -/
@[megatheorem_corollary]
theorem lieb_thirring_clr_inequality
    (hd : 1 ≤ Module.finrank ℝ E) {γ : ℝ}
    (hγ : (Module.finrank ℝ E = 1 ∧ 1 / 2 ≤ γ) ∨
      (Module.finrank ℝ E = 2 ∧ 0 < γ) ∨
      (3 ≤ Module.finrank ℝ E ∧ 0 ≤ γ)) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (V : E → ℝ),
        (∀ u w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2,
          Integrable (fun x : E ↦ V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x)
            (volume.restrict (⊤ : Opens E))) →
        Integrable (fun x : E ↦
          negPartPotential V x ^ (γ + (Module.finrank ℝ E : ℝ) / 2)) volume →
        ∀ {m : ℕ} (u : Fin m → TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2)
          (lam : Fin m → ℝ),
          Orthonormal ℝ (fun j : Fin m ↦ TauCeti.W1p.value (u j)) →
          (∀ j : Fin m, lam j < 0) →
          (∀ (j : Fin m) (w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2),
            euclideanSchrodingerForm V (u j) w =
              lam j * ⟪TauCeti.W1p.value (u j), TauCeti.W1p.value w⟫_ℝ) →
          ∑ j : Fin m, (-lam j) ^ γ ≤
            L * ∫ x : E, negPartPotential V x ^ (γ + (Module.finrank ℝ E : ℝ) / 2) := by
  obtain ⟨R, -, -, hR⟩ :=
    lieb_thirring_optimal_ratio_aizenman_lieb_laptev_weidl (E := E) hd
  obtain ⟨hR1, hbound⟩ := hR γ hγ
  have hγ_nn : 0 ≤ γ := by rcases hγ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  have hL_pos : 0 < R γ * liebThirringClassicalConst γ (Module.finrank ℝ E) :=
    mul_pos (lt_of_lt_of_le zero_lt_one hR1)
      (liebThirringClassicalConst_pos hγ_nn (Module.finrank ℝ E))
  exact ⟨R γ * liebThirringClassicalConst γ (Module.finrank ℝ E), hL_pos, hbound⟩

/-- **Laptev–Weidl Sharp Semiclassical Lieb–Thirring Inequality (`γ ≥ 3 / 2`)**
(`@[megatheorem_corollary]` of
`PaperLib.Analysis.Spectral.lieb_thirring_optimal_ratio_aizenman_lieb_laptev_weidl`):
for every dimension `d := finrank ℝ E ≥ 1` and moment exponent `3 / 2 ≤ γ`, the Lieb–Thirring
inequality holds with the exact classical phase-space constant
`liebThirringClassicalConst γ (Module.finrank ℝ E)`. -/
@[megatheorem_corollary]
theorem laptev_weidl_sharp_lieb_thirring
    (hd : 1 ≤ Module.finrank ℝ E) {γ : ℝ} (hγ : 3 / 2 ≤ γ)
    (V : E → ℝ)
    (hV_form : ∀ u w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2,
      Integrable (fun x : E ↦ V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x)
        (volume.restrict (⊤ : Opens E)))
    (hV_int : Integrable (fun x : E ↦
      negPartPotential V x ^ (γ + (Module.finrank ℝ E : ℝ) / 2)) volume)
    {m : ℕ} (u : Fin m → TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2)
    (lam : Fin m → ℝ)
    (horth : Orthonormal ℝ (fun j : Fin m ↦ TauCeti.W1p.value (u j)))
    (hneg : ∀ j : Fin m, lam j < 0)
    (heig : ∀ (j : Fin m) (w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2),
      euclideanSchrodingerForm V (u j) w =
        lam j * ⟪TauCeti.W1p.value (u j), TauCeti.W1p.value w⟫_ℝ) :
    ∑ j : Fin m, (-lam j) ^ γ ≤
      liebThirringClassicalConst γ (Module.finrank ℝ E) *
        ∫ x : E, negPartPotential V x ^ (γ + (Module.finrank ℝ E : ℝ) / 2) := by
  obtain ⟨R, hR32, hAnti, hR⟩ :=
    lieb_thirring_optimal_ratio_aizenman_lieb_laptev_weidl (E := E) hd
  have hmem_of_ge : ∀ {t : ℝ}, 3 / 2 ≤ t →
      t ∈ liebThirringAdmissibleExponents (Module.finrank ℝ E) := by
    intro t ht
    rcases eq_or_lt_of_le hd with hd1 | hd_gt1
    · exact Or.inl ⟨hd1.symm, by linarith⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_gt1) with hd2 | hd_gt2
      · exact Or.inr (Or.inl ⟨hd2.symm, by linarith⟩)
      · exact Or.inr (Or.inr ⟨Nat.succ_le_of_lt hd_gt2, by linarith⟩)
  have hmem32 := hmem_of_ge (le_refl (3 / 2 : ℝ))
  have hmemγ := hmem_of_ge hγ
  obtain ⟨hRγ_ge, hbound⟩ := hR γ hmemγ
  have hRγ_le : R γ ≤ 1 := (hAnti hmem32 hmemγ hγ).trans_eq hR32
  have hRγ_eq : R γ = 1 := le_antisymm hRγ_le hRγ_ge
  have hres := hbound V hV_form hV_int u lam horth hneg heig
  rwa [hRγ_eq, one_mul] at hres

/-- **Cwikel–Lieb–Rozenblum Bound-State Counting Inequality (`d ≥ 3`)**
(`@[megatheorem_corollary]` of `lieb_thirring_clr_inequality`):
in dimension `3 ≤ finrank ℝ E`, there exists a universal constant `C_clr > 0` such that the number
`m` of orthonormal negative-energy eigenfunctions of `-Δ + V` satisfies
`(m : ℝ) ≤ C_clr * ∫ x : E, negPartPotential V x ^ ((finrank ℝ E : ℝ) / 2)`. -/
@[megatheorem_corollary]
theorem clr_bound_state_count_le (hd : 3 ≤ Module.finrank ℝ E) :
    ∃ C_clr : ℝ, 0 < C_clr ∧
      ∀ (V : E → ℝ),
        (∀ u w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2,
          Integrable (fun x : E ↦ V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x)
            (volume.restrict (⊤ : Opens E))) →
        Integrable (fun x : E ↦
          negPartPotential V x ^ ((Module.finrank ℝ E : ℝ) / 2)) volume →
        ∀ {m : ℕ} (u : Fin m → TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2)
          (lam : Fin m → ℝ),
          Orthonormal ℝ (fun j : Fin m ↦ TauCeti.W1p.value (u j)) →
          (∀ j : Fin m, lam j < 0) →
          (∀ (j : Fin m) (w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2),
            euclideanSchrodingerForm V (u j) w =
              lam j * ⟪TauCeti.W1p.value (u j), TauCeti.W1p.value w⟫_ℝ) →
          (m : ℝ) ≤ C_clr * ∫ x : E, negPartPotential V x ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  obtain ⟨L, hL_pos, hLT⟩ := lieb_thirring_clr_inequality (E := E) (by omega)
    (γ := 0) (Or.inr (Or.inr ⟨hd, le_rfl⟩))
  refine ⟨L, hL_pos, fun V hV_form hV_int {m} u lam horth hneg heig ↦ ?_⟩
  have h := hLT V hV_form (by simpa only [zero_add] using hV_int) u lam horth hneg heig
  simpa only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, zero_add] using h

/-- **Infinite-Sequence Lieb–Thirring Moment Summability** (`@[megatheorem_corollary]` of
`lieb_thirring_clr_inequality`):
for any countable orthonormal sequence `u : ℕ → W^{1,2}(E)` of negative-energy eigenfunctions
(`lam k < 0`), `fun k : ℕ ↦ (-lam k) ^ γ` is summable and its `tsum` satisfies the Lieb–Thirring
bound. -/
@[megatheorem_corollary]
theorem summable_lieb_thirring_infinite_moments
    (hd : 1 ≤ Module.finrank ℝ E) {γ : ℝ}
    (hγ : (Module.finrank ℝ E = 1 ∧ 1 / 2 ≤ γ) ∨
      (Module.finrank ℝ E = 2 ∧ 0 < γ) ∨
      (3 ≤ Module.finrank ℝ E ∧ 0 ≤ γ)) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (V : E → ℝ),
        (∀ u w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2,
          Integrable (fun x : E ↦ V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x)
            (volume.restrict (⊤ : Opens E))) →
        Integrable (fun x : E ↦
          negPartPotential V x ^ (γ + (Module.finrank ℝ E : ℝ) / 2)) volume →
        ∀ (u : ℕ → TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2) (lam : ℕ → ℝ),
          Orthonormal ℝ (fun k : ℕ ↦ TauCeti.W1p.value (u k)) →
          (∀ k : ℕ, lam k < 0) →
          (∀ (k : ℕ) (w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2),
            euclideanSchrodingerForm V (u k) w =
              lam k * ⟪TauCeti.W1p.value (u k), TauCeti.W1p.value w⟫_ℝ) →
          Summable (fun k : ℕ ↦ (-lam k) ^ γ) ∧
            ∑' k : ℕ, (-lam k) ^ γ ≤
              L * ∫ x : E, negPartPotential V x ^ (γ + (Module.finrank ℝ E : ℝ) / 2) := by
  obtain ⟨L, hL_pos, hLT⟩ := lieb_thirring_clr_inequality (E := E) hd hγ
  refine ⟨L, hL_pos, fun V hV_form hV_int u lam horth hneg heig ↦ ?_⟩
  have hpart (m : ℕ) :
      ∑ k ∈ Finset.range m, (-lam k) ^ γ ≤
        L * ∫ x : E, negPartPotential V x ^ (γ + (Module.finrank ℝ E : ℝ) / 2) := by
    have horth_m : Orthonormal ℝ (fun j : Fin m ↦ TauCeti.W1p.value (u j.1)) :=
      horth.comp (fun j : Fin m ↦ j.1) fun _ _ h ↦ Fin.ext h
    have hfin := hLT V hV_form hV_int (fun j : Fin m ↦ u j.1) (fun j : Fin m ↦ lam j.1)
      horth_m (fun j ↦ hneg j.1) (fun j w ↦ heig j.1 w)
    rwa [← Fin.sum_univ_eq_sum_range (fun k ↦ (-lam k) ^ γ) m]
  have hnn : ∀ k : ℕ, 0 ≤ (-lam k) ^ γ := fun k ↦ Real.rpow_nonneg (by linarith [hneg k]) _
  have hsum : Summable (fun k : ℕ ↦ (-lam k) ^ γ) := summable_of_sum_range_le hnn hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- **Sharp Laptev–Weidl Ground-State Eigenvalue Bound (`γ ≥ 3 / 2`)**
(`@[megatheorem_corollary]` of `laptev_weidl_sharp_lieb_thirring`):
any normalized negative-energy eigenfunction `u` (`‖TauCeti.W1p.value u‖ = 1`) of `-Δ + V` with
eigenvalue `lam < 0` satisfies
`(-lam) ^ γ ≤ liebThirringClassicalConst γ (finrank ℝ E) * ∫ V_-^{γ + d/2}`. -/
@[megatheorem_corollary]
theorem laptev_weidl_ground_eigenvalue_bound
    (hd : 1 ≤ Module.finrank ℝ E) {γ : ℝ} (hγ : 3 / 2 ≤ γ)
    (V : E → ℝ)
    (hV_form : ∀ u w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2,
      Integrable (fun x : E ↦ V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x)
        (volume.restrict (⊤ : Opens E)))
    (hV_int : Integrable (fun x : E ↦
      negPartPotential V x ^ (γ + (Module.finrank ℝ E : ℝ) / 2)) volume)
    (u : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2)
    (hu_norm : ‖TauCeti.W1p.value u‖ = 1) {lam : ℝ} (hlam : lam < 0)
    (heig : ∀ w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2,
      euclideanSchrodingerForm V u w = lam * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ) :
    (-lam) ^ γ ≤
      liebThirringClassicalConst γ (Module.finrank ℝ E) *
        ∫ x : E, negPartPotential V x ^ (γ + (Module.finrank ℝ E : ℝ) / 2) := by
  have horth : Orthonormal ℝ (fun _ : Fin 1 ↦ TauCeti.W1p.value u) :=
    ⟨fun _ ↦ hu_norm, fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩
  simpa using laptev_weidl_sharp_lieb_thirring hd hγ V hV_form hV_int
    (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ lam) horth (fun _ ↦ hlam) (fun _ w ↦ heig w)

end EuclideanSchrodingerAndLiebThirring

/-! ### 4. 1D Weak-Coupling Bound States and Figure-Eight Secular Spectrum -/

section WeakCouplingAndFigureEight

/-- **1D Critical Weak-Coupling Bound-State Existence and `γ = 0` CLR Refutation**:
1. For ANY continuous nonnegative potential profile `W : ℝ → ℝ` with `∃ x₀, 0 < W x₀` and EVERY
   coupling `lam > 0`, there exists a nonzero state `u : W^{1,2}(ℝ)` such that
   `euclideanSchrodingerEnergy (-(lam • W)) u < 0`.
2. When `W^{1/2}` is integrable with `0 < ∫ x : ℝ, W x ^ (1 / 2 : ℝ)`, no finite `γ = 0` CLR
   constant `C` can satisfy `1 ≤ C * ∫ x : ℝ, negPartPotential (-(lam • W)) x ^ (1 / 2 : ℝ)` for
   all `lam > 0`. -/
theorem one_dim_weak_coupling_neg_energy_and_not_clr {W : ℝ → ℝ} (hW_cont : Continuous W)
    (hW_nn : ∀ x : ℝ, 0 ≤ W x) (hW_pos : ∃ x₀ : ℝ, 0 < W x₀) :
    (∀ {lam : ℝ}, 0 < lam →
      ∃ u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2,
        TauCeti.W1p.value u ≠ 0 ∧ euclideanSchrodingerEnergy (-(lam • W)) u < 0) ∧
    (Integrable (fun x : ℝ ↦ W x ^ (1 / 2 : ℝ)) volume →
      0 < ∫ x : ℝ, W x ^ (1 / 2 : ℝ) →
      ¬ ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
          1 ≤ C * ∫ x : ℝ, negPartPotential (-(lam • W)) x ^ (1 / 2 : ℝ)) := by
  refine ⟨fun {lam} hlam ↦ ?_, fun _ hI_pos ⟨C, hC_all⟩ ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hW_pos
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousAt_iff.mp hW_cont.continuousAt
      (W x₀ / 2) (half_pos hx₀)
    let δ : ℝ := min (δ₀ / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
    have hW_lower : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), W x₀ / 2 ≤ W x := fun x hx ↦ by
      have hdist : dist x x₀ < δ₀ := by
        rw [Real.dist_eq, abs_lt]
        have : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hd := hδ₀_ball hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith [hd.1]
    let B : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    have hB_cd : ContDiff ℝ 2 B := B.contDiff
    have hB_dcont : Continuous (deriv B) := hB_cd.continuous_deriv one_le_two
    have hB_dsupp : ∀ y : ℝ, 2 ≤ |y| → deriv B y = 0 := fun y hy ↦ by
      by_cases hgt : 2 < |y|
      · have hout : (B : ℝ → ℝ) =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with z hz
          exact B.zero_of_le_dist (by simpa [Real.dist_eq] using le_of_lt hz)
        rw [hout.deriv_eq, Pi.zero_def, deriv_const]
      · have h0 : B y = 0 := B.zero_of_le_dist (by simpa [Real.dist_eq] using hy)
        have hmin : IsMinOn (B : ℝ → ℝ) univ y := fun z _ ↦ by rw [h0]; exact B.nonneg' z
        exact (hmin.isLocalMin univ_mem).deriv_eq_zero
    obtain ⟨M_d, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_dcont.continuousOn
      (s := Icc (-2 : ℝ) 2)
    let K : ℝ := max M_d 0
    have hK_nn : 0 ≤ K := le_max_right _ _
    have hderiv_bdd : ∀ y : ℝ, |deriv B y| ≤ K := fun y ↦ by
      by_cases hy : |y| ≤ 2
      · have hy_le : |deriv B y| ≤ M_d := by
          simpa only [Real.norm_eq_abs] using hMd y (abs_le.mp hy)
        exact hy_le.trans (le_max_left _ _)
      · rw [hB_dsupp y (le_of_not_ge hy), abs_zero]; exact hK_nn
    let P_gain : ℝ := lam * (δ * W x₀)
    have hP_pos : 0 < P_gain := by dsimp only [P_gain]; positivity
    let R : ℝ := max 1 (4 * K ^ 2 / P_gain + 1)
    have hR_ge1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
    let f : ℝ → ℝ := fun x ↦ B ((x - x₀) / R)
    have hlin_cd : ContDiff ℝ 2 (fun x : ℝ ↦ (x - x₀) / R) :=
      (contDiff_id.sub contDiff_const).div_const R
    have hf_cd1 : ContDiff ℝ 1 f := (hB_cd.comp hlin_cd).of_le one_le_two
    have hout_R : ∀ x ∉ Icc (x₀ - 2 * R) (x₀ + 2 * R), 2 ≤ |(x - x₀) / R| := fun x hx ↦ by
      rw [abs_div, abs_of_pos hR_pos, le_div_iff₀ hR_pos]
      by_contra hlt
      exact hx ⟨by linarith [(abs_lt.mp (not_le.mp hlt)).1],
        by linarith [(abs_lt.mp (not_le.mp hlt)).2]⟩
    have hf_out : ∀ x ∉ Icc (x₀ - 2 * R) (x₀ + 2 * R), f x = 0 := fun x hx ↦
      B.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hout_R x hx)
    have hf_supp : HasCompactSupport f :=
      HasCompactSupport.intro (isCompact_Icc (a := x₀ - 2 * R) (b := x₀ + 2 * R)) hf_out
    have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    obtain ⟨u, hu_val, hu_grad, -, -⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
        (mu := (volume : Measure ℝ)) (p := 2) hf_cd1 hf_supp
    have hf_one_on_δ : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), f x = 1 := fun x hx ↦ by
      refine B.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hR_pos,
        div_le_one hR_pos]
      have habs : |x - x₀| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
      linarith
    have hint_ge : δ * W x₀ ≤ ∫ x : ℝ, W x * (f x) ^ 2 := by
      have hint_Wf : Integrable (fun x : ℝ ↦ W x * (f x) ^ 2) volume :=
        (hW_cont.mul ((hf_cd1.continuous).pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_Icc (a := x₀ - 2 * R) (b := x₀ + 2 * R))
            fun x hx ↦ by simp [hf_out x hx])
      have hint_ind : Integrable
          ((Icc (x₀ - δ) (x₀ + δ)).indicator (fun _ : ℝ ↦ W x₀ / 2)) volume :=
        (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      have hmono := integral_mono hint_ind hint_Wf fun x ↦ by
        by_cases hx : x ∈ Icc (x₀ - δ) (x₀ + δ)
        · rw [indicator_of_mem hx, hf_one_on_δ x hx, one_pow, mul_one]; exact hW_lower x hx
        · rw [indicator_of_notMem hx]; exact mul_nonneg (hW_nn x) (sq_nonneg _)
      rw [integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hmono
      linarith
    have hint_f_pos : 0 < ∫ x : ℝ, W x * (f x) ^ 2 := (mul_pos hδ_pos hx₀).trans_le hint_ge
    have hu_val_ne : TauCeti.W1p.value u ≠ 0 := fun h0 ↦ by
      have hzero_ae :
          (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] 0 := by
        rw [h0]; exact Lp.coeFn_zero ℝ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))
      have hzero_vol : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume] 0 := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hzero_ae
      have hae0 : (f : ℝ → ℝ) =ᵐ[volume] 0 := hu_val.symm.trans hzero_vol
      have hzero_int : ∫ x : ℝ, W x * (f x) ^ 2 = 0 :=
        integral_eq_zero_of_ae (hae0.mono fun x hx ↦ by simp [hx])
      exact hint_f_pos.ne' hzero_int
    have hgrad_sq_le : ‖TauCeti.W1p.gradient u‖ ^ 2 ≤ 4 * K ^ 2 / R := by
      have hgrad_norm_sq : ‖TauCeti.W1p.gradient u‖ ^ 2 = ∫ x : ℝ, (deriv f x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcongr : (fun x : ℝ ↦ ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient u x⟫_ℝ) =ᵐ[
            volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun x : ℝ ↦ (deriv f x) ^ 2 :=
          (ae_restrict_of_ae hu_grad).mono fun x hx ↦ by
            dsimp only
            rw [real_inner_self_eq_norm_sq, hx, gradient_eq_deriv', Real.norm_eq_abs, sq_abs]
        rw [integral_congr_ae hcongr, Opens.coe_top, Measure.restrict_univ]
      rw [hgrad_norm_sq]
      have hderiv_f (x : ℝ) : deriv f x = R⁻¹ * deriv B ((x - x₀) / R) := by
        have hd1 : HasDerivAt (fun z : ℝ ↦ (z - x₀) / R) R⁻¹ x := by
          simpa [div_eq_inv_mul] using ((hasDerivAt_id x).sub_const x₀).div_const R
        exact ((B.contDiff.differentiable two_ne_zero _).hasDerivAt.comp x hd1).deriv.trans
          (mul_comm _ _)
      have hpt_le (x : ℝ) : (deriv f x) ^ 2 ≤
          (Icc (x₀ - 2 * R) (x₀ + 2 * R)).indicator (fun _ ↦ (K / R) ^ 2) x := by
        rw [hderiv_f x]
        by_cases hx : x ∈ Icc (x₀ - 2 * R) (x₀ + 2 * R)
        · rw [indicator_of_mem hx, mul_pow, ← sq_abs (deriv B _),
            show (K / R) ^ 2 = R⁻¹ ^ 2 * K ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hderiv_bdd _) 2) (sq_nonneg _)
        · rw [indicator_of_notMem hx, hB_dsupp _ (hout_R x hx), mul_zero, zero_pow two_ne_zero]
      have hint_df : Integrable (fun x : ℝ ↦ (deriv f x) ^ 2) volume :=
        ((hf_cd1.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_Icc (a := x₀ - 2 * R) (b := x₀ + 2 * R))
            fun x hx ↦ by
              simp [hderiv_f x, hB_dsupp _ (hout_R x hx)])
      have hint_ind : Integrable
          ((Icc (x₀ - 2 * R) (x₀ + 2 * R)).indicator (fun _ : ℝ ↦ (K / R) ^ 2)) volume :=
        (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      have hle_int := integral_mono hint_df hint_ind hpt_le
      rw [integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hle_int
      exact hle_int.trans_eq (by field_simp [hR_pos.ne']; ring)
    have hpot_eq : ∫ x : ℝ, (-(lam • W)) x * (TauCeti.W1p.value u x) ^ 2
        ∂(volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) = -lam * ∫ x : ℝ, W x * (f x) ^ 2 := by
      have hcongr : (fun x : ℝ ↦ (-(lam • W)) x * (TauCeti.W1p.value u x) ^ 2) =ᵐ[
          volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun x : ℝ ↦ (-lam) * (W x * (f x) ^ 2) :=
        (ae_restrict_of_ae hu_val).mono fun x hx ↦ by
          simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hx]; ring
      rw [integral_congr_ae hcongr, Opens.coe_top, Measure.restrict_univ, integral_const_mul]
    have hpot_le : -lam * ∫ x : ℝ, W x * (f x) ^ 2 ≤ -P_gain := by
      dsimp only [P_gain]
      nlinarith
    have hR_gt : 4 * K ^ 2 / R < P_gain := by
      rw [div_lt_iff₀ hR_pos]
      have hR_lo : 4 * K ^ 2 / P_gain + 1 ≤ R := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_left hR_lo hP_pos.le
      rw [mul_add, mul_div_cancel₀ _ hP_pos.ne', mul_one] at hmul
      linarith
    refine ⟨u, hu_val_ne, ?_⟩
    rw [euclideanSchrodingerEnergy_def, hpot_eq]
    linarith
  · set I_val : ℝ := ∫ x : ℝ, W x ^ (1 / 2 : ℝ)
    let C₁ : ℝ := max C 1
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let lam₀ : ℝ := (2 * C₁ * I_val)⁻¹ ^ 2
    have hlam₀_pos : 0 < lam₀ := by dsimp only [lam₀]; positivity
    have h1 := hC_all hlam₀_pos
    have hint_eq : ∫ x : ℝ, negPartPotential (-(lam₀ • W)) x ^ (1 / 2 : ℝ) =
        Real.sqrt lam₀ * I_val := by
      have hpt (x : ℝ) : negPartPotential (-(lam₀ • W)) x ^ (1 / 2 : ℝ) =
          Real.sqrt lam₀ * W x ^ (1 / 2 : ℝ) := by
        rw [negPartPotential_neg_smul_of_nonneg hW_nn hlam₀_pos.le x,
          Real.mul_rpow hlam₀_pos.le (hW_nn x), ← Real.sqrt_eq_rpow]
      simp_rw [hpt]
      exact integral_const_mul (Real.sqrt lam₀) _
    rw [hint_eq] at h1
    have hsqrt_lam₀ : Real.sqrt lam₀ = (2 * C₁ * I_val)⁻¹ :=
      Real.sqrt_sq (inv_nonneg.mpr (by positivity))
    have hle_half : C * (Real.sqrt lam₀ * I_val) ≤ 1 / 2 := by
      calc C * (Real.sqrt lam₀ * I_val)
          ≤ C₁ * ((2 * C₁ * I_val)⁻¹ * I_val) := by
            rw [hsqrt_lam₀]
            exact mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
        _ = 1 / 2 := by field_simp [hC₁_pos.ne', hI_pos.ne']
    linarith

private def figEightHadamardInt : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℤ :=
  Matrix.of fun r c ↦
    match r.1.1, r.2, c.1.1, c.2 with
    | 0, false, _, _ => 1
    | 0, true, 0, false => 1
    | 0, true, 0, true => 1
    | 0, true, _, false => -1
    | 0, true, _, true => -1
    | _, false, 0, false => 1
    | _, false, 0, true => -1
    | _, false, _, false => 1
    | _, false, _, true => -1
    | _, true, 0, false => 1
    | _, true, 0, true => -1
    | _, true, _, false => -1
    | _, true, _, true => 1

private def figEightScatInt : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℤ :=
  Matrix.of fun s₁ s₂ ↦ if s₁.1 = s₂.1 ∧ s₁.2 = !s₂.2 then -1 else 1

private lemma figEightHadamardInt_orth :
    figEightHadamardIntᵀ * figEightHadamardInt =
      Matrix.diagonal (fun _ : Fin 2 × Bool ↦ (4 : ℤ)) := by decide

private lemma figEightHadamardInt_scat :
    figEightHadamardIntᵀ * figEightScatInt * figEightHadamardInt =
      Matrix.diagonal (fun s : Fin 2 × Bool ↦ if s = (0, true) then (-8 : ℤ) else 8) := by decide

private lemma figEight_secular_det_algebra (w : ℂ) :
    ((1 : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℂ) -
        (w * (2 : ℂ)⁻¹) • figEightScatInt.map Int.cast).det =
      (1 - w) ^ 3 * (1 + w) := by
  let φ : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℤ →+* Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℂ :=
    (Int.castRingHom ℂ).mapMatrix
  have hcoe : (⇑(Int.castRingHom ℂ) : ℤ → ℂ) = Int.cast := rfl
  let H_C : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℂ := figEightHadamardInt.map Int.cast
  let S_C : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℂ := figEightScatInt.map Int.cast
  have hHH : H_Cᵀ * H_C = Matrix.diagonal (fun _ : Fin 2 × Bool ↦ (4 : ℂ)) := by
    have h := congrArg φ figEightHadamardInt_orth
    rw [map_mul] at h
    have hdiag : φ (Matrix.diagonal fun _ : Fin 2 × Bool ↦ (4 : ℤ)) =
        Matrix.diagonal (fun _ : Fin 2 × Bool ↦ (4 : ℂ)) := by
      ext i j; simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
      split_ifs <;> norm_num
    rw [hdiag] at h
    simpa only [φ, H_C, RingHom.mapMatrix_apply, Matrix.transpose_map, hcoe] using h
  have hHS : H_Cᵀ * S_C * H_C =
      Matrix.diagonal (fun s : Fin 2 × Bool ↦ if s = (0, true) then (-8 : ℂ) else 8) := by
    have h := congrArg φ figEightHadamardInt_scat
    rw [map_mul, map_mul] at h
    have hdiag : φ (Matrix.diagonal fun s : Fin 2 × Bool ↦
          if s = (0, true) then (-8 : ℤ) else 8) =
        Matrix.diagonal (fun s : Fin 2 × Bool ↦ if s = (0, true) then (-8 : ℂ) else 8) := by
      ext i j; simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
      split_ifs <;> norm_num
    rw [hdiag] at h
    simpa only [φ, H_C, S_C, RingHom.mapMatrix_apply, Matrix.transpose_map, hcoe] using h
  have hdetHH : H_Cᵀ.det * H_C.det = 256 := by
    rw [← Matrix.det_mul, hHH, Matrix.det_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two,
      Fintype.prod_bool]
    norm_num
  have hconj : H_Cᵀ * (1 - (w * (2 : ℂ)⁻¹) • S_C) * H_C =
      Matrix.diagonal (fun s : Fin 2 × Bool ↦
        if s = (0, true) then 4 * (1 + w) else 4 * (1 - w)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hHH, hHS]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hdet_lhs : (H_Cᵀ * (1 - (w * (2 : ℂ)⁻¹) • S_C) * H_C).det =
      256 * (1 - (w * (2 : ℂ)⁻¹) • S_C).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    linear_combination (1 - (w * (2 : ℂ)⁻¹) • S_C).det * hdetHH
  have hdet_rhs : (H_Cᵀ * (1 - (w * (2 : ℂ)⁻¹) • S_C) * H_C).det =
      256 * ((1 - w) ^ 3 * (1 + w)) := by
    rw [hconj, Matrix.det_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two]
    simp only [Fintype.prod_bool, Prod.mk.injEq, Fin.isValue, Bool.false_eq_true, and_false,
      and_true, one_ne_zero, false_and, ↓reduceIte]
    ring
  exact mul_left_cancel₀ (by norm_num : (256 : ℂ) ≠ 0) (hdet_lhs.symm.trans hdet_rhs)

private def figEightSecularModel (ℓ : ℝ) (z : ℂ) : ℂ :=
  (1 - Complex.exp (Complex.I * z * (ℓ : ℂ))) ^ 3 *
    (1 + Complex.exp (Complex.I * z * (ℓ : ℂ)))

private lemma figEightSecularModel_orders (ℓ : ℝ) (hℓ : 0 < ℓ) (m : ℕ) :
    (figEightSecularModel ℓ ((2 * Real.pi * ((m + 1 : ℕ) : ℝ) / ℓ : ℝ) : ℂ) = 0 ∧
      analyticOrderNatAt (figEightSecularModel ℓ)
        ((2 * Real.pi * ((m + 1 : ℕ) : ℝ) / ℓ : ℝ) : ℂ) = 3) ∧
    (figEightSecularModel ℓ (((2 * (m : ℝ) + 1) * Real.pi / ℓ : ℝ) : ℂ) = 0 ∧
      analyticOrderNatAt (figEightSecularModel ℓ)
        (((2 * (m : ℝ) + 1) * Real.pi / ℓ : ℝ) : ℂ) = 1) := by
  have hℓ_c_ne : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
  let f₁ : ℂ → ℂ := fun z ↦ 1 - Complex.exp (Complex.I * z * (ℓ : ℂ))
  let f₂ : ℂ → ℂ := fun z ↦ 1 + Complex.exp (Complex.I * z * (ℓ : ℂ))
  have hf₁_an (z₀ : ℂ) : AnalyticAt ℂ f₁ z₀ := by fun_prop
  have hf₂_an (z₀ : ℂ) : AnalyticAt ℂ f₂ z₀ := by fun_prop
  have hmod_eq : figEightSecularModel ℓ = f₁ ^ 3 * f₂ := rfl
  have hexp_deriv (z₀ : ℂ) :
      HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * z * (ℓ : ℂ)))
        (Complex.I * (ℓ : ℂ) * Complex.exp (Complex.I * z₀ * (ℓ : ℂ))) z₀ := by
    have hlin : HasDerivAt (fun z : ℂ ↦ Complex.I * z * (ℓ : ℂ)) (Complex.I * (ℓ : ℂ)) z₀ := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id z₀).const_mul Complex.I).mul_const (ℓ : ℂ)
    simpa only [mul_comm (Complex.exp _)] using hlin.cexp
  refine ⟨?_, ?_⟩
  · set z₀ : ℂ := ((2 * Real.pi * ((m + 1 : ℕ) : ℝ) / ℓ : ℝ) : ℂ)
    have hexp_z₀ : Complex.exp (Complex.I * z₀ * (ℓ : ℂ)) = 1 := by
      have harg : Complex.I * z₀ * (ℓ : ℂ) = ((m + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [z₀]; push_cast; field_simp [hℓ_c_ne]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    have hf₁_ord : analyticOrderAt f₁ z₀ = 1 := by
      refine (hf₁_an z₀).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (by simp [f₁, hexp_z₀]) ?_
      have hd : HasDerivAt f₁ (-(Complex.I * (ℓ : ℂ) * 1)) z₀ := by
        simpa only [hexp_z₀] using (hexp_deriv z₀).const_sub 1
      rw [hd.deriv, mul_one]
      exact neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hℓ_c_ne)
    have hf₂_ord : analyticOrderAt f₂ z₀ = 0 :=
      ((hf₂_an z₀).analyticOrderAt_eq_zero).mpr (by norm_num [f₂, hexp_z₀])
    refine ⟨by simp [figEightSecularModel, hexp_z₀], ?_⟩
    rw [analyticOrderNatAt, hmod_eq, analyticOrderAt_mul ((hf₁_an z₀).pow 3) (hf₂_an z₀),
      analyticOrderAt_pow (hf₁_an z₀) 3, hf₁_ord, hf₂_ord, nsmul_one, add_zero]
    simp
  · set z₀ : ℂ := (((2 * (m : ℝ) + 1) * Real.pi / ℓ : ℝ) : ℂ)
    have hexp_z₀ : Complex.exp (Complex.I * z₀ * (ℓ : ℂ)) = -1 := by
      have harg : Complex.I * z₀ * (ℓ : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
        dsimp only [z₀]; push_cast; field_simp [hℓ_c_ne]
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
    have hf₁_ord : analyticOrderAt f₁ z₀ = 0 :=
      ((hf₁_an z₀).analyticOrderAt_eq_zero).mpr (by norm_num [f₁, hexp_z₀])
    have hf₂_ord : analyticOrderAt f₂ z₀ = 1 := by
      refine (hf₂_an z₀).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (by norm_num [f₂, hexp_z₀]) ?_
      have hd : HasDerivAt f₂ (Complex.I * (ℓ : ℂ) * (-1)) z₀ := by
        simpa only [hexp_z₀] using (hexp_deriv z₀).const_add 1
      rw [hd.deriv, mul_neg_one]
      exact neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hℓ_c_ne)
    refine ⟨by rw [figEightSecularModel, hexp_z₀]; ring, ?_⟩
    rw [analyticOrderNatAt, hmod_eq, analyticOrderAt_mul ((hf₁_an z₀).pow 3) (hf₂_an z₀),
      analyticOrderAt_pow (hf₁_an z₀) 3, hf₁_ord, hf₂_ord, smul_zero, zero_add]
    simp

/-- **Exact Figure-Eight Quantum Graph Secular Determinant and Multiplicity `3` Spectrum**:
on the symmetric 2-loop figure-eight metric graph
`G := MetricGraph.bouquetGraph 2 (fun _ ↦ ℓ) (fun _ ↦ hℓ)` (`0 < ℓ`):
1. `G.totalLen = 2 * ℓ`, `G.kirchhoffEigval 0 = 0`, and `0 < G.kirchhoffEigval 1`.
2. For every `z : ℂ`, the `4 × 4` bond-scattering secular determinant factors in closed form as
   `G.secularDet z = (1 - Complex.exp (Complex.I * z * ℓ)) ^ 3 *
     (1 + Complex.exp (Complex.I * z * ℓ))`.
3. For every `m : ℕ`, at wavenumber `k_m := 2 * Real.pi * (m + 1) / ℓ`, `k_m` is a Kirchhoff
   eigenfrequency of `G` with exact geometric multiplicity
   `Module.finrank ℝ (G.kirchhoffEigenspace (k_m ^ 2)) = 3`.
4. For every `m : ℕ`, at wavenumber `q_m := (2 * m + 1) * Real.pi / ℓ`, `q_m` is a simple
   Kirchhoff eigenfrequency of `G` with exact geometric multiplicity
   `Module.finrank ℝ (G.kirchhoffEigenspace (q_m ^ 2)) = 1`. -/
theorem figure_eight_bouquetGraph_secular_spectrum (ℓ : ℝ) (hℓ : 0 < ℓ) :
    let G := MetricGraph.bouquetGraph 2 (fun _ ↦ ℓ) (fun _ ↦ hℓ)
    G.totalLen = 2 * ℓ ∧
      G.kirchhoffEigval 0 = 0 ∧
      0 < G.kirchhoffEigval 1 ∧
      (∀ z : ℂ, G.secularDet z =
        (1 - Complex.exp (Complex.I * z * (ℓ : ℂ))) ^ 3 *
          (1 + Complex.exp (Complex.I * z * (ℓ : ℂ)))) ∧
      (∀ m : ℕ,
        let k_m : ℝ := 2 * Real.pi * ((m + 1 : ℕ) : ℝ) / ℓ
        (∃ n : ℕ, G.kirchhoffEigenfreq (n + 1) = k_m) ∧
          Module.finrank ℝ (G.kirchhoffEigenspace (k_m ^ 2)) = 3) ∧
      (∀ m : ℕ,
        let q_m : ℝ := (2 * (m : ℝ) + 1) * Real.pi / ℓ
        (∃ n : ℕ, G.kirchhoffEigenfreq (n + 1) = q_m) ∧
          Module.finrank ℝ (G.kirchhoffEigenspace (q_m ^ 2)) = 1) := by
  intro G
  have hG : G.IsConnected := MetricGraph.isConnected_bouquetGraph 2 (fun _ ↦ ℓ) (fun _ ↦ hℓ)
  have htot : G.totalLen = 2 * ℓ := by
    rw [MetricGraph.totalLen_def, Fin.sum_univ_two]; simp [G]; ring
  have hdeg : G.vertexDegree () = 4 := by
    rw [MetricGraph.vertexDegree_eq_card_filter_add]; simp [G]
  have hsc (s₁ s₂ : Fin 2 × Bool) :
      G.scatteringMatrix s₁ s₂ = (2 : ℂ)⁻¹ * (figEightScatInt.map Int.cast) s₁ s₂ := by
    have htgt : G.stepTgt s₁ = G.stepSrc s₂ := Subsingleton.elim _ _
    rw [G.scatteringMatrix_eq_of_stepTgt_eq htgt]
    have hsrc : G.stepSrc s₂ = () := rfl
    by_cases htb : s₁.1 = s₂.1 ∧ s₁.2 = !s₂.2
    · rw [G.stepScattering_eq_of_turnback htb, hsrc, hdeg]
      simp only [figEightScatInt, Matrix.map_apply, Matrix.of_apply, htb]
      push_cast; norm_num
    · rw [G.stepScattering_eq_of_not_turnback htb, hsrc, hdeg]
      simp only [figEightScatInt, Matrix.map_apply, Matrix.of_apply, htb, ↓reduceIte]
      push_cast; norm_num
  have hdet_sec : G.secularDet = figEightSecularModel ℓ := by
    funext z
    let w : ℂ := Complex.exp (Complex.I * z * (ℓ : ℂ))
    have hstep_eq : G.stepOp z = (w * (2 : ℂ)⁻¹) • figEightScatInt.map Int.cast := by
      ext s₁ s₂
      rw [G.stepOp_def, Matrix.mul_apply, Finset.sum_eq_single s₁
        (fun k _ hk ↦ by rw [G.expProp_apply]; simp [hk.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hlen : G.edgeLen s₁.1 = ℓ := rfl
      simp only [G.expProp_apply, ↓reduceIte, hlen, hsc, Matrix.smul_apply, smul_eq_mul, w,
        mul_assoc]
    rw [G.secularDet_def, hstep_eq, figEight_secular_det_algebra w, figEightSecularModel]
  refine ⟨htot, G.kirchhoffEigval_zero, G.kirchhoffEigval_one_pos hG, congrFun hdet_sec,
    fun m ↦ ?_, fun m ↦ ?_⟩
  · intro k_m
    have hk_pos : 0 < k_m := by dsimp only [k_m]; positivity
    obtain ⟨⟨hz, hord3⟩, -⟩ := figEightSecularModel_orders ℓ hℓ m
    have hsec_z : G.secularDet (k_m : ℂ) = 0 := by rw [hdet_sec]; exact hz
    have hfin_eq : Module.finrank ℝ (G.kirchhoffEigenspace (k_m ^ 2)) = 3 := by
      rw [← G.analyticOrderNatAt_secularDet_ne_zero hG hk_pos.ne', hdet_sec]
      exact hord3
    exact ⟨(G.secularDet_real_eq_zero_iff_exists_eigenfreq hG hk_pos).mp hsec_z, hfin_eq⟩
  · intro q_m
    have hq_pos : 0 < q_m := by dsimp only [q_m]; positivity
    obtain ⟨-, ⟨hz, hord1⟩⟩ := figEightSecularModel_orders ℓ hℓ m
    have hsec_z : G.secularDet (q_m : ℂ) = 0 := by rw [hdet_sec]; exact hz
    have hfin_eq : Module.finrank ℝ (G.kirchhoffEigenspace (q_m ^ 2)) = 1 := by
      rw [← G.analyticOrderNatAt_secularDet_ne_zero hG hq_pos.ne', hdet_sec]
      exact hord1
    exact ⟨(G.secularDet_real_eq_zero_iff_exists_eigenfreq hG hq_pos).mp hsec_z, hfin_eq⟩

end WeakCouplingAndFigureEight

end PaperLib.Analysis.Spectral
