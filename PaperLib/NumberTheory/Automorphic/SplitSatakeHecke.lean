module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split-Place Satake Hecke Eigenvalues, Conductor Match, and Weil Purity on $\mathrm{GL}_3$
Concrete local algebra and archimedean purity theory for polarized conjugate-self-dual
automorphic representations of $\mathrm{GL}_3$ at split and ramified non-archimedean places:
* **Satake parameters, Hecke polynomials, and reciprocity**: via `SplitSatakeConfiguration`,
  `satakeElemSym1`, `satakeElemSym2`, `satakeElemSym3`, `sphericalHeckeEigen1`, `satakeCubicPoly`,
  `satakeEulerPoly`, `conjugateDualSatake`, and `splitPolarizedDual`, we prove $S_3$ invariance
  (`satakeCubicPoly_perm`, `satakeEulerPoly_perm`), Vieta formulas (`satakeCubicPoly_vieta`,
  `satakeEulerPoly_vieta`), Newton--Girard recurrences (`satakeNewtonSum_three`), and reciprocity
  (`satakeElemSym1_splitPolarizedDual`, `sphericalHeckeEigen1_splitPolarizedDual`).
* **Unramified conductor equivalence**: via `InertiaMonodromyPair`, `inertiaFixedSubspace`,
  `artinSwanConductor`, and `IsUnramifiedOutside`, we prove `artinSwanConductor_eq_zero_iff`,
  parahoric evaluations (`artinSwanConductor_subregular`, `artinSwanConductor_steinberg`,
  `artinSwanConductor_swap01_zero`, `artinSwanConductor_cyclic_zero`), and bad-set control
  `isUnramifiedOutside_iff`.
* **Monodromy-graded Weil purity, Ramanujan bounds, and sharpness**: via `IsPureWeilQNumber` and
  `IsPureSplitSatakeTriple`, we prove `isPureWeilQNumber_iff_conjugateDual`,
  `isPureSplitSatakeTriple_iff_self_dual`, `ramanujan_normSq_trace_le`,
  `ramanujan_normSq_trace_eq_iff`, `weilDeligne_jordan_eigen_purity`, $q_w = 5, 13$ realizations,
  and five `sharp_*` theorems (`sharp_unipotent_monodromy_nonzero_conductor`,
  `sharp_nontrivial_inertia_nonzero_conductor`, `sharp_arthur_violates_ramanujan_and_purity`,
  `sharp_wrong_monodromy_shift_breaks_graded_purity`,
  `sharp_ramanujan_strict_distinct_gaussian_roots`).
-/
@[expose] public section
namespace NumberTheory.Automorphic.SplitSatakeHecke
/-! ### 1. Split-Place Satake Parameters, Hecke Polynomials, and Polarized Reciprocity -/
/-- Configuration of a split-place $\mathrm{GL}_3$ Satake triple over a commutative ring $K$. -/
structure SplitSatakeConfiguration (K : Type*) [CommRing K] where
  /-- Residue field cardinality $q_w$ at the split place $w$. -/
  residueCard : ℕ
  /-- Integer polarization weight $w_0$ of the conjugate-self-dual representation. -/
  weightShift : ℤ
  /-- Invertible Satake parameter triple $\alpha : \mathrm{Fin}\,3 \to K^\times$. -/
  satake : Fin 3 → Kˣ
/-- First elementary symmetric Satake invariant $e_1(\alpha) = \alpha_0 + \alpha_1 + \alpha_2$. -/
def satakeElemSym1 {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) : K :=
  (α 0 : K) + (α 1 : K) + (α 2 : K)
/-- Second elementary symmetric Satake invariant $\alpha_0 \alpha_1 + \alpha_0 \alpha_2 +
\alpha_1 \alpha_2$. -/
def satakeElemSym2 {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) : K :=
  (α 0 : K) * (α 1 : K) + (α 0 : K) * (α 2 : K) + (α 1 : K) * (α 2 : K)
/-- Third elementary symmetric Satake invariant $e_3(\alpha) = \alpha_0 \alpha_1 \alpha_2$
valued in $K^\times$. -/
def satakeElemSym3 {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) : Kˣ := α 0 * α 1 * α 2
/-- First normalized spherical Hecke eigenvalue $T_w^{(1)}(\alpha) = q_w e_1(\alpha)$. -/
def sphericalHeckeEigen1 {K : Type*} [CommRing K] (q_w : ℕ) (α : Fin 3 → Kˣ) : K :=
  (q_w : K) * satakeElemSym1 α
/-- Second normalized spherical Hecke eigenvalue $T_w^{(2)}(\alpha) = q_w e_2(\alpha)$. -/
def sphericalHeckeEigen2 {K : Type*} [CommRing K] (q_w : ℕ) (α : Fin 3 → Kˣ) : K :=
  (q_w : K) * satakeElemSym2 α
/-- Central spherical Hecke eigenvalue $T_w^{(3)}(\alpha) = e_3(\alpha) \in K^\times$. -/
def sphericalHeckeEigen3 {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) : Kˣ := satakeElemSym3 α
/-- Normalized spherical Hecke trace extracted from a `SplitSatakeConfiguration`. -/
def configHeckeTrace {K : Type*} [CommRing K] (C : SplitSatakeConfiguration K) : K :=
  sphericalHeckeEigen1 C.residueCard C.satake
/-- Degree-$k$ Newton power sum $p_k(\alpha) = \alpha_0^k + \alpha_1^k + \alpha_2^k \in K$. -/
def satakeNewtonSum {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) (k : ℕ) : K :=
  (α 0 : K) ^ k + (α 1 : K) ^ k + (α 2 : K) ^ k
/-- Monic Satake cubic polynomial $(X - \alpha_0)(X - \alpha_1)(X - \alpha_2) \in K[X]$. -/
noncomputable def satakeCubicPoly {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) : Polynomial K :=
  (Polynomial.X - Polynomial.C (α 0 : K)) *
    (Polynomial.X - Polynomial.C (α 1 : K)) * (Polynomial.X - Polynomial.C (α 2 : K))
/-- Inverse local Euler polynomial $(1 - \alpha_0 T)(1 - \alpha_1 T)(1 - \alpha_2 T) \in K[T]$. -/
noncomputable def satakeEulerPoly {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) : Polynomial K :=
  (1 - Polynomial.C (α 0 : K) * Polynomial.X) *
    (1 - Polynomial.C (α 1 : K) * Polynomial.X) * (1 - Polynomial.C (α 2 : K) * Polynomial.X)
/-- Polarized conjugate-dual Satake triple $q_{\mathrm{unit}}^{w_0} (\tau(\alpha_i))^{-1}$. -/
def conjugateDualSatake {K : Type*} [CommRing K] (qUnit : Kˣ) (w₀ : ℤ) (τ : K →+* K)
    (α : Fin 3 → Kˣ) : Fin 3 → Kˣ :=
  fun i ↦ qUnit ^ w₀ * (Units.map τ.toMonoidHom (α i))⁻¹
/-- Polarized $\tau$-conjugate reciprocity predicate between two split Satake triples. -/
def IsPolarizedReciprocalPair {K : Type*} [CommRing K] (qUnit : Kˣ) (w₀ : ℤ) (τ : K →+* K)
    (α β : Fin 3 → Kˣ) : Prop :=
  ∀ i : Fin 3, β i = conjugateDualSatake qUnit w₀ τ α i
/-- Residue cardinality $q_w \ge 2$ promoted to $K^\times$ over a characteristic-zero field $K$. -/
noncomputable def residueCardUnit {K : Type*} [Field K] [CharZero K] (q_w : ℕ)
    (hq : 2 ≤ q_w) : Kˣ :=
  Units.mk0 (q_w : K)
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)))
/-- Split-place polarized dual $\alpha^{\vee, \tau}_i = q_w^{w_0} \tau(\alpha_i)^{-1}$ over $K$. -/
noncomputable def splitPolarizedDual {K : Type*} [Field K] [CharZero K] (q_w : ℕ)
    (hq : 2 ≤ q_w) (w₀ : ℤ) (τ : K →+* K) (α : Fin 3 → Kˣ) : Fin 3 → Kˣ :=
  conjugateDualSatake (residueCardUnit q_w hq) w₀ τ α
/-- Finite-sum representation of `satakeElemSym1` over `Fin 3`. -/
@[scoped simp] theorem satakeElemSym1_eq_sum {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    satakeElemSym1 α = ∑ i : Fin 3, (α i : K) := by
  rw [Fin.sum_univ_three]
  rfl
/-- Coercion of `satakeElemSym3` to the ambient ring $K$ as a three-fold product. -/
@[scoped simp] theorem satakeElemSym3_val {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    (satakeElemSym3 α : K) = (α 0 : K) * (α 1 : K) * (α 2 : K) := by
  simp only [satakeElemSym3, Units.val_mul]
/-- Finite-product representation of `satakeElemSym3` over `Fin 3`. -/
theorem satakeElemSym3_eq_prod {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    satakeElemSym3 α = ∏ i : Fin 3, α i := by
  rw [Fin.prod_univ_three]
  rfl
/-- Unit-inverse factorization $e_2(\alpha) = e_3(\alpha)(\alpha_0^{-1} + \alpha_1^{-1} +
\alpha_2^{-1})$ over any commutative ring $K$. -/
theorem satakeElemSym2_eq_elemSym3_mul_invSum {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    satakeElemSym2 α = (satakeElemSym3 α : K) * ∑ i : Fin 3, (((α i)⁻¹ : Kˣ) : K) := by
  rw [Fin.sum_univ_three, satakeElemSym3_val, satakeElemSym2]
  have h0 : (α 0 : K) * (((α 0)⁻¹ : Kˣ) : K) = 1 := Units.mul_inv (α 0)
  have h1 : (α 1 : K) * (((α 1)⁻¹ : Kˣ) : K) = 1 := Units.mul_inv (α 1)
  have h2 : (α 2 : K) * (((α 2)⁻¹ : Kˣ) : K) = 1 := Units.mul_inv (α 2)
  calc
    (α 0 : K) * (α 1 : K) + (α 0 : K) * (α 2 : K) + (α 1 : K) * (α 2 : K)
        = (α 1 : K) * (α 2 : K) * ((α 0 : K) * (((α 0)⁻¹ : Kˣ) : K)) +
            (α 0 : K) * (α 2 : K) * ((α 1 : K) * (((α 1)⁻¹ : Kˣ) : K)) +
            (α 0 : K) * (α 1 : K) * ((α 2 : K) * (((α 2)⁻¹ : Kˣ) : K)) := by
          rw [h0, h1, h2]
          ring
    _ = ((α 0 : K) * (α 1 : K) * (α 2 : K)) *
          ((((α 0)⁻¹ : Kˣ) : K) + (((α 1)⁻¹ : Kˣ) : K) + (((α 2)⁻¹ : Kˣ) : K)) := by ring
/-- Weyl $S_3$ permutation invariance of $e_1(\alpha)$. -/
theorem satakeElemSym1_perm {K : Type*} [CommRing K] (α : Fin 3 → Kˣ)
    (σ : Equiv.Perm (Fin 3)) : satakeElemSym1 (α ∘ σ) = satakeElemSym1 α := by
  rw [satakeElemSym1_eq_sum, satakeElemSym1_eq_sum]
  exact Equiv.sum_comp σ (fun i ↦ (α i : K))
/-- Weyl $S_3$ permutation invariance of $e_3(\alpha)$. -/
theorem satakeElemSym3_perm {K : Type*} [CommRing K] (α : Fin 3 → Kˣ)
    (σ : Equiv.Perm (Fin 3)) : satakeElemSym3 (α ∘ σ) = satakeElemSym3 α := by
  rw [satakeElemSym3_eq_prod, satakeElemSym3_eq_prod]
  exact Equiv.Perm.prod_comp σ Finset.univ α (fun _ _ ↦ Finset.mem_univ _)
/-- Weyl $S_3$ permutation invariance of $e_2(\alpha)$. -/
theorem satakeElemSym2_perm {K : Type*} [CommRing K] (α : Fin 3 → Kˣ)
    (σ : Equiv.Perm (Fin 3)) : satakeElemSym2 (α ∘ σ) = satakeElemSym2 α := by
  rw [satakeElemSym2_eq_elemSym3_mul_invSum, satakeElemSym2_eq_elemSym3_mul_invSum,
    satakeElemSym3_perm]
  congr 1
  exact Equiv.sum_comp σ (fun i ↦ (((α i)⁻¹ : Kˣ) : K))
/-- Weyl $S_3$ permutation invariance of the normalized spherical Hecke eigenvalues. -/
theorem sphericalHeckeEigen_perm {K : Type*} [CommRing K] (q_w : ℕ) (α : Fin 3 → Kˣ)
    (σ : Equiv.Perm (Fin 3)) : sphericalHeckeEigen1 q_w (α ∘ σ) = sphericalHeckeEigen1 q_w α ∧
      sphericalHeckeEigen2 q_w (α ∘ σ) = sphericalHeckeEigen2 q_w α ∧
      sphericalHeckeEigen3 (α ∘ σ) = sphericalHeckeEigen3 α := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sphericalHeckeEigen1, satakeElemSym1_perm]
  · simp only [sphericalHeckeEigen2, satakeElemSym2_perm]
  · simp only [sphericalHeckeEigen3, satakeElemSym3_perm]
/-- Weyl $S_3$ permutation invariance of the Newton power sums $p_k(\alpha)$ for all $k$. -/
theorem satakeNewtonSum_perm {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) (k : ℕ)
    (σ : Equiv.Perm (Fin 3)) : satakeNewtonSum (α ∘ σ) k = satakeNewtonSum α k := by
  have hsum : ∀ β : Fin 3 → Kˣ, satakeNewtonSum β k = ∑ i : Fin 3, (β i : K) ^ k := fun β ↦ by
    rw [Fin.sum_univ_three]
    rfl
  rw [hsum, hsum]
  exact Equiv.sum_comp σ (fun i ↦ (α i : K) ^ k)
/-- Degree-$0$ and degree-$1$ Newton power sums of a split Satake triple. -/
theorem satakeNewtonSum_zero_and_one {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    satakeNewtonSum α 0 = 3 ∧ satakeNewtonSum α 1 = satakeElemSym1 α := by
  refine ⟨?_, by simp only [satakeNewtonSum, satakeElemSym1, pow_one]⟩
  simp only [satakeNewtonSum, pow_zero]
  ring
/-- Quadratic Newton--Girard identity $p_2(\alpha) = e_1(\alpha)^2 - 2 e_2(\alpha)$. -/
theorem satakeNewtonSum_two {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    satakeNewtonSum α 2 = satakeElemSym1 α ^ 2 - 2 * satakeElemSym2 α := by
  simp only [satakeNewtonSum, satakeElemSym1, satakeElemSym2]
  ring
/-- Cubic Newton--Girard recurrence $p_3 = e_1 p_2 - e_2 e_1 + 3 e_3$. -/
theorem satakeNewtonSum_three {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    satakeNewtonSum α 3 = satakeElemSym1 α * satakeNewtonSum α 2 -
      satakeElemSym2 α * satakeElemSym1 α + 3 * (satakeElemSym3 α : K) := by
  simp only [satakeNewtonSum, satakeElemSym1, satakeElemSym2, satakeElemSym3_val]
  ring
/-- Vieta expansion $P_{\mathrm{Sat}}(\alpha)(X) = X^3 - e_1 X^2 + e_2 X - e_3$. -/
theorem satakeCubicPoly_vieta {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    satakeCubicPoly α = Polynomial.X ^ 3 - Polynomial.C (satakeElemSym1 α) * Polynomial.X ^ 2 +
      Polynomial.C (satakeElemSym2 α) * Polynomial.X - Polynomial.C (satakeElemSym3 α : K) := by
  simp only [satakeCubicPoly, satakeElemSym1, satakeElemSym2, satakeElemSym3_val, map_add, map_mul]
  ring
/-- Full $S_3$ Weyl invariance of the Satake cubic polynomial $P_{\mathrm{Sat}}(\alpha)$. -/
theorem satakeCubicPoly_perm {K : Type*} [CommRing K] (α : Fin 3 → Kˣ)
    (σ : Equiv.Perm (Fin 3)) : satakeCubicPoly (α ∘ σ) = satakeCubicPoly α := by
  rw [satakeCubicPoly_vieta, satakeCubicPoly_vieta, satakeElemSym1_perm,
    satakeElemSym2_perm, satakeElemSym3_perm]
/-- Vanishing of $P_{\mathrm{Sat}}(\alpha)$ at each Satake parameter $\alpha_i$. -/
@[scoped simp] theorem satakeCubicPoly_eval_root {K : Type*} [CommRing K]
    (α : Fin 3 → Kˣ) (i : Fin 3) : (satakeCubicPoly α).eval (α i : K) = 0 := by
  fin_cases i
  · simp [satakeCubicPoly]
  · simp [satakeCubicPoly]
  · simp [satakeCubicPoly]
/-- General evaluation formula for $P_{\mathrm{Sat}}(\alpha)$ at $x \in K$. -/
theorem satakeCubicPoly_eval {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) (x : K) :
    (satakeCubicPoly α).eval x =
      x ^ 3 - satakeElemSym1 α * x ^ 2 + satakeElemSym2 α * x - (satakeElemSym3 α : K) := by
  rw [satakeCubicPoly_vieta]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
/-- Vieta expansion $L_w(\alpha, T) = 1 - e_1(\alpha) T + e_2(\alpha) T^2 - e_3(\alpha) T^3$. -/
theorem satakeEulerPoly_vieta {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    satakeEulerPoly α = 1 - Polynomial.C (satakeElemSym1 α) * Polynomial.X +
      Polynomial.C (satakeElemSym2 α) * Polynomial.X ^ 2 -
      Polynomial.C (satakeElemSym3 α : K) * Polynomial.X ^ 3 := by
  simp only [satakeEulerPoly, satakeElemSym1, satakeElemSym2, satakeElemSym3_val, map_add, map_mul]
  ring
/-- Full $S_3$ Weyl invariance of the local Euler denominator $L_w(\alpha, T)$. -/
theorem satakeEulerPoly_perm {K : Type*} [CommRing K] (α : Fin 3 → Kˣ)
    (σ : Equiv.Perm (Fin 3)) : satakeEulerPoly (α ∘ σ) = satakeEulerPoly α := by
  rw [satakeEulerPoly_vieta, satakeEulerPoly_vieta, satakeElemSym1_perm,
    satakeElemSym2_perm, satakeElemSym3_perm]
/-- Vanishing of $L_w(\alpha, T)$ at each inverse Satake root $\alpha_i^{-1} \in K^\times$. -/
@[scoped simp] theorem satakeEulerPoly_eval_inv_root {K : Type*} [CommRing K]
    (α : Fin 3 → Kˣ) (i : Fin 3) : (satakeEulerPoly α).eval (((α i)⁻¹ : Kˣ) : K) = 0 := by
  fin_cases i
  · simp [satakeEulerPoly]
  · simp [satakeEulerPoly]
  · simp [satakeEulerPoly]
/-- Reciprocal polynomial duality $t^3 L_w(\alpha, t^{-1}) = P_{\mathrm{Sat}}(\alpha)(t)$. -/
theorem satakeEulerPoly_mul_cube_eq_cubic {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) (t : Kˣ) :
    (t : K) ^ 3 * (satakeEulerPoly α).eval (((t⁻¹ : Kˣ) : K)) =
      (satakeCubicPoly α).eval (t : K) := by
  rw [satakeEulerPoly_vieta, satakeCubicPoly_eval]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have ht : (t : K) * ((t⁻¹ : Kˣ) : K) = 1 := Units.mul_inv t
  calc
    (t : K) ^ 3 * (1 - satakeElemSym1 α * ((t⁻¹ : Kˣ) : K) +
        satakeElemSym2 α * ((t⁻¹ : Kˣ) : K) ^ 2 -
        (satakeElemSym3 α : K) * ((t⁻¹ : Kˣ) : K) ^ 3)
        = (t : K) ^ 3 - satakeElemSym1 α * (t : K) ^ 2 * ((t : K) * ((t⁻¹ : Kˣ) : K)) +
            satakeElemSym2 α * (t : K) * ((t : K) * ((t⁻¹ : Kˣ) : K)) ^ 2 -
            (satakeElemSym3 α : K) * ((t : K) * ((t⁻¹ : Kˣ) : K)) ^ 3 := by ring
    _ = (t : K) ^ 3 - satakeElemSym1 α * (t : K) ^ 2 +
          satakeElemSym2 α * (t : K) - (satakeElemSym3 α : K) := by
          rw [ht]
          ring
/-- Coordinate coercion formula for `conjugateDualSatake`. -/
@[scoped simp] theorem conjugateDualSatake_val {K : Type*} [CommRing K] (qUnit : Kˣ) (w₀ : ℤ)
    (τ : K →+* K) (α : Fin 3 → Kˣ) (i : Fin 3) : (conjugateDualSatake qUnit w₀ τ α i : K) =
      ((qUnit ^ w₀ : Kˣ) : K) * (((Units.map τ.toMonoidHom (α i))⁻¹ : Kˣ) : K) := by
  simp only [conjugateDualSatake, Units.val_mul]
/-- Involutivity of `conjugateDualSatake` under an involution $\tau$ fixing $q_{\mathrm{unit}}$. -/
theorem conjugateDualSatake_involutive {K : Type*} [CommRing K] (qUnit : Kˣ) (w₀ : ℤ)
    (τ : K →+* K) (hτ : ∀ x : K, τ (τ x) = x)
    (hq : Units.map τ.toMonoidHom qUnit = qUnit) (α : Fin 3 → Kˣ) :
    conjugateDualSatake qUnit w₀ τ (conjugateDualSatake qUnit w₀ τ α) = α := by
  funext i
  simp only [conjugateDualSatake, map_mul, map_zpow, map_inv, hq, mul_inv_rev, inv_inv]
  have hα : Units.map τ.toMonoidHom (Units.map τ.toMonoidHom (α i)) = α i :=
    Units.ext (hτ (α i : K))
  rw [hα, mul_comm (α i), mul_inv_cancel_left]
/-- Polarized reciprocity $e_1(\alpha^{\vee,\tau}) = q_{\mathrm{unit}}^{w_0} \tau(e_2(\alpha))
\tau(e_3(\alpha))^{-1}$. -/
theorem satakeElemSym1_conjugateDualSatake {K : Type*} [CommRing K] (qUnit : Kˣ) (w₀ : ℤ)
    (τ : K →+* K) (α : Fin 3 → Kˣ) : satakeElemSym1 (conjugateDualSatake qUnit w₀ τ α) =
      ((qUnit ^ w₀ : Kˣ) : K) * τ (satakeElemSym2 α) *
        (((Units.map τ.toMonoidHom (satakeElemSym3 α))⁻¹ : Kˣ) : K) := by
  let β : Fin 3 → Kˣ := fun i ↦ Units.map τ.toMonoidHom (α i)
  have hβ3 : Units.map τ.toMonoidHom (satakeElemSym3 α) = satakeElemSym3 β := by
    simp only [satakeElemSym3, map_mul, β]
  have hτ2 : τ (satakeElemSym2 α) = satakeElemSym2 β := by
    simp only [satakeElemSym2, map_add, map_mul, β]
    rfl
  rw [hβ3, hτ2, satakeElemSym2_eq_elemSym3_mul_invSum β]
  have hcancel : (satakeElemSym3 β : K) * (∑ i : Fin 3, (((β i)⁻¹ : Kˣ) : K)) *
      (((satakeElemSym3 β)⁻¹ : Kˣ) : K) = ∑ i : Fin 3, (((β i)⁻¹ : Kˣ) : K) := by
    calc
      (satakeElemSym3 β : K) * (∑ i : Fin 3, (((β i)⁻¹ : Kˣ) : K)) *
            (((satakeElemSym3 β)⁻¹ : Kˣ) : K)
          = (∑ i : Fin 3, (((β i)⁻¹ : Kˣ) : K)) *
              ((satakeElemSym3 β : K) * (((satakeElemSym3 β)⁻¹ : Kˣ) : K)) := by ring
      _ = ∑ i : Fin 3, (((β i)⁻¹ : Kˣ) : K) := by rw [Units.mul_inv, mul_one]
  rw [mul_assoc ((qUnit ^ w₀ : Kˣ) : K), hcancel, satakeElemSym1_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [conjugateDualSatake_val, β]
/-- Polarized reciprocity $e_3(\alpha^{\vee,\tau}) = q_{\mathrm{unit}}^{3 w_0}
\tau(e_3(\alpha))^{-1}$ in $K^\times$. -/
theorem satakeElemSym3_conjugateDualSatake {K : Type*} [CommRing K] (qUnit : Kˣ) (w₀ : ℤ)
    (τ : K →+* K) (α : Fin 3 → Kˣ) : satakeElemSym3 (conjugateDualSatake qUnit w₀ τ α) =
      qUnit ^ (3 * w₀) * (Units.map τ.toMonoidHom (satakeElemSym3 α))⁻¹ := by
  ext
  simp only [satakeElemSym3, conjugateDualSatake, Units.val_mul, map_mul, mul_inv_rev]
  have hpow : ((qUnit ^ (3 * w₀) : Kˣ) : K) = ((qUnit ^ w₀ : Kˣ) : K) ^ 3 := by
    have hmul : (3 : ℤ) * w₀ = w₀ * (3 : ℕ) := by ring
    rw [hmul, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hpow]
  ring
/-- Polarized reciprocity $e_2(\alpha^{\vee,\tau}) = q_{\mathrm{unit}}^{2 w_0} \tau(e_1(\alpha))
\tau(e_3(\alpha))^{-1}$. -/
theorem satakeElemSym2_conjugateDualSatake {K : Type*} [CommRing K] (qUnit : Kˣ) (w₀ : ℤ)
    (τ : K →+* K) (α : Fin 3 → Kˣ) : satakeElemSym2 (conjugateDualSatake qUnit w₀ τ α) =
      ((qUnit ^ (2 * w₀) : Kˣ) : K) * τ (satakeElemSym1 α) *
        (((Units.map τ.toMonoidHom (satakeElemSym3 α))⁻¹ : Kˣ) : K) := by
  rw [satakeElemSym2_eq_elemSym3_mul_invSum, satakeElemSym3_conjugateDualSatake]
  have hinv_sum : (∑ i : Fin 3, (((conjugateDualSatake qUnit w₀ τ α i)⁻¹ : Kˣ) : K)) =
      ((qUnit ^ (-w₀) : Kˣ) : K) * τ (satakeElemSym1 α) := by
    rw [Fin.sum_univ_three, satakeElemSym1, map_add, map_add]
    have hqinv : (((qUnit ^ w₀)⁻¹ : Kˣ) : K) = ((qUnit ^ (-w₀) : Kˣ) : K) := by rw [← zpow_neg]
    simp only [conjugateDualSatake, mul_inv_rev, inv_inv, Units.val_mul, hqinv, Units.coe_map]
    change τ (α 0 : K) * ((qUnit ^ (-w₀) : Kˣ) : K) +
        τ (α 1 : K) * ((qUnit ^ (-w₀) : Kˣ) : K) + τ (α 2 : K) * ((qUnit ^ (-w₀) : Kˣ) : K) =
      ((qUnit ^ (-w₀) : Kˣ) : K) * (τ (α 0 : K) + τ (α 1 : K) + τ (α 2 : K))
    ring
  rw [hinv_sum, Units.val_mul]
  have hpow : ((qUnit ^ (3 * w₀) : Kˣ) : K) * ((qUnit ^ (-w₀) : Kˣ) : K) =
      ((qUnit ^ (2 * w₀) : Kˣ) : K) := by
    rw [← Units.val_mul, ← zpow_add]
    congr 2
    ring
  calc
    ((qUnit ^ (3 * w₀) : Kˣ) : K) *
          (((Units.map τ.toMonoidHom (satakeElemSym3 α))⁻¹ : Kˣ) : K) *
          (((qUnit ^ (-w₀) : Kˣ) : K) * τ (satakeElemSym1 α))
        = (((qUnit ^ (3 * w₀) : Kˣ) : K) * ((qUnit ^ (-w₀) : Kˣ) : K)) *
            τ (satakeElemSym1 α) *
            (((Units.map τ.toMonoidHom (satakeElemSym3 α))⁻¹ : Kˣ) : K) := by ring
    _ = ((qUnit ^ (2 * w₀) : Kˣ) : K) * τ (satakeElemSym1 α) *
          (((Units.map τ.toMonoidHom (satakeElemSym3 α))⁻¹ : Kˣ) : K) := by rw [hpow]
/-- Coercion of `residueCardUnit` integer powers to a characteristic-zero field $K$. -/
@[scoped simp] theorem residueCardUnit_zpow_val {K : Type*} [Field K] [CharZero K] (q_w : ℕ)
    (hq : 2 ≤ q_w) (w₀ : ℤ) : ((residueCardUnit q_w hq ^ w₀ : Kˣ) : K) = (q_w : K) ^ w₀ := by
  rw [Units.val_zpow_eq_zpow_val]
  rfl
/-- Split-place polarized reciprocity for $e_1(\alpha^{\vee,\tau})$ over $K$ ($q_w \ge 2$). -/
theorem satakeElemSym1_splitPolarizedDual {K : Type*} [Field K] [CharZero K] (q_w : ℕ)
    (hq : 2 ≤ q_w) (w₀ : ℤ) (τ : K →+* K) (α : Fin 3 → Kˣ) :
    satakeElemSym1 (splitPolarizedDual q_w hq w₀ τ α) = (q_w : K) ^ w₀ * τ (satakeElemSym2 α) *
      (((Units.map τ.toMonoidHom (satakeElemSym3 α))⁻¹ : Kˣ) : K) := by
  rw [splitPolarizedDual, satakeElemSym1_conjugateDualSatake, residueCardUnit_zpow_val]
/-- Split-place polarized reciprocity for normalized spherical Hecke eigenvalues. -/
theorem sphericalHeckeEigen1_splitPolarizedDual {K : Type*} [Field K] [CharZero K]
    (q_w : ℕ) (hq : 2 ≤ q_w) (w₀ : ℤ) (τ : K →+* K) (α : Fin 3 → Kˣ) :
    sphericalHeckeEigen1 q_w (splitPolarizedDual q_w hq w₀ τ α) =
      (q_w : K) ^ w₀ * τ (sphericalHeckeEigen2 q_w α) *
        (((Units.map τ.toMonoidHom (sphericalHeckeEigen3 α))⁻¹ : Kˣ) : K) := by
  rw [sphericalHeckeEigen1, satakeElemSym1_splitPolarizedDual]
  simp only [sphericalHeckeEigen2, sphericalHeckeEigen3, map_mul, map_natCast]
  ring
/-! ### 2. Harris--Taylor Unramified Conductor and Parahoric Fixed-Subspace Equivalence -/
/-- Pair of a local inertia operator $I_{\mathrm{op}} \in \mathrm{GL}_3(K)$ and monodromy
matrix $N \in M_3(K)$. -/
structure InertiaMonodromyPair (K : Type*) [CommRing K] where
  /-- Invertible inertia generator $I_{\mathrm{op}} \in \mathrm{GL}_3(K)$. -/
  inertiaOp : Matrix.GeneralLinearGroup (Fin 3) K
  /-- Local monodromy endomorphism matrix $N \in M_3(K)$. -/
  monodromyMat : Matrix (Fin 3) (Fin 3) K
/-- Commutation and 3-step nilpotency compatibility $I_{\mathrm{op}} N = N I_{\mathrm{op}}
\land N^3 = 0$. -/
def IsCommutingInertiaMonodromy {K : Type*} [CommRing K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) (N : Matrix (Fin 3) (Fin 3) K) : Prop :=
  I_op.val * N = N * I_op.val ∧ N ^ 3 = 0
/-- Subregular unipotent monodromy matrix $E_{0,1} \in M_3(K)$ of rank $1$ (Klingen stratum). -/
def subregularNilpotentMat (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.single 0 1 1
/-- Principal unipotent Steinberg monodromy matrix $E_{0,1} + E_{1,2} \in M_3(K)$ of rank $2$. -/
def steinbergPrincipalMat (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.single 0 1 1 + Matrix.single 1 2 1
/-- Permutation inertia operator in $\mathrm{GL}_3(K)$ attached to $\sigma \in S_3$. -/
def permInertiaGL (K : Type*) [CommRing K] (σ : Equiv.Perm (Fin 3)) :
    Matrix.GeneralLinearGroup (Fin 3) K where
  val := Matrix.of fun i j ↦ if j = σ i then 1 else 0
  inv := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, σ.injective.eq_iff]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hswap : ∀ k : Fin 3, (if i = σ k then (1 : K) else 0) * (if j = σ k then 1 else 0) =
        if k = σ.symm i then (if j = σ k then 1 else 0) else 0 := fun k ↦ by
      by_cases hk : k = σ.symm i
      · subst hk
        simp
      · have hik : i ≠ σ k := fun h ↦ hk (by simp [h])
        simp [hk, hik]
    simp only [Matrix.of_apply, hswap, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Equiv.apply_symm_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
/-- Invertible inertia operator swapping the first two coordinates of $K^3$. -/
def swap01InertiaGL (K : Type*) [CommRing K] : Matrix.GeneralLinearGroup (Fin 3) K :=
  permInertiaGL K (Equiv.swap 0 1)
/-- Invertible 3-cycle inertia operator permuting the coordinates of $K^3$ cyclically. -/
def cyclicInertiaGL (K : Type*) [CommRing K] : Matrix.GeneralLinearGroup (Fin 3) K :=
  permInertiaGL K (Equiv.swap 0 1 * Equiv.swap 1 2)
private theorem vec3_ext {K : Type*} {u v : Fin 3 → K}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
/-- Coordinate action `(permInertiaGL K σ).val.mulVec v i = v (σ i)` on $K^3$. -/
@[scoped simp] theorem permInertiaGL_mulVec {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin 3))
    (v : Fin 3 → K) (i : Fin 3) : (permInertiaGL K σ).val.mulVec v i = v (σ i) := by
  simp only [permInertiaGL, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Explicit vector action `(subregularNilpotentMat K).mulVec v = ![v 1, 0, 0]`. -/
@[scoped simp] theorem subregularNilpotentMat_mulVec {K : Type*} [CommRing K] (v : Fin 3 → K) :
    (subregularNilpotentMat K).mulVec v = ![v 1, 0, 0] :=
  vec3_ext (by simp [subregularNilpotentMat, Matrix.mulVec, dotProduct, Matrix.single])
    (by simp [subregularNilpotentMat, Matrix.mulVec, dotProduct, Matrix.single])
    (by simp [subregularNilpotentMat, Matrix.mulVec, dotProduct, Matrix.single])
/-- Explicit vector action `(steinbergPrincipalMat K).mulVec v = ![v 1, v 2, 0]`. -/
@[scoped simp] theorem steinbergPrincipalMat_mulVec {K : Type*} [CommRing K] (v : Fin 3 → K) :
    (steinbergPrincipalMat K).mulVec v = ![v 1, v 2, 0] :=
  vec3_ext (by simp [steinbergPrincipalMat, Matrix.mulVec, dotProduct, Matrix.single])
    (by simp [steinbergPrincipalMat, Matrix.mulVec, dotProduct, Matrix.single])
    (by simp [steinbergPrincipalMat, Matrix.mulVec, dotProduct, Matrix.single])
private theorem perm_mulVec_eq {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin 3))
    {i0 i1 i2 : Fin 3} (h0 : σ 0 = i0) (h1 : σ 1 = i1) (h2 : σ 2 = i2) (v : Fin 3 → K) :
    (permInertiaGL K σ).val.mulVec v = ![v i0, v i1, v i2] :=
  vec3_ext ((permInertiaGL_mulVec σ v 0).trans (congrArg v h0))
    ((permInertiaGL_mulVec σ v 1).trans (congrArg v h1))
    ((permInertiaGL_mulVec σ v 2).trans (congrArg v h2))
private theorem swap01InertiaGL_mulVec {K : Type*} [CommRing K] (v : Fin 3 → K) :
    (swap01InertiaGL K).val.mulVec v = ![v 1, v 0, v 2] :=
  perm_mulVec_eq (Equiv.swap 0 1) (by decide) (by decide) (by decide) v
private theorem cyclicInertiaGL_mulVec {K : Type*} [CommRing K] (v : Fin 3 → K) :
    (cyclicInertiaGL K).val.mulVec v = ![v 1, v 2, v 0] :=
  perm_mulVec_eq (Equiv.swap 0 1 * Equiv.swap 1 2) (by decide) (by decide) (by decide) v
/-- Inertia-fixed subspace $V^I = \ker(I_{\mathrm{op}} - 1) \le K^3$. -/
noncomputable def inertiaFixedSubspace {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) : Submodule K (Fin 3 → K) :=
  LinearMap.ker (Matrix.toLin' (I_op.val - 1))
/-- Restriction $\left.N\right|_{\ker(I_{\mathrm{op}} - 1)} : V^I \to_K K^3$ of monodromy $N$. -/
noncomputable def monodromyRestrictedMap {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) (N : Matrix (Fin 3) (Fin 3) K) :
    ↥(inertiaFixedSubspace I_op) →ₗ[K] (Fin 3 → K) :=
  (Matrix.toLin' N).comp (inertiaFixedSubspace I_op).subtype
/-- Membership in `inertiaFixedSubspace` is equivalent to `I_op.val.mulVec v = v`. -/
theorem mem_inertiaFixedSubspace_iff {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) (v : Fin 3 → K) :
    v ∈ inertiaFixedSubspace I_op ↔ I_op.val.mulVec v = v := by
  rw [inertiaFixedSubspace, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
    Matrix.toLin'_one, LinearMap.id_apply, Matrix.toLin'_apply, sub_eq_zero]
/-- Commuting monodromy $N$ stabilizes the inertia-fixed subspace $\ker(I_{\mathrm{op}} - 1)$. -/
theorem monodromy_mapsTo_inertiaFixedSubspace {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) (N : Matrix (Fin 3) (Fin 3) K)
    (hcomm : I_op.val * N = N * I_op.val) :
    ∀ v ∈ inertiaFixedSubspace I_op, Matrix.toLin' N v ∈ inertiaFixedSubspace I_op := by
  intro v hv
  rw [mem_inertiaFixedSubspace_iff] at hv ⊢
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hv]
/-- Induced $K$-linear endomorphism of $\ker(I_{\mathrm{op}} - 1)$ given by commuting $N$. -/
noncomputable def monodromyFixedEndo {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) (N : Matrix (Fin 3) (Fin 3) K)
    (hcomm : I_op.val * N = N * I_op.val) :
    ↥(inertiaFixedSubspace I_op) →ₗ[K] ↥(inertiaFixedSubspace I_op) :=
  LinearMap.restrict (Matrix.toLin' N) (monodromy_mapsTo_inertiaFixedSubspace I_op N hcomm)
/-- Dimension $\dim_K \ker(I_{\mathrm{op}} - 1) \le 3$ of the inertia-fixed subspace. -/
noncomputable def inertiaFixedDim {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) : ℕ :=
  (⟨Module.finrank K (inertiaFixedSubspace I_op),
    (@Submodule.finrank_le K (Fin 3 → K) _ _ _ _ (inferInstance : Module.Finite K (Fin 3 → K))
      (inertiaFixedSubspace I_op)).trans_eq (Module.finrank_fin_fun K)⟩ : { d : ℕ // d ≤ 3 }).1
/-- Rank $\dim_K \mathrm{range}(\left.N\right|_{\ker(I_{\mathrm{op}} - 1)}) \le 3$ of
restricted monodromy. -/
noncomputable def monodromyFixedRangeDim {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) (N : Matrix (Fin 3) (Fin 3) K) : ℕ :=
  (⟨Module.finrank K (LinearMap.range (monodromyRestrictedMap I_op N)),
    (@Submodule.finrank_le K (Fin 3 → K) _ _ _ _ (inferInstance : Module.Finite K (Fin 3 → K))
      (LinearMap.range (monodromyRestrictedMap I_op N))).trans_eq
      (Module.finrank_fin_fun K)⟩ : { r : ℕ // r ≤ 3 }).1
/-- Upper bound $\dim_K \ker(I_{\mathrm{op}} - 1) \le 3$ on $K^3$. -/
theorem inertiaFixedDim_le_three {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) : inertiaFixedDim I_op ≤ 3 :=
  (@Submodule.finrank_le K (Fin 3 → K) _ _ _ _ (inferInstance : Module.Finite K (Fin 3 → K))
    (inertiaFixedSubspace I_op)).trans_eq (Module.finrank_fin_fun K)
/-- Upper bound $\dim_K \mathrm{range}(\left.N\right|_{\ker(I_{\mathrm{op}} - 1)}) \le 3$. -/
theorem monodromyFixedRangeDim_le_three {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) (N : Matrix (Fin 3) (Fin 3) K) :
    monodromyFixedRangeDim I_op N ≤ 3 :=
  (@Submodule.finrank_le K (Fin 3 → K) _ _ _ _ (inferInstance : Module.Finite K (Fin 3 → K))
    (LinearMap.range (monodromyRestrictedMap I_op N))).trans_eq (Module.finrank_fin_fun K)
/-- Concrete Artin--Swan--monodromy conductor exponent
$f(I_{\mathrm{op}}, N) = (3 - \dim_K \ker(I_{\mathrm{op}} - 1)) +
\dim_K \mathrm{range}(\left.N\right|_{\ker(I_{\mathrm{op}} - 1)})$, guarded by `d ≤ 3`. -/
noncomputable def artinSwanConductor {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) (N : Matrix (Fin 3) (Fin 3) K) : ℕ :=
  let d : ℕ := inertiaFixedDim I_op
  have hd : d ≤ 3 := inertiaFixedDim_le_three I_op
  (⟨3 - d, Nat.sub_add_cancel hd⟩ : { k : ℕ // k + d = 3 }).1 + monodromyFixedRangeDim I_op N
/-- Conductor exponent attached to an `InertiaMonodromyPair`. -/
noncomputable def pairConductor {K : Type*} [Field K] (P : InertiaMonodromyPair K) : ℕ :=
  artinSwanConductor P.inertiaOp P.monodromyMat
/-- Predicate asserting vanishing conductor outside a finite bad set $S$. -/
def IsUnramifiedOutside {PlaceIdx K : Type*} [Field K] (S : Finset PlaceIdx)
    (I_fam : PlaceIdx → Matrix.GeneralLinearGroup (Fin 3) K)
    (N_fam : PlaceIdx → Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∀ v : PlaceIdx, v ∉ S → artinSwanConductor (I_fam v) (N_fam v) = 0
private theorem inertiaFixedDim_eq_finrank {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) :
    inertiaFixedDim I_op = Module.finrank K (inertiaFixedSubspace I_op) := rfl
private theorem monodromyFixedRangeDim_eq_finrank {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) (N : Matrix (Fin 3) (Fin 3) K) :
    monodromyFixedRangeDim I_op N =
      Module.finrank K (LinearMap.range (monodromyRestrictedMap I_op N)) := rfl
/-- Vanishing of `monodromyFixedEndo` is equivalent to `monodromyFixedRangeDim I_op N = 0`. -/
theorem monodromyFixedEndo_eq_zero_iff {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) (N : Matrix (Fin 3) (Fin 3) K)
    (hcomm : I_op.val * N = N * I_op.val) :
    monodromyFixedEndo I_op N hcomm = 0 ↔ monodromyFixedRangeDim I_op N = 0 := by
  rw [monodromyFixedRangeDim_eq_finrank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · ext x i
    exact congrFun (congrArg Subtype.val (LinearMap.congr_fun hz x)) i
  · ext x i
    exact congrFun (LinearMap.congr_fun hz x) i
/-- Additive identity `artinSwanConductor I_op N + inertiaFixedDim I_op =
3 + monodromyFixedRangeDim I_op N`. -/
theorem artinSwanConductor_add_inertiaFixedDim {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) (N : Matrix (Fin 3) (Fin 3) K) :
    artinSwanConductor I_op N + inertiaFixedDim I_op = 3 + monodromyFixedRangeDim I_op N := by
  have hd : inertiaFixedDim I_op ≤ 3 := inertiaFixedDim_le_three I_op
  change (3 - inertiaFixedDim I_op + monodromyFixedRangeDim I_op N) + inertiaFixedDim I_op =
    3 + monodromyFixedRangeDim I_op N
  omega
/-- Trivial inertia $I_{\mathrm{op}} = 1$ fixes all of $K^3$. -/
@[scoped simp] theorem inertiaFixedSubspace_one {K : Type*} [Field K] :
    inertiaFixedSubspace (1 : Matrix.GeneralLinearGroup (Fin 3) K) = ⊤ := by
  rw [inertiaFixedSubspace, Units.val_one, sub_self, map_zero, LinearMap.ker_zero]
/-- Criterion $\dim_K \ker(I_{\mathrm{op}} - 1) = 3 \iff I_{\mathrm{op}} = 1$. -/
theorem inertiaFixedDim_eq_three_iff {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) : inertiaFixedDim I_op = 3 ↔ I_op = 1 := by
  constructor
  · intro hdim
    have hfin : Module.finrank K (inertiaFixedSubspace I_op) = Module.finrank K (Fin 3 → K) := by
      rw [Module.finrank_fin_fun]
      exact hdim
    have hsub : I_op.val - 1 = 0 :=
      Matrix.toLin'.map_eq_zero_iff.mp
        (LinearMap.ker_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin))
    ext i j
    exact sub_eq_zero.mp (congrFun (congrFun hsub i) j)
  · rintro rfl
    rw [inertiaFixedDim_eq_finrank, inertiaFixedSubspace_one, finrank_top, Module.finrank_fin_fun]
private theorem monodromyFixedRangeDim_zero {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) : monodromyFixedRangeDim I_op 0 = 0 := by
  rw [monodromyFixedRangeDim_eq_finrank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  ext x i
  simp [monodromyRestrictedMap]
/-- Criterion `monodromyFixedRangeDim 1 N = 0 ↔ N = 0` at trivial inertia. -/
theorem monodromyFixedRangeDim_one_eq_zero_iff {K : Type*} [Field K]
    (N : Matrix (Fin 3) (Fin 3) K) :
    monodromyFixedRangeDim (1 : Matrix.GeneralLinearGroup (Fin 3) K) N = 0 ↔ N = 0 := by
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · rw [monodromyFixedRangeDim_eq_finrank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      at hzero
    refine Matrix.toLin'.map_eq_zero_iff.mp (LinearMap.ext fun v ↦ funext fun i ↦ ?_)
    exact congrFun (LinearMap.congr_fun hzero ⟨v, by simp [inertiaFixedSubspace_one]⟩) i
  · rintro rfl
    exact monodromyFixedRangeDim_zero 1
/-- **Harris--Taylor Unramified Conductor Match**: $f(I_{\mathrm{op}}, N) = 0 \iff
I_{\mathrm{op}} = 1 \land N = 0$. -/
theorem artinSwanConductor_eq_zero_iff {K : Type*} [Field K]
    (I_op : Matrix.GeneralLinearGroup (Fin 3) K) (N : Matrix (Fin 3) (Fin 3) K) :
    artinSwanConductor I_op N = 0 ↔ I_op = 1 ∧ N = 0 := by
  constructor
  · intro hcond
    have hsum := artinSwanConductor_add_inertiaFixedDim I_op N
    rw [hcond, zero_add] at hsum
    have hd_le : inertiaFixedDim I_op ≤ 3 := inertiaFixedDim_le_three I_op
    have hd_eq : inertiaFixedDim I_op = 3 := by omega
    have hr_eq : monodromyFixedRangeDim I_op N = 0 := by omega
    have hI : I_op = 1 := (inertiaFixedDim_eq_three_iff I_op).mp hd_eq
    subst hI
    exact ⟨rfl, (monodromyFixedRangeDim_one_eq_zero_iff N).mp hr_eq⟩
  · rintro ⟨rfl, rfl⟩
    have hd : inertiaFixedDim (1 : Matrix.GeneralLinearGroup (Fin 3) K) = 3 :=
      (inertiaFixedDim_eq_three_iff 1).mpr rfl
    have hr : monodromyFixedRangeDim (1 : Matrix.GeneralLinearGroup (Fin 3) K) 0 = 0 :=
      (monodromyFixedRangeDim_one_eq_zero_iff 0).mpr rfl
    have hsum := artinSwanConductor_add_inertiaFixedDim (1 : Matrix.GeneralLinearGroup (Fin 3) K) 0
    rw [hd, hr] at hsum
    omega
/-- Spherical unramified evaluation $f(1, 0) = 0$. -/
@[scoped simp] theorem artinSwanConductor_one_zero {K : Type*} [Field K] :
    artinSwanConductor (1 : Matrix.GeneralLinearGroup (Fin 3) K) 0 = 0 :=
  (artinSwanConductor_eq_zero_iff 1 0).mpr ⟨rfl, rfl⟩
/-- Non-trivial inertia forces $f(I_{\mathrm{op}}, N) \ge 1$ for every monodromy $N$. -/
theorem one_le_artinSwanConductor_of_ne_one {K : Type*} [Field K]
    {I_op : Matrix.GeneralLinearGroup (Fin 3) K} (hI : I_op ≠ 1) (N : Matrix (Fin 3) (Fin 3) K) :
    1 ≤ artinSwanConductor I_op N := by
  have hne : inertiaFixedDim I_op ≠ 3 := fun h3 ↦ hI ((inertiaFixedDim_eq_three_iff I_op).mp h3)
  have hle : inertiaFixedDim I_op ≤ 3 := inertiaFixedDim_le_three I_op
  have hsum := artinSwanConductor_add_inertiaFixedDim I_op N
  omega
/-- Equivalence of `IsUnramifiedOutside` with trivial inertia and zero monodromy outside $S$. -/
theorem isUnramifiedOutside_iff {PlaceIdx K : Type*} [Field K] (S : Finset PlaceIdx)
    (I_fam : PlaceIdx → Matrix.GeneralLinearGroup (Fin 3) K)
    (N_fam : PlaceIdx → Matrix (Fin 3) (Fin 3) K) :
    IsUnramifiedOutside S I_fam N_fam ↔ ∀ v : PlaceIdx, v ∉ S → I_fam v = 1 ∧ N_fam v = 0 :=
  ⟨fun hunr v hv ↦ (artinSwanConductor_eq_zero_iff (I_fam v) (N_fam v)).mp (hunr v hv),
   fun htriv v hv ↦ (artinSwanConductor_eq_zero_iff (I_fam v) (N_fam v)).mpr (htriv v hv)⟩
private theorem finrank_span_pair_eq_two {K : Type*} [Field K] (u w : Fin 3 → K)
    (i j : Fin 3) (hui : u i = 1) (hwi : w i = 0) (huj : u j = 0) (hwj : w j = 1) :
    Module.finrank K (Submodule.span K (Set.range ![u, w])) = 2 := by
  have hli : LinearIndependent K ![u, w] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    rw [Fin.sum_univ_two] at hc
    have hci := congrFun hc i
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, hui, hwi, mul_one, mul_zero, add_zero] at hci
    have hcj := congrFun hc j
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, huj, hwj, mul_one, mul_zero, zero_add] at hcj
    fin_cases k
    · exact hci
    · exact hcj
  rw [finrank_span_eq_card hli, Fintype.card_fin]
private theorem matrix_eq_zero_of_mulVec_zero {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (h : ∀ v : Fin 3 → K, M.mulVec v = 0) : M = 0 := by
  apply Matrix.toLin'.injective
  rw [map_zero]
  refine LinearMap.ext fun v ↦ ?_
  rw [Matrix.toLin'_apply, h v, LinearMap.zero_apply]
/-- Nilpotency and commutation of the Klingen subregular and Iwahori Steinberg matrices. -/
theorem subregular_and_steinberg_commuting {K : Type*} [CommRing K] :
    IsCommutingInertiaMonodromy (1 : Matrix.GeneralLinearGroup (Fin 3) K)
        (subregularNilpotentMat K) ∧
      IsCommutingInertiaMonodromy (1 : Matrix.GeneralLinearGroup (Fin 3) K)
        (steinbergPrincipalMat K) ∧ subregularNilpotentMat K ^ 2 = 0 := by
  have hsub2 : subregularNilpotentMat K ^ 2 = 0 := by
    refine matrix_eq_zero_of_mulVec_zero _ fun v ↦ ?_
    rw [pow_two, ← Matrix.mulVec_mulVec, subregularNilpotentMat_mulVec,
      subregularNilpotentMat_mulVec, Matrix.cons_val_one]
    exact vec3_ext rfl rfl rfl
  refine ⟨⟨by simp [Units.val_one], ?_⟩, ⟨by simp [Units.val_one], ?_⟩, hsub2⟩
  · rw [pow_succ, hsub2, zero_mul]
  · refine matrix_eq_zero_of_mulVec_zero _ fun v ↦ ?_
    rw [pow_succ, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      steinbergPrincipalMat_mulVec, steinbergPrincipalMat_mulVec, steinbergPrincipalMat_mulVec]
    exact vec3_ext rfl rfl rfl
/-- Exact Klingen subregular conductor evaluation $f(1, E_{0,1}) = 1$. -/
theorem artinSwanConductor_subregular {K : Type*} [Field K] :
    artinSwanConductor (1 : Matrix.GeneralLinearGroup (Fin 3) K)
      (subregularNilpotentMat K) = 1 := by
  have hrange : LinearMap.range (monodromyRestrictedMap (1 : Matrix.GeneralLinearGroup (Fin 3) K)
      (subregularNilpotentMat K)) = Submodule.span K {![(1 : K), 0, 0]} := by
    apply le_antisymm
    · rintro w ⟨⟨v, hv⟩, rfl⟩
      have hw : monodromyRestrictedMap (1 : Matrix.GeneralLinearGroup (Fin 3) K)
          (subregularNilpotentMat K) ⟨v, hv⟩ = v 1 • ![(1 : K), 0, 0] := by
        change (subregularNilpotentMat K).mulVec v = v 1 • ![(1 : K), 0, 0]
        rw [subregularNilpotentMat_mulVec]
        exact vec3_ext (by simp) (by simp) (by simp)
      rw [hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨⟨![0, 1, 0], by simp [inertiaFixedSubspace_one]⟩, ?_⟩
      change (subregularNilpotentMat K).mulVec ![0, 1, 0] = ![1, 0, 0]
      rw [subregularNilpotentMat_mulVec, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hne : (![(1 : K), 0, 0] : Fin 3 → K) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  have hr : monodromyFixedRangeDim (1 : Matrix.GeneralLinearGroup (Fin 3) K)
      (subregularNilpotentMat K) = 1 := by
    rw [monodromyFixedRangeDim_eq_finrank, hrange, finrank_span_singleton hne]
  have hd : inertiaFixedDim (1 : Matrix.GeneralLinearGroup (Fin 3) K) = 3 :=
    (inertiaFixedDim_eq_three_iff 1).mpr rfl
  have hsum := artinSwanConductor_add_inertiaFixedDim
    (1 : Matrix.GeneralLinearGroup (Fin 3) K) (subregularNilpotentMat K)
  rw [hd, hr] at hsum
  omega
/-- Exact Steinberg Iwahori conductor evaluation $f(1, E_{0,1} + E_{1,2}) = 2$. -/
theorem artinSwanConductor_steinberg {K : Type*} [Field K] :
    artinSwanConductor (1 : Matrix.GeneralLinearGroup (Fin 3) K)
      (steinbergPrincipalMat K) = 2 := by
  let e0 : Fin 3 → K := ![1, 0, 0]
  let e1 : Fin 3 → K := ![0, 1, 0]
  have hrange : LinearMap.range (monodromyRestrictedMap (1 : Matrix.GeneralLinearGroup (Fin 3) K)
      (steinbergPrincipalMat K)) = Submodule.span K (Set.range ![e0, e1]) := by
    apply le_antisymm
    · rintro w ⟨⟨v, hv⟩, rfl⟩
      have hw : monodromyRestrictedMap (1 : Matrix.GeneralLinearGroup (Fin 3) K)
          (steinbergPrincipalMat K) ⟨v, hv⟩ = v 1 • e0 + v 2 • e1 := by
        change (steinbergPrincipalMat K).mulVec v = v 1 • e0 + v 2 • e1
        rw [steinbergPrincipalMat_mulVec]
        exact vec3_ext (by simp [e0, e1]) (by simp [e0, e1]) (by simp [e0, e1])
      rw [hw]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro w ⟨k, rfl⟩
      fin_cases k
      · refine ⟨⟨![0, 1, 0], by simp [inertiaFixedSubspace_one]⟩, ?_⟩
        change (steinbergPrincipalMat K).mulVec ![0, 1, 0] = ![e0, e1] 0
        rw [steinbergPrincipalMat_mulVec]
        rfl
      · refine ⟨⟨![0, 0, 1], by simp [inertiaFixedSubspace_one]⟩, ?_⟩
        change (steinbergPrincipalMat K).mulVec ![0, 0, 1] = ![e0, e1] 1
        rw [steinbergPrincipalMat_mulVec]
        rfl
  have hr : monodromyFixedRangeDim (1 : Matrix.GeneralLinearGroup (Fin 3) K)
      (steinbergPrincipalMat K) = 2 := by
    rw [monodromyFixedRangeDim_eq_finrank, hrange]
    exact finrank_span_pair_eq_two e0 e1 0 1 rfl rfl rfl rfl
  have hd : inertiaFixedDim (1 : Matrix.GeneralLinearGroup (Fin 3) K) = 3 :=
    (inertiaFixedDim_eq_three_iff 1).mpr rfl
  have hsum := artinSwanConductor_add_inertiaFixedDim
    (1 : Matrix.GeneralLinearGroup (Fin 3) K) (steinbergPrincipalMat K)
  rw [hd, hr] at hsum
  omega
/-- Exact inertia-fixed dimension and Artin conductor $f(\mathrm{swap}_{0,1}, 0) = 1$. -/
theorem artinSwanConductor_swap01_zero {K : Type*} [Field K] :
    inertiaFixedDim (swap01InertiaGL K) = 2 ∧ artinSwanConductor (swap01InertiaGL K) 0 = 1 := by
  let u : Fin 3 → K := ![1, 1, 0]
  let w : Fin 3 → K := ![0, 0, 1]
  have hsub : inertiaFixedSubspace (swap01InertiaGL K) =
      Submodule.span K (Set.range ![u, w]) := by
    apply le_antisymm
    · intro v hv
      rw [mem_inertiaFixedSubspace_iff] at hv
      have hv0 : v 1 = v 0 := by
        have h0 := congrFun hv 0
        rw [swap01InertiaGL, permInertiaGL_mulVec] at h0
        simpa using h0
      have hvdecomp : v = v 0 • u + v 2 • w :=
        vec3_ext (by simp [u, w]) (by simp [u, w, hv0]) (by simp [u, w])
      rw [hvdecomp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro v ⟨k, rfl⟩
      fin_cases k
      · change u ∈ inertiaFixedSubspace (swap01InertiaGL K)
        rw [mem_inertiaFixedSubspace_iff, swap01InertiaGL_mulVec]
        exact vec3_ext rfl rfl rfl
      · change w ∈ inertiaFixedSubspace (swap01InertiaGL K)
        rw [mem_inertiaFixedSubspace_iff, swap01InertiaGL_mulVec]
        exact vec3_ext rfl rfl rfl
  have hd : inertiaFixedDim (swap01InertiaGL K) = 2 := by
    rw [inertiaFixedDim_eq_finrank, hsub]
    exact finrank_span_pair_eq_two u w 0 2 rfl rfl rfl rfl
  have hr : monodromyFixedRangeDim (swap01InertiaGL K) 0 = 0 := monodromyFixedRangeDim_zero _
  have hsum := artinSwanConductor_add_inertiaFixedDim (swap01InertiaGL K) 0
  rw [hd, hr] at hsum
  exact ⟨hd, by omega⟩
/-- Exact inertia-fixed dimension and Artin conductor $f(\mathrm{cyc}_{0,1,2}, 0) = 2$. -/
theorem artinSwanConductor_cyclic_zero {K : Type*} [Field K] :
    inertiaFixedDim (cyclicInertiaGL K) = 1 ∧ artinSwanConductor (cyclicInertiaGL K) 0 = 2 := by
  let diagVec : Fin 3 → K := ![1, 1, 1]
  have hsub : inertiaFixedSubspace (cyclicInertiaGL K) = Submodule.span K {diagVec} := by
    apply le_antisymm
    · intro v hv
      rw [mem_inertiaFixedSubspace_iff] at hv
      have h0 : v 1 = v 0 := by
        have hc := congrFun hv 0
        rw [cyclicInertiaGL, permInertiaGL_mulVec] at hc
        exact hc
      have h1 : v 2 = v 1 := by
        have hc := congrFun hv 1
        rw [cyclicInertiaGL, permInertiaGL_mulVec] at hc
        exact hc
      have hvdecomp : v = v 0 • diagVec :=
        vec3_ext (by simp [diagVec]) (by simp [diagVec, h0]) (by simp [diagVec, h1, h0])
      rw [hvdecomp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem, mem_inertiaFixedSubspace_iff, cyclicInertiaGL_mulVec]
      exact vec3_ext rfl rfl rfl
  have hne : diagVec ≠ 0 := fun hz ↦ by simpa [diagVec] using congrFun hz 0
  have hd : inertiaFixedDim (cyclicInertiaGL K) = 1 := by
    rw [inertiaFixedDim_eq_finrank, hsub, finrank_span_singleton hne]
  have hr : monodromyFixedRangeDim (cyclicInertiaGL K) 0 = 0 := monodromyFixedRangeDim_zero _
  have hsum := artinSwanConductor_add_inertiaFixedDim (cyclicInertiaGL K) 0
  rw [hd, hr] at hsum
  exact ⟨hd, by omega⟩
/-! ### 3. Monodromy-Graded Weil $q_w$-Number Purity and Ramanujan Trace Bounds -/
/-- Pure Weil $q_w$-number predicate of integer weight $\mathrm{wt} \in \mathbb{Z}$,
guarded by $2 \le q_w$. -/
def IsPureWeilQNumber (q_w : ℕ) (wt : ℤ) (z : ℂ) : Prop := 2 ≤ q_w ∧ z * star z = (q_w : ℂ) ^ wt
/-- Purity of a complex split Satake triple $\alpha : \mathrm{Fin}\,3 \to \mathbb{C}^\times$
of uniform weight $w_0$. -/
def IsPureSplitSatakeTriple (q_w : ℕ) (w₀ : ℤ) (α : Fin 3 → ℂˣ) : Prop :=
  ∀ i : Fin 3, IsPureWeilQNumber q_w w₀ (α i : ℂ)
/-- Polarized conjugate-dual partner $q_w^{\mathrm{wt}} (\overline{u})^{-1} \in \mathbb{C}$
of $u \in \mathbb{C}^\times$. -/
noncomputable def weilConjugateDualPartner (q_w : ℕ) (wt : ℤ) (u : ℂˣ) : ℂ :=
  (q_w : ℂ) ^ wt * (((star u : ℂˣ)⁻¹ : ℂˣ) : ℂ)
/-- $j$-th monodromy-scaled Frobenius eigenvalue $q_w^j z_0 \in \mathbb{C}$ along a Jordan chain. -/
noncomputable def monodromyScaledEigen (q_w : ℕ) (z₀ : ℂ) (j : ℕ) : ℂ := (q_w : ℂ) ^ j * z₀
/-- Every pure Weil $q_w$-number is nonzero in $\mathbb{C}$. -/
theorem isPureWeilQNumber_ne_zero {q_w : ℕ} {wt : ℤ} {z : ℂ}
    (h : IsPureWeilQNumber q_w wt z) : z ≠ 0 := by
  rcases h with ⟨hq, hmul⟩
  intro hz
  rw [hz, zero_mul] at hmul
  have hq0 : (q_w : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hq))
  exact zpow_ne_zero wt hq0 hmul.symm
/-- Real squared modulus identity `Complex.normSq z = (q_w : ℝ) ^ wt` for pure $q_w$-numbers. -/
theorem isPureWeilQNumber_normSq {q_w : ℕ} {wt : ℤ} {z : ℂ}
    (h : IsPureWeilQNumber q_w wt z) : Complex.normSq z = (q_w : ℝ) ^ wt := by
  rcases h with ⟨_, hmul⟩
  rw [Complex.star_def, Complex.mul_conj] at hmul
  have hcast : ((q_w : ℂ) ^ wt) = (((q_w : ℝ) ^ wt : ℝ) : ℂ) := by
    rw [Complex.ofReal_zpow, Complex.ofReal_natCast]
  rw [hcast] at hmul
  exact Complex.ofReal_injective hmul
/-- Uniqueness of the integer weight $\mathrm{wt}$ of a pure Weil $q_w$-number ($q_w \ge 2$). -/
theorem isPureWeilQNumber_weight_unique {q_w : ℕ} {wt₁ wt₂ : ℤ} {z : ℂ}
    (h₁ : IsPureWeilQNumber q_w wt₁ z) (h₂ : IsPureWeilQNumber q_w wt₂ z) : wt₁ = wt₂ := by
  have heq : (q_w : ℝ) ^ wt₁ = (q_w : ℝ) ^ wt₂ :=
    (isPureWeilQNumber_normSq h₁).symm.trans (isPureWeilQNumber_normSq h₂)
  have hq1 : (1 : ℝ) < (q_w : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two h₁.1
  exact (zpow_right_strictMono₀ hq1).injective heq
/-- Weight additivity under multiplication of pure Weil $q_w$-numbers. -/
theorem isPureWeilQNumber_mul {q_w : ℕ} {wt₁ wt₂ : ℤ} {z₁ z₂ : ℂ}
    (h₁ : IsPureWeilQNumber q_w wt₁ z₁) (h₂ : IsPureWeilQNumber q_w wt₂ z₂) :
    IsPureWeilQNumber q_w (wt₁ + wt₂) (z₁ * z₂) := by
  rcases h₁ with ⟨hq, hm₁⟩
  rcases h₂ with ⟨_, hm₂⟩
  refine ⟨hq, ?_⟩
  have hq0 : (q_w : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hq))
  calc
    (z₁ * z₂) * star (z₁ * z₂) = (z₁ * star z₁) * (z₂ * star z₂) := by
      rw [star_mul]
      ring
    _ = (q_w : ℂ) ^ wt₁ * (q_w : ℂ) ^ wt₂ := by rw [hm₁, hm₂]
    _ = (q_w : ℂ) ^ (wt₁ + wt₂) := (zpow_add₀ hq0 wt₁ wt₂).symm
/-- Weight preservation under complex conjugation `star`. -/
theorem isPureWeilQNumber_star {q_w : ℕ} {wt : ℤ} {z : ℂ} (h : IsPureWeilQNumber q_w wt z) :
    IsPureWeilQNumber q_w wt (star z) :=
  ⟨h.1, by rw [star_star, mul_comm, h.2]⟩
/-- Weight negation under multiplicative inversion $z^{-1}$ for a pure Weil $q_w$-number. -/
theorem isPureWeilQNumber_inv {q_w : ℕ} {wt : ℤ} {z : ℂ} (h : IsPureWeilQNumber q_w wt z) :
    IsPureWeilQNumber q_w (-wt) z⁻¹ :=
  ⟨h.1, by rw [star_inv₀, ← mul_inv, h.2, ← zpow_neg]⟩
/-- Natural-number power law: $z^n$ has pure weight $n \cdot \mathrm{wt}$. -/
theorem isPureWeilQNumber_pow {q_w : ℕ} {wt : ℤ} {z : ℂ} (h : IsPureWeilQNumber q_w wt z) (n : ℕ) :
    IsPureWeilQNumber q_w ((n : ℤ) * wt) (z ^ n) := by
  induction n with
  | zero => exact ⟨h.1, by simp⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_one_mul]
    exact isPureWeilQNumber_mul ih h
/-- Tate / monodromy scaling shifts the squared-norm Weil weight by $+2$. -/
theorem isPureWeilQNumber_tate_scale {q_w : ℕ} {wt : ℤ} {z : ℂ}
    (h : IsPureWeilQNumber q_w wt z) : IsPureWeilQNumber q_w (wt + 2) ((q_w : ℂ) * z) := by
  have hq_pure : IsPureWeilQNumber q_w 2 (q_w : ℂ) := ⟨h.1, by rw [star_natCast, zpow_two]⟩
  rw [add_comm]
  exact isPureWeilQNumber_mul hq_pure h
/-- Central Satake determinant $e_3(\alpha)$ of a weight-$w_0$ pure triple has weight $3 w_0$. -/
theorem isPureWeilQNumber_satakeElemSym3 {q_w : ℕ} {w₀ : ℤ} {α : Fin 3 → ℂˣ}
    (hα : IsPureSplitSatakeTriple q_w w₀ α) :
    IsPureWeilQNumber q_w (3 * w₀) (satakeElemSym3 α : ℂ) := by
  rw [satakeElemSym3_val]
  have h012 := isPureWeilQNumber_mul (isPureWeilQNumber_mul (hα 0) (hα 1)) (hα 2)
  have hwt : w₀ + w₀ + w₀ = 3 * w₀ := by ring
  rwa [hwt] at h012
/-- **Polarized Functional-Equation Purity Characterization** via $(q_w : \mathbb{C})^{\mathrm{wt}}
(\overline{u})^{-1} = u$. -/
theorem isPureWeilQNumber_iff_conjugateDual {q_w : ℕ} (hq : 2 ≤ q_w) (wt : ℤ) (u : ℂˣ) :
    IsPureWeilQNumber q_w wt (u : ℂ) ↔ (q_w : ℂ) ^ wt * (star (u : ℂ))⁻¹ = (u : ℂ) := by
  have hsu : star (u : ℂ) ≠ 0 := star_ne_zero.mpr (Units.ne_zero u)
  refine ⟨?_, fun hdual ↦ ⟨hq, ?_⟩⟩
  · rintro ⟨_, hmul⟩
    rw [← hmul, mul_assoc, mul_inv_cancel₀ hsu, mul_one]
  · calc
      (u : ℂ) * star (u : ℂ) = ((q_w : ℂ) ^ wt * (star (u : ℂ))⁻¹) * star (u : ℂ) := by
        nth_rw 1 [← hdual]
      _ = (q_w : ℂ) ^ wt * ((star (u : ℂ))⁻¹ * star (u : ℂ)) := by ring
      _ = (q_w : ℂ) ^ wt := by rw [inv_mul_cancel₀ hsu, mul_one]
/-- Purity characterization in terms of `weilConjugateDualPartner`. -/
theorem isPureWeilQNumber_iff_partner {q_w : ℕ} (hq : 2 ≤ q_w) (wt : ℤ) (u : ℂˣ) :
    IsPureWeilQNumber q_w wt (u : ℂ) ↔ weilConjugateDualPartner q_w wt u = (u : ℂ) := by
  rw [isPureWeilQNumber_iff_conjugateDual hq wt u, weilConjugateDualPartner,
    Units.val_inv_eq_inv_val]
  rfl
/-- Pointwise conjugate-self-duality characterization of `IsPureSplitSatakeTriple`. -/
theorem isPureSplitSatakeTriple_iff_self_dual {q_w : ℕ} (hq : 2 ≤ q_w) (w₀ : ℤ) (α : Fin 3 → ℂˣ) :
    IsPureSplitSatakeTriple q_w w₀ α ↔ splitPolarizedDual q_w hq w₀ (starRingEnd ℂ) α = α := by
  constructor
  · intro hpure
    funext i
    ext
    rw [splitPolarizedDual, conjugateDualSatake_val, residueCardUnit_zpow_val,
      Units.val_inv_eq_inv_val]
    exact (isPureWeilQNumber_iff_conjugateDual hq w₀ (α i)).mp (hpure i)
  · intro hdual i
    have hi : (splitPolarizedDual q_w hq w₀ (starRingEnd ℂ) α i : ℂ) = (α i : ℂ) :=
      congrArg (fun β : Fin 3 → ℂˣ ↦ (β i : ℂ)) hdual
    rw [splitPolarizedDual, conjugateDualSatake_val, residueCardUnit_zpow_val,
      Units.val_inv_eq_inv_val] at hi
    exact (isPureWeilQNumber_iff_conjugateDual hq w₀ (α i)).mpr hi
/-- Three-variable complex Lagrange identity for `Complex.normSq`. -/
theorem normSq_sum_three_lagrange (z₀ z₁ z₂ : ℂ) :
    Complex.normSq (z₀ + z₁ + z₂) + Complex.normSq (z₀ - z₁) +
        Complex.normSq (z₀ - z₂) + Complex.normSq (z₁ - z₂) =
      3 * (Complex.normSq z₀ + Complex.normSq z₁ + Complex.normSq z₂) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring
/-- **Unramified Tempered / Ramanujan--Petersson Cauchy--Schwarz Bound**:
$|z_0 + z_1 + z_2|^2 \le 9 q_w^{w_0}$ for pure Weil $q_w$-numbers of equal weight $w_0$. -/
theorem ramanujan_normSq_trace_le {q_w : ℕ} {w₀ : ℤ} {z₀ z₁ z₂ : ℂ}
    (h₀ : IsPureWeilQNumber q_w w₀ z₀) (h₁ : IsPureWeilQNumber q_w w₀ z₁)
    (h₂ : IsPureWeilQNumber q_w w₀ z₂) : Complex.normSq (z₀ + z₁ + z₂) ≤ 9 * (q_w : ℝ) ^ w₀ := by
  have hlag := normSq_sum_three_lagrange z₀ z₁ z₂
  have hs0 := isPureWeilQNumber_normSq h₀
  have hs1 := isPureWeilQNumber_normSq h₁
  have hs2 := isPureWeilQNumber_normSq h₂
  linarith [Complex.normSq_nonneg (z₀ - z₁), Complex.normSq_nonneg (z₀ - z₂),
    Complex.normSq_nonneg (z₁ - z₂)]
/-- Equality rigidity in the Ramanujan--Petersson trace bound:
$|z_0 + z_1 + z_2|^2 = 9 q_w^{w_0} \iff z_0 = z_1 \land z_1 = z_2$. -/
theorem ramanujan_normSq_trace_eq_iff {q_w : ℕ} {w₀ : ℤ} {z₀ z₁ z₂ : ℂ}
    (h₀ : IsPureWeilQNumber q_w w₀ z₀) (h₁ : IsPureWeilQNumber q_w w₀ z₁)
    (h₂ : IsPureWeilQNumber q_w w₀ z₂) :
    Complex.normSq (z₀ + z₁ + z₂) = 9 * (q_w : ℝ) ^ w₀ ↔ z₀ = z₁ ∧ z₁ = z₂ := by
  have hlag := normSq_sum_three_lagrange z₀ z₁ z₂
  have hs0 := isPureWeilQNumber_normSq h₀
  have hs1 := isPureWeilQNumber_normSq h₁
  have hs2 := isPureWeilQNumber_normSq h₂
  constructor
  · intro heq
    have h1 := Complex.normSq_nonneg (z₀ - z₁)
    have h2 := Complex.normSq_nonneg (z₀ - z₂)
    have h3 := Complex.normSq_nonneg (z₁ - z₂)
    exact ⟨sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by linarith)),
      sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by linarith))⟩
  · rintro ⟨rfl, rfl⟩
    have hsub : Complex.normSq (z₀ - z₀) = 0 := by simp
    linarith
/-- Ramanujan--Petersson bounds for $e_1(\alpha)$, $e_2(\alpha)$, and $T_w^{(1)}(\alpha)$. -/
theorem ramanujan_normSq_satake_invariants_le {q_w : ℕ} {w₀ : ℤ} {α : Fin 3 → ℂˣ}
    (hα : IsPureSplitSatakeTriple q_w w₀ α) :
    Complex.normSq (satakeElemSym1 α) ≤ 9 * (q_w : ℝ) ^ w₀ ∧
      Complex.normSq (satakeElemSym2 α) ≤ 9 * (q_w : ℝ) ^ (2 * w₀) ∧
      Complex.normSq (sphericalHeckeEigen1 q_w α) ≤ 9 * (q_w : ℝ) ^ (w₀ + 2) := by
  refine ⟨ramanujan_normSq_trace_le (hα 0) (hα 1) (hα 2), ?_, ?_⟩
  · have hpair : ∀ i j : Fin 3, IsPureWeilQNumber q_w (2 * w₀) ((α i : ℂ) * (α j : ℂ)) :=
      fun i j ↦ by
        have hm := isPureWeilQNumber_mul (hα i) (hα j)
        rwa [← two_mul] at hm
    exact ramanujan_normSq_trace_le (hpair 0 1) (hpair 0 2) (hpair 1 2)
  · have hsum : sphericalHeckeEigen1 q_w α =
        (q_w : ℂ) * (α 0 : ℂ) + (q_w : ℂ) * (α 1 : ℂ) + (q_w : ℂ) * (α 2 : ℂ) := by
      simp only [sphericalHeckeEigen1, satakeElemSym1]
      ring
    rw [hsum]
    exact ramanujan_normSq_trace_le (isPureWeilQNumber_tate_scale (hα 0))
      (isPureWeilQNumber_tate_scale (hα 1)) (isPureWeilQNumber_tate_scale (hα 2))
/-- **Monodromy-Graded Weight Purity Theorem** along any step-scaled chain
`eigSeq (j + 1) = q_w * eigSeq j`. -/
theorem isPureWeilQNumber_monodromy_chain {q_w : ℕ} {wt₀ : ℤ} {eigSeq : ℕ → ℂ}
    (h₀ : IsPureWeilQNumber q_w wt₀ (eigSeq 0))
    (hstep : ∀ j : ℕ, eigSeq (j + 1) = (q_w : ℂ) * eigSeq j) (j : ℕ) :
    IsPureWeilQNumber q_w (wt₀ + 2 * (j : ℤ)) (eigSeq j) := by
  induction j with
  | zero => simpa using h₀
  | succ k ih =>
    rw [hstep k]
    have hscale := isPureWeilQNumber_tate_scale ih
    have hwt : wt₀ + 2 * (k : ℤ) + 2 = wt₀ + 2 * ((k + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rwa [hwt] at hscale
/-- Monodromy-graded purity for `monodromyScaledEigen q_w z₀ j`. -/
theorem isPureWeilQNumber_monodromyScaledEigen {q_w : ℕ} {wt₀ : ℤ} {z₀ : ℂ}
    (h₀ : IsPureWeilQNumber q_w wt₀ z₀) (j : ℕ) :
    IsPureWeilQNumber q_w (wt₀ + 2 * (j : ℤ)) (monodromyScaledEigen q_w z₀ j) := by
  refine isPureWeilQNumber_monodromy_chain (eigSeq := monodromyScaledEigen q_w z₀) ?_ ?_ j
  · simpa [monodromyScaledEigen] using h₀
  · intro k
    simp only [monodromyScaledEigen, pow_succ]
    ring
/-- **Matrix Weil--Deligne Jordan-Chain Purity**: under $F N = q_w N F$ and $F v_0 = z_0 v_0$,
the vector $N^j v_0$ has Frobenius eigenvalue $q_w^j z_0$ of pure weight $\mathrm{wt}_0 + 2 j$. -/
theorem weilDeligne_jordan_eigen_purity {q_w : ℕ} {wt₀ : ℤ} {z₀ : ℂ}
    (F N : Matrix (Fin 3) (Fin 3) ℂ) (v₀ : Fin 3 → ℂ) (hFN : F * N = (q_w : ℂ) • (N * F))
    (heig : F.mulVec v₀ = z₀ • v₀) (hpure : IsPureWeilQNumber q_w wt₀ z₀) (j : ℕ) :
    F.mulVec ((N ^ j).mulVec v₀) = monodromyScaledEigen q_w z₀ j • ((N ^ j).mulVec v₀) ∧
      IsPureWeilQNumber q_w (wt₀ + 2 * (j : ℤ)) (monodromyScaledEigen q_w z₀ j) := by
  refine ⟨?_, isPureWeilQNumber_monodromyScaledEigen hpure j⟩
  induction j with
  | zero => simpa [monodromyScaledEigen] using heig
  | succ k ih =>
    have hpow : (N ^ (k + 1)).mulVec v₀ = N.mulVec ((N ^ k).mulVec v₀) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hpow, Matrix.mulVec_mulVec, hFN, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul, smul_smul]
    congr 1
    simp only [monodromyScaledEigen, pow_succ]
    ring
/-! ### 4. Multi-Prime Ground Realizations ($q_w = 5, 13$) and Sharpness Counterexamples -/
/-- Gaussian Weil $5$-number $2 + i \in \mathbb{C}$ of weight $1$. -/
noncomputable def gaussianFivePlus : ℂ := 2 + Complex.I
/-- Conjugate Gaussian Weil $5$-number $2 - i \in \mathbb{C}$ of weight $1$. -/
noncomputable def gaussianFiveMinus : ℂ := 2 - Complex.I
/-- Skew Gaussian Weil $5$-number $-2 + i \in \mathbb{C}$ of weight $1$. -/
noncomputable def gaussianFiveSkew : ℂ := -2 + Complex.I
/-- Squared Gaussian Weil $5$-number $(2 + i)^2 = 3 + 4 i \in \mathbb{C}$ of weight $2$. -/
noncomputable def gaussianFiveSq : ℂ := 3 + 4 * Complex.I
/-- Gaussian Weil $13$-number $3 + 2 i \in \mathbb{C}$ of weight $1$. -/
noncomputable def gaussianThirteenPlus : ℂ := 3 + 2 * Complex.I
/-- Conjugate Gaussian Weil $13$-number $3 - 2 i \in \mathbb{C}$ of weight $1$. -/
noncomputable def gaussianThirteenMinus : ℂ := 3 - 2 * Complex.I
private theorem isPureWeilQNumber_gaussian_int {q_w : ℕ} (hq : 2 ≤ q_w) (a b : ℤ)
    (hab : a ^ 2 + b ^ 2 = (q_w : ℤ)) :
    IsPureWeilQNumber q_w 1 ((a : ℂ) + (b : ℂ) * Complex.I) := by
  refine ⟨hq, ?_⟩
  rw [star_add, star_mul, star_intCast, star_intCast, Complex.star_def, Complex.conj_I, zpow_one]
  calc
    ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) + -Complex.I * (b : ℂ))
        = (a : ℂ) ^ 2 - (b : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    _ = (((a ^ 2 + b ^ 2 : ℤ) : ℂ)) := by
      rw [Complex.I_sq]
      push_cast
      ring
    _ = (q_w : ℂ) := by rw [hab, Int.cast_natCast]
private theorem gaussian_sq_eval (a b c d : ℂ) (hc : a ^ 2 - b ^ 2 = c) (hd : 2 * a * b = d) :
    (a + b * Complex.I) ^ 2 = c + d * Complex.I := by
  calc
    (a + b * Complex.I) ^ 2 = a ^ 2 + b ^ 2 * Complex.I ^ 2 + (2 * a * b) * Complex.I := by ring
    _ = (a ^ 2 - b ^ 2) + (2 * a * b) * Complex.I := by
      rw [Complex.I_sq]
      ring
    _ = c + d * Complex.I := by rw [hc, hd]
private theorem gaussian_sub_sq_eval (a b c d : ℂ) (hc : a ^ 2 - b ^ 2 = c)
    (hd : 2 * a * b = d) : (a - b * Complex.I) ^ 2 = c - d * Complex.I := by
  calc
    (a - b * Complex.I) ^ 2 = a ^ 2 + b ^ 2 * Complex.I ^ 2 - (2 * a * b) * Complex.I := by ring
    _ = (a ^ 2 - b ^ 2) - (2 * a * b) * Complex.I := by
      rw [Complex.I_sq]
      ring
    _ = c - d * Complex.I := by rw [hc, hd]
/-- Ground purity verification for $2 + i$, $2 - i$, $-2 + i$ (weight $1$) and $3 + 4 i$
(weight $2$) at $q_w = 5$. -/
theorem isPureWeilQNumber_gaussianFive_family :
    IsPureWeilQNumber 5 1 gaussianFivePlus ∧ IsPureWeilQNumber 5 1 gaussianFiveMinus ∧
      IsPureWeilQNumber 5 1 gaussianFiveSkew ∧ IsPureWeilQNumber 5 2 gaussianFiveSq := by
  have hp : IsPureWeilQNumber 5 1 gaussianFivePlus := by
    simpa [gaussianFivePlus] using isPureWeilQNumber_gaussian_int (by decide) 2 1 (by norm_num)
  have hm : IsPureWeilQNumber 5 1 gaussianFiveMinus := by
    simpa [gaussianFiveMinus, sub_eq_add_neg] using
      isPureWeilQNumber_gaussian_int (by decide) 2 (-1) (by norm_num)
  have hs : IsPureWeilQNumber 5 1 gaussianFiveSkew := by
    simpa [gaussianFiveSkew] using isPureWeilQNumber_gaussian_int (by decide) (-2) 1 (by norm_num)
  have hsq : gaussianFivePlus ^ 2 = gaussianFiveSq := by
    simpa [gaussianFivePlus, gaussianFiveSq] using
      gaussian_sq_eval 2 1 3 4 (by norm_num) (by norm_num)
  exact ⟨hp, hm, hs, by simpa [hsq] using isPureWeilQNumber_pow hp 2⟩
/-- Ground purity verification for $3 \pm 2 i$ at $q_w = 13$ (weight $1$). -/
theorem isPureWeilQNumber_gaussianThirteen_family : IsPureWeilQNumber 13 1 gaussianThirteenPlus ∧
      IsPureWeilQNumber 13 1 gaussianThirteenMinus ∧ gaussianFivePlus ^ 2 = gaussianFiveSq :=
  ⟨by simpa [gaussianThirteenPlus] using
      isPureWeilQNumber_gaussian_int (by decide) 3 2 (by norm_num),
   by simpa [gaussianThirteenMinus, sub_eq_add_neg] using
      isPureWeilQNumber_gaussian_int (by decide) 3 (-2) (by norm_num),
   by simpa [gaussianFivePlus, gaussianFiveSq] using
      gaussian_sq_eval 2 1 3 4 (by norm_num) (by norm_num)⟩
/-- Single-conclusion ground producer for `IsPureWeilQNumber` at $q_w = 5$, weight $1$. -/
theorem isPureWeilQNumber_gaussianFivePlus : IsPureWeilQNumber 5 1 gaussianFivePlus :=
  isPureWeilQNumber_gaussianFive_family.1
/-- Unit lift of $2 + i$ in $\mathbb{C}^\times$. -/
noncomputable def gaussianFiveUnitPlus : ℂˣ :=
  Units.mk0 gaussianFivePlus (isPureWeilQNumber_ne_zero isPureWeilQNumber_gaussianFive_family.1)
/-- Unit lift of $2 - i$ in $\mathbb{C}^\times$. -/
noncomputable def gaussianFiveUnitMinus : ℂˣ :=
  Units.mk0 gaussianFiveMinus
    (isPureWeilQNumber_ne_zero isPureWeilQNumber_gaussianFive_family.2.1)
/-- Unit lift of $-2 + i$ in $\mathbb{C}^\times$. -/
noncomputable def gaussianFiveUnitSkew : ℂˣ :=
  Units.mk0 gaussianFiveSkew
    (isPureWeilQNumber_ne_zero isPureWeilQNumber_gaussianFive_family.2.2.1)
/-- Unit lift of $3 + 2 i$ in $\mathbb{C}^\times$. -/
noncomputable def gaussianThirteenUnitPlus : ℂˣ :=
  Units.mk0 gaussianThirteenPlus
    (isPureWeilQNumber_ne_zero isPureWeilQNumber_gaussianThirteen_family.1)
/-- Unit lift of $3 - 2 i$ in $\mathbb{C}^\times$. -/
noncomputable def gaussianThirteenUnitMinus : ℂˣ :=
  Units.mk0 gaussianThirteenMinus
    (isPureWeilQNumber_ne_zero isPureWeilQNumber_gaussianThirteen_family.2.1)
/-- Closed weight-$1$ Gaussian split Satake triple $(2 + i, 2 - i, -2 + i)$ at $q_w = 5$. -/
noncomputable def gaussianFiveWeightOneTriple : Fin 3 → ℂˣ :=
  ![gaussianFiveUnitPlus, gaussianFiveUnitMinus, gaussianFiveUnitSkew]
/-- Closed conjugate-self-dual weight-$2$ Gaussian triple $(3 + 4 i, 3 - 4 i, 5)$ at $q_w = 5$. -/
noncomputable def gaussianFiveWeightTwoTriple : Fin 3 → ℂˣ :=
  ![gaussianFiveUnitPlus ^ 2, gaussianFiveUnitMinus ^ 2, residueCardUnit 5 (Nat.le_add_right 2 3)]
/-- Closed conjugate-self-dual weight-$2$ Gaussian triple $(5 + 12 i, 5 - 12 i, -13)$ at $13$. -/
noncomputable def gaussianThirteenWeightTwoTriple : Fin 3 → ℂˣ :=
  ![gaussianThirteenUnitPlus ^ 2, gaussianThirteenUnitMinus ^ 2,
    -(residueCardUnit 13 (Nat.le_add_right 2 11))]
/-- Closed rational non-tempered Arthur/Eisenstein split Satake triple $(25, 5, 1)$ at $q_w = 5$. -/
def arthurFiveRationalTriple : Fin 3 → ℚˣ :=
  ![Units.mk0 25 (by norm_num), Units.mk0 5 (by norm_num), 1]
/-- Closed rational non-tempered Arthur/Eisenstein split Satake triple $(169, 13, 1)$ at $13$. -/
def arthurThirteenRationalTriple : Fin 3 → ℚˣ :=
  ![Units.mk0 169 (by norm_num), Units.mk0 13 (by norm_num), 1]
/-- Complex Arthur/Eisenstein split Satake triple $(q_w^2, q_w, 1)$ for $2 \le q_w$. -/
noncomputable def arthurNontemperedTriple (q_w : ℕ) (hq : 2 ≤ q_w) : Fin 3 → ℂˣ :=
  ![residueCardUnit q_w hq ^ 2, residueCardUnit q_w hq, 1]
/-- Closed `SplitSatakeConfiguration` over $\mathbb{C}$ at $q_w = 5$, weight $2$. -/
noncomputable def gaussianFiveConfig : SplitSatakeConfiguration ℂ :=
  ⟨5, 2, gaussianFiveWeightTwoTriple⟩
/-- Closed `SplitSatakeConfiguration` over $\mathbb{C}$ at $q_w = 13$, weight $2$. -/
noncomputable def gaussianThirteenConfig : SplitSatakeConfiguration ℂ :=
  ⟨13, 2, gaussianThirteenWeightTwoTriple⟩
/-- Closed `SplitSatakeConfiguration` over $\mathbb{Q}$ at $q_w = 5$ for the Arthur triple. -/
def rationalFiveArthurConfig : SplitSatakeConfiguration ℚ := ⟨5, 2, arthurFiveRationalTriple⟩
/-- Closed Klingen subregular `InertiaMonodromyPair` over $\mathbb{Q}$ with conductor $1$. -/
def klingenSubregularPairRat : InertiaMonodromyPair ℚ := ⟨1, subregularNilpotentMat ℚ⟩
/-- Closed Steinberg Iwahori `InertiaMonodromyPair` over $\mathbb{Q}$ with conductor $2$. -/
def steinbergPrincipalPairRat : InertiaMonodromyPair ℚ := ⟨1, steinbergPrincipalMat ℚ⟩
/-- Closed transposition-ramified `InertiaMonodromyPair` over $\mathbb{Q}$ with conductor $1$. -/
def ramifiedSwapPairRat : InertiaMonodromyPair ℚ := ⟨swap01InertiaGL ℚ, 0⟩
/-- Concrete $\mathbb{N}$-indexed inertia family ramified solely at $v = 0$. -/
def ramifiedAtZeroInertia (v : ℕ) : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  if v = 0 then swap01InertiaGL ℚ else 1
/-- Concrete $\mathbb{N}$-indexed monodromy family unipotently ramified solely at $v = 1$. -/
def ramifiedAtOneMonodromy (v : ℕ) : Matrix (Fin 3) (Fin 3) ℚ :=
  if v = 1 then subregularNilpotentMat ℚ else 0
private theorem gaussian_mul_conj (a b c : ℂ) (h : a ^ 2 + b ^ 2 = c) :
    (a + b * Complex.I) * (a - b * Complex.I) = c := by
  have h1 : (a + b * Complex.I) * (a - b * Complex.I) = a ^ 2 - b ^ 2 * Complex.I ^ 2 := by ring
  rw [h1, Complex.I_sq, ← h]
  ring
/-- Ground norm identities for the five explicit Gaussian unit lifts in $\mathbb{C}^\times$. -/
theorem gaussian_units_norm_ground :
    ((gaussianFiveUnitPlus * gaussianFiveUnitMinus : ℂˣ) : ℂ) = 5 ∧
      (gaussianFiveUnitSkew : ℂ) = gaussianFiveSkew ∧
      ((gaussianThirteenUnitPlus * gaussianThirteenUnitMinus : ℂˣ) : ℂ) = 13 := by
  refine ⟨?_, rfl, gaussian_mul_conj 3 2 13 (by norm_num)⟩
  change (2 + Complex.I) * (2 - Complex.I) = 5
  simpa using gaussian_mul_conj 2 1 5 (by norm_num)
/-- Ground purity verification for the closed Gaussian split Satake triples at $q_w = 5, 13$. -/
theorem isPureSplitSatakeTriple_gaussian_family :
    IsPureSplitSatakeTriple 5 1 gaussianFiveWeightOneTriple ∧
      IsPureSplitSatakeTriple 5 2 gaussianFiveWeightTwoTriple ∧
      IsPureSplitSatakeTriple 13 2 gaussianThirteenWeightTwoTriple := by
  rcases isPureWeilQNumber_gaussianFive_family with ⟨h5p, h5m, h5s, _⟩
  rcases isPureWeilQNumber_gaussianThirteen_family with ⟨h13p, h13m, _⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact h5p
    · exact h5m
    · exact h5s
  · fin_cases i
    · simpa [gaussianFiveWeightTwoTriple, gaussianFiveUnitPlus] using isPureWeilQNumber_pow h5p 2
    · simpa [gaussianFiveWeightTwoTriple, gaussianFiveUnitMinus] using isPureWeilQNumber_pow h5m 2
    · exact ⟨by decide, by
        change (5 : ℂ) * star (5 : ℂ) = (5 : ℂ) ^ (2 : ℤ)
        rw [star_ofNat, zpow_two]⟩
  · fin_cases i
    · simpa [gaussianThirteenWeightTwoTriple, gaussianThirteenUnitPlus] using
        isPureWeilQNumber_pow h13p 2
    · simpa [gaussianThirteenWeightTwoTriple, gaussianThirteenUnitMinus] using
        isPureWeilQNumber_pow h13m 2
    · exact ⟨by decide, by
        change (-(13 : ℂ)) * star (-(13 : ℂ)) = (13 : ℂ) ^ (2 : ℤ)
        rw [star_neg, star_ofNat, neg_mul_neg, zpow_two]⟩
/-- Single-conclusion ground producer for `IsPureSplitSatakeTriple` at $q_w = 5$, weight $2$. -/
theorem isPureSplitSatakeTriple_gaussianFiveWeightTwo :
    IsPureSplitSatakeTriple 5 2 gaussianFiveWeightTwoTriple :=
  isPureSplitSatakeTriple_gaussian_family.2.1
private theorem gaussianThirteenWeightTwo_coords :
    (gaussianThirteenWeightTwoTriple 0 : ℂ) = 5 + 12 * Complex.I ∧
      (gaussianThirteenWeightTwoTriple 1 : ℂ) = 5 - 12 * Complex.I ∧
      (gaussianThirteenWeightTwoTriple 2 : ℂ) = -13 :=
  ⟨gaussian_sq_eval 3 2 5 12 (by norm_num) (by norm_num),
   gaussian_sub_sq_eval 3 2 5 12 (by norm_num) (by norm_num), rfl⟩
/-- Ground evaluations of Satake invariants and `sphericalHeckeEigen1` on
`gaussianFiveWeightTwoTriple`. -/
theorem satake_invariants_gaussianFiveWeightTwo : satakeElemSym1 gaussianFiveWeightTwoTriple = 11 ∧
      satakeElemSym2 gaussianFiveWeightTwoTriple = 55 ∧
      (satakeElemSym3 gaussianFiveWeightTwoTriple : ℂ) = 125 ∧
      sphericalHeckeEigen1 5 gaussianFiveWeightTwoTriple = 55 := by
  have h0 : (gaussianFiveWeightTwoTriple 0 : ℂ) = 3 + 4 * Complex.I :=
    isPureWeilQNumber_gaussianThirteen_family.2.2
  have h1 : (gaussianFiveWeightTwoTriple 1 : ℂ) = 3 - 4 * Complex.I := by
    change (2 - Complex.I) ^ 2 = 3 - 4 * Complex.I
    simpa using gaussian_sub_sq_eval 2 1 3 4 (by norm_num) (by norm_num)
  have h2 : (gaussianFiveWeightTwoTriple 2 : ℂ) = 5 := rfl
  have hp : (3 + 4 * Complex.I) * (3 - 4 * Complex.I) = 25 :=
    gaussian_mul_conj 3 4 25 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [satakeElemSym1, h0, h1, h2]
    ring
  · rw [satakeElemSym2, h0, h1, h2, hp]
    ring
  · rw [satakeElemSym3_val, h0, h1, h2, hp]
    norm_num
  · rw [sphericalHeckeEigen1, satakeElemSym1, h0, h1, h2]
    ring
/-- Ground evaluations of `sphericalHeckeEigen2`, `sphericalHeckeEigen3`, `configHeckeTrace`,
and `satakeCubicPoly` at $q_w = 5$ and $q_w = 13$. -/
theorem hecke_and_cubic_ground_evaluations :
    sphericalHeckeEigen2 5 gaussianFiveWeightTwoTriple = 275 ∧
      (sphericalHeckeEigen3 gaussianFiveWeightTwoTriple : ℂ) = 125 ∧
      configHeckeTrace gaussianFiveConfig = 55 ∧
      (satakeCubicPoly gaussianThirteenWeightTwoTriple).eval 0 = 2197 := by
  rcases satake_invariants_gaussianFiveWeightTwo with ⟨_, he2, he3, hT1⟩
  rcases gaussianThirteenWeightTwo_coords with ⟨h0, h1, h2⟩
  have hp : (5 + 12 * Complex.I) * (5 - 12 * Complex.I) = 169 :=
    gaussian_mul_conj 5 12 169 (by norm_num)
  refine ⟨?_, he3, hT1, ?_⟩
  · rw [sphericalHeckeEigen2, he2]
    norm_num
  · rw [satakeCubicPoly_eval, satakeElemSym3_val, h0, h1, h2, hp]
    ring
/-- Closed rational ground evaluations for `arthurFiveRationalTriple`,
`arthurThirteenRationalTriple`, `rationalFiveArthurConfig`, `satakeEulerPoly`, and
`satakeNewtonSum`. -/
theorem rational_arthur_ground_evaluations :
    (satakeEulerPoly arthurFiveRationalTriple).eval (-1) = 312 ∧
      satakeNewtonSum arthurFiveRationalTriple 2 = 651 ∧
      satakeElemSym1 arthurThirteenRationalTriple = 183 ∧
      configHeckeTrace rationalFiveArthurConfig = 155 := by
  have h50 : (arthurFiveRationalTriple 0 : ℚ) = 25 := rfl
  have h51 : (arthurFiveRationalTriple 1 : ℚ) = 5 := rfl
  have h52 : (arthurFiveRationalTriple 2 : ℚ) = 1 := rfl
  have h13 : (arthurThirteenRationalTriple 0 : ℚ) = 169 ∧
      (arthurThirteenRationalTriple 1 : ℚ) = 13 ∧
      (arthurThirteenRationalTriple 2 : ℚ) = 1 := ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [satakeEulerPoly, h50, h51, h52, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  · rw [satakeNewtonSum, h50, h51, h52]
    norm_num
  · rw [satakeElemSym1, h13.1, h13.2.1, h13.2.2]
    norm_num
  · change (5 : ℚ) * ((arthurFiveRationalTriple 0 : ℚ) + (arthurFiveRationalTriple 1 : ℚ) +
      (arthurFiveRationalTriple 2 : ℚ)) = 155
    rw [h50, h51, h52]
    norm_num
/-- Closed ground evaluations for `splitPolarizedDual`, `weilConjugateDualPartner`,
`monodromyScaledEigen`, `arthurNontemperedTriple`, and `gaussianThirteenConfig`. -/
theorem polarized_dual_and_partner_ground :
    splitPolarizedDual 5 (Nat.le_add_right 2 3) 2 (starRingEnd ℂ)
        gaussianFiveWeightTwoTriple = gaussianFiveWeightTwoTriple ∧
      weilConjugateDualPartner 5 1 gaussianFiveUnitPlus = gaussianFivePlus ∧
      monodromyScaledEigen 5 gaussianFivePlus 2 = 25 * gaussianFivePlus ∧
      satakeElemSym1 (arthurNontemperedTriple 5 (Nat.le_add_right 2 3)) +
        configHeckeTrace gaussianThirteenConfig = -8 := by
  rcases gaussianThirteenWeightTwo_coords with ⟨h0, h1, h2⟩
  refine ⟨(isPureSplitSatakeTriple_iff_self_dual (Nat.le_add_right 2 3) 2
      gaussianFiveWeightTwoTriple).mp isPureSplitSatakeTriple_gaussianFiveWeightTwo,
    (isPureWeilQNumber_iff_partner (Nat.le_add_right 2 3) 1
      gaussianFiveUnitPlus).mp isPureWeilQNumber_gaussianFivePlus, ?_, ?_⟩
  · simp only [monodromyScaledEigen]
    norm_num
  · have harth : satakeElemSym1 (arthurNontemperedTriple 5 (Nat.le_add_right 2 3)) = 31 := by
      rw [satakeElemSym1]
      change (5 : ℂ) ^ 2 + (5 : ℂ) + 1 = 31
      norm_num
    have hcfg : configHeckeTrace gaussianThirteenConfig = -39 := by
      rw [configHeckeTrace, sphericalHeckeEigen1, satakeElemSym1]
      change (13 : ℂ) * ((gaussianThirteenWeightTwoTriple 0 : ℂ) +
        (gaussianThirteenWeightTwoTriple 1 : ℂ) + (gaussianThirteenWeightTwoTriple 2 : ℂ)) = -39
      rw [h0, h1, h2]
      ring
    rw [harth, hcfg]
    norm_num
/-- Single-conclusion ground producer for `IsPolarizedReciprocalPair`. -/
theorem isPolarizedReciprocalPair_gaussianFive :
    IsPolarizedReciprocalPair (residueCardUnit 5 (Nat.le_add_right 2 3)) 2 (starRingEnd ℂ)
      gaussianFiveWeightTwoTriple gaussianFiveWeightTwoTriple := by
  intro i
  have hself := polarized_dual_and_partner_ground.1
  rw [splitPolarizedDual] at hself
  exact (congrArg (fun f : Fin 3 → ℂˣ ↦ f i) hself).symm
/-- Ground evaluation confirming `conjugateDualSatake` preserves `gaussianFiveWeightTwoTriple`. -/
theorem conjugateDualSatake_gaussianFive_self :
    conjugateDualSatake (residueCardUnit 5 (Nat.le_add_right 2 3)) 2 (starRingEnd ℂ)
      gaussianFiveWeightTwoTriple = gaussianFiveWeightTwoTriple :=
  polarized_dual_and_partner_ground.1
/-- Closed ground evaluations of `pairConductor` and `permInertiaGL` over $\mathbb{Q}$. -/
theorem inertia_monodromy_ground_rat : pairConductor klingenSubregularPairRat = 1 ∧
      pairConductor steinbergPrincipalPairRat = 2 ∧ pairConductor ramifiedSwapPairRat = 1 ∧
      artinSwanConductor (permInertiaGL ℚ (Equiv.swap 0 1 * Equiv.swap 1 2)) 0 = 2 :=
  ⟨artinSwanConductor_subregular, artinSwanConductor_steinberg,
    artinSwanConductor_swap01_zero.2, artinSwanConductor_cyclic_zero.2⟩
/-- Closed ground evaluations of `inertiaFixedDim` and `monodromyFixedRangeDim` over
$\mathbb{Q}$. -/
theorem inertia_dimensions_ground_rat : inertiaFixedDim (swap01InertiaGL ℚ) = 2 ∧
      inertiaFixedDim (cyclicInertiaGL ℚ) = 1 ∧
      monodromyFixedRangeDim (1 : Matrix.GeneralLinearGroup (Fin 3) ℚ)
        (steinbergPrincipalMat ℚ) = 2 := by
  refine ⟨artinSwanConductor_swap01_zero.1, artinSwanConductor_cyclic_zero.1, ?_⟩
  have hcond : artinSwanConductor (1 : Matrix.GeneralLinearGroup (Fin 3) ℚ)
      (steinbergPrincipalMat ℚ) = 2 := artinSwanConductor_steinberg
  have hd : inertiaFixedDim (1 : Matrix.GeneralLinearGroup (Fin 3) ℚ) = 3 :=
    (inertiaFixedDim_eq_three_iff 1).mpr rfl
  have hsum := artinSwanConductor_add_inertiaFixedDim
    (1 : Matrix.GeneralLinearGroup (Fin 3) ℚ) (steinbergPrincipalMat ℚ)
  rw [hcond, hd] at hsum
  omega
/-- Ground evaluations of `monodromyRestrictedMap`, `monodromyFixedEndo`, and
`inertiaFixedSubspace` on explicit basis vectors in $\mathbb{Q}^3$. -/
theorem monodromy_operator_ground_apply_rat :
    ![(1 : ℚ), 1, 0] ∈ inertiaFixedSubspace (swap01InertiaGL ℚ) ∧
      monodromyRestrictedMap (1 : Matrix.GeneralLinearGroup (Fin 3) ℚ)
        (subregularNilpotentMat ℚ) ⟨![0, 1, 0], by simp [inertiaFixedSubspace_one]⟩ 0 = 1 ∧
      ((monodromyFixedEndo (1 : Matrix.GeneralLinearGroup (Fin 3) ℚ)
        (subregularNilpotentMat ℚ) (by simp [Units.val_one])
        ⟨![0, 1, 0], by simp [inertiaFixedSubspace_one]⟩ :
          ↥(inertiaFixedSubspace (1 : Matrix.GeneralLinearGroup (Fin 3) ℚ))).1) 0 = 1 := by
  refine ⟨?_, congrFun (subregularNilpotentMat_mulVec (![0, 1, 0] : Fin 3 → ℚ)) 0,
    congrFun (subregularNilpotentMat_mulVec (![0, 1, 0] : Fin 3 → ℚ)) 0⟩
  rw [mem_inertiaFixedSubspace_iff, swap01InertiaGL_mulVec]
  exact vec3_ext rfl rfl rfl
/-- Single-conclusion ground producer for `IsCommutingInertiaMonodromy` over $\mathbb{Q}$. -/
theorem isCommutingInertiaMonodromy_klingen_rat :
    IsCommutingInertiaMonodromy (1 : Matrix.GeneralLinearGroup (Fin 3) ℚ)
      (subregularNilpotentMat ℚ) := subregular_and_steinberg_commuting.1
/-- Single-conclusion ground producer for `IsUnramifiedOutside` outside `{0, 1}`. -/
theorem isUnramifiedOutside_zero_one_rat :
    IsUnramifiedOutside ({0, 1} : Finset ℕ) ramifiedAtZeroInertia ramifiedAtOneMonodromy := by
  rw [isUnramifiedOutside_iff]
  intro v hv
  have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h])
  have hv1 : v ≠ 1 := fun h ↦ hv (by simp [h])
  simp [ramifiedAtZeroInertia, ramifiedAtOneMonodromy, hv0, hv1]
/-- **Sharpness 1 (`sharp_unipotent_monodromy_nonzero_conductor`)**: trivial inertia
$I_{\mathrm{op}} = 1$ with subregular monodromy $N = E_{0,1}$ has conductor $1 \ne 0$. -/
theorem sharp_unipotent_monodromy_nonzero_conductor {K : Type*} [Field K] :
    IsCommutingInertiaMonodromy (1 : Matrix.GeneralLinearGroup (Fin 3) K)
        (subregularNilpotentMat K) ∧ artinSwanConductor (1 : Matrix.GeneralLinearGroup (Fin 3) K)
        (subregularNilpotentMat K) = 1 ∧
      artinSwanConductor (1 : Matrix.GeneralLinearGroup (Fin 3) K)
        (subregularNilpotentMat K) ≠ 0 := by
  refine ⟨subregular_and_steinberg_commuting.1, artinSwanConductor_subregular, ?_⟩
  rw [artinSwanConductor_subregular]
  exact Nat.one_ne_zero
/-- **Sharpness 2 (`sharp_nontrivial_inertia_nonzero_conductor`)**: non-trivial inertia
$I_{\mathrm{op}} \ne 1$ with $N = 0$ forces $f(I_{\mathrm{op}}, 0) \ge 1$. -/
theorem sharp_nontrivial_inertia_nonzero_conductor {K : Type*} [Field K]
    {I_op : Matrix.GeneralLinearGroup (Fin 3) K} (hI : I_op ≠ 1) : 1 ≤ artinSwanConductor I_op 0 ∧
      artinSwanConductor I_op 0 ≠ 0 ∧ swap01InertiaGL K ≠ 1 := by
  refine ⟨one_le_artinSwanConductor_of_ne_one hI 0, ?_, ?_⟩
  · have hpos := one_le_artinSwanConductor_of_ne_one hI 0
    omega
  · intro hswap
    have hc := artinSwanConductor_swap01_zero (K := K).2
    rw [hswap, artinSwanConductor_one_zero] at hc
    exact Nat.zero_ne_one hc
/-- **Sharpness 3 (`sharp_arthur_violates_ramanujan_and_purity`)**: for $q_w \ge 3$ and $w_0 = 2$,
the Arthur triple $(q_w^2, q_w, 1)$ violates weight-$2$ purity and exceeds $9 q_w^2$. -/
theorem sharp_arthur_violates_ramanujan_and_purity {q_w : ℕ} (hq : 3 ≤ q_w) :
    let hq2 : 2 ≤ q_w := Nat.le_of_succ_le hq
    ¬ IsPureWeilQNumber q_w 2 (arthurNontemperedTriple q_w hq2 0 : ℂ) ∧
      ¬ IsPureSplitSatakeTriple q_w 2 (arthurNontemperedTriple q_w hq2) ∧
      9 * (q_w : ℝ) ^ (2 : ℤ) <
        Complex.normSq (satakeElemSym1 (arthurNontemperedTriple q_w hq2)) := by
  intro hq2
  have hpure4 : IsPureWeilQNumber q_w 4 (arthurNontemperedTriple q_w hq2 0 : ℂ) := by
    refine ⟨hq2, ?_⟩
    change ((q_w : ℂ) ^ 2) * star ((q_w : ℂ) ^ 2) = (q_w : ℂ) ^ (4 : ℤ)
    rw [star_pow, star_natCast]
    norm_cast
    ring
  have hnot0 : ¬ IsPureWeilQNumber q_w 2 (arthurNontemperedTriple q_w hq2 0 : ℂ) := fun hp2 ↦ by
    have hw := isPureWeilQNumber_weight_unique hp2 hpure4
    omega
  refine ⟨hnot0, fun hall ↦ hnot0 (hall 0), ?_⟩
  have htr : satakeElemSym1 (arthurNontemperedTriple q_w hq2) =
      (((q_w : ℝ) ^ 2 + (q_w : ℝ) + 1 : ℝ) : ℂ) := by
    rw [satakeElemSym1]
    change (q_w : ℂ) ^ 2 + (q_w : ℂ) + 1 = (((q_w : ℝ) ^ 2 + (q_w : ℝ) + 1 : ℝ) : ℂ)
    push_cast
    ring
  rw [htr, Complex.normSq_ofReal, zpow_two]
  have hqr : (3 : ℝ) ≤ (q_w : ℝ) := by exact_mod_cast hq
  nlinarith
/-- **Sharpness 4 (`sharp_wrong_monodromy_shift_breaks_graded_purity`)**: scaling a weight-$w_0$
pure Weil $q_w$-number by $q_w$ never remains pure of unshifted weight $w_0$. -/
theorem sharp_wrong_monodromy_shift_breaks_graded_purity {q_w : ℕ} {w₀ : ℤ} {z : ℂ}
    (h : IsPureWeilQNumber q_w w₀ z) : ¬ IsPureWeilQNumber q_w w₀ ((q_w : ℂ) * z) := by
  intro hwrong
  have hwt := isPureWeilQNumber_weight_unique hwrong (isPureWeilQNumber_tate_scale h)
  omega
/-- **Sharpness 5 (`sharp_ramanujan_strict_distinct_gaussian_roots`)**: for the pure weight-$1$
Gaussian triple $(2 + i, 2 - i, -2 + i)$ at $q_w = 5$, $|e_1|^2 = 5 < 45 = 9 \cdot 5^1$. -/
theorem sharp_ramanujan_strict_distinct_gaussian_roots :
    Complex.normSq (satakeElemSym1 gaussianFiveWeightOneTriple) = 5 ∧
      Complex.normSq (satakeElemSym1 gaussianFiveWeightOneTriple) < 9 * (5 : ℝ) ^ (1 : ℤ) := by
  have hsum : satakeElemSym1 gaussianFiveWeightOneTriple = gaussianFivePlus := by
    rw [satakeElemSym1, gaussianFivePlus]
    change (2 + Complex.I) + (2 - Complex.I) + (-2 + Complex.I) = 2 + Complex.I
    ring
  have hsq : Complex.normSq gaussianFivePlus = 5 := by
    simpa using isPureWeilQNumber_normSq isPureWeilQNumber_gaussianFivePlus
  rw [hsum, hsq]
  exact ⟨rfl, by norm_num⟩
end NumberTheory.Automorphic.SplitSatakeHecke
