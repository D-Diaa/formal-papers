/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelMaassBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelMaassShimura
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelNearlyBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSturmBound

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sturm--Shimura Holomorphic Projection, Shimura Decomposition, and Odd-Prime Integrality

Builds on `SiegelNearlyBase` to establish the main structure, projection, finiteness, and
integrality theorems for degree-$2$ nearly holomorphic Siegel modular forms, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact algebraic Sturm--Shimura holomorphic projection $\mathrm{HolProj}_k : N_k^r \to M_k$**:
   defines `nearlyHolSturmProj K k`, proves retraction $\mathrm{HolProj}_k(C(f)) = f$, explicit
   degree-$1$ formulas, the three genus-$2$ integration-by-parts identities for
   $\theta_0, \theta_1, \theta_2$, and unconditional annihilation
   $\mathrm{HolProj}_k(\delta_{k - 2}(F)) = 0$ and $\mathrm{HolProj}_k(\delta_{k - 2j}^{(j)}(F))
   = 0$ for all $j \ge 1$.
2. **Canonical Shimura direct-sum decomposition $N_{k,\mathrm{MS}}^r = \bigoplus_{j=0}^r
   \delta_{k - 2j}^{(j)}(M_{k - 2j})$**: proves `DirectSum.IsInternal`, constructs the linear
   equivalence `nearlyHolShimuraEquiv`, and proves exact agreement of its $j = 0$ projection with
   `nearlyHolSturmProj`.
3. **Orthogonal holomorphic projection and Petersson inner product preservation**: constructs
   `nearlyHolOrthoProj`, proving inner-product preservation against cusp forms, uniqueness,
   idempotence, and Bessel contraction, together with concrete Petersson preservation and
   uniqueness for `SiegelPeterssonSpace.peterssonInner`.
4. **Finite-dimensionality and odd-prime $\ell \ge 11$ integrality**: proves the Sturm-box
   dimension bound $\dim_K N_{k,\mathrm{MS}}^r \le (r + 1) \cdot 5 (B + 1)^3$, cleared-denominator
   $\mathbb{Z}$-integrality under `nearlyHolProjDenom k r`, $\mathbb{Z}_{(\ell)}$-integrality at
   primes $\ell \ge 11$, concrete ground instance ($\ell = 11, k = 6$), and sharpness
   counterexamples ($k = 3$ Sturm pole, $k = 2, r = 1$ depth exceeding weight, and
   $\ell = 11, k = 14$ actual $1/11$ pole).

## References

* G. Shimura, *On a class of nearly holomorphic automorphic forms*, Ann. of Math. (2) **123**
  (1986), 347--406.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Mathematical Surveys and
  Monographs **82**, American Mathematical Society, Providence, RI, 2000, Chapters III--V.
* J. Sturm, *Projections of $C^\infty$ automorphic forms*, Bull. Amer. Math. Soc. (N.S.) **2**
  (1980), 435--439.
-/

public section

noncomputable section

open Complex Finset Matrix MvPolynomial
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open scoped BigOperators InnerProductSpace

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

private lemma nearlyHol_fin3_elim {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (i : Fin 3) : P i := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma nearlyHol_finsupp_deg_eq (d : Fin 3 →₀ ℕ) :
    d.sum (fun _ e ↦ e) = d 0 + d 1 + d 2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]

private lemma nearlyHol_eval_smul {K : Type*} [CommRing K] (v : Fin 3 → K) (c : K)
    (P : NearlyHolModePoly K) :
    MvPolynomial.eval v (c • P) = c * MvPolynomial.eval v P := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]

/-! ### 1. Algebraic Sturm--Shimura Holomorphic Projection $\mathrm{HolProj}_k : N_k^r \to M_k$ -/

section SturmHolomorphicProjection

/-- Sturm multiplier of the monomial $u_0^a u_1^b u_2^c$ at Fourier index $T \in \Lambda_2^+$. -/
@[expose]
def nearlyHolSturmWeight (K : Type*) [Field K] (k : K)
    (d : Fin 3 →₀ ℕ) (T : HalfIntSym2Pos) : K :=
  let deg := d 0 + d 1 + d 2
  (nearlyHolSturmDenom K k deg)⁻¹ *
    MvPolynomial.eval ![(T.n : K), (T.r : K), (T.m : K)]
      (nearlyHolSturmPoly K (2 * k - 2 * (deg : K) - 3) (d 0) (d 1) (d 2))

/-- **Algebraic Sturm--Shimura Holomorphic Projection $\mathrm{HolProj}_k : N_k^r \to M_k$** on
formal nearly holomorphic genus-$2$ expansions `MaassShimPoly K`. -/
@[expose]
def nearlyHolSturmProj (K : Type*) [Field K] (k : K) :
    MaassShimPoly K →ₗ[K] SiegelQExp K where
  toFun F := ⟨fun T ↦ ∑ d ∈ F.support, nearlyHolSturmWeight K k d T * (F.coeff d).coeff T⟩
  map_add' F G := by
    classical
    ext T
    change ∑ d ∈ (F + G).support, nearlyHolSturmWeight K k d T * ((F + G).coeff d).coeff T =
      (∑ d ∈ F.support, nearlyHolSturmWeight K k d T * (F.coeff d).coeff T) +
      (∑ d ∈ G.support, nearlyHolSturmWeight K k d T * (G.coeff d).coeff T)
    have hL : ∑ d ∈ (F + G).support, nearlyHolSturmWeight K k d T * ((F + G).coeff d).coeff T =
        ∑ d ∈ F.support ∪ G.support,
          nearlyHolSturmWeight K k d T * ((F + G).coeff d).coeff T :=
      Finset.sum_subset MvPolynomial.support_add fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, SiegelQExp.coeff_zero, mul_zero]
    have hF : ∑ d ∈ F.support, nearlyHolSturmWeight K k d T * (F.coeff d).coeff T =
        ∑ d ∈ F.support ∪ G.support, nearlyHolSturmWeight K k d T * (F.coeff d).coeff T :=
      Finset.sum_subset Finset.subset_union_left fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, SiegelQExp.coeff_zero, mul_zero]
    have hG : ∑ d ∈ G.support, nearlyHolSturmWeight K k d T * (G.coeff d).coeff T =
        ∑ d ∈ F.support ∪ G.support, nearlyHolSturmWeight K k d T * (G.coeff d).coeff T :=
      Finset.sum_subset Finset.subset_union_right fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, SiegelQExp.coeff_zero, mul_zero]
    rw [hL, hF, hG, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, SiegelQExp.coeff_add, mul_add]
  map_smul' c F := by
    ext T
    change ∑ d ∈ (c • F).support, nearlyHolSturmWeight K k d T * ((c • F).coeff d).coeff T =
      c * ∑ d ∈ F.support, nearlyHolSturmWeight K k d T * (F.coeff d).coeff T
    have hsub : (c • F).support ⊆ F.support := fun d hd ↦
      MvPolynomial.mem_support_iff.mpr fun h0 ↦
        (MvPolynomial.mem_support_iff.mp hd) (by rw [maassShim_coeff_smul, h0, smul_zero])
    rw [Finset.sum_subset hsub (fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, SiegelQExp.coeff_zero, mul_zero]),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [maassShim_coeff_smul, SiegelQExp.coeff_smul]; ring

/-- Coefficient formula for `nearlyHolSturmProj` on a monomial $f \cdot u^d$. -/
theorem nearlyHol_sturmProj_monomial {K : Type*} [Field K] (k : K)
    (d : Fin 3 →₀ ℕ) (f : SiegelQExp K) (T : HalfIntSym2Pos) :
    (nearlyHolSturmProj K k (MvPolynomial.monomial d f)).coeff T =
      nearlyHolSturmWeight K k d T * f.coeff T := by
  change ∑ s ∈ (MvPolynomial.monomial d f).support,
      nearlyHolSturmWeight K k s T * ((MvPolynomial.monomial d f).coeff s).coeff T = _
  by_cases hf : f = 0
  · subst hf; simp
  · classical
    rw [MvPolynomial.support_monomial]
    simp [hf, MvPolynomial.coeff_monomial]

/-- Retraction property: `nearlyHolSturmProj K k` acts as the identity on holomorphic
$q$-expansions (`maassShimHolEmbed`). -/
@[simp]
theorem nearlyHol_sturmProj_holEmbed {K : Type*} [Field K] (k : K)
    (f : SiegelQExp K) :
    nearlyHolSturmProj K k (maassShimHolEmbed K f) = f := by
  ext T
  rw [maassShim_holEmbed_apply, ← MvPolynomial.monomial_zero', nearlyHol_sturmProj_monomial]
  unfold nearlyHolSturmWeight
  simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero, nearlyHol_sturmDenom_zero, inv_one,
    nearlyHol_sturmPoly_zero, map_one, one_mul]

/-- Explicit degree-$1$ Sturm holomorphic projections of $u_0 f, u_1 f, u_2 f$ when $k \ne 3$ and
$2k \ne 5$. -/
theorem nearlyHol_sturmProj_deg1 {K : Type*} [Field K] [CharZero K] {k : K}
    (hk3 : k - 3 ≠ 0) (hk5 : 2 * k - 5 ≠ 0) (f : SiegelQExp K) (T : HalfIntSym2Pos) :
    (nearlyHolSturmProj K k (MvPolynomial.X 0 * maassShimHolEmbed K f)).coeff T =
        (T.n : K) / (k - 3) * f.coeff T ∧
      (nearlyHolSturmProj K k (MvPolynomial.X 1 * maassShimHolEmbed K f)).coeff T =
        (T.r : K) / (2 * (k - 3)) * f.coeff T ∧
      (nearlyHolSturmProj K k (MvPolynomial.X 2 * maassShimHolEmbed K f)).coeff T =
        (T.m : K) / (k - 3) * f.coeff T := by
  have hXF : ∀ i : Fin 3, MvPolynomial.X i * maassShimHolEmbed K f =
      MvPolynomial.monomial (Finsupp.single i 1) f := fun i ↦ by
    rw [maassShim_holEmbed_apply, mul_comm, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  have hden : nearlyHolSturmDenom K k 1 = (2 * k - 5) * (2 * (k - 3)) := by
    rw [nearlyHol_sturmDenom_succ, nearlyHol_sturmDenom_zero, one_mul]; push_cast; ring
  have h25 : 2 * k - 2 * (1 : K) - 3 = 2 * k - 5 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hXF 0, nearlyHol_sturmProj_monomial]; unfold nearlyHolSturmWeight
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), add_zero, hden, Nat.cast_one, h25,
      (nearlyHol_sturmPoly_deg1 _).1, nearlyHol_eval_smul, MvPolynomial.eval_X,
      Matrix.cons_val_zero]; field_simp [hk3, hk5]
  · rw [hXF 1, nearlyHol_sturmProj_monomial]; unfold nearlyHolSturmWeight
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), zero_add, add_zero, hden,
      Nat.cast_one, h25, (nearlyHol_sturmPoly_deg1 _).2.1, nearlyHol_eval_smul,
      MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hk3, hk5]
  · rw [hXF 2, nearlyHol_sturmProj_monomial]; unfold nearlyHolSturmWeight
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), zero_add, hden, Nat.cast_one, h25,
      (nearlyHol_sturmPoly_deg1 _).2.2, nearlyHol_eval_smul, MvPolynomial.eval_X,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp [hk3, hk5]

private lemma nearlyHol_sturmProj_theta_monomial {K : Type*} [Field K] [CharZero K] {k : K}
    (d : Fin 3 →₀ ℕ) (f : SiegelQExp K)
    (hden : nearlyHolSturmDenom K k (d 0 + d 1 + d 2 + 1) ≠ 0) :
    nearlyHolSturmProj K k (maassShimTheta0 K (MvPolynomial.monomial d f)) =
        (k - 3) • nearlyHolSturmProj K k (MvPolynomial.X 0 * MvPolynomial.monomial d f) ∧
      nearlyHolSturmProj K k (maassShimTheta1 K (MvPolynomial.monomial d f)) =
        (2 * (k - 3)) • nearlyHolSturmProj K k (MvPolynomial.X 1 * MvPolynomial.monomial d f) ∧
      nearlyHolSturmProj K k (maassShimTheta2 K (MvPolynomial.monomial d f)) =
        (k - 3) • nearlyHolSturmProj K k (MvPolynomial.X 2 * MvPolynomial.monomial d f) := by
  set a := d 0; set b := d 1; set c := d 2; set deg := a + b + c
  have hprod_mon : ∀ (p q r : ℕ) (g : SiegelQExp K),
      maassShimHolEmbed K g *
        (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ q * MvPolynomial.X 2 ^ r) =
      MvPolynomial.monomial (Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r) g := by
    intro p q r g
    rw [maassShim_holEmbed_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one, mul_one]
  have hmon_eq : MvPolynomial.monomial d f =
      maassShimHolEmbed K f *
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c) := by
    rw [hprod_mon]
    exact congrArg (fun s ↦ MvPolynomial.monomial s f)
      (Finsupp.ext (nearlyHol_fin3_elim (by simp [a]) (by simp [b]) (by simp [c])))
  have hden0 : nearlyHolSturmDenom K k deg ≠ 0 :=
    nearlyHol_sturmDenom_ne_zero_of_le (Nat.le_succ deg) hden
  set μ : K := 2 * k - 2 * (deg : K) - 5
  have hstep : nearlyHolSturmDenom K k (deg + 1) =
      nearlyHolSturmDenom K k deg * (μ * (μ - 1)) := by
    rw [nearlyHol_sturmDenom_succ]; congr 1; simp only [μ, Nat.cast_add, Nat.cast_one]; ring
  have hμ : μ * (μ - 1) ≠ 0 := fun h0 ↦ hden (by rw [hstep, h0, mul_zero])
  have hμa : μ ≠ 0 := left_ne_zero_of_mul hμ
  have hμb : μ - 1 ≠ 0 := right_ne_zero_of_mul hμ
  have hμ2 : μ + 2 = 2 * k - 2 * (deg : K) - 3 := by simp only [μ]; ring
  have hμ0 : μ = 2 * k - 2 * ((deg + 1 : ℕ) : K) - 3 := by
    simp only [μ, Nat.cast_add, Nat.cast_one]; ring
  have hμk3 : μ - 1 + 2 * (deg : K) = 2 * (k - 3) := by simp only [μ]; ring
  have hwt_abc : ∀ (p q r : ℕ) (T : HalfIntSym2Pos),
      nearlyHolSturmWeight K k (Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r) T =
        (nearlyHolSturmDenom K k (p + q + r))⁻¹ *
          MvPolynomial.eval ![(T.n : K), (T.r : K), (T.m : K)]
            (nearlyHolSturmPoly K (2 * k - 2 * ((p + q + r : ℕ) : K) - 3) p q r) := by
    intro p q r T; unfold nearlyHolSturmWeight
    let s : Fin 3 →₀ ℕ := Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r
    have h0 : s 0 = p := by simp [s]
    have h1 : s 1 = q := by simp [s]
    have h2 : s 2 = r := by simp [s]
    change (nearlyHolSturmDenom K k (s 0 + s 1 + s 2))⁻¹ * _ = _; rw [h0, h1, h2]
  have hcancel : ∀ (T : HalfIntSym2Pos) (s : K), s ≠ 0 → ∀ (m P₁ P₂ P₃ c₁ c₂ c₃ : K),
      s * (μ * (μ - 1)) * (m * P₁) + (s * c₁) * P₂ + (s * c₂) * P₃ = (s * c₃) * P₂ →
      (nearlyHolSturmDenom K k deg)⁻¹ * P₁ * (m * f.coeff T) +
        c₁ * ((nearlyHolSturmDenom K k (deg + 1))⁻¹ * P₂ * f.coeff T) +
        c₂ * ((nearlyHolSturmDenom K k (deg + 1))⁻¹ * P₃ * f.coeff T) =
      c₃ * ((nearlyHolSturmDenom K k (deg + 1))⁻¹ * P₂ * f.coeff T) := by
    intro T s hs m P₁ P₂ P₃ c₁ c₂ c₃ heq
    rw [hstep, mul_inv]
    have hmul := congrArg (fun x ↦
      s⁻¹ * (nearlyHolSturmDenom K k deg)⁻¹ * (μ * (μ - 1))⁻¹ * x * f.coeff T) heq
    have hinv1 : s⁻¹ * (nearlyHolSturmDenom K k deg)⁻¹ * (μ * (μ - 1))⁻¹ *
        (s * (μ * (μ - 1)) * (m * P₁)) * f.coeff T =
        (nearlyHolSturmDenom K k deg)⁻¹ * P₁ * (m * f.coeff T) := by
      field_simp [hs, hden0, hμa, hμb]
    have hinv2 : ∀ c P : K, s⁻¹ * (nearlyHolSturmDenom K k deg)⁻¹ * (μ * (μ - 1))⁻¹ *
        (s * c * P) * f.coeff T =
        c * ((nearlyHolSturmDenom K k deg)⁻¹ * (μ * (μ - 1))⁻¹ * P * f.coeff T) := fun c P ↦ by
      field_simp [hs, hden0, hμa, hμb]
    simp only [mul_add, add_mul] at hmul
    rw [hinv1, hinv2 c₁ P₂, hinv2 c₂ P₃, hinv2 c₃ P₂] at hmul; exact hmul
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨hθ0, hθ1, hθ2⟩ := maassShim_theta_monomial d f
  change maassShimTheta0 K (MvPolynomial.monomial d f) =
      maassShimHolEmbed K (maassShimQDeriv0 K f) *
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c) +
        ((a + b : ℕ) : K) • (maassShimHolEmbed K f *
          (MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c)) +
        (match c with
          | 0 => 0
          | c' + 1 => ((c' + 1 : ℕ) : K) • (maassShimHolEmbed K f *
              (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b + 2) * MvPolynomial.X 2 ^ c'))) at hθ0
  change maassShimTheta1 K (MvPolynomial.monomial d f) =
      maassShimHolEmbed K (maassShimQDeriv1 K f) *
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c) +
        ((2 * a + b + 2 * c : ℕ) : K) • (maassShimHolEmbed K f *
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b + 1) * MvPolynomial.X 2 ^ c)) +
        (match b with
          | 0 => 0
          | b' + 1 => ((b' + 1 : ℕ) : K) • (maassShimHolEmbed K f *
              (MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ b' *
                MvPolynomial.X 2 ^ (c + 1)))) at hθ1
  change maassShimTheta2 K (MvPolynomial.monomial d f) =
      maassShimHolEmbed K (maassShimQDeriv2 K f) *
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c) +
        ((b + c : ℕ) : K) • (maassShimHolEmbed K f *
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ (c + 1))) +
        (match a with
          | 0 => 0
          | a' + 1 => ((a' + 1 : ℕ) : K) • (maassShimHolEmbed K f *
              (MvPolynomial.X 0 ^ a' * MvPolynomial.X 1 ^ (b + 2) * MvPolynomial.X 2 ^ c))) at hθ2
  refine ⟨?_, ?_, ?_⟩
  · rw [hθ0, show MvPolynomial.X 0 * MvPolynomial.monomial d f = maassShimHolEmbed K f *
        (MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c)
      by rw [hmon_eq, pow_succ]; ring]
    ext T
    have hibp := congrArg (MvPolynomial.eval ![(T.n : K), (T.r : K), (T.m : K)])
      (nearlyHol_sturmPoly_ibp0 μ a b c)
    simp only [map_add, map_mul, nearlyHol_eval_smul, MvPolynomial.eval_X, Matrix.cons_val_zero,
      hμ2, show a + b + c = deg from rfl, hμk3] at hibp
    rw [map_add, map_add, map_smul, hprod_mon, hprod_mon]
    cases hc : c with
    | zero =>
      have hd0 : a + b + 0 = deg := by omega
      have hd1 : a + 1 + b + 0 = deg + 1 := by omega
      simp only [hc, map_zero, add_zero, SiegelQExp.coeff_add, SiegelQExp.coeff_smul,
        nearlyHol_sturmProj_monomial, hwt_abc, maassShim_coeff_qDeriv0] at hibp ⊢
      rw [show a + b = deg by omega, show a + 1 + b = deg + 1 by omega, ← hμ0]
      have h1 := hcancel T 2 h2ne (T.n : K) _ _ 0 ((a + b : ℕ) : K) 0 (k - 3)
        (by simpa [mul_zero] using hibp)
      simpa only [show a + b = deg by omega, zero_mul, add_zero] using h1
    | succ c' =>
      rw [map_smul, hprod_mon]
      have hd0 : a + b + (c' + 1) = deg := by omega
      have hd1 : a + 1 + b + (c' + 1) = deg + 1 := by omega
      have hdc : a + (b + 2) + c' = deg + 1 := by omega
      simp only [hc, SiegelQExp.coeff_add, SiegelQExp.coeff_smul, nearlyHol_sturmProj_monomial,
        hwt_abc, maassShim_coeff_qDeriv0, hd0, hd1, hdc, ← hμ0, nearlyHol_eval_smul] at hibp ⊢
      exact hcancel T 2 h2ne (T.n : K) _ _ _ ((a + b : ℕ) : K) ((c' + 1 : ℕ) : K) (k - 3) hibp
  · rw [hθ1, show MvPolynomial.X 1 * MvPolynomial.monomial d f = maassShimHolEmbed K f *
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b + 1) * MvPolynomial.X 2 ^ c)
      by rw [hmon_eq, pow_succ]; ring]
    ext T
    have hibp := congrArg (MvPolynomial.eval ![(T.n : K), (T.r : K), (T.m : K)])
      (nearlyHol_sturmPoly_ibp1 μ a b c)
    simp only [map_add, map_mul, nearlyHol_eval_smul, MvPolynomial.eval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero, hμ2, show a + b + c = deg from rfl, hμk3] at hibp
    rw [map_add, map_add, map_smul, hprod_mon, hprod_mon]
    cases hb : b with
    | zero =>
      simp only [hb, map_zero, add_zero, SiegelQExp.coeff_add, SiegelQExp.coeff_smul,
        nearlyHol_sturmProj_monomial, hwt_abc, maassShim_coeff_qDeriv1] at hibp ⊢
      rw [show a + c = deg by omega, show a + (0 + 1) + c = deg + 1 by omega, ← hμ0]
      have h1 := hcancel T 1 one_ne_zero (T.r : K) _ _ 0 ((2 * a + 2 * c : ℕ) : K) 0
        (2 * (k - 3)) (by simpa [zero_add] using hibp)
      simpa only [zero_mul, add_zero] using h1
    | succ b' =>
      rw [map_smul, hprod_mon]
      have hd0 : a + (b' + 1) + c = deg := by omega
      have hd1 : a + (b' + 1 + 1) + c = deg + 1 := by omega
      have hdb : a + 1 + b' + (c + 1) = deg + 1 := by omega
      simp only [hb, SiegelQExp.coeff_add, SiegelQExp.coeff_smul, nearlyHol_sturmProj_monomial,
        hwt_abc, maassShim_coeff_qDeriv1, hd0, hd1, hdb, ← hμ0, nearlyHol_eval_smul] at hibp ⊢
      exact hcancel T 1 one_ne_zero (T.r : K) _ _ _ ((2 * a + (b' + 1) + 2 * c : ℕ) : K)
        ((b' + 1 : ℕ) : K) (2 * (k - 3)) (by simpa only [one_mul] using hibp)
  · rw [hθ2, show MvPolynomial.X 2 * MvPolynomial.monomial d f = maassShimHolEmbed K f *
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ (c + 1))
      by rw [hmon_eq, pow_succ]; ring]
    ext T
    have hibp := congrArg (MvPolynomial.eval ![(T.n : K), (T.r : K), (T.m : K)])
      (nearlyHol_sturmPoly_ibp2 μ a b c)
    simp only [map_add, map_mul, nearlyHol_eval_smul, MvPolynomial.eval_X, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hμ2, show a + b + c = deg from rfl, hμk3] at hibp
    rw [map_add, map_add, map_smul, hprod_mon, hprod_mon]
    cases ha : a with
    | zero =>
      simp only [ha, map_zero, add_zero, SiegelQExp.coeff_add, SiegelQExp.coeff_smul,
        nearlyHol_sturmProj_monomial, hwt_abc, maassShim_coeff_qDeriv2] at hibp ⊢
      rw [show 0 + b + c = deg by omega, show 0 + b + (c + 1) = deg + 1 by omega, ← hμ0]
      have h1 := hcancel T 2 h2ne (T.m : K) _ _ 0 ((b + c : ℕ) : K) 0 (k - 3)
        (by simpa [mul_zero] using hibp)
      simpa only [zero_mul, add_zero] using h1
    | succ a' =>
      rw [map_smul, hprod_mon]
      have hd0 : a' + 1 + b + c = deg := by omega
      have hd1 : a' + 1 + b + (c + 1) = deg + 1 := by omega
      have hda : a' + (b + 2) + c = deg + 1 := by omega
      simp only [ha, SiegelQExp.coeff_add, SiegelQExp.coeff_smul, nearlyHol_sturmProj_monomial,
        hwt_abc, maassShim_coeff_qDeriv2, hd0, hd1, hda, ← hμ0, nearlyHol_eval_smul] at hibp ⊢
      exact hcancel T 2 h2ne (T.m : K) _ _ _ ((b + c : ℕ) : K) ((a' + 1 : ℕ) : K) (k - 3) hibp

/-- **Genus-$2$ Algebraic Integration-by-Parts Identities for $\mathrm{HolProj}_k$**:
for every $F \in \mathrm{MaassShimPoly}\, K$ with nonvanishing Sturm denominator up to
$\mathrm{depth}(F) + 1$,
$\mathrm{HolProj}_k(\theta_0 F) = (k - 3)\mathrm{HolProj}_k(u_0 F)$,
$\mathrm{HolProj}_k(\theta_1 F) = 2(k - 3)\mathrm{HolProj}_k(u_1 F)$, and
$\mathrm{HolProj}_k(\theta_2 F) = (k - 3)\mathrm{HolProj}_k(u_2 F)$. -/
theorem nearlyHol_sturmProj_theta {K : Type*} [Field K] [CharZero K] {k : K}
    (F : MaassShimPoly K) (hden : nearlyHolSturmDenom K k (maassShimDepth F + 1) ≠ 0) :
    nearlyHolSturmProj K k (maassShimTheta0 K F) =
        (k - 3) • nearlyHolSturmProj K k (MvPolynomial.X 0 * F) ∧
      nearlyHolSturmProj K k (maassShimTheta1 K F) =
        (2 * (k - 3)) • nearlyHolSturmProj K k (MvPolynomial.X 1 * F) ∧
      nearlyHolSturmProj K k (maassShimTheta2 K F) =
        (k - 3) • nearlyHolSturmProj K k (MvPolynomial.X 2 * F) := by
  have hmem : ∀ d ∈ F.support, nearlyHolSturmDenom K k (d 0 + d 1 + d 2 + 1) ≠ 0 := by
    intro d hd
    have hle : d 0 + d 1 + d 2 ≤ maassShimDepth F := by
      rw [← nearlyHol_finsupp_deg_eq]
      exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd
    exact nearlyHol_sturmDenom_ne_zero_of_le (Nat.add_le_add_right hle 1) hden
  refine ⟨?_, ?_, ?_⟩ <;>
    (conv_lhs => rw [F.as_sum, map_sum, map_sum];
     conv_rhs => rw [F.as_sum, Finset.mul_sum, map_sum, Finset.smul_sum])
  · exact Finset.sum_congr rfl fun d hd ↦ (nearlyHol_sturmProj_theta_monomial d _ (hmem d hd)).1
  · exact Finset.sum_congr rfl fun d hd ↦ (nearlyHol_sturmProj_theta_monomial d _ (hmem d hd)).2.1
  · exact Finset.sum_congr rfl fun d hd ↦ (nearlyHol_sturmProj_theta_monomial d _ (hmem d hd)).2.2

/-- **Annihilation of Maass--Shimura Images by $\mathrm{HolProj}_k$**:
$\mathrm{HolProj}_k(\delta_{k - 2}(F)) = 0$ for EVERY $F \in \mathrm{MaassShimPoly}\, K$ whose
Sturm denominator is nonvanishing up to $\mathrm{depth}(F) + 2$. -/
theorem nearlyHol_sturmProj_delta_eq_zero {K : Type*} [Field K] [CharZero K] [Invertible (2 : K)]
    {k : K} (F : MaassShimPoly K) (hden : nearlyHolSturmDenom K k (maassShimDepth F + 2) ≠ 0) :
    nearlyHolSturmProj K k (maassShimDelta K (k - 2) F) = 0 := by
  have hθd := maassShim_depth_theta_le F
  have hXdeg : ∀ i : Fin 3, maassShimDepth (MvPolynomial.X i * F) ≤ maassShimDepth F + 1 := by
    intro i
    have hXi : (MvPolynomial.X i : MaassShimPoly K).totalDegree ≤ 1 := by
      have h := MvPolynomial.totalDegree_monomial_le (R := SiegelQExp K) (Finsupp.single i 1) 1
      rw [Finsupp.sum_single_index rfl] at h; exact h
    change (MvPolynomial.X i * F).totalDegree ≤ F.totalDegree + 1
    have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X i) F; omega
  have hden_Xi : ∀ i : Fin 3,
      nearlyHolSturmDenom K k (maassShimDepth (MvPolynomial.X i * F) + 1) ≠ 0 := fun i ↦
    nearlyHol_sturmDenom_ne_zero_of_le (Nat.add_le_add_right (hXdeg i) 1) hden
  have h0_θ2 := (nearlyHol_sturmProj_theta (maassShimTheta2 K F)
    (nearlyHol_sturmDenom_ne_zero_of_le (by omega) hden)).1
  have h1_θ1 := (nearlyHol_sturmProj_theta (maassShimTheta1 K F)
    (nearlyHol_sturmDenom_ne_zero_of_le (by omega) hden)).2.1
  have h2_X0 := (nearlyHol_sturmProj_theta (MvPolynomial.X 0 * F) (hden_Xi 0)).2.2
  have h1_X1 := (nearlyHol_sturmProj_theta (MvPolynomial.X 1 * F) (hden_Xi 1)).2.1
  have h0_X2 := (nearlyHol_sturmProj_theta (MvPolynomial.X 2 * F) (hden_Xi 2)).1
  have hX0θ2 : MvPolynomial.X 0 * maassShimTheta2 K F =
      maassShimTheta2 K (MvPolynomial.X 0 * F) - MvPolynomial.X 1 * (MvPolynomial.X 1 * F) := by
    rw [Derivation.leibniz, maassShim_theta2_X0, smul_eq_mul, smul_eq_mul]; ring
  have hX1θ1 : MvPolynomial.X 1 * maassShimTheta1 K F =
      maassShimTheta1 K (MvPolynomial.X 1 * F) -
        (MvPolynomial.X 0 * (MvPolynomial.X 2 * F) +
          MvPolynomial.X 1 * (MvPolynomial.X 1 * F)) := by
    rw [Derivation.leibniz, maassShim_theta1_X1, smul_eq_mul, smul_eq_mul]; ring
  have hX2θ0 : MvPolynomial.X 2 * maassShimTheta0 K F =
      maassShimTheta0 K (MvPolynomial.X 2 * F) - MvPolynomial.X 1 * (MvPolynomial.X 1 * F) := by
    rw [Derivation.leibniz, maassShim_theta0_X2, smul_eq_mul, smul_eq_mul]; ring
  have hdetF : maassShimDetU K * F =
      MvPolynomial.X 0 * (MvPolynomial.X 2 * F) - MvPolynomial.X 1 * (MvPolynomial.X 1 * F) := by
    rw [show maassShimDetU K = MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 from rfl]
    ring
  have hX2X0 : MvPolynomial.X 2 * (MvPolynomial.X 0 * F) =
      MvPolynomial.X 0 * (MvPolynomial.X 2 * F) := by ring
  have h14 : algebraMap ℚ K (1 / 4) = (1 / 4 : K) := by rw [map_div₀, map_one, map_ofNat]
  have h12 : algebraMap ℚ K (1 / 2) = (1 / 2 : K) := by rw [map_div₀, map_one, map_ofNat]
  rw [maassShim_delta_eq, h14, h12, map_add, map_sub, map_sub, map_smul, map_smul, map_smul,
    h0_θ2, h1_θ1, map_add, map_sub, hX0θ2, hX1θ1, hX2θ0, map_sub, map_sub, map_sub,
    h2_X0, h1_X1, h0_X2, hX2X0, map_add, hdetF, map_sub]
  ext T
  simp only [SiegelQExp.coeff_add, SiegelQExp.coeff_sub, SiegelQExp.coeff_smul,
    SiegelQExp.coeff_zero]; ring

/-- **Annihilation of All Positive Maass--Shimura Iterates**:
$\mathrm{HolProj}_k(\delta_{k - 2j}^{(j)}(F)) = 0$ for EVERY $j \ge 1$ whenever the Sturm
denominator is nonvanishing up to $\mathrm{depth}(F) + 2j$. -/
theorem nearlyHol_sturmProj_deltaIter_eq_zero {K : Type*} [Field K] [CharZero K]
    [Invertible (2 : K)] {k : K} {j : ℕ} (hj : 1 ≤ j) (F : MaassShimPoly K)
    (hden : nearlyHolSturmDenom K k (maassShimDepth F + 2 * j) ≠ 0) :
    nearlyHolSturmProj K k (maassShimDeltaIter K (k - 2 * (j : K)) j F) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [maassShim_deltaIter_succ, show k - 2 * ((m + 1 : ℕ) : K) + 2 * (m : K) = k - 2
    by push_cast; ring]
  refine nearlyHol_sturmProj_delta_eq_zero _ (nearlyHol_sturmDenom_ne_zero_of_le ?_ hden)
  have h := maassShim_depth_deltaIter_le (k - 2 * ((m + 1 : ℕ) : K)) m F; omega

end SturmHolomorphicProjection

/-! ### 2. Canonical Shimura Structure Decomposition $N_{k,\mathrm{MS}}^r = \bigoplus_{j=0}^r
\delta_{k-2j}^{(j)}(M_{k-2j})$ -/

section ShimuraDecomposition

/-- The $j$-th Shimura Maass--Shimura summand $\delta_{k - 2j}^{(j)}(M_{k - 2j})$ inside
`MaassShimPoly K`. -/
@[expose]
def nearlyHolShimuraSummand (K : Type*) [Field K] [Invertible (2 : K)]
    (k : K) {r : ℕ} (M : Fin (r + 1) → Submodule K (SiegelQExp K)) (j : Fin (r + 1)) :
    Submodule K (MaassShimPoly K) :=
  (M j).map ((maassShimDeltaIter K (k - 2 * (j.1 : K)) j.1).comp
    (maassShimHolEmbed K).toLinearMap)

/-- The canonical Shimura nearly holomorphic space
$N_{k,\mathrm{MS}}^r = \sum_{j=0}^r \delta_{k - 2j}^{(j)}(M_{k - 2j})$ inside
`MaassShimPoly K`. -/
@[expose]
def nearlyHolShimuraSpace (K : Type*) [Field K] [Invertible (2 : K)]
    (k : K) {r : ℕ} (M : Fin (r + 1) → Submodule K (SiegelQExp K)) :
    Submodule K (MaassShimPoly K) :=
  ⨆ j : Fin (r + 1), nearlyHolShimuraSummand K k M j

/-- Every element of $N_{k,\mathrm{MS}}^r$ has depth at most $2r$. -/
theorem nearlyHol_shimuraSpace_le_depthSubmodule {K : Type*} [Field K]
    [Invertible (2 : K)] (k : K) {r : ℕ} (M : Fin (r + 1) → Submodule K (SiegelQExp K)) :
    nearlyHolShimuraSpace K k M ≤ nearlyHolDepthSubmodule K (2 * r) := by
  refine iSup_le fun j ↦ ?_; rintro _ ⟨f, _, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, nearlyHol_mem_depthSubmodule_iff]
  have hd := maassShim_depth_deltaIter_le (k - 2 * (j.1 : K)) j.1 (maassShimHolEmbed K f)
  rw [maassShim_depth_holEmbed, zero_add] at hd
  have := j.2; omega

/-- Linear independence of the family $\delta_{k - 2j}^{(j)}(C(f_j))$ for $0 \le j \le r$
whenever $\varepsilon_2(k - 2j, j) \ne 0$ for all $j$. -/
theorem nearlyHol_shimura_sum_eq_zero_imp {K : Type*} [Field K] [CharZero K] [Invertible (2 : K)]
    {k : K} {r : ℕ} (hε : ∀ j : Fin (r + 1), maassShimPochhammer K (k - 2 * (j.1 : K)) j.1 ≠ 0)
    (g : Fin (r + 1) → SiegelQExp K)
    (hsum : ∑ j : Fin (r + 1),
        maassShimDeltaIter K (k - 2 * (j.1 : K)) j.1 (maassShimHolEmbed K (g j)) = 0) :
    ∀ j : Fin (r + 1), g j = 0 := by
  by_contra hne; push Not at hne; classical
  let S : Finset (Fin (r + 1)) := Finset.univ.filter (fun j ↦ g j ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hne; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ : Fin (r + 1) := S.max' hSne
  have hj₀_ne : g j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hgt_zero : ∀ j : Fin (r + 1), j₀ < j → g j = 0 := fun j hj ↦ by
    by_contra hgj
    exact not_lt_of_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj⟩)) hj
  obtain ⟨Rrem, hlead, h0rem, hltrem⟩ :=
    maassShim_deltaIter_holEmbed_leading (k - 2 * (j₀.1 : K)) j₀.1 (g j₀)
  let d₀ : Fin 3 →₀ ℕ := Finsupp.single 0 j₀.1 + Finsupp.single 2 j₀.1
  have hd₀_sum : ∑ i ∈ d₀.support, d₀ i = 2 * j₀.1 := by
    change d₀.sum (fun _ e ↦ e) = 2 * j₀.1
    rw [nearlyHol_finsupp_deg_eq]; simp [d₀]; omega
  have hcoeff := congrArg (fun P : MaassShimPoly K ↦ P.coeff d₀) hsum
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    Finset.sum_eq_single j₀] at hcoeff
  · rw [hlead, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, maassShim_coeff_smul,
      maassShim_coeff_detU_pow_top] at hcoeff
    have hrem0 : Rrem.coeff d₀ = 0 := by
      by_cases hj : j₀.1 = 0
      · rw [h0rem hj, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
          (by rw [hd₀_sum]; exact hltrem (Nat.pos_of_ne_zero hj))
    rw [hrem0, add_zero] at hcoeff
    have hinv := congrArg ((maassShimPochhammer K (k - 2 * (j₀.1 : K)) j₀.1)⁻¹ • ·) hcoeff
    rw [smul_smul, inv_mul_cancel₀ (hε j₀), one_smul, smul_zero] at hinv
    exact hj₀_ne hinv
  · intro j _ hne_j
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
      have h1 : (maassShimDeltaIter K (k - 2 * (j.1 : K)) j.1
          (maassShimHolEmbed K (g j))).totalDegree ≤ 2 * j.1 := by
        have h := maassShim_depth_deltaIter_le (k - 2 * (j.1 : K)) j.1 (maassShimHolEmbed K (g j))
        rw [maassShim_depth_holEmbed, zero_add] at h; exact h
      have : j.1 < j₀.1 := hlt; rw [hd₀_sum]; omega
    · rw [hgt_zero j hgt, map_zero, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · intro h; exact absurd (Finset.mem_univ j₀) h

/-- **Shimura Direct-Sum Independence**: the family of submodules
$\{\delta_{k - 2j}^{(j)}(M_{k - 2j})\}_{j=0}^r$ is independent (`iSupIndep`). -/
theorem nearlyHol_shimura_iSupIndep {K : Type*} [Field K] [CharZero K] [Invertible (2 : K)]
    {k : K} {r : ℕ} (M : Fin (r + 1) → Submodule K (SiegelQExp K))
    (hε : ∀ j : Fin (r + 1), maassShimPochhammer K (k - 2 * (j.1 : K)) j.1 ≠ 0) :
    iSupIndep (nearlyHolShimuraSummand K k M) := by
  intro j₀; rw [Submodule.disjoint_def]
  rintro x ⟨f₀, _, rfl⟩ hx_rest
  have hle : (⨆ (j : Fin (r + 1)) (_ : j ≠ j₀), nearlyHolShimuraSummand K k M j) ≤
      ⨆ j ∈ Finset.univ.erase j₀, nearlyHolShimuraSummand K k M j :=
    iSup_le fun j ↦ iSup_le fun hne ↦
      le_iSup₂_of_le j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩) le_rfl
  have hmem_fin := hle hx_rest
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at hmem_fin
  obtain ⟨μ, hμ_sum⟩ := hmem_fin
  classical
  have hchoose : ∀ j : Fin (r + 1), ∃ fj : SiegelQExp K,
      (j ≠ j₀ →
        maassShimDeltaIter K (k - 2 * (j.1 : K)) j.1 (maassShimHolEmbed K fj) = (μ j).1) ∧
      (j = j₀ → fj = -f₀) := fun j ↦ by
    by_cases hjj : j = j₀
    · exact ⟨-f₀, fun hne ↦ (hne hjj).elim, fun _ ↦ rfl⟩
    · obtain ⟨fj, _, hfj⟩ := (μ j).2
      exact ⟨fj, fun _ ↦ hfj, fun h ↦ (hjj h).elim⟩
  let g : Fin (r + 1) → SiegelQExp K := fun j ↦ (hchoose j).choose
  have hg0 : g j₀ = -f₀ := (hchoose j₀).choose_spec.2 rfl
  have hsum0 : ∑ j : Fin (r + 1),
      maassShimDeltaIter K (k - 2 * (j.1 : K)) j.1 (maassShimHolEmbed K (g j)) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hg0, map_neg, map_neg,
      Finset.sum_congr rfl fun j hj ↦ (hchoose j).choose_spec.1 (Finset.mem_erase.mp hj).1,
      hμ_sum, LinearMap.comp_apply, AlgHom.toLinearMap_apply, neg_add_cancel]
  have h0 := nearlyHol_shimura_sum_eq_zero_imp hε g hsum0 j₀
  rw [hg0, neg_eq_zero] at h0; rw [h0, map_zero]

private lemma nearlyHol_mem_shimuraSpace_exists_sum {K : Type*} [Field K]
    [Invertible (2 : K)] {k : K} {r : ℕ} (M : Fin (r + 1) → Submodule K (SiegelQExp K))
    {x : MaassShimPoly K} (hx : x ∈ nearlyHolShimuraSpace K k M) :
    ∃ μ : Fin (r + 1) → MaassShimPoly K,
      (∀ j : Fin (r + 1), μ j ∈ nearlyHolShimuraSummand K k M j) ∧
      ∑ j : Fin (r + 1), μ j = x := by
  have hle : nearlyHolShimuraSpace K k M ≤
      ⨆ j ∈ (Finset.univ : Finset (Fin (r + 1))), nearlyHolShimuraSummand K k M j :=
    iSup_le fun j ↦ le_iSup₂_of_le j (Finset.mem_univ j) le_rfl
  have hmem := hle hx
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at hmem
  obtain ⟨μ, hμ_sum⟩ := hmem
  exact ⟨fun j ↦ (μ j).1, fun j ↦ (μ j).2, hμ_sum⟩

/-- **Canonical Shimura Internal Direct-Sum Decomposition**:
$N_{k,\mathrm{MS}}^r = \bigoplus_{j=0}^r \delta_{k - 2j}^{(j)}(M_{k - 2j})$ inside
$N_{k,\mathrm{MS}}^r$ (`DirectSum.IsInternal`) whenever $\varepsilon_2(k - 2j, j) \ne 0$ for all
$j \le r$. -/
theorem nearlyHol_shimura_directSum_isInternal {K : Type*} [Field K] [CharZero K]
    [Invertible (2 : K)] {k : K} {r : ℕ} (M : Fin (r + 1) → Submodule K (SiegelQExp K))
    (hε : ∀ j : Fin (r + 1), maassShimPochhammer K (k - 2 * (j.1 : K)) j.1 ≠ 0) :
    DirectSum.IsInternal
      (fun j : Fin (r + 1) ↦
        (nearlyHolShimuraSummand K k M j).comap (nearlyHolShimuraSpace K k M).subtype) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro j₀
    have hind := nearlyHol_shimura_iSupIndep M hε j₀
    rw [Submodule.disjoint_def] at hind ⊢; rintro ⟨x, hx⟩ hx₁ hx₂
    have hmap : x ∈ (⨆ (i : Fin (r + 1)) (_ : i ≠ j₀),
        (nearlyHolShimuraSummand K k M i).comap (nearlyHolShimuraSpace K k M).subtype).map
        (nearlyHolShimuraSpace K k M).subtype :=
      ⟨⟨x, hx⟩, hx₂, rfl⟩
    have hle : (⨆ (i : Fin (r + 1)) (_ : i ≠ j₀),
        (nearlyHolShimuraSummand K k M i).comap (nearlyHolShimuraSpace K k M).subtype).map
        (nearlyHolShimuraSpace K k M).subtype ≤
        ⨆ (i : Fin (r + 1)) (_ : i ≠ j₀), nearlyHolShimuraSummand K k M i :=
      Submodule.map_le_iff_le_comap.mpr
        (iSup_le fun i ↦ iSup_le fun hne ↦ Submodule.comap_mono (le_iSup₂_of_le i hne le_rfl))
    exact Subtype.ext (hind x hx₁ (hle hmap))
  · rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    obtain ⟨μ, hμ_mem, hμ_sum⟩ := nearlyHol_mem_shimuraSpace_exists_sum M hx
    have hμ_in : ∀ j : Fin (r + 1), μ j ∈ nearlyHolShimuraSpace K k M := fun j ↦
      le_iSup (nearlyHolShimuraSummand K k M) j (hμ_mem j)
    rw [show (⟨x, hx⟩ : nearlyHolShimuraSpace K k M) =
        ∑ j : Fin (r + 1), (⟨μ j, hμ_in j⟩ : nearlyHolShimuraSpace K k M) by
      apply Subtype.ext; simp [hμ_sum]]
    exact Submodule.sum_mem _ fun j _ ↦ le_iSup (fun i : Fin (r + 1) ↦
      (nearlyHolShimuraSummand K k M i).comap (nearlyHolShimuraSpace K k M).subtype) j (hμ_mem j)

/-- Explicit $K$-linear equivalence
$(\prod_{j=0}^r M_{k - 2j}) \simeq_K N_{k,\mathrm{MS}}^r$ sending
$(f_0, \dots, f_r) \mapsto \sum_{j=0}^r \delta_{k - 2j}^{(j)}(C(f_j))$. -/
@[expose]
def nearlyHolShimuraEquiv {K : Type*} [Field K] [CharZero K] [Invertible (2 : K)]
    {k : K} {r : ℕ} (M : Fin (r + 1) → Submodule K (SiegelQExp K))
    (hε : ∀ j : Fin (r + 1), maassShimPochhammer K (k - 2 * (j.1 : K)) j.1 ≠ 0) :
    (∀ j : Fin (r + 1), M j) ≃ₗ[K] nearlyHolShimuraSpace K k M :=
  let φ : (∀ j : Fin (r + 1), M j) →ₗ[K] nearlyHolShimuraSpace K k M :=
    { toFun := fun f ↦
        ⟨∑ j : Fin (r + 1),
            maassShimDeltaIter K (k - 2 * (j.1 : K)) j.1 (maassShimHolEmbed K (f j).1),
          Submodule.sum_mem _ fun j _ ↦
            le_iSup (nearlyHolShimuraSummand K k M) j ⟨(f j).1, (f j).2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [Finset.sum_add_distrib])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [Finset.smul_sum]) }
  LinearEquiv.ofBijective φ
    ⟨by
      rw [injective_iff_map_eq_zero]; intro f hf; funext j
      exact Subtype.ext (nearlyHol_shimura_sum_eq_zero_imp hε (fun i ↦ (f i).1)
        (congrArg Subtype.val hf) j),
     by
      rintro ⟨x, hx⟩
      obtain ⟨μ, hμ_mem, hμ_sum⟩ := nearlyHol_mem_shimuraSpace_exists_sum M hx
      have hchoose : ∀ j : Fin (r + 1), ∃ fj : M j,
          maassShimDeltaIter K (k - 2 * (j.1 : K)) j.1 (maassShimHolEmbed K fj.1) = μ j := by
        intro j; obtain ⟨g, hg, hgx⟩ := hμ_mem j; exact ⟨⟨g, hg⟩, hgx⟩
      refine ⟨fun j ↦ (hchoose j).choose, Subtype.ext ?_⟩
      change ∑ j : Fin (r + 1), maassShimDeltaIter K (k - 2 * (j.1 : K)) j.1
        (maassShimHolEmbed K (hchoose j).choose.1) = x
      simpa only [Finset.sum_congr rfl fun j _ ↦ (hchoose j).choose_spec] using hμ_sum⟩

/-- Explicit evaluation formula for `nearlyHolShimuraEquiv`. -/
theorem nearlyHol_shimuraEquiv_apply {K : Type*} [Field K] [CharZero K] [Invertible (2 : K)]
    {k : K} {r : ℕ} (M : Fin (r + 1) → Submodule K (SiegelQExp K))
    (hε : ∀ j : Fin (r + 1), maassShimPochhammer K (k - 2 * (j.1 : K)) j.1 ≠ 0)
    (f : ∀ j : Fin (r + 1), M j) :
    (nearlyHolShimuraEquiv M hε f).1 =
      ∑ j : Fin (r + 1),
        maassShimDeltaIter K (k - 2 * (j.1 : K)) j.1 (maassShimHolEmbed K (f j).1) := rfl

/-- Agreement theorem: on $N_{k,\mathrm{MS}}^r$ for integer weight $k > 2r + 3$, the algebraic
Sturm holomorphic projection `nearlyHolSturmProj K (k : K)` extracts the exact $j = 0$ holomorphic
component $f_0 \in M_k$ of the Shimura direct-sum decomposition. -/
theorem nearlyHol_sturmProj_shimuraSpace_eq_zeroComp {K : Type*} [Field K] [CharZero K]
    [Invertible (2 : K)] {k r : ℕ} (hk : 2 * r + 3 < k)
    (M : Fin (r + 1) → Submodule K (SiegelQExp K))
    (f : ∀ j : Fin (r + 1), M j) :
    nearlyHolSturmProj K (k : K)
        (nearlyHolShimuraEquiv M
          (fun j ↦ maassShim_pochhammer_ne_zero_of_gt_two_mul (k := k) (j := j.1)
            (by have := j.2; omega)) f).1 =
      (f 0).1 := by
  have hcast : ∀ q : ℚ, q ≠ 0 → algebraMap ℚ K q ≠ 0 := fun q hq ↦
    (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr hq
  have hden : ∀ d ≤ 2 * r, nearlyHolSturmDenom K (k : K) d ≠ 0 := by
    intro d hd; induction d with
    | zero => rw [nearlyHol_sturmDenom_zero]; exact one_ne_zero
    | succ m ih =>
      rw [nearlyHol_sturmDenom_succ]
      refine mul_ne_zero (ih (Nat.le_of_succ_le hd)) (mul_ne_zero ?_ ?_)
      · have hpos : (0 : ℚ) < ((2 * k - 2 * (m + 1) - 3 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 0 < 2 * k - 2 * (m + 1) - 3)
        rw [show 2 * (k : K) - 2 * ((m + 1 : ℕ) : K) - 3 =
            algebraMap ℚ K ((2 * k - 2 * (m + 1) - 3 : ℕ) : ℚ) by
          rw [map_natCast, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul,
            Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]]
        exact hcast _ hpos.ne'
      · have hpos : (0 : ℚ) < ((2 * k - 2 * (m + 1) - 4 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 0 < 2 * k - 2 * (m + 1) - 4)
        rw [show 2 * (k : K) - 2 * ((m + 1 : ℕ) : K) - 4 =
            algebraMap ℚ K ((2 * k - 2 * (m + 1) - 4 : ℕ) : ℚ) by
          rw [map_natCast, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul,
            Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]]
        exact hcast _ hpos.ne'
  rw [nearlyHol_shimuraEquiv_apply, map_sum, Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp only [Fin.val_zero, maassShim_deltaIter_zero, nearlyHol_sturmProj_holEmbed]
  · intro j _ hne
    have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))
    have h2j : maassShimDepth (maassShimHolEmbed K (f j).1) + 2 * j.1 ≤ 2 * r := by
      rw [maassShim_depth_holEmbed, zero_add]; have := j.2; omega
    exact nearlyHol_sturmProj_deltaIter_eq_zero hj1 (maassShimHolEmbed K (f j).1) (hden _ h2j)
  · intro h; exact absurd (Finset.mem_univ 0) h

end ShimuraDecomposition

/-! ### 3. Orthogonal Holomorphic Projection and Petersson Inner Product Preservation -/

section OrthogonalHolomorphicProjection

/-- Abstract orthogonal holomorphic projection $\mathrm{HolProj} : N \to S$ on a direct-sum
decomposition $N = S \oplus W$ inside a complex inner product space $E$ with $W \perp S$. -/
@[expose]
def nearlyHolOrthoProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S W : Submodule ℂ E) (hSW : ∀ w ∈ W, ∀ h ∈ S, ⟪w, h⟫_ℂ = 0) :
    (S ⊔ W : Submodule ℂ E) →ₗ[ℂ] S :=
  have huniq : ∀ {F : (S ⊔ W : Submodule ℂ E)} {s₁ s₂ : S} {w₁ w₂ : W},
      s₁.1 + w₁.1 = F.1 → s₂.1 + w₂.1 = F.1 → s₁ = s₂ := by
    intro F s₁ s₂ w₁ w₂ h₁ h₂
    have hdiff : s₁.1 - s₂.1 = w₂.1 - w₁.1 := by
      have h : s₁.1 + w₁.1 = s₂.1 + w₂.1 := h₁.trans h₂.symm
      exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, h, add_sub_cancel_left])
    have h0 : ⟪s₁.1 - s₂.1, s₁.1 - s₂.1⟫_ℂ = 0 :=
      hSW _ (hdiff ▸ W.sub_mem w₂.2 w₁.2) _ (S.sub_mem s₁.2 s₂.2)
    exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp h0))
  have hex : ∀ F : (S ⊔ W : Submodule ℂ E), ∃ s : S, ∃ w : W, s.1 + w.1 = F.1 := fun F ↦ by
    obtain ⟨s, hs, w, hw, heq⟩ := Submodule.mem_sup.mp F.2; exact ⟨⟨s, hs⟩, ⟨w, hw⟩, heq⟩
  { toFun := fun F ↦ (hex F).choose
    map_add' := fun F G ↦ by
      obtain ⟨wF, hwF⟩ := (hex F).choose_spec
      obtain ⟨wG, hwG⟩ := (hex G).choose_spec
      obtain ⟨wFG, hwFG⟩ := (hex (F + G)).choose_spec
      exact huniq hwFG (w₂ := wF + wG) (by
        simp only [Submodule.coe_add]
        calc ((hex F).choose.1 + (hex G).choose.1) + (wF.1 + wG.1)
            = ((hex F).choose.1 + wF.1) + ((hex G).choose.1 + wG.1) := by abel
          _ = F.1 + G.1 := by rw [hwF, hwG])
    map_smul' := fun c F ↦ by
      obtain ⟨wF, hwF⟩ := (hex F).choose_spec
      obtain ⟨wcF, hwcF⟩ := (hex (c • F)).choose_spec
      exact huniq hwcF (w₂ := c • wF) (by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, ← smul_add, hwF]) }

/-- **Petersson Inner-Product Preservation**:
$\langle \mathrm{HolProj}(F), h \rangle = \langle F, h \rangle$ for every cusp form $h \in S$. -/
theorem nearlyHol_orthoProj_inner_cusp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S W : Submodule ℂ E) (hSW : ∀ w ∈ W, ∀ h ∈ S, ⟪w, h⟫_ℂ = 0)
    (F : (S ⊔ W : Submodule ℂ E)) (h : S) :
    ⟪(nearlyHolOrthoProj S W hSW F).1, h.1⟫_ℂ = ⟪F.1, h.1⟫_ℂ := by
  have hex : ∃ s : S, ∃ w : W, s.1 + w.1 = F.1 := by
    obtain ⟨s, hs, w, hw, heq⟩ := Submodule.mem_sup.mp F.2; exact ⟨⟨s, hs⟩, ⟨w, hw⟩, heq⟩
  obtain ⟨w, hw⟩ := hex.choose_spec
  change ⟪hex.choose.1, h.1⟫_ℂ = ⟪F.1, h.1⟫_ℂ
  conv_rhs => rw [← hw]
  rw [inner_add_left, hSW w.1 w.2 h.1 h.2, add_zero]

/-- **Uniqueness of Orthogonal Holomorphic Projection**: any $g \in S$ with the same inner product
against all cusp forms $h \in S$ as $F$ equals $\mathrm{HolProj}(F)$. -/
theorem nearlyHol_orthoProj_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S W : Submodule ℂ E) (hSW : ∀ w ∈ W, ∀ h ∈ S, ⟪w, h⟫_ℂ = 0)
    (F : (S ⊔ W : Submodule ℂ E)) (g : S)
    (hg : ∀ h : S, ⟪g.1, h.1⟫_ℂ = ⟪F.1, h.1⟫_ℂ) :
    g = nearlyHolOrthoProj S W hSW F := by
  set p := nearlyHolOrthoProj S W hSW F
  have hdiff : ⟪(g - p).1, (g - p).1⟫_ℂ = 0 := by
    have h1 : ⟪g.1 - p.1, (g - p).1⟫_ℂ = 0 := by
      rw [inner_sub_left, hg (g - p), nearlyHol_orthoProj_inner_cusp S W hSW F (g - p), sub_self]
    simpa only [Submodule.coe_sub] using h1
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp hdiff))

/-- Idempotence and Bessel contraction `‖HolProj(F)‖ ≤ ‖F‖` of `nearlyHolOrthoProj`. -/
theorem nearlyHol_orthoProj_idempotent_and_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S W : Submodule ℂ E) (hSW : ∀ w ∈ W, ∀ h ∈ S, ⟪w, h⟫_ℂ = 0)
    (F : (S ⊔ W : Submodule ℂ E)) :
    (∀ s : S, nearlyHolOrthoProj S W hSW ⟨s.1, Submodule.mem_sup_left s.2⟩ = s) ∧
      ‖(nearlyHolOrthoProj S W hSW F).1‖ ≤ ‖F.1‖ := by
  refine ⟨fun s ↦ (nearlyHol_orthoProj_unique S W hSW ⟨s.1, Submodule.mem_sup_left s.2⟩ s
      (fun _ ↦ rfl)).symm, ?_⟩
  have hex : ∃ s : S, ∃ w : W, s.1 + w.1 = F.1 := by
    obtain ⟨s, hs, w, hw, heq⟩ := Submodule.mem_sup.mp F.2; exact ⟨⟨s, hs⟩, ⟨w, hw⟩, heq⟩
  obtain ⟨w, hw⟩ := hex.choose_spec
  change ‖hex.choose.1‖ ≤ ‖F.1‖
  have horth : ⟪hex.choose.1, w.1⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hSW w.1 w.2 hex.choose.1 hex.choose.2, map_zero]
  have hpyth : ‖F.1‖ ^ 2 = ‖hex.choose.1‖ ^ 2 + ‖w.1‖ ^ 2 := by
    conv_lhs => rw [← hw]
    rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero]
  nlinarith [sq_nonneg ‖w.1‖, norm_nonneg hex.choose.1, norm_nonneg F.1]

/-- **Concrete Petersson Inner-Product Preservation on $\mathbb{H}_2$**: if a nearly holomorphic
function $F = h_0 + R$ decomposes into a holomorphic cusp form $h_0 \in S_k(\Gamma)$ and a
Petersson-orthogonal remainder $R$, then $\langle F, g \rangle_D = \langle h_0, g \rangle_D$ for
every $g \in S_k(\Gamma)$. -/
theorem nearlyHol_petersson_holProj_preserves_inner {Γ : Subgroup (GSp4Pos ℝ)} {k : ℕ}
    {D : Set SiegelUpperHalf} {F R : SiegelUpperHalf → SymPow2 (k - k)}
    (h₀ : PetSiegelCuspSpace Γ k k) (hdecomp : ∀ Z, F Z = h₀.1 Z + R Z)
    (hint : ∀ g : PetSiegelCuspSpace Γ k k,
      MeasureTheory.IntegrableOn (peterssonIntegrand k k h₀.1 g.1) D siegelVolume ∧
      MeasureTheory.IntegrableOn (peterssonIntegrand k k R g.1) D siegelVolume)
    (horth : ∀ g : PetSiegelCuspSpace Γ k k, peterssonInner k k D R g.1 = 0)
    (g : PetSiegelCuspSpace Γ k k) :
    peterssonInner k k D F g.1 = peterssonInner k k D h₀.1 g.1 := by
  have hpt : ∀ Z, peterssonIntegrand k k F g.1 Z =
      peterssonIntegrand k k h₀.1 g.1 Z + peterssonIntegrand k k R g.1 Z := fun Z ↦ by
    change ((Z.imMat.det ^ k : ℝ) : ℂ) *
        (∑ σ : Fin (k - k) → Fin 2, star ((F Z).1 σ) *
          (symPowMap (k - k) (Z.imMat.map Complex.ofReal) (g.1 Z)).1 σ) =
      ((Z.imMat.det ^ k : ℝ) : ℂ) *
        (∑ σ : Fin (k - k) → Fin 2, star ((h₀.1 Z).1 σ) *
          (symPowMap (k - k) (Z.imMat.map Complex.ofReal) (g.1 Z)).1 σ) +
      ((Z.imMat.det ^ k : ℝ) : ℂ) *
        (∑ σ : Fin (k - k) → Fin 2, star ((R Z).1 σ) *
          (symPowMap (k - k) (Z.imMat.map Complex.ofReal) (g.1 Z)).1 σ)
    simp only [hdecomp Z, Submodule.coe_add, Pi.add_apply, star_add, add_mul,
      Finset.sum_add_distrib, mul_add]
  rw [peterssonInner_eq_integral]
  simp_rw [hpt]
  rw [MeasureTheory.integral_add (hint g).1 (hint g).2, ← peterssonInner_eq_integral,
    ← peterssonInner_eq_integral, horth g, add_zero]

/-- **Uniqueness of Concrete Petersson Holomorphic Projection on $\mathbb{H}_2$**: on any
measurable fundamental domain $D$ of $\Gamma$ with `siegelVolume D < ⊤`, if two cusp forms
$h_1, h_2 \in S_k(\Gamma)$ have the same Petersson inner product against all $g \in S_k(\Gamma)$,
then $h_1 = h_2$. -/
theorem nearlyHol_petersson_holProj_unique {Γ : Subgroup (GSp4Pos ℝ)} {k : ℕ}
    [Countable (projSubgroup Γ)] (hΓ : ∀ γ ∈ Γ, gspSimilitude γ.1 = 1)
    {D : Set SiegelUpperHalf}
    (hD : MeasureTheory.IsFundamentalDomain (projSubgroup Γ) D siegelVolume)
    (hDfin : siegelVolume D < ⊤) (h₁ h₂ : PetSiegelCuspSpace Γ k k)
    (heq : ∀ g : PetSiegelCuspSpace Γ k k,
      peterssonInner k k D h₁.1 g.1 = peterssonInner k k D h₂.1 g.1) :
    h₁ = h₂ := by
  have hneg_mem : IsSiegelCuspForm Γ k k ((-1 : ℂ) • h₂.1) :=
    (PetSiegelCuspSpace Γ k k).smul_mem (-1 : ℂ) h₂.2
  have hsub : peterssonInner k k D (h₁ - h₂).1 (h₁ - h₂).1 = 0 := by
    have hneg : (h₁ - h₂).1 = h₁.1 + (-1 : ℂ) • h₂.1 := funext fun Z ↦ by simp [sub_eq_add_neg]
    have h1 : peterssonInner k k D (h₁.1 + (-1 : ℂ) • h₂.1) (h₁ - h₂).1 = 0 := by
      rw [peterssonInner_add_left h₁.2 hneg_mem (h₁ - h₂).2 hDfin, peterssonInner_smul_left,
        heq (h₁ - h₂)]
      simp
    simpa only [← hneg] using h1
  by_contra hne
  have hne' : (h₁ - h₂).1 ≠ 0 := by
    intro h0; exact hne (sub_eq_zero.mp (Subtype.ext h0))
  have hpos := peterssonInner_self_pos_of_ne_zero hΓ le_rfl (h₁ - h₂).2 hne' hD hDfin
  rw [hsub, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

end OrthogonalHolomorphicProjection

/-! ### 4. Finite-Dimensionality, Odd-Prime $\ell \ge 11$ Integrality, Ground & Sharpness -/

section FiniteDimIntegralityAndSharpness

/-- **Explicit Finite-Dimensionality of $N_{k,\mathrm{MS}}^r$**: if each holomorphic component space
$M_j$ satisfies the genus-$2$ Sturm vanishing criterion at trace bound $B$, then
$N_{k,\mathrm{MS}}^r$ is finite-dimensional over $K$ with
$\dim_K N_{k,\mathrm{MS}}^r \le (r + 1) \cdot 5 (B + 1)^3$. -/
theorem nearlyHol_shimuraSpace_finiteDimensional {K : Type*} [Field K] [CharZero K]
    [Invertible (2 : K)] {k : K} {r B : ℕ}
    (M : Fin (r + 1) → Submodule K (SiegelQExp K))
    (hε : ∀ j : Fin (r + 1), maassShimPochhammer K (k - 2 * (j.1 : K)) j.1 ≠ 0)
    (hsturm : ∀ j : Fin (r + 1), ∀ f ∈ M j,
      (∀ T ∈ sturmBox B, f.coeff T = 0) → f = 0) :
    FiniteDimensional K (nearlyHolShimuraSpace K k M) ∧
      Module.finrank K (nearlyHolShimuraSpace K k M) ≤ (r + 1) * (5 * (B + 1) ^ 3) := by
  have hMj : ∀ j : Fin (r + 1),
      FiniteDimensional K (M j) ∧ Module.finrank K (M j) ≤ 5 * (B + 1) ^ 3 := fun j ↦ by
    let trunc : M j →ₗ[K] (sturmBox B → Fin 1 → K) :=
      { toFun := fun f T _ ↦ f.1.coeff T.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective trunc := by
      rw [injective_iff_map_eq_zero]; intro f hf
      exact Subtype.ext (hsturm j f.1 f.2 fun T hT ↦ congrFun (congrFun hf ⟨T, hT⟩) 0)
    obtain ⟨hfin, _, hcube⟩ := sturmSiegel_finiteDimensional_of_injective trunc hinj
    exact ⟨hfin, by simpa only [mul_one] using hcube⟩
  let _ : ∀ j : Fin (r + 1), FiniteDimensional K (M j) := fun j ↦ (hMj j).1
  let e := nearlyHolShimuraEquiv M hε
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, Module.finrank_pi_fintype]
  calc ∑ j : Fin (r + 1), Module.finrank K (M j)
      ≤ ∑ _j : Fin (r + 1), (5 * (B + 1) ^ 3) := Finset.sum_le_sum fun j _ ↦ (hMj j).2
    _ = (r + 1) * (5 * (B + 1) ^ 3) := by simp

/-- Explicit $\mathbb{Z}$-integral Sturm projection denominator
$D_{\mathrm{proj}}(k, r) = \prod_{j=1}^r (2k - 2j - 3)(2k - 2j - 4) \in \mathbb{Z}$. -/
abbrev nearlyHolProjDenom (k : ℤ) (r : ℕ) : ℤ := nearlyHolSturmDenom ℤ k r

/-- **Cleared-Denominator $\mathbb{Z}$-Integrality of Holomorphic Projection**:
if $F_{\mathbb{Z}} \in \mathrm{MaassShimPoly}\, \mathbb{Z}$ has depth $\le r$ and
$D_{\mathrm{proj}}(k, r) \ne 0$, then
$D_{\mathrm{proj}}(k, r) \cdot \mathrm{HolProj}_k(F_{\mathbb{Z}})$ has $\mathbb{Z}$-integral
Fourier coefficients. -/
theorem nearlyHol_cleared_sturmProj_integral {k : ℤ} {r : ℕ} (hD : nearlyHolProjDenom k r ≠ 0)
    (FZ : MaassShimPoly ℤ) (hdeg : maassShimDepth FZ ≤ r) :
    ∃ gZ : SiegelQExp ℤ,
      SiegelQExp.map (Int.castRingHom ℚ) gZ =
        (nearlyHolProjDenom k r : ℚ) •
          nearlyHolSturmProj ℚ (k : ℚ) (maassShimMap (Int.castRingHom ℚ) FZ) := by
  let tail : ℕ → ℤ := fun deg ↦
    ∏ j ∈ Finset.Ico deg r,
      (2 * k - 2 * ((j + 1 : ℕ) : ℤ) - 3) * (2 * k - 2 * ((j + 1 : ℕ) : ℤ) - 4)
  let gZ : SiegelQExp ℤ :=
    ⟨fun T ↦ ∑ d ∈ FZ.support,
      let deg := d 0 + d 1 + d 2
      tail deg *
        MvPolynomial.eval ![(T.n : ℤ), (T.r : ℤ), (T.m : ℤ)]
          (nearlyHolSturmPoly ℤ (2 * k - 2 * (deg : ℤ) - 3) (d 0) (d 1) (d 2)) *
        (FZ.coeff d).coeff T⟩
  refine ⟨gZ, ?_⟩; ext T
  rw [SiegelQExp.coeff_map, SiegelQExp.coeff_smul]
  have hFsum : maassShimMap (Int.castRingHom ℚ) FZ =
      ∑ d ∈ FZ.support,
        MvPolynomial.monomial d (SiegelQExp.map (Int.castRingHom ℚ) (FZ.coeff d)) := by
    conv_lhs => rw [FZ.as_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ MvPolynomial.map_monomial _ _ _
  change ((∑ d ∈ FZ.support,
      tail (d 0 + d 1 + d 2) *
        MvPolynomial.eval ![(T.n : ℤ), (T.r : ℤ), (T.m : ℤ)]
          (nearlyHolSturmPoly ℤ (2 * k - 2 * ((d 0 + d 1 + d 2 : ℕ) : ℤ) - 3)
            (d 0) (d 1) (d 2)) *
        (FZ.coeff d).coeff T : ℤ) : ℚ) = _
  rw [hFsum, map_sum, SiegelQExp.coeff_sum, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  set deg := d 0 + d 1 + d 2
  have hle : deg ≤ r := le_trans (by
    rw [show deg = d.sum (fun _ e ↦ e) from (nearlyHol_finsupp_deg_eq d).symm]
    exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd) hdeg
  have hsplit : nearlyHolProjDenom k r = nearlyHolSturmDenom ℤ k deg * tail deg :=
    nearlyHol_sturmDenom_split k hle
  have hden_deg : nearlyHolSturmDenom ℚ (k : ℚ) deg ≠ 0 := by
    have hDr : nearlyHolSturmDenom ℚ (k : ℚ) r ≠ 0 := by
      have h1 := nearlyHol_map_sturmDenom (Int.castRingHom ℚ) k r
      simpa only [eq_intCast] using h1 ▸ Int.cast_ne_zero.mpr hD
    exact nearlyHol_sturmDenom_ne_zero_of_le hle hDr
  have hdeg_cast : ((nearlyHolSturmDenom ℤ k deg : ℤ) : ℚ) = nearlyHolSturmDenom ℚ (k : ℚ) deg := by
    simpa only [eq_intCast] using nearlyHol_map_sturmDenom (Int.castRingHom ℚ) k deg
  have heval :
      ((MvPolynomial.eval ![(T.n : ℤ), (T.r : ℤ), (T.m : ℤ)]
          (nearlyHolSturmPoly ℤ (2 * k - 2 * (deg : ℤ) - 3) (d 0) (d 1) (d 2)) : ℤ) : ℚ) =
        MvPolynomial.eval ![(T.n : ℚ), (T.r : ℚ), (T.m : ℚ)]
          (nearlyHolSturmPoly ℚ (2 * (k : ℚ) - 2 * (deg : ℚ) - 3) (d 0) (d 1) (d 2)) := by
    have hvec : (fun i ↦ (Int.castRingHom ℚ) (![(T.n : ℤ), (T.r : ℤ), (T.m : ℤ)] i)) =
        ![(T.n : ℚ), (T.r : ℚ), (T.m : ℚ)] :=
      funext (nearlyHol_fin3_elim (by simp) (by simp) (by simp))
    have hhom := MvPolynomial.hom_eval₂
      (nearlyHolSturmPoly ℤ (2 * k - 2 * (deg : ℤ) - 3) (d 0) (d 1) (d 2))
      (RingHom.id ℤ) (Int.castRingHom ℚ) ![(T.n : ℤ), (T.r : ℤ), (T.m : ℤ)]
    rw [RingHom.comp_id, hvec] at hhom
    have hmap := MvPolynomial.eval_map (Int.castRingHom ℚ) ![(T.n : ℚ), (T.r : ℚ), (T.m : ℚ)]
      (nearlyHolSturmPoly ℤ (2 * k - 2 * (deg : ℤ) - 3) (d 0) (d 1) (d 2))
    rw [nearlyHol_map_sturmPoly] at hmap
    have hcomb := hhom.trans hmap.symm
    simpa only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, eq_intCast, map_sub, map_mul,
      map_ofNat, map_natCast] using hcomb
  rw [nearlyHol_sturmProj_monomial, SiegelQExp.coeff_map, eq_intCast, Int.cast_mul, Int.cast_mul,
    hsplit, Int.cast_mul, hdeg_cast, heval]
  unfold nearlyHolSturmWeight
  simp only [show d 0 + d 1 + d 2 = deg from rfl]; field_simp [hden_deg]

/-- **Odd-Prime $\ell \ge 11$ Integrality of Sturm Holomorphic Projection**:
if $\ell \ge 11$ is prime and avoids the Sturm denominator factors $k - j - 2$ and
$2k - 2j - 3$ for $1 \le j \le r$, then $\ell \nmid D_{\mathrm{proj}}(k, r)$ and every Fourier
coefficient of $\mathrm{HolProj}_k(F_{\mathbb{Z}})$ is $\ell$-integral (its rational denominator
is coprime to $\ell$). -/
theorem nearlyHol_sturmProj_ell_integral {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (h11 : 11 ≤ ℓ)
    {k : ℤ} {r : ℕ}
    (havoid : ∀ j < r, ¬ ((ℓ : ℤ) ∣ k - ((j + 1 : ℕ) : ℤ) - 2) ∧
      ¬ ((ℓ : ℤ) ∣ 2 * k - 2 * ((j + 1 : ℕ) : ℤ) - 3))
    (FZ : MaassShimPoly ℤ) (hdeg : maassShimDepth FZ ≤ r) :
    ¬ ((ℓ : ℤ) ∣ nearlyHolProjDenom k r) ∧
      nearlyHolProjDenom k r ≠ 0 ∧
      ∀ T : HalfIntSym2Pos,
        Nat.Coprime ℓ
          ((nearlyHolSturmProj ℚ (k : ℚ) (maassShimMap (Int.castRingHom ℚ) FZ)).coeff T).den := by
  have hnotD : ¬ ((ℓ : ℤ) ∣ nearlyHolProjDenom k r) :=
    nearlyHol_sturmDenom_not_dvd_of_prime hℓ h11 havoid
  have hDne : nearlyHolProjDenom k r ≠ 0 := fun h0 ↦ hnotD (h0 ▸ dvd_zero _)
  refine ⟨hnotD, hDne, fun T ↦ ?_⟩
  obtain ⟨gZ, hgZ⟩ := nearlyHol_cleared_sturmProj_integral hDne FZ hdeg
  have hT := congrArg (fun f : SiegelQExp ℚ ↦ f.coeff T) hgZ
  rw [SiegelQExp.coeff_map, eq_intCast, SiegelQExp.coeff_smul] at hT
  set q : ℚ := (nearlyHolSturmProj ℚ (k : ℚ) (maassShimMap (Int.castRingHom ℚ) FZ)).coeff T
  have hdvd_den : q.den ∣ (nearlyHolProjDenom k r).natAbs := by
    have hmul : (q.num : ℤ) * nearlyHolProjDenom k r = (gZ.coeff T : ℤ) * (q.den : ℤ) := by
      have hrat : ((q.num : ℤ) * nearlyHolProjDenom k r : ℚ) =
          ((gZ.coeff T : ℤ) * (q.den : ℤ) : ℚ) := by
        have hqnum := q.mul_den_eq_num
        have hmul' : (q * (nearlyHolProjDenom k r : ℚ)) * (q.den : ℚ) =
            (gZ.coeff T : ℚ) * (q.den : ℚ) := by rw [mul_comm q, ← hT]
        linear_combination hmul' - (nearlyHolProjDenom k r : ℚ) * hqnum
      exact_mod_cast hrat
    have hcop : IsCoprime (q.den : ℤ) q.num := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa only [Int.gcd, Int.natAbs_natCast] using Nat.coprime_iff_gcd_eq_one.mp q.reduced.symm
    exact Int.ofNat_dvd_left.mp (hcop.dvd_of_dvd_mul_left ⟨gZ.coeff T, by linarith⟩)
  have hcopD : Nat.Coprime ℓ (nearlyHolProjDenom k r).natAbs :=
    hℓ.coprime_iff_not_dvd.mpr fun h ↦ hnotD (Int.ofNat_dvd_left.mpr h)
  exact hcopD.coprime_dvd_right hdvd_den

private lemma nearlyHol_diagOne_n : HalfIntSym2Pos.diagOne.n = 1 := rfl

/-- **Concrete Ground Instance ($\ell = 11$, $k = 6$, $r \in \{1, 2\}$)**:
$D_{\mathrm{proj}}(6, 1) = 42$ and $D_{\mathrm{proj}}(6, 2) = 840$ are coprime to $\ell = 11$,
$\mathrm{HolProj}_6(u_0 q^{I_2}) = \tfrac{1}{3} q^{I_2}$ has denominator $3$ coprime to $11$, and
$\mathrm{HolProj}_6(\delta_4(q^{I_2})) = 0$. -/
theorem nearlyHol_ground_ell11_k6 :
    nearlyHolProjDenom 6 1 = 42 ∧
      nearlyHolProjDenom 6 2 = 840 ∧
      Nat.Coprime 11 (nearlyHolProjDenom 6 2).natAbs ∧
      (nearlyHolSturmProj ℚ (6 : ℚ)
        (MvPolynomial.X 0 * maassShimHolEmbed ℚ (maassShimMode ℚ HalfIntSym2Pos.diagOne))).coeff
          HalfIntSym2Pos.diagOne = (1 / 3 : ℚ) ∧
      nearlyHolSturmProj ℚ (6 : ℚ)
        (maassShimDelta ℚ (4 : ℚ)
          (maassShimHolEmbed ℚ (maassShimMode ℚ HalfIntSym2Pos.diagOne))) = 0 := by
  have hd1 : nearlyHolProjDenom 6 1 = 42 := by
    rw [nearlyHolProjDenom, nearlyHol_sturmDenom_succ, nearlyHol_sturmDenom_zero]; norm_num
  have hd2 : nearlyHolProjDenom 6 2 = 840 := by
    rw [nearlyHolProjDenom, nearlyHol_sturmDenom_succ, ← nearlyHolProjDenom, hd1]; norm_num
  have hc : (nearlyHolSturmProj ℚ (6 : ℚ)
      (MvPolynomial.X 0 * maassShimHolEmbed ℚ (maassShimMode ℚ HalfIntSym2Pos.diagOne))).coeff
        HalfIntSym2Pos.diagOne = (1 / 3 : ℚ) := by
    rw [(nearlyHol_sturmProj_deg1 (K := ℚ) (k := 6) (by norm_num) (by norm_num) _ _).1,
      nearlyHol_diagOne_n, maassShim_coeff_mode]; norm_num
  have hkill : nearlyHolSturmProj ℚ (6 : ℚ)
      (maassShimDelta ℚ (4 : ℚ)
        (maassShimHolEmbed ℚ (maassShimMode ℚ HalfIntSym2Pos.diagOne))) = 0 := by
    have hden2 : nearlyHolSturmDenom ℚ (6 : ℚ) (maassShimDepth
        (maassShimHolEmbed ℚ (maassShimMode ℚ HalfIntSym2Pos.diagOne)) + 2) ≠ 0 := by
      rw [maassShim_depth_holEmbed, zero_add, nearlyHol_sturmDenom_succ,
        nearlyHol_sturmDenom_succ, nearlyHol_sturmDenom_zero]; norm_num
    simpa only [show (6 : ℚ) - 2 = 4 by norm_num] using
      nearlyHol_sturmProj_delta_eq_zero (K := ℚ) (k := 6)
        (maassShimHolEmbed ℚ (maassShimMode ℚ HalfIntSym2Pos.diagOne)) hden2
  exact ⟨hd1, hd2, by rw [hd2]; decide, hc, hkill⟩

/-- **Sharpness Counterexample 1 (Sturm Pole at $k = 3$)**:
at weight $k = 3$ and depth $r = 1$, $D_{\mathrm{proj}}(3, 1) = 0$ and
$\mathrm{nearlyHolSturmDenom}_{\mathbb{Q}}(3, 1) = 0$. -/
theorem nearlyHol_sharpness_pole_k3 :
    nearlyHolProjDenom 3 1 = 0 ∧ nearlyHolSturmDenom ℚ (3 : ℚ) 1 = 0 :=
  ⟨by rw [nearlyHolProjDenom, nearlyHol_sturmDenom_succ, nearlyHol_sturmDenom_zero]; norm_num,
   by rw [nearlyHol_sturmDenom_succ, nearlyHol_sturmDenom_zero]; norm_num⟩

/-- **Sharpness Counterexample 2 (Depth Exceeding Weight $k \le 2r$)**:
at weight $k = 2$ and $r = 1$, $\varepsilon_2(k - 2, 1) = \varepsilon_2(0, 1) = 0$ and
$\delta_{k - 2}(1) = 0$, so the Shimura map $f_1 \mapsto \delta_{k - 2}(C(f_1))$ fails to be
injective on $M_0 = \mathbb{Q} \cdot 1$. -/
theorem nearlyHol_sharpness_depth_exceeds_weight :
    maassShimPochhammer ℚ ((2 : ℚ) - 2 * (1 : ℚ)) 1 = 0 ∧
      maassShimDeltaIter ℚ ((2 : ℚ) - 2 * (1 : ℚ)) 1 (maassShimHolEmbed ℚ (1 : SiegelQExp ℚ)) =
        0 ∧
      (1 : SiegelQExp ℚ) ≠ 0 := by
  have h0 : (2 : ℚ) - 2 * (1 : ℚ) = 0 := by ring
  rw [h0]
  refine ⟨by rw [maassShim_pochhammer_succ, maassShim_pochhammer_zero]; norm_num, ?_, ?_⟩
  · rw [maassShim_deltaIter_succ, maassShim_deltaIter_zero, Nat.cast_zero, mul_zero, add_zero,
      map_one]
    exact maassShim_sharpness_singular_weight_zero.1
  · intro h; have hc := congrArg (fun f : SiegelQExp ℚ ↦ f.coeff 0) h; simp at hc

/-- **Sharpness Counterexample 3 (Actual $\ell = 11$ Denominator Pole at $k = 14$, $r = 1$)**:
when $k = 14 \equiv 3 \pmod{11}$, $11 \mid D_{\mathrm{proj}}(14, 1) = 506$ and
$\mathrm{HolProj}_{14}(u_0 q^{I_2})$ has $I_2$-th coefficient $1 / 11$, whose denominator is
divisible by $\ell = 11$. -/
theorem nearlyHol_sharpness_ell11_k14_pole :
    nearlyHolProjDenom 14 1 = 506 ∧
      ((11 : ℤ) ∣ nearlyHolProjDenom 14 1) ∧
      (nearlyHolSturmProj ℚ (14 : ℚ)
        (MvPolynomial.X 0 * maassShimHolEmbed ℚ (maassShimMode ℚ HalfIntSym2Pos.diagOne))).coeff
          HalfIntSym2Pos.diagOne = (1 / 11 : ℚ) ∧
      11 ∣ ((nearlyHolSturmProj ℚ (14 : ℚ)
        (MvPolynomial.X 0 * maassShimHolEmbed ℚ (maassShimMode ℚ HalfIntSym2Pos.diagOne))).coeff
          HalfIntSym2Pos.diagOne).den := by
  have hd : nearlyHolProjDenom 14 1 = 506 := by
    rw [nearlyHolProjDenom, nearlyHol_sturmDenom_succ, nearlyHol_sturmDenom_zero]; norm_num
  have hc : (nearlyHolSturmProj ℚ (14 : ℚ)
      (MvPolynomial.X 0 * maassShimHolEmbed ℚ (maassShimMode ℚ HalfIntSym2Pos.diagOne))).coeff
        HalfIntSym2Pos.diagOne = (1 / 11 : ℚ) := by
    rw [(nearlyHol_sturmProj_deg1 (K := ℚ) (k := 14) (by norm_num) (by norm_num) _ _).1,
      nearlyHol_diagOne_n, maassShim_coeff_mode]; norm_num
  exact ⟨hd, by rw [hd]; norm_num, hc, by rw [hc]; norm_num⟩

end FiniteDimIntegralityAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
