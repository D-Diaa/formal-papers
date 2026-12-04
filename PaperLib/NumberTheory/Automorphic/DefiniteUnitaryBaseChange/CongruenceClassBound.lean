/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.AdelicLatticeClass
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.AlgebraicModularForms
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArthurParameterWeights
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.DefiniteClassNumber
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.HermitianLatticeFiniteness
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.UnitaryCongruenceIndex
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.UnitaryCongruenceSharpness
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.UnitaryCongruenceSubgroups

import Mathlib.GroupTheory.Coset.Card
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Unconditional Congruence Double-Coset and Algebraic Modular Form Dimension Bounds

Capstone quantitative bounds on congruence double-coset class numbers and algebraic modular form
spaces for definite unitary groups $\mathrm{U}(J)$ over imaginary quadratic CM fields $K$, strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `[Finite ...]`
hypotheses:

1. **Abstract double-coset & form dimension bounds**: for any subgroups $\Gamma, K' \le U \le K$ of
   a group $G$, $|\Gamma \backslash G / U| \le |\Gamma \backslash G / K| \cdot [K : K']$,
   $\dim_{\mathbb{k}} M(\Gamma, U; V) \le |\Gamma \backslash G / U| \cdot \dim_{\mathbb{k}} V$, and
   matching bounds for `AlgModFormSpace`.
2. **Theorem A (All-level congruence double-coset bounds)**: for every imaginary quadratic $K$,
   totally definite $J \in M_n(K)$, level $N > 0$, and $K(N) \le U \le K(1)$,
   $|\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / U| \le
   h(K, J) \cdot N^{2 n^2}$, sharpened to $h(K, J) \cdot C_{\mathrm{ram}}(K, J_0) \cdot
   N^{n^2 + 1}$ for integral $J_0$, and yielding an unconditional existential constant $C > 0$
   for arbitrary (not necessarily integral) totally definite $J$.
3. **Theorem B (Split-level & prime-power stabilization)**: at split levels ($N^{n^2}$) and every
   prime power $p^a$ ($p^{a_0 n^2} (p^a)^{n^2}$).
4. **Theorem C (Joint level-and-weight polynomiality)**: combining Theorem A/B with the polynomial
   $\mathrm{U}(n)$ Weyl dimension bound yields $\dim M(\Gamma, U; V_d) \le
   C \cdot N^{n^2 + 1} \cdot (\mathrm{weightSpread}(d) + 1)^{\binom{n}{2}}$.
5. **Theorem D (Gaussian $K = \mathbb{Q}(i)$, $J = I_n$ corollaries & sharpness)**: explicit
   constants $2^{2 n^2}$ (all $n$), $2^{18} N^{10}$ and split $N^9$ (for $n = 3$, plus doubled
   cubic weight bound), rank-$1$ closed form $\le 4 N^2$, exact stabilizer order $4$ and mass $1/4$,
   inert-prime lower bound $(\prod_{p \in S} (p + 1)) / 4$, concrete witness $8 \le |X_{K(21)}|$,
   and asymptotic non-existence of any $O(N)$ bound at $n = 1$ via Dirichlet $L$-function boundary
   convergence for the nontrivial mod-$4$ character.

## References
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS
  **16** (1963), 5–30.
* G. Shimura, *Arithmetic of Unitary Groups*, Ann. of Math. (2) **79** (1964), 369–409.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61–93.
* W. T. Gan, J. P. Hanke, and J.-K. Yu, *On an exact mass formula of Shimura*, Duke Math. J.
  **107** (2001), 103–133.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque **336** (2011), §1–2.
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain Matrix Module NumberField Submodule
open scoped BigOperators ComplexConjugate ComplexOrder MatrixGroups NumberField Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Abstract Double-Coset Cardinality and Algebraic Modular Form Dimension Bounds -/

section AbstractDoubleCosetBounds

variable {G : Type*} [Group G]

/-- **Change-of-Level Double-Coset Cardinality Bound**: for $K' \le K \le G$ with
$[K : K'] < \infty$ and finite $\Gamma \backslash G / K$,
$|\Gamma \backslash G / K'| \le |\Gamma \backslash G / K| \cdot [K : K']$. -/
theorem natCard_doubleCosetQuotient_le_mul_relIndex (Γ : Subgroup G) {K' K : Subgroup G}
    (_hK : K' ≤ K) (hidx : K'.relIndex K ≠ 0) (hfin : Finite (DoubleCosetQuotient Γ K)) :
    Nat.card (DoubleCosetQuotient Γ K') ≤
      Nat.card (DoubleCosetQuotient Γ K) * K'.relIndex K := by
  have _ := hfin
  have _ : Finite (K ⧸ K'.subgroupOf K) := Subgroup.index_ne_zero_iff_finite.mp hidx
  let φ : DoubleCosetQuotient Γ K × (K ⧸ K'.subgroupOf K) → DoubleCosetQuotient Γ K' :=
    fun p ↦ Quotient.liftOn p.2 (fun k : K ↦ DoubleCosetQuotient.mk Γ K' (Quotient.out p.1 * k.1))
      fun k₁ k₂ hrel ↦ Quotient.sound
        ⟨1, Γ.one_mem, k₁.1⁻¹ * k₂.1,
          (QuotientGroup.leftRel_apply (s := K'.subgroupOf K)).mp hrel, by group⟩
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨h, rfl⟩ := Quotient.exists_rep y
    let x := DoubleCosetQuotient.mk Γ K h
    obtain ⟨γ, hγ, k, hk, hEq⟩ :=
      (Quotient.exact (Quotient.out_eq x) : doubleCosetRel Γ K (Quotient.out x) h)
    refine ⟨(x, QuotientGroup.mk ⟨k, hk⟩), Quotient.sound ⟨γ, hγ, 1, K'.one_mem, ?_⟩⟩
    rw [mul_one, ← mul_assoc, hEq]
  exact (Nat.card_le_card_of_surjective φ hsurj).trans_eq (Nat.card_prod _ _)

/-- **Intermediate-Level Double-Coset Bounds**: for $K' \le U \le K$ with $[K : K'] < \infty$ and
finite $\Gamma \backslash G / K$,
$|\Gamma \backslash G / U| \le |\Gamma \backslash G / K'| \le
|\Gamma \backslash G / K| \cdot [K : K']$. -/
theorem natCard_doubleCosetQuotient_le_of_le (Γ : Subgroup G) {K' U K : Subgroup G}
    (hKU : K' ≤ U) (hUK : U ≤ K) (hidx : K'.relIndex K ≠ 0)
    (hfin : Finite (DoubleCosetQuotient Γ K)) :
    Nat.card (DoubleCosetQuotient Γ U) ≤ Nat.card (DoubleCosetQuotient Γ K') ∧
      Nat.card (DoubleCosetQuotient Γ U) ≤
        Nat.card (DoubleCosetQuotient Γ K) * K'.relIndex K := by
  have _ : Finite (DoubleCosetQuotient Γ K') :=
    finite_doubleCosetQuotient_of_relIndex_ne_zero Γ (hKU.trans hUK) hidx hfin
  have h1 : Nat.card (DoubleCosetQuotient Γ U) ≤ Nat.card (DoubleCosetQuotient Γ K') :=
    Nat.card_le_card_of_surjective (doubleCosetLevelProj Γ hKU)
      (doubleCosetLevelProj_surjective Γ hKU)
  exact ⟨h1, h1.trans (natCard_doubleCosetQuotient_le_mul_relIndex Γ (hKU.trans hUK) hidx hfin)⟩

/-- **Vector-Valued Algebraic Modular Form Dimension Bound**: for any finite-dimensional
$\Gamma$-representation $(\rho, V)$ over a field $\mathbb{k}$ and finite $\Gamma \backslash G / U$,
$\dim_{\mathbb{k}} M(\Gamma, U; V) \le |\Gamma \backslash G / U| \cdot \dim_{\mathbb{k}} V$. -/
theorem finrank_algModFormRepSpace_le {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (Γ U : Subgroup G) (ρ : Representation 𝕜 Γ V)
    (hfin : Finite (DoubleCosetQuotient Γ U)) :
    Module.finrank 𝕜 (algModFormRepSpace Γ U ρ) ≤
      Nat.card (DoubleCosetQuotient Γ U) * Module.finrank 𝕜 V := by
  have _ := hfin
  obtain ⟨_⟩ := nonempty_fintype (DoubleCosetQuotient Γ U)
  rw [finrank_algModFormRepSpace Γ U ρ, Nat.card_eq_fintype_card]
  have hterm : ∀ x : DoubleCosetQuotient Γ U,
      doubleCosetInvariantsFinrank Γ U ρ x ≤ Module.finrank 𝕜 V := fun x ↦
    Quotient.inductionOn x fun g ↦ by
      change doubleCosetInvariantsFinrank Γ U ρ (DoubleCosetQuotient.mk Γ U g) ≤ _
      rw [doubleCosetInvariantsFinrank_mk]; exact Submodule.finrank_le _
  exact (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq (by simp)

/-- **Scalar Algebraic Modular Form Dimension Identity**: for any division ring $\mathbb{k}$ and
finite $\Gamma \backslash G / U$,
$\dim_{\mathbb{k}} M(\Gamma, U; \mathbb{k}) = |\Gamma \backslash G / U|$. -/
theorem finrank_algModFormSpace_eq_natCard {𝕜 : Type*} [DivisionRing 𝕜] (Γ U : Subgroup G)
    (hfin : Finite (DoubleCosetQuotient Γ U)) :
    Module.finrank 𝕜 (algModFormSpace Γ U 𝕜) = Nat.card (DoubleCosetQuotient Γ U) := by
  have _ := hfin
  obtain ⟨_⟩ := nonempty_fintype (DoubleCosetQuotient Γ U)
  rw [finrank_algModFormSpace Γ U, Nat.card_eq_fintype_card]

/-- **Class-Set Algebraic Modular Form Dimension Bound** (bridge to `AlgebraicModularForms`):
$\dim_{\mathbb{C}} \mathrm{AlgModFormSpace}(I, \Gamma, \rho) \le |I| \cdot \dim_{\mathbb{C}} V$. -/
theorem finrank_AlgModFormSpace_le {I : Type*} [Fintype I] {Γ : I → Type*} [∀ i, Group (Γ i)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)) :
    Module.finrank ℂ (AlgModFormSpace I Γ ρ) ≤ Fintype.card I * Module.finrank ℂ V := by
  rw [finrank_algModFormSpace_eq_sum_fiber_finrank]
  exact (Finset.sum_le_sum fun i _ ↦ Submodule.finrank_le _).trans_eq (by simp)

end AbstractDoubleCosetBounds

/-! ### 2. Theorem A: Unconditional All-Level Congruence Double-Coset Cardinality Bounds -/

section TheoremA

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

/-- **Universal Quadratic-Exponent Bound** (all ranks $n \in \mathbb{N}$ via positive-definiteness
at one complex embedding): $|\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / U|
\le h(K, J) \cdot N^{2 n^2}$. -/
theorem natCard_doubleCosetQuotient_unitary_le_quad_of_posDef (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ} (hpos : (J.map τ).PosDef)
    {N : ℕ} (hN : 0 < N) {U : Subgroup (finiteAdelicUnitary K J)}
    (hKU : unitaryPrincipalCongruence K J N ≤ U) (hUK : U ≤ unitaryLevelOneSubgroup K J) :
    Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range U) ≤
      unitaryClassNumber K J * N ^ (2 * n ^ 2) :=
  ((natCard_doubleCosetQuotient_le_of_le (cmRatToFiniteAdelicU K J).range hKU hUK
    (relIndex_unitaryPrincipalCongruence_le_universal K J hN).2
    (finite_doubleCosetQuotient_unitaryLevelOne_of_posDef hdeg hpos)).2).trans <|
    Nat.mul_le_mul_left _ (relIndex_unitaryPrincipalCongruence_le_quad K J hdeg hN)

/-- **Theorem A (Universal Quadratic-Exponent Bound)**: for every imaginary quadratic CM field $K$,
totally definite $J$, level $N > 0$, and $K(N) \le U \le K(1)$,
$|\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / U| \le
h(K, J) \cdot N^{2 n^2}$. -/
theorem natCard_doubleCosetQuotient_unitary_le_quad (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJ : IsTotallyDefiniteHermitianMatrix J)
    {N : ℕ} (hN : 0 < N) {U : Subgroup (finiteAdelicUnitary K J)}
    (hKU : unitaryPrincipalCongruence K J N ≤ U) (hUK : U ≤ unitaryLevelOneSubgroup K J) :
    Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range U) ≤
      unitaryClassNumber K J * N ^ (2 * n ^ 2) :=
  let ⟨τ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  natCard_doubleCosetQuotient_unitary_le_quad_of_posDef hdeg (hJ.2.2.2 τ) hN hKU hUK

/-- **Sharp Degree $d_n = n^2 + 1$ Bound** (all ranks $n \in \mathbb{N}$ via positive-definiteness
at one embedding $\tau$): for integral $J_0 \in M_n(\mathcal{O}_K)$,
$|\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / U| \le
h(K, J) \cdot C_{\mathrm{ram}}(K, J_0) \cdot N^{n^2 + 1}$. -/
theorem natCard_doubleCosetQuotient_unitary_le_sharp_of_posDef (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K)) {τ : K →+* ℂ}
    (hpos : ((J₀.map (algebraMap (𝓞 K) K)).map τ).PosDef)
    {N : ℕ} (hN : 0 < N) {U : Subgroup (finiteAdelicUnitary K (J₀.map (algebraMap (𝓞 K) K)))}
    (hKU : unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) N ≤ U)
    (hUK : U ≤ unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K))) :
    Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K (J₀.map (algebraMap (𝓞 K) K))).range U) ≤
      unitaryClassNumber K (J₀.map (algebraMap (𝓞 K) K)) * unitaryCongruenceRamConst J₀ *
        N ^ (n ^ 2 + 1) := by
  let J := J₀.map (algebraMap (𝓞 K) K)
  obtain ⟨hH, hdet⟩ := isCMHermitian_and_isUnit_det_of_posDef_map hpos
  rw [mul_assoc]
  exact ((natCard_doubleCosetQuotient_le_of_le (cmRatToFiniteAdelicU K J).range hKU hUK
    (relIndex_unitaryPrincipalCongruence_le_universal K J hN).2
    (finite_doubleCosetQuotient_unitaryLevelOne_of_posDef hdeg hpos)).2).trans <|
    Nat.mul_le_mul_left _ (relIndex_unitaryPrincipalCongruence_le_sharp hdeg J₀ hH hdet hN)

/-- **Theorem A (Unconditional All-Level Sharp Bound, $d_n = n^2 + 1$)**: for every imaginary
quadratic CM field $K$, integral $J_0 \in M_n(\mathcal{O}_K)$ with totally definite $J$, level
$N > 0$, and $K(N) \le U \le K(1)$,
$|\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / U| \le
h(K, J) \cdot C_{\mathrm{ram}}(K, J_0) \cdot N^{n^2 + 1}$. -/
theorem natCard_doubleCosetQuotient_unitary_le_sharp (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hJ : IsTotallyDefiniteHermitianMatrix (J₀.map (algebraMap (𝓞 K) K)))
    {N : ℕ} (hN : 0 < N) {U : Subgroup (finiteAdelicUnitary K (J₀.map (algebraMap (𝓞 K) K)))}
    (hKU : unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) N ≤ U)
    (hUK : U ≤ unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K))) :
    Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K (J₀.map (algebraMap (𝓞 K) K))).range U) ≤
      unitaryClassNumber K (J₀.map (algebraMap (𝓞 K) K)) * unitaryCongruenceRamConst J₀ *
        N ^ (n ^ 2 + 1) :=
  let ⟨τ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  natCard_doubleCosetQuotient_unitary_le_sharp_of_posDef hdeg J₀ (hJ.2.2.2 τ) hN hKU hUK

private lemma finiteAdelicUnitary_natScale {n : ℕ} (J : Matrix (Fin n) (Fin n) K) {m : ℕ}
    (hm : 0 < m) :
    finiteAdelicUnitary K ((m : K) • J) = finiteAdelicUnitary K J := by
  let _ : StarRing (FiniteAdeleRing (𝓞 K) K) := cmFiniteAdeleStarRing K
  let ι := algebraMap K (FiniteAdeleRing (𝓞 K) K)
  have hm_unit : IsUnit (ι (m : K)) :=
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')).map ι
  have hmap : ((m : K) • J).map ι = ι (m : K) • J.map ι :=
    Matrix.ext fun i j ↦ by simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  ext g; rw [mem_finiteAdelicUnitary_iff, mem_finiteAdelicUnitary_iff]
  change g.val * ((m : K) • J).map ι * g.valᴴ = ((m : K) • J).map ι ↔
    g.val * J.map ι * g.valᴴ = J.map ι
  rw [hmap, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ hm_unit.mul_left_cancel (congrFun (congrFun h i) j),
    fun h ↦ by rw [h]⟩

omit [NumberField K] [IsCMField K] in
private lemma posDef_natScale_map {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ}
    (hpos : (J.map τ).PosDef) {m : ℕ} (hm : 0 < m) :
    (((m : K) • J).map τ).PosDef := by
  have hmap : ((m : K) • J).map τ = (m : ℂ) • J.map τ :=
    Matrix.ext fun i j ↦ by simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [hmap]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_natCast, hpos.1.eq],
    fun x hx ↦ ?_⟩
  have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * ((m : ℂ) • J.map τ) i j * xj) =
      (m : ℂ) * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * J.map τ i j * xj) := by
    rw [Finsupp.mul_sum]; refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [Finsupp.mul_sum]; refine Finsupp.sum_congr fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [hquad, Complex.lt_def]
  have hxpos := Complex.lt_def.mp (hpos.2 hx)
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero] at hxpos ⊢
  exact ⟨mul_pos (Nat.cast_pos.mpr hm) hxpos.1, by rw [← hxpos.2, mul_zero]⟩

private lemma unitaryCongruenceRamConst_pos (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K)) {τ : K →+* ℂ}
    (hpos : ((J₀.map (algebraMap (𝓞 K) K)).map τ).PosDef) :
    0 < unitaryCongruenceRamConst J₀ := by
  obtain ⟨hH, hdet⟩ := isCMHermitian_and_isUnit_det_of_posDef_map hpos
  have h1 := relIndex_unitaryPrincipalCongruence_le_sharp hdeg J₀ hH hdet (N := 1) Nat.one_pos
  rw [unitaryPrincipalCongruence_one, Subgroup.relIndex_self, one_pow, mul_one] at h1
  omega

/-- **Theorem A (Unconditional Existential Degree-$d_n$ Polynomial Bound for Arbitrary $J$)**:
for EVERY imaginary quadratic CM field $K$ and EVERY positive-definite Hermitian matrix
$J \in M_n(K)$ (not necessarily integral), there exists $C > 0$ such that for all $N > 0$ and all
$K(N) \le U \le K(1)$,
$|\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / U| \le C \cdot N^{n^2 + 1}$. -/
theorem exists_poly_bound_doubleCosetQuotient_unitary_of_posDef (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ} (hpos : (J.map τ).PosDef) :
    ∃ C : ℕ, 0 < C ∧ ∀ {N : ℕ}, 0 < N →
      ∀ {U : Subgroup (finiteAdelicUnitary K J)},
        unitaryPrincipalCongruence K J N ≤ U → U ≤ unitaryLevelOneSubgroup K J →
        Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range U) ≤
          C * N ^ (n ^ 2 + 1) := by
  obtain ⟨m, _, hm, _, hstd⟩ := exists_standardHermitianLattice_mem_bounded hdeg hpos
  have hmJ : ∀ i j : Fin n, ∃ c : 𝓞 K, (m : K) * J i j = algebraMap (𝓞 K) K c := fun i j ↦ by
    have hsingle : ∀ a : Fin n, (Pi.single a (1 : K) : Fin n → K) ∈ standardHermitianLattice K n :=
      fun a k ↦ by by_cases hka : k = a
                   · subst hka; exact ⟨1, by simp⟩
                   · exact ⟨0, by simp [Pi.single_eq_of_ne hka]⟩
    have hform : hermitianForm K J (Pi.single i 1) (Pi.single j 1) = J i j := by
      rw [hermitianForm_eq_dotProduct]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.single_apply]
      rw [Finset.sum_eq_single i (fun a _ hai ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [hai]) (fun hi ↦ absurd (Finset.mem_univ i) hi),
        Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
    simpa only [hform] using hstd.2 _ (hsingle i) _ (hsingle j)
  let J₀ : Matrix (Fin n) (Fin n) (𝓞 K) := Matrix.of fun i j ↦ (hmJ i j).choose
  have hJ₀_map : J₀.map (algebraMap (𝓞 K) K) = (m : K) • J :=
    Matrix.ext fun i j ↦ (hmJ i j).choose_spec.symm
  let J' := J₀.map (algebraMap (𝓞 K) K)
  have hpos' : (J'.map τ).PosDef := by
    change ((J₀.map (algebraMap (𝓞 K) K)).map τ).PosDef
    rw [hJ₀_map]; exact posDef_natScale_map hpos hm
  have hsub_eq : finiteAdelicUnitary K J = finiteAdelicUnitary K J' := by
    rw [show J' = (m : K) • J from hJ₀_map]; exact (finiteAdelicUnitary_natScale J hm).symm
  let eG : finiteAdelicUnitary K J ≃* finiteAdelicUnitary K J' :=
    MulEquiv.subgroupCongr hsub_eq
  have hU_eq : UnitarySimilitude.U J = UnitarySimilitude.U J' := by
    have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    ext g; rw [UnitarySimilitude.mem_U_iff, UnitarySimilitude.mem_U_iff,
      show J' = (m : K) • J from hJ₀_map, Matrix.mul_smul, Matrix.smul_mul]
    exact ⟨fun h ↦ by rw [h], fun h ↦ Matrix.ext fun i j ↦
      mul_left_cancel₀ hm_ne (congrFun (congrFun h i) j)⟩
  have hΓ_map : (cmRatToFiniteAdelicU K J).range.map eG.toMonoidHom =
      (cmRatToFiniteAdelicU K J').range := by
    ext x; simp only [Subgroup.mem_map, MonoidHom.mem_range]
    refine ⟨fun ⟨_, ⟨γ, rfl⟩, hyx⟩ ↦ ⟨⟨γ.1, hU_eq ▸ γ.2⟩, Subtype.ext (by rw [← hyx]; rfl)⟩,
      fun ⟨γ', hγ'⟩ ↦ ⟨cmRatToFiniteAdelicU K J ⟨γ'.1, hU_eq.symm ▸ γ'.2⟩,
        ⟨⟨γ'.1, hU_eq.symm ▸ γ'.2⟩, rfl⟩, Subtype.ext (by rw [← hγ']; rfl)⟩⟩
  refine ⟨unitaryClassNumber K J' * unitaryCongruenceRamConst J₀,
    Nat.mul_pos (unitaryClassNumber_pos_of_posDef hdeg hpos')
      (unitaryCongruenceRamConst_pos hdeg J₀ hpos'), fun {N} hN {U} hKU hUK ↦ ?_⟩
  let U' : Subgroup (finiteAdelicUnitary K J') := U.map eG.toMonoidHom
  have hKU' : unitaryPrincipalCongruence K J' N ≤ U' := fun x hx ↦
    ⟨eG.symm x, hKU <| (mem_unitaryPrincipalCongruence_iff K J N _).mpr <| by
      obtain ⟨hx1, hx2⟩ := (mem_unitaryPrincipalCongruence_iff K J' N x).mp hx
      obtain ⟨hx1a, hx1b⟩ := (mem_unitaryLevelOneSubgroup_iff K J' x).mp hx1
      exact ⟨(mem_unitaryLevelOneSubgroup_iff K J _).mpr ⟨hx1a, hx1b⟩, hx2⟩, eG.apply_symm_apply x⟩
  have hUK' : U' ≤ unitaryLevelOneSubgroup K J' := fun x ⟨y, hy, hyx⟩ ↦
    (mem_unitaryLevelOneSubgroup_iff K J' x).mpr <| by
      subst hyx; exact (mem_unitaryLevelOneSubgroup_iff K J y).mp (hUK hy)
  have hcard_eq : Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range U) =
      Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K J').range U') := by
    refine Nat.card_congr <| Equiv.ofBijective
      (Quotient.lift (fun g ↦ DoubleCosetQuotient.mk _ U' (eG g))
        fun a b ⟨γ, hγ, k, hk, hEq⟩ ↦ Quotient.sound
          ⟨eG γ, hΓ_map ▸ ⟨γ, hγ, rfl⟩, eG k, ⟨k, hk, rfl⟩, by rw [hEq, map_mul, map_mul]⟩)
      ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ h' ↦ by
        obtain ⟨γ', hγ', k', hk', hEq⟩ := Quotient.exact h'
        obtain ⟨γ, hγ, rfl⟩ := hΓ_map.symm ▸ hγ'
        obtain ⟨k, hk, rfl⟩ := hk'
        exact Quotient.sound ⟨γ, hγ, k, hk, eG.injective (by simpa [map_mul] using hEq)⟩) h,
       fun q' ↦ Quotient.inductionOn q' fun g' ↦
        ⟨DoubleCosetQuotient.mk _ U (eG.symm g'), by
          change DoubleCosetQuotient.mk _ U' (eG (eG.symm g')) = _
          rw [eG.apply_symm_apply]; rfl⟩⟩
  rw [hcard_eq]
  exact natCard_doubleCosetQuotient_unitary_le_sharp_of_posDef hdeg J₀ hpos' hN hKU' hUK'

/-- **Theorem A (Unconditional Existential Degree-$d_n$ Polynomial Bound)**: for EVERY imaginary
quadratic CM field $K$ and EVERY totally definite Hermitian matrix $J \in M_n(K)$, there exists
$C > 0$ such that $|\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / U| \le
C \cdot N^{n^2 + 1}$ for all $N > 0$ and $K(N) \le U \le K(1)$. -/
theorem exists_poly_bound_doubleCosetQuotient_unitary (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJ : IsTotallyDefiniteHermitianMatrix J) :
    ∃ C : ℕ, 0 < C ∧ ∀ {N : ℕ}, 0 < N →
      ∀ {U : Subgroup (finiteAdelicUnitary K J)},
        unitaryPrincipalCongruence K J N ≤ U → U ≤ unitaryLevelOneSubgroup K J →
        Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range U) ≤ C * N ^ (n ^ 2 + 1) :=
  let ⟨τ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  exists_poly_bound_doubleCosetQuotient_unitary_of_posDef hdeg (hJ.2.2.2 τ)

end TheoremA

/-! ### 3. Theorem B: Split-Level ($N^{n^2}$) and Prime-Power Stabilization Bounds -/

section TheoremB

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

/-- **Split-Level Double-Coset Bound ($N^{n^2}$)** (all ranks $n \in \mathbb{N}$ via
positive-definiteness at one embedding $\tau$). -/
theorem natCard_doubleCosetQuotient_unitary_split_le_of_posDef (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ} (hpos : (J.map τ).PosDef)
    {N : ℕ} (hN : 0 < N)
    (hsplit_N : ∀ p ∈ N.primeFactors, ∃ w ∈ primesDividing K p, w ≠ conjPrime K w ∧
      ∃ Jw : GL (Fin n) (w.adicCompletionIntegers K),
        Jw.val.map (w.adicCompletionIntegers K).subtype =
          J.map (algebraMap K (w.adicCompletion K)))
    {U : Subgroup (finiteAdelicUnitary K J)}
    (hKU : unitaryPrincipalCongruence K J N ≤ U) (hUK : U ≤ unitaryLevelOneSubgroup K J) :
    Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range U) ≤
      unitaryClassNumber K J * N ^ (n ^ 2) :=
  ((natCard_doubleCosetQuotient_le_of_le (cmRatToFiniteAdelicU K J).range hKU hUK
    (relIndex_unitaryPrincipalCongruence_le_universal K J hN).2
    (finite_doubleCosetQuotient_unitaryLevelOne_of_posDef hdeg hpos)).2).trans <|
    Nat.mul_le_mul_left _ (relIndex_unitaryPrincipalCongruence_split_le hdeg J hN hsplit_N)

/-- **Theorem B (Split-Level Double-Coset Bound, $N^{n^2}$)**: when every prime dividing $N$ splits
in $K$ with local integral unit $J_w \in \mathrm{GL}_n(\mathcal{O}_{K_w})$,
$|\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / U| \le
h(K, J) \cdot N^{n^2}$. -/
theorem natCard_doubleCosetQuotient_unitary_split_le (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJ : IsTotallyDefiniteHermitianMatrix J)
    {N : ℕ} (hN : 0 < N)
    (hsplit_N : ∀ p ∈ N.primeFactors, ∃ w ∈ primesDividing K p, w ≠ conjPrime K w ∧
      ∃ Jw : GL (Fin n) (w.adicCompletionIntegers K),
        Jw.val.map (w.adicCompletionIntegers K).subtype =
          J.map (algebraMap K (w.adicCompletion K)))
    {U : Subgroup (finiteAdelicUnitary K J)}
    (hKU : unitaryPrincipalCongruence K J N ≤ U) (hUK : U ≤ unitaryLevelOneSubgroup K J) :
    Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range U) ≤
      unitaryClassNumber K J * N ^ (n ^ 2) :=
  let ⟨τ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  natCard_doubleCosetQuotient_unitary_split_le_of_posDef hdeg (hJ.2.2.2 τ) hN hsplit_N hKU hUK

/-- **Prime-Power Stabilization Double-Coset Bound** (all ranks $n \in \mathbb{N}$ via
positive-definiteness at one embedding $\tau$). -/
theorem natCard_doubleCosetQuotient_unitary_primePow_le_of_posDef (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K)) {τ : K →+* ℂ}
    (hpos : ((J₀.map (algebraMap (𝓞 K) K)).map τ).PosDef)
    {p : ℕ} (hp : p.Prime) (a : ℕ)
    {U : Subgroup (finiteAdelicUnitary K (J₀.map (algebraMap (𝓞 K) K)))}
    (hKU : unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) (p ^ a) ≤ U)
    (hUK : U ≤ unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K))) :
    Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K (J₀.map (algebraMap (𝓞 K) K))).range U) ≤
      unitaryClassNumber K (J₀.map (algebraMap (𝓞 K) K)) * p ^ (lieStepThreshold J₀ p * n ^ 2) *
        (p ^ a) ^ (n ^ 2) := by
  let J := J₀.map (algebraMap (𝓞 K) K)
  obtain ⟨hH, hdet⟩ := isCMHermitian_and_isUnit_det_of_posDef_map hpos
  rw [mul_assoc]
  exact ((natCard_doubleCosetQuotient_le_of_le (cmRatToFiniteAdelicU K J).range hKU hUK
    (relIndex_unitaryPrincipalCongruence_le_universal K J (pow_pos hp.pos a)).2
    (finite_doubleCosetQuotient_unitaryLevelOne_of_posDef hdeg hpos)).2).trans <|
    Nat.mul_le_mul_left _ (relIndex_unitaryPrincipalCongruence_primePow_le hdeg J₀ hH hdet hp a)

/-- **Theorem B (Prime-Power Stabilization Bound at Every Prime $p$)**: for any prime $p$ and
exponent $a \ge 0$,
$|\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / U| \le
h(K, J) \cdot p^{a_0(p, K, J_0) n^2} \cdot (p^a)^{n^2}$. -/
theorem natCard_doubleCosetQuotient_unitary_primePow_le (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hJ : IsTotallyDefiniteHermitianMatrix (J₀.map (algebraMap (𝓞 K) K)))
    {p : ℕ} (hp : p.Prime) (a : ℕ)
    {U : Subgroup (finiteAdelicUnitary K (J₀.map (algebraMap (𝓞 K) K)))}
    (hKU : unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) (p ^ a) ≤ U)
    (hUK : U ≤ unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K))) :
    Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K (J₀.map (algebraMap (𝓞 K) K))).range U) ≤
      unitaryClassNumber K (J₀.map (algebraMap (𝓞 K) K)) * p ^ (lieStepThreshold J₀ p * n ^ 2) *
        (p ^ a) ^ (n ^ 2) :=
  let ⟨τ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  natCard_doubleCosetQuotient_unitary_primePow_le_of_posDef hdeg J₀ (hJ.2.2.2 τ) hp a hKU hUK

end TheoremB

/-! ### 4. Theorem C: Joint Level-and-Weight Polynomial Bounds for Algebraic Modular Forms -/

section TheoremC

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

/-- **Theorem C (All-Level Sharp Algebraic Modular Form Dimension Bound)**: for integral $J_0$ with
totally definite $J$, $N > 0$, $K(N) \le U \le K(1)$, and any finite-dimensional representation
$(\rho, V)$,
$\dim_{\mathbb{k}} M(\Gamma, U; V) \le h(K, J) \cdot C_{\mathrm{ram}}(K, J_0) \cdot N^{n^2 + 1}
\cdot \dim_{\mathbb{k}} V$. -/
theorem finrank_algModFormRepSpace_unitary_le_sharp (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hJ : IsTotallyDefiniteHermitianMatrix (J₀.map (algebraMap (𝓞 K) K)))
    {N : ℕ} (hN : 0 < N) {U : Subgroup (finiteAdelicUnitary K (J₀.map (algebraMap (𝓞 K) K)))}
    (hKU : unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) N ≤ U)
    (hUK : U ≤ unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K)))
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 (cmRatToFiniteAdelicU K (J₀.map (algebraMap (𝓞 K) K))).range V) :
    Module.finrank 𝕜 (algModFormRepSpace _ U ρ) ≤
      unitaryClassNumber K (J₀.map (algebraMap (𝓞 K) K)) * unitaryCongruenceRamConst J₀ *
        N ^ (n ^ 2 + 1) * Module.finrank 𝕜 V :=
  (finrank_algModFormRepSpace_le _ U ρ
    (finite_doubleCosetQuotient_of_unitaryPrincipalCongruence_le hdeg hJ hN hKU hUK)).trans <|
    Nat.mul_le_mul_right _ (natCard_doubleCosetQuotient_unitary_le_sharp hdeg J₀ hJ hN hKU hUK)

/-- **Theorem C (Scalar Trivial-Weight Specialization)**:
$\dim_{\mathbb{k}} M(\Gamma, U; \mathbb{k}) \le h(K, J) \cdot C_{\mathrm{ram}}(K, J_0) \cdot
N^{n^2 + 1}$. -/
theorem finrank_algModFormSpace_unitary_le_sharp (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hJ : IsTotallyDefiniteHermitianMatrix (J₀.map (algebraMap (𝓞 K) K)))
    {N : ℕ} (hN : 0 < N) {U : Subgroup (finiteAdelicUnitary K (J₀.map (algebraMap (𝓞 K) K)))}
    (hKU : unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) N ≤ U)
    (hUK : U ≤ unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K)))
    (𝕜 : Type*) [DivisionRing 𝕜] :
    Module.finrank 𝕜
        (algModFormSpace (cmRatToFiniteAdelicU K (J₀.map (algebraMap (𝓞 K) K))).range U 𝕜) ≤
      unitaryClassNumber K (J₀.map (algebraMap (𝓞 K) K)) * unitaryCongruenceRamConst J₀ *
        N ^ (n ^ 2 + 1) := by
  rw [finrank_algModFormSpace_eq_natCard _ U
    (finite_doubleCosetQuotient_of_unitaryPrincipalCongruence_le hdeg hJ hN hKU hUK)]
  exact natCard_doubleCosetQuotient_unitary_le_sharp hdeg J₀ hJ hN hKU hUK

/-- **Theorem C (Split-Level Algebraic Modular Form Dimension Bound)**:
$\dim_{\mathbb{k}} M(\Gamma, U; V) \le h(K, J) \cdot N^{n^2} \cdot \dim_{\mathbb{k}} V$. -/
theorem finrank_algModFormRepSpace_unitary_split_le (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJ : IsTotallyDefiniteHermitianMatrix J)
    {N : ℕ} (hN : 0 < N)
    (hsplit_N : ∀ p ∈ N.primeFactors, ∃ w ∈ primesDividing K p, w ≠ conjPrime K w ∧
      ∃ Jw : GL (Fin n) (w.adicCompletionIntegers K),
        Jw.val.map (w.adicCompletionIntegers K).subtype =
          J.map (algebraMap K (w.adicCompletion K)))
    {U : Subgroup (finiteAdelicUnitary K J)}
    (hKU : unitaryPrincipalCongruence K J N ≤ U) (hUK : U ≤ unitaryLevelOneSubgroup K J)
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 (cmRatToFiniteAdelicU K J).range V) :
    Module.finrank 𝕜 (algModFormRepSpace _ U ρ) ≤
      unitaryClassNumber K J * N ^ (n ^ 2) * Module.finrank 𝕜 V :=
  (finrank_algModFormRepSpace_le _ U ρ
    (finite_doubleCosetQuotient_of_unitaryPrincipalCongruence_le hdeg hJ hN hKU hUK)).trans <|
    Nat.mul_le_mul_right _
      (natCard_doubleCosetQuotient_unitary_split_le hdeg hJ hN hsplit_N hKU hUK)

/-- **Theorem C (Universal Quadratic-Exponent Algebraic Modular Form Bound)**:
$\dim_{\mathbb{k}} M(\Gamma, U; V) \le h(K, J) \cdot N^{2 n^2} \cdot \dim_{\mathbb{k}} V$. -/
theorem finrank_algModFormRepSpace_unitary_quad_le (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJ : IsTotallyDefiniteHermitianMatrix J)
    {N : ℕ} (hN : 0 < N) {U : Subgroup (finiteAdelicUnitary K J)}
    (hKU : unitaryPrincipalCongruence K J N ≤ U) (hUK : U ≤ unitaryLevelOneSubgroup K J)
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 (cmRatToFiniteAdelicU K J).range V) :
    Module.finrank 𝕜 (algModFormRepSpace _ U ρ) ≤
      unitaryClassNumber K J * N ^ (2 * n ^ 2) * Module.finrank 𝕜 V :=
  (finrank_algModFormRepSpace_le _ U ρ
    (finite_doubleCosetQuotient_of_unitaryPrincipalCongruence_le hdeg hJ hN hKU hUK)).trans <|
    Nat.mul_le_mul_right _ (natCard_doubleCosetQuotient_unitary_le_quad hdeg hJ hN hKU hUK)

/-- **Theorem C (Joint Level-and-Weight Polynomial Bound, Spread Form)**: for any dominant weight
$d \in \mathrm{DominantWeight}\,n$ and representation $(\rho, V)$ with
$\dim_{\mathbb{k}} V \le \dim V_d$,
$\dim_{\mathbb{k}} M(\Gamma, U; V) \le h(K, J) \cdot C_{\mathrm{ram}}(K, J_0) \cdot N^{n^2 + 1}
\cdot (\mathrm{weightSpread}(d) + 1)^{\binom{n}{2}}$. -/
theorem finrank_algModFormRepSpace_unitary_weyl_le_sharp (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hJ : IsTotallyDefiniteHermitianMatrix (J₀.map (algebraMap (𝓞 K) K)))
    {N : ℕ} (hN : 0 < N) {U : Subgroup (finiteAdelicUnitary K (J₀.map (algebraMap (𝓞 K) K)))}
    (hKU : unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) N ≤ U)
    (hUK : U ≤ unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K)))
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 (cmRatToFiniteAdelicU K (J₀.map (algebraMap (𝓞 K) K))).range V)
    (d : TauCeti.DominantWeight n) (hdim : Module.finrank 𝕜 V ≤ TauCeti.weylDimension d) :
    Module.finrank 𝕜 (algModFormRepSpace _ U ρ) ≤
      unitaryClassNumber K (J₀.map (algebraMap (𝓞 K) K)) * unitaryCongruenceRamConst J₀ *
        N ^ (n ^ 2 + 1) * (weightSpread d + 1) ^ (n.choose 2) :=
  (finrank_algModFormRepSpace_unitary_le_sharp hdeg J₀ hJ hN hKU hUK ρ).trans <|
    Nat.mul_le_mul_left _ (hdim.trans (weylDimension_le_spread_add_one_pow d))

/-- **Theorem C (Joint Level-and-Weight Polynomial Bound, Entrywise Box Form)**: if $|d_i| \le M$,
$\dim_{\mathbb{k}} M(\Gamma, U; V) \le h(K, J) \cdot C_{\mathrm{ram}}(K, J_0) \cdot N^{n^2 + 1}
\cdot (2 M + 1)^{\binom{n}{2}}$. -/
theorem finrank_algModFormRepSpace_unitary_weyl_le_of_abs_le (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hJ : IsTotallyDefiniteHermitianMatrix (J₀.map (algebraMap (𝓞 K) K)))
    {N : ℕ} (hN : 0 < N) {U : Subgroup (finiteAdelicUnitary K (J₀.map (algebraMap (𝓞 K) K)))}
    (hKU : unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) N ≤ U)
    (hUK : U ≤ unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K)))
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 (cmRatToFiniteAdelicU K (J₀.map (algebraMap (𝓞 K) K))).range V)
    (d : TauCeti.DominantWeight n) (hdim : Module.finrank 𝕜 V ≤ TauCeti.weylDimension d)
    {M : ℕ} (hM : ∀ i : Fin n, |d.1 i| ≤ (M : ℤ)) :
    Module.finrank 𝕜 (algModFormRepSpace _ U ρ) ≤
      unitaryClassNumber K (J₀.map (algebraMap (𝓞 K) K)) * unitaryCongruenceRamConst J₀ *
        N ^ (n ^ 2 + 1) * (2 * M + 1) ^ (n.choose 2) :=
  (finrank_algModFormRepSpace_unitary_le_sharp hdeg J₀ hJ hN hKU hUK ρ).trans <|
    Nat.mul_le_mul_left _ (hdim.trans (weylDimension_le_of_abs_le d hM))

/-- **Theorem C (Split-Level Joint Level-and-Weight Bound)**:
$\dim_{\mathbb{k}} M(\Gamma, U; V) \le h(K, J) \cdot N^{n^2} \cdot
(\mathrm{weightSpread}(d) + 1)^{\binom{n}{2}}$. -/
theorem finrank_algModFormRepSpace_unitary_weyl_split_le (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJ : IsTotallyDefiniteHermitianMatrix J)
    {N : ℕ} (hN : 0 < N)
    (hsplit_N : ∀ p ∈ N.primeFactors, ∃ w ∈ primesDividing K p, w ≠ conjPrime K w ∧
      ∃ Jw : GL (Fin n) (w.adicCompletionIntegers K),
        Jw.val.map (w.adicCompletionIntegers K).subtype =
          J.map (algebraMap K (w.adicCompletion K)))
    {U : Subgroup (finiteAdelicUnitary K J)}
    (hKU : unitaryPrincipalCongruence K J N ≤ U) (hUK : U ≤ unitaryLevelOneSubgroup K J)
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 (cmRatToFiniteAdelicU K J).range V)
    (d : TauCeti.DominantWeight n) (hdim : Module.finrank 𝕜 V ≤ TauCeti.weylDimension d) :
    Module.finrank 𝕜 (algModFormRepSpace _ U ρ) ≤
      unitaryClassNumber K J * N ^ (n ^ 2) * (weightSpread d + 1) ^ (n.choose 2) :=
  (finrank_algModFormRepSpace_unitary_split_le hdeg hJ hN hsplit_N hKU hUK ρ).trans <|
    Nat.mul_le_mul_left _ (hdim.trans (weylDimension_le_spread_add_one_pow d))

/-- **Theorem C (Unconditional Existential Joint Level-and-Weight Bound for Arbitrary $J$)**:
for EVERY imaginary quadratic $K$ and EVERY totally definite $J \in M_n(K)$ (not necessarily
integral), there exists $C > 0$ such that
$\dim_{\mathbb{k}} M(\Gamma, U; V) \le C \cdot N^{n^2 + 1} \cdot
(\mathrm{weightSpread}(d) + 1)^{\binom{n}{2}}$ for all $N > 0$, $K(N) \le U \le K(1)$, and
representations with $\dim_{\mathbb{k}} V \le \dim V_d$. -/
theorem exists_joint_poly_bound_algModFormRepSpace_unitary.{u, v} (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJ : IsTotallyDefiniteHermitianMatrix J) :
    ∃ C : ℕ, 0 < C ∧ ∀ {N : ℕ}, 0 < N →
      ∀ {U : Subgroup (finiteAdelicUnitary K J)},
        unitaryPrincipalCongruence K J N ≤ U → U ≤ unitaryLevelOneSubgroup K J →
        ∀ {𝕜 : Type u} [Field 𝕜] {V : Type v} [AddCommGroup V] [Module 𝕜 V]
          [FiniteDimensional 𝕜 V] (ρ : Representation 𝕜 (cmRatToFiniteAdelicU K J).range V)
          (d : TauCeti.DominantWeight n), Module.finrank 𝕜 V ≤ TauCeti.weylDimension d →
          Module.finrank 𝕜 (algModFormRepSpace _ U ρ) ≤
            C * N ^ (n ^ 2 + 1) * (weightSpread d + 1) ^ (n.choose 2) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_poly_bound_doubleCosetQuotient_unitary hdeg hJ
  refine ⟨C, hC_pos, fun {N} hN {U} hKU hUK {𝕜} _ {V} _ _ _ ρ d hdim ↦ ?_⟩
  exact (finrank_algModFormRepSpace_le _ _ ρ
    (finite_doubleCosetQuotient_of_unitaryPrincipalCongruence_le hdeg hJ hN hKU hUK)).trans <|
    Nat.mul_le_mul (hC hN hKU hUK) (hdim.trans (weylDimension_le_spread_add_one_pow d))

end TheoremC

/-! ### 5. Theorem D: Gaussian $K = \mathbb{Q}(i)$, $J = I_n$ Corollaries, Rank 3, and Rank 1
Sharpness -/

section TheoremD

/-- **Theorem D (All-Rank Gaussian Sharp Bound)**: over $\mathbb{Q}(i)$ with $J = I_n$, for every
$n \in \mathbb{N}$, $N > 0$, and $K(N) \le U \le K(1)$,
$|\mathrm{U}(I_n)(\mathbb{Q}(i)) \backslash \mathrm{U}(I_n)(\mathbb{A}_{\mathbb{Q}(i), f}) / U|
\le h(\mathbb{Q}(i), I_n) \cdot 2^{2 n^2} \cdot N^{n^2 + 1}$. -/
theorem natCard_doubleCosetQuotient_gaussianRat_one_le {n N : ℕ} (hN : 0 < N) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    ∀ {U : Subgroup (finiteAdelicUnitary (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ)))},
      unitaryPrincipalCongruence (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ)) N ≤ U →
      U ≤ unitaryLevelOneSubgroup (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ)) →
      Nat.card (DoubleCosetQuotient
          (cmRatToFiniteAdelicU (CyclotomicField 4 ℚ)
            (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ))).range U) ≤
        unitaryClassNumber (CyclotomicField 4 ℚ)
          (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ)) * 2 ^ (2 * n ^ 2) *
          N ^ (n ^ 2 + 1) := by
  extract_lets instCM; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  intro U hKU hUK
  let K := CyclotomicField 4 ℚ; let J : Matrix (Fin n) (Fin n) K := 1
  obtain ⟨τ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  rw [mul_assoc]
  exact ((natCard_doubleCosetQuotient_le_of_le (cmRatToFiniteAdelicU K J).range hKU hUK
    (relIndex_unitaryPrincipalCongruence_le_universal K J hN).2
    (finite_doubleCosetQuotient_unitaryLevelOne_of_posDef finrank_gaussianRat
      (posDef_one_gaussianRat n τ))).2).trans <|
    Nat.mul_le_mul_left _ (relIndex_unitaryPrincipalCongruence_gaussianRat_one_le (n := n) hN)

/-- Every prime $p \equiv 1 \pmod 4$ splits in $\mathbb{Q}(i)$: there exists a prime ideal
$w \mid p$ with $w \neq \bar{w}$. -/
theorem split_of_prime_mod_four_eq_one_gaussianRat {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    ∃ w ∈ primesDividing (CyclotomicField 4 ℚ) p,
      w ≠ conjPrime (CyclotomicField 4 ℚ) w := by
  classical
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  let K := CyclotomicField 4 ℚ
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨ζ, hζ_sq, hζ_unit, hζ_conj, _⟩ := gaussianRat_zeta_props
  obtain ⟨w, hw⟩ : (primesDividing K p).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hprod := prod_absNorm_primesDividing_prime finrank_gaussianRat hp
    rw [hempty, Finset.prod_empty] at hprod; nlinarith [hp.two_le]
  refine ⟨w, hw, fun hwc ↦ ?_⟩
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hdvd : p ∣ a.val ^ 2 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      ZMod.natCast_zmod_val, sq, ← ha, neg_add_cancel]
  have hmem_prod : ((a.val : 𝓞 K) - ζ) * ((a.val : 𝓞 K) + ζ) ∈ w.asIdeal := by
    have heq : ((a.val : 𝓞 K) - ζ) * ((a.val : 𝓞 K) + ζ) = ((a.val ^ 2 + 1 : ℕ) : 𝓞 K) := by
      push_cast; linear_combination -hζ_sq
    rw [heq]; obtain ⟨q, hq⟩ := hdvd; rw [hq, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ ((mem_primesDividing_iff K hp.pos w).mp hw)
  have hboth : (a.val : 𝓞 K) - ζ ∈ w.asIdeal ∧ (a.val : 𝓞 K) + ζ ∈ w.asIdeal := by
    have hconj_in : ∀ x ∈ w.asIdeal, cmConjInt K x ∈ w.asIdeal := fun x hx ↦ by
      rw [hwc, mem_asIdeal_conjPrime_iff]
      rwa [show IsCMField.ringOfIntegersComplexConj K (cmConjInt K x) = x from
        NumberField.RingOfIntegers.ext <| by
          rw [IsCMField.coe_ringOfIntegersComplexConj, cmConjInt_coe,
            IsCMField.complexConj_apply_apply]]
    rcases w.isPrime.mem_or_mem hmem_prod with h1 | h2
    · refine ⟨h1, ?_⟩
      have h1' := hconj_in _ h1
      rwa [map_sub, map_natCast, hζ_conj, sub_neg_eq_add] at h1'
    · refine ⟨?_, h2⟩
      have h2' := hconj_in _ h2
      rwa [map_add, map_natCast, hζ_conj, ← sub_eq_add_neg] at h2'
  have h2ζ : (2 : 𝓞 K) * ζ ∈ w.asIdeal := by
    convert Ideal.sub_mem w.asIdeal hboth.2 hboth.1 using 1; ring
  have h2w : (2 : 𝓞 K) ∈ w.asIdeal := by
    obtain ⟨zinv, hzinv⟩ := hζ_unit.exists_right_inv
    simpa [mul_assoc, hzinv] using Ideal.mul_mem_right zinv w.asIdeal h2ζ
  exact not_mem_asIdeal_of_coprime K w ((mem_primesDividing_iff K hp.pos w).mp hw)
    ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)) h2w

/-- **Theorem D (All-Rank Gaussian Split-Level Bound)**: when every prime $p \mid N$ satisfies
$p \equiv 1 \pmod 4$,
$|\mathrm{U}(I_n)(\mathbb{Q}(i)) \backslash \mathrm{U}(I_n)(\mathbb{A}_{\mathbb{Q}(i), f}) / U|
\le h(\mathbb{Q}(i), I_n) \cdot N^{n^2}$. -/
theorem natCard_doubleCosetQuotient_gaussianRat_one_split_le {n N : ℕ} (hN : 0 < N)
    (hsplit : ∀ p ∈ N.primeFactors, p % 4 = 1) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    ∀ {U : Subgroup (finiteAdelicUnitary (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ)))},
      unitaryPrincipalCongruence (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ)) N ≤ U →
      U ≤ unitaryLevelOneSubgroup (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ)) →
      Nat.card (DoubleCosetQuotient
          (cmRatToFiniteAdelicU (CyclotomicField 4 ℚ)
            (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ))).range U) ≤
        unitaryClassNumber (CyclotomicField 4 ℚ)
          (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ)) * N ^ (n ^ 2) := by
  extract_lets instCM; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  intro U hKU hUK
  let K := CyclotomicField 4 ℚ; let J : Matrix (Fin n) (Fin n) K := 1
  obtain ⟨τ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  refine natCard_doubleCosetQuotient_unitary_split_le_of_posDef finrank_gaussianRat
    (posDef_one_gaussianRat n τ) hN (fun p hp ↦ ?_) hKU hUK
  obtain ⟨w, hw, hne⟩ := split_of_prime_mod_four_eq_one_gaussianRat
    (Nat.prime_of_mem_primeFactors hp) (hsplit p hp)
  exact ⟨w, hw, hne, 1, by simp [Matrix.map_one]⟩

/-- **Theorem D (Rank-3 Gaussian Sharp Double-Coset Bound)**: for $\mathrm{U}(3)$ over
$\mathbb{Q}(i)$, $|\mathrm{U}(I_3)(\mathbb{Q}(i)) \backslash
\mathrm{U}(I_3)(\mathbb{A}_{\mathbb{Q}(i), f}) / U| \le h(\mathbb{Q}(i), I_3) \cdot 2^{18}
\cdot N^{10}$. -/
theorem natCard_doubleCosetQuotient_gaussianRat_one_three_le {N : ℕ} (hN : 0 < N) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let J : Matrix (Fin 3) (Fin 3) (CyclotomicField 4 ℚ) := 1
    ∀ {U : Subgroup (finiteAdelicUnitary (CyclotomicField 4 ℚ) J)},
      unitaryPrincipalCongruence _ J N ≤ U → U ≤ unitaryLevelOneSubgroup _ J →
      Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU _ J).range U) ≤
        unitaryClassNumber (CyclotomicField 4 ℚ) J * 2 ^ 18 * N ^ 10 := by
  extract_lets instCM J; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  intro U hKU hUK
  simpa [J] using natCard_doubleCosetQuotient_gaussianRat_one_le (n := 3) hN hKU hUK

/-- **Theorem D (Rank-3 Gaussian Split-Level Double-Coset Bound)**: when every $p \mid N$ satisfies
$p \equiv 1 \pmod 4$, $|X_U| \le h(\mathbb{Q}(i), I_3) \cdot N^9$. -/
theorem natCard_doubleCosetQuotient_gaussianRat_one_three_split_le {N : ℕ} (hN : 0 < N)
    (hsplit : ∀ p ∈ N.primeFactors, p % 4 = 1) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let J : Matrix (Fin 3) (Fin 3) (CyclotomicField 4 ℚ) := 1
    ∀ {U : Subgroup (finiteAdelicUnitary (CyclotomicField 4 ℚ) J)},
      unitaryPrincipalCongruence _ J N ≤ U → U ≤ unitaryLevelOneSubgroup _ J →
      Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU _ J).range U) ≤
        unitaryClassNumber (CyclotomicField 4 ℚ) J * N ^ 9 := by
  extract_lets instCM J; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  intro U hKU hUK
  simpa [J] using natCard_doubleCosetQuotient_gaussianRat_one_split_le (n := 3) hN hsplit hKU hUK

/-- **Theorem D (Rank-3 Gaussian Joint Level-and-Weight Bound)**: for $\mathrm{U}(3)$ over
$\mathbb{Q}(i)$, $\dim_{\mathbb{k}} M(\Gamma, U; V) \le
h(\mathbb{Q}(i), I_3) \cdot 2^{18} \cdot N^{10} \cdot (\mathrm{weightSpread}(d) + 1)^3$. -/
theorem finrank_algModFormRepSpace_gaussianRat_one_three_weyl_le {N : ℕ} (hN : 0 < N)
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (d : TauCeti.DominantWeight 3) (hdim : Module.finrank 𝕜 V ≤ TauCeti.weylDimension d) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let J : Matrix (Fin 3) (Fin 3) (CyclotomicField 4 ℚ) := 1
    ∀ {U : Subgroup (finiteAdelicUnitary (CyclotomicField 4 ℚ) J)},
      unitaryPrincipalCongruence _ J N ≤ U → U ≤ unitaryLevelOneSubgroup _ J →
      ∀ (ρ : Representation 𝕜 (cmRatToFiniteAdelicU _ J).range V),
        Module.finrank 𝕜 (algModFormRepSpace _ U ρ) ≤
          unitaryClassNumber (CyclotomicField 4 ℚ) J * 2 ^ 18 * N ^ 10 *
            (weightSpread d + 1) ^ 3 := by
  extract_lets instCM J; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  intro U hKU hUK ρ
  exact (finrank_algModFormRepSpace_le _ U ρ
    (finite_doubleCosetQuotient_of_unitaryPrincipalCongruence_le finrank_gaussianRat
      (isTotallyDefiniteHermitianMatrix_one_gaussianRat (by omega)) hN hKU hUK)).trans <|
    Nat.mul_le_mul (natCard_doubleCosetQuotient_gaussianRat_one_three_le hN hKU hUK)
      (hdim.trans (weylDimension_fin_three_le d))

/-- **Theorem D (Rank-3 Gaussian Doubled Cubic Weight Bound)**:
$2 \dim_{\mathbb{k}} M(\Gamma, U; V) \le
h(\mathbb{Q}(i), I_3) \cdot 2^{18} \cdot N^{10} \cdot (\mathrm{weightSpread}(d) + 2)^3$. -/
theorem two_mul_finrank_algModFormRepSpace_gaussianRat_one_three_weyl_le {N : ℕ} (hN : 0 < N)
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (d : TauCeti.DominantWeight 3) (hdim : Module.finrank 𝕜 V ≤ TauCeti.weylDimension d) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let J : Matrix (Fin 3) (Fin 3) (CyclotomicField 4 ℚ) := 1
    ∀ {U : Subgroup (finiteAdelicUnitary (CyclotomicField 4 ℚ) J)},
      unitaryPrincipalCongruence _ J N ≤ U → U ≤ unitaryLevelOneSubgroup _ J →
      ∀ (ρ : Representation 𝕜 (cmRatToFiniteAdelicU _ J).range V),
        2 * Module.finrank 𝕜 (algModFormRepSpace _ U ρ) ≤
          unitaryClassNumber (CyclotomicField 4 ℚ) J * 2 ^ 18 * N ^ 10 *
            (weightSpread d + 2) ^ 3 := by
  extract_lets instCM J; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  intro U hKU hUK ρ
  have h1 := finrank_algModFormRepSpace_le _ U ρ
    (finite_doubleCosetQuotient_of_unitaryPrincipalCongruence_le finrank_gaussianRat
      (isTotallyDefiniteHermitianMatrix_one_gaussianRat (by omega)) hN hKU hUK)
  calc 2 * Module.finrank 𝕜 (algModFormRepSpace _ U ρ)
      ≤ 2 * (Nat.card (DoubleCosetQuotient _ U) * Module.finrank 𝕜 V) :=
        Nat.mul_le_mul_left 2 h1
    _ = Nat.card (DoubleCosetQuotient _ U) * (2 * Module.finrank 𝕜 V) := by ring
    _ ≤ _ := Nat.mul_le_mul (natCard_doubleCosetQuotient_gaussianRat_one_three_le hN hKU hUK)
        ((Nat.mul_le_mul_left 2 hdim).trans (two_mul_weylDimension_fin_three_le d))

/-- **Theorem D (Closed-Form Rank-1 Gaussian Upper Bound)**: since $h(\mathbb{Q}(i), I_1) = 1$,
for every $N > 0$ and $K(N) \le U \le K(1)$,
$|\mathrm{U}(I_1)(\mathbb{Q}(i)) \backslash \mathrm{U}(I_1)(\mathbb{A}_{\mathbb{Q}(i), f}) / U|
\le 4 N^2$. -/
theorem natCard_doubleCosetQuotient_gaussianRat_rankOne_le {N : ℕ} (hN : 0 < N) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    ∀ {U : Subgroup (finiteAdelicUnitary (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)))},
      unitaryPrincipalCongruence (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)) N ≤ U →
      U ≤ unitaryLevelOneSubgroup (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)) →
      Nat.card (DoubleCosetQuotient
          (cmRatToFiniteAdelicU (CyclotomicField 4 ℚ)
            (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ))).range U) ≤ 4 * N ^ 2 := by
  extract_lets instCM; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  intro U hKU hUK
  have h := natCard_doubleCosetQuotient_gaussianRat_one_le (n := 1) hN hKU hUK
  rw [unitaryClassNumber_gaussianRat_one_eq_one] at h; simpa using h

private lemma finiteAdelicUnitary_rankOne_comm {K : Type*} [Field K] [NumberField K] [IsCMField K]
    (J : Matrix (Fin 1) (Fin 1) K) (a b : finiteAdelicUnitary K J) : a * b = b * a :=
  Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j
    change (a.1.val * b.1.val) 0 0 = (b.1.val * a.1.val) 0 0
    simp [Matrix.mul_apply, mul_comm]

/-- **Exact Gaussian Rank-1 Level-1 Stabilizer Cardinality**:
$|\Gamma_g| = |\Gamma \cap K(1)| = |\mathbb{Z}[i]^\times| = 4$ for every
$g \in \mathrm{U}(I_1)(\mathbb{A}_{\mathbb{Q}(i), f})$. -/
theorem natCard_doubleCosetStabilizer_gaussianRat_rankOne_levelOne :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let J : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ) := 1
    ∀ g : finiteAdelicUnitary (CyclotomicField 4 ℚ) J,
      Finite (doubleCosetStabilizer (cmRatToFiniteAdelicU (CyclotomicField 4 ℚ) J).range
          (unitaryLevelOneSubgroup (CyclotomicField 4 ℚ) J) g) ∧
        Nat.card (doubleCosetStabilizer (cmRatToFiniteAdelicU (CyclotomicField 4 ℚ) J).range
          (unitaryLevelOneSubgroup (CyclotomicField 4 ℚ) J) g) = 4 := by
  extract_lets instCM J; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  intro g
  let K := CyclotomicField 4 ℚ
  have hstab_eq : doubleCosetStabilizer (cmRatToFiniteAdelicU K J).range
      (unitaryLevelOneSubgroup K J) g =
      (cmRatToFiniteAdelicU K J).range ⊓ unitaryLevelOneSubgroup K J := by
    ext x; rw [mem_doubleCosetStabilizer_iff, Subgroup.mem_inf]
    rw [finiteAdelicUnitary_rankOne_comm J g⁻¹ x, inv_mul_cancel_right]
  rw [hstab_eq]
  have _ : IsCyclotomicExtension {2 ^ 2} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  let ζ₀ : K := IsCyclotomicExtension.zeta (2 ^ 2) ℚ K
  have hζ : IsPrimitiveRoot ζ₀ (2 ^ 2) := IsCyclotomicExtension.zeta_spec (2 ^ 2) ℚ K
  have hζ_sq : ζ₀ ^ 2 = -1 := by
    have h4 : (ζ₀ ^ 2 - 1) * (ζ₀ ^ 2 + 1) = 0 := by linear_combination hζ.pow_eq_one
    rcases mul_eq_zero.mp h4 with h1 | h2
    · exact absurd (hζ.dvd_of_pow_eq_one 2 (sub_eq_zero.mp h1)) (by norm_num)
    · exact eq_neg_of_add_eq_zero_left h2
  have hζ_conj : IsCMField.complexConj K ζ₀ = -ζ₀ := by
    obtain ⟨ζ₁, hζ₁_sq, _, hζ₁_conj, _⟩ := gaussianRat_zeta_props
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (hζ_sq.trans (by simpa using congrArg (algebraMap (𝓞 K) K) hζ₁_sq.symm) :
        ζ₀ ^ 2 = (ζ₁ : K) ^ 2) with heq | hneg
    · rw [heq, ← cmConjInt_coe, hζ₁_conj]; simp; rfl
    · rw [hneg, map_neg, ← cmConjInt_coe, hζ₁_conj]; simp; rfl
  have htot4 : Nat.totient 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  let pb := hζ.integralPowerBasisOfPrimePow
  let bO : Basis (Fin 2) ℤ (𝓞 K) := pb.basis.reindex (finCongr (by
    dsimp only [pb]; rw [IsPrimitiveRoot.integralPowerBasisOfPrimePow_dim,
      show (2 ^ 2 : ℕ) = 4 by norm_num, htot4]))
  have hb0 : (bO 0 : K) = 1 := by simp [bO, pb, PowerBasis.coe_basis]
  have hb1 : (bO 1 : K) = ζ₀ := by
    simp [bO, pb, PowerBasis.coe_basis, IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen]; rfl
  let S := {u : 𝓞 K // u * cmConjInt K u = 1}
  have hS_norm : ∀ u : 𝓞 K, u * cmConjInt K u = 1 ↔
      (bO.repr u 0) ^ 2 + (bO.repr u 1) ^ 2 = 1 := fun u ↦ by
    have hu_eq : u = bO.repr u 0 • bO 0 + bO.repr u 1 • bO 1 := by
      simpa [Fin.sum_univ_two] using (bO.sum_repr u).symm
    have huK : (u : K) = (bO.repr u 0 : K) + (bO.repr u 1 : K) * ζ₀ := by
      simpa [hb0, hb1, Algebra.smul_def] using congrArg (algebraMap (𝓞 K) K) hu_eq
    have hmulK : ((u * cmConjInt K u : 𝓞 K) : K) =
        (((bO.repr u 0) ^ 2 + (bO.repr u 1) ^ 2 : ℤ) : K) := by
      rw [show ((u * cmConjInt K u : 𝓞 K) : K) = (u : K) * ((cmConjInt K u : 𝓞 K) : K) from
        map_mul (algebraMap (𝓞 K) K) u (cmConjInt K u), cmConjInt_coe, huK, map_add, map_mul,
        map_intCast, map_intCast, hζ_conj]
      push_cast; linear_combination -((bO.repr u 1 : K) ^ 2) * hζ_sq
    refine ⟨fun h ↦ Int.cast_injective (α := K) (by rw [← hmulK, h]; simp),
      fun h ↦ IsFractionRing.injective (𝓞 K) K (by
        change ((u * cmConjInt K u : 𝓞 K) : K) = ((1 : 𝓞 K) : K)
        rw [hmulK, h]; simp)⟩
  let invF : Fin 4 → S := fun
    | ⟨0, _⟩ => ⟨bO 0, (hS_norm _).mpr (by simp)⟩
    | ⟨1, _⟩ => ⟨-(bO 0), (hS_norm _).mpr (by simp)⟩
    | ⟨2, _⟩ => ⟨bO 1, (hS_norm _).mpr (by simp)⟩
    | ⟨3, _⟩ => ⟨-(bO 1), (hS_norm _).mpr (by simp)⟩
  have hS_equiv_fin4 : S ≃ Fin 4 :=
    { toFun := fun u ↦
        if bO.repr u.1 0 = 1 then 0 else if bO.repr u.1 0 = -1 then 1
        else if bO.repr u.1 1 = 1 then 2 else 3
      invFun := invF
      left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext <| by
        have hsq := (hS_norm u).mp hu
        have ha_ge : -1 ≤ bO.repr u 0 := by nlinarith
        have ha_le : bO.repr u 0 ≤ 1 := by nlinarith
        have ha : bO.repr u 0 = 1 ∨ bO.repr u 0 = -1 ∨ bO.repr u 0 = 0 := by omega
        have hu_eq : u = bO.repr u 0 • bO 0 + bO.repr u 1 • bO 1 := by
          simpa [Fin.sum_univ_two] using (bO.sum_repr u).symm
        rcases ha with h1 | h2 | h0
        · have hb : bO.repr u 1 = 0 := by nlinarith
          simp only [h1, ↓reduceIte, invF]
          symm; rw [hu_eq, h1, hb]; simp
        · have hb : bO.repr u 1 = 0 := by nlinarith
          simp only [h2, show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, invF]
          symm; rw [hu_eq, h2, hb]; simp
        · have hb_ge : -1 ≤ bO.repr u 1 := by nlinarith
          have hb_le : bO.repr u 1 ≤ 1 := by nlinarith
          have hb_ne : bO.repr u 1 ≠ 0 := fun h0' ↦ by rw [h0, h0'] at hsq; norm_num at hsq
          have hb : bO.repr u 1 = 1 ∨ bO.repr u 1 = -1 := by omega
          rcases hb with hb1' | hb2'
          · simp only [h0, show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ -1 by norm_num,
              hb1', ↓reduceIte, invF]
            symm; rw [hu_eq, h0, hb1']; simp
          · simp only [h0, show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ -1 by norm_num,
              hb2', show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, invF]
            symm; rw [hu_eq, h0, hb2']; simp
      right_inv := fun i ↦ by fin_cases i <;> simp [invF] }
  have h2_ne_top : Ideal.span {(2 : 𝓞 K)} ≠ ⊤ := by
    intro htop
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
    have h1eq : bO 0 = 1 := IsFractionRing.injective (𝓞 K) K (by
      change (bO 0 : K) = ((1 : 𝓞 K) : K); rw [hb0]; simp)
    have h0 := congrArg (fun z ↦ bO.repr z 0) hy
    rw [← h1eq, show (2 : 𝓞 K) * y = (2 : ℤ) • y from by simp, map_zsmul, Finsupp.smul_apply,
      smul_eq_mul, Basis.repr_self, Finsupp.single_eq_same] at h0
    omega
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ h2_ne_top
  let w₀ : HeightOneSpectrum (𝓞 K) :=
    ⟨m, hm_max.isPrime, fun hbot ↦ by
      have h2m : (2 : 𝓞 K) ∈ m := hm_le (Ideal.subset_span (Set.mem_singleton _))
      rw [hbot, Ideal.mem_bot] at h2m
      have h2K : ((2 : 𝓞 K) : K) = 0 := by rw [h2m]; simp
      norm_num at h2K⟩
  let ofS : S → ((cmRatToFiniteAdelicU K J).range ⊓ unitaryLevelOneSubgroup K J :
      Subgroup (finiteAdelicUnitary K J)) := fun u ↦ by
    have hmulK : (u.1 : K) * IsCMField.complexConj K (u.1 : K) = 1 := by
      simpa [cmConjInt_coe] using congrArg (algebraMap (𝓞 K) K) u.2
    let γ : UnitarySimilitude.U J :=
      ⟨⟨Matrix.of fun _ _ ↦ (u.1 : K), Matrix.of fun _ _ ↦ IsCMField.complexConj K (u.1 : K),
        Matrix.ext fun i j ↦ by
          obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
          simp [Matrix.mul_apply, hmulK],
        Matrix.ext fun i j ↦ by
          obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
          simp [Matrix.mul_apply, mul_comm, hmulK]⟩,
       UnitarySimilitude.mem_U_iff.mpr <| Matrix.ext fun i j ↦ by
         obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
         have hmulK' : (u.1 : K) * star (u.1 : K) = 1 := hmulK
         simpa [J, Matrix.mul_apply, Matrix.conjTranspose_apply] using hmulK'⟩
    refine ⟨cmRatToFiniteAdelicU K J γ, ⟨γ, rfl⟩,
      (mem_unitaryLevelOneSubgroup_iff K J _).mpr ⟨fun i j w ↦ ?_, fun i j w ↦ ?_⟩⟩
    · obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
      exact (mem_range_algebraMap_ringOfIntegers_iff_forall_adicCompletionIntegers (u.1 : K)).mp
        ⟨u.1, rfl⟩ w
    · obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
      have h1 : (cmRatToFiniteAdelicU K J γ).1⁻¹ =
          Matrix.GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)) γ.1⁻¹ :=
        (map_inv (Matrix.GeneralLinearGroup.map
          (algebraMap K (FiniteAdeleRing (𝓞 K) K))) γ.1).symm
      have hinv : ((cmRatToFiniteAdelicU K J γ).1⁻¹).val 0 0 w =
          algebraMap K (w.adicCompletion K) ((cmConjInt K u.1 : 𝓞 K) : K) := by
        rw [h1, cmConjInt_coe]; rfl
      rw [hinv]
      exact (mem_range_algebraMap_ringOfIntegers_iff_forall_adicCompletionIntegers _).mp
        ⟨cmConjInt K u.1, rfl⟩ w
  have hofS_bij : Function.Bijective ofS := by
    refine ⟨fun u₁ u₂ h ↦ ?_, fun x ↦ ?_⟩
    · have h00 : algebraMap K (FiniteAdeleRing (𝓞 K) K) (u₁.1 : K) =
          algebraMap K (FiniteAdeleRing (𝓞 K) K) (u₂.1 : K) :=
        congrArg (fun z ↦ z.1.1.val 0 0) h
      have hw0 : algebraMap K (w₀.adicCompletion K) (u₁.1 : K) =
          algebraMap K (w₀.adicCompletion K) (u₂.1 : K) :=
        congrArg (fun a : FiniteAdeleRing (𝓞 K) K ↦ a w₀) h00
      exact Subtype.ext (IsFractionRing.injective (𝓞 K) K
        ((algebraMap K (w₀.adicCompletion K)).injective hw0))
    · obtain ⟨γ, hγ⟩ := x.2.1
      have hL1 := (mem_unitaryLevelOneSubgroup_iff K J x.1).mp x.2.2
      have hmem : ∀ w : HeightOneSpectrum (𝓞 K),
          algebraMap K (w.adicCompletion K) (γ.1.val 0 0) ∈ w.adicCompletionIntegers K :=
        fun w ↦ by
          have hval : ((cmRatToFiniteAdelicU K J γ).1.val 0 0) w =
              algebraMap K (w.adicCompletion K) (γ.1.val 0 0) := rfl
          rw [← hval, hγ]; exact hL1.1 0 0 w
      obtain ⟨c, hc⟩ :=
        (mem_range_algebraMap_ringOfIntegers_iff_forall_adicCompletionIntegers _).mpr hmem
      have hc_norm : c * cmConjInt K c = 1 := IsFractionRing.injective (𝓞 K) K <| by
        change ((c * cmConjInt K c : 𝓞 K) : K) = ((1 : 𝓞 K) : K)
        rw [show ((c * cmConjInt K c : 𝓞 K) : K) = (c : K) * ((cmConjInt K c : 𝓞 K) : K) from
          map_mul (algebraMap (𝓞 K) K) c (cmConjInt K c),
          show ((1 : 𝓞 K) : K) = 1 from map_one (algebraMap (𝓞 K) K), cmConjInt_coe]
        have hc' : (c : K) = γ.1.val 0 0 := hc.symm
        rw [hc']
        have hU := congrFun (congrFun (UnitarySimilitude.mem_U_iff.mp γ.2) 0) 0
        have hU' : γ.1.val 0 0 * star (γ.1.val 0 0) = 1 := by
          simpa [J, Matrix.mul_apply, Matrix.conjTranspose_apply] using hU
        exact hU'
      refine ⟨⟨c, hc_norm⟩, Subtype.ext <| Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_⟩
      obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
      rw [← hγ]
      change algebraMap K (FiniteAdeleRing (𝓞 K) K) (c : K) =
        algebraMap K (FiniteAdeleRing (𝓞 K) K) (γ.1.val 0 0)
      rw [hc]
  let e : ((cmRatToFiniteAdelicU K J).range ⊓ unitaryLevelOneSubgroup K J :
      Subgroup (finiteAdelicUnitary K J)) ≃ Fin 4 :=
    (Equiv.ofBijective ofS hofS_bij).symm.trans hS_equiv_fin4
  exact ⟨Finite.of_equiv _ e.symm, by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]⟩

/-- **Exact Gaussian Rank-1 Level-1 Mass**: $\mathrm{Mass}(\Gamma, K(1)) = 1/4$. -/
theorem doubleCosetMass_gaussianRat_rankOne_levelOne :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let J : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ) := 1
    ∀ (inst : Fintype (DoubleCosetQuotient (cmRatToFiniteAdelicU (CyclotomicField 4 ℚ) J).range
        (unitaryLevelOneSubgroup (CyclotomicField 4 ℚ) J))),
      @doubleCosetMass _ _ (cmRatToFiniteAdelicU (CyclotomicField 4 ℚ) J).range
        (unitaryLevelOneSubgroup (CyclotomicField 4 ℚ) J) inst = 1 / 4 := by
  extract_lets instCM J; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  intro inst
  let K := CyclotomicField 4 ℚ
  let _ := inst
  change (∑ x : DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range
      (unitaryLevelOneSubgroup K J),
    ((doubleCosetStabilizerCard (cmRatToFiniteAdelicU K J).range
      (unitaryLevelOneSubgroup K J) x : ℝ)⁻¹)) = 1 / 4
  have hcard1 : Fintype.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range
      (unitaryLevelOneSubgroup K J)) = 1 := by
    rw [← Nat.card_eq_fintype_card]; exact unitaryClassNumber_gaussianRat_one_eq_one
  have hstab4 : ∀ x : DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range
      (unitaryLevelOneSubgroup K J),
      doubleCosetStabilizerCard (cmRatToFiniteAdelicU K J).range
        (unitaryLevelOneSubgroup K J) x = 4 := fun x ↦
    Quotient.inductionOn x fun g ↦ by
      change doubleCosetStabilizerCard _ _ (DoubleCosetQuotient.mk _ _ g) = 4
      rw [doubleCosetStabilizerCard_mk]
      exact (natCard_doubleCosetStabilizer_gaussianRat_rankOne_levelOne g).2
  have hsum : (∑ x : DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range
        (unitaryLevelOneSubgroup K J),
      ((doubleCosetStabilizerCard (cmRatToFiniteAdelicU K J).range
        (unitaryLevelOneSubgroup K J) x : ℝ)⁻¹)) =
      ∑ _x : DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range
        (unitaryLevelOneSubgroup K J), ((4 : ℝ)⁻¹) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hstab4 x]; norm_num
  rw [hsum, Finset.sum_const, Finset.card_univ, hcard1]; norm_num

/-- **Gaussian Rank-1 Mass-to-Cardinality Lower Bound**: for every $N > 0$,
$[K(1) : K(N)] \le 4 \cdot |\Gamma \backslash \mathrm{U}(I_1)(\mathbb{A}_{\mathbb{Q}(i), f}) /
K(N)|$. -/
theorem relIndex_le_four_mul_natCard_gaussianRat_rankOne {N : ℕ} (hN : 0 < N) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let J : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ) := 1
    (unitaryPrincipalCongruence (CyclotomicField 4 ℚ) J N).relIndex
        (unitaryLevelOneSubgroup (CyclotomicField 4 ℚ) J) ≤
      4 * Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU (CyclotomicField 4 ℚ) J).range
        (unitaryPrincipalCongruence (CyclotomicField 4 ℚ) J N)) := by
  extract_lets instCM J; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  let K := CyclotomicField 4 ℚ
  have _ := finite_doubleCosetQuotient_unitaryLevelOne finrank_gaussianRat
    (isTotallyDefiniteHermitianMatrix_one_gaussianRat (n := 1) (by omega))
  have _ := finite_doubleCosetQuotient_of_unitaryPrincipalCongruence_le finrank_gaussianRat
    (isTotallyDefiniteHermitianMatrix_one_gaussianRat (n := 1) (by omega)) hN le_rfl
    (unitaryPrincipalCongruence_le_levelOne K J N)
  obtain ⟨inst1⟩ := nonempty_fintype
    (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range (unitaryLevelOneSubgroup K J))
  obtain ⟨instN⟩ := nonempty_fintype
    (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range (unitaryPrincipalCongruence K J N))
  let _ := inst1; let _ := instN
  have hstab : ∀ g, Finite (doubleCosetStabilizer (cmRatToFiniteAdelicU K J).range
      (unitaryLevelOneSubgroup K J) g) := fun g ↦
    (natCard_doubleCosetStabilizer_gaussianRat_rankOne_levelOne g).1
  have hstabN : ∀ g, Finite (doubleCosetStabilizer (cmRatToFiniteAdelicU K J).range
      (unitaryPrincipalCongruence K J N) g) := fun g ↦ by
    have _ := hstab g
    let emb : doubleCosetStabilizer (cmRatToFiniteAdelicU K J).range
        (unitaryPrincipalCongruence K J N) g →
      doubleCosetStabilizer (cmRatToFiniteAdelicU K J).range (unitaryLevelOneSubgroup K J) g :=
      fun γ ↦ ⟨γ.1, (mem_doubleCosetStabilizer_iff _ _ g γ.1).mpr
        ⟨((mem_doubleCosetStabilizer_iff _ _ g γ.1).mp γ.2).1,
          unitaryPrincipalCongruence_le_levelOne K J N
            ((mem_doubleCosetStabilizer_iff _ _ g γ.1).mp γ.2).2⟩⟩
    exact Finite.of_injective emb fun _ _ h ↦
      Subtype.ext (congrArg (fun z : doubleCosetStabilizer (cmRatToFiniteAdelicU K J).range
        (unitaryLevelOneSubgroup K J) g ↦ z.1) h)
  have hmass := doubleCosetMass_unitaryPrincipalCongruence J (cmRatToFiniteAdelicU K J).range hN
    hstab
  rw [doubleCosetMass_gaussianRat_rankOne_levelOne inst1] at hmass
  have hle := doubleCosetMass_le_card (cmRatToFiniteAdelicU K J).range
    (unitaryPrincipalCongruence K J N) hstabN
  rw [hmass, ← Nat.card_eq_fintype_card] at hle
  have hR : ((unitaryPrincipalCongruence K J N).relIndex (unitaryLevelOneSubgroup K J) : ℝ) ≤
      (4 * Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range
        (unitaryPrincipalCongruence K J N)) : ℕ) := by push_cast; linarith
  exact_mod_cast hR

/-- **Theorem D (Inert-Prime Double-Coset Cardinality Sharpness Lower Bound)**: for any finite set
$S$ of primes $p \equiv 3 \pmod 4$,
$\frac{1}{4} \prod_{p \in S} (p + 1) \le
|\mathrm{U}(I_1)(\mathbb{Q}(i)) \backslash \mathrm{U}(I_1)(\mathbb{A}_{\mathbb{Q}(i), f}) /
K(\prod_{p \in S} p)|$. -/
theorem natCard_doubleCosetQuotient_gaussianRat_rankOne_inert_prod_ge (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let J : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ) := 1
    (∏ p ∈ S, (p + 1)) / 4 ≤
      Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU (CyclotomicField 4 ℚ) J).range
        (unitaryPrincipalCongruence (CyclotomicField 4 ℚ) J (∏ p ∈ S, p))) := by
  extract_lets instCM J; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  have hN : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp ↦ (hS p hp).1.pos
  have h1 := (relIndex_unitaryPrincipalCongruence_gaussianRat_one_inert_prod_ge S hS).trans
    (relIndex_le_four_mul_natCard_gaussianRat_rankOne hN)
  dsimp only [J] at h1 ⊢; omega

/-- **Theorem D (Concrete Rank-1 Witness at $N = 21 = 3 \cdot 7$)**:
$8 \le |\mathrm{U}(I_1)(\mathbb{Q}(i)) \backslash
\mathrm{U}(I_1)(\mathbb{A}_{\mathbb{Q}(i), f}) / K(21)|$. -/
theorem natCard_doubleCosetQuotient_gaussianRat_rankOne_twentyOne :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let J : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ) := 1
    8 ≤ Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU (CyclotomicField 4 ℚ) J).range
      (unitaryPrincipalCongruence (CyclotomicField 4 ℚ) J 21)) := by
  extract_lets instCM J; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  have h := relIndex_unitaryPrincipalCongruence_gaussianRat_one_twentyOne.trans
    (relIndex_le_four_mul_natCard_gaussianRat_rankOne (N := 21) (by norm_num))
  dsimp only [J] at h ⊢; omega

private def chi4 : DirichletCharacter ℂ 4 where
  toFun z := if z.val = 1 then 1 else if z.val = 3 then -1 else 0
  map_one' := by
    change (if (1 : ZMod 4).val = 1 then (1 : ℂ) else if (1 : ZMod 4).val = 3 then -1 else 0) = 1
    have h1 : (1 : ZMod 4).val = 1 := rfl
    simp [h1]
  map_mul' a b := by
    have hmul : (a * b).val = (a.val * b.val) % 4 := ZMod.val_mul a b
    have ha := a.val_lt; have hb := b.val_lt
    have hsplit : ∀ k : ℕ, k < 4 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun k hk ↦ by omega
    rcases hsplit a.val ha with ha' | ha' | ha' | ha' <;>
      rcases hsplit b.val hb with hb' | hb' | hb' | hb' <;>
      simp [hmul, ha', hb']
  map_nonunit' a ha := by
    have hlt := a.val_lt
    have hsplit : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
    rcases hsplit with h0 | h1 | h2 | h3
    · simp [h0]
    · exfalso; apply ha
      rw [show a = 1 from ZMod.val_injective 4 (by rw [h1]; rfl)]; exact isUnit_one
    · simp [h2]
    · exfalso; apply ha
      have ha3 : a = 3 := ZMod.val_injective 4 (by rw [h3]; rfl)
      rw [ha3]
      exact isUnit_iff_exists_inv.mpr ⟨3, ZMod.val_injective 4 (by rw [ZMod.val_mul]; rfl)⟩

private lemma chi4_apply (z : ZMod 4) :
    chi4 z = if z.val = 1 then 1 else if z.val = 3 then -1 else 0 := rfl

private lemma chi4_natCast (m : ℕ) :
    chi4 (m : ZMod 4) = if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0 := by
  rw [chi4_apply, ZMod.val_natCast 4 m]

private lemma chi4_ne_one : chi4 ≠ 1 := fun h ↦ by
  have h3 := congrArg (fun χ : DirichletCharacter ℂ 4 ↦ χ (3 : ZMod 4)) h
  have hu3 : IsUnit (3 : ZMod 4) :=
    isUnit_iff_exists_inv.mpr ⟨3, ZMod.val_injective 4 (by rw [ZMod.val_mul]; rfl)⟩
  have hval3 : (3 : ZMod 4).val = 3 := rfl
  rw [chi4_apply, hval3, MulChar.one_apply hu3] at h3
  norm_num at h3

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg hft
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih hft
    nlinarith

/-- **Theorem D (Asymptotic Sharpness / Non-Existence of an $O(N)$ Bound at Rank $1$)**:
no constant $C \in \mathbb{N}$ satisfies
$|\mathrm{U}(I_1)(\mathbb{Q}(i)) \backslash \mathrm{U}(I_1)(\mathbb{A}_{\mathbb{Q}(i), f}) /
K(N)| \le C \cdot N$ for all $N > 0$. This proves that the exponent $d_n = n^2 + 1$ cannot be
lowered to $n^2$ globally over all levels $N$. -/
theorem not_exists_linear_bound_doubleCosetQuotient_gaussianRat_rankOne :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let J : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ) := 1
    ¬ ∃ C : ℕ, ∀ {N : ℕ}, 0 < N →
      Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU (CyclotomicField 4 ℚ) J).range
        (unitaryPrincipalCongruence (CyclotomicField 4 ℚ) J N)) ≤ C * N := by
  extract_lets instCM J; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  rintro ⟨C, hC⟩
  have hsum_eq : ∀ B : ℕ, 2 * ∑ p ∈ Nat.primesLE B with p % 4 = 3, (p : ℝ)⁻¹ =
      (∑ p ∈ Nat.primesLE B with p ∉ ({2} : Finset ℕ), (p : ℝ)⁻¹) -
        (∑ p ∈ Nat.primesLE B, chi4 p / (p : ℂ)).re := fun B ↦ by
    rw [Complex.re_sum, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    have hchi_re : (chi4 p / (p : ℂ)).re = (chi4 p).re * (p : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hchi_re, chi4_natCast]
    rcases hpp.eq_two_or_odd with rfl | hodd
    · simp
    · have hp2 : p ≠ 2 := by omega
      have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod with h1 | h3
      · simp [h1, hp2]
      · simp [h3, hp2]; ring
  obtain ⟨ℓ, hℓ, _⟩ := chi4.exists_tendsto_sum_primesLE_div chi4_ne_one
  have hre : Tendsto (fun B : ℕ ↦ -((∑ p ∈ Nat.primesLE B, chi4 p / (p : ℂ)).re))
      atTop (𝓝 (-ℓ.re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hℓ).neg
  have htot := Nat.tendsto_sum_primesLE_filter_notMem_inv_atTop ({2} : Finset ℕ)
  have hdiv2 : Tendsto (fun B : ℕ ↦ 2 * ∑ p ∈ Nat.primesLE B with p % 4 = 3, (p : ℝ)⁻¹)
      atTop atTop := by
    have hadd := Filter.Tendsto.atTop_add htot hre
    exact hadd.congr fun B ↦ by rw [hsum_eq B, sub_eq_add_neg]
  obtain ⟨B, hB⟩ := (Filter.tendsto_atTop.mp hdiv2 (2 * (4 * (C : ℝ) + 4))).exists
  let S := (Nat.primesLE B).filter fun p ↦ p % 4 = 3
  have hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3 := fun p hp ↦
    ⟨Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  let N := ∏ p ∈ S, p
  have hN_pos : 0 < N := Finset.prod_pos fun p hp ↦ (hS p hp).1.pos
  have hprod_gt : (4 * (C : ℝ) + 4) < (∏ p ∈ S, (p + 1) : ℕ) / (N : ℝ) := by
    have hsum_gt : 4 * (C : ℝ) + 4 ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by dsimp only [S]; linarith
    have hprod_eq : ∏ p ∈ S, (1 + (p : ℝ)⁻¹) = ((∏ p ∈ S, (p + 1) : ℕ) : ℝ) / (N : ℝ) := by
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p hp).1.ne_zero
      rw [Nat.cast_add, Nat.cast_one, add_div, div_self hp0, one_div]
    calc 4 * (C : ℝ) + 4 < 1 + ∑ p ∈ S, (p : ℝ)⁻¹ := by linarith
      _ ≤ ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := one_add_sum_le_prod_one_add S fun p _ ↦ by positivity
      _ = ((∏ p ∈ S, (p + 1) : ℕ) : ℝ) / (N : ℝ) := hprod_eq
  have hnat_gt : 4 * C * N < ∏ p ∈ S, (p + 1) := by
    have hR : (4 * (C : ℝ) + 4) * (N : ℝ) < ((∏ p ∈ S, (p + 1) : ℕ) : ℝ) :=
      (lt_div_iff₀ (Nat.cast_pos.mpr hN_pos)).mp hprod_gt
    have hR' : ((4 * C * N : ℕ) : ℝ) < ((∏ p ∈ S, (p + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith [show (0 : ℝ) < (N : ℝ) from Nat.cast_pos.mpr hN_pos]
    exact_mod_cast hR'
  have hupper := hC hN_pos
  have hlower := (relIndex_unitaryPrincipalCongruence_gaussianRat_one_inert_prod_ge S hS).trans
    (relIndex_le_four_mul_natCard_gaussianRat_rankOne hN_pos)
  dsimp only [J, N] at hupper hlower hnat_gt; nlinarith

end TheoremD

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
