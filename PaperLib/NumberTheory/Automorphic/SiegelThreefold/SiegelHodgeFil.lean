/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelBggComplex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Hodge--de Rham Filtration & Fontaine--Laffaille Structure on $H^3(\mathcal{A}_{2,N}, \mathcal{V})$

Formalizes the four-step Hodge--de Rham filtration $F^0 \ge F^1 \ge F^2 \ge F^3 > 0$ on the
middle de Rham cohomology $H^3_{\mathrm{dR}}(\mathcal{A}_{2,N}, \mathcal{V})$ of the genus-$2$
Siegel modular threefold, symplectic Poincaré--Serre duality pairing $F^p$ with
$H^3 / F^{w + 1 - p}$, Mazur's integral minor divisibility and Newton-above-Hodge polygon
inequality, and crystalline Fontaine--Laffaille strongly divisible lattices for primes
$\ell > 2m + 3$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Four-Step Hodge--de Rham Filtration and Graded Bidegrees**: links `HodgeFilProfile` directly
   to the dual BGG Hodge jumps of `SiegelBggComplex`, constructs the $\mathbb{Z}$-indexed
   decreasing filtration `hodgeFilStep` on $H^3 \cong K^{4d}$, proves exhaustiveness,
   separatedness, strict four-step inclusions $\top = F^{h_0} > F^{h_1} > F^{h_2} > F^{h_3} > \bot$,
   exact step and graded dimensions, and specializes to the spinor weight-$2m + 3$ profile with
   graded pieces in degrees $(2m + 3, 0)$, $(2m + 2, 1)$, $(1, 2m + 2)$, $(0, 2m + 3)$
   (Hodge--Tate weights $\{0, 1, 2m + 2, 2m + 3\}$) and the Faltings--Chai $\mathcal{V}_{2m-1, 0}$
   weight-$2m + 2$ profile (Hodge--Tate weights $\{0, 1, 2m + 1, 2m + 2\}$).
2. **Symplectic Poincaré--Serre Duality**: constructs the alternating unimodular bilinear pairing
   on $H^3$, proves exact orthogonality $(F^{w + 1 - p})^\perp = F^p$ for every $p \in \mathbb{Z}$,
   and builds an explicit constructive `LinearEquiv`
   $F^p \xrightarrow{\sim} (H^3 / F^{w + 1 - p})^*$ over any commutative ring $R$ (specializing to
   $F^p \simeq (H^3 / F^{2m + 4 - p})^*$ of exact weight $2m + 3$).
3. **Mazur Integral Minor Divisibility and Hodge vs Newton Polygons**: for any integral Frobenius
   matrix $A = U \cdot \mathrm{diag}(\ell^{h_0}, \ell^{h_1}, \ell^{h_2}, \ell^{h_3})$, proves
   exact $\ell$-power divisibility of all four characteristic-polynomial coefficients
   $\ell^{P_H(k)} \mid e_k(A)$ and $\det(A) = \det(U)\,\ell^{2w}$; proves Mazur's inequality
   $P_N(k) \ge P_H(k)$ with endpoint coincidence $P_N(4) = P_H(4) = 2w$, the ordinarity
   characterization $P_N = P_H \iff \nu = h$, and strict interior elevation of the supersingular
   polygon.
4. **Crystalline Fontaine--Laffaille Admissibility ($\ell > 2m + 3$)**: constructs divided
   Frobenius maps $\varphi_p$ on the integral Hodge lattice $\mathbb{Z}^4$, proves compatibility
   $\varphi_p = \ell \varphi_{p + 1}$ on $F^{p + 1}$, degree-$0$ Frobenius recovery, and strong
   divisibility $\sum_q \mathrm{im}(\varphi_{h_q}) = \mathbb{Z}^4$ for unimodular $U$; proves
   equivalence of strict Fontaine--Laffaille admissibility for $\mathcal{V}_{2m - 1, 0}$
   ($2m + 2 \le \ell - 2$) and the weight-$2m + 3$ width bound $\ell > 2m + 3$, together with
   pairwise distinctness of all four Hodge--Tate weights in $\mathbb{Z}/\ell\mathbb{Z}$.
5. **Ground Realizations ($m = 2, \ell = 11$) and Sharpness Suite ($\ell = 7$ Failure)**:
   instantiates $m = 2$, $\ell = 11$ (weight $7 < 11$, four distinct mod-$11$ weights, strict
   supersingular Mazur gap) alongside sharpness obstructions at $\ell = 7$ (failing $\ell > 7$
   with mod-$7$ weight collision $0 \equiv 7$), $\ell = 5$, and below-Hodge slope violation.

## Main definitions

* `HodgeFilProfile`, `HodgeFilIsSymmRegular`, `hodgeFilJump`, `hodgeFilOfWeight`,
  `hodgeFilSpinorProfile`, `hodgeFilRegProfile`, `hodgeFilBidegree`.
* `hodgeFilSpace`, `hodgeFilStep`, `hodgeFilF`, `hodgeFilBasisVec`.
* `hodgeFilPairing`, `hodgeFilPoincareToDual`, `hodgeFilPoincareFromDual`,
  `hodgeFilPoincareEquiv`.
* `hodgeFilFrobMat`, `hodgeFilCharE1`, `hodgeFilCharE2`, `hodgeFilCharE3`, `hodgeFilCharE4`,
  `hodgeFilHodgePoly`, `hodgeFilNewtonPoly`, `HodgeFilIsMazurNewton`, `hodgeFilSupersingSlopes`.
* `hodgeFilDivFrob`, `HodgeFilIsFLAdmissible`, `HodgeFilIsStrictFL`.

## Main results

* `hodgeFil_ofWeight_eq_bggJumps`, `hodgeFil_regular_profiles_spec`,
  `hodgeFil_filtration_chain_and_graded`.
* `hodgeFil_pairing_alternating_nondeg`, `hodgeFil_step_orth_iff`,
  `hodgeFil_poincare_serre_duality`.
* `hodgeFil_mazur_minor_divisibility`, `hodgeFil_mazur_newton_above_hodge`,
  `hodgeFil_supersing_strict_above_hodge`.
* `hodgeFil_divFrob_stronglyDivisible`, `hodgeFil_fl_bound_equiv_and_distinct_mod_ell`.
* `hodgeFil_ground_realizations_m2_ell11`, `hodgeFil_sharpness_ell7_and_failures`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-662-02632-8,
  MR1083353, Zbl 0744.14031, Ch. VI, §5.
* J.-M. Fontaine and G. Laffaille, *Construction de représentations $p$-adiques*, Ann. Sci. Éc.
  Norm. Supér. (4) **15** (1982), no. 4, 547--608, doi:10.24033/asens.1437.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $l$-adic lifts of automorphic
  mod $l$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1--181,
  doi:10.1007/s10240-008-0016-1, §2.4.1.
* B. Mazur, *Frobenius and the Hodge filtration*, Bull. Amer. Math. Soc. **78** (1972),
  653--667, doi:10.1090/S0002-9904-1972-12976-8.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Math. **1968**, Springer-Verlag, Berlin, 2009, doi:10.1007/978-3-540-89306-6.

## Tags

Hodge filtration, de Rham cohomology, Poincare-Serre duality, Mazur inequality, Hodge polygon,
Newton polygon, Fontaine-Laffaille module, crystalline representation, Siegel threefold
-/

public section

open Matrix Finset Submodule
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Four-Step Hodge--de Rham Filtration and Graded Pieces -/

section HodgeFiltration

/-- Four-tuple of integer Hodge--Tate weights $(h_0, h_1, h_2, h_3) \in \mathbb{Z}^4$ governing a
four-step Hodge--de Rham filtration on $H^3_{\mathrm{dR}}(\mathcal{A}_{2,N}, \mathcal{V})$. -/
abbrev HodgeFilProfile : Type :=
  Fin 4 → ℤ

/-- Indexed evaluation of the four Hodge--Tate jumps $h_i$ ($i \in \mathrm{Fin}\,4$). -/
@[expose]
def hodgeFilJump (P : HodgeFilProfile) : Fin 4 → ℤ :=
  P

/-- Regularity and symplectic weight symmetry for a four-step Hodge profile:
$0 = h_0 < h_1 < h_2 < h_3$ and $h_1 + h_2 = h_3$. -/
@[expose]
def HodgeFilIsSymmRegular (P : HodgeFilProfile) : Prop :=
  P 0 = 0 ∧ P 0 < P 1 ∧ P 1 < P 2 ∧ P 2 < P 3 ∧ P 1 + P 2 = P 3

/-- Hodge profile $(0, b + 1, a + 2, a + b + 3)$ induced by a local-system highest weight
$\lambda = (a, b)$ from `SiegelBggComplex`. -/
@[expose]
def hodgeFilOfWeight (μ : BggCompWeight) : HodgeFilProfile :=
  bggCompHodgeJumps μ

/-- Weight-$(2m + 3)$ spinor Hodge profile $(0, 1, 2m + 2, 2m + 3)$ with graded Hodge bidegrees
$(2m + 3, 0)$, $(2m + 2, 1)$, $(1, 2m + 2)$, and $(0, 2m + 3)$. -/
@[expose]
def hodgeFilSpinorProfile (m : ℕ) : HodgeFilProfile :=
  hodgeFilOfWeight (bggCompSpinorLocal m)

/-- Faltings--Chai Hodge profile $(0, 1, 2m + 1, 2m + 2)$ attached directly to the local system
$\mathcal{V}_{2m - 1, 0}$ at regular Siegel weight $(2m + 2, 3)$. -/
@[expose]
def hodgeFilRegProfile (m : ℕ) : HodgeFilProfile :=
  hodgeFilOfWeight (bggCompRegLocal m)

/-- The four graded Hodge bidegrees $(p_i, q_i) = (h_3 - h_i, h_i)$ satisfying $p_i + q_i = h_3$. -/
@[expose]
def hodgeFilBidegree (P : HodgeFilProfile) (i : Fin 4) : ℤ × ℤ :=
  (P 3 - hodgeFilJump P i, hodgeFilJump P i)

/-- Compatibility of `hodgeFilOfWeight` with `bggCompHodgeJumps` and equivalence of
`HodgeFilIsSymmRegular (hodgeFilOfWeight μ)` with $G$-dominance `BggCompIsGDom μ`. -/
theorem hodgeFil_ofWeight_eq_bggJumps (μ : BggCompWeight) :
    hodgeFilJump (hodgeFilOfWeight μ) = bggCompHodgeJumps μ ∧
      hodgeFilOfWeight μ 3 = bggCompMotivicWeight μ ∧
      (HodgeFilIsSymmRegular (hodgeFilOfWeight μ) ↔ BggCompIsGDom μ) := by
  have hsym0 := bggComp_hodgeJumps_symm_and_strictMono.1 μ 0
  have hsym1 := bggComp_hodgeJumps_symm_and_strictMono.1 μ 1
  have hmono_iff := bggComp_hodgeJumps_symm_and_strictMono.2.1 μ
  have h00 : bggCompHodgeJumps μ 0 = 0 := rfl
  have hw3 : bggCompHodgeJumps μ 3 = bggCompMotivicWeight μ := by
    have hrev0 : (0 : Fin 4).rev = 3 := rfl
    rw [hrev0, h00, zero_add] at hsym0
    exact hsym0
  refine ⟨rfl, hw3, ?_⟩
  constructor
  · rintro ⟨_, h01, h12, h23, _⟩
    rw [← hmono_iff]
    intro i j hij
    change bggCompHodgeJumps μ i < bggCompHodgeJumps μ j
    change bggCompHodgeJumps μ 0 < bggCompHodgeJumps μ 1 at h01
    change bggCompHodgeJumps μ 1 < bggCompHodgeJumps μ 2 at h12
    change bggCompHodgeJumps μ 2 < bggCompHodgeJumps μ 3 at h23
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases hfin4 i with rfl | rfl | rfl | rfl <;>
      rcases hfin4 j with rfl | rfl | rfl | rfl <;> omega
  · intro hdom
    have hmono : StrictMono (bggCompHodgeJumps μ) := hmono_iff.mpr hdom
    have hrev1 : (1 : Fin 4).rev = 2 := rfl
    rw [hrev1, ← hw3] at hsym1
    exact ⟨h00, hmono (by decide), hmono (by decide), hmono (by decide), hsym1⟩

/-- Exact Hodge--Tate weights, Hodge bidegrees, and symmetry regularity for both
`hodgeFilSpinorProfile m` (weight $2m + 3$) and `hodgeFilRegProfile m` (weight $2m + 2$). -/
theorem hodgeFil_regular_profiles_spec (m : ℕ) :
    HodgeFilIsSymmRegular (hodgeFilSpinorProfile m) ∧
      hodgeFilJump (hodgeFilSpinorProfile m) = ![0, 1, 2 * (m : ℤ) + 2, 2 * (m : ℤ) + 3] ∧
      hodgeFilBidegree (hodgeFilSpinorProfile m) 0 = (2 * (m : ℤ) + 3, 0) ∧
      hodgeFilBidegree (hodgeFilSpinorProfile m) 1 = (2 * (m : ℤ) + 2, 1) ∧
      hodgeFilBidegree (hodgeFilSpinorProfile m) 2 = (1, 2 * (m : ℤ) + 2) ∧
      hodgeFilBidegree (hodgeFilSpinorProfile m) 3 = (0, 2 * (m : ℤ) + 3) ∧
      (1 ≤ m → HodgeFilIsSymmRegular (hodgeFilRegProfile m)) ∧
      hodgeFilJump (hodgeFilRegProfile m) = ![0, 1, 2 * (m : ℤ) + 1, 2 * (m : ℤ) + 2] ∧
      hodgeFilBidegree (hodgeFilRegProfile m) 0 = (2 * (m : ℤ) + 2, 0) ∧
      hodgeFilBidegree (hodgeFilRegProfile m) 1 = (2 * (m : ℤ) + 1, 1) ∧
      hodgeFilBidegree (hodgeFilRegProfile m) 2 = (1, 2 * (m : ℤ) + 1) ∧
      hodgeFilBidegree (hodgeFilRegProfile m) 3 = (0, 2 * (m : ℤ) + 2) := by
  obtain ⟨hreg_j, _, hspin_j, _⟩ := bggComp_hodgeJumps_symm_and_strictMono.2.2 m
  have hs : hodgeFilSpinorProfile m = ![0, 1, 2 * (m : ℤ) + 2, 2 * (m : ℤ) + 3] := hspin_j
  have hr : hodgeFilRegProfile m = ![0, 1, 2 * (m : ℤ) + 1, 2 * (m : ℤ) + 2] := hreg_j
  refine ⟨?_, hs, ?_, ?_, ?_, ?_, ?_, hr, ?_, ?_, ?_, ?_⟩
  · rw [HodgeFilIsSymmRegular, hs]; dsimp
    exact ⟨rfl, by omega, by omega, by omega, by ring⟩
  · rw [hodgeFilBidegree, hodgeFilJump, hs]
    exact Prod.ext (by simp) rfl
  · rw [hodgeFilBidegree, hodgeFilJump, hs]
    exact Prod.ext (by dsimp; ring) rfl
  · rw [hodgeFilBidegree, hodgeFilJump, hs]
    exact Prod.ext (by dsimp; ring) rfl
  · rw [hodgeFilBidegree, hodgeFilJump, hs]
    exact Prod.ext (by dsimp; ring) rfl
  · intro hm
    rw [HodgeFilIsSymmRegular, hr]; dsimp
    exact ⟨rfl, by omega, by omega, by omega, by ring⟩
  · rw [hodgeFilBidegree, hodgeFilJump, hr]
    exact Prod.ext (by simp) rfl
  · rw [hodgeFilBidegree, hodgeFilJump, hr]
    exact Prod.ext (by dsimp; ring) rfl
  · rw [hodgeFilBidegree, hodgeFilJump, hr]
    exact Prod.ext (by dsimp; ring) rfl
  · rw [hodgeFilBidegree, hodgeFilJump, hr]
    exact Prod.ext (by dsimp; ring) rfl

/-- Filtered de Rham cohomology carrier $H^3 \cong \bigoplus_{i = 0}^{3} R^d$ with four Hodge
blocks of equal multiplicity $d$ over any commutative ring $R$. -/
abbrev hodgeFilSpace (R : Type*) (d : ℕ) : Type _ :=
  Fin 4 → (Fin d → R)

/-- Standard basis vector $e_{i, r} \in H^3$ supported in Hodge block $i \in \mathrm{Fin}\,4$ and
multiplicity coordinate $r \in \mathrm{Fin}\,d$. -/
@[expose]
def hodgeFilBasisVec (R : Type*) [Zero R] [One R] {d : ℕ} (i : Fin 4) (r : Fin d) :
    hodgeFilSpace R d :=
  fun j s ↦ if j = i ∧ s = r then 1 else 0

/-- $\mathbb{Z}$-indexed decreasing Hodge filtration submodule
$F^p H^3 = \{ v \in H^3 \mid \forall i,\; h_i < p \Rightarrow v_i = 0 \}$ over any commutative
ring $R$. -/
@[expose]
def hodgeFilStep (R : Type*) [CommRing R] (P : HodgeFilProfile) (d : ℕ) (p : ℤ) :
    Submodule R (hodgeFilSpace R d) where
  carrier := { v | ∀ i : Fin 4, hodgeFilJump P i < p → v i = 0 }
  add_mem' {u v} hu hv i hi := by
    simp only [Pi.add_apply, hu i hi, hv i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {v} hv i hi := by
    simp only [Pi.smul_apply, hv i hi, smul_zero]

/-- The four canonical Hodge filtration steps $F^{h_j} H^3$ ($j \in \mathrm{Fin}\,4$). -/
@[expose]
def hodgeFilF (R : Type*) [CommRing R] (P : HodgeFilProfile) (d : ℕ) (j : Fin 4) :
    Submodule R (hodgeFilSpace R d) :=
  hodgeFilStep R P d (hodgeFilJump P j)

private lemma hodgeFil_jump_strictMono {P : HodgeFilProfile} (hP : HodgeFilIsSymmRegular P) :
    StrictMono (hodgeFilJump P) := by
  obtain ⟨_, h01, h12, h23, _⟩ := hP
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    (dsimp [hodgeFilJump]; first | omega | exact absurd hij (by decide))

private lemma hodgeFil_jump_symm {P : HodgeFilProfile} (hP : HodgeFilIsSymmRegular P) (i : Fin 4) :
    hodgeFilJump P i + hodgeFilJump P i.rev = P 3 := by
  obtain ⟨h0, _, _, _, h12⟩ := hP
  fin_cases i <;> dsimp [hodgeFilJump, Fin.rev] <;> omega

private noncomputable def hodgeFilStepEquiv (K : Type*) [Field K] {P : HodgeFilProfile}
    (hP : HodgeFilIsSymmRegular P) (d : ℕ) (j : Fin 4) :
    hodgeFilF K P d j ≃ₗ[K] ({ i : Fin 4 // j ≤ i } → (Fin d → K)) where
  toFun v i := v.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w :=
    ⟨fun i ↦ if h : j ≤ i then w ⟨i, h⟩ else 0, by
      intro i hi
      have hlt : i < j := (hodgeFil_jump_strictMono hP).lt_iff_lt.mp hi
      have hnot : ¬ (j ≤ i) := not_le_of_gt hlt
      simp [hnot]⟩
  left_inv v := by
    ext i r
    by_cases h : j ≤ i
    · simp [h]
    · have hlt : i < j := lt_of_not_ge h
      have hv0 : v.val i = 0 := v.property i ((hodgeFil_jump_strictMono hP) hlt)
      simp [h, hv0]
  right_inv w := by
    ext i r
    simp [i.property]

/-- Complete four-step Hodge filtration structure on $H^3 \cong K^{4d}$ for any regular symmetric
profile $P$ and multiplicity $d \ge 1$: exhaustiveness ($F^p = \top$ for $p \le 0$), separatedness
($F^p = \bot$ for $p > w$), antitonicity, strict four-step descending chain
$\top = F^{h_0} > F^{h_1} > F^{h_2} > F^{h_3} > \bot$, exact step dimensions $(4d, 3d, 2d, d)$,
and graded quotient dimensions $\dim (F^p / F^{p + 1}) = d$ at $p \in \{h_0, h_1, h_2, h_3\}$ and
$0$ elsewhere. -/
theorem hodgeFil_filtration_chain_and_graded (K : Type*) [Field K] {P : HodgeFilProfile}
    (hP : HodgeFilIsSymmRegular P) (d : ℕ) :
    (∀ p : ℤ, p ≤ 0 → hodgeFilStep K P d p = ⊤) ∧
      (∀ p : ℤ, P 3 < p → hodgeFilStep K P d p = ⊥) ∧
      (∀ p q : ℤ, p ≤ q → hodgeFilStep K P d q ≤ hodgeFilStep K P d p) ∧
      (1 ≤ d →
        hodgeFilF K P d 0 = ⊤ ∧
        hodgeFilF K P d 1 < hodgeFilF K P d 0 ∧
        hodgeFilF K P d 2 < hodgeFilF K P d 1 ∧
        hodgeFilF K P d 3 < hodgeFilF K P d 2 ∧
        ⊥ < hodgeFilF K P d 3) ∧
      (∀ j : Fin 4, Module.finrank K (hodgeFilF K P d j) = (4 - j.val) * d) ∧
      (∀ j : Fin 4,
        Module.finrank K (hodgeFilStep K P d (hodgeFilJump P j) ⧸
          (hodgeFilStep K P d (hodgeFilJump P j + 1)).comap
            (hodgeFilStep K P d (hodgeFilJump P j)).subtype) = d) ∧
      (∀ p : ℤ, (∀ j : Fin 4, p ≠ hodgeFilJump P j) →
        hodgeFilStep K P d p = hodgeFilStep K P d (p + 1)) := by
  have hmono := hodgeFil_jump_strictMono hP
  have hanti : ∀ p q : ℤ, p ≤ q → hodgeFilStep K P d q ≤ hodgeFilStep K P d p := by
    intro p q hpq v hv i hi
    exact hv i (lt_of_lt_of_le hi hpq)
  have hdimF : ∀ j : Fin 4, Module.finrank K (hodgeFilF K P d j) = (4 - j.val) * d := by
    intro j
    rw [(hodgeFilStepEquiv K hP d j).finrank_eq, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, smul_eq_mul, Finset.card_univ]
    have hcard : Fintype.card { i : Fin 4 // j ≤ i } = 4 - j.val := by fin_cases j <;> decide
    rw [hcard]
  have h0eq : hodgeFilJump P 0 = 0 := hP.1
  have h3eq : hodgeFilJump P 3 = P 3 := rfl
  have htop : ∀ p : ℤ, p ≤ 0 → hodgeFilStep K P d p = ⊤ := by
    intro p hp
    rw [eq_top_iff]
    intro v _ i hi
    have h0le : 0 ≤ hodgeFilJump P i := by
      have hge := hmono.monotone (Fin.zero_le i)
      rw [h0eq] at hge
      exact hge
    omega
  have hbot : ∀ p : ℤ, P 3 < p → hodgeFilStep K P d p = ⊥ := by
    intro p hp
    rw [eq_bot_iff]
    intro v hv
    ext i r
    have hle : hodgeFilJump P i ≤ P 3 := by
      have hle' := hmono.monotone (show i ≤ 3 by fin_cases i <;> decide)
      rw [h3eq] at hle'
      exact hle'
    have hi0 := hv i (lt_of_le_of_lt hle hp)
    simp [hi0]
  refine ⟨htop, hbot, hanti, ?_, hdimF, ?_, ?_⟩
  · intro hd
    have hF0 : hodgeFilF K P d 0 = ⊤ := htop (hodgeFilJump P 0) (by rw [h0eq])
    have hlt_of_dim : ∀ (A B : Submodule K (hodgeFilSpace K d)),
        A ≤ B → Module.finrank K A < Module.finrank K B → A < B := by
      intro A B hAB hlt
      exact lt_of_le_of_ne hAB fun hEq ↦ by rw [hEq] at hlt; exact lt_irrefl _ hlt
    have hdim0 : Module.finrank K (hodgeFilF K P d 0) = 4 * d := hdimF 0
    have hdim1 : Module.finrank K (hodgeFilF K P d 1) = 3 * d := hdimF 1
    have hdim2 : Module.finrank K (hodgeFilF K P d 2) = 2 * d := hdimF 2
    have hdim3 : Module.finrank K (hodgeFilF K P d 3) = d := by
      simpa using hdimF 3
    refine ⟨hF0, ?_, ?_, ?_, ?_⟩
    · exact hlt_of_dim _ _ (hanti _ _ (le_of_lt (hmono (by decide)))) (by omega)
    · exact hlt_of_dim _ _ (hanti _ _ (le_of_lt (hmono (by decide)))) (by omega)
    · exact hlt_of_dim _ _ (hanti _ _ (le_of_lt (hmono (by decide)))) (by omega)
    · exact hlt_of_dim ⊥ _ bot_le (by rw [finrank_bot]; omega)
  · intro j
    have hle : hodgeFilStep K P d (hodgeFilJump P j + 1) ≤
        hodgeFilStep K P d (hodgeFilJump P j) := hanti _ _ (by omega)
    have hstep_succ : ∀ k : Fin 3,
        hodgeFilStep K P d (hodgeFilJump P k.castSucc + 1) = hodgeFilF K P d k.succ := by
      intro k
      ext v
      constructor <;> intro hv i hi
      · exact hv i (by
          have hlt : i < k.succ := hmono.lt_iff_lt.mp hi
          have hle_k : i ≤ k.castSucc := Fin.le_castSucc_iff.mpr hlt
          have := hmono.monotone hle_k
          omega)
      · exact hv i (by
          have h2 : hodgeFilJump P k.castSucc < hodgeFilJump P k.succ :=
            hmono Fin.castSucc_lt_succ
          omega)
    have hnext : Module.finrank K (hodgeFilStep K P d (hodgeFilJump P j + 1)) =
        (3 - j.val) * d := by
      fin_cases j
      · dsimp only
        change Module.finrank K (hodgeFilStep K P d (hodgeFilJump P (0 : Fin 3).castSucc + 1)) = _
        rw [hstep_succ 0, hdimF (Fin.succ 0)]; rfl
      · dsimp only
        change Module.finrank K (hodgeFilStep K P d (hodgeFilJump P (1 : Fin 3).castSucc + 1)) = _
        rw [hstep_succ 1, hdimF (Fin.succ 1)]; rfl
      · dsimp only
        change Module.finrank K (hodgeFilStep K P d (hodgeFilJump P (2 : Fin 3).castSucc + 1)) = _
        rw [hstep_succ 2, hdimF (Fin.succ 2)]; rfl
      · dsimp only
        change Module.finrank K (hodgeFilStep K P d (hodgeFilJump P 3 + 1)) = _
        rw [hbot _ (by rw [h3eq]; omega), finrank_bot]; simp
    have hq := Submodule.finrank_quotient_add_finrank
      ((hodgeFilStep K P d (hodgeFilJump P j + 1)).comap
        (hodgeFilStep K P d (hodgeFilJump P j)).subtype)
    have hcomap : Module.finrank K
        ((hodgeFilStep K P d (hodgeFilJump P j + 1)).comap
          (hodgeFilStep K P d (hodgeFilJump P j)).subtype) =
        Module.finrank K (hodgeFilStep K P d (hodgeFilJump P j + 1)) :=
      LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
    rw [hcomap, hnext] at hq
    have hcur : Module.finrank K (hodgeFilStep K P d (hodgeFilJump P j)) = (4 - j.val) * d :=
      hdimF j
    rw [hcur] at hq
    have hjlt : j.val < 4 := j.isLt
    have hsub : (4 - j.val) * d = d + (3 - j.val) * d := by
      have : 4 - j.val = 1 + (3 - j.val) := by omega
      rw [this, add_mul, one_mul]
    omega
  · intro p hp
    ext v
    constructor <;> intro hv i hi
    · have hne : p ≠ hodgeFilJump P i := hp i
      exact hv i (by omega)
    · exact hv i (by omega)

end HodgeFiltration

/-! ### 2. Symplectic Poincaré--Serre Duality Pairing -/

section PoincareSerreDuality

/-- Alternating unimodular symplectic pairing on $H^3 \cong R^{4d}$, given by
$\sum_r (u_0(r) v_3(r) + u_1(r) v_2(r) - u_2(r) v_1(r) - u_3(r) v_0(r))$. -/
@[expose]
def hodgeFilPairing (R : Type*) [CommRing R] (d : ℕ) :
    hodgeFilSpace R d →ₗ[R] hodgeFilSpace R d →ₗ[R] R where
  toFun u :=
    { toFun := fun v ↦
        ∑ r : Fin d, (u 0 r * v 3 r + u 1 r * v 2 r - u 2 r * v 1 r - u 3 r * v 0 r)
      map_add' := fun v₁ v₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring }
  map_add' u₁ u₂ := by
    apply LinearMap.ext
    intro v
    change (∑ r : Fin d, ((u₁ + u₂) 0 r * v 3 r + (u₁ + u₂) 1 r * v 2 r -
        (u₁ + u₂) 2 r * v 1 r - (u₁ + u₂) 3 r * v 0 r)) =
      (∑ r : Fin d, (u₁ 0 r * v 3 r + u₁ 1 r * v 2 r - u₁ 2 r * v 1 r - u₁ 3 r * v 0 r)) +
      (∑ r : Fin d, (u₂ 0 r * v 3 r + u₂ 1 r * v 2 r - u₂ 2 r * v 1 r - u₂ 3 r * v 0 r))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [Pi.add_apply]; ring
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    change (∑ r : Fin d, ((c • u) 0 r * v 3 r + (c • u) 1 r * v 2 r -
        (c • u) 2 r * v 1 r - (c • u) 3 r * v 0 r)) =
      c * ∑ r : Fin d, (u 0 r * v 3 r + u 1 r * v 2 r - u 2 r * v 1 r - u 3 r * v 0 r)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Alternating self-annihilation $\langle u, u \rangle = 0$ of the symplectic pairing on $H^3$. -/
@[simp]
theorem hodgeFil_pairing_self (R : Type*) [CommRing R] (d : ℕ) (u : hodgeFilSpace R d) :
    hodgeFilPairing R d u u = 0 := by
  dsimp [hodgeFilPairing]
  exact Finset.sum_eq_zero fun r _ ↦ by ring

/-- Alternatingness, skew-symmetry, basis evaluation, and nondegeneracy of `hodgeFilPairing` over
any commutative ring $R$. -/
theorem hodgeFil_pairing_alternating_nondeg (R : Type*) [CommRing R] (d : ℕ) :
    (∀ u : hodgeFilSpace R d, hodgeFilPairing R d u u = 0) ∧
      (∀ u v : hodgeFilSpace R d, hodgeFilPairing R d u v = -hodgeFilPairing R d v u) ∧
      (∀ (u : hodgeFilSpace R d) (r : Fin d),
        hodgeFilPairing R d u (hodgeFilBasisVec R 3 r) = u 0 r ∧
        hodgeFilPairing R d u (hodgeFilBasisVec R 2 r) = u 1 r ∧
        hodgeFilPairing R d u (hodgeFilBasisVec R 1 r) = -u 2 r ∧
        hodgeFilPairing R d u (hodgeFilBasisVec R 0 r) = -u 3 r) ∧
      (∀ u : hodgeFilSpace R d,
        (∀ v : hodgeFilSpace R d, hodgeFilPairing R d u v = 0) → u = 0) := by
  have hbasis : ∀ (u : hodgeFilSpace R d) (r : Fin d),
      hodgeFilPairing R d u (hodgeFilBasisVec R 3 r) = u 0 r ∧
      hodgeFilPairing R d u (hodgeFilBasisVec R 2 r) = u 1 r ∧
      hodgeFilPairing R d u (hodgeFilBasisVec R 1 r) = -u 2 r ∧
      hodgeFilPairing R d u (hodgeFilBasisVec R 0 r) = -u 3 r := by
    intro u r
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (dsimp [hodgeFilPairing, hodgeFilBasisVec]
       rw [Finset.sum_eq_single r]
       · simp
       · intro s _ hsr; simp [hsr]
       · intro h; exact absurd (Finset.mem_univ r) h)
  refine ⟨hodgeFil_pairing_self R d, ?_, hbasis, ?_⟩
  · intro u v
    dsimp [hodgeFilPairing]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  · intro u hu
    ext i r
    have hb := hbasis u r
    fin_cases i
    · change u 0 r = 0; rw [← hb.1, hu]
    · change u 1 r = 0; rw [← hb.2.1, hu]
    · change u 2 r = 0; exact neg_eq_zero.mp (by rw [← hb.2.2.1, hu])
    · change u 3 r = 0; exact neg_eq_zero.mp (by rw [← hb.2.2.2, hu])

/-- Exact symplectic orthogonality $(F^{w + 1 - p})^\perp = F^p$ for every $p \in \mathbb{Z}$ and
every regular symmetric Hodge profile $P$ over any commutative ring $R$. -/
theorem hodgeFil_step_orth_iff (R : Type*) [CommRing R] {P : HodgeFilProfile}
    (hP : HodgeFilIsSymmRegular P) (d : ℕ) (p : ℤ) (u : hodgeFilSpace R d) :
    u ∈ hodgeFilStep R P d p ↔
      ∀ v ∈ hodgeFilStep R P d (P 3 + 1 - p), hodgeFilPairing R d u v = 0 := by
  have hsym := hodgeFil_jump_symm hP
  have hbasis := (hodgeFil_pairing_alternating_nondeg R d).2.2.1
  constructor
  · intro hu v hv
    dsimp [hodgeFilPairing]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hkill : ∀ i : Fin 4, u i r * v i.rev r = 0 := by
      intro i
      by_cases hi : hodgeFilJump P i < p
      · have hu0 := hu i hi; rw [hu0, Pi.zero_apply, zero_mul]
      · have hs := hsym i
        have hv0 := hv i.rev (by omega)
        rw [hv0, Pi.zero_apply, mul_zero]
    have h0 := hkill 0; have h1 := hkill 1; have h2 := hkill 2; have h3 := hkill 3
    dsimp [Fin.rev] at h0 h1 h2 h3
    linear_combination h0 + h1 - h2 - h3
  · intro horth i hi
    ext r
    have hmem : hodgeFilBasisVec R i.rev r ∈ hodgeFilStep R P d (P 3 + 1 - p) := by
      intro j hj
      have hs := hsym i
      have hne : j ≠ i.rev := by
        intro heq; subst heq; omega
      ext s; simp [hodgeFilBasisVec, hne]
    have hzero := horth _ hmem
    have hb := hbasis u r
    fin_cases i
    · dsimp [Fin.rev] at hzero; rw [hb.1] at hzero; exact hzero
    · dsimp [Fin.rev] at hzero; rw [hb.2.1] at hzero; exact hzero
    · dsimp [Fin.rev] at hzero; rw [hb.2.2.1] at hzero; exact neg_eq_zero.mp hzero
    · dsimp [Fin.rev] at hzero; rw [hb.2.2.2] at hzero; exact neg_eq_zero.mp hzero

/-- Forward Poincaré--Serre duality homomorphism $F^p \to (H^3 / F^{w + 1 - p})^*$ induced by
the symplectic pairing. -/
@[expose]
def hodgeFilPoincareToDual (R : Type*) [CommRing R] {P : HodgeFilProfile}
    (hP : HodgeFilIsSymmRegular P) (d : ℕ) (p : ℤ) :
    hodgeFilStep R P d p →ₗ[R]
      Module.Dual R (hodgeFilSpace R d ⧸ hodgeFilStep R P d (P 3 + 1 - p)) where
  toFun u :=
    (hodgeFilStep R P d (P 3 + 1 - p)).liftQ (hodgeFilPairing R d u.val) fun v hv ↦
      LinearMap.mem_ker.mpr ((hodgeFil_step_orth_iff R hP d p u.val).mp u.property v hv)
  map_add' u₁ u₂ := by
    ext ⟨v⟩; simp [Submodule.liftQ_apply]
  map_smul' c u := by
    ext ⟨v⟩; simp [Submodule.liftQ_apply]

/-- Explicit inverse Poincaré--Serre duality homomorphism $(H^3 / F^{w + 1 - p})^* \to F^p$
constructed by evaluating linear functionals on the dual symplectic basis. -/
@[expose]
def hodgeFilPoincareFromDual (R : Type*) [CommRing R] {P : HodgeFilProfile}
    (hP : HodgeFilIsSymmRegular P) (d : ℕ) (p : ℤ) :
    Module.Dual R (hodgeFilSpace R d ⧸ hodgeFilStep R P d (P 3 + 1 - p)) →ₗ[R]
      hodgeFilStep R P d p where
  toFun φ :=
    ⟨fun i r ↦
      match i with
      | 0 => φ ((hodgeFilStep R P d (P 3 + 1 - p)).mkQ (hodgeFilBasisVec R 3 r))
      | 1 => φ ((hodgeFilStep R P d (P 3 + 1 - p)).mkQ (hodgeFilBasisVec R 2 r))
      | 2 => -φ ((hodgeFilStep R P d (P 3 + 1 - p)).mkQ (hodgeFilBasisVec R 1 r))
      | 3 => -φ ((hodgeFilStep R P d (P 3 + 1 - p)).mkQ (hodgeFilBasisVec R 0 r)),
     by
      have hsym := hodgeFil_jump_symm hP
      intro i hi
      have hmem : ∀ r : Fin d,
          hodgeFilBasisVec R i.rev r ∈ hodgeFilStep R P d (P 3 + 1 - p) := by
        intro r j hj
        have hs := hsym i
        have hne : j ≠ i.rev := by intro heq; subst heq; omega
        ext s; simp [hodgeFilBasisVec, hne]
      ext r
      have hmk : (hodgeFilStep R P d (P 3 + 1 - p)).mkQ (hodgeFilBasisVec R i.rev r) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (hmem r)
      fin_cases i <;>
        (dsimp [Fin.rev] at hmk; simp [hmk])⟩
  map_add' φ₁ φ₂ := by
    ext i r
    fin_cases i
    · rfl
    · rfl
    · change -(φ₁ _ + φ₂ _) = -φ₁ _ + -φ₂ _; ring
    · change -(φ₁ _ + φ₂ _) = -φ₁ _ + -φ₂ _; ring
  map_smul' c φ := by
    ext i r; fin_cases i <;> simp

/-- Constructive symplectic Poincaré--Serre duality isomorphism
$F^p \xrightarrow{\sim} (H^3 / F^{w + 1 - p})^*$ over any commutative ring $R$. -/
@[expose]
def hodgeFilPoincareEquiv (R : Type*) [CommRing R] {P : HodgeFilProfile}
    (hP : HodgeFilIsSymmRegular P) (d : ℕ) (p : ℤ) :
    hodgeFilStep R P d p ≃ₗ[R]
      Module.Dual R (hodgeFilSpace R d ⧸ hodgeFilStep R P d (P 3 + 1 - p)) where
  toLinearMap := hodgeFilPoincareToDual R hP d p
  invFun := hodgeFilPoincareFromDual R hP d p
  left_inv u := by
    ext i r
    have hb := (hodgeFil_pairing_alternating_nondeg R d).2.2.1 u.val r
    change (match i with
      | 0 => hodgeFilPairing R d u.val (hodgeFilBasisVec R 3 r)
      | 1 => hodgeFilPairing R d u.val (hodgeFilBasisVec R 2 r)
      | 2 => -hodgeFilPairing R d u.val (hodgeFilBasisVec R 1 r)
      | 3 => -hodgeFilPairing R d u.val (hodgeFilBasisVec R 0 r)) = u.val i r
    fin_cases i
    · exact hb.1
    · exact hb.2.1
    · dsimp only; rw [hb.2.2.1, neg_neg]; rfl
    · dsimp only; rw [hb.2.2.2, neg_neg]; rfl
  right_inv φ := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on _ q fun v ↦ ?_
    have hv_decomp : v = ∑ r : Fin d,
        (v 0 r • hodgeFilBasisVec R 0 r + v 1 r • hodgeFilBasisVec R 1 r +
          v 2 r • hodgeFilBasisVec R 2 r + v 3 r • hodgeFilBasisVec R 3 r) := by
      ext i s
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hodgeFilBasisVec]
      rw [Finset.sum_eq_single s]
      · fin_cases i <;> simp
      · intro r _ hrs; simp [hrs.symm]
      · intro h; exact absurd (Finset.mem_univ s) h
    change hodgeFilPairing R d (hodgeFilPoincareFromDual R hP d p φ).val v =
      φ ((hodgeFilStep R P d (P 3 + 1 - p)).mkQ v)
    conv_rhs => rw [hv_decomp, map_sum, map_sum]
    dsimp only [hodgeFilPairing, hodgeFilPoincareFromDual, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [map_add, map_smul, smul_eq_mul]
    ring

/-- Symplectic Poincaré--Serre duality theorem: for every field $K$, regular symmetric profile $P$
of weight $w = P(3)$, and $p \in \mathbb{Z}$, $F^p \simeq (H^3 / F^{w + 1 - p})^*$, complementary
filtration dimensions sum to $4d$, and at weight $2m + 3$ ($P = \mathrm{hodgeFilSpinorProfile}\,m$)
the pairing pairs $F^p$ with $H^3 / F^{2m + 4 - p}$ of exact weight $2m + 3$. -/
theorem hodgeFil_poincare_serre_duality (K : Type*) [Field K] {P : HodgeFilProfile}
    (hP : HodgeFilIsSymmRegular P) (d : ℕ) (p : ℤ) :
    Module.finrank K (hodgeFilStep K P d p) +
        Module.finrank K (hodgeFilStep K P d (P 3 + 1 - p)) = 4 * d ∧
      Module.finrank K (hodgeFilStep K P d p) =
        Module.finrank K (hodgeFilSpace K d ⧸ hodgeFilStep K P d (P 3 + 1 - p)) ∧
      (∀ m : ℕ, hodgeFilSpinorProfile m 3 + 1 - p = 2 * (m : ℤ) + 4 - p) ∧
      (∀ m : ℕ, hodgeFilRegProfile m 3 + 1 - p = 2 * (m : ℤ) + 3 - p) := by
  have heq := (hodgeFilPoincareEquiv K hP d p).finrank_eq
  rw [Subspace.dual_finrank_eq] at heq
  have hq := Submodule.finrank_quotient_add_finrank (hodgeFilStep K P d (P 3 + 1 - p))
  have htot : Module.finrank K (hodgeFilSpace K d) = 4 * d := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨by omega, heq, ?_, ?_⟩
  · intro m
    have hs : hodgeFilSpinorProfile m = ![0, 1, 2 * (m : ℤ) + 2, 2 * (m : ℤ) + 3] :=
      (hodgeFil_regular_profiles_spec m).2.1
    rw [hs]; dsimp; ring
  · intro m
    have hr : hodgeFilRegProfile m = ![0, 1, 2 * (m : ℤ) + 1, 2 * (m : ℤ) + 2] :=
      (hodgeFil_regular_profiles_spec m).2.2.2.2.2.2.2.1
    rw [hr]; dsimp; ring

end PoincareSerreDuality

/-! ### 3. Mazur Integral Minor Divisibility and Hodge vs Newton Polygons -/

section MazurInequality

/-- Integral Frobenius matrix $A = U \cdot \mathrm{diag}(\ell^{h_0}, \ell^{h_1}, \ell^{h_2},
\ell^{h_3}) \in M_4(\mathbb{Z})$ attached to a Hodge profile $P$, prime $\ell$, and unit change
of basis $U \in M_4(\mathbb{Z})$. -/
@[expose]
def hodgeFilFrobMat (P : HodgeFilProfile) (ℓ : ℕ) (U : Matrix (Fin 4) (Fin 4) ℤ) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  U * Matrix.diagonal (fun i : Fin 4 ↦ (ℓ : ℤ) ^ (hodgeFilJump P i).toNat)

/-- First elementary symmetric invariant $e_1(A) = \mathrm{Tr}(A)$ of $A \in M_4(R)$. -/
@[expose]
def hodgeFilCharE1 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  A 0 0 + A 1 1 + A 2 2 + A 3 3

/-- Second elementary symmetric invariant $e_2(A)$ (sum of the six $2 \times 2$ principal minors)
of $A \in M_4(R)$. -/
@[expose]
def hodgeFilCharE2 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
  (A 0 0 * A 3 3 - A 0 3 * A 3 0) + (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
  (A 1 1 * A 3 3 - A 1 3 * A 3 1) + (A 2 2 * A 3 3 - A 2 3 * A 3 2)

/-- Third elementary symmetric invariant $e_3(A)$ (sum of the four $3 \times 3$ principal minors)
of $A \in M_4(R)$. -/
@[expose]
def hodgeFilCharE3 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  (A.submatrix Fin.succ Fin.succ).det +
  (A.submatrix (Fin.succAbove 1) (Fin.succAbove 1)).det +
  (A.submatrix (Fin.succAbove 2) (Fin.succAbove 2)).det +
  (A.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).det

/-- Fourth elementary symmetric invariant $e_4(A) = \det(A)$ of $A \in M_4(R)$. -/
@[expose]
def hodgeFilCharE4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  A.det

private lemma hodgeFil_frobMat_apply (P : HodgeFilProfile) (ℓ : ℕ)
    (U : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) :
    hodgeFilFrobMat P ℓ U i j = U i j * (ℓ : ℤ) ^ (hodgeFilJump P j).toNat := by
  simp [hodgeFilFrobMat, Matrix.mul_diagonal]

/-- Mazur's integral minor divisibility theorem: for any regular symmetric Hodge profile $P$,
any integer $\ell$, and any $U \in M_4(\mathbb{Z})$, the characteristic-polynomial invariants
$e_k(A)$ of $A = U \cdot \mathrm{diag}(\ell^{h_0}, \ell^{h_1}, \ell^{h_2}, \ell^{h_3})$ satisfy
$\ell^{P_H(k)} \mid e_k(A)$ for $k = 1, 2, 3, 4$, with exact determinant identity
$\det(A) = \det(U) \cdot \ell^{2w}$. -/
theorem hodgeFil_mazur_minor_divisibility {P : HodgeFilProfile} (hP : HodgeFilIsSymmRegular P)
    (ℓ : ℕ) (U : Matrix (Fin 4) (Fin 4) ℤ) :
    let A := hodgeFilFrobMat P ℓ U
    let e0 := (hodgeFilJump P 0).toNat
    let e1 := (hodgeFilJump P 1).toNat
    let e2 := (hodgeFilJump P 2).toNat
    (ℓ : ℤ) ^ e0 ∣ hodgeFilCharE1 A ∧
      (ℓ : ℤ) ^ (e0 + e1) ∣ hodgeFilCharE2 A ∧
      (ℓ : ℤ) ^ (e0 + e1 + e2) ∣ hodgeFilCharE3 A ∧
      hodgeFilCharE4 A = U.det * (ℓ : ℤ) ^ (2 * (P 3).toNat) := by
  obtain ⟨h0, _, h12, h23, hsym⟩ := hP
  have he0 : (hodgeFilJump P 0).toNat = 0 := by simp [hodgeFilJump, h0]
  have hsum4 : (hodgeFilJump P 0).toNat + (hodgeFilJump P 1).toNat +
      (hodgeFilJump P 2).toNat + (hodgeFilJump P 3).toNat = 2 * (P 3).toNat := by
    dsimp [hodgeFilJump]; omega
  have hpow_dvd : ∀ {a b : ℕ}, a ≤ b → ((ℓ : ℤ) ^ a) ∣ ((ℓ : ℤ) ^ b) :=
    fun hab ↦ pow_dvd_pow (ℓ : ℤ) hab
  have hminor2 : ∀ i j : Fin 4, i < j →
      ((ℓ : ℤ) ^ ((hodgeFilJump P 0).toNat + (hodgeFilJump P 1).toNat)) ∣
        (hodgeFilFrobMat P ℓ U i i * hodgeFilFrobMat P ℓ U j j -
          hodgeFilFrobMat P ℓ U i j * hodgeFilFrobMat P ℓ U j i) := by
    intro i j hij
    rw [hodgeFil_frobMat_apply, hodgeFil_frobMat_apply, hodgeFil_frobMat_apply,
      hodgeFil_frobMat_apply]
    have hfac : U i i * (ℓ : ℤ) ^ (hodgeFilJump P i).toNat *
        (U j j * (ℓ : ℤ) ^ (hodgeFilJump P j).toNat) -
        U i j * (ℓ : ℤ) ^ (hodgeFilJump P j).toNat *
        (U j i * (ℓ : ℤ) ^ (hodgeFilJump P i).toNat) =
        (U i i * U j j - U i j * U j i) *
          (ℓ : ℤ) ^ ((hodgeFilJump P i).toNat + (hodgeFilJump P j).toNat) := by
      rw [pow_add]; ring
    rw [hfac]
    apply dvd_mul_of_dvd_right
    apply hpow_dvd
    fin_cases i <;> fin_cases j <;> (dsimp [hodgeFilJump]; omega)
  have hminor3 : ∀ k : Fin 4,
      ((ℓ : ℤ) ^ ((hodgeFilJump P 0).toNat + (hodgeFilJump P 1).toNat +
          (hodgeFilJump P 2).toNat)) ∣
        ((hodgeFilFrobMat P ℓ U).submatrix (Fin.succAbove k) (Fin.succAbove k)).det := by
    intro k
    have hsub : (hodgeFilFrobMat P ℓ U).submatrix (Fin.succAbove k) (Fin.succAbove k) =
        U.submatrix (Fin.succAbove k) (Fin.succAbove k) *
          Matrix.diagonal (fun i : Fin 3 ↦
            (ℓ : ℤ) ^ (hodgeFilJump P (Fin.succAbove k i)).toNat) := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.mul_diagonal, hodgeFil_frobMat_apply]
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three, ← pow_add, ← pow_add]
    apply dvd_mul_of_dvd_right
    apply hpow_dvd
    fin_cases k <;> (dsimp [Fin.succAbove, hodgeFilJump]; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he0, pow_zero]; exact one_dvd _
  · dsimp only [hodgeFilCharE2]
    exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
      (hminor2 0 1 (by decide)) (hminor2 0 2 (by decide)))
      (hminor2 0 3 (by decide))) (hminor2 1 2 (by decide)))
      (hminor2 1 3 (by decide))) (hminor2 2 3 (by decide))
  · dsimp only [hodgeFilCharE3]
    have h0' := hminor3 0
    have hsucc : (Fin.succAbove (0 : Fin 4)) = Fin.succ := by
      ext i; fin_cases i <;> rfl
    rw [hsucc] at h0'
    exact dvd_add (dvd_add (dvd_add h0' (hminor3 1)) (hminor3 2)) (hminor3 3)
  · dsimp only [hodgeFilCharE4, hodgeFilFrobMat]
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four, ← pow_add, ← pow_add, ← pow_add,
      hsum4]

/-- Hodge polygon vertex heights $P_H(k) = \sum_{i < k} h_i$ ($k \in \mathrm{Fin}\,5$). -/
@[expose]
def hodgeFilHodgePoly (P : HodgeFilProfile) : Fin 5 → ℚ
  | 0 => 0
  | 1 => (P 0 : ℚ)
  | 2 => (P 0 : ℚ) + (P 1 : ℚ)
  | 3 => (P 0 : ℚ) + (P 1 : ℚ) + (P 2 : ℚ)
  | 4 => (P 0 : ℚ) + (P 1 : ℚ) + (P 2 : ℚ) + (P 3 : ℚ)

/-- Newton polygon vertex heights $P_N(k) = \sum_{i < k} \nu_i$ ($k \in \mathrm{Fin}\,5$) for a
four-tuple of rational Newton slopes $\nu_0 \le \nu_1 \le \nu_2 \le \nu_3$. -/
@[expose]
def hodgeFilNewtonPoly (ν : Fin 4 → ℚ) : Fin 5 → ℚ
  | 0 => 0
  | 1 => ν 0
  | 2 => ν 0 + ν 1
  | 3 => ν 0 + ν 1 + ν 2
  | 4 => ν 0 + ν 1 + ν 2 + ν 3

/-- Initial vertex normalization $P_H(0) = 0$ of the Hodge polygon. -/
@[simp]
theorem hodgeFil_hodgePoly_zero (P : HodgeFilProfile) : hodgeFilHodgePoly P 0 = 0 :=
  rfl

/-- Initial vertex normalization $P_N(0) = 0$ of the Newton polygon. -/
@[simp]
theorem hodgeFil_newtonPoly_zero (ν : Fin 4 → ℚ) : hodgeFilNewtonPoly ν 0 = 0 :=
  rfl

/-- Symplectic Mazur-admissible Newton slope condition for profile $P$: non-decreasing rational
slopes $\nu_0 \le \nu_1 \le \nu_2 \le \nu_3$ with symplectic symmetry $\nu_i + \nu_{3 - i} = w$,
nonnegativity $\nu_0 \ge 0$, and second-exterior bound $\nu_0 + \nu_1 \ge h_1$. -/
@[expose]
def HodgeFilIsMazurNewton (P : HodgeFilProfile) (ν : Fin 4 → ℚ) : Prop :=
  Monotone ν ∧ (∀ i : Fin 4, ν i + ν i.rev = (P 3 : ℚ)) ∧
    0 ≤ ν 0 ∧ (P 1 : ℚ) ≤ ν 0 + ν 1

/-- Basic supersingular constant slope tuple $(w/2, w/2, w/2, w/2)$ of weight $w = P(3)$. -/
@[expose]
def hodgeFilSupersingSlopes (P : HodgeFilProfile) : Fin 4 → ℚ :=
  fun _ ↦ (P 3 : ℚ) / 2

/-- Mazur Hodge-polygon vs Newton-polygon theorem: for every regular symmetric Hodge profile $P$
and every symplectic Mazur-admissible slope tuple $\nu$,
1. $P_H(k) \le P_N(k)$ for all $k \in \mathrm{Fin}\,5$;
2. Endpoint coincidence $P_N(4) = P_H(4) = 2w$;
3. Ordinarity characterization: $P_N = P_H$ iff $\nu_i = h_i$ for all $i \in \mathrm{Fin}\,4$. -/
theorem hodgeFil_mazur_newton_above_hodge {P : HodgeFilProfile} (hP : HodgeFilIsSymmRegular P)
    {ν : Fin 4 → ℚ} (hν : HodgeFilIsMazurNewton P ν) :
    (∀ k : Fin 5, hodgeFilHodgePoly P k ≤ hodgeFilNewtonPoly ν k) ∧
      hodgeFilNewtonPoly ν 4 = hodgeFilHodgePoly P 4 ∧
      hodgeFilHodgePoly P 4 = 2 * (P 3 : ℚ) ∧
      ((∀ k : Fin 5, hodgeFilNewtonPoly ν k = hodgeFilHodgePoly P k) ↔
        ∀ i : Fin 4, ν i = (hodgeFilJump P i : ℚ)) := by
  obtain ⟨h0, _, _, _, hsym⟩ := hP
  obtain ⟨_, hνsym, hν0, hν01⟩ := hν
  have h03 : ν 0 + ν 3 = (P 3 : ℚ) := hνsym 0
  have h12 : ν 1 + ν 2 = (P 3 : ℚ) := hνsym 1
  have hsymQ : (P 1 : ℚ) + (P 2 : ℚ) = (P 3 : ℚ) := by exact_mod_cast hsym
  have h0Q : (P 0 : ℚ) = 0 := by exact_mod_cast h0
  have hend : hodgeFilHodgePoly P 4 = 2 * (P 3 : ℚ) := by
    dsimp [hodgeFilHodgePoly]; linarith
  have hN4 : hodgeFilNewtonPoly ν 4 = hodgeFilHodgePoly P 4 := by
    dsimp [hodgeFilNewtonPoly, hodgeFilHodgePoly]; linarith
  refine ⟨?_, hN4, hend, ?_⟩
  · intro k
    fin_cases k
    · exact le_rfl
    · dsimp [hodgeFilHodgePoly, hodgeFilNewtonPoly]; linarith
    · dsimp [hodgeFilHodgePoly, hodgeFilNewtonPoly]; linarith
    · dsimp [hodgeFilHodgePoly, hodgeFilNewtonPoly]; linarith
    · exact le_of_eq hN4.symm
  · constructor
    · intro heq i
      have hk1 := heq 1; have hk2 := heq 2; have hk3 := heq 3; have hk4 := heq 4
      dsimp [hodgeFilNewtonPoly, hodgeFilHodgePoly] at hk1 hk2 hk3 hk4
      fin_cases i <;> dsimp [hodgeFilJump] <;> linarith
    · intro hslope k
      have hs0 := hslope 0; have hs1 := hslope 1; have hs2 := hslope 2; have hs3 := hslope 3
      dsimp [hodgeFilJump] at hs0 hs1 hs2 hs3
      fin_cases k <;> dsimp [hodgeFilNewtonPoly, hodgeFilHodgePoly] <;> linarith

/-- The basic supersingular slope tuple $(w/2, w/2, w/2, w/2)$ is symplectic Mazur-admissible
and lies strictly above the Hodge polygon at every interior vertex $k \in \{1, 2, 3\}$. -/
theorem hodgeFil_supersing_strict_above_hodge {P : HodgeFilProfile}
    (hP : HodgeFilIsSymmRegular P) :
    HodgeFilIsMazurNewton P (hodgeFilSupersingSlopes P) ∧
      hodgeFilHodgePoly P 1 < hodgeFilNewtonPoly (hodgeFilSupersingSlopes P) 1 ∧
      hodgeFilHodgePoly P 2 < hodgeFilNewtonPoly (hodgeFilSupersingSlopes P) 2 ∧
      hodgeFilHodgePoly P 3 < hodgeFilNewtonPoly (hodgeFilSupersingSlopes P) 3 ∧
      hodgeFilNewtonPoly (hodgeFilSupersingSlopes P) 4 = hodgeFilHodgePoly P 4 := by
  obtain ⟨h0, h01, h12, h23, hsym⟩ := hP
  have h0Q : (P 0 : ℚ) = 0 := by exact_mod_cast h0
  have h01Q : (P 0 : ℚ) < (P 1 : ℚ) := by exact_mod_cast h01
  have h12Q : (P 1 : ℚ) < (P 2 : ℚ) := by exact_mod_cast h12
  have h23Q : (P 2 : ℚ) < (P 3 : ℚ) := by exact_mod_cast h23
  have hsymQ : (P 1 : ℚ) + (P 2 : ℚ) = (P 3 : ℚ) := by exact_mod_cast hsym
  refine ⟨⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by dsimp [hodgeFilSupersingSlopes]; ring,
      by dsimp [hodgeFilSupersingSlopes]; linarith,
      by dsimp [hodgeFilSupersingSlopes]; linarith⟩, ?_, ?_, ?_, ?_⟩ <;>
    dsimp [hodgeFilHodgePoly, hodgeFilNewtonPoly, hodgeFilSupersingSlopes] <;>
    linarith

end MazurInequality

/-! ### 4. Crystalline Fontaine--Laffaille Structure and Prime Bound $\ell > 2m + 3$ -/

section FontaineLaffaille

/-- Divided Frobenius map $\varphi_p : \mathbb{Z}^4 \to \mathbb{Z}^4$ acting on the integral
Hodge lattice by $\varphi_p(v) = U \cdot (\sum_{h_i \ge p} \ell^{h_i - p} v_i e_i)$. -/
@[expose]
def hodgeFilDivFrob (P : HodgeFilProfile) (ℓ : ℕ) (U : Matrix (Fin 4) (Fin 4) ℤ)
    (p : ℤ) (v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  U *ᵥ fun i ↦ if p ≤ hodgeFilJump P i then (ℓ : ℤ) ^ (hodgeFilJump P i - p).toNat * v i else 0

/-- Fontaine--Laffaille crystalline width admissibility predicate $\ell > w$ for a prime $\ell$
and motivic weight $w$. -/
@[expose]
def HodgeFilIsFLAdmissible (w ℓ : ℕ) : Prop :=
  Nat.Prime ℓ ∧ w < ℓ

/-- Strict Fontaine--Laffaille range predicate $w \le \ell - 2$ (equivalently $w + 2 \le \ell$)
guaranteeing exactness of the Fontaine--Laffaille functor for weight $w$. -/
@[expose]
def HodgeFilIsStrictFL (w ℓ : ℕ) : Prop :=
  Nat.Prime ℓ ∧ w + 2 ≤ ℓ

/-- Divided-Frobenius compatibility, degree-$0$ Frobenius recovery, and strong divisibility
$\sum_{q = 0}^{3} \mathrm{im}(\varphi_{h_q}\big|_{F^{h_q}}) = \mathbb{Z}^4$ for any regular
symmetric profile $P$ and unimodular matrix $U \in \mathrm{GL}_4(\mathbb{Z})$. -/
theorem hodgeFil_divFrob_stronglyDivisible {P : HodgeFilProfile} (hP : HodgeFilIsSymmRegular P)
    (ℓ : ℕ) (U V : Matrix (Fin 4) (Fin 4) ℤ) (hUV : U * V = 1) :
    (∀ (p : ℤ) (v : Fin 4 → ℤ), (∀ i : Fin 4, hodgeFilJump P i < p + 1 → v i = 0) →
      hodgeFilDivFrob P ℓ U p v = (ℓ : ℤ) • hodgeFilDivFrob P ℓ U (p + 1) v) ∧
      (∀ v : Fin 4 → ℤ, hodgeFilDivFrob P ℓ U 0 v = hodgeFilFrobMat P ℓ U *ᵥ v) ∧
      (∀ y : Fin 4 → ℤ, ∃ w : Fin 4 → (Fin 4 → ℤ),
        (∀ q i : Fin 4, hodgeFilJump P i < hodgeFilJump P q → w q i = 0) ∧
        (∑ q : Fin 4, hodgeFilDivFrob P ℓ U (hodgeFilJump P q) (w q)) = y) := by
  have hmono := hodgeFil_jump_strictMono hP
  refine ⟨?_, ?_, ?_⟩
  · intro p v hv
    dsimp only [hodgeFilDivFrob]
    rw [← Matrix.mulVec_smul]
    congr 1
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hp1 : p + 1 ≤ hodgeFilJump P i
    · have hp : p ≤ hodgeFilJump P i := by omega
      simp only [hp, hp1, ↓reduceIte]
      have hpow : (hodgeFilJump P i - p).toNat = (hodgeFilJump P i - (p + 1)).toNat + 1 := by
        omega
      rw [hpow, pow_succ]; ring
    · have hv0 : v i = 0 := hv i (by omega)
      simp [hp1, hv0]
  · intro v
    dsimp only [hodgeFilDivFrob, hodgeFilFrobMat]
    rw [← Matrix.mulVec_mulVec]
    congr 1
    ext i
    have h0le : 0 ≤ hodgeFilJump P i := by
      have hge := hmono.monotone (Fin.zero_le i)
      have h0eq : hodgeFilJump P 0 = 0 := hP.1
      rw [h0eq] at hge
      exact hge
    simp [h0le, Matrix.mulVec_diagonal]
  · intro y
    refine ⟨fun q ↦ Pi.single q ((V *ᵥ y) q), ?_, ?_⟩
    · intro q i hi
      have hne : i ≠ q := by intro heq; subst heq; exact lt_irrefl _ hi
      simp [hne]
    · have hterm : ∀ q : Fin 4,
          hodgeFilDivFrob P ℓ U (hodgeFilJump P q) (Pi.single q ((V *ᵥ y) q)) =
            U *ᵥ Pi.single q ((V *ᵥ y) q) := by
        intro q
        dsimp only [hodgeFilDivFrob]
        congr 1
        ext i
        by_cases hiq : i = q
        · subst hiq; simp
        · simp [hiq]
      simp only [hterm]
      rw [← Matrix.mulVec_sum]
      have hsum : (∑ q : Fin 4, Pi.single q ((V *ᵥ y) q)) = V *ᵥ y := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum, Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]

/-- Exact equivalence between the strict Fontaine--Laffaille criterion for $\mathcal{V}_{2m - 1, 0}$
($2m + 2 \le \ell - 2$) and the weight-$(2m + 3)$ crystalline admissibility bound $\ell > 2m + 3$,
together with pairwise distinctness of all four Hodge--Tate weights modulo $\ell$. -/
theorem hodgeFil_fl_bound_equiv_and_distinct_mod_ell :
    (∀ m ℓ : ℕ, HodgeFilIsStrictFL (2 * m + 2) ℓ ↔ HodgeFilIsFLAdmissible (2 * m + 3) ℓ) ∧
      (∀ {P : HodgeFilProfile}, HodgeFilIsSymmRegular P → ∀ ℓ : ℕ,
        HodgeFilIsFLAdmissible (P 3).toNat ℓ →
        Function.Injective (fun i : Fin 4 ↦ ((hodgeFilJump P i : ℤ) : ZMod ℓ))) := by
  refine ⟨?_, ?_⟩
  · intro m ℓ
    constructor <;> rintro ⟨hp, h⟩ <;> exact ⟨hp, by omega⟩
  · intro P hP ℓ ⟨hprime, hlt⟩ i j hij
    have hmono := hodgeFil_jump_strictMono hP
    have h0eq : hodgeFilJump P 0 = 0 := hP.1
    have h3eq : hodgeFilJump P 3 = P 3 := rfl
    have hbd : ∀ k : Fin 4, 0 ≤ hodgeFilJump P k ∧ hodgeFilJump P k ≤ P 3 := by
      intro k
      have hge := hmono.monotone (Fin.zero_le k)
      have hle := hmono.monotone (show k ≤ 3 by fin_cases k <;> decide)
      rw [h0eq] at hge
      rw [h3eq] at hle
      exact ⟨hge, hle⟩
    by_contra hne
    dsimp only at hij
    have hsub0 : (((hodgeFilJump P i - hodgeFilJump P j : ℤ) : ZMod ℓ)) = 0 := by
      rw [Int.cast_sub, hij, sub_self]
    have hdvd : (ℓ : ℤ) ∣ (hodgeFilJump P i - hodgeFilJump P j) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hsub0
    have hdiff_ne : hodgeFilJump P i - hodgeFilJump P j ≠ 0 := by
      intro h0eq'
      have : hodgeFilJump P i = hodgeFilJump P j := sub_eq_zero.mp h0eq'
      exact hne (hmono.injective this)
    rcases hdvd with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro hq0; rw [hq0, mul_zero] at hq; exact hdiff_ne hq
    have hbi := hbd i; have hbj := hbd j
    have hℓ_gt : P 3 < (ℓ : ℤ) := by omega
    have hq_cases : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq_cases with hqm | hqp
    · have : (ℓ : ℤ) * q ≤ -(ℓ : ℤ) := by nlinarith [hprime.pos]
      omega
    · have : (ℓ : ℤ) ≤ (ℓ : ℤ) * q := by nlinarith [hprime.pos]
      omega

end FontaineLaffaille

/-! ### 5. Ground Realizations ($m = 2, \ell = 11$) and Sharpness ($\ell = 7$ Failure) -/

section GroundAndSharpness

/-- Zero-hypothesis ground realizations at $m = 2$ and $\ell = 11$: weight $2m + 3 = 7$, graded
Hodge bidegrees $(7, 0), (6, 1), (1, 6), (0, 7)$, Poincaré--Serre weight $7$ pairing $F^p$ with
$H^3 / F^{8 - p}$, Fontaine--Laffaille admissibility $11 > 7$ (and strict FL $6 + 2 \le 11$ for
$\mathcal{V}_{3, 0}$), four pairwise distinct mod-$11$ Hodge--Tate weights, and strict
supersingular Mazur elevation above the Hodge polygon $(0, 0, 1, 7, 14)$. -/
theorem hodgeFil_ground_realizations_m2_ell11 :
    HodgeFilIsSymmRegular (hodgeFilSpinorProfile 2) ∧
      hodgeFilJump (hodgeFilSpinorProfile 2) = ![0, 1, 6, 7] ∧
      hodgeFilBidegree (hodgeFilSpinorProfile 2) 0 = (7, 0) ∧
      hodgeFilBidegree (hodgeFilSpinorProfile 2) 1 = (6, 1) ∧
      hodgeFilBidegree (hodgeFilSpinorProfile 2) 2 = (1, 6) ∧
      hodgeFilBidegree (hodgeFilSpinorProfile 2) 3 = (0, 7) ∧
      HodgeFilIsFLAdmissible 7 11 ∧
      HodgeFilIsStrictFL 6 11 ∧
      Function.Injective (fun i : Fin 4 ↦
        ((hodgeFilJump (hodgeFilSpinorProfile 2) i : ℤ) : ZMod 11)) ∧
      hodgeFilHodgePoly (hodgeFilSpinorProfile 2) 4 = 14 ∧
      hodgeFilHodgePoly (hodgeFilSpinorProfile 2) 2 <
        hodgeFilNewtonPoly (hodgeFilSupersingSlopes (hodgeFilSpinorProfile 2)) 2 := by
  have hreg := hodgeFil_regular_profiles_spec 2
  have hs2 : hodgeFilSpinorProfile 2 = ![0, 1, 6, 7] := by
    have h := hreg.2.1; simpa [hodgeFilJump] using h
  have h11 : Nat.Prime 11 := by norm_num
  have hfl : HodgeFilIsFLAdmissible 7 11 := ⟨h11, by omega⟩
  have hinj : Function.Injective (fun i : Fin 4 ↦
      ((hodgeFilJump (hodgeFilSpinorProfile 2) i : ℤ) : ZMod 11)) := by
    have hfl' : HodgeFilIsFLAdmissible (hodgeFilSpinorProfile 2 3).toNat 11 := by
      rw [hs2]; exact hfl
    exact hodgeFil_fl_bound_equiv_and_distinct_mod_ell.2 hreg.1 11 hfl'
  have hss := hodgeFil_supersing_strict_above_hodge hreg.1
  refine ⟨hreg.1, hs2, ?_, ?_, ?_, ?_, hfl, ⟨h11, by omega⟩, hinj, ?_, hss.2.2.1⟩
  · simpa using hreg.2.2.1
  · simpa using hreg.2.2.2.1
  · simpa using hreg.2.2.2.2.1
  · simpa using hreg.2.2.2.2.2.1
  · rw [hs2]; dsimp [hodgeFilHodgePoly]; norm_num

/-- Sharpness suite for Fontaine--Laffaille admissibility and Mazur's inequality at $m = 2$:
1. $\ell = 7$ fails both `HodgeFilIsFLAdmissible 7 7` and `HodgeFilIsStrictFL 6 7`, and causes
   extreme Hodge--Tate collision $(0 : \mathbb{Z}/7\mathbb{Z}) = (7 : \mathbb{Z}/7\mathbb{Z})$;
2. $\ell = 5$ fails both bounds and causes interior weight collision
   $(1 : \mathbb{Z}/5\mathbb{Z}) = (6 : \mathbb{Z}/5\mathbb{Z})$;
3. The below-Hodge slope tuple $(-1, 2, 5, 8)$ has matching endpoint $14$ yet violates Mazur's
   inequality at $k = 1$. -/
theorem hodgeFil_sharpness_ell7_and_failures :
    Nat.Prime 7 ∧
      ¬ HodgeFilIsFLAdmissible 7 7 ∧
      ¬ HodgeFilIsStrictFL 6 7 ∧
      ((hodgeFilJump (hodgeFilSpinorProfile 2) 0 : ℤ) : ZMod 7) =
        ((hodgeFilJump (hodgeFilSpinorProfile 2) 3 : ℤ) : ZMod 7) ∧
      ¬ Function.Injective (fun i : Fin 4 ↦
        ((hodgeFilJump (hodgeFilSpinorProfile 2) i : ℤ) : ZMod 7)) ∧
      ¬ HodgeFilIsFLAdmissible 7 5 ∧
      ((hodgeFilJump (hodgeFilSpinorProfile 2) 1 : ℤ) : ZMod 5) =
        ((hodgeFilJump (hodgeFilSpinorProfile 2) 2 : ℤ) : ZMod 5) ∧
      hodgeFilNewtonPoly ![(-1 : ℚ), 2, 5, 8] 4 =
        hodgeFilHodgePoly (hodgeFilSpinorProfile 2) 4 ∧
      hodgeFilNewtonPoly ![(-1 : ℚ), 2, 5, 8] 1 <
        hodgeFilHodgePoly (hodgeFilSpinorProfile 2) 1 := by
  have hs2 : hodgeFilSpinorProfile 2 = ![0, 1, 6, 7] := by
    have h := (hodgeFil_regular_profiles_spec 2).2.1; simpa [hodgeFilJump] using h
  have hcol7 : ((hodgeFilJump (hodgeFilSpinorProfile 2) 0 : ℤ) : ZMod 7) =
      ((hodgeFilJump (hodgeFilSpinorProfile 2) 3 : ℤ) : ZMod 7) := by
    rw [hodgeFilJump, hs2]; decide
  refine ⟨by norm_num, fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega, hcol7, ?_,
    fun ⟨_, h⟩ ↦ by omega, ?_, ?_, ?_⟩
  · intro hinj
    exact absurd (hinj hcol7) (by decide)
  · rw [hodgeFilJump, hs2]; decide
  · rw [hs2]; dsimp [hodgeFilNewtonPoly, hodgeFilHodgePoly]; norm_num
  · rw [hs2]; dsimp [hodgeFilNewtonPoly, hodgeFilHodgePoly]; norm_num

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
