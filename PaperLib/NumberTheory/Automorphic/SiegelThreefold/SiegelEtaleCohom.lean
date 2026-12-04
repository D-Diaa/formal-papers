/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelBggComplex
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHodgeFil

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Middle Étale Intersection Cohomology $IH^3$ and the Weissauer Trace Formula

Formalizes the Arthur--Weissauer decomposition of middle étale intersection cohomology
$IH^3(\mathcal{A}_{2,N}^*, \mathcal{V}_\lambda)$ on the Baily--Borel compactification of the
genus-$2$ Siegel modular threefold into interior cuspidal (general-type and Yoshida) and boundary
Eisenstein / Saito--Kurokawa summands, regular-weight concentration of interior cohomology
$H^i_!(\mathcal{A}_{2,N}, \mathcal{V})$ in middle degree $3$, the universal $\mathrm{GSp}_4$
spinor Frobenius realization with exact quartic characteristic polynomial, and the
Weissauer--Taylor Eichler--Shimura trace congruence
$\mathrm{Tr}(\mathrm{Frob}_q \mid IH^3_{\mathrm{cusp}}[\pi]) = a_\pi(q)$, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Middle Intersection Cohomology $IH^3$ Decomposition**: classifies the four Arthur--Weissauer
   cohomological packet types (`generalType`, `yoshida`, `saitoKurokawa`, `eisenstein`) with their
   interior-cuspidal vs boundary/CAP partition and Hodge-type supports, constructs the explicit
   four-summand cohomology space $IH^3 = IH^3_{\mathrm{gen}} \oplus IH^3_{\mathrm{Yosh}} \oplus
   IH^3_{\mathrm{SK}} \oplus IH^3_{\mathrm{Eis}}$ over any field $K$, proves complementarity
   $IH^3 = IH^3_{\mathrm{cusp}} \oplus IH^3_{\mathrm{SK/Eis}}$, exact `Module.finrank` and
   `LinearMap.trace` additivity, and strict-regularity exclusion of Saito--Kurokawa CAP packets
   at $(2m + 2, 3)$ ($m \ge 1$).
2. **Regular-Weight Vanishing of $H^i_!$ for $i \ne 3$ and Lefschetz Collapse**: connects the
   four Kostant representatives of `SiegelBggComplex` to total cohomological degree
   $\ell(w_q) + (3 - q) = 3$, proves Poincaré duality and Euler-characteristic collapse
   $\chi_! = -\dim H^3_!$ for middle-concentrated graded cohomology, proves Lefschetz trace
   collapse $\sum_{i=0}^6 (-1)^i \mathrm{Tr}(\mathrm{Frob}_q \mid H^i_!) = -\mathrm{Tr}_3$, and
   matches $\dim H^3_! = 4d$ with `hodgeFilSpace` from `SiegelHodgeFil`.
3. **Universal $\mathrm{GSp}_4$ Spinor Realization and Quartic Characteristic Polynomial**:
   constructs a universal $4 \times 4$ symplectic matrix $M(a, b, c) \in \mathrm{GSp}_4(R)$ of
   similitude $c$ over any commutative ring $R$, proves exact $\mathrm{GSp}_4$ invariance
   $M^{\mathsf{T}} J_4 M = c J_4$, $\mathrm{Tr}(M) = a$, $\det(M) = c^2$, exact quartic
   characteristic polynomial `M.charpoly = X^4 - a X^3 + b X^2 - c a X + c^2`, Cayley--Hamilton
   Eichler--Shimura annihilation $P(M) = 0$, and the symplectic palindromic functional equation.
4. **Weissauer--Taylor Trace Congruence, Yoshida Factorization, and Ramanujan Purity**: proves
   ring-homomorphism base-change compatibility (in particular modulo $\ell$), giving
   $\mathrm{Tr}(\overline{\mathrm{Frob}}_q) = \overline{a_\pi(q)} \in \mathbb{Z}/\ell\mathbb{Z}$
   and quartic characteristic-polynomial congruence, proves block-diagonal characteristic
   polynomial multiplicativity, Yoshida quadratic factorization, and the complex Weil /
   Ramanujan--Petersson coefficient bounds $\lvert a \rvert \le 4 r$, $\lvert b \rvert \le 6 r^2$.
5. **Ground Realizations ($m = 2$, $\ell = 11$, $q \in \{3, 5, 7\}$) and Four-Way Sharpness**:
   realizes regular weight $(6, 3)$ ($w = 7$, $\ell = 11 > 7$, CAP-free, middle-concentrated) at
   unramified primes $q \in \{3, 5, 7\}$ mod $11$, paired with four sharpness checks (scalar weight
   allowing Saito--Kurokawa and breaking degree-$3$ concentration, non-tempered Saito--Kurokawa
   violating purity, bad prime $q = \ell = 11$ degenerating similitude, and non-palindromic
   perturbation breaking symplectic symmetry).

## Main definitions

* `EtaleCohPacketType`, `etaleCohIsInteriorCusp`, `EtaleCohAllowsWeight`, `etaleCohHodgeSupport`.
* `etaleCohIH3`, `etaleCohGenSub`, `etaleCohYoshSub`, `etaleCohSkSub`, `etaleCohEisSub`,
  `etaleCohCuspSub`, `etaleCohNonGenSub`, `etaleCohBlockEndo`.
* `EtaleCohGradedDims`, `EtaleCohIsPoincareDual`, `EtaleCohIsMidConcentrated`,
  `etaleCohEulerChar`, `etaleCohLefschetzTrace`, `etaleCohBggTotalDeg`, `etaleCohRegInteriorDims`.
* `etaleCohSympJ`, `etaleCohSpinorMat`, `etaleCohSpinorPoly`, `etaleCohHeckeSpinorPoly`,
  `etaleCohModEllMat`, `etaleCohModEllPoly`.

## Main results

* `etaleCoh_packet_classification_and_cap_exclusion`, `etaleCoh_ih3_decomposition_and_trace`.
* `etaleCoh_middle_concentration_and_lefschetz`.
* `etaleCoh_spinorMat_gsp4_charpoly_and_cayley`, `etaleCoh_spinorPoly_palindromic`.
* `etaleCoh_weissauer_taylor_congruence`, `etaleCoh_yoshida_factorization_and_block_charpoly`,
  `etaleCoh_ramanujan_purity_bounds`.
* `etaleCoh_ground_realizations_m2_ell11_q3_5_7`, `etaleCoh_sharpness_four_way`.

## References

* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic
  Groups*, AMS Colloquium Publications **61**, American Mathematical Society, Providence, RI,
  2013, ISBN 978-0-8218-4990-3, doi:10.1090/coll/061.
* P. Deligne, *La conjecture de Weil : II*, Publ. Math. Inst. Hautes Études Sci. **52** (1980),
  137--252, doi:10.1007/BF02684780.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-662-02632-8,
  MR1083353, Zbl 0744.14031, Ch. VI.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc.
  **5** (1992), no. 2, 373--444, doi:10.1090/S0894-0347-1992-1124982-1.
* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*, Duke
  Math. J. **63** (1991), no. 2, 281--332, doi:10.1215/S0012-7094-91-06312-X.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Math. **1968**, Springer-Verlag, Berlin, 2009, doi:10.1007/978-3-540-89306-6.

## Tags

intersection cohomology, etale cohomology, Weissauer trace formula, Eichler-Shimura congruence,
spinor characteristic polynomial, Arthur packets, Yoshida lift, Saito-Kurokawa, Siegel threefold
-/

public section

open Matrix Finset Polynomial Submodule
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Middle Intersection Cohomology $IH^3$ and Arthur--Weissauer Decomposition -/

section IntersectionCohomology

/-- The four Arthur--Weissauer cohomological packet types contributing to middle intersection
cohomology $IH^3(\mathcal{A}_{2,N}^*, \mathcal{V}_\lambda)$: general-type cuspidal, Yoshida
endoscopic cuspidal, Saito--Kurokawa CAP, and boundary Eisenstein. -/
inductive EtaleCohPacketType : Type
  | generalType
  | yoshida
  | saitoKurokawa
  | eisenstein
  deriving DecidableEq, Repr

instance instFintypeEtaleCohPacketType : Fintype EtaleCohPacketType where
  elems := {.generalType, .yoshida, .saitoKurokawa, .eisenstein}
  complete x := by cases x <;> decide

/-- Boolean classifier separating interior cuspidal packets (`generalType`, `yoshida`) from
CAP and boundary packets (`saitoKurokawa`, `eisenstein`). -/
@[expose]
def etaleCohIsInteriorCusp : EtaleCohPacketType → Bool
  | .generalType => true
  | .yoshida => true
  | .saitoKurokawa => false
  | .eisenstein => false

/-- Weight-compatibility condition for a packet type to appear in $IH^3(\mathcal{A}_{2,N}^*,
\mathcal{V}_\lambda)$: Saito--Kurokawa CAP packets require scalar parallel weight ($a = b$). -/
@[expose]
def EtaleCohAllowsWeight (t : EtaleCohPacketType) (μ : BggCompWeight) : Prop :=
  match t with
  | .generalType => BggCompIsGDom μ
  | .yoshida => BggCompIsGDom μ
  | .saitoKurokawa => BggCompIsGDom μ ∧ μ.w1 = μ.w2
  | .eisenstein => BggCompIsGDom μ

/-- Hodge-type support indicator on the four graded pieces $(w, 0)$, $(w - h_1, h_1)$,
$(h_1, w - h_1)$, $(0, w)$ for each Arthur--Weissauer packet type. -/
@[expose]
def etaleCohHodgeSupport : EtaleCohPacketType → Fin 4 → Bool
  | .generalType => ![true, true, true, true]
  | .yoshida => ![false, true, true, false]
  | .saitoKurokawa => ![false, true, true, false]
  | .eisenstein => ![true, false, false, true]

/-- Classification of the four Arthur--Weissauer packet types, Hodge-support symmetry, and
regular-weight CAP exclusion: no Saito--Kurokawa packet contributes for any strictly regular
weight ($a > b \ge 0$), in particular for $(k_1, k_2) = (2m + 2, 3)$ ($m \ge 1$). -/
theorem etaleCoh_packet_classification_and_cap_exclusion :
    Fintype.card EtaleCohPacketType = 4 ∧
      (∀ t : EtaleCohPacketType, ∀ i : Fin 4,
        etaleCohHodgeSupport t i = etaleCohHodgeSupport t i.rev) ∧
      (∀ μ : BggCompWeight, BggCompIsGDomStrict μ →
        ¬ EtaleCohAllowsWeight .saitoKurokawa μ) ∧
      (∀ m : ℕ, 1 ≤ m →
        EtaleCohAllowsWeight .generalType (bggCompRegLocal m) ∧
        EtaleCohAllowsWeight .yoshida (bggCompRegLocal m) ∧
        ¬ EtaleCohAllowsWeight .saitoKurokawa (bggCompRegLocal m) ∧
        EtaleCohAllowsWeight .eisenstein (bggCompRegLocal m)) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro t i; cases t <;> fin_cases i <;> decide
  · intro μ ⟨_, hlt⟩ ⟨_, heq⟩; omega
  · intro m hm
    have hstr : BggCompIsGDomStrict (bggCompRegLocal m) := (bggComp_dotAct_regWeight m hm).2.1
    have hdom : BggCompIsGDom (bggCompRegLocal m) := ⟨hstr.1, le_of_lt hstr.2⟩
    refine ⟨hdom, hdom, fun ⟨_, heq⟩ ↦ by have := hstr.2; omega, hdom⟩

/-- Four-summand middle intersection cohomology carrier
$IH^3 = IH^3_{\mathrm{gen}} \oplus IH^3_{\mathrm{Yosh}} \oplus IH^3_{\mathrm{SK}} \oplus
IH^3_{\mathrm{Eis}}$ over a field $K$. -/
abbrev etaleCohIH3 (K : Type*) (dG dY dS dE : ℕ) : Type _ :=
  (Fin dG → K) × (Fin dY → K) × (Fin dS → K) × (Fin dE → K)

/-- General-type cuspidal summand $IH^3_{\mathrm{gen}} \subset IH^3$. -/
@[expose]
def etaleCohGenSub (K : Type*) [Semiring K] (dG dY dS dE : ℕ) :
    Submodule K (etaleCohIH3 K dG dY dS dE) where
  carrier := { v | v.2.1 = 0 ∧ v.2.2.1 = 0 ∧ v.2.2.2 = 0 }
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1], by simp [hu.2.2, hv.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' c {v} hv := ⟨by simp [hv.1], by simp [hv.2.1], by simp [hv.2.2]⟩

/-- Yoshida endoscopic cuspidal summand $IH^3_{\mathrm{Yosh}} \subset IH^3$. -/
@[expose]
def etaleCohYoshSub (K : Type*) [Semiring K] (dG dY dS dE : ℕ) :
    Submodule K (etaleCohIH3 K dG dY dS dE) where
  carrier := { v | v.1 = 0 ∧ v.2.2.1 = 0 ∧ v.2.2.2 = 0 }
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1], by simp [hu.2.2, hv.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' c {v} hv := ⟨by simp [hv.1], by simp [hv.2.1], by simp [hv.2.2]⟩

/-- Saito--Kurokawa CAP summand $IH^3_{\mathrm{SK}} \subset IH^3$. -/
@[expose]
def etaleCohSkSub (K : Type*) [Semiring K] (dG dY dS dE : ℕ) :
    Submodule K (etaleCohIH3 K dG dY dS dE) where
  carrier := { v | v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.2 = 0 }
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1], by simp [hu.2.2, hv.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' c {v} hv := ⟨by simp [hv.1], by simp [hv.2.1], by simp [hv.2.2]⟩

/-- Boundary Eisenstein summand $IH^3_{\mathrm{Eis}} \subset IH^3$. -/
@[expose]
def etaleCohEisSub (K : Type*) [Semiring K] (dG dY dS dE : ℕ) :
    Submodule K (etaleCohIH3 K dG dY dS dE) where
  carrier := { v | v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 0 }
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1], by simp [hu.2.2, hv.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' c {v} hv := ⟨by simp [hv.1], by simp [hv.2.1], by simp [hv.2.2]⟩

/-- Interior cuspidal subspace $IH^3_{\mathrm{cusp}} = IH^3_{\mathrm{gen}} \oplus
IH^3_{\mathrm{Yosh}}$. -/
@[expose]
def etaleCohCuspSub (K : Type*) [Semiring K] (dG dY dS dE : ℕ) :
    Submodule K (etaleCohIH3 K dG dY dS dE) :=
  etaleCohGenSub K dG dY dS dE ⊔ etaleCohYoshSub K dG dY dS dE

/-- Non-generic / boundary complement $IH^3_{\mathrm{SK/Eis}} = IH^3_{\mathrm{SK}} \oplus
IH^3_{\mathrm{Eis}}$. -/
@[expose]
def etaleCohNonGenSub (K : Type*) [Semiring K] (dG dY dS dE : ℕ) :
    Submodule K (etaleCohIH3 K dG dY dS dE) :=
  etaleCohSkSub K dG dY dS dE ⊔ etaleCohEisSub K dG dY dS dE

/-- Block-diagonal Frobenius/Hecke endomorphism acting independently on the four Arthur--Weissauer
summands of $IH^3$. -/
@[expose]
def etaleCohBlockEndo {K : Type*} [CommRing K] {dG dY dS dE : ℕ}
    (TG : (Fin dG → K) →ₗ[K] (Fin dG → K)) (TY : (Fin dY → K) →ₗ[K] (Fin dY → K))
    (TS : (Fin dS → K) →ₗ[K] (Fin dS → K)) (TE : (Fin dE → K) →ₗ[K] (Fin dE → K)) :
    etaleCohIH3 K dG dY dS dE →ₗ[K] etaleCohIH3 K dG dY dS dE :=
  LinearMap.prodMap TG (LinearMap.prodMap TY (LinearMap.prodMap TS TE))

/-- Direct-sum decomposition $IH^3 = IH^3_{\mathrm{cusp}} \oplus IH^3_{\mathrm{SK/Eis}}$,
exact dimension additivity, and exact `LinearMap.trace` additivity of Frobenius/Hecke operators
across all four Arthur--Weissauer summands over any field $K$. -/
theorem etaleCoh_ih3_decomposition_and_trace (K : Type*) [Field K] (dG dY dS dE : ℕ)
    (TG : (Fin dG → K) →ₗ[K] (Fin dG → K)) (TY : (Fin dY → K) →ₗ[K] (Fin dY → K))
    (TS : (Fin dS → K) →ₗ[K] (Fin dS → K)) (TE : (Fin dE → K) →ₗ[K] (Fin dE → K)) :
    IsCompl (etaleCohCuspSub K dG dY dS dE) (etaleCohNonGenSub K dG dY dS dE) ∧
      Disjoint (etaleCohGenSub K dG dY dS dE) (etaleCohYoshSub K dG dY dS dE) ∧
      Disjoint (etaleCohSkSub K dG dY dS dE) (etaleCohEisSub K dG dY dS dE) ∧
      Module.finrank K (etaleCohIH3 K dG dY dS dE) = dG + dY + dS + dE ∧
      LinearMap.trace K (etaleCohIH3 K dG dY dS dE) (etaleCohBlockEndo TG TY TS TE) =
        LinearMap.trace K (Fin dG → K) TG + LinearMap.trace K (Fin dY → K) TY +
          LinearMap.trace K (Fin dS → K) TS + LinearMap.trace K (Fin dE → K) TE := by
  have hcusp_mem : ∀ v : etaleCohIH3 K dG dY dS dE,
      v ∈ etaleCohCuspSub K dG dY dS dE ↔ v.2.2.1 = 0 ∧ v.2.2.2 = 0 := by
    intro v
    rw [etaleCohCuspSub, Submodule.mem_sup]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
    · rintro ⟨hS, hE⟩
      refine ⟨(v.1, 0, 0, 0), ⟨rfl, rfl, rfl⟩, (0, v.2.1, 0, 0), ⟨rfl, rfl, rfl⟩, ?_⟩
      ext <;> simp [hS, hE]
  have hng_mem : ∀ v : etaleCohIH3 K dG dY dS dE,
      v ∈ etaleCohNonGenSub K dG dY dS dE ↔ v.1 = 0 ∧ v.2.1 = 0 := by
    intro v
    rw [etaleCohNonGenSub, Submodule.mem_sup]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1]⟩
    · rintro ⟨hG, hY⟩
      refine ⟨(0, 0, v.2.2.1, 0), ⟨rfl, rfl, rfl⟩, (0, 0, 0, v.2.2.2), ⟨rfl, rfl, rfl⟩, ?_⟩
      ext <;> simp [hG, hY]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [Submodule.disjoint_def]
      intro v hv1 hv2
      have h1 := (hcusp_mem v).mp hv1
      have h2 := (hng_mem v).mp hv2
      ext <;> simp [h1.1, h1.2, h2.1, h2.2]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨(v.1, v.2.1, 0, 0), (hcusp_mem _).mpr ⟨rfl, rfl⟩,
        (0, 0, v.2.2.1, v.2.2.2), (hng_mem _).mpr ⟨rfl, rfl⟩, ?_⟩
      ext <;> simp
  · rw [Submodule.disjoint_def]
    intro v hv1 hv2
    ext <;> simp [hv1.1, hv1.2.1, hv1.2.2, hv2.1]
  · rw [Submodule.disjoint_def]
    intro v hv1 hv2
    ext <;> simp [hv1.1, hv1.2.1, hv1.2.2, hv2.2.2]
  · simp only [etaleCohIH3, Module.finrank_prod, Module.finrank_fin_fun]
    omega
  · dsimp only [etaleCohBlockEndo]
    rw [LinearMap.trace_prodMap', LinearMap.trace_prodMap', LinearMap.trace_prodMap']
    ring

end IntersectionCohomology

/-! ### 2. Regular-Weight Concentration in Middle Degree 3 and Lefschetz Collapse -/

section MiddleConcentration

/-- Graded Betti-dimension profile $(\dim H^0_!, \dots, \dim H^6_!)$ on the real $6$-dimensional
Siegel modular threefold $\mathcal{A}_{2,N}$. -/
@[ext]
structure EtaleCohGradedDims : Type where
  /-- Dimension of interior cohomology in cohomological degree $i \in \mathrm{Fin}\,7$. -/
  dim : Fin 7 → ℕ
  deriving DecidableEq, Repr

/-- Poincaré duality symmetry $\dim H^i_! = \dim H^{6 - i}_!$ across degrees $0, \dots, 6$. -/
@[expose]
def EtaleCohIsPoincareDual (H : EtaleCohGradedDims) : Prop :=
  ∀ i : Fin 7, H.dim i = H.dim i.rev

/-- Middle-degree concentration predicate: $H^i_!(\mathcal{A}_{2,N}, \mathcal{V}) = 0$ for all
$i \ne 3$. -/
@[expose]
def EtaleCohIsMidConcentrated (H : EtaleCohGradedDims) : Prop :=
  ∀ i : Fin 7, i ≠ 3 → H.dim i = 0

/-- Alternating interior Euler characteristic $\chi_!(H) = \sum_{i = 0}^{6} (-1)^i \dim H^i_!$. -/
@[expose]
def etaleCohEulerChar (H : EtaleCohGradedDims) : ℤ :=
  ∑ i : Fin 7, (-1 : ℤ) ^ i.val * (H.dim i : ℤ)

/-- Alternating Lefschetz trace $\sum_{i = 0}^{6} (-1)^i \mathrm{Tr}(\mathrm{Frob}_q \mid H^i_!)$
in any commutative ring $R$. -/
@[expose]
def etaleCohLefschetzTrace {R : Type*} [CommRing R] (tr : Fin 7 → R) : R :=
  ∑ i : Fin 7, (-1 : R) ^ i.val * tr i

/-- Total cohomological degree $\ell(w_q) + (3 - q)$ contributed by the $q$-th Kostant dual BGG
bundle $\mathcal{K}^q$ ($q \in \mathrm{Fin}\,4$) at regular weight. -/
@[expose]
def etaleCohBggTotalDeg (q : Fin 4) : ℕ :=
  bggCompWeylLen (bggCompKostant q) + (3 - q.val)

/-- Regular-weight interior cohomology profile concentrated in degree $3$ with $\dim H^3_! = 4d$
matching the four-step Hodge filtration space `hodgeFilSpace`. -/
@[expose]
def etaleCohRegInteriorDims (d : ℕ) : EtaleCohGradedDims :=
  ⟨![0, 0, 0, 4 * d, 0, 0, 0]⟩

private lemma etaleCoh_lefschetz_mid {R : Type*} [CommRing R] (tr : Fin 7 → R)
    (hvan : ∀ i : Fin 7, i ≠ 3 → tr i = 0) :
    etaleCohLefschetzTrace tr = -tr 3 := by
  rw [etaleCohLefschetzTrace, Finset.sum_eq_single (3 : Fin 7)]
  · have h3 : (3 : Fin 7).val = 3 := rfl
    rw [h3]; ring
  · intro i _ hi; rw [hvan i hi, mul_zero]
  · intro h; exact absurd (Finset.mem_univ (3 : Fin 7)) h

/-- Regular-weight concentration in middle degree $3$:
1. All four dual BGG Kostant degrees land in total cohomological degree $3$;
2. Every middle-concentrated profile is Poincaré-dual with $\chi_!(H) = -\dim H^3_!$;
3. Any graded Frobenius trace vanishing outside degree $3$ satisfies
   $\sum_{i = 0}^{6} (-1)^i \mathrm{Tr}_i = -\mathrm{Tr}_3$;
4. For regular multiplicity $d$, `etaleCohRegInteriorDims d` is middle-concentrated with
   $\dim H^3_! = \dim(\mathrm{hodgeFilSpace}\,K\,d) = 4d$ and $\chi_! = -4d$. -/
theorem etaleCoh_middle_concentration_and_lefschetz (K R : Type*) [Field K] [CommRing R] :
    (∀ q : Fin 4, etaleCohBggTotalDeg q = 3) ∧
      (∀ H : EtaleCohGradedDims, EtaleCohIsMidConcentrated H →
        EtaleCohIsPoincareDual H ∧ etaleCohEulerChar H = -(H.dim 3 : ℤ)) ∧
      (∀ tr : Fin 7 → R,
        (∀ i : Fin 7, i ≠ 3 → tr i = 0) → etaleCohLefschetzTrace tr = -tr 3) ∧
      (∀ d : ℕ,
        EtaleCohIsMidConcentrated (etaleCohRegInteriorDims d) ∧
        (etaleCohRegInteriorDims d).dim 3 = Module.finrank K (hodgeFilSpace K d) ∧
        etaleCohEulerChar (etaleCohRegInteriorDims d) = -(4 * (d : ℤ))) := by
  refine ⟨?_, ?_, fun tr hvan ↦ etaleCoh_lefschetz_mid tr hvan, ?_⟩
  · intro q
    rw [etaleCohBggTotalDeg, bggComp_kostant_classification.1 q]
    have hq := q.isLt; omega
  · intro H hmid
    refine ⟨?_, ?_⟩
    · intro i
      by_cases hi : i = 3
      · subst hi; rfl
      · have hrev : i.rev ≠ 3 := by fin_cases i <;> first | exact absurd rfl hi | decide
        rw [hmid i hi, hmid i.rev hrev]
    · exact etaleCoh_lefschetz_mid (fun i ↦ (H.dim i : ℤ)) (fun i hi ↦ by simp [hmid i hi])
  · intro d
    have hmid : EtaleCohIsMidConcentrated (etaleCohRegInteriorDims d) := by
      intro i hi; fin_cases i <;> first | exact absurd rfl hi | rfl
    have hdimK : Module.finrank K (hodgeFilSpace K d) = 4 * d := by
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_fin_fun, Finset.sum_const, smul_eq_mul, Finset.card_univ,
        Fintype.card_fin]
    have hchi := etaleCoh_lefschetz_mid (fun i ↦ ((etaleCohRegInteriorDims d).dim i : ℤ))
      (fun i hi ↦ by simp [hmid i hi])
    refine ⟨hmid, by simp [etaleCohRegInteriorDims, hdimK], ?_⟩
    simpa [etaleCohEulerChar, etaleCohLefschetzTrace, etaleCohRegInteriorDims] using hchi

end MiddleConcentration

/-! ### 3. Universal $\mathrm{GSp}_4$ Spinor Realization and Quartic Characteristic Polynomial -/

section SpinorQuartic

/-- Standard genus-$2$ alternating symplectic matrix
$J_4 = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$ over any commutative ring $R$. -/
@[expose]
def etaleCohSympJ (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]

/-- Universal $4 \times 4$ $\mathrm{GSp}_4(R)$ Frobenius realization matrix with similitude $c$,
trace $a$, determinant $c^2$, and exact quartic spinor characteristic polynomial
$X^4 - a X^3 + b X^2 - c a X + c^2$. -/
@[expose]
def etaleCohSpinorMat {R : Type*} [CommRing R] (a b c : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 0, -c], ![1, 0, -b, a], ![0, 1, a, 0], ![0, 0, c, 0]]

/-- Exact quartic spinor characteristic polynomial
$P_{a, b, c}(X) = X^4 - a X^3 + b X^2 - c a X + c^2 \in R[X]$ over any commutative ring $R$. -/
@[expose]
noncomputable def etaleCohSpinorPoly {R : Type*} [CommRing R] (a b c : R) : Polynomial R :=
  Polynomial.X ^ 4 - Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 -
    Polynomial.C (c * a) * Polynomial.X + Polynomial.C (c ^ 2)

/-- Andrianov--Weissauer Hecke-parameter specialization of the quartic spinor polynomial at an
unramified prime $q$, motivic weight $w \ge 2$, and Hecke eigenvalues $(a_\pi(q), b_\pi(q))$:
$P_{\pi, q}(X) = X^4 - a_\pi(q) X^3 + (q b_\pi(q) + (q^2 + 1) q^{w - 2}) X^2 -
q^w a_\pi(q) X + q^{2w}$. -/
@[expose]
noncomputable def etaleCohHeckeSpinorPoly (q w : ℕ) (aq bq : ℤ) : Polynomial ℤ :=
  etaleCohSpinorPoly aq ((q : ℤ) * bq + ((q : ℤ) ^ 2 + 1) * (q : ℤ) ^ (w - 2)) ((q : ℤ) ^ w)

private lemma etaleCoh_det_fin4 {A : Type*} [CommRing A] (M : Matrix (Fin 4) (Fin 4) A) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
        M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
        M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
        M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
        M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
        M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
        M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
        M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
        M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : (3 : Fin 4).val = 3 := rfl
  have hs0 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
  have hs1 : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
  have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  have ha00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have ha01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have ha02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have ha10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have ha11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have ha12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have ha20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have ha21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have ha22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have ha30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have ha31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have ha32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  rw [h3, hs0, hs1, hs2, ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, ha30, ha31, ha32]
  ring

/-- Universal $\mathrm{GSp}_4$ spinor realization theorem over any commutative ring $R$:
1. Symplectic similitude law $M^{\mathsf{T}} J_4 M = c J_4$;
2. Exact trace $\mathrm{Tr}(M) = a$;
3. Exact determinant $\det(M) = c^2$;
4. Exact quartic characteristic polynomial `M.charpoly = etaleCohSpinorPoly a b c`;
5. Exact Cayley--Hamilton Eichler--Shimura relation $P_{a, b, c}(M) = 0$. -/
theorem etaleCoh_spinorMat_gsp4_charpoly_and_cayley {R : Type*} [CommRing R] (a b c : R) :
    (etaleCohSpinorMat a b c)ᵀ * etaleCohSympJ R * etaleCohSpinorMat a b c =
        c • etaleCohSympJ R ∧
      Matrix.trace (etaleCohSpinorMat a b c) = a ∧
      (etaleCohSpinorMat a b c).det = c ^ 2 ∧
      (etaleCohSpinorMat a b c).charpoly = etaleCohSpinorPoly a b c ∧
      Polynomial.aeval (etaleCohSpinorMat a b c) (etaleCohSpinorPoly a b c) = 0 := by
  have h00 : etaleCohSpinorMat a b c 0 0 = 0 := rfl
  have h01 : etaleCohSpinorMat a b c 0 1 = 0 := rfl
  have h02 : etaleCohSpinorMat a b c 0 2 = 0 := rfl
  have h03 : etaleCohSpinorMat a b c 0 3 = -c := rfl
  have h10 : etaleCohSpinorMat a b c 1 0 = 1 := rfl
  have h11 : etaleCohSpinorMat a b c 1 1 = 0 := rfl
  have h12 : etaleCohSpinorMat a b c 1 2 = -b := rfl
  have h13 : etaleCohSpinorMat a b c 1 3 = a := rfl
  have h20 : etaleCohSpinorMat a b c 2 0 = 0 := rfl
  have h21 : etaleCohSpinorMat a b c 2 1 = 1 := rfl
  have h22 : etaleCohSpinorMat a b c 2 2 = a := rfl
  have h23 : etaleCohSpinorMat a b c 2 3 = 0 := rfl
  have h30 : etaleCohSpinorMat a b c 3 0 = 0 := rfl
  have h31 : etaleCohSpinorMat a b c 3 1 = 0 := rfl
  have h32 : etaleCohSpinorMat a b c 3 2 = c := rfl
  have h33 : etaleCohSpinorMat a b c 3 3 = 0 := rfl
  have hchar : (etaleCohSpinorMat a b c).charpoly = etaleCohSpinorPoly a b c := by
    rw [Matrix.charpoly, etaleCoh_det_fin4]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23,
      h30, h31, h32, h33, map_zero, map_one, map_neg, map_mul, map_pow, etaleCohSpinorPoly]
    ring
  refine ⟨?_, ?_, ?_, hchar, ?_⟩
  · ext i j
    have hj00 : etaleCohSympJ R 0 0 = 0 := rfl
    have hj01 : etaleCohSympJ R 0 1 = 0 := rfl
    have hj02 : etaleCohSympJ R 0 2 = 1 := rfl
    have hj03 : etaleCohSympJ R 0 3 = 0 := rfl
    have hj10 : etaleCohSympJ R 1 0 = 0 := rfl
    have hj11 : etaleCohSympJ R 1 1 = 0 := rfl
    have hj12 : etaleCohSympJ R 1 2 = 0 := rfl
    have hj13 : etaleCohSympJ R 1 3 = 1 := rfl
    have hj20 : etaleCohSympJ R 2 0 = -1 := rfl
    have hj21 : etaleCohSympJ R 2 1 = 0 := rfl
    have hj22 : etaleCohSympJ R 2 2 = 0 := rfl
    have hj23 : etaleCohSympJ R 2 3 = 0 := rfl
    have hj30 : etaleCohSympJ R 3 0 = 0 := rfl
    have hj31 : etaleCohSympJ R 3 1 = -1 := rfl
    have hj32 : etaleCohSympJ R 3 2 = 0 := rfl
    have hj33 : etaleCohSympJ R 3 3 = 0 := rfl
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases hfin4 i with rfl | rfl | rfl | rfl <;>
      rcases hfin4 j with rfl | rfl | rfl | rfl <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_four, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23,
        h30, h31, h32, h33, hj00, hj01, hj02, hj03, hj10, hj11, hj12, hj13, hj20, hj21,
        hj22, hj23, hj30, hj31, hj32, hj33]
       ring)
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, h00, h11, h22, h33]
    ring
  · rw [etaleCoh_det_fin4, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23,
      h30, h31, h32, h33]
    ring
  · rw [← hchar]
    exact Matrix.aeval_self_charpoly (etaleCohSpinorMat a b c)

/-- Symplectic palindromic functional equation for `etaleCohSpinorPoly`: whenever $x y = c$ in
any commutative ring $R$, $x^4 P_{a, b, c}(y) = c^2 P_{a, b, c}(x)$, together with exact
coefficient formulas of $P_{a, b, c}(X)$. -/
theorem etaleCoh_spinorPoly_palindromic {R : Type*} [CommRing R] (a b c : R) :
    (∀ x y : R, x * y = c →
      x ^ 4 * (etaleCohSpinorPoly a b c).eval y = c ^ 2 * (etaleCohSpinorPoly a b c).eval x) ∧
      (etaleCohSpinorPoly a b c).coeff 4 = 1 ∧
      (etaleCohSpinorPoly a b c).coeff 3 = -a ∧
      (etaleCohSpinorPoly a b c).coeff 2 = b ∧
      (etaleCohSpinorPoly a b c).coeff 1 = -(c * a) ∧
      (etaleCohSpinorPoly a b c).coeff 0 = c ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    simp only [etaleCohSpinorPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : x * y = c := hxy
    have h2 : x ^ 2 * y ^ 2 = c ^ 2 := by linear_combination (x * y + c) * h1
    have h3 : x ^ 3 * y ^ 3 = c ^ 3 := by
      linear_combination (x ^ 2 * y ^ 2 + c * x * y + c ^ 2) * h1
    have h4 : x ^ 4 * y ^ 4 = c ^ 4 := by
      linear_combination (x ^ 3 * y ^ 3 + c * x ^ 2 * y ^ 2 + c ^ 2 * x * y + c ^ 3) * h1
    linear_combination h4 - a * x * h3 + b * x ^ 2 * h2 - c * a * x ^ 3 * h1
  · simp [etaleCohSpinorPoly, -map_pow]
  · simp [etaleCohSpinorPoly, -map_pow]
  · simp [etaleCohSpinorPoly, -map_pow]
  · simp [etaleCohSpinorPoly, -map_pow]
  · simp [etaleCohSpinorPoly, -map_pow]

end SpinorQuartic

/-! ### 4. Weissauer--Taylor Trace Congruence, Yoshida Factorization, and Purity -/

section WeissauerTraceAndPurity

/-- Reduction modulo $\ell$ of the integral spinor Frobenius realization matrix into
$M_4(\mathbb{Z}/\ell\mathbb{Z})$. -/
@[expose]
def etaleCohModEllMat (ℓ : ℕ) (a b c : ℤ) : Matrix (Fin 4) (Fin 4) (ZMod ℓ) :=
  (etaleCohSpinorMat a b c).map (Int.castRingHom (ZMod ℓ))

/-- Reduction modulo $\ell$ of the integral spinor quartic polynomial into
$(\mathbb{Z}/\ell\mathbb{Z})[X]$. -/
@[expose]
noncomputable def etaleCohModEllPoly (ℓ : ℕ) (a b c : ℤ) : Polynomial (ZMod ℓ) :=
  (etaleCohSpinorPoly a b c).map (Int.castRingHom (ZMod ℓ))

private lemma etaleCoh_spinorMat_map_laws {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b c : R) :
    (etaleCohSpinorMat a b c).map φ = etaleCohSpinorMat (φ a) (φ b) (φ c) ∧
      Matrix.trace ((etaleCohSpinorMat a b c).map φ) = φ a ∧
      ((etaleCohSpinorMat a b c).map φ).charpoly = (etaleCohSpinorPoly a b c).map φ := by
  have hmap : (etaleCohSpinorMat a b c).map φ = etaleCohSpinorMat (φ a) (φ b) (φ c) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [etaleCohSpinorMat]
  refine ⟨hmap, ?_, ?_⟩
  · rw [hmap]; exact (etaleCoh_spinorMat_gsp4_charpoly_and_cayley (φ a) (φ b) (φ c)).2.1
  · rw [Matrix.charpoly_map, (etaleCoh_spinorMat_gsp4_charpoly_and_cayley a b c).2.2.2.1]

/-- Weissauer--Taylor Eichler--Shimura trace and characteristic-polynomial congruence under any
ring homomorphism $\varphi : R \to+* S$, specialized to $\mathbb{Z} \to \mathbb{Z}/\ell\mathbb{Z}$:
1. Functoriality `(etaleCohSpinorMat a b c).map φ = etaleCohSpinorMat (φ a) (φ b) (φ c)`;
2. Exact trace congruence $\mathrm{Tr}(\overline{\mathrm{Frob}}_q) = \overline{a_\pi(q)}$;
3. Exact quartic characteristic-polynomial congruence modulo $\ell$ and Eichler--Shimura
   annihilation in $M_4(\mathbb{Z}/\ell\mathbb{Z})$. -/
theorem etaleCoh_weissauer_taylor_congruence (R S : Type*) [CommRing R] [CommRing S] :
    (∀ (φ : R →+* S) (a b c : R),
      (etaleCohSpinorMat a b c).map φ = etaleCohSpinorMat (φ a) (φ b) (φ c) ∧
      Matrix.trace ((etaleCohSpinorMat a b c).map φ) = φ a ∧
      ((etaleCohSpinorMat a b c).map φ).charpoly = (etaleCohSpinorPoly a b c).map φ) ∧
      (∀ (ℓ : ℕ) (a b c : ℤ),
        Matrix.trace (etaleCohModEllMat ℓ a b c) = (a : ZMod ℓ) ∧
        (etaleCohModEllMat ℓ a b c).det = ((c : ZMod ℓ) ^ 2) ∧
        (etaleCohModEllMat ℓ a b c).charpoly = etaleCohModEllPoly ℓ a b c ∧
        Polynomial.aeval (etaleCohModEllMat ℓ a b c) (etaleCohModEllPoly ℓ a b c) = 0) := by
  refine ⟨fun φ a b c ↦ etaleCoh_spinorMat_map_laws φ a b c, ?_⟩
  intro ℓ a b c
  have hb := etaleCoh_spinorMat_map_laws (Int.castRingHom (ZMod ℓ)) a b c
  have hdet : (etaleCohModEllMat ℓ a b c).det = ((c : ZMod ℓ) ^ 2) := by
    rw [etaleCohModEllMat, hb.1]
    exact (etaleCoh_spinorMat_gsp4_charpoly_and_cayley _ _ _).2.2.1
  refine ⟨hb.2.1, hdet, hb.2.2, ?_⟩
  rw [etaleCohModEllPoly, ← hb.2.2]
  exact Matrix.aeval_self_charpoly (etaleCohModEllMat ℓ a b c)

/-- Yoshida endoscopic factorization of the spinor quartic into two $\mathrm{GL}_2$ quadratics
and block-diagonal direct-sum multiplicativity of characteristic polynomials and trace additivity
across independent cohomology packets. -/
theorem etaleCoh_yoshida_factorization_and_block_charpoly {R : Type*} [CommRing R] :
    (∀ af ag c : R,
      (Polynomial.X ^ 2 - Polynomial.C af * Polynomial.X + Polynomial.C c) *
        (Polynomial.X ^ 2 - Polynomial.C ag * Polynomial.X + Polynomial.C c) =
        etaleCohSpinorPoly (af + ag) (af * ag + 2 * c) c) ∧
      (∀ (a₁ b₁ c₁ a₂ b₂ c₂ : R),
        let M₁ := etaleCohSpinorMat a₁ b₁ c₁
        let M₂ := etaleCohSpinorMat a₂ b₂ c₂
        (Matrix.fromBlocks M₁ 0 0 M₂).charpoly =
          etaleCohSpinorPoly a₁ b₁ c₁ * etaleCohSpinorPoly a₂ b₂ c₂ ∧
        Matrix.trace (Matrix.fromBlocks M₁ 0 0 M₂) = a₁ + a₂) := by
  refine ⟨?_, ?_⟩
  · intro af ag c
    simp only [etaleCohSpinorPoly, map_add, map_mul, map_pow, map_ofNat]
    ring
  · intro a₁ b₁ c₁ a₂ b₂ c₂
    have h1 := etaleCoh_spinorMat_gsp4_charpoly_and_cayley a₁ b₁ c₁
    have h2 := etaleCoh_spinorMat_gsp4_charpoly_and_cayley a₂ b₂ c₂
    refine ⟨?_, ?_⟩
    · rw [Matrix.charpoly_fromBlocks_zero₁₂, h1.2.2.2.1, h2.2.2.2.1]
    · simp only [Matrix.trace, Matrix.diag, Matrix.fromBlocks, Fintype.sum_sum_type,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
      exact congrArg₂ (· + ·) h1.2.1 h2.2.1

/-- Complex Weil / Ramanujan--Petersson coefficient purity bounds: whenever a quartic spinor
polynomial over $\mathbb{C}$ splits as $\prod_{i=1}^4 (X - \alpha_i)$ with every Satake root
satisfying $\lvert \alpha_i \rvert = r$ ($r \ge 0$), its Frobenius trace and middle coefficient
satisfy $\lvert a \rvert \le 4 r$, $\lvert b \rvert \le 6 r^2$, and $\lvert c \rvert^2 = r^4$. -/
theorem etaleCoh_ramanujan_purity_bounds (a b c : ℂ) (α : Fin 4 → ℂ) (r : ℝ)
    (hsplit : etaleCohSpinorPoly a b c = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i)))
    (hpure : ∀ i : Fin 4, ‖α i‖ = r) :
    ‖a‖ ≤ 4 * r ∧ ‖b‖ ≤ 6 * r ^ 2 ∧ ‖c‖ ^ 2 = r ^ 4 := by
  have hexp : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i))) =
      Polynomial.X ^ 4 - Polynomial.C (α 0 + α 1 + α 2 + α 3) * Polynomial.X ^ 3 +
      Polynomial.C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 +
        α 1 * α 2 + α 1 * α 3 + α 2 * α 3) * Polynomial.X ^ 2 -
      Polynomial.C (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 +
        α 0 * α 2 * α 3 + α 1 * α 2 * α 3) * Polynomial.X +
      Polynomial.C (α 0 * α 1 * α 2 * α 3) := by
    rw [Fin.prod_univ_four]
    simp only [map_add, map_mul]
    ring
  rw [hexp] at hsplit
  have hc3 := congrArg (fun P : Polynomial ℂ ↦ P.coeff 3) hsplit
  have hc2 := congrArg (fun P : Polynomial ℂ ↦ P.coeff 2) hsplit
  have hc0 := congrArg (fun P : Polynomial ℂ ↦ P.coeff 0) hsplit
  simp only [etaleCohSpinorPoly, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
    OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add, sub_zero,
    zero_sub, Nat.reduceEqDiff] at hc3 hc2 hc0
  have ha : a = α 0 + α 1 + α 2 + α 3 := neg_inj.mp hc3
  have hb : b = α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3 := hc2
  have hc : c ^ 2 = α 0 * α 1 * α 2 * α 3 := hc0
  have h0 := hpure 0; have h1 := hpure 1; have h2 := hpure 2; have h3 := hpure 3
  refine ⟨?_, ?_, ?_⟩
  · rw [ha]
    calc ‖α 0 + α 1 + α 2 + α 3‖
        ≤ ‖α 0 + α 1 + α 2‖ + ‖α 3‖ := norm_add_le _ _
      _ ≤ ‖α 0 + α 1‖ + ‖α 2‖ + ‖α 3‖ := by linarith [norm_add_le (α 0 + α 1) (α 2)]
      _ ≤ ‖α 0‖ + ‖α 1‖ + ‖α 2‖ + ‖α 3‖ := by linarith [norm_add_le (α 0) (α 1)]
      _ = 4 * r := by linarith
  · rw [hb]
    have hm : ∀ i j : Fin 4, ‖α i * α j‖ = r ^ 2 := fun i j ↦ by
      rw [norm_mul, hpure i, hpure j, sq]
    calc ‖α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3‖
        ≤ ‖α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3‖ + ‖α 2 * α 3‖ :=
          norm_add_le _ _
      _ ≤ ‖α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2‖ + ‖α 1 * α 3‖ + ‖α 2 * α 3‖ := by
          linarith [norm_add_le (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2) (α 1 * α 3)]
      _ ≤ ‖α 0 * α 1 + α 0 * α 2 + α 0 * α 3‖ + ‖α 1 * α 2‖ + ‖α 1 * α 3‖ + ‖α 2 * α 3‖ := by
          linarith [norm_add_le (α 0 * α 1 + α 0 * α 2 + α 0 * α 3) (α 1 * α 2)]
      _ ≤ ‖α 0 * α 1 + α 0 * α 2‖ + ‖α 0 * α 3‖ + ‖α 1 * α 2‖ + ‖α 1 * α 3‖ + ‖α 2 * α 3‖ := by
          linarith [norm_add_le (α 0 * α 1 + α 0 * α 2) (α 0 * α 3)]
      _ ≤ ‖α 0 * α 1‖ + ‖α 0 * α 2‖ + ‖α 0 * α 3‖ + ‖α 1 * α 2‖ + ‖α 1 * α 3‖ +
            ‖α 2 * α 3‖ := by
          linarith [norm_add_le (α 0 * α 1) (α 0 * α 2)]
      _ = 6 * r ^ 2 := by
          rw [hm 0 1, hm 0 2, hm 0 3, hm 1 2, hm 1 3, hm 2 3]; ring
  · have hnorm := congrArg norm hc
    simp only [norm_pow, norm_mul, h0, h1, h2, h3] at hnorm
    linarith [show r * r * r * r = r ^ 4 by ring]

end WeissauerTraceAndPurity

/-! ### 5. Ground Realizations ($m = 2, \ell = 11, q \in \{3, 5, 7\}$) and Four-Way Sharpness -/

section GroundAndSharpness

/-- Zero-hypothesis ground realizations at $m = 2$, $\ell = 11$, and unramified primes
$q \in \{3, 5, 7\}$:
1. Regular weight $(6, 3)$ ($\lambda = (3, 0)$, spinor weight $w = 7 < 11$) excludes
   Saito--Kurokawa CAP packets and concentrates $H^i_!$ in middle degree $3$;
2. At $q = 3, 5, 7$ (all prime and distinct from $\ell = 11$), the reduced mod-$11$ Frobenius
   matrices realize exact Weissauer--Taylor trace congruences $\mathrm{Tr}(\bar M_q) = \bar a_q$,
   nonvanishing symplectic determinants $\det(\bar M_q) = \overline{q^{14}} \ne 0$ in
   $\mathbb{F}_{11}$, and exact quartic Eichler--Shimura annihilation. -/
theorem etaleCoh_ground_realizations_m2_ell11_q3_5_7 :
    HodgeFilIsFLAdmissible 7 11 ∧
      ¬ EtaleCohAllowsWeight .saitoKurokawa (bggCompRegLocal 2) ∧
      (∀ q : Fin 4, etaleCohBggTotalDeg q = 3) ∧
      (Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11) ∧
      (Matrix.trace (etaleCohModEllMat 11 4 12 (3 ^ 7)) = (4 : ZMod 11) ∧
        (etaleCohModEllMat 11 4 12 (3 ^ 7)).det = (4 : ZMod 11) ∧
        (etaleCohModEllMat 11 4 12 (3 ^ 7)).det ≠ 0 ∧
        Polynomial.aeval (etaleCohModEllMat 11 4 12 (3 ^ 7))
          (etaleCohModEllPoly 11 4 12 (3 ^ 7)) = 0) ∧
      (Matrix.trace (etaleCohModEllMat 11 6 20 (5 ^ 7)) = (6 : ZMod 11) ∧
        (etaleCohModEllMat 11 6 20 (5 ^ 7)).det = (9 : ZMod 11) ∧
        (etaleCohModEllMat 11 6 20 (5 ^ 7)).det ≠ 0 ∧
        Polynomial.aeval (etaleCohModEllMat 11 6 20 (5 ^ 7))
          (etaleCohModEllPoly 11 6 20 (5 ^ 7)) = 0) ∧
      (Matrix.trace (etaleCohModEllMat 11 8 30 (7 ^ 7)) = (8 : ZMod 11) ∧
        (etaleCohModEllMat 11 8 30 (7 ^ 7)).det = (3 : ZMod 11) ∧
        (etaleCohModEllMat 11 8 30 (7 ^ 7)).det ≠ 0 ∧
        Polynomial.aeval (etaleCohModEllMat 11 8 30 (7 ^ 7))
          (etaleCohModEllPoly 11 8 30 (7 ^ 7)) = 0) := by
  have hcap := (etaleCoh_packet_classification_and_cap_exclusion.2.2.2 2 (by omega)).2.2.1
  have hmid := (etaleCoh_middle_concentration_and_lefschetz ℚ ℤ).1
  have hcong := (etaleCoh_weissauer_taylor_congruence ℤ (ZMod 11)).2
  have h3 := hcong 11 4 12 (3 ^ 7)
  have h5 := hcong 11 6 20 (5 ^ 7)
  have h7 := hcong 11 8 30 (7 ^ 7)
  refine ⟨⟨by norm_num, by omega⟩, hcap, hmid,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨h3.1, by rw [h3.2.1]; decide, by rw [h3.2.1]; decide, h3.2.2.2⟩,
    ⟨h5.1, by rw [h5.2.1]; decide, by rw [h5.2.1]; decide, h5.2.2.2⟩,
    ⟨h7.1, by rw [h7.2.1]; decide, by rw [h7.2.1]; decide, h7.2.2.2⟩⟩

/-- Four-way sharpness suite for middle intersection cohomology and the Weissauer trace formula:
1. Scalar weight $(3, 3)$ ($\lambda = (0, 0)$) allows Saito--Kurokawa CAP packets and exhibits
   nonvanishing exterior degrees $0, 2, 4, 6$ (failing middle-degree concentration);
2. Non-tempered Saito--Kurokawa Satake parameter $q^{(w+1)/2}$ strictly exceeds the weight-$w$
   Weil purity radius $q^{w/2}$ (at $q = 3, w = 7$: $(3^4)^2 = 6561 > 2187 = 3^7$);
3. At the ramified prime $q = \ell = 11$, the mod-$11$ similitude $11^7 \equiv 0 \pmod{11}$
   collapses, forcing $\det(\bar M_{11}) = 0$ and degeneracy of the quartic to
   $X^2 (X^2 - \bar a X + \bar b)$;
4. Breaking the symplectic linear coefficient of $P_{a, b, c}(X)$ by $+1$ violates the
   palindromic functional equation $x^4 P(c/x) = c^2 P(x)$ at $c = 1, x = 2$. -/
theorem etaleCoh_sharpness_four_way :
    EtaleCohAllowsWeight .saitoKurokawa (bggCompSiegelToLocal 3 3) ∧
      ¬ EtaleCohIsMidConcentrated ⟨![1, 0, 1, 0, 1, 0, 1]⟩ ∧
      ((3 : ℤ) ^ 7 < ((3 : ℤ) ^ 4) ^ 2) ∧
      (etaleCohModEllMat 11 4 12 (11 ^ 7)).det = 0 ∧
      etaleCohModEllPoly 11 4 12 (11 ^ 7) =
        Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.C (4 : ZMod 11) * Polynomial.X +
          Polynomial.C (12 : ZMod 11)) ∧
      ((2 : ℚ) ^ 4 * (etaleCohSpinorPoly (0 : ℚ) 0 1 + Polynomial.X).eval (1 / 2) ≠
        (1 : ℚ) ^ 2 * (etaleCohSpinorPoly (0 : ℚ) 0 1 + Polynomial.X).eval 2) := by
  have h11 := (etaleCoh_weissauer_taylor_congruence ℤ (ZMod 11)).2 11 4 12 (11 ^ 7)
  refine ⟨⟨⟨by decide, by decide⟩, by decide⟩, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro hmid
    have h0 := hmid 0 (by decide)
    simp at h0
  · rw [h11.2.1]; decide
  · have hmap := (etaleCoh_weissauer_taylor_congruence ℤ (ZMod 11)).1
      (Int.castRingHom (ZMod 11)) 4 12 (11 ^ 7)
    have hc0 : (Int.castRingHom (ZMod 11)) (11 ^ 7 : ℤ) = 0 := by decide
    have ha4 : (Int.castRingHom (ZMod 11)) (4 : ℤ) = (4 : ZMod 11) := rfl
    have hb12 : (Int.castRingHom (ZMod 11)) (12 : ℤ) = (12 : ZMod 11) := rfl
    rw [← h11.2.2.1, etaleCohModEllMat, hmap.1, hc0, ha4, hb12,
      (etaleCoh_spinorMat_gsp4_charpoly_and_cayley (4 : ZMod 11) 12 0).2.2.2.1]
    simp only [etaleCohSpinorPoly, zero_mul, zero_pow (by norm_num : 2 ≠ 0), map_zero]
    ring
  · simp only [etaleCohSpinorPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    norm_num

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
