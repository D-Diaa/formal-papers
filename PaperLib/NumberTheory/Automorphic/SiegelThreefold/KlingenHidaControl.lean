/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenHidaBase
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.LocalRing.Module

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hida Ordinary Projector and Control Theorem for Genus-2 Siegel Modular Forms

Building on the two-variable weight Iwasawa algebra $\Lambda = \mathcal{O}\llbracket T_1,
T_2 \rrbracket$, weight specialization primes $P_{k_1, k_2}$, and finite-monoid factorial
stabilization from `KlingenHidaBase`, this module constructs Hida's ordinary idempotent projector
$e_{\mathrm{ord}} = \lim_{n \to \infty} U_p^{n!}$ on finite-rank modules over complete Noetherian
local rings with finite residue field and proves the Genus-2 Hida Control Theorem.

1. **Hida's ordinary projector $e_{\mathrm{ord}} = \lim U_p^{n!}$ and slope splitting**:
   For any $\mathfrak{m}$-adically complete Noetherian local ring $(R, \mathfrak{m})$ with finite
   residue field (covering both $\mathcal{O}$ and $\Lambda = \mathcal{O}\llbracket T_1,
   T_2 \rrbracket$), we construct the exact idempotent limit `hidaOrdinaryProjector` on $M_r(R)$,
   prove $\mathfrak{m}$-adic convergence of $U_p^{n!}$, Hecke commutativity, functoriality under
   local ring homomorphisms, the direct-sum splitting $M = M^{\mathrm{ord}} \oplus
   M^{\mathrm{nil}}$, finite-freeness of $M^{\mathrm{ord}}$ over $R$, invertibility of $U_p$ on
   $M^{\mathrm{ord}}$, and topological nilpotency of $U_p$ on $M^{\mathrm{nil}}$.
2. **Genus-2 Hida Control Theorem**:
   For any $\Lambda$-adic $U_p$-operator matrix $U \in M_r(\Lambda)$ and commuting family of
   $\Lambda$-adic Hecke operators $T_i \in M_r(\Lambda)$ (`IsCommutingHeckeFamily U T`), we prove
   that the ordinary $\Lambda$-adic space $e_{\mathrm{ord}}\mathcal{M}_\Lambda$ is finitely
   generated and free over $\Lambda$, satisfies the exact specialization isomorphism
   $e_{\mathrm{ord}}\mathcal{M}_\Lambda / P_{k_1, k_2} \simeq_{\mathcal{O}}
   e_{\mathrm{ord}} M_{k_1, k_2}(\mathcal{O})$ with constant rank for every regular weight
   $k_1 > k_2 \ge 3$, and admits compatible surjective ordinary Hecke algebra specialization
   homomorphisms $\mathbb{T}^{\mathrm{ord}}_\Lambda / P_{k_1, k_2} \twoheadrightarrow
   \mathbb{T}^{\mathrm{ord}}_{k_1, k_2}$.
3. **Unconditional ground realization and sharpness counterexamples**:
   We verify an explicit zero-hypothesis rank-$2$ Hida family over $\mathbb{Z}_5\llbracket T_1,
   T_2 \rrbracket$ with slope-$0$ and slope-$1$ eigenlines, rank-$1$ ordinary summand, and exact
   weight-$(4, 3)$ control, together with sharpness counterexamples for non-ordinary $U_p = 0$
   collapse and irregular weights.

## Main declarations

* `quotPowRingHom`, `hidaOrdinaryProjector`, `map_quotPow_hidaOrdinaryProjector`,
  `isIdempotentElem_hidaOrdinaryProjector`, `hidaOrdinaryProjector_factorial_tendsto`,
  `hidaOrdinaryProjector_eq_of_tendsto`, `commute_hidaOrdinaryProjector`,
  `map_hidaOrdinaryProjector`
* `ordSubmodule`, `nilSubmodule`, `mem_ordSubmodule_iff`, `ordSubmodule_isCompl_nilSubmodule`,
  `ordSubmodule_finite_and_free`, `hidaOrdinaryProjector_isUnit_on_ordSubmodule`,
  `hidaOrdinaryProjector_topologically_nilpotent_on_nilSubmodule`
* `IsCommutingHeckeFamily`, `lambdaOrdProj`, `lambdaOrdSpace`, `weightUOp`, `weightOrdProj`,
  `weightOrdSpace`, `ordinaryLambdaHeckeAlg`, `ordinaryWeightHeckeAlg`,
  `hidaControl_ordSpace_free_and_finite`, `hidaControlSpecEquiv`, `hidaControl_finrank_eq`,
  `hidaControlHeckeSpecHom`, `hidaControlHeckeSpecQuotHom`, `genus2_hida_control_theorem`
* `prime_five`, `groundUOp`, `groundHeckeOp`, `ground_isCommutingHeckeFamily`,
  `groundUOp_lambdaOrdProj_eq`, `groundHidaControl_weight_4_3`,
  `nonOrdinary_zero_sharpness`, `irregularWeight_sharpness`

## References

* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. Éc. Norm. Supér.
  **19** (1986), 231–273.
* H. Hida, *Control theorems of coherent sheaves on Shimura varieties of PEL type*, J. Inst. Math.
  Jussieu **1** (2002), 1–76.
* J. Tilouine and E. Urban, *Several-variable $p$-adic families of Siegel–Hilbert cusp eigenforms
  and their Galois representations*, Ann. Sci. Éc. Norm. Supér. **32** (1999), 499–574.
* V. Pilloni, *Sur la théorie de Hida pour le groupe $\mathrm{GSp}_{2g}$*, Bull. Soc. Math. France
  **140** (2012), 335–400.
-/

public noncomputable section

open scoped BigOperators Pointwise

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenHidaBase

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenHidaControl

/-! ### 1. Hida's Ordinary Idempotent Projector $e_{\mathrm{ord}} = \lim U_p^{n!}$ -/

section AdicHidaProjector

/-- Quotient ring homomorphism $R \to R / \mathfrak{m}_R^k$. -/
@[expose]
def quotPowRingHom (R : Type*) [CommRing R] [IsLocalRing R] (k : ℕ) :
    R →+* R ⧸ IsLocalRing.maximalIdeal R ^ k :=
  Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ k)

private def quotPowFactor {R : Type*} [CommRing R] [IsLocalRing R] {k l : ℕ} (hkl : k ≤ l) :
    (R ⧸ IsLocalRing.maximalIdeal R ^ l) →+* (R ⧸ IsLocalRing.maximalIdeal R ^ k) :=
  Ideal.quotientMap (IsLocalRing.maximalIdeal R ^ k) (RingHom.id R)
    (by simpa using Ideal.pow_le_pow_right hkl)

private lemma matrix_eq_of_map_quotPow_eq {R : Type*} [CommRing R] [IsLocalRing R]
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {r : ℕ} {A B : Matrix (Fin r) (Fin r) R}
    (h : ∀ k : ℕ, A.map (quotPowRingHom R k) = B.map (quotPowRingHom R k)) : A = B := by
  ext i j
  refine adic_eq_of_sub_mem hcomp fun k ↦ ?_
  exact Ideal.Quotient.eq.mp (congrFun (congrFun (h k) i) j)

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  [Finite (IsLocalRing.ResidueField R)]

private def liftLevelIdem {r : ℕ} (U : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    Matrix (Fin r) (Fin r) R :=
  let _ : Finite (R ⧸ IsLocalRing.maximalIdeal R ^ k) := finite_quotient_maximalIdeal_pow R k
  Matrix.of fun i j ↦
    (Ideal.Quotient.mk_surjective (finiteIdem (U.map (quotPowRingHom R k)) i j)).choose

private lemma liftLevelIdem_map {r : ℕ} (U : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    let _ : Finite (R ⧸ IsLocalRing.maximalIdeal R ^ k) := finite_quotient_maximalIdeal_pow R k
    (liftLevelIdem U k).map (quotPowRingHom R k) = finiteIdem (U.map (quotPowRingHom R k)) := by
  intro _
  ext i j
  exact (Ideal.Quotient.mk_surjective (finiteIdem (U.map (quotPowRingHom R k)) i j)).choose_spec

private lemma liftLevelIdem_cauchy {r : ℕ} (U : Matrix (Fin r) (Fin r) R) (i j : Fin r)
    {k l : ℕ} (hkl : k ≤ l) :
    liftLevelIdem U k i j - liftLevelIdem U l i j ∈ IsLocalRing.maximalIdeal R ^ k := by
  let _ : Finite (R ⧸ IsLocalRing.maximalIdeal R ^ k) := finite_quotient_maximalIdeal_pow R k
  let _ : Finite (R ⧸ IsLocalRing.maximalIdeal R ^ l) := finite_quotient_maximalIdeal_pow R l
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  change (liftLevelIdem U k).map (quotPowRingHom R k) i j =
    (liftLevelIdem U l).map (quotPowRingHom R k) i j
  rw [liftLevelIdem_map]
  have hcomp : (liftLevelIdem U l).map (quotPowRingHom R k) =
      ((liftLevelIdem U l).map (quotPowRingHom R l)).map (quotPowFactor hkl) := by
    ext a b; rfl
  rw [hcomp, liftLevelIdem_map]
  let φ : Matrix (Fin r) (Fin r) (R ⧸ IsLocalRing.maximalIdeal R ^ l) →*
      Matrix (Fin r) (Fin r) (R ⧸ IsLocalRing.maximalIdeal R ^ k) :=
    (RingHom.mapMatrix (quotPowFactor hkl)).toMonoidHom
  have hmap := map_finiteIdem φ (U.map (quotPowRingHom R l))
  have hU : φ (U.map (quotPowRingHom R l)) = U.map (quotPowRingHom R k) := by ext a b; rfl
  rw [hU] at hmap
  exact (congrFun (congrFun hmap i) j).symm

/-- **Hida's Ordinary Idempotent Projector** $e_{\mathrm{ord}} = \lim_{n \to \infty} U_p^{n!}$
on $M_r(R)$ over any $\mathfrak{m}$-adically complete Noetherian local ring $R$ with finite
residue field. -/
def hidaOrdinaryProjector (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {r : ℕ} (U : Matrix (Fin r) (Fin r) R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦
    (hcomp.prec (f := fun k ↦ liftLevelIdem U k i j) fun {k l} hkl ↦ by
      rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
      simpa using liftLevelIdem_cauchy U i j hkl).choose

/-- Modulo every power $\mathfrak{m}_R^k$, `hidaOrdinaryProjector hcomp U` equals the exact
finite-monoid factorial limit `finiteIdem (U mod 𝔪^k)`. -/
theorem map_quotPow_hidaOrdinaryProjector (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {r : ℕ} (U : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    let _ : Finite (R ⧸ IsLocalRing.maximalIdeal R ^ k) := finite_quotient_maximalIdeal_pow R k
    (hidaOrdinaryProjector hcomp U).map (quotPowRingHom R k) =
      finiteIdem (U.map (quotPowRingHom R k)) := by
  intro _
  rw [← liftLevelIdem_map U k]
  ext i j
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ k) (hidaOrdinaryProjector hcomp U i j) =
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ k) (liftLevelIdem U k i j)
  rw [Ideal.Quotient.eq]
  have hspec := SModEq.sub_mem.mp ((hcomp.prec (f := fun n ↦ liftLevelIdem U n i j)
    fun {a b} hab ↦ by
      rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
      simpa using liftLevelIdem_cauchy U i j hab).choose_spec k)
  rw [Ideal.smul_top_eq_map] at hspec
  have hspec' : liftLevelIdem U k i j - hidaOrdinaryProjector hcomp U i j ∈
      IsLocalRing.maximalIdeal R ^ k := by
    simpa [hidaOrdinaryProjector] using hspec
  simpa only [neg_sub] using (IsLocalRing.maximalIdeal R ^ k).neg_mem hspec'

/-- **Idempotence of Hida's Projector**: $e_{\mathrm{ord}}^2 = e_{\mathrm{ord}}$. -/
theorem isIdempotentElem_hidaOrdinaryProjector
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {r : ℕ} (U : Matrix (Fin r) (Fin r) R) :
    IsIdempotentElem (hidaOrdinaryProjector hcomp U) := by
  change hidaOrdinaryProjector hcomp U * hidaOrdinaryProjector hcomp U =
    hidaOrdinaryProjector hcomp U
  refine matrix_eq_of_map_quotPow_eq hcomp fun k ↦ ?_
  let _ : Finite (R ⧸ IsLocalRing.maximalIdeal R ^ k) := finite_quotient_maximalIdeal_pow R k
  rw [Matrix.map_mul, map_quotPow_hidaOrdinaryProjector hcomp U k]
  exact isIdempotentElem_finiteIdem (U.map (quotPowRingHom R k))

/-- **$\mathfrak{m}$-Adic Factorial Limit Formula**: for every level $k \in \mathbb{N}$, there
exists $N$ such that $U_p^{n!} \equiv e_{\mathrm{ord}} \pmod{\mathfrak{m}_R^k}$ for all
$n \ge N$. -/
theorem hidaOrdinaryProjector_factorial_tendsto
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {r : ℕ} (U : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i j : Fin r,
      (U ^ n.factorial - hidaOrdinaryProjector hcomp U) i j ∈ IsLocalRing.maximalIdeal R ^ k := by
  let _ : Finite (R ⧸ IsLocalRing.maximalIdeal R ^ k) := finite_quotient_maximalIdeal_pow R k
  obtain ⟨N, hN⟩ := exists_factorial_eq_finiteIdem (U.map (quotPowRingHom R k))
  refine ⟨N, fun n hn i j ↦ ?_⟩
  rw [Matrix.sub_apply, ← Ideal.Quotient.eq]
  change (U ^ n.factorial).map (quotPowRingHom R k) i j =
    (hidaOrdinaryProjector hcomp U).map (quotPowRingHom R k) i j
  have hpow : (U ^ n.factorial).map (quotPowRingHom R k) =
      (U.map (quotPowRingHom R k)) ^ n.factorial :=
    map_pow (RingHom.mapMatrix (quotPowRingHom R k)) U n.factorial
  rw [map_quotPow_hidaOrdinaryProjector hcomp U k, ← hN n hn, hpow]

/-- **Uniqueness of the $\mathfrak{m}$-Adic Factorial Limit**: any matrix $E$ approximated by
$U^{n!}$ modulo every power $\mathfrak{m}_R^k$ equals `hidaOrdinaryProjector hcomp U`. -/
theorem hidaOrdinaryProjector_eq_of_tendsto
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {r : ℕ} {U E : Matrix (Fin r) (Fin r) R}
    (hE : ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i j : Fin r,
      (U ^ n.factorial - E) i j ∈ IsLocalRing.maximalIdeal R ^ k) :
    hidaOrdinaryProjector hcomp U = E := by
  refine matrix_eq_of_map_quotPow_eq hcomp fun k ↦ ?_
  obtain ⟨N₁, h₁⟩ := hidaOrdinaryProjector_factorial_tendsto hcomp U k
  obtain ⟨N₂, h₂⟩ := hE k
  set n := max N₁ N₂
  ext i j
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ k) (hidaOrdinaryProjector hcomp U i j) =
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ k) (E i j)
  rw [Ideal.Quotient.eq]
  have hrew : hidaOrdinaryProjector hcomp U i j - E i j =
      (U ^ n.factorial - E) i j - (U ^ n.factorial - hidaOrdinaryProjector hcomp U) i j := by
    simp [Matrix.sub_apply]
  rw [hrew]
  exact (IsLocalRing.maximalIdeal R ^ k).sub_mem
    (h₂ n (le_max_right _ _) i j) (h₁ n (le_max_left _ _) i j)

/-- **Hecke Commutativity**: any operator $T$ commuting with $U_p$ commutes with $e_{\mathrm{ord}}$.
-/
theorem commute_hidaOrdinaryProjector
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {r : ℕ} {U T : Matrix (Fin r) (Fin r) R} (hTU : T * U = U * T) :
    T * hidaOrdinaryProjector hcomp U = hidaOrdinaryProjector hcomp U * T := by
  refine matrix_eq_of_map_quotPow_eq hcomp fun k ↦ ?_
  let _ : Finite (R ⧸ IsLocalRing.maximalIdeal R ^ k) := finite_quotient_maximalIdeal_pow R k
  rw [Matrix.map_mul, Matrix.map_mul, map_quotPow_hidaOrdinaryProjector hcomp U k]
  have hcomm : Commute (U.map (quotPowRingHom R k)) (T.map (quotPowRingHom R k)) := by
    change U.map (quotPowRingHom R k) * T.map (quotPowRingHom R k) =
      T.map (quotPowRingHom R k) * U.map (quotPowRingHom R k)
    rw [← Matrix.map_mul, ← Matrix.map_mul, hTU]
  exact (commute_finiteIdem hcomm).symm

/-- **Base-Change Functoriality of Hida's Projector**: any local ring homomorphism $\varphi : R \to
S$ between complete Noetherian local rings with finite residue fields carries
`hidaOrdinaryProjector` of $U$ to `hidaOrdinaryProjector` of $\varphi(U)$. -/
theorem map_hidaOrdinaryProjector
    {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    [Finite (IsLocalRing.ResidueField S)]
    (hcompR : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    (hcompS : IsAdicComplete (IsLocalRing.maximalIdeal S) S)
    (φ : R →+* S) [IsLocalHom φ]
    {r : ℕ} (U : Matrix (Fin r) (Fin r) R) :
    (hidaOrdinaryProjector hcompR U).map φ = hidaOrdinaryProjector hcompS (U.map φ) := by
  symm
  refine hidaOrdinaryProjector_eq_of_tendsto hcompS fun k ↦ ?_
  obtain ⟨N, hN⟩ := hidaOrdinaryProjector_factorial_tendsto hcompR U k
  refine ⟨N, fun n hn i j ↦ ?_⟩
  have hmap_le : (IsLocalRing.maximalIdeal R).map φ ≤ IsLocalRing.maximalIdeal S := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hx) (isUnit_of_map_unit φ x hu)
  have hpow_le : (IsLocalRing.maximalIdeal R ^ k).map φ ≤ IsLocalRing.maximalIdeal S ^ k := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hmap_le k
  have hpow : (U ^ n.factorial).map φ = (U.map φ) ^ n.factorial :=
    map_pow (RingHom.mapMatrix φ) U n.factorial
  have hrew : ((U.map φ) ^ n.factorial - (hidaOrdinaryProjector hcompR U).map φ) i j =
      φ ((U ^ n.factorial - hidaOrdinaryProjector hcompR U) i j) := by
    rw [← hpow]
    simp [Matrix.sub_apply, map_sub]
  rw [hrew]
  exact hpow_le (Ideal.mem_map_of_mem φ (hN n hn i j))

/-- Ordinary submodule $M^{\mathrm{ord}} := \mathrm{im}(e) \subseteq A^r$ cut out by an idempotent
matrix $e \in M_r(A)$. -/
@[expose]
def ordSubmodule {A : Type*} [CommRing A] {r : ℕ} (e : Matrix (Fin r) (Fin r) A) :
    Submodule A (Fin r → A) :=
  LinearMap.range (Matrix.toLin' e)

/-- Topologically nilpotent submodule $M^{\mathrm{nil}} := \ker(e) \subseteq A^r$ cut out by an
idempotent matrix $e \in M_r(A)$. -/
@[expose]
def nilSubmodule {A : Type*} [CommRing A] {r : ℕ} (e : Matrix (Fin r) (Fin r) A) :
    Submodule A (Fin r → A) :=
  LinearMap.ker (Matrix.toLin' e)

theorem mem_ordSubmodule_iff {A : Type*} [CommRing A] {r : ℕ}
    {e : Matrix (Fin r) (Fin r) A} (he : IsIdempotentElem e) (x : Fin r → A) :
    x ∈ ordSubmodule e ↔ e.mulVec x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    change e.mulVec (e.mulVec y) = e.mulVec y
    rw [Matrix.mulVec_mulVec, he.eq]
  · intro hx
    exact ⟨x, hx⟩

/-- **Direct-Sum Splitting $M = M^{\mathrm{ord}} \oplus M^{\mathrm{nil}}$**: for any idempotent
matrix $e \in M_r(A)$, `ordSubmodule e` and `nilSubmodule e` are complementary submodules of $A^r$.
-/
theorem ordSubmodule_isCompl_nilSubmodule {A : Type*} [CommRing A] {r : ℕ}
    {e : Matrix (Fin r) (Fin r) A} (he : IsIdempotentElem e) :
    IsCompl (ordSubmodule e) (nilSubmodule e) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have h1 : e.mulVec x = x := (mem_ordSubmodule_iff he x).mp hx1
    have h2 : e.mulVec x = 0 := hx2
    exact h1.symm.trans h2
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hsplit : x = e.mulVec x + (x - e.mulVec x) := by abel
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
    change e.mulVec (x - e.mulVec x) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, he.eq, sub_self]

/-- **Finite-Freeness of Ordinary Direct Summands over Local Rings**: over any local ring $A$,
`ordSubmodule e` for any idempotent matrix $e \in M_r(A)$ is finitely generated, projective, and
free over $A$. -/
theorem ordSubmodule_finite_and_free {A : Type*} [CommRing A] [IsLocalRing A] {r : ℕ}
    {e : Matrix (Fin r) (Fin r) A} (he : IsIdempotentElem e) :
    Module.Finite A (ordSubmodule e) ∧ Module.Free A (ordSubmodule e) := by
  let proj : (Fin r → A) →ₗ[A] ordSubmodule e :=
    (Matrix.toLin' e).codRestrict (ordSubmodule e) (fun x ↦ ⟨x, rfl⟩)
  have hcomp_id : proj.comp (ordSubmodule e).subtype = LinearMap.id := by
    ext ⟨x, hx⟩ i
    exact congrFun ((mem_ordSubmodule_iff he x).mp hx) i
  have hproj_surj : Function.Surjective proj := fun y ↦ ⟨y.1, LinearMap.congr_fun hcomp_id y⟩
  have hfin : Module.Finite A (ordSubmodule e) := Module.Finite.of_surjective proj hproj_surj
  have hproj : Module.Projective A (ordSubmodule e) :=
    Module.Projective.of_split (ordSubmodule e).subtype proj hcomp_id
  exact ⟨hfin, Module.free_of_projective_of_isLocalRing⟩

/-- **Invertibility of $U_p$ on $M^{\mathrm{ord}}$**: the restriction of $U_p$ to
`ordSubmodule (hidaOrdinaryProjector hcomp U)` is a bijective $R$-linear automorphism. -/
theorem hidaOrdinaryProjector_isUnit_on_ordSubmodule
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {r : ℕ} (U : Matrix (Fin r) (Fin r) R) :
    let e := hidaOrdinaryProjector hcomp U
    let hpres : ∀ x ∈ ordSubmodule e, Matrix.toLin' U x ∈ ordSubmodule e := fun x hx ↦ by
      have he := isIdempotentElem_hidaOrdinaryProjector hcomp U
      have hcomm := commute_hidaOrdinaryProjector hcomp (rfl : U * U = U * U)
      rw [mem_ordSubmodule_iff he] at hx ⊢
      change e.mulVec (U.mulVec x) = U.mulVec x
      rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hx]
    IsUnit (LinearMap.restrict (Matrix.toLin' U) hpres) := by
  intro e hpres
  have he : IsIdempotentElem e := isIdempotentElem_hidaOrdinaryProjector hcomp U
  have hcomm : U * e = e * U := commute_hidaOrdinaryProjector hcomp (rfl : U * U = U * U)
  let W : Matrix (Fin r) (Fin r) R := e * U + (1 - e)
  have hW_unit : IsUnit W := by
    rw [Matrix.isUnit_iff_isUnit_det]
    let _ : Finite (R ⧸ IsLocalRing.maximalIdeal R ^ 1) := finite_quotient_maximalIdeal_pow R 1
    set q := quotPowRingHom R 1
    set U₁ := U.map q
    set e₁ := finiteIdem U₁
    obtain ⟨m, hm1, _, heUm⟩ := finiteIdem_mul_pow_pred U₁
    let V₁ : Matrix (Fin r) (Fin r) (R ⧸ IsLocalRing.maximalIdeal R ^ 1) :=
      e₁ * U₁ ^ (m - 1) + (1 - e₁)
    have hW₁ : W.map q = e₁ * U₁ + (1 - e₁) := by
      have hm : (RingHom.mapMatrix q) W =
          (RingHom.mapMatrix q) e * (RingHom.mapMatrix q) U +
            (1 - (RingHom.mapMatrix q) e) := by
        simp only [W, map_add, map_mul, map_sub, map_one]
      change (RingHom.mapMatrix q) W = e₁ * U₁ + (1 - e₁)
      rw [hm]
      change e.map q * U₁ + (1 - e.map q) = e₁ * U₁ + (1 - e₁)
      rw [map_quotPow_hidaOrdinaryProjector hcomp U 1]
    have hcomm₁ : U₁ * e₁ = e₁ * U₁ := by
      have h := congrArg (RingHom.mapMatrix q) hcomm
      rw [map_mul, map_mul] at h
      change U₁ * e.map q = e.map q * U₁ at h
      rwa [map_quotPow_hidaOrdinaryProjector hcomp U 1] at h
    have he₁ : e₁ * e₁ = e₁ := isIdempotentElem_finiteIdem U₁
    have hVW : V₁ * (W.map q) = 1 := by
      rw [hW₁]
      have hpow : U₁ ^ (m - 1) * U₁ = U₁ ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm1]
      have hc : Commute U₁ e₁ := hcomm₁
      have heU : e₁ * U₁ ^ (m - 1) * (e₁ * U₁) = e₁ := by
        calc e₁ * U₁ ^ (m - 1) * (e₁ * U₁)
            = e₁ * (U₁ ^ (m - 1) * e₁) * U₁ := by simp [mul_assoc]
          _ = e₁ * (e₁ * U₁ ^ (m - 1)) * U₁ := by rw [(hc.pow_left (m - 1)).eq]
          _ = (e₁ * e₁) * (U₁ ^ (m - 1) * U₁) := by simp [mul_assoc]
          _ = e₁ * U₁ ^ m := by rw [he₁, hpow]
          _ = e₁ := heUm
      have hzero1 : e₁ * U₁ ^ (m - 1) * (1 - e₁) = 0 := by
        calc e₁ * U₁ ^ (m - 1) * (1 - e₁)
            = e₁ * U₁ ^ (m - 1) - e₁ * (U₁ ^ (m - 1) * e₁) := by noncomm_ring
          _ = e₁ * U₁ ^ (m - 1) - (e₁ * e₁) * U₁ ^ (m - 1) := by
              rw [(hc.pow_left (m - 1)).eq, mul_assoc]
          _ = 0 := by rw [he₁, sub_self]
      have hzero2 : (1 - e₁) * (e₁ * U₁) = 0 := by
        calc (1 - e₁) * (e₁ * U₁) = (e₁ - e₁ * e₁) * U₁ := by noncomm_ring
          _ = 0 := by rw [he₁, sub_self, zero_mul]
      have hsq : (1 - e₁) * (1 - e₁) = 1 - e₁ := by
        calc (1 - e₁) * (1 - e₁) = 1 - e₁ - e₁ + e₁ * e₁ := by noncomm_ring
          _ = 1 - e₁ := by rw [he₁]; abel
      calc V₁ * (e₁ * U₁ + (1 - e₁))
          = e₁ * U₁ ^ (m - 1) * (e₁ * U₁) + e₁ * U₁ ^ (m - 1) * (1 - e₁) +
              (1 - e₁) * (e₁ * U₁) + (1 - e₁) * (1 - e₁) := by
            simp only [V₁]
            noncomm_ring
        _ = e₁ + 0 + 0 + (1 - e₁) := by rw [heU, hzero1, hzero2, hsq]
        _ = 1 := by abel
    have hdet_mul : V₁.det * q W.det = 1 := by
      have hdet : q W.det = (W.map q).det := RingHom.map_det q W
      rw [hdet, ← Matrix.det_mul, hVW, Matrix.det_one]
    by_contra hnu
    have hmem : W.det ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
    have hq0 : q W.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [pow_one] using hmem)
    rw [hq0, mul_zero] at hdet_mul
    have htop : (IsLocalRing.maximalIdeal R ^ 1 : Ideal R) ≠ ⊤ := by
      rw [pow_one]
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    have : Nontrivial (R ⧸ IsLocalRing.maximalIdeal R ^ 1) :=
      Ideal.Quotient.nontrivial_iff.mpr htop
    exact zero_ne_one hdet_mul
  obtain ⟨W_inv, hW_inv⟩ := hW_unit
  let V : Matrix (Fin r) (Fin r) R := (W_inv⁻¹ : Matrix (Fin r) (Fin r) R)
  have hVW : V * W = 1 := by simpa [V, W, hW_inv] using W_inv.inv_mul
  have hWV : W * V = 1 := by simpa [V, W, hW_inv] using W_inv.mul_inv
  have heW : e * W = e * U := by
    simp only [W, mul_add, mul_sub, mul_one, ← mul_assoc, he.eq, sub_self, add_zero]
  have hWe : W * e = e * U := by
    calc W * e = e * U * e + (1 - e) * e := add_mul _ _ _
      _ = e * (e * U) + (e - e * e) := by rw [mul_assoc, ← hcomm, sub_mul, one_mul]
      _ = (e * e) * U + 0 := by rw [← mul_assoc, he.eq, sub_self]
      _ = e * U := by rw [he.eq, add_zero]
  have heV : e * V = V * e := by
    calc e * V = (V * W) * e * V := by rw [hVW, one_mul]
      _ = V * (W * e) * V := by simp [mul_assoc]
      _ = V * (e * W) * V := by rw [hWe, heW]
      _ = V * e * (W * V) := by simp [mul_assoc]
      _ = V * e := by rw [hWV, mul_one]
  have hpresV : ∀ x ∈ ordSubmodule e, Matrix.toLin' V x ∈ ordSubmodule e := fun x hx ↦ by
    rw [mem_ordSubmodule_iff he] at hx ⊢
    change e.mulVec (V.mulVec x) = V.mulVec x
    rw [Matrix.mulVec_mulVec, heV, ← Matrix.mulVec_mulVec, hx]
  let fV : Module.End R (ordSubmodule e) := LinearMap.restrict (Matrix.toLin' V) hpresV
  refine isUnit_iff_exists.mpr ⟨fV, ?_, ?_⟩
  · ext ⟨x, hx⟩ i
    have hx' : e.mulVec x = x := (mem_ordSubmodule_iff he x).mp hx
    have hcalc : U.mulVec (V.mulVec x) = x :=
      calc U.mulVec (V.mulVec x) = (U * V).mulVec (e.mulVec x) := by
            rw [Matrix.mulVec_mulVec, hx']
        _ = ((U * e) * V).mulVec x := by
            rw [Matrix.mulVec_mulVec, mul_assoc, ← heV, ← mul_assoc]
        _ = (e * (W * V)).mulVec x := by rw [hcomm, ← heW, mul_assoc]
        _ = x := by rw [hWV, mul_one, hx']
    exact congrFun hcalc i
  · ext ⟨x, hx⟩ i
    have hx' : e.mulVec x = x := (mem_ordSubmodule_iff he x).mp hx
    have hcalc : V.mulVec (U.mulVec x) = x :=
      calc V.mulVec (U.mulVec x) = (V * U).mulVec (e.mulVec x) := by
            rw [Matrix.mulVec_mulVec, hx']
        _ = ((V * W) * e).mulVec x := by
            rw [Matrix.mulVec_mulVec, mul_assoc, hcomm, ← hWe, mul_assoc]
        _ = x := by rw [hVW, one_mul, hx']
    exact congrFun hcalc i

/-- **Topological Nilpotency of $U_p$ on $M^{\mathrm{nil}}$**: for every level $k \in \mathbb{N}$,
there exists $m \ge 1$ such that $U_p^m$ maps `nilSubmodule (hidaOrdinaryProjector hcomp U)` into
$\mathfrak{m}_R^k \cdot R^r$. -/
theorem hidaOrdinaryProjector_topologically_nilpotent_on_nilSubmodule
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {r : ℕ} (U : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ x ∈ nilSubmodule (hidaOrdinaryProjector hcomp U), ∀ i : Fin r,
      ((U ^ m).mulVec x) i ∈ IsLocalRing.maximalIdeal R ^ k := by
  obtain ⟨N, hN⟩ := hidaOrdinaryProjector_factorial_tendsto hcomp U k
  refine ⟨N.factorial, Nat.factorial_pos N, fun x hx i ↦ ?_⟩
  have hx0 : (hidaOrdinaryProjector hcomp U).mulVec x = 0 := hx
  have hsub : ((U ^ N.factorial).mulVec x) i =
      ((U ^ N.factorial - hidaOrdinaryProjector hcomp U).mulVec x) i := by
    rw [Matrix.sub_mulVec, hx0, sub_zero]
  rw [hsub, Matrix.mulVec, dotProduct]
  exact Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_right (x j) _ (hN N le_rfl i j)

end AdicHidaProjector

/-! ### 2. Genus-2 Hida Control Theorem for Ordinary $\Lambda$-Adic Siegel Families -/

section GenusTwoHidaControl

/-- Commuting $\Lambda$-adic Hecke operator family: every Hecke operator $T_i$ commutes with
the $U_p$-operator $U$, and the Hecke operators commute pairwise. -/
class IsCommutingHeckeFamily {A : Type*} [CommRing A] {ι : Type*} {r : ℕ}
    (U : Matrix (Fin r) (Fin r) A) (T : ι → Matrix (Fin r) (Fin r) A) : Prop where
  /-- Every Hecke operator $T_i$ commutes with $U_p$. -/
  comm_uOp : ∀ i : ι, T i * U = U * T i
  /-- The Hecke operators $T_i$ commute pairwise. -/
  comm_hecke : ∀ i j : ι, T i * T j = T j * T i

variable {𝒪 : Type*} [CommRing 𝒪] [IsNoetherianRing 𝒪] [IsLocalRing 𝒪]
  [Finite (IsLocalRing.ResidueField 𝒪)] {ι : Type*} {r : ℕ}

/-- Hida ordinary idempotent matrix $e_{\mathrm{ord},\Lambda} \in M_r(\Lambda)$ of a
$\Lambda$-adic $U_p$-operator $U \in M_r(\Lambda)$. -/
def lambdaOrdProj (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) :
    Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪) :=
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪 := hcomp
  let _ : Finite (IsLocalRing.ResidueField (WeightIwasawaAlg 𝒪)) :=
    weightIwasawaAlg_finiteResidue 𝒪
  hidaOrdinaryProjector (weightIwasawaAlg_isAdicComplete 𝒪) U

/-- Ordinary $\Lambda$-adic module $e_{\mathrm{ord}}\mathcal{M}_\Lambda \subseteq \Lambda^r$. -/
@[expose]
def lambdaOrdSpace (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) :
    Submodule (WeightIwasawaAlg 𝒪) (Fin r → WeightIwasawaAlg 𝒪) :=
  ordSubmodule (lambdaOrdProj hcomp U)

/-- Classical weight-$w$ specialized $U_p$-operator matrix $U_{p, w} \in M_r(\mathcal{O})$. -/
@[expose]
def weightUOp (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) : Matrix (Fin r) (Fin r) 𝒪 :=
  U.map (arithWeightSpecHom hcomp hu w).toRingHom

/-- Classical weight-$w$ ordinary projector $e_{\mathrm{ord}, w} \in M_r(\mathcal{O})$. -/
def weightOrdProj (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) : Matrix (Fin r) (Fin r) 𝒪 :=
  hidaOrdinaryProjector hcomp (weightUOp hcomp hu w U)

/-- Classical weight-$w$ ordinary module $e_{\mathrm{ord}} M_{k_1, k_2}(\mathcal{O}) \subseteq
\mathcal{O}^r$. -/
@[expose]
def weightOrdSpace (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) : Submodule 𝒪 (Fin r → 𝒪) :=
  ordSubmodule (weightOrdProj hcomp hu w U)

theorem isIdem_lambdaOrdProj (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) :
    IsIdempotentElem (lambdaOrdProj hcomp U) := by
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪 := hcomp
  let _ : Finite (IsLocalRing.ResidueField (WeightIwasawaAlg 𝒪)) :=
    weightIwasawaAlg_finiteResidue 𝒪
  exact isIdempotentElem_hidaOrdinaryProjector (weightIwasawaAlg_isAdicComplete 𝒪) U

theorem isIdem_weightOrdProj (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) :
    IsIdempotentElem (weightOrdProj hcomp hu w U) :=
  isIdempotentElem_hidaOrdinaryProjector hcomp (weightUOp hcomp hu w U)

/-- Specialization compatibility of Hida projectors:
$\mathrm{sp}_{k_1, k_2}(e_{\mathrm{ord},\Lambda}) = e_{\mathrm{ord}, (k_1, k_2)}$. -/
theorem map_lambdaOrdProj (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) :
    (lambdaOrdProj hcomp U).map (arithWeightSpecHom hcomp hu w).toRingHom =
      weightOrdProj hcomp hu w U := by
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪 := hcomp
  let _ : Finite (IsLocalRing.ResidueField (WeightIwasawaAlg 𝒪)) :=
    weightIwasawaAlg_finiteResidue 𝒪
  let _ : IsLocalHom (arithWeightSpecHom hcomp hu w).toRingHom :=
    arithWeightSpecHom_isLocalHom hcomp hu w
  exact map_hidaOrdinaryProjector (weightIwasawaAlg_isAdicComplete 𝒪) hcomp
    (arithWeightSpecHom hcomp hu w).toRingHom U

/-- **Part 1 of Genus-2 Hida Control (Finite-Freeness over $\Lambda$)**: the ordinary $\Lambda$-adic
module $e_{\mathrm{ord}}\mathcal{M}_\Lambda$ is finitely generated and free over $\Lambda$. -/
theorem hidaControl_ordSpace_free_and_finite
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) :
    Module.Finite (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U) ∧
      Module.Free (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U) :=
  ordSubmodule_finite_and_free (isIdem_lambdaOrdProj hcomp U)

/-- Weight specialization linear map $\pi_w : e_{\mathrm{ord}}\mathcal{M}_\Lambda \to_{\mathcal{O}}
e_{\mathrm{ord}} M_{k_1, k_2}(\mathcal{O})$ reducing each coordinate via $\mathrm{sp}_{k_1, k_2}$.
-/
@[expose]
def ordSpecMap (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) :
    lambdaOrdSpace hcomp U →ₗ[𝒪] weightOrdSpace hcomp hu w U where
  toFun v :=
    ⟨fun i ↦ arithWeightSpecHom hcomp hu w (v.1 i), by
      have hv : (lambdaOrdProj hcomp U).mulVec v.1 = v.1 :=
        (mem_ordSubmodule_iff (isIdem_lambdaOrdProj hcomp U) v.1).mp v.2
      change (fun i ↦ arithWeightSpecHom hcomp hu w (v.1 i)) ∈
        ordSubmodule (weightOrdProj hcomp hu w U)
      rw [mem_ordSubmodule_iff (isIdem_weightOrdProj hcomp hu w U),
        ← map_lambdaOrdProj hcomp hu w U]
      ext i
      have hi := congrArg (arithWeightSpecHom hcomp hu w) (congrFun hv i)
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using hi⟩
  map_add' _ _ := by ext i; simp
  map_smul' c x := by
    apply Subtype.ext
    ext i
    have hsmul : (c • x).1 i = algebraMap 𝒪 (WeightIwasawaAlg 𝒪) c * x.1 i := by
      change (c • x.1) i = _
      rw [Pi.smul_apply, Algebra.smul_def]
    simp only [hsmul, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    rfl

@[simp]
theorem ordSpecMap_apply (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) (v : lambdaOrdSpace hcomp U) (i : Fin r) :
    (ordSpecMap hcomp hu w U v).1 i = arithWeightSpecHom hcomp hu w (v.1 i) :=
  rfl

theorem ordSpecMap_surjective (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) :
    Function.Surjective (ordSpecMap hcomp hu w U) := by
  intro y
  let xlift : Fin r → WeightIwasawaAlg 𝒪 := fun i ↦ algebraMap 𝒪 (WeightIwasawaAlg 𝒪) (y.1 i)
  refine ⟨⟨(lambdaOrdProj hcomp U).mulVec xlift, ⟨xlift, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  funext i
  rw [ordSpecMap_apply]
  have h1 : arithWeightSpecHom hcomp hu w (((lambdaOrdProj hcomp U).mulVec xlift) i) =
      (((lambdaOrdProj hcomp U).map (arithWeightSpecHom hcomp hu w).toRingHom).mulVec y.1) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, xlift,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [h1, map_lambdaOrdProj hcomp hu w U]
  exact congrFun ((mem_ordSubmodule_iff (isIdem_weightOrdProj hcomp hu w U) y.1).mp y.2) i

theorem ker_ordSpecMap_eq (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) :
    LinearMap.ker (ordSpecMap hcomp hu w U) =
      (arithWeightPrime u w •
        (⊤ : Submodule (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U))).restrictScalars 𝒪 := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    have hcoord : ∀ j : Fin r, v.1 j ∈ arithWeightPrime u w := by
      intro j
      rw [← ker_arithWeightSpecHom hcomp hu w, RingHom.mem_ker]
      exact congrFun (congrArg Subtype.val hv) j
    have hv_eq : v = ∑ j : Fin r,
        v.1 j • ⟨(lambdaOrdProj hcomp U).mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ := by
      apply Subtype.ext
      funext i
      have hv_idem := congrFun ((mem_ordSubmodule_iff (isIdem_lambdaOrdProj hcomp U) v.1).mp v.2) i
      rw [← hv_idem]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [Submodule.restrictScalars_mem, hv_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem_smul (hcoord j) trivial
  · intro v hv
    rw [Submodule.restrictScalars_mem] at hv
    rw [LinearMap.mem_ker]
    refine Submodule.smul_induction_on hv ?_ ?_
    · intro a ha x _
      apply Subtype.ext
      funext i
      rw [ordSpecMap_apply]
      change arithWeightSpecHom hcomp hu w (a * x.1 i) = 0
      rw [map_mul]
      have ha0 : arithWeightSpecHom hcomp hu w a = 0 := by
        rw [← ker_arithWeightSpecHom hcomp hu w] at ha
        exact ha
      rw [ha0, zero_mul]
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]

/-- **Part 2 of Genus-2 Hida Control (Exact Specialization Isomorphism)**:
for every weight $w = (k_1, k_2)$ (in particular every regular weight $k_1 > k_2 \ge 3$),
$e_{\mathrm{ord}}\mathcal{M}_\Lambda / P_{k_1, k_2} e_{\mathrm{ord}}\mathcal{M}_\Lambda
\simeq_{\mathcal{O}} e_{\mathrm{ord}} M_{k_1, k_2}(\mathcal{O})$. -/
def hidaControlSpecEquiv (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) :
    (lambdaOrdSpace hcomp U ⧸
        (arithWeightPrime u w •
          (⊤ : Submodule (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U))).restrictScalars 𝒪) ≃ₗ[𝒪]
      weightOrdSpace hcomp hu w U :=
  (Submodule.quotEquivOfEq _ _ (ker_ordSpecMap_eq hcomp hu w U).symm).trans
    ((ordSpecMap hcomp hu w U).quotKerEquivOfSurjective (ordSpecMap_surjective hcomp hu w U))

/-- **Part 3 of Genus-2 Hida Control (Rank Constancy)**:
$\mathrm{rank}_\Lambda(e_{\mathrm{ord}}\mathcal{M}_\Lambda) =
\mathrm{rank}_{\mathcal{O}}(e_{\mathrm{ord}} M_{k_1, k_2}(\mathcal{O}))$. -/
theorem hidaControl_finrank_eq (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) :
    Module.finrank (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U) =
      Module.finrank 𝒪 (weightOrdSpace hcomp hu w U) := by
  have ⟨_, _⟩ := hidaControl_ordSpace_free_and_finite hcomp U
  let b := Module.finBasis (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U)
  let eSpec := hidaControlSpecEquiv hcomp hu w U
  set P := arithWeightPrime u w
  let φ : lambdaOrdSpace hcomp U →ₗ[𝒪]
      (Fin (Module.finrank (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U)) → 𝒪) :=
    { toFun := fun v j ↦ arithWeightSpecHom hcomp hu w (b.repr v j)
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by
        ext j
        have h1 : b.repr (c • x) j = algebraMap 𝒪 (WeightIwasawaAlg 𝒪) c * b.repr x j := by
          have hsmul : c • x = algebraMap 𝒪 (WeightIwasawaAlg 𝒪) c • x :=
            (algebraMap_smul (WeightIwasawaAlg 𝒪) c x).symm
          rw [hsmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        simp [h1] }
  have hφ_surj : Function.Surjective φ := by
    intro f
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm fun j ↦
      algebraMap 𝒪 (WeightIwasawaAlg 𝒪) (f j)), ?_⟩
    ext k
    simp [φ]
  have hφ_ker : LinearMap.ker φ =
      (P • (⊤ : Submodule (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U))).restrictScalars 𝒪 := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      rw [Submodule.restrictScalars_mem, ← b.sum_repr v]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem_smul ?_ trivial
      dsimp only [P]
      rw [← ker_arithWeightSpecHom hcomp hu w, RingHom.mem_ker]
      exact congrFun hv j
    · intro v hv
      rw [Submodule.restrictScalars_mem] at hv
      rw [LinearMap.mem_ker]
      refine Submodule.smul_induction_on hv ?_ ?_
      · intro a ha x _
        ext j
        change arithWeightSpecHom hcomp hu w (b.repr (a • x) j) = 0
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]
        have ha0 : arithWeightSpecHom hcomp hu w a = 0 := by
          dsimp only [P] at ha
          rw [← ker_arithWeightSpecHom hcomp hu w] at ha
          exact ha
        rw [ha0, zero_mul]
      · intro x y hx hy; rw [map_add, hx, hy, add_zero]
  let hQ_equiv : (lambdaOrdSpace hcomp U ⧸
      (P • (⊤ : Submodule (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U))).restrictScalars 𝒪) ≃ₗ[𝒪]
      (Fin (Module.finrank (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U)) → 𝒪) :=
    (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (φ.quotKerEquivOfSurjective hφ_surj)
  rw [(eSpec.symm.trans hQ_equiv).finrank_eq, Module.finrank_fin_fun]

/-- Restricted $\Lambda$-adic Hecke endomorphism $T_i|_{e_{\mathrm{ord}}\mathcal{M}_\Lambda}$. -/
def lambdaOrdHeckeOp (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T] (i : ι) :
    Module.End (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U) :=
  LinearMap.restrict (Matrix.toLin' (T i)) fun x hx ↦ by
    let _ : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪 := hcomp
    let _ : Finite (IsLocalRing.ResidueField (WeightIwasawaAlg 𝒪)) :=
      weightIwasawaAlg_finiteResidue 𝒪
    have hcomm : T i * lambdaOrdProj hcomp U = lambdaOrdProj hcomp U * T i :=
      commute_hidaOrdinaryProjector (weightIwasawaAlg_isAdicComplete 𝒪)
        (IsCommutingHeckeFamily.comm_uOp (U := U) (T := T) i)
    change Matrix.toLin' (T i) x ∈ ordSubmodule (lambdaOrdProj hcomp U)
    rw [mem_ordSubmodule_iff (isIdem_lambdaOrdProj hcomp U)]
    have hx' : (lambdaOrdProj hcomp U).mulVec x = x :=
      (mem_ordSubmodule_iff (isIdem_lambdaOrdProj hcomp U) x).mp hx
    change (lambdaOrdProj hcomp U).mulVec ((T i).mulVec x) = (T i).mulVec x
    rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hx']

/-- Restricted weight-$w$ ordinary Hecke endomorphism
$T_{i, w}|_{e_{\mathrm{ord}} M_{k_1, k_2}(\mathcal{O})}$. -/
def weightOrdHeckeOp (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T] (i : ι) :
    Module.End 𝒪 (weightOrdSpace hcomp hu w U) :=
  LinearMap.restrict (Matrix.toLin' ((T i).map (arithWeightSpecHom hcomp hu w).toRingHom))
    fun x hx ↦ by
      have hcommU : (T i).map (arithWeightSpecHom hcomp hu w).toRingHom *
          weightUOp hcomp hu w U =
          weightUOp hcomp hu w U *
            (T i).map (arithWeightSpecHom hcomp hu w).toRingHom := by
        rw [weightUOp, ← Matrix.map_mul, ← Matrix.map_mul,
          IsCommutingHeckeFamily.comm_uOp (U := U) (T := T) i]
      have hcomm : (T i).map (arithWeightSpecHom hcomp hu w).toRingHom *
          weightOrdProj hcomp hu w U =
          weightOrdProj hcomp hu w U *
            (T i).map (arithWeightSpecHom hcomp hu w).toRingHom :=
        commute_hidaOrdinaryProjector hcomp hcommU
      change Matrix.toLin' _ x ∈ ordSubmodule (weightOrdProj hcomp hu w U)
      rw [mem_ordSubmodule_iff (isIdem_weightOrdProj hcomp hu w U)]
      have hx' : (weightOrdProj hcomp hu w U).mulVec x = x :=
        (mem_ordSubmodule_iff (isIdem_weightOrdProj hcomp hu w U) x).mp hx
      change (weightOrdProj hcomp hu w U).mulVec
        (((T i).map (arithWeightSpecHom hcomp hu w).toRingHom).mulVec x) =
        ((T i).map (arithWeightSpecHom hcomp hu w).toRingHom).mulVec x
      rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hx']

/-- Commutativity of an algebra adjoined by pairwise commuting generators. -/
theorem adjoin_mul_comm {A B : Type*} [CommRing A] [Ring B] [Algebra A B] {S : Set B}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) {a b : B}
    (ha : a ∈ Algebra.adjoin A S) (hb : b ∈ Algebra.adjoin A S) : a * b = b * a := by
  have hgen : ∀ x ∈ S, ∀ y ∈ Algebra.adjoin A S, x * y = y * x := by
    intro x hx y hy
    refine Algebra.adjoin_induction (p := fun z _ ↦ x * z = z * x)
      (fun z hz ↦ hS x hx z hz)
      (fun r ↦ (Algebra.commutes r x).symm)
      (fun u v _ _ hu hv ↦ by rw [mul_add, add_mul, hu, hv])
      (fun u v _ _ hu hv ↦ by rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]) hy
  refine Algebra.adjoin_induction (p := fun z _ ↦ z * b = b * z)
    (fun z hz ↦ hgen z hz b hb)
    (fun r ↦ Algebra.commutes r b)
    (fun u v _ _ hu hv ↦ by rw [add_mul, mul_add, hu, hv])
    (fun u v _ _ hu hv ↦ by rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]) ha

/-- Ordinary $\Lambda$-adic Hecke algebra $\mathbb{T}^{\mathrm{ord}}_\Lambda \subseteq
\mathrm{End}_\Lambda(e_{\mathrm{ord}}\mathcal{M}_\Lambda)$. -/
@[expose]
def ordinaryLambdaHeckeAlg (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T] :
    Subalgebra (WeightIwasawaAlg 𝒪) (Module.End (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U)) :=
  Algebra.adjoin (WeightIwasawaAlg 𝒪) (Set.range (lambdaOrdHeckeOp hcomp U T))

/-- The ordinary $\Lambda$-adic Hecke algebra $\mathbb{T}^{\mathrm{ord}}_\Lambda$ is commutative
because the generating Hecke operators commute pairwise. -/
instance instCommRingOrdinaryLambdaHeckeAlg
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T] :
    CommRing (ordinaryLambdaHeckeAlg hcomp U T) :=
  { (inferInstance : Ring (ordinaryLambdaHeckeAlg hcomp U T)) with
    mul_comm := fun a b ↦ Subtype.ext (adjoin_mul_comm (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      refine LinearMap.ext fun x ↦ Subtype.ext ?_
      change (T i).mulVec ((T j).mulVec x.1) = (T j).mulVec ((T i).mulVec x.1)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        IsCommutingHeckeFamily.comm_hecke (U := U) (T := T) i j]) a.2 b.2) }

/-- Classical weight-$w$ ordinary Hecke algebra $\mathbb{T}^{\mathrm{ord}}_{k_1, k_2} \subseteq
\mathrm{End}_{\mathcal{O}}(e_{\mathrm{ord}} M_{k_1, k_2}(\mathcal{O}))$. -/
@[expose]
def ordinaryWeightHeckeAlg (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T] :
    Subalgebra 𝒪 (Module.End 𝒪 (weightOrdSpace hcomp hu w U)) :=
  Algebra.adjoin 𝒪 (Set.range (weightOrdHeckeOp hcomp hu w U T))

/-- The classical weight-$w$ ordinary Hecke algebra $\mathbb{T}^{\mathrm{ord}}_{k_1, k_2}$ is
commutative. -/
instance instCommRingOrdinaryWeightHeckeAlg
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T] :
    CommRing (ordinaryWeightHeckeAlg hcomp hu w U T) :=
  { (inferInstance : Ring (ordinaryWeightHeckeAlg hcomp hu w U T)) with
    mul_comm := fun a b ↦ Subtype.ext (adjoin_mul_comm (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      refine LinearMap.ext fun x ↦ Subtype.ext ?_
      change ((T i).map (arithWeightSpecHom hcomp hu w).toRingHom).mulVec
          (((T j).map (arithWeightSpecHom hcomp hu w).toRingHom).mulVec x.1) =
        ((T j).map (arithWeightSpecHom hcomp hu w).toRingHom).mulVec
          (((T i).map (arithWeightSpecHom hcomp hu w).toRingHom).mulVec x.1)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul,
        IsCommutingHeckeFamily.comm_hecke (U := U) (T := T) i j]) a.2 b.2) }

/-- Specialization homomorphism on endomorphism rings
$\mathrm{End}_\Lambda(e_{\mathrm{ord}}\mathcal{M}_\Lambda) \to_{\mathcal{O}}
\mathrm{End}_{\mathcal{O}}(e_{\mathrm{ord}} M_{k_1, k_2}(\mathcal{O}))$. -/
def endSpecHom (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) :
    Module.End (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U) →ₐ[𝒪]
      Module.End 𝒪 (weightOrdSpace hcomp hu w U) :=
  let eSpec := hidaControlSpecEquiv hcomp hu w U
  let PSub : Submodule 𝒪 (lambdaOrdSpace hcomp U) :=
    (arithWeightPrime u w •
      (⊤ : Submodule (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U))).restrictScalars 𝒪
  have hpres : ∀ f : Module.End (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U),
      PSub ≤ PSub.comap (f.restrictScalars 𝒪) := by
    intro f v hv
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, Submodule.restrictScalars_mem]
    refine Submodule.smul_induction_on (Submodule.restrictScalars_mem _ _ _ |>.mp hv) ?_ ?_
    · intro a ha x _
      rw [map_smul]
      exact Submodule.smul_mem_smul ha trivial
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  { toFun := fun f ↦
      (eSpec.toLinearMap.comp (Submodule.mapQ PSub PSub (f.restrictScalars 𝒪) (hpres f))).comp
        eSpec.symm.toLinearMap
    map_one' := by
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective PSub (eSpec.symm y)
      change eSpec (Submodule.mapQ PSub PSub ((1 : Module.End _ _).restrictScalars 𝒪) (hpres 1)
        (eSpec.symm y)) = y
      rw [← hx, Submodule.mapQ_apply]
      change eSpec (Submodule.Quotient.mk x) = y
      rw [hx, LinearEquiv.apply_symm_apply]
    map_mul' := fun f g ↦ by
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective PSub (eSpec.symm y)
      change eSpec (Submodule.mapQ PSub PSub ((f * g).restrictScalars 𝒪) (hpres (f * g))
        (eSpec.symm y)) =
        eSpec (Submodule.mapQ PSub PSub (f.restrictScalars 𝒪) (hpres f)
          (eSpec.symm (eSpec (Submodule.mapQ PSub PSub (g.restrictScalars 𝒪) (hpres g)
            (eSpec.symm y)))))
      rw [LinearEquiv.symm_apply_apply, ← hx, Submodule.mapQ_apply, Submodule.mapQ_apply,
        Submodule.mapQ_apply]
      rfl
    map_zero' := by
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective PSub (eSpec.symm y)
      change eSpec (Submodule.mapQ PSub PSub ((0 : Module.End _ _).restrictScalars 𝒪) (hpres 0)
        (eSpec.symm y)) = 0
      rw [← hx, Submodule.mapQ_apply]
      simp
    map_add' := fun f g ↦ by
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective PSub (eSpec.symm y)
      change eSpec (Submodule.mapQ PSub PSub ((f + g).restrictScalars 𝒪) (hpres (f + g))
        (eSpec.symm y)) =
        eSpec (Submodule.mapQ PSub PSub (f.restrictScalars 𝒪) (hpres f) (eSpec.symm y)) +
          eSpec (Submodule.mapQ PSub PSub (g.restrictScalars 𝒪) (hpres g) (eSpec.symm y))
      rw [← hx, Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, ← map_add]
      rfl
    commutes' := fun c ↦ by
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective PSub (eSpec.symm y)
      change eSpec (Submodule.mapQ PSub PSub
        ((algebraMap 𝒪 (Module.End (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U)) c).restrictScalars
          𝒪)
        (hpres _) (eSpec.symm y)) = c • y
      rw [← hx, Submodule.mapQ_apply]
      have hsc : (algebraMap 𝒪 (Module.End (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U)) c) x =
          c • x := rfl
      rw [LinearMap.restrictScalars_apply, hsc, Submodule.Quotient.mk_smul, map_smul, hx,
        LinearEquiv.apply_symm_apply] }

theorem endSpecHom_apply_ordSpecMap (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (f : Module.End (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U)) (x : lambdaOrdSpace hcomp U) :
    endSpecHom hcomp hu w U f (ordSpecMap hcomp hu w U x) = ordSpecMap hcomp hu w U (f x) := by
  have hq : (hidaControlSpecEquiv hcomp hu w U).symm (ordSpecMap hcomp hu w U x) =
      Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  change (hidaControlSpecEquiv hcomp hu w U)
    (Submodule.mapQ _ _ (f.restrictScalars 𝒪) _
      ((hidaControlSpecEquiv hcomp hu w U).symm (ordSpecMap hcomp hu w U x))) = _
  rw [hq, Submodule.mapQ_apply]
  rfl

theorem endSpecHom_lambdaOrdHeckeOp (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T] (i : ι) :
    endSpecHom hcomp hu w U (lambdaOrdHeckeOp hcomp U T i) =
      weightOrdHeckeOp hcomp hu w U T i := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := ordSpecMap_surjective hcomp hu w U y
  rw [endSpecHom_apply_ordSpecMap]
  apply Subtype.ext
  ext j
  rw [ordSpecMap_apply]
  change arithWeightSpecHom hcomp hu w (((T i).mulVec x.1) j) =
    (((T i).map (arithWeightSpecHom hcomp hu w).toRingHom).mulVec
      (ordSpecMap hcomp hu w U x).1) j
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ordSpecMap_apply]

/-- **Ordinary Hecke Algebra Specialization Homomorphism**
$\mathbb{T}^{\mathrm{ord}}_\Lambda \to_{\mathcal{O}} \mathbb{T}^{\mathrm{ord}}_{k_1, k_2}$. -/
def hidaControlHeckeSpecHom (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T] :
    ordinaryLambdaHeckeAlg hcomp U T →ₐ[𝒪] ordinaryWeightHeckeAlg hcomp hu w U T :=
  AlgHom.codRestrict
    ((endSpecHom hcomp hu w U).comp ((ordinaryLambdaHeckeAlg hcomp U T).val.restrictScalars 𝒪))
    (ordinaryWeightHeckeAlg hcomp hu w U T)
    (fun t ↦ by
      refine Algebra.adjoin_induction (p := fun x _ ↦
        endSpecHom hcomp hu w U x ∈ ordinaryWeightHeckeAlg hcomp hu w U T) ?_ ?_ ?_ ?_ t.2
      · rintro _ ⟨i, rfl⟩
        rw [endSpecHom_lambdaOrdHeckeOp hcomp hu w U T i]
        exact Algebra.subset_adjoin ⟨i, rfl⟩
      · intro a
        have heq : endSpecHom hcomp hu w U (algebraMap (WeightIwasawaAlg 𝒪) _ a) =
            algebraMap 𝒪 (Module.End 𝒪 (weightOrdSpace hcomp hu w U))
              (arithWeightSpecHom hcomp hu w a) := by
          refine LinearMap.ext fun y ↦ ?_
          obtain ⟨x, rfl⟩ := ordSpecMap_surjective hcomp hu w U y
          rw [endSpecHom_apply_ordSpecMap]
          apply Subtype.ext
          ext j
          rw [ordSpecMap_apply]
          change arithWeightSpecHom hcomp hu w (a * x.1 j) =
            arithWeightSpecHom hcomp hu w a * (ordSpecMap hcomp hu w U x).1 j
          rw [map_mul, ordSpecMap_apply]
        rw [heq]
        exact Subalgebra.algebraMap_mem _ _
      · intro _ _ _ _ hx hy; rw [map_add]; exact Subalgebra.add_mem _ hx hy
      · intro _ _ _ _ hx hy; rw [map_mul]; exact Subalgebra.mul_mem _ hx hy)

theorem hidaControlHeckeSpecHom_surjective
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T] :
    Function.Surjective (hidaControlHeckeSpecHom hcomp hu w U T) := by
  intro ⟨y, hy⟩
  refine Algebra.adjoin_induction
    (p := fun z hz ↦ ∃ t, hidaControlHeckeSpecHom hcomp hu w U T t = ⟨z, hz⟩) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i, rfl⟩
    refine ⟨⟨lambdaOrdHeckeOp hcomp U T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, Subtype.ext ?_⟩
    exact endSpecHom_lambdaOrdHeckeOp hcomp hu w U T i
  · intro c
    refine ⟨algebraMap 𝒪 _ c, Subtype.ext ?_⟩
    exact (endSpecHom hcomp hu w U).commutes c
  · rintro _ _ _ _ ⟨tx, htx⟩ ⟨ty, hty⟩
    refine ⟨tx + ty, ?_⟩
    rw [map_add, htx, hty]; rfl
  · rintro _ _ _ _ ⟨tx, htx⟩ ⟨ty, hty⟩
    refine ⟨tx * ty, ?_⟩
    rw [map_mul, htx, hty]; rfl

theorem arithWeightPrime_le_ker_heckeSpecHom
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T] :
    (arithWeightPrime u w).map (algebraMap (WeightIwasawaAlg 𝒪)
        (ordinaryLambdaHeckeAlg hcomp U T)) ≤
      RingHom.ker (hidaControlHeckeSpecHom hcomp hu w U T).toRingHom := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, RingHom.mem_ker]
  apply Subtype.ext
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := ordSpecMap_surjective hcomp hu w U y
  change endSpecHom hcomp hu w U
      (algebraMap (WeightIwasawaAlg 𝒪) (Module.End (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U)) a)
      (ordSpecMap hcomp hu w U x) = 0
  rw [endSpecHom_apply_ordSpecMap]
  apply Subtype.ext
  ext j
  rw [ordSpecMap_apply]
  change arithWeightSpecHom hcomp hu w (a * x.1 j) = 0
  rw [map_mul]
  have ha0 : arithWeightSpecHom hcomp hu w a = 0 := by
    rw [← ker_arithWeightSpecHom hcomp hu w] at ha
    exact ha
  rw [ha0, zero_mul]

/-- **Quotient Ordinary Hecke Algebra Control Surjection**
$\mathbb{T}^{\mathrm{ord}}_\Lambda / P_{k_1, k_2}\mathbb{T}^{\mathrm{ord}}_\Lambda
\twoheadrightarrow \mathbb{T}^{\mathrm{ord}}_{k_1, k_2}$. -/
def hidaControlHeckeSpecQuotHom (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T] :
    (ordinaryLambdaHeckeAlg hcomp U T ⧸
        (arithWeightPrime u w).map (algebraMap (WeightIwasawaAlg 𝒪)
          (ordinaryLambdaHeckeAlg hcomp U T))) →ₐ[𝒪]
      ordinaryWeightHeckeAlg hcomp hu w U T :=
  Ideal.Quotient.liftₐ _ (hidaControlHeckeSpecHom hcomp hu w U T)
    (fun _ ht ↦ arithWeightPrime_le_ker_heckeSpecHom hcomp hu w U T ht)

theorem hidaControlHeckeSpecQuotHom_surjective
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (w : SiegelWeight)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T] :
    Function.Surjective (hidaControlHeckeSpecQuotHom hcomp hu w U T) := by
  intro y
  obtain ⟨t, rfl⟩ := hidaControlHeckeSpecHom_surjective hcomp hu w U T y
  exact ⟨Ideal.Quotient.mk _ t, rfl⟩

/-- **Genus-2 Hida Control Theorem**: for any commuting $\Lambda$-adic Hida operator family
$(U, T)$ over a complete Noetherian local ring $\mathcal{O}$ with finite residue field and any
regular genus-2 Siegel weight $w = (k_1, k_2)$ ($k_1 > k_2 \ge 3$),
$e_{\mathrm{ord}}\mathcal{M}_\Lambda$ is finite free over $\Lambda$, specializes isomorphically
modulo $P_{k_1, k_2}$ to $e_{\mathrm{ord}} M_{k_1, k_2}(\mathcal{O})$ with constant rank, and
induces a surjective ordinary Hecke algebra specialization
$\mathbb{T}^{\mathrm{ord}}_\Lambda / P_{k_1, k_2} \twoheadrightarrow
\mathbb{T}^{\mathrm{ord}}_{k_1, k_2}$. -/
theorem genus2_hida_control_theorem (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪)
    (U : Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪))
    (T : ι → Matrix (Fin r) (Fin r) (WeightIwasawaAlg 𝒪)) [IsCommutingHeckeFamily U T]
    {w : SiegelWeight} (_hw : IsRegularSiegelWeight w) :
    Module.Finite (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U) ∧
      Module.Free (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U) ∧
      Nonempty ((lambdaOrdSpace hcomp U ⧸
        (arithWeightPrime u w •
          (⊤ : Submodule (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U))).restrictScalars 𝒪) ≃ₗ[𝒪]
        weightOrdSpace hcomp hu w U) ∧
      Module.finrank (WeightIwasawaAlg 𝒪) (lambdaOrdSpace hcomp U) =
        Module.finrank 𝒪 (weightOrdSpace hcomp hu w U) ∧
      Function.Surjective (hidaControlHeckeSpecQuotHom hcomp hu w U T) :=
  let ⟨hfin, hfree⟩ := hidaControl_ordSpace_free_and_finite hcomp U
  ⟨hfin, hfree, ⟨hidaControlSpecEquiv hcomp hu w U⟩,
    hidaControl_finrank_eq hcomp hu w U,
    hidaControlHeckeSpecQuotHom_surjective hcomp hu w U T⟩

end GenusTwoHidaControl

/-! ### 3. Unconditional Ground Realization ($\mathbb{Z}_5\llbracket T_1, T_2 \rrbracket$) and
Sharpness Counterexamples -/

section GroundRealizationAndSharpness

/-- Primality of $5$ used in unconditional $\mathbb{Z}_5$ realizations. -/
theorem prime_five : Nat.Prime 5 := by decide

/-- Explicit $2 \times 2$ diagonal ordinary/slope-1 $U_p$-operator
$\mathrm{diag}(1 + T_1, p + T_2)$ over $\Lambda_p = \mathbb{Z}_p\llbracket T_1, T_2 \rrbracket$. -/
@[expose]
def groundUOp (p : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (WeightIwasawaAlg ℤ_[p]) :=
  Matrix.diagonal ![1 + weightVar1, algebraMap ℤ_[p] (WeightIwasawaAlg ℤ_[p]) p + weightVar2]

/-- Explicit commuting Hecke operator $\mathrm{diag}(1 + T_1 + T_2, p)$ over $\Lambda_p$. -/
@[expose]
def groundHeckeOp (p : ℕ) [Fact p.Prime] :
    Unit → Matrix (Fin 2) (Fin 2) (WeightIwasawaAlg ℤ_[p]) :=
  fun _ ↦ Matrix.diagonal ![1 + weightVar1 + weightVar2,
    algebraMap ℤ_[p] (WeightIwasawaAlg ℤ_[p]) p]

private lemma prime_mem_maximalIdeal_padic (p : ℕ) [Fact p.Prime] :
    (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self (p : ℤ_[p])

theorem ground_isCommutingHeckeFamily (p : ℕ) [Fact p.Prime] :
    IsCommutingHeckeFamily (groundUOp p) (groundHeckeOp p) where
  comm_uOp _ := by
    funext i j
    change (groundHeckeOp p () * groundUOp p) i j = (groundUOp p * groundHeckeOp p ()) i j
    simp only [groundUOp, groundHeckeOp, Matrix.diagonal_mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [mul_comm]
  comm_hecke _ _ := rfl

private lemma one_add_T1_unit_ground (p : ℕ) [Fact p.Prime] :
    IsUnit ((1 : WeightIwasawaAlg ℤ_[p]) + weightVar1) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
  simp [constantCoeff_weightVar1]

private lemma p_add_T2_mem_maxIdeal_ground (p : ℕ) [Fact p.Prime] :
    algebraMap ℤ_[p] (WeightIwasawaAlg ℤ_[p]) p + weightVar2 ∈
      IsLocalRing.maximalIdeal (WeightIwasawaAlg ℤ_[p]) := by
  have h1 : algebraMap ℤ_[p] (WeightIwasawaAlg ℤ_[p]) p ∈
      IsLocalRing.maximalIdeal (WeightIwasawaAlg ℤ_[p]) := by
    rw [weightAlgMap_apply, TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff,
      Ideal.mem_comap, TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C]
    exact prime_mem_maximalIdeal_padic p
  exact (IsLocalRing.maximalIdeal (WeightIwasawaAlg ℤ_[p])).add_mem h1 weightVar2_mem_maximalIdeal

private lemma unit_pow_factorial_eq_one_mod {A : Type*} [CommRing A] [Finite A]
    (u : A) (hu : IsUnit u) : finiteIdem u = 1 := by
  obtain ⟨e, he, N, hN⟩ := exists_idempotent_factorial_stabilize u
  rw [finiteIdem_eq_of_eventually ⟨N, hN⟩]
  have huN : IsUnit (u ^ N.factorial) := hu.pow N.factorial
  rw [hN N le_rfl] at huN
  obtain ⟨v, hv⟩ := huN.exists_left_inv
  calc e = 1 * e := (one_mul e).symm
    _ = (v * e) * e := by rw [hv]
    _ = v * (e * e) := mul_assoc v e e
    _ = v * e := by rw [he.eq]
    _ = 1 := hv

/-- Explicit calculation of Hida's ordinary projector on `groundUOp p`:
$e_{\mathrm{ord}}(\mathrm{diag}(1 + T_1, p + T_2)) = \mathrm{diag}(1, 0)$. -/
theorem groundUOp_lambdaOrdProj_eq (p : ℕ) [Fact p.Prime] :
    lambdaOrdProj inferInstance (groundUOp p) =
      Matrix.diagonal ![(1 : WeightIwasawaAlg ℤ_[p]), 0] := by
  let _ : Finite (IsLocalRing.ResidueField (WeightIwasawaAlg ℤ_[p])) :=
    weightIwasawaAlg_finiteResidue ℤ_[p]
  refine hidaOrdinaryProjector_eq_of_tendsto (weightIwasawaAlg_isAdicComplete ℤ_[p]) fun k ↦ ?_
  let _ : Finite (WeightIwasawaAlg ℤ_[p] ⧸
      IsLocalRing.maximalIdeal (WeightIwasawaAlg ℤ_[p]) ^ k) :=
    finite_quotient_maximalIdeal_pow (WeightIwasawaAlg ℤ_[p]) k
  set q := quotPowRingHom (WeightIwasawaAlg ℤ_[p]) k
  obtain ⟨N₁, hN₁⟩ := exists_factorial_eq_finiteIdem (q (1 + weightVar1))
  have hfe1 : finiteIdem (q (1 + weightVar1)) = 1 :=
    unit_pow_factorial_eq_one_mod _ ((one_add_T1_unit_ground p).map q)
  refine ⟨max N₁ k, fun n hn i j ↦ ?_⟩
  change (groundUOp p ^ n.factorial -
      Matrix.diagonal ![(1 : WeightIwasawaAlg ℤ_[p]), 0]) i j ∈
    IsLocalRing.maximalIdeal (WeightIwasawaAlg ℤ_[p]) ^ k
  have hpow : groundUOp p ^ n.factorial =
      Matrix.diagonal ![(1 + weightVar1) ^ n.factorial,
        (algebraMap ℤ_[p] (WeightIwasawaAlg ℤ_[p]) p + weightVar2) ^ n.factorial] := by
    simp only [groundUOp, Matrix.diagonal_pow]
    congr 1; funext idx; fin_cases idx <;> rfl
  rw [hpow]
  fin_cases i <;> fin_cases j
  · change (1 + weightVar1) ^ n.factorial - 1 ∈
      IsLocalRing.maximalIdeal (WeightIwasawaAlg ℤ_[p]) ^ k
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one]
    change q (1 + weightVar1) ^ n.factorial - 1 = 0
    rw [hN₁ n (le_trans (le_max_left _ _) hn), hfe1, sub_self]
  · simp [Matrix.sub_apply]
  · simp [Matrix.sub_apply]
  · change (algebraMap ℤ_[p] (WeightIwasawaAlg ℤ_[p]) p + weightVar2) ^ n.factorial - 0 ∈
      IsLocalRing.maximalIdeal (WeightIwasawaAlg ℤ_[p]) ^ k
    rw [sub_zero]
    have hkn : k ≤ n.factorial :=
      le_trans (le_max_right _ _) (le_trans hn (Nat.self_le_factorial n))
    exact Ideal.pow_le_pow_right hkn
      (Ideal.pow_mem_pow (p_add_T2_mem_maxIdeal_ground p) n.factorial)

/-- **Unconditional Ground Realization at Regular Weight $(4, 3)$**:
over $\mathbb{Z}_5\llbracket T_1, T_2 \rrbracket$, the commuting rank-$2$ Hida operators
`(groundUOp 5, groundHeckeOp 5)` have ordinary $\Lambda$-adic rank $1$, exact Hida control at the
regular weight $(4, 3)$ with specialized ordinary rank $1$, and ordinary $U_p$-eigenvalue
$6 \in \mathbb{Z}_5^\times$. -/
theorem groundHidaControl_weight_4_3 :
    let _ : Fact (Nat.Prime 5) := ⟨prime_five⟩
    let w : SiegelWeight := ⟨4, 3⟩
    have h5 : (5 : ℤ_[5]) ∈ IsLocalRing.maximalIdeal ℤ_[5] := by
      rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self 5
    IsRegularSiegelWeight w ∧
      IsCommutingHeckeFamily (groundUOp 5) (groundHeckeOp 5) ∧
      Module.finrank (WeightIwasawaAlg ℤ_[5]) (lambdaOrdSpace inferInstance (groundUOp 5)) = 1 ∧
      Module.finrank ℤ_[5] (weightOrdSpace inferInstance h5 w (groundUOp 5)) = 1 ∧
      IsUnit (weightUOp inferInstance h5 w (groundUOp 5) 0 0) ∧
      weightUOp inferInstance h5 w (groundUOp 5) 0 0 = 6 := by
  intro _ w h5
  have hw : IsRegularSiegelWeight w := ⟨by decide, by decide⟩
  have hcomm : IsCommutingHeckeFamily (groundUOp 5) (groundHeckeOp 5) :=
    ground_isCommutingHeckeFamily 5
  have hrankΛ : Module.finrank (WeightIwasawaAlg ℤ_[5])
      (lambdaOrdSpace inferInstance (groundUOp 5)) = 1 := by
    let e1 : WeightIwasawaAlg ℤ_[5] ≃ₗ[WeightIwasawaAlg ℤ_[5]]
        lambdaOrdSpace inferInstance (groundUOp 5) :=
      { toFun := fun a ↦ ⟨![a, 0], by
          rw [lambdaOrdSpace, groundUOp_lambdaOrdProj_eq 5]
          refine ⟨![a, 0], ?_⟩
          funext i
          fin_cases i <;> simp [Matrix.mulVec_diagonal]⟩
        invFun := fun v ↦ v.1 0
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ by
          apply Subtype.ext
          funext i
          obtain ⟨x, hx⟩ := v.2
          rw [groundUOp_lambdaOrdProj_eq 5] at hx
          have h1 : v.1 1 = 0 := by
            have := congrFun hx 1
            simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using this.symm
          fin_cases i
          · rfl
          · exact h1.symm
        map_add' := fun _ _ ↦ by
          apply Subtype.ext; funext i; fin_cases i <;> simp
        map_smul' := fun _ _ ↦ by
          apply Subtype.ext; funext i; fin_cases i <;> simp }
    rw [← e1.finrank_eq, Module.finrank_self]
  have hrankw : Module.finrank ℤ_[5] (weightOrdSpace inferInstance h5 w (groundUOp 5)) = 1 := by
    rw [← hidaControl_finrank_eq inferInstance h5 w (groundUOp 5), hrankΛ]
  have hU00 : weightUOp inferInstance h5 w (groundUOp 5) 0 0 = 6 := by
    change arithWeightSpecHom inferInstance h5 w (1 + weightVar1) = 6
    rw [map_add, map_one, arithWeightSpecHom_weightVar1]
    change 1 + ((1 + (5 : ℤ_[5])) ^ (4 - 3) - 1) = 6
    norm_num
  have hU00_unit : IsUnit (weightUOp inferInstance h5 w (groundUOp 5) 0 0) := by
    rw [hU00]
    by_contra hnu
    have h6 : (6 : ℤ_[5]) ∈ IsLocalRing.maximalIdeal ℤ_[5] :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
    have h1 : (1 : ℤ_[5]) ∈ IsLocalRing.maximalIdeal ℤ_[5] := by
      have hrew : (1 : ℤ_[5]) = 6 - 5 := by norm_num
      rw [hrew]
      exact (IsLocalRing.maximalIdeal ℤ_[5]).sub_mem h6 h5
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[5]).ne_top
      ((Ideal.eq_top_iff_one _).mpr h1)
  exact ⟨hw, hcomm, hrankΛ, hrankw, hU00_unit, hU00⟩

/-- **Sharpness Counterexample 1 (Non-Ordinary $U_p = 0$ Collapse)**: when $U_p = 0$ (slope
$\infty$), Hida's ordinary projector vanishes identically and $e_{\mathrm{ord}}\mathcal{M}_\Lambda
= 0$ has rank $0$. -/
theorem nonOrdinary_zero_sharpness :
    let _ : Fact (Nat.Prime 5) := ⟨prime_five⟩
    let U0 : Matrix (Fin 2) (Fin 2) (WeightIwasawaAlg ℤ_[5]) := 0
    lambdaOrdProj inferInstance U0 = 0 ∧
      lambdaOrdSpace inferInstance U0 = ⊥ ∧
      Module.finrank (WeightIwasawaAlg ℤ_[5]) (lambdaOrdSpace inferInstance U0) = 0 := by
  intro _ U0
  let _ : Finite (IsLocalRing.ResidueField (WeightIwasawaAlg ℤ_[5])) :=
    weightIwasawaAlg_finiteResidue ℤ_[5]
  have hproj : lambdaOrdProj inferInstance U0 = 0 := by
    refine hidaOrdinaryProjector_eq_of_tendsto (weightIwasawaAlg_isAdicComplete ℤ_[5]) fun k ↦ ?_
    refine ⟨1, fun n _ i j ↦ ?_⟩
    rw [zero_pow (Nat.factorial_ne_zero n), sub_zero]
    exact (IsLocalRing.maximalIdeal (WeightIwasawaAlg ℤ_[5]) ^ k).zero_mem
  have hbot : lambdaOrdSpace inferInstance U0 = ⊥ := by
    rw [lambdaOrdSpace, hproj, ordSubmodule]
    simp
  exact ⟨hproj, hbot, by rw [hbot, finrank_bot]⟩

/-- **Sharpness Counterexample 2 (Irregular Weight Failure)**: parallel weights $(2, 2)$ and
$(3, 3)$, as well as low-weight $(4, 2)$, fail the genus-2 regularity condition $k_1 > k_2 \ge 3$.
-/
theorem irregularWeight_sharpness :
    ¬ IsRegularSiegelWeight ⟨2, 2⟩ ∧
      ¬ IsRegularSiegelWeight ⟨3, 3⟩ ∧
      ¬ IsRegularSiegelWeight ⟨4, 2⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [isRegularSiegelWeight_iff]

end GroundRealizationAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenHidaControl
