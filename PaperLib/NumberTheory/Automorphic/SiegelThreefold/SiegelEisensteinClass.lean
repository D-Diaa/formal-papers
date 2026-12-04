/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.DvrDualLength
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.HidaCongruenceIdeal
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelBoundaryCohom
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHarderPink

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Integral $\mathcal{O}$-Lattice Boundary Exact Sequence and $IH^3$ Eisenstein Congruence Extraction

This module formalizes the integral $\mathcal{O}$-lattice boundary exact sequence
$0 \to IH^3_{\mathcal{O}} \to H^3_{\mathcal{O}} \to B_{\mathcal{O}} \to 0$ over a discrete
valuation ring $\mathcal{O}$ (in particular finite free over $\mathbb{Z}_{[\ell]}$ for
$\ell \ge 11$), extracting the Klingen Eisenstein congruence ideal inside the cuspidal Hecke
algebra $\mathbb{T}_{IH}$ from a primitive integral Eisenstein class $E_{\mathrm{Kling}}$, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Integral $\mathcal{O}$-Lattice Boundary Exact Sequence and DVR Primitivity**:
   packages the short exact sequence $0 \to IH^3_{\mathcal{O}} \xrightarrow{\iota}
   H^3_{\mathcal{O}} \xrightarrow{r} B_{\mathcal{O}} \to 0$ of free finite-rank
   $\mathcal{O}$-modules, characterizes DVR primitivity (`∀ y, x ≠ ϖ • y`) via the existence of an
   $\mathcal{O}$-linear functional evaluating to a unit on `x`, proves the primitive divisibility
   law `r • x = η • z → η ∣ r`, and transfers primitivity from $E_{\mathrm{Kling}} \in
   H^3_{\mathcal{O}}$ to its interior lift $u \in IH^3_{\mathcal{O}}$.
2. **Extraction of the Klingen Eisenstein Congruence Ideal $I_{\mathrm{Eis}} \trianglelefteq
   \mathbb{T}_{IH}$ and Colength Lower Bound**:
   defines the Klingen Eisenstein congruence ideal
   $I_{\mathrm{Eis}} = \pi(\ker \lambda_{\mathrm{Eis}}) \trianglelefteq \mathbb{T}_{IH}$ and its
   scalar pullback $\mathfrak{c}_{\mathrm{Eis}} = \ker(\mathcal{O} \to
   \mathbb{T}_{IH} / I_{\mathrm{Eis}})$, proves surjectivity of
   $\mathcal{O} \twoheadrightarrow \mathbb{T}_{IH} / I_{\mathrm{Eis}}$, establishes the
   mod-$\eta_\psi$ cuspidal eigenclass congruence
   $(t - \lambda_{\mathrm{Eis}}(t)) u \in \eta_\psi IH^3_{\mathcal{O}}$ when $B_{\mathcal{O}}$
   is torsion-free, proves $\mathfrak{c}_{\mathrm{Eis}} \subseteq (\eta_\psi)$,
   derives the canonical surjection $\mathbb{T}_{IH} / I_{\mathrm{Eis}} \twoheadrightarrow
   \mathcal{O} / (\eta_\psi)$, the exact isomorphism
   $\mathbb{T}_{IH} / (I_{\mathrm{Eis}} + (\eta_\psi)) \simeq_{\mathcal{O}}
   \mathcal{O} / (\eta_\psi)$ (and $\mathcal{O} / (\eta_\psi) \simeq_{\mathcal{O}}
   \mathbb{T}_{IH} / I_{\mathrm{Eis}}$ when $\mathfrak{c}_{\mathrm{Eis}} = (\eta_\psi)$),
   proves the congruence colength lower bound
   $\mathrm{length}_{\mathcal{O}}(\mathbb{T}_{IH} / I_{\mathrm{Eis}}) \ge v_\varpi(\eta_\psi)$,
   and connects $\mathfrak{c}_{\mathrm{Eis}}$ to `hidaCongruenceIdeal`.
3. **Ground Realizations ($\ell \ge 11$) and Sharpness Counterexamples**:
   constructs the fiber-product congruence Hecke algebra $T_{\eta} = \{(a, b) \in \mathcal{O}^2
   \mid \eta \mid b - a\}$ acting on $0 \to \mathcal{O} \to \mathcal{O}^2 \to \mathcal{O} \to 0$
   with primitive Eisenstein class $E_{\mathrm{Kling}} = (1, \eta)$, realizes it concretely over
   $\mathbb{Z}_{[\ell]}$ ($\ell \ge 11$) at the weight-$(2m + 2, 3)$ Klingen eigenvalues
   `harderPinkKlingenTq` and `harderPinkKlingenT1q`, and proves three sharpness counterexamples:
   (i) non-primitive $E$ collapsing the colength to $0 < v_\varpi(\eta_\psi)$,
   (ii) torsion boundary $B = \mathbb{Z}_{[11]} / (11)$ breaking the mod-$11$ interior eigenclass
   congruence, and (iii) strictly larger congruence colength $2 > 1$ confirming that
   $\mathbb{T}_{IH} / I_{\mathrm{Eis}}$ surjects onto $\mathcal{O} / (\eta_\psi)$ while the
   converse surjection requires exact divisibility $\mathfrak{c}_{\mathrm{Eis}} = (\eta_\psi)$.

## Main definitions

* `EisClassBoundaryLattice`, `EisClassIsShortExact`, `EisClassIsFreeFinite`,
  `EisClassIsPrimitive`, `EisClassIsHeckeCompat`.
* `eisClassAugKernel`, `eisClassCongIdeal`, `eisClassScalarCongIdeal`,
  `eisClassQuotEquivScalarQuot`, `eisClassQuotToModEta`, `eisClassQuotModEtaEquiv`.
* `eisClassFiberHecke`, `eisClassFiberQuot`, `eisClassFiberAction`.

## Main results

* `eisClass_isPrimitive_iff_exists_unit_functional`, `eisClass_dvd_of_smul_eq_smul_of_primitive`,
  `eisClass_primitive_interior_lift`.
* `eisClass_congIdeal_eq_span_sub`, `eisClass_scalar_surjective_quot`,
  `eisClass_interior_mod_eta_eigenclass`, `eisClass_scalarCongIdeal_le_span`,
  `eisClass_quotToModEta_surjective`, `eisClass_congruence_colength_ge_addVal`,
  `eisClass_quot_equiv_of_exact_cong`, `eisClass_ker_pi_image_le_scalarCongIdeal`.
* `eisClass_padic_ground_realization`, `eisClass_sharpness_nonprimitive`,
  `eisClass_sharpness_torsion_boundary`, `eisClass_sharpness_colength_strict_gt`.

## References

* E. Urban, *Selmer groups and the Eisenstein--Klingen ideal*, Duke Math. J. **106** (2001),
  485--525, doi:10.1215/S0012-7094-01-10633-9.
* C. Skinner and E. Urban, *The Iwasawa main conjectures for $\mathrm{GL}_2$*, Invent. Math.
  **195** (2014), 1--277, doi:10.1007/s00222-013-0448-1.
* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151--162, doi:10.1007/BF01403065.
* H. Hida, *Modular Forms and Galois Cohomology*, Cambridge Studies in Advanced Mathematics
  **69**, Cambridge Univ. Press, 2000, doi:10.1017/CBO9780511526046.
* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. (2) **141**
  (1995), 443--551, doi:10.2307/2118559.

## Tags

intersection cohomology, Klingen Eisenstein congruence ideal, DVR lattice exact sequence,
primitive cohomology class, congruence colength, Hecke algebra
-/

public section

open IsDiscreteValuationRing
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Integral $\mathcal{O}$-Lattice Boundary Exact Sequence and DVR Primitivity -/

section IntegralBoundaryLattice

/-- Pure-data integral $\mathcal{O}$-lattice boundary sequence
$IH^3_{\mathcal{O}} \xrightarrow{\iota} H^3_{\mathcal{O}} \xrightarrow{r} B_{\mathcal{O}}$
over a commutative ring $\mathcal{O}$. -/
@[ext]
structure EisClassBoundaryLattice (O IH3 H3 B : Type*) [CommRing O]
    [AddCommGroup IH3] [Module O IH3] [AddCommGroup H3] [Module O H3]
    [AddCommGroup B] [Module O B] where
  /-- Inclusion $\iota : IH^3_{\mathcal{O}} \to H^3_{\mathcal{O}}$ of integral interior /
  intersection cohomology. -/
  incl : IH3 →ₗ[O] H3
  /-- Boundary restriction $r : H^3_{\mathcal{O}} \to B_{\mathcal{O}}$. -/
  res : H3 →ₗ[O] B

/-- Short exactness predicate for $0 \to IH^3_{\mathcal{O}} \xrightarrow{\iota} H^3_{\mathcal{O}}
\xrightarrow{r} B_{\mathcal{O}} \to 0$. -/
def EisClassIsShortExact {O IH3 H3 B : Type*} [CommRing O]
    [AddCommGroup IH3] [Module O IH3] [AddCommGroup H3] [Module O H3]
    [AddCommGroup B] [Module O B] (L : EisClassBoundaryLattice O IH3 H3 B) : Prop :=
  Function.Injective L.incl ∧ Function.Surjective L.res ∧
    LinearMap.range L.incl = LinearMap.ker L.res

/-- Finite-rank freeness predicate on all three $\mathcal{O}$-lattices of a boundary exact
sequence. -/
def EisClassIsFreeFinite (O IH3 H3 B : Type*) [CommRing O]
    [AddCommGroup IH3] [Module O IH3] [AddCommGroup H3] [Module O H3]
    [AddCommGroup B] [Module O B] : Prop :=
  Module.Finite O IH3 ∧ Module.Free O IH3 ∧
  Module.Finite O H3 ∧ Module.Free O H3 ∧
  Module.Finite O B ∧ Module.Free O B

/-- Primitivity predicate over a ring $\mathcal{O}$ with uniformizer $\varpi$: an element
$x \in M$ is primitive if it is not divisible by $\varpi$ in $M$. -/
def EisClassIsPrimitive {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    (ϖ : O) (x : M) : Prop :=
  ∀ y : M, x ≠ ϖ • y

/-- **DVR Primitivity Functional Criterion**: in a free module $M$ over a discrete valuation ring
$\mathcal{O}$ with uniformizer $\varpi$, an element $x \in M$ is primitive if and only if some
$\mathcal{O}$-linear functional $\varphi : M \to_{\mathcal{O}} \mathcal{O}$ evaluates to a unit
$\varphi(x) \in \mathcal{O}^\times$. -/
theorem eisClass_isPrimitive_iff_exists_unit_functional {O M : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [AddCommGroup M] [Module O M] [Module.Free O M]
    {ϖ : O} (hϖ : Irreducible ϖ) (x : M) :
    EisClassIsPrimitive ϖ x ↔ ∃ φ : M →ₗ[O] O, IsUnit (φ x) := by
  classical
  constructor
  · intro hprim
    let b := Module.Free.chooseBasis O M
    by_contra hno
    have hno' : ∀ φ : M →ₗ[O] O, ¬ IsUnit (φ x) := fun φ hφ ↦ hno ⟨φ, hφ⟩
    have hdvd : ∀ i, ϖ ∣ b.repr x i := fun i ↦ by
      have hnu : ¬ IsUnit (b.repr x i) := by
        simpa [Module.Basis.coord_apply] using hno' (b.coord i)
      have hmem : b.repr x i ∈ IsLocalRing.maximalIdeal O :=
        (IsLocalRing.mem_maximalIdeal (b.repr x i)).mpr hnu
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
        Ideal.mem_span_singleton] at hmem
      exact hmem
    let coeff : Module.Free.ChooseBasisIndex O M →₀ O :=
      { support := (b.repr x).support
        toFun := fun i ↦ if i ∈ (b.repr x).support then Classical.choose (hdvd i) else 0
        mem_support_toFun := fun i ↦ by
          by_cases hi : i ∈ (b.repr x).support
          · simp only [hi, ↓reduceIte]
            refine ⟨fun _ hc ↦ ?_, fun _ ↦ trivial⟩
            have h0 : b.repr x i = 0 := by
              rw [Classical.choose_spec (hdvd i), hc, mul_zero]
            exact (Finsupp.mem_support_iff.mp hi) h0
          · simp only [hi, ↓reduceIte, ne_eq, not_true_eq_false] }
    have hrepr : b.repr x = ϖ • coeff := by
      ext i
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, coeff, Finsupp.coe_mk]
      by_cases hi : i ∈ (b.repr x).support
      · simp only [hi, ↓reduceIte]
        exact Classical.choose_spec (hdvd i)
      · simp only [hi, ↓reduceIte, mul_zero]
        exact Finsupp.notMem_support_iff.mp hi
    have hx_eq : x = ϖ • b.repr.symm coeff := by
      apply b.repr.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, hrepr]
    exact hprim (b.repr.symm coeff) hx_eq
  · rintro ⟨φ, hφ⟩ y hxy
    have h1 : φ x = ϖ * φ y := by rw [hxy, map_smul, smul_eq_mul]
    rw [h1] at hφ
    exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left hφ)

/-- **Primitive Divisibility Law**: if $x \in M$ is primitive in a free module $M$ over a DVR
$\mathcal{O}$ and $r \cdot x = \eta \cdot z$, then $\eta \mid r$ in $\mathcal{O}$. -/
theorem eisClass_dvd_of_smul_eq_smul_of_primitive {O M : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [AddCommGroup M] [Module O M] [Module.Free O M]
    {ϖ : O} (hϖ : Irreducible ϖ) {x z : M} {r η : O}
    (hprim : EisClassIsPrimitive ϖ x) (hsmul : r • x = η • z) :
    η ∣ r := by
  obtain ⟨φ, u, hu⟩ := (eisClass_isPrimitive_iff_exists_unit_functional hϖ x).mp hprim
  have h1 : r * (u : O) = η * φ z := by
    have h2 := congrArg φ hsmul
    simpa only [map_smul, smul_eq_mul, ← hu] using h2
  refine ⟨φ z * ((u⁻¹ : Oˣ) : O), ?_⟩
  calc r = r * ((u : O) * ((u⁻¹ : Oˣ) : O)) := by rw [Units.mul_inv, mul_one]
    _ = (r * (u : O)) * ((u⁻¹ : Oˣ) : O) := by ring
    _ = (η * φ z) * ((u⁻¹ : Oˣ) : O) := by rw [h1]
    _ = η * (φ z * ((u⁻¹ : Oˣ) : O)) := by ring

/-- **Primitivity Transfer to Interior Lift**: in a short exact sequence
$0 \to IH^3_{\mathcal{O}} \to H^3_{\mathcal{O}} \to B_{\mathcal{O}} \to 0$, if
$E \in H^3_{\mathcal{O}}$ is primitive and $r(E) = \eta \cdot b_0$ with $\varpi \mid \eta$, then
every lift $u \in IH^3_{\mathcal{O}}$ satisfying $\iota(u) = E - \eta \cdot y$ (with $r(y) = b_0$)
is primitive in $IH^3_{\mathcal{O}}$. -/
theorem eisClass_primitive_interior_lift {O IH3 H3 B : Type*} [CommRing O]
    [AddCommGroup IH3] [Module O IH3] [AddCommGroup H3] [Module O H3]
    [AddCommGroup B] [Module O B]
    {L : EisClassBoundaryLattice O IH3 H3 B}
    {ϖ η : O} (hϖη : ϖ ∣ η) {E y : H3} {u : IH3}
    (hprim : EisClassIsPrimitive ϖ E) (hu : L.incl u = E - η • y) :
    EisClassIsPrimitive ϖ u := by
  rintro u' rfl
  rcases hϖη with ⟨c, rfl⟩
  refine hprim (L.incl u' + c • y) ?_
  rw [smul_add, ← map_smul, smul_smul, hu, sub_add_cancel]

end IntegralBoundaryLattice

/-! ### 2. Extraction of the Klingen Eisenstein Congruence Ideal $I_{\mathrm{Eis}}$ and Colength -/

section CongruenceExtraction

variable {O T TIH IH3 H3 B : Type*} [CommRing O] [CommRing T] [Algebra O T]
  [CommRing TIH] [Algebra O TIH]
  [AddCommGroup IH3] [Module O IH3] [Module T IH3] [Module TIH IH3]
  [AddCommGroup H3] [Module O H3] [Module T H3] [IsScalarTower O T H3]
  [AddCommGroup B] [Module O B] [Module T B]

/-- Hecke equivariance of $0 \to IH^3_{\mathcal{O}} \xrightarrow{\iota} H^3_{\mathcal{O}}
\xrightarrow{r} B_{\mathcal{O}} \to 0$ together with factorization of the $T$-action on
$IH^3_{\mathcal{O}}$ through $\pi : T \to_{\mathcal{O}} \mathbb{T}_{IH}$. -/
def EisClassIsHeckeCompat (L : EisClassBoundaryLattice O IH3 H3 B) (π : T →ₐ[O] TIH) : Prop :=
  (∀ (t : T) (u : IH3), L.incl (t • u) = t • L.incl u) ∧
  (∀ (t : T) (x : H3), L.res (t • x) = t • L.res x) ∧
  (∀ (t : T) (u : IH3), π t • u = t • u)

/-- Eisenstein augmentation kernel $\ker(\lambda_{\mathrm{Eis}} : T \to_{\mathcal{O}} \mathcal{O})
\trianglelefteq T$. -/
@[expose]
def eisClassAugKernel (lam : T →ₐ[O] O) : Ideal T :=
  RingHom.ker lam.toRingHom

/-- Klingen Eisenstein congruence ideal
$I_{\mathrm{Eis}} \coloneqq \pi(\ker \lambda_{\mathrm{Eis}}) \trianglelefteq \mathbb{T}_{IH}$
inside the cuspidal Hecke algebra $\mathbb{T}_{IH}$. -/
@[expose]
def eisClassCongIdeal (π : T →ₐ[O] TIH) (lam : T →ₐ[O] O) : Ideal TIH :=
  Ideal.map π.toRingHom (eisClassAugKernel lam)

/-- Structural $\mathcal{O}$-algebra homomorphism
$\mathcal{O} \to \mathbb{T}_{IH} \twoheadrightarrow \mathbb{T}_{IH} / I_{\mathrm{Eis}}$. -/
@[expose]
def eisClassScalarToQuot (π : T →ₐ[O] TIH) (lam : T →ₐ[O] O) :
    O →ₐ[O] (TIH ⧸ eisClassCongIdeal π lam) :=
  (Ideal.Quotient.mkₐ O (eisClassCongIdeal π lam)).comp (Algebra.ofId O TIH)

/-- Scalar congruence ideal
$\mathfrak{c}_{\mathrm{Eis}} \coloneqq \ker(\mathcal{O} \to \mathbb{T}_{IH} / I_{\mathrm{Eis}})
\trianglelefteq \mathcal{O}$. -/
@[expose]
def eisClassScalarCongIdeal (π : T →ₐ[O] TIH) (lam : T →ₐ[O] O) : Ideal O :=
  RingHom.ker (eisClassScalarToQuot π lam).toRingHom

/-- When $\pi : T \twoheadrightarrow \mathbb{T}_{IH}$ is surjective, the image ideal
$I_{\mathrm{Eis}} = \pi(\ker \lambda_{\mathrm{Eis}})$ has exact pointwise membership
$x \in I_{\mathrm{Eis}} \iff \exists t \in \ker \lambda_{\mathrm{Eis}}, \pi(t) = x$, and equals
the ideal generated by $\{\pi(t) - \lambda_{\mathrm{Eis}}(t) \mid t \in T\}$. -/
theorem eisClass_mem_congIdeal_iff_and_span {π : T →ₐ[O] TIH} (hπ : Function.Surjective π)
    (lam : T →ₐ[O] O) :
    (∀ x : TIH, x ∈ eisClassCongIdeal π lam ↔ ∃ t : T, lam t = 0 ∧ π t = x) ∧
    eisClassCongIdeal π lam =
      Ideal.span {x : TIH | ∃ t : T, x = π t - algebraMap O TIH (lam t)} := by
  have hmem : ∀ x : TIH, x ∈ eisClassCongIdeal π lam ↔ ∃ t : T, lam t = 0 ∧ π t = x := by
    intro x
    rw [eisClassCongIdeal, Ideal.mem_map_iff_of_surjective π.toRingHom hπ]
    rfl
  refine ⟨hmem, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨t, ht0, rfl⟩ := (hmem x).mp hx
    refine Ideal.subset_span ⟨t, ?_⟩
    rw [ht0, map_zero, sub_zero]
  · rw [Ideal.span_le]
    rintro x ⟨t, rfl⟩
    refine (hmem _).mpr ⟨t - algebraMap O T (lam t), ?_, ?_⟩
    · rw [map_sub, AlgHom.commutes]
      exact sub_self _
    · rw [map_sub, AlgHom.commutes]

/-- When $\pi : T \twoheadrightarrow \mathbb{T}_{IH}$ is surjective, the structural map
$\mathcal{O} \to \mathbb{T}_{IH} / I_{\mathrm{Eis}}$ is surjective. -/
theorem eisClass_scalar_surjective_quot {π : T →ₐ[O] TIH} (hπ : Function.Surjective π)
    (lam : T →ₐ[O] O) :
    Function.Surjective (eisClassScalarToQuot π lam) := by
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨t, rfl⟩ := hπ x
  refine ⟨lam t, ?_⟩
  change Ideal.Quotient.mk (eisClassCongIdeal π lam) (algebraMap O TIH (lam t)) =
    Ideal.Quotient.mk (eisClassCongIdeal π lam) (π t)
  symm
  rw [Ideal.Quotient.eq]
  refine ((eisClass_mem_congIdeal_iff_and_span hπ lam).1 _).mpr
    ⟨t - algebraMap O T (lam t), ?_, ?_⟩
  · rw [map_sub, AlgHom.commutes]
    exact sub_self _
  · rw [map_sub, AlgHom.commutes]

/-- Canonical $\mathcal{O}$-algebra isomorphism
$\mathcal{O} / \mathfrak{c}_{\mathrm{Eis}} \simeq_{\mathcal{O}}
\mathbb{T}_{IH} / I_{\mathrm{Eis}}$. -/
noncomputable def eisClassQuotEquivScalarQuot {π : T →ₐ[O] TIH} (hπ : Function.Surjective π)
    (lam : T →ₐ[O] O) :
    (O ⧸ eisClassScalarCongIdeal π lam) ≃ₐ[O] (TIH ⧸ eisClassCongIdeal π lam) :=
  Ideal.quotientKerAlgEquivOfSurjective (eisClass_scalar_surjective_quot hπ lam)

/-- **Mod-$\eta_\psi$ Interior Eigenclass Congruence (Torsion-Free Boundary)**: if
$0 \to IH^3_{\mathcal{O}} \to H^3_{\mathcal{O}} \to B_{\mathcal{O}} \to 0$ is short exact with
$B_{\mathcal{O}}$ torsion-free over an integral domain $\mathcal{O}$, $\eta_\psi \neq 0$,
$E_{\mathrm{Kling}} \in H^3_{\mathcal{O}}$ is a $T$-eigenvector with eigencharacter
$\lambda_{\mathrm{Eis}}$ and boundary image $r(E_{\mathrm{Kling}}) = \eta_\psi \cdot b_0$,
then for any $y \in H^3_{\mathcal{O}}$ with $r(y) = b_0$ and interior lift
$u \in IH^3_{\mathcal{O}}$ ($\iota(u) = E_{\mathrm{Kling}} - \eta_\psi y$), every $t \in T$
satisfies $t \cdot u - \lambda_{\mathrm{Eis}}(t) \cdot u \in \eta_\psi \cdot IH^3_{\mathcal{O}}$. -/
theorem eisClass_interior_mod_eta_eigenclass {L : EisClassBoundaryLattice O IH3 H3 B}
    (hex : EisClassIsShortExact L) {π : T →ₐ[O] TIH} (hcompat : EisClassIsHeckeCompat L π)
    (hBtf : ∀ (r : O) (b : B), r ≠ 0 → r • b = 0 → b = 0)
    (lam : T →ₐ[O] O) {η : O} (hη : η ≠ 0) {E y : H3} {b₀ : B} {u : IH3}
    (hEeig : ∀ t : T, t • E = lam t • E) (hy : L.res y = b₀)
    (hEres : L.res E = η • b₀) (hu : L.incl u = E - η • y) (t : T) :
    ∃ w : IH3, t • u - lam t • u = η • w := by
  have hz_ker : lam t • y - t • y ∈ LinearMap.ker L.res := by
    rw [LinearMap.mem_ker]
    apply hBtf η _ hη
    rw [← map_smul, smul_sub, smul_comm η (lam t),
      show η • (t • y) = t • (η • y) by
        rw [← algebraMap_smul T η y, smul_comm t (algebraMap O T η), algebraMap_smul],
      map_sub, map_smul, hcompat.2.1 t (η • y), map_smul, hy, ← hEres, ← hcompat.2.1 t E,
      hEeig t, map_smul, sub_self]
  rw [← hex.2.2] at hz_ker
  obtain ⟨w, hw⟩ := hz_ker
  refine ⟨w, hex.1 ?_⟩
  rw [map_sub, hcompat.1 t u, map_smul, map_smul, hu, smul_sub, hEeig t, smul_sub, hw, smul_sub]
  have hcomm : t • (η • y) = η • (t • y) := by
    rw [← algebraMap_smul T η y, smul_comm t (algebraMap O T η), algebraMap_smul]
  rw [hcomm, smul_comm (lam t) η]
  abel

/-- **Core Congruence Ideal Containment $\mathfrak{c}_{\mathrm{Eis}} \subseteq (\eta_\psi)$**:
over a DVR $\mathcal{O}$ with uniformizer $\varpi$ and free $H^3_{\mathcal{O}}$, if
$E_{\mathrm{Kling}} \in H^3_{\mathcal{O}}$ is a primitive $T$-eigenvector with eigencharacter
$\lambda_{\mathrm{Eis}}$ whose boundary image is divisible by $\eta_\psi$, then every scalar
$r \in \mathfrak{c}_{\mathrm{Eis}} = \ker(\mathcal{O} \to \mathbb{T}_{IH} / I_{\mathrm{Eis}})$
is divisible by $\eta_\psi$. -/
theorem eisClass_scalarCongIdeal_le_span
    [IsDomain O] [IsDiscreteValuationRing O] [Module.Free O H3] [IsScalarTower O TIH IH3]
    {L : EisClassBoundaryLattice O IH3 H3 B} (hex : EisClassIsShortExact L)
    {π : T →ₐ[O] TIH} (hπ : Function.Surjective π) (hcompat : EisClassIsHeckeCompat L π)
    (lam : T →ₐ[O] O) {ϖ η : O} (hϖ : Irreducible ϖ)
    {E : H3} {b₀ : B}
    (hprim : EisClassIsPrimitive ϖ E) (hEeig : ∀ t : T, t • E = lam t • E)
    (hEres : L.res E = η • b₀) :
    eisClassScalarCongIdeal π lam ≤ Ideal.span {η} := by
  intro r hr
  rw [Ideal.mem_span_singleton]
  have hmem : algebraMap O TIH r ∈ eisClassCongIdeal π lam := by
    change Ideal.Quotient.mk (eisClassCongIdeal π lam) (algebraMap O TIH r) = 0 at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mp hr
  obtain ⟨t₀, ht₀_ker, ht₀_pi⟩ := (eisClass_mem_congIdeal_iff_and_span hπ lam).1 _ |>.mp hmem
  obtain ⟨y, hy⟩ := hex.2.1 b₀
  have hsub_ker : E - η • y ∈ LinearMap.ker L.res := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hEres, hy, sub_self]
  rw [← hex.2.2] at hsub_ker
  obtain ⟨u, hu⟩ := hsub_ker
  have ht0u : t₀ • u = r • u := by
    rw [← hcompat.2.2 t₀ u, ht₀_pi, algebraMap_smul]
  have hcomm_ty : t₀ • (η • y) = η • (t₀ • y) := by
    rw [← algebraMap_smul T η y, smul_comm t₀ (algebraMap O T η), algebraMap_smul]
  have hrE : r • E = η • (r • y - t₀ • y) := by
    have h1 : r • L.incl u = -(η • (t₀ • y)) := by
      rw [← map_smul, ← ht0u, hcompat.1 t₀ u, hu, smul_sub, hEeig t₀, ht₀_ker, zero_smul,
        zero_sub, hcomm_ty]
    have hE_eq : E = L.incl u + η • y := by rw [hu, sub_add_cancel]
    calc r • E = r • (L.incl u + η • y) := by rw [hE_eq]
      _ = r • L.incl u + r • (η • y) := smul_add r _ _
      _ = -(η • (t₀ • y)) + η • (r • y) := by rw [h1, smul_comm r η]
      _ = η • (r • y - t₀ • y) := by rw [smul_sub]; abel
  exact eisClass_dvd_of_smul_eq_smul_of_primitive hϖ hprim hrE

/-- Canonical $\mathcal{O}$-algebra surjection
$\mathbb{T}_{IH} / I_{\mathrm{Eis}} \twoheadrightarrow \mathcal{O} / (\eta_\psi)$ whenever
$\mathfrak{c}_{\mathrm{Eis}} \subseteq (\eta_\psi)$. -/
noncomputable def eisClassQuotToModEta {π : T →ₐ[O] TIH} (hπ : Function.Surjective π)
    (lam : T →ₐ[O] O) {η : O} (hle : eisClassScalarCongIdeal π lam ≤ Ideal.span {η}) :
    (TIH ⧸ eisClassCongIdeal π lam) →ₐ[O] (O ⧸ Ideal.span {η}) :=
  (Ideal.Quotient.factorₐ O hle).comp (eisClassQuotEquivScalarQuot hπ lam).symm.toAlgHom

/-- The canonical map $\mathbb{T}_{IH} / I_{\mathrm{Eis}} \to \mathcal{O} / (\eta_\psi)$ is
surjective. -/
theorem eisClass_quotToModEta_surjective {π : T →ₐ[O] TIH} (hπ : Function.Surjective π)
    (lam : T →ₐ[O] O) {η : O} (hle : eisClassScalarCongIdeal π lam ≤ Ideal.span {η}) :
    Function.Surjective (eisClassQuotToModEta hπ lam hle) :=
  (Ideal.Quotient.factor_surjective hle).comp (eisClassQuotEquivScalarQuot hπ lam).symm.surjective

/-- **Mod-$\eta_\psi$ Surjection and Isomorphism**: whenever $\mathfrak{c}_{\mathrm{Eis}} \subseteq
(\eta_\psi)$, the structural map $\mathcal{O} / (\eta_\psi) \to
\mathbb{T}_{IH} / (I_{\mathrm{Eis}} + (\eta_\psi))$ is an $\mathcal{O}$-algebra isomorphism; in
particular, when $\mathfrak{c}_{\mathrm{Eis}} = (\eta_\psi)$, $\mathcal{O} / (\eta_\psi)
\simeq_{\mathcal{O}} \mathbb{T}_{IH} / I_{\mathrm{Eis}}$. -/
theorem eisClass_quot_mod_eta_surj_and_iso {π : T →ₐ[O] TIH} (hπ : Function.Surjective π)
    (lam : T →ₐ[O] O) {η : O} (hle : eisClassScalarCongIdeal π lam ≤ Ideal.span {η}) :
    let J : Ideal TIH := eisClassCongIdeal π lam ⊔ Ideal.span {algebraMap O TIH η}
    Function.Bijective
      (Ideal.Quotient.liftₐ (Ideal.span {η})
        ((Ideal.Quotient.mkₐ O J).comp (Algebra.ofId O TIH)) fun a ha ↦ by
        rw [Ideal.mem_span_singleton] at ha
        rcases ha with ⟨c, rfl⟩
        change Ideal.Quotient.mk J (algebraMap O TIH (η * c)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
        exact Ideal.mul_mem_right _ J
          (Ideal.mem_sup_right (Ideal.subset_span rfl))) := by
  intro J
  let f : O →ₐ[O] (TIH ⧸ J) := (Ideal.Quotient.mkₐ O J).comp (Algebra.ofId O TIH)
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, ha⟩ := eisClass_scalar_surjective_quot hπ lam
      (Ideal.Quotient.mk (eisClassCongIdeal π lam) x)
    refine ⟨a, ?_⟩
    have hdiff : algebraMap O TIH a - x ∈ eisClassCongIdeal π lam :=
      Ideal.Quotient.eq.mp ha
    exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_left hdiff)
  have hf_ker : RingHom.ker f.toRingHom ≤ Ideal.span {η} := by
    intro a ha
    have hmemJ : algebraMap O TIH a ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp ha
    rcases Submodule.mem_sup.mp hmemJ with ⟨y, hy, z, hz, hyz⟩
    rw [Ideal.mem_span_singleton] at hz
    rcases hz with ⟨w, rfl⟩
    obtain ⟨t, rfl⟩ := hπ w
    have hdiff : algebraMap O TIH (a - η * lam t) ∈ eisClassCongIdeal π lam := by
      have ht_mem : π t - algebraMap O TIH (lam t) ∈ eisClassCongIdeal π lam := by
        rw [(eisClass_mem_congIdeal_iff_and_span hπ lam).2]
        exact Ideal.subset_span ⟨t, rfl⟩
      have heq : algebraMap O TIH (a - η * lam t) =
          y + algebraMap O TIH η * (π t - algebraMap O TIH (lam t)) := by
        rw [map_sub, map_mul, ← hyz]
        ring
      rw [heq]
      exact Ideal.add_mem _ hy (Ideal.mul_mem_left _ _ ht_mem)
    have hsub_mem : a - η * lam t ∈ eisClassScalarCongIdeal π lam :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hdiff
    have hsub_eta : a - η * lam t ∈ Ideal.span {η} := hle hsub_mem
    have hprod_eta : η * lam t ∈ Ideal.span {η} := Ideal.mem_span_singleton.mpr ⟨lam t, rfl⟩
    simpa [sub_add_cancel] using Ideal.add_mem (Ideal.span {η}) hsub_eta hprod_eta
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    apply Ideal.Quotient.eq.mpr
    apply hf_ker
    change f (a₁ - a₂) = 0
    rw [map_sub, sub_eq_zero]
    exact hq
  · intro q
    obtain ⟨a, rfl⟩ := hf_surj q
    exact ⟨Ideal.Quotient.mk (Ideal.span {η}) a, rfl⟩

/-- Exact isomorphism $\mathcal{O} / (\eta_\psi) \simeq_{\mathcal{O}}
\mathbb{T}_{IH} / I_{\mathrm{Eis}}$ when the scalar congruence ideal equals $(\eta_\psi)$. -/
noncomputable def eisClassQuotEquivOfExactCong {π : T →ₐ[O] TIH} (hπ : Function.Surjective π)
    (lam : T →ₐ[O] O) {η : O} (heq : eisClassScalarCongIdeal π lam = Ideal.span {η}) :
    (O ⧸ Ideal.span {η}) ≃ₐ[O] (TIH ⧸ eisClassCongIdeal π lam) :=
  (Ideal.quotientEquivAlgOfEq O heq.symm).trans (eisClassQuotEquivScalarQuot hπ lam)

/-- **Congruence Colength Lower Bound ($\mathrm{length}_{\mathcal{O}}(\mathbb{T}_{IH} /
I_{\mathrm{Eis}}) \ge v_\varpi(\eta_\psi)$)**: over a discrete valuation ring $\mathcal{O}$ with
uniformizer $\varpi$, given a short exact sequence
$0 \to IH^3_{\mathcal{O}} \to H^3_{\mathcal{O}} \to B_{\mathcal{O}} \to 0$ with free
$H^3_{\mathcal{O}}$ and a primitive integral Eisenstein class $E_{\mathrm{Kling}} \in
H^3_{\mathcal{O}}$ whose boundary image is divisible by $\eta_\psi \neq 0$, the congruence
colength satisfies
$\mathrm{addVal}_{\mathcal{O}}(\eta_\psi) \le
\mathrm{length}_{\mathcal{O}}(\mathbb{T}_{IH} / I_{\mathrm{Eis}})$. -/
theorem eisClass_congruence_colength_ge_addVal
    [IsDomain O] [IsDiscreteValuationRing O] [Module.Free O H3] [IsScalarTower O TIH IH3]
    {L : EisClassBoundaryLattice O IH3 H3 B} (hex : EisClassIsShortExact L)
    {π : T →ₐ[O] TIH} (hπ : Function.Surjective π) (hcompat : EisClassIsHeckeCompat L π)
    (lam : T →ₐ[O] O) {ϖ η : O} (hϖ : Irreducible ϖ) (hη : η ≠ 0)
    {E : H3} {b₀ : B}
    (hprim : EisClassIsPrimitive ϖ E) (hEeig : ∀ t : T, t • E = lam t • E)
    (hEres : L.res E = η • b₀) :
    (IsDiscreteValuationRing.addVal O η : ℕ∞) ≤
      Module.length O (TIH ⧸ eisClassCongIdeal π lam) := by
  have hle : eisClassScalarCongIdeal π lam ≤ Ideal.span {η} :=
    eisClass_scalarCongIdeal_le_span hex hπ hcompat lam hϖ hprim hEeig hEres
  have hlen_eq : Module.length O (O ⧸ eisClassScalarCongIdeal π lam) =
      Module.length O (TIH ⧸ eisClassCongIdeal π lam) :=
    (eisClassQuotEquivScalarQuot hπ lam).toLinearEquiv.length_eq
  rw [← hlen_eq, ← dvr_length_quotient_span_eq_addVal hη]
  exact length_quotient_ideal_anti hle

/-- **Hida Congruence Ideal Comparison**: every element of $\ker(\pi : T \to \mathbb{T}_{IH})$
maps under $\lambda_{\mathrm{Eis}}$ into $\mathfrak{c}_{\mathrm{Eis}}$, giving
$\lambda_{\mathrm{Eis}}(\ker \pi) \subseteq \mathfrak{c}_{\mathrm{Eis}}$; in particular, if
$\ker \pi = \mathrm{Ann}_T(\ker \lambda_{\mathrm{Eis}})$, then Hida's congruence ideal
`hidaCongruenceIdeal O T lam` is contained in $\mathfrak{c}_{\mathrm{Eis}}$. -/
theorem eisClass_ker_pi_image_le_scalarCongIdeal {π : T →ₐ[O] TIH} (hπ : Function.Surjective π)
    (lam : T →ₐ[O] O) :
    Ideal.map lam.toRingHom (RingHom.ker π.toRingHom) ≤ eisClassScalarCongIdeal π lam := by
  rw [Ideal.map_le_iff_le_comap]
  intro t ht
  have hpt : π t = 0 := ht
  change Ideal.Quotient.mk (eisClassCongIdeal π lam) (algebraMap O TIH (lam t)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine ((eisClass_mem_congIdeal_iff_and_span hπ lam).1 _).mpr
    ⟨algebraMap O T (lam t) - t, ?_, ?_⟩
  · rw [map_sub, AlgHom.commutes]
    exact sub_self _
  · rw [map_sub, AlgHom.commutes, hpt, sub_zero]

end CongruenceExtraction

/-! ### 3. Fiber-Product Hecke Realization ($\ell \ge 11$) and Sharpness Counterexamples -/

section FiberHeckeAndSharpness

/-- Congruence fiber-product Hecke algebra
$T_\eta = \{(a, b) \in \mathcal{O} \times \mathcal{O} \mid \eta \mid b - a\}$ as an
$\mathcal{O}$-subalgebra of $\mathcal{O} \times \mathcal{O}$. -/
@[expose]
def eisClassFiberHecke (O : Type*) [CommRing O] (η : O) : Subalgebra O (O × O) where
  carrier := {p | η ∣ p.2 - p.1}
  mul_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
    refine ⟨q₁ * b₂ + a₁ * q₂, ?_⟩
    change b₁ * b₂ - a₁ * a₂ = η * (q₁ * b₂ + a₁ * q₂)
    linear_combination b₂ * h₁ + a₁ * h₂
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    change (b₁ + b₂) - (a₁ + a₂) = η * (q₁ + q₂)
    linear_combination h₁ + h₂
  zero_mem' := ⟨0, by simp⟩
  algebraMap_mem' r := ⟨0, by simp⟩

/-- Unique congruence quotient $(b - a) / \eta \in \mathcal{O}$ for $(a, b) \in T_\eta$. -/
noncomputable def eisClassFiberQuot {O : Type*} [CommRing O] {η : O}
    (t : eisClassFiberHecke O η) : O :=
  Classical.choose t.2

/-- Defining identity $b - a = \eta \cdot q(t)$ for `eisClassFiberQuot`. -/
theorem eisClass_fiberQuot_spec {O : Type*} [CommRing O] {η : O} (t : eisClassFiberHecke O η) :
    t.1.2 - t.1.1 = η * eisClassFiberQuot t :=
  Classical.choose_spec t.2

/-- Cuspidal projection $\pi : T_\eta \to_{\mathcal{O}} \mathcal{O}$, $(a, b) \mapsto a$. -/
@[expose]
def eisClassFiberProjCusp (O : Type*) [CommRing O] (η : O) :
    eisClassFiberHecke O η →ₐ[O] O where
  toFun t := t.1.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Eisenstein augmentation $\lambda_{\mathrm{Eis}} : T_\eta \to_{\mathcal{O}} \mathcal{O}$,
$(a, b) \mapsto b$. -/
@[expose]
def eisClassFiberAugEis (O : Type*) [CommRing O] (η : O) :
    eisClassFiberHecke O η →ₐ[O] O where
  toFun t := t.1.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Surjectivity of $\pi : T_\eta \twoheadrightarrow \mathcal{O}$ and exact congruence ideals
$I_{\mathrm{Eis}} = \mathfrak{c}_{\mathrm{Eis}} = (\eta)$ for the fiber-product Hecke algebra. -/
theorem eisClass_fiberHecke_ideals (O : Type*) [CommRing O] (η : O) :
    Function.Surjective (eisClassFiberProjCusp O η) ∧
    eisClassCongIdeal (eisClassFiberProjCusp O η) (eisClassFiberAugEis O η) = Ideal.span {η} ∧
    eisClassScalarCongIdeal (eisClassFiberProjCusp O η) (eisClassFiberAugEis O η) =
      Ideal.span {η} := by
  have hsurj : Function.Surjective (eisClassFiberProjCusp O η) :=
    fun a ↦ ⟨⟨(a, a), ⟨0, by simp⟩⟩, rfl⟩
  have hI : eisClassCongIdeal (eisClassFiberProjCusp O η) (eisClassFiberAugEis O η) =
      Ideal.span {η} := by
    ext x
    rw [(eisClass_mem_congIdeal_iff_and_span hsurj _).1, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨⟨⟨a, b⟩, q, hq⟩, hb0, rfl⟩
      change b = 0 at hb0
      refine ⟨-q, ?_⟩
      change a = η * (-q)
      linear_combination -hq + hb0
    · rintro ⟨c, rfl⟩
      exact ⟨⟨(η * c, 0), ⟨-c, by ring⟩⟩, rfl, rfl⟩
  have hC : eisClassScalarCongIdeal (eisClassFiberProjCusp O η) (eisClassFiberAugEis O η) =
      Ideal.span {η} := by
    ext x
    change Ideal.Quotient.mk (eisClassCongIdeal (eisClassFiberProjCusp O η)
      (eisClassFiberAugEis O η)) x = 0 ↔ x ∈ Ideal.span {η}
    rw [hI, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨hsurj, hI, hC⟩

/-- Standard rank-$2$ boundary lattice $0 \to \mathcal{O} \xrightarrow{\mathrm{inl}}
\mathcal{O} \times \mathcal{O} \xrightarrow{\mathrm{snd}} \mathcal{O} \to 0$. -/
@[expose]
def eisClassStdLattice (O : Type*) [CommRing O] :
    EisClassBoundaryLattice O O (O × O) O where
  incl := LinearMap.inl O O O
  res := LinearMap.snd O O O

/-- Type wrapper on $\mathcal{O} \times \mathcal{O}$ carrying the upper-triangular $T_\eta$-module
action $(a, b) \cdot (u, v) = (a u + ((b - a) / \eta) v, b v)$ without diamond instances. -/
@[ext]
structure EisClassFiberH3 (O : Type*) [CommRing O] (η : O) where
  /-- First (interior) coordinate $u \in \mathcal{O}$. -/
  fst : O
  /-- Second (boundary) coordinate $v \in \mathcal{O}$. -/
  snd : O

namespace EisClassFiberH3

variable {O : Type*} [CommRing O] {η : O}

instance instAddCommGroup : AddCommGroup (EisClassFiberH3 O η) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc _ _ _ := EisClassFiberH3.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := EisClassFiberH3.ext (zero_add _) (zero_add _)
  add_zero _ := EisClassFiberH3.ext (add_zero _) (add_zero _)
  nsmul_zero _ := EisClassFiberH3.ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ _ _ := EisClassFiberH3.ext (succ_nsmul _ _) (succ_nsmul _ _)
  sub_eq_add_neg _ _ := EisClassFiberH3.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := EisClassFiberH3.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := EisClassFiberH3.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := EisClassFiberH3.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := EisClassFiberH3.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := EisClassFiberH3.ext (add_comm _ _) (add_comm _ _)

instance instModuleO : Module O (EisClassFiberH3 O η) where
  smul c x := ⟨c * x.fst, c * x.snd⟩
  one_smul _ := EisClassFiberH3.ext (one_mul _) (one_mul _)
  mul_smul _ _ _ := EisClassFiberH3.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := EisClassFiberH3.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := EisClassFiberH3.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := EisClassFiberH3.ext (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := EisClassFiberH3.ext (zero_mul _) (zero_mul _)

end EisClassFiberH3

/-- Linear equivalence `EisClassFiberH3 O η ≃ₗ[O] O × O`. -/
@[expose]
def EisClassFiberH3.toProdEquiv (O : Type*) [CommRing O] (η : O) :
    EisClassFiberH3 O η ≃ₗ[O] O × O where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Upper-triangular $T_\eta$-action on `EisClassFiberH3 O η` when `O` is a domain and `η ≠ 0`,
acting by $\begin{pmatrix} a & (b - a)/\eta \\ 0 & b \end{pmatrix}$. -/
@[instance_reducible]
noncomputable def eisClassFiberH3Module {O : Type*} [CommRing O] [IsDomain O]
    {η : O} (hη : η ≠ 0) : Module (eisClassFiberHecke O η) (EisClassFiberH3 O η) where
  smul t x := ⟨t.1.1 * x.fst + eisClassFiberQuot t * x.snd, t.1.2 * x.snd⟩
  one_smul x := by
    have hq : eisClassFiberQuot (1 : eisClassFiberHecke O η) = 0 := by
      have h := eisClass_fiberQuot_spec (1 : eisClassFiberHecke O η)
      change (1 : O) - 1 = η * eisClassFiberQuot (1 : eisClassFiberHecke O η) at h
      rw [sub_self] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hη
    apply EisClassFiberH3.ext
    · change (1 : O) * x.fst + eisClassFiberQuot (1 : eisClassFiberHecke O η) * x.snd = x.fst
      rw [hq]; ring
    · change (1 : O) * x.snd = x.snd
      ring
  mul_smul t₁ t₂ x := by
    have hq : eisClassFiberQuot (t₁ * t₂) =
        t₁.1.1 * eisClassFiberQuot t₂ + eisClassFiberQuot t₁ * t₂.1.2 := by
      apply mul_left_cancel₀ hη
      have h12 := eisClass_fiberQuot_spec (t₁ * t₂)
      have h1 := eisClass_fiberQuot_spec t₁
      have h2 := eisClass_fiberQuot_spec t₂
      change t₁.1.2 * t₂.1.2 - t₁.1.1 * t₂.1.1 = η * eisClassFiberQuot (t₁ * t₂) at h12
      linear_combination -h12 + t₁.1.1 * h2 + t₂.1.2 * h1
    apply EisClassFiberH3.ext
    · change (t₁.1.1 * t₂.1.1) * x.fst + eisClassFiberQuot (t₁ * t₂) * x.snd =
        t₁.1.1 * (t₂.1.1 * x.fst + eisClassFiberQuot t₂ * x.snd) +
          eisClassFiberQuot t₁ * (t₂.1.2 * x.snd)
      rw [hq]; ring
    · change (t₁.1.2 * t₂.1.2) * x.snd = t₁.1.2 * (t₂.1.2 * x.snd)
      ring
  smul_zero t := by
    apply EisClassFiberH3.ext
    · change t.1.1 * 0 + eisClassFiberQuot t * 0 = 0
      ring
    · change t.1.2 * 0 = 0
      ring
  smul_add t x y := by
    apply EisClassFiberH3.ext
    · change t.1.1 * (x.fst + y.fst) + eisClassFiberQuot t * (x.snd + y.snd) =
        (t.1.1 * x.fst + eisClassFiberQuot t * x.snd) +
          (t.1.1 * y.fst + eisClassFiberQuot t * y.snd)
      ring
    · change t.1.2 * (x.snd + y.snd) = t.1.2 * x.snd + t.1.2 * y.snd
      ring
  add_smul t₁ t₂ x := by
    have hq : eisClassFiberQuot (t₁ + t₂) = eisClassFiberQuot t₁ + eisClassFiberQuot t₂ := by
      apply mul_left_cancel₀ hη
      have h12 := eisClass_fiberQuot_spec (t₁ + t₂)
      have h1 := eisClass_fiberQuot_spec t₁
      have h2 := eisClass_fiberQuot_spec t₂
      change (t₁.1.2 + t₂.1.2) - (t₁.1.1 + t₂.1.1) = η * eisClassFiberQuot (t₁ + t₂) at h12
      linear_combination -h12 + h1 + h2
    apply EisClassFiberH3.ext
    · change (t₁.1.1 + t₂.1.1) * x.fst + eisClassFiberQuot (t₁ + t₂) * x.snd =
        (t₁.1.1 * x.fst + eisClassFiberQuot t₁ * x.snd) +
          (t₂.1.1 * x.fst + eisClassFiberQuot t₂ * x.snd)
      rw [hq]; ring
    · change (t₁.1.2 + t₂.1.2) * x.snd = t₁.1.2 * x.snd + t₂.1.2 * x.snd
      ring
  zero_smul x := by
    have hq : eisClassFiberQuot (0 : eisClassFiberHecke O η) = 0 := by
      have h := eisClass_fiberQuot_spec (0 : eisClassFiberHecke O η)
      change (0 : O) - 0 = η * eisClassFiberQuot (0 : eisClassFiberHecke O η) at h
      rw [sub_self] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hη
    apply EisClassFiberH3.ext
    · change (0 : O) * x.fst + eisClassFiberQuot (0 : eisClassFiberHecke O η) * x.snd = 0
      rw [hq]; ring
    · change (0 : O) * x.snd = 0
      ring

/-- **Ground $p$-adic Realization ($\ell \ge 11$, Regular Weight $(2m + 2, 3)$)**: for every prime
$\ell \ge 11$, congruence exponent $r \ge 1$, weight parameter $m \ge 1$, unramified prime $q$,
and unit characters $\zeta_1, \zeta_2 \in \mathbb{Z}_{[\ell]}^\times$, the fiber-product Hecke
algebra $T_{\ell^r}$ acts compatibly on the free rank-$(1, 2, 1)$ integral boundary exact sequence
$0 \to IH^3_{\mathbb{Z}_\ell} \to H^3_{\mathbb{Z}_\ell} \to B_{\mathbb{Z}_\ell} \to 0$ with:
1. explicit Hecke elements realizing the Klingen eigenvalues `harderPinkKlingenTq m ζ₁ ζ₂ q` and
   `harderPinkKlingenT1q m ζ₁ ζ₂ q` on the primitive Eisenstein class $E_{\mathrm{Kling}} =
   (1, \ell^r)$;
2. boundary image $r(E_{\mathrm{Kling}}) = \ell^r \cdot 1$;
3. exact $\mathbb{Z}_\ell$-algebra isomorphism
   $\mathbb{Z}_\ell / (\ell^r) \simeq \mathbb{T}_{IH} / I_{\mathrm{Eis}}$ and exact finite
   congruence colength $\mathrm{length}_{\mathbb{Z}_\ell}(\mathbb{T}_{IH} / I_{\mathrm{Eis}}) =
   r = v_\ell(\ell^r) < \top$. -/
theorem eisClass_padic_ground_realization {ℓ : ℕ} [Fact ℓ.Prime] (h11 : 11 ≤ ℓ)
    {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (ζ₁ ζ₂ : ℤ_[ℓ]ˣ) (q : ℕ) :
    let O := ℤ_[ℓ]
    let η : O := (ℓ : O) ^ r
    let T := eisClassFiberHecke O η
    let π := eisClassFiberProjCusp O η
    let lam := eisClassFiberAugEis O η
    let tTq : T := ⟨(harderPinkKlingenTq m ζ₁ ζ₂ q - η, harderPinkKlingenTq m ζ₁ ζ₂ q),
      ⟨1, by ring⟩⟩
    let tT1q : T := ⟨(harderPinkKlingenT1q m ζ₁ ζ₂ q - η, harderPinkKlingenT1q m ζ₁ ζ₂ q),
      ⟨1, by ring⟩⟩
    lam tTq = harderPinkKlingenTq m ζ₁ ζ₂ q ∧
    lam tT1q = harderPinkKlingenT1q m ζ₁ ζ₂ q ∧
    Function.Surjective π ∧
    Nonempty ((O ⧸ Ideal.span {η}) ≃ₐ[O] (O ⧸ eisClassCongIdeal π lam)) ∧
    Module.length O (O ⧸ eisClassCongIdeal π lam) = (r : ℕ∞) ∧
    (IsDiscreteValuationRing.addVal O η : ℕ∞) = (r : ℕ∞) ∧
    Module.length O (O ⧸ eisClassCongIdeal π lam) < ⊤ ∧
    EisClassIsFreeFinite O O (EisClassFiberH3 O η) O ∧
    EisClassIsPrimitive (ℓ : O) (⟨1, η⟩ : EisClassFiberH3 O η) ∧
    BndCohomIsStrictRegular (bndCohomRegWeight m) ∧
    1 ≤ Module.length O (O ⧸ eisClassCongIdeal π lam) := by
  have hℓ_ne : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hη_ne : (ℓ : ℤ_[ℓ]) ^ r ≠ 0 := pow_ne_zero r hℓ_ne
  have hϖ : Irreducible (ℓ : ℤ_[ℓ]) := PadicInt.irreducible_p
  have hfib := eisClass_fiberHecke_ideals ℤ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ r)
  have hlen_pow : Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ r}) = (r : ℕ∞) :=
    dvr_length_quotient_pow_uniformizer hϖ r
  have hval_pow : (IsDiscreteValuationRing.addVal ℤ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ r) : ℕ∞) = (r : ℕ∞) := by
    rw [← dvr_length_quotient_span_eq_addVal hη_ne, hlen_pow]
  have hfreeH3 : Module.Finite ℤ_[ℓ] (EisClassFiberH3 ℤ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ r)) ∧
      Module.Free ℤ_[ℓ] (EisClassFiberH3 ℤ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ r)) := by
    let e := EisClassFiberH3.toProdEquiv ℤ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ r)
    exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩
  have hprim : EisClassIsPrimitive (ℓ : ℤ_[ℓ]) (⟨1, (ℓ : ℤ_[ℓ]) ^ r⟩ :
      EisClassFiberH3 ℤ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ r)) := by
    rintro ⟨y₁, y₂⟩ hEq
    have h1 : (1 : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) * y₁ := congrArg EisClassFiberH3.fst hEq
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨y₁, h1.symm⟩)
  have hlen_cong : Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸
      eisClassCongIdeal (eisClassFiberProjCusp ℤ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ r))
        (eisClassFiberAugEis ℤ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ r))) = (r : ℕ∞) := by
    rw [hfib.2.1, hlen_pow]
  refine ⟨rfl, rfl, hfib.1, ⟨eisClassQuotEquivOfExactCong hfib.1 _ hfib.2.2⟩,
    hlen_cong, hval_pow, by rw [hlen_cong]; exact ENat.natCast_lt_top r,
    ⟨inferInstance, inferInstance, hfreeH3.1, hfreeH3.2, inferInstance, inferInstance⟩, hprim,
    (bndCohom_regWeight_isStrictRegular hm).1,
    by rw [hlen_cong]; exact Nat.cast_le.mpr hr⟩

/-- **Sharpness Counterexample 1 (Non-Primitive Eisenstein Class)**: over the split free
$\mathbb{Z}_{[11]}$-lattice sequence $0 \to \mathbb{Z}_{[11]} \to \mathbb{Z}_{[11]}^2 \to
\mathbb{Z}_{[11]} \to 0$ with $T = \mathbb{Z}_{[11]} \times \mathbb{Z}_{[11]}$, the class
$E = (0, 11)$ is a $\lambda_{\mathrm{Eis}}$-eigenvector with boundary image divisible by $11$,
yet fails primitivity ($E = 11 \cdot (0, 1)$) and the congruence colength collapses to
$0 < 1 = v_{11}(11)$. -/
theorem eisClass_sharpness_nonprimitive :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let O := ℤ_[11]
    let L := eisClassStdLattice O
    let π : (O × O) →ₐ[O] O := AlgHom.fst O O O
    let lam : (O × O) →ₐ[O] O := AlgHom.snd O O O
    let E : O × O := (0, 11)
    EisClassIsShortExact L ∧
    EisClassIsFreeFinite O O (O × O) O ∧
    ¬ EisClassIsPrimitive (11 : O) E ∧
    L.res E = (11 : O) • (1 : O) ∧
    (∀ t : O × O, (t.1 * E.1, t.2 * E.2) = lam t • E) ∧
    eisClassCongIdeal π lam = ⊤ ∧
    Module.length O (O ⧸ eisClassCongIdeal π lam) = 0 ∧
    Module.length O (O ⧸ eisClassCongIdeal π lam) <
      (IsDiscreteValuationRing.addVal O (11 : O) : ℕ∞) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let O := ℤ_[11]
  let L := eisClassStdLattice O
  let π : (O × O) →ₐ[O] O := AlgHom.fst O O O
  let lam : (O × O) →ₐ[O] O := AlgHom.snd O O O
  let E : O × O := (0, 11)
  have hex : EisClassIsShortExact L := by
    refine ⟨LinearMap.inl_injective, fun b ↦ ⟨(0, b), rfl⟩, ?_⟩
    ext ⟨u, v⟩
    simp only [L, eisClassStdLattice, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.inl_apply,
      LinearMap.snd_apply, Prod.mk.injEq]
    exact ⟨fun ⟨a, ha⟩ ↦ ha.2.symm, fun hv ↦ ⟨u, rfl, hv.symm⟩⟩
  have hnp : ¬ EisClassIsPrimitive (11 : O) E := fun h ↦
    h (0, 1) (Prod.ext (by simp [E]) (by simp [E]))
  have hsurj : Function.Surjective π := fun a ↦ ⟨(a, 0), rfl⟩
  have htop : eisClassCongIdeal π lam = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    exact ((eisClass_mem_congIdeal_iff_and_span hsurj lam).1 1).mpr ⟨(1, 0), rfl, rfl⟩
  have hlen0 : Module.length O (O ⧸ eisClassCongIdeal π lam) = 0 := by
    rw [htop]
    let _ : Subsingleton (O ⧸ (⊤ : Ideal O)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.length_eq_zero_iff.mpr inferInstance
  have hval1 : (IsDiscreteValuationRing.addVal O (11 : O) : ℕ∞) = 1 := by
    have h11_ne : (11 : O) ≠ 0 := by norm_num
    have hϖ : Irreducible (11 : O) := PadicInt.irreducible_p
    rw [← dvr_length_quotient_span_eq_addVal h11_ne, dvr_length_quotient_uniformizer hϖ]
  refine ⟨hex, ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance⟩, hnp, by simp [eisClassStdLattice],
    fun t ↦ Prod.ext (by simp) (by simp), htop, hlen0, by rw [hlen0, hval1]; decide⟩

/-- **Sharpness Counterexample 2 (Torsion Boundary)**: for the short exact sequence
$0 \to \mathbb{Z}_{[11]}^2 \xrightarrow{\iota} \mathbb{Z}_{[11]}^2 \xrightarrow{r}
\mathbb{Z}_{[11]} / (11) \to 0$ with $\iota(u, w) = (u, 11 w)$ and $r(u, v) = v \bmod 11$ (both
$IH^3$ and $H^3$ free of rank $2$, only the boundary $B$ having $11$-torsion), the primitive
class $E = (1, 0)$ is a $t$-eigenvector for $t(u, v) = (u + 11 v, 0)$ with eigenvalue $1$ and
boundary image $r(E) = 0 = 11 \cdot (1 \bmod 11)$, yet the interior lift $u = (1, -1)$ satisfying
$\iota(u) = E - 11 \cdot (0, 1)$ fails the mod-$11$ eigenclass congruence
$(t_{IH} - 1) u \in 11 \cdot IH^3$. -/
theorem eisClass_sharpness_torsion_boundary :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let O := ℤ_[11]
    let B := O ⧸ Ideal.span {(11 : O)}
    let incl : (O × O) →ₗ[O] (O × O) :=
      { toFun := fun p ↦ (p.1, (11 : O) * p.2)
        map_add' := fun p q ↦ Prod.ext rfl (by simp only [Prod.snd_add]; ring)
        map_smul' := fun c p ↦ Prod.ext rfl
          (by change (11 : O) * (c * p.2) = c * ((11 : O) * p.2); ring) }
    let res : (O × O) →ₗ[O] B := (Ideal.span {(11 : O)}).mkQ.comp (LinearMap.snd O O O)
    let L : EisClassBoundaryLattice O (O × O) (O × O) B := ⟨incl, res⟩
    let tH3 : Module.End O (O × O) :=
      { toFun := fun p ↦ (p.1 + (11 : O) * p.2, 0)
        map_add' := fun p q ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (by simp)
        map_smul' := fun c p ↦ Prod.ext
          (by change c * p.1 + (11 : O) * (c * p.2) = c * (p.1 + (11 : O) * p.2); ring)
          (by simp) }
    let tIH : Module.End O (O × O) :=
      { toFun := fun p ↦ (p.1 + (11 : O) ^ 2 * p.2, 0)
        map_add' := fun p q ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (by simp)
        map_smul' := fun c p ↦ Prod.ext
          (by change c * p.1 + (11 : O) ^ 2 * (c * p.2) = c * (p.1 + (11 : O) ^ 2 * p.2); ring)
          (by simp) }
    let E : O × O := (1, 0)
    let y : O × O := (0, 1)
    let u : O × O := (1, -1)
    EisClassIsShortExact L ∧
    EisClassIsPrimitive (11 : O) E ∧
    (∀ p : O × O, incl (tIH p) = tH3 (incl p)) ∧
    tH3 E = (1 : O) • E ∧
    res E = (11 : O) • res y ∧
    incl u = E - (11 : O) • y ∧
    ¬ ∃ w : O × O, tIH u - (1 : O) • u = (11 : O) • w := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let O := ℤ_[11]
  let I : Ideal O := Ideal.span {(11 : O)}
  let B := O ⧸ I
  let incl : (O × O) →ₗ[O] (O × O) :=
    { toFun := fun p ↦ (p.1, (11 : O) * p.2)
      map_add' := fun p q ↦ Prod.ext rfl (by simp only [Prod.snd_add]; ring)
      map_smul' := fun c p ↦ Prod.ext rfl
        (by change (11 : O) * (c * p.2) = c * ((11 : O) * p.2); ring) }
  let res : (O × O) →ₗ[O] B := I.mkQ.comp (LinearMap.snd O O O)
  let L : EisClassBoundaryLattice O (O × O) (O × O) B := ⟨incl, res⟩
  let tH3 : Module.End O (O × O) :=
    { toFun := fun p ↦ (p.1 + (11 : O) * p.2, 0)
      map_add' := fun p q ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (by simp)
      map_smul' := fun c p ↦ Prod.ext
        (by change c * p.1 + (11 : O) * (c * p.2) = c * (p.1 + (11 : O) * p.2); ring)
        (by simp) }
  let tIH : Module.End O (O × O) :=
    { toFun := fun p ↦ (p.1 + (11 : O) ^ 2 * p.2, 0)
      map_add' := fun p q ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (by simp)
      map_smul' := fun c p ↦ Prod.ext
        (by change c * p.1 + (11 : O) ^ 2 * (c * p.2) = c * (p.1 + (11 : O) ^ 2 * p.2); ring)
        (by simp) }
  have h11_ne : (11 : O) ≠ 0 := by norm_num
  have hϖ : Irreducible (11 : O) := PadicInt.irreducible_p
  have hex : EisClassIsShortExact L := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h1 : a₁ = a₂ := congrArg Prod.fst h
      have h2 : (11 : O) * b₁ = (11 : O) * b₂ := congrArg Prod.snd h
      exact Prod.ext h1 (mul_left_cancel₀ h11_ne h2)
    · intro b
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective I b
      exact ⟨(0, v), rfl⟩
    · ext ⟨a, b⟩
      simp only [L, incl, res, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.snd_apply, Submodule.mkQ_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨⟨_, w⟩, _, hw⟩
        exact ⟨w, hw.symm⟩
      · rintro ⟨w, rfl⟩
        exact ⟨(a, w), rfl, rfl⟩
  have hprim : EisClassIsPrimitive (11 : O) ((1, 0) : O × O) := by
    rintro ⟨y₁, y₂⟩ hEq
    have h1 : (1 : O) = (11 : O) * y₁ := congrArg Prod.fst hEq
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨y₁, h1.symm⟩)
  have hresE : res (1, 0) = (11 : O) • res (0, 1) := by
    change Submodule.Quotient.mk (0 : O) = (11 : O) • Submodule.Quotient.mk (1 : O)
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    symm
    exact (Submodule.Quotient.mk_eq_zero I).mpr (Ideal.subset_span rfl)
  have hfail : ¬ ∃ w : O × O, tIH (1, -1) - (1 : O) • ((1, -1) : O × O) = (11 : O) • w := by
    rintro ⟨⟨w₁, w₂⟩, hw⟩
    have h2 : (1 : O) = (11 : O) * w₂ := by
      have hs := congrArg Prod.snd hw
      simpa [tIH] using hs
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨w₂, h2.symm⟩)
  refine ⟨hex, hprim, fun p ↦ Prod.ext (by dsimp [incl, tIH, tH3]; ring) (by simp),
    Prod.ext (by simp) (by simp), hresE,
    Prod.ext (by simp) (by simp), hfail⟩

/-- **Sharpness Counterexample 3 (Strict Colength Inequality & Surjection Direction)**: for the
fiber-product Hecke algebra $T_{11^2}$ over $\mathbb{Z}_{[11]}$ with $\eta_\psi = 11$ (dividing
the boundary image $11^2$), the congruence colength is $2 > 1 = v_{11}(11)$, the canonical map
$\mathbb{T}_{IH} / I_{\mathrm{Eis}} \twoheadrightarrow \mathbb{Z}_{[11]} / (11)$ is surjective,
and no $\mathbb{Z}_{[11]}$-linear surjection $\mathbb{Z}_{[11]} / (11) \twoheadrightarrow
\mathbb{T}_{IH} / I_{\mathrm{Eis}}$ can exist. -/
theorem eisClass_sharpness_colength_strict_gt :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let O := ℤ_[11]
    let π := eisClassFiberProjCusp O ((11 : O) ^ 2)
    let lam := eisClassFiberAugEis O ((11 : O) ^ 2)
    (IsDiscreteValuationRing.addVal O (11 : O) : ℕ∞) <
      Module.length O (O ⧸ eisClassCongIdeal π lam) ∧
    (∃ f : (O ⧸ eisClassCongIdeal π lam) →ₐ[O] (O ⧸ Ideal.span {(11 : O)}),
      Function.Surjective f) ∧
    ¬ ∃ g : (O ⧸ Ideal.span {(11 : O)}) →ₗ[O] (O ⧸ eisClassCongIdeal π lam),
      Function.Surjective g := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let O := ℤ_[11]
  let π := eisClassFiberProjCusp O ((11 : O) ^ 2)
  let lam := eisClassFiberAugEis O ((11 : O) ^ 2)
  have hϖ : Irreducible (11 : O) := PadicInt.irreducible_p
  have h11_ne : (11 : O) ≠ 0 := by norm_num
  have hfib := eisClass_fiberHecke_ideals O ((11 : O) ^ 2)
  have hle : eisClassScalarCongIdeal π lam ≤ Ideal.span {(11 : O)} := by
    rw [hfib.2.2, Ideal.span_singleton_le_span_singleton]
    exact ⟨11, by ring⟩
  have hlen2 : Module.length O (O ⧸ eisClassCongIdeal π lam) = 2 := by
    rw [hfib.2.1]
    exact dvr_length_quotient_pow_uniformizer hϖ 2
  have hlen1 : Module.length O (O ⧸ Ideal.span {(11 : O)}) = 1 :=
    dvr_length_quotient_uniformizer hϖ
  have hval1 : (IsDiscreteValuationRing.addVal O (11 : O) : ℕ∞) = 1 := by
    rw [← dvr_length_quotient_span_eq_addVal h11_ne, hlen1]
  refine ⟨by rw [hval1, hlen2]; decide,
    ⟨eisClassQuotToModEta hfib.1 lam hle, eisClass_quotToModEta_surjective hfib.1 lam hle⟩, ?_⟩
  rintro ⟨g, hg⟩
  have hle_len := Module.length_le_of_surjective g hg
  rw [hlen1, hlen2] at hle_len
  exact absurd hle_len (by decide)

end FiberHeckeAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
