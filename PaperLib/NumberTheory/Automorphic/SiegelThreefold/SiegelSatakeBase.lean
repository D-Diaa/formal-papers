/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelCartanDecomp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Satake Laurent Ring and Spherical Hecke Algebra $\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$

Constructs the Satake Laurent polynomial ring $R[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}]$ with its
$W(C_2)$-action and the genuine local spherical Hecke algebra
$\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$ with left-coset convolution, unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Satake Laurent Ring and $W(C_2)$-Invariants**:
   constructs `SatakeLaurent R := AddMonoidAlgebra R CartanCochar`, monomials `satakeMon`,
   indeterminates `satakeX0`, `satakeX1`, `satakeX2` and their inverses, the Weyl algebra
   automorphism `satakeWeylAct`, the invariant subalgebra `satakeInvariantSubalgebra`, orbit-sum
   basis `satakeOrbitSum`, and evaluation homomorphism `satakeEval`.
2. **$p$-Adic Coset Representatives and Genuine Spherical Hecke Algebra**:
   proves exact $p$-adic residue-class counts (`satakePadicRep_existsUnique`,
   `satakePadicRep_card_le`, `satakePadicRep_card_eq`), defines the dominant Cartan double-coset
   invariant `cartanDomInvariant` and Iwasawa cocharacter `cartanIwasawaCochar`, proves finiteness
   of left $K_p$-cosets in every double coset $K_p t_v K_p$, equips finitely supported
   $K_p$-bi-invariant functions `GSp4Hecke p` with genuine left-coset convolution `gsp4HeckeConv`,
   and proves commutativity via the `cartanTranspose` Gelfand anti-involution.

## Main definitions

* `SatakeLaurent`, `satakeMon`, `satakeX0`, `satakeX1`, `satakeX2`, `satakeX0Inv`, `satakeX1Inv`,
  `satakeX2Inv`, `satakeWeylAct`, `satakeInvariantSubalgebra`, `satakeOrbitSum`,
  `satakeParamChar`, `satakeEval`, `satakeParamWeyl`.
* `satakePadicRep`, `GSp4LeftCoset`, `cartanDomInvariant`, `cartanIwasawaCocharG`,
  `cartanIwasawaCochar`, `GSp4Hecke`, `gsp4HeckeCoset`, `gsp4HeckeBasis`, `gsp4HeckeConv`,
  `gsp4HeckeOne`, `gsp4LeftMulEquiv`.

## Main results

* `satakeWeylAct_generators`, `satakeOrbitSum_mem_invariant`, `satakeInvariant_eq_sum_orbitSum`,
  `satakeEval_weylAct`.
* `satakePadicRep_existsUnique`, `satakePadicRep_card_le`, `satakePadicRep_card_eq`,
  `cartan_doubleCoset_iwasawa_bounds`, `cartan_doubleCoset_leftCosets_finite`,
  `gsp4Hecke_transpose`, `gsp4Hecke_eq_sum_basis`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS **18** (1963), 5--69, doi:10.1007/bf02684781.
* B. H. Gross, *On the Satake isomorphism*, in *Galois Representations in Arithmetic Algebraic
  Geometry*, LMS Lecture Note Ser. **254**, Cambridge Univ. Press, 1998, 223--237,
  doi:10.1017/cbo9780511662010.006.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer-Verlag, Berlin, 1987, Ch. 3, doi:10.1007/978-3-642-70341-6.

## Tags

spherical Hecke algebra, Satake Laurent ring, Weyl invariants, convolution algebra, GSp(4)
-/

public section

open Matrix Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Satake Laurent Ring $\mathbb{Q}[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}]$ and
$W(C_2)$-Invariants -/

section SatakeLaurentRing

/-- Laurent polynomial ring $R[X_*(T)] \cong R[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}]$ over a
semiring $R$. -/
abbrev SatakeLaurent (R : Type*) [Semiring R] := AddMonoidAlgebra R CartanCochar

/-- Basis monomial $X^v = X_0^{v.c} X_1^{v.a} X_2^{v.b} \in R[X_*(T)]$. -/
noncomputable def satakeMon (R : Type*) [Semiring R] (v : CartanCochar) : SatakeLaurent R :=
  AddMonoidAlgebra.single v 1

/-- Similitude indeterminate $X_0 = X^{(0, 0, 1)}$. -/
noncomputable def satakeX0 (R : Type*) [Semiring R] : SatakeLaurent R := satakeMon R ⟨0, 0, 1⟩

/-- First torus indeterminate $X_1 = X^{(1, 0, 0)}$. -/
noncomputable def satakeX1 (R : Type*) [Semiring R] : SatakeLaurent R := satakeMon R ⟨1, 0, 0⟩

/-- Second torus indeterminate $X_2 = X^{(0, 1, 0)}$. -/
noncomputable def satakeX2 (R : Type*) [Semiring R] : SatakeLaurent R := satakeMon R ⟨0, 1, 0⟩

/-- Inverse similitude indeterminate $X_0^{-1} = X^{(0, 0, -1)}$. -/
noncomputable def satakeX0Inv (R : Type*) [Semiring R] : SatakeLaurent R :=
  satakeMon R ⟨0, 0, -1⟩

/-- Inverse first indeterminate $X_1^{-1} = X^{(-1, 0, 0)}$. -/
noncomputable def satakeX1Inv (R : Type*) [Semiring R] : SatakeLaurent R :=
  satakeMon R ⟨-1, 0, 0⟩

/-- Inverse second indeterminate $X_2^{-1} = X^{(0, -1, 0)}$. -/
noncomputable def satakeX2Inv (R : Type*) [Semiring R] : SatakeLaurent R :=
  satakeMon R ⟨0, -1, 0⟩

/-- Monomial multiplication and unit identities in `SatakeLaurent R`. -/
theorem satakeMon_mul_one (R : Type*) [Semiring R] (v u : CartanCochar) :
    satakeMon R v * satakeMon R u = satakeMon R (v + u) ∧
      satakeMon R 0 = 1 ∧
      satakeMon R v = AddMonoidAlgebra.single v 1 := by
  refine ⟨?_, by rfl, by rfl⟩
  unfold satakeMon; rw [AddMonoidAlgebra.single_mul_single, one_mul]

/-- Explicit generator definitions and inverse identities for $X_0, X_1, X_2$. -/
theorem satakeX_identities (R : Type*) [Semiring R] :
    satakeX0 R = satakeMon R ⟨0, 0, 1⟩ ∧ satakeX1 R = satakeMon R ⟨1, 0, 0⟩ ∧
      satakeX2 R = satakeMon R ⟨0, 1, 0⟩ ∧ satakeX0Inv R = satakeMon R ⟨0, 0, -1⟩ ∧
      satakeX1Inv R = satakeMon R ⟨-1, 0, 0⟩ ∧ satakeX2Inv R = satakeMon R ⟨0, -1, 0⟩ ∧
      satakeX0 R * satakeX0Inv R = 1 ∧ satakeX1 R * satakeX1Inv R = 1 ∧
      satakeX2 R * satakeX2Inv R = 1 := by
  have h0 : (⟨0, 0, 1⟩ + ⟨0, 0, -1⟩ : CartanCochar) = 0 := by ext <;> simp
  have h1 : (⟨1, 0, 0⟩ + ⟨-1, 0, 0⟩ : CartanCochar) = 0 := by ext <;> simp
  have h2 : (⟨0, 1, 0⟩ + ⟨0, -1, 0⟩ : CartanCochar) = 0 := by ext <;> simp
  refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, ?_, ?_, ?_⟩
  · change satakeMon R ⟨0, 0, 1⟩ * satakeMon R ⟨0, 0, -1⟩ = 1
    rw [(satakeMon_mul_one R _ _).1, h0, (satakeMon_mul_one R 0 0).2.1]
  · change satakeMon R ⟨1, 0, 0⟩ * satakeMon R ⟨-1, 0, 0⟩ = 1
    rw [(satakeMon_mul_one R _ _).1, h1, (satakeMon_mul_one R 0 0).2.1]
  · change satakeMon R ⟨0, 1, 0⟩ * satakeMon R ⟨0, -1, 0⟩ = 1
    rw [(satakeMon_mul_one R _ _).1, h2, (satakeMon_mul_one R 0 0).2.1]

/-- Weyl group $W(C_2)$ action on `SatakeLaurent R` by $R$-algebra automorphisms. -/
noncomputable def satakeWeylAct (R : Type*) [CommSemiring R] (w : CartanWeyl) :
    SatakeLaurent R ≃ₐ[R] SatakeLaurent R :=
  AddMonoidAlgebra.domCongr R R (cartanWeylAddEquiv w)

/-- Action of `satakeWeylAct` on single monomials and coefficients. -/
theorem satakeWeylAct_single_coeff (R : Type*) [CommSemiring R] (w : CartanWeyl)
    (v : CartanCochar) (r : R) (P : SatakeLaurent R) :
    satakeWeylAct R w (AddMonoidAlgebra.single v r) = AddMonoidAlgebra.single (w • v) r ∧
      (satakeWeylAct R w P).coeff (w • v) = P.coeff v ∧
      (satakeWeylAct R w P).coeff v = P.coeff (w⁻¹ • v) := by
  have h1 : satakeWeylAct R w (AddMonoidAlgebra.single v r) =
      AddMonoidAlgebra.single (w • v) r := by
    change AddMonoidAlgebra.mapDomain (cartanWeylAddEquiv w) (AddMonoidAlgebra.single v r) = _
    rw [AddMonoidAlgebra.mapDomain_single, cartanWeylAddEquiv_apply]
  have h2 : ∀ (Q : SatakeLaurent R) (u : CartanCochar),
      (satakeWeylAct R w Q).coeff (w • u) = Q.coeff u := by
    intro Q u
    change (Finsupp.mapDomain (cartanWeylAddEquiv w) Q.coeff) (w • u) = Q.coeff u
    rw [← cartanWeylAddEquiv_apply w u]
    exact Finsupp.mapDomain_apply_of_injective (cartanWeylAddEquiv w).injective Q.coeff u
  refine ⟨h1, h2 P v, ?_⟩
  have hv : w • (w⁻¹ • v) = v := by rw [← mul_smul, mul_inv_cancel, one_smul]
  conv_lhs => rw [← hv]
  exact h2 P (w⁻¹ • v)

/-- Composition and identity laws for `satakeWeylAct`. -/
theorem satakeWeylAct_mul (R : Type*) [CommSemiring R] (w1 w2 : CartanWeyl)
    (P : SatakeLaurent R) :
    satakeWeylAct R .e P = P ∧
      satakeWeylAct R (w1 * w2) P = satakeWeylAct R w1 (satakeWeylAct R w2 P) := by
  constructor
  · apply AddMonoidAlgebra.ext; ext v
    rw [(satakeWeylAct_single_coeff R .e v 0 P).2.2]
    simp [cartanWeyl_length_inv_eval, cartanWeyl_smul_eval]
  · apply AddMonoidAlgebra.ext; ext v
    rw [(satakeWeylAct_single_coeff R (w1 * w2) v 0 P).2.2,
      (satakeWeylAct_single_coeff R w1 v 0 _).2.2,
      (satakeWeylAct_single_coeff R w2 (w1⁻¹ • v) 0 P).2.2, mul_inv_rev, mul_smul]

/-- Explicit Weyl action of the simple reflections $s_1$ and $s_2$ on $(X_0, X_1, X_2)$:
$s_1 : (X_0, X_1, X_2) \mapsto (X_0, X_2, X_1)$ and
$s_2 : (X_0, X_1, X_2) \mapsto (X_0 X_2, X_1, X_2^{-1})$. -/
theorem satakeWeylAct_generators (R : Type*) [CommSemiring R] :
    satakeWeylAct R .s1 (satakeX0 R) = satakeX0 R ∧
      satakeWeylAct R .s1 (satakeX1 R) = satakeX2 R ∧
      satakeWeylAct R .s1 (satakeX2 R) = satakeX1 R ∧
      satakeWeylAct R .s2 (satakeX0 R) = satakeX0 R * satakeX2 R ∧
      satakeWeylAct R .s2 (satakeX1 R) = satakeX1 R ∧
      satakeWeylAct R .s2 (satakeX2 R) = satakeX2Inv R := by
  have hmon : ∀ (w : CartanWeyl) (v : CartanCochar),
      satakeWeylAct R w (satakeMon R v) = satakeMon R (w • v) := fun w v ↦ by
    rw [(satakeMon_mul_one R v 0).2.2, (satakeWeylAct_single_coeff R w v 1 0).1]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(satakeX_identities R).1, hmon, (cartanWeyl_smul_eval _).2.1]
  · rw [(satakeX_identities R).2.1, (satakeX_identities R).2.2.1, hmon,
      (cartanWeyl_smul_eval _).2.1]
  · rw [(satakeX_identities R).2.2.1, (satakeX_identities R).2.1, hmon,
      (cartanWeyl_smul_eval _).2.1]
  · rw [(satakeX_identities R).1, (satakeX_identities R).2.2.1, hmon,
      (satakeMon_mul_one R _ _).1, (cartanWeyl_smul_eval _).2.2.1]
    congr 1
  · rw [(satakeX_identities R).2.1, hmon, (cartanWeyl_smul_eval _).2.2.1]
    congr 1
  · rw [(satakeX_identities R).2.2.1, (satakeX_identities R).2.2.2.2.2.1, hmon,
      (cartanWeyl_smul_eval _).2.2.1]
    congr 1

/-- Subalgebra of $W(C_2)$-invariant Laurent polynomials
$R[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}]^{W(C_2)}$. -/
noncomputable def satakeInvariantSubalgebra (R : Type*) [CommSemiring R] :
    Subalgebra R (SatakeLaurent R) where
  carrier := {P | ∀ w : CartanWeyl, satakeWeylAct R w P = P}
  mul_mem' {a b} ha hb w := by rw [map_mul, ha w, hb w]
  one_mem' w := map_one (satakeWeylAct R w)
  add_mem' {a b} ha hb w := by rw [map_add, ha w, hb w]
  zero_mem' w := map_zero (satakeWeylAct R w)
  algebraMap_mem' r w := AlgEquiv.commutes (satakeWeylAct R w) r

/-- Membership criterion for `satakeInvariantSubalgebra`. -/
theorem satakeInvariantSubalgebra_mem_iff (R : Type*) [CommSemiring R] (P : SatakeLaurent R) :
    P ∈ satakeInvariantSubalgebra R ↔ ∀ w : CartanWeyl, satakeWeylAct R w P = P := by
  rfl

/-- Weyl orbit sum $m_v = \sum_{\mu \in W(C_2) \cdot v} X^\mu$ associated to $v \in X_*(T)$. -/
noncomputable def satakeOrbitSum (R : Type*) [CommSemiring R] (v : CartanCochar) :
    SatakeLaurent R :=
  ∑ μ ∈ Finset.univ.image (fun w : CartanWeyl ↦ w • v), satakeMon R μ

/-- Explicit formula for `satakeOrbitSum`. -/
theorem satakeOrbitSum_eq (R : Type*) [CommSemiring R] (v : CartanCochar) :
    satakeOrbitSum R v =
      ∑ μ ∈ Finset.univ.image (fun w : CartanWeyl ↦ w • v), satakeMon R μ := by
  rfl

/-- Coefficient extraction commutes with finite sums in `SatakeLaurent R`. -/
theorem satakeLaurent_coeff_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (F : ι → SatakeLaurent R) (u : CartanCochar) :
    (∑ i ∈ s, F i).coeff u = ∑ i ∈ s, (F i).coeff u := by
  simp

/-- Every orbit sum $m_v$ is $W(C_2)$-invariant and has coefficient $1$ on $W(C_2) \cdot v$ and
$0$ elsewhere. -/
theorem satakeOrbitSum_mem_invariant (R : Type*) [CommSemiring R] (v : CartanCochar) :
    satakeOrbitSum R v ∈ satakeInvariantSubalgebra R ∧
      ∀ u : CartanCochar,
        (satakeOrbitSum R v).coeff u = if ∃ w : CartanWeyl, w • v = u then 1 else 0 := by
  have hcoeff : ∀ u : CartanCochar,
      (satakeOrbitSum R v).coeff u = if ∃ w : CartanWeyl, w • v = u then 1 else 0 := by
    intro u
    unfold satakeOrbitSum satakeMon
    rw [satakeLaurent_coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, hcoeff⟩
  rw [satakeInvariantSubalgebra_mem_iff]
  intro w
  apply AddMonoidAlgebra.ext; ext u
  rw [(satakeWeylAct_single_coeff R w u 0 _).2.2, hcoeff, hcoeff]
  have hiff : (∃ w1 : CartanWeyl, w1 • v = w⁻¹ • u) ↔
      (∃ w1 : CartanWeyl, w1 • v = u) := by
    constructor
    · rintro ⟨w1, h1⟩
      exact ⟨w * w1, by rw [mul_smul, h1, ← mul_smul, mul_inv_cancel, one_smul]⟩
    · rintro ⟨w1, h1⟩
      exact ⟨w⁻¹ * w1, by rw [mul_smul, h1]⟩
  simp only [hiff]

private noncomputable def satakeDomConj (u : CartanCochar) : CartanDomCochar :=
  ⟨Classical.choose (cartan_existsUnique_dominant_conjugate u),
    (Classical.choose_spec (cartan_existsUnique_dominant_conjugate u)).1.1⟩

private lemma satakeDomConj_spec (u : CartanCochar) :
    (∃ w : CartanWeyl, w • u = (satakeDomConj u).val) ∧
      ∀ v : CartanDomCochar, (∃ w : CartanWeyl, w • v.val = u) ↔ v = satakeDomConj u := by
  have hsp := Classical.choose_spec (cartan_existsUnique_dominant_conjugate u)
  refine ⟨hsp.1.2, fun v ↦ ⟨fun ⟨w, hw⟩ ↦ CartanDomCochar.ext ?_, ?_⟩⟩
  · exact hsp.2 v.val ⟨v.isDom, w⁻¹, by rw [← hw, ← mul_smul, inv_mul_cancel, one_smul]⟩
  · rintro rfl; rcases hsp.1.2 with ⟨w, hw⟩
    refine ⟨w⁻¹, ?_⟩
    change w⁻¹ • Classical.choose (cartan_existsUnique_dominant_conjugate u) = u
    rw [← hw, ← mul_smul, inv_mul_cancel, one_smul]

/-- Every $W(C_2)$-invariant Laurent polynomial decomposes as a finite linear combination of
dominant orbit sums $m_v$ ($v \in X_*(T)^+$). -/
theorem satakeInvariant_eq_sum_orbitSum {R : Type*} [CommSemiring R] {P : SatakeLaurent R}
    (hP : P ∈ satakeInvariantSubalgebra R) :
    ∃ s : Finset CartanDomCochar,
      P = ∑ v ∈ s, P.coeff v.val • satakeOrbitSum R v.val := by
  rw [satakeInvariantSubalgebra_mem_iff] at hP
  have hinv_coeff : ∀ (w : CartanWeyl) (u : CartanCochar), P.coeff (w • u) = P.coeff u := by
    intro w u
    have hw := congrArg (fun Q : SatakeLaurent R ↦ Q.coeff (w • u)) (hP w)
    rw [(satakeWeylAct_single_coeff R w u 0 P).2.1] at hw
    exact hw.symm
  refine ⟨P.coeff.support.image satakeDomConj, ?_⟩
  apply AddMonoidAlgebra.ext; ext u
  rw [satakeLaurent_coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    (satakeOrbitSum_mem_invariant R _).2, mul_ite, mul_one, mul_zero]
  simp_rw [(satakeDomConj_spec u).2]
  rw [Finset.sum_ite_eq']
  by_cases hmem : satakeDomConj u ∈ P.coeff.support.image satakeDomConj
  · simp only [hmem, ↓reduceIte]
    rcases (satakeDomConj_spec u).1 with ⟨w, hw⟩
    rw [← hw, hinv_coeff w u]
  · simp only [hmem, ↓reduceIte]
    have hu_not : u ∉ P.coeff.support := fun hu ↦
      hmem (Finset.mem_image_of_mem satakeDomConj hu)
    exact Finsupp.notMem_support_iff.mp hu_not

/-- Multiplicative character on `CartanCochar` associated to Satake parameters
$(\alpha_0, \alpha_1, \alpha_2) \in (K^\times)^3$. -/
def satakeParamChar {K : Type*} [Field K] (α0 α1 α2 : Kˣ) :
    Multiplicative CartanCochar →* K where
  toFun m :=
    let v := Multiplicative.toAdd m
    ((α0 ^ v.c * α1 ^ v.a * α2 ^ v.b : Kˣ) : K)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, cartanCochar_add_a, cartanCochar_add_b, cartanCochar_add_c,
      zpow_add, Units.val_mul]
    ring

/-- Evaluation algebra homomorphism $\mathrm{ev}_{(\alpha_0, \alpha_1, \alpha_2)} :
\mathbb{Q}[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}] \to K$. -/
noncomputable def satakeEval {K : Type*} [Field K] [CharZero K] (α0 α1 α2 : Kˣ) :
    SatakeLaurent ℚ →ₐ[ℚ] K :=
  AddMonoidAlgebra.lift ℚ K CartanCochar (satakeParamChar α0 α1 α2)

/-- Evaluation of a single monomial under `satakeEval`. -/
theorem satakeEval_single {K : Type*} [Field K] [CharZero K] (α0 α1 α2 : Kˣ)
    (v : CartanCochar) (r : ℚ) :
    satakeEval α0 α1 α2 (AddMonoidAlgebra.single v r) =
      (r : K) * ((α0 ^ v.c * α1 ^ v.a * α2 ^ v.b : Kˣ) : K) := by
  unfold satakeEval
  rw [AddMonoidAlgebra.lift_single, Algebra.smul_def, eq_ratCast]
  rfl

/-- Evaluation of `satakeMon`, `satakeX0`, `satakeX1`, `satakeX2` under `satakeEval`. -/
theorem satakeEval_generators {K : Type*} [Field K] [CharZero K] (α0 α1 α2 : Kˣ)
    (v : CartanCochar) :
    satakeEval α0 α1 α2 (satakeMon ℚ v) = ((α0 ^ v.c * α1 ^ v.a * α2 ^ v.b : Kˣ) : K) ∧
      satakeEval α0 α1 α2 (satakeX0 ℚ) = (α0 : K) ∧
      satakeEval α0 α1 α2 (satakeX1 ℚ) = (α1 : K) ∧
      satakeEval α0 α1 α2 (satakeX2 ℚ) = (α2 : K) ∧
      satakeEval α0 α1 α2 (satakeX0Inv ℚ) = (α0⁻¹ : Kˣ) ∧
      satakeEval α0 α1 α2 (satakeX1Inv ℚ) = (α1⁻¹ : Kˣ) ∧
      satakeEval α0 α1 α2 (satakeX2Inv ℚ) = (α2⁻¹ : Kˣ) := by
  have hmon : ∀ u : CartanCochar,
      satakeEval α0 α1 α2 (satakeMon ℚ u) =
        ((α0 ^ u.c * α1 ^ u.a * α2 ^ u.b : Kˣ) : K) := by
    intro u; rw [(satakeMon_mul_one ℚ u 0).2.2, satakeEval_single]; simp
  refine ⟨hmon v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(satakeX_identities ℚ).1, hmon]; simp
  · rw [(satakeX_identities ℚ).2.1, hmon]; simp
  · rw [(satakeX_identities ℚ).2.2.1, hmon]; simp
  · rw [(satakeX_identities ℚ).2.2.2.1, hmon]; simp
  · rw [(satakeX_identities ℚ).2.2.2.2.1, hmon]; simp
  · rw [(satakeX_identities ℚ).2.2.2.2.2.1, hmon]; simp

/-- Contragredient Weyl action on Satake parameters $(\alpha_0, \alpha_1, \alpha_2) \in
(K^\times)^3$. -/
def satakeParamWeyl {K : Type*} [Field K] (w : CartanWeyl) (α0 α1 α2 : Kˣ) :
    Kˣ × Kˣ × Kˣ :=
  match w with
  | .e => (α0, α1, α2) | .s1 => (α0, α2, α1)
  | .s2 => (α0 * α2, α1, α2⁻¹) | .s12 => (α0 * α1, α2, α1⁻¹)
  | .s21 => (α0 * α2, α2⁻¹, α1) | .s121 => (α0 * α1, α1⁻¹, α2)
  | .s212 => (α0 * α1 * α2, α2⁻¹, α1⁻¹) | .w0 => (α0 * α1 * α2, α1⁻¹, α2⁻¹)

/-- Explicit evaluation table for `satakeParamWeyl` on all $8$ elements of $W(C_2)$. -/
theorem satakeParamWeyl_eval {K : Type*} [Field K] (α0 α1 α2 : Kˣ) :
    satakeParamWeyl .e α0 α1 α2 = (α0, α1, α2) ∧
      satakeParamWeyl .s1 α0 α1 α2 = (α0, α2, α1) ∧
      satakeParamWeyl .s2 α0 α1 α2 = (α0 * α2, α1, α2⁻¹) ∧
      satakeParamWeyl .s12 α0 α1 α2 = (α0 * α1, α2, α1⁻¹) ∧
      satakeParamWeyl .s21 α0 α1 α2 = (α0 * α2, α2⁻¹, α1) ∧
      satakeParamWeyl .s121 α0 α1 α2 = (α0 * α1, α1⁻¹, α2) ∧
      satakeParamWeyl .s212 α0 α1 α2 = (α0 * α1 * α2, α2⁻¹, α1⁻¹) ∧
      satakeParamWeyl .w0 α0 α1 α2 = (α0 * α1 * α2, α1⁻¹, α2⁻¹) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Compatibility of `satakeEval` with the Weyl action `satakeWeylAct`:
$\mathrm{ev}_\alpha(w \cdot P) = \mathrm{ev}_{w \cdot \alpha}(P)$. -/
theorem satakeEval_weylAct {K : Type*} [Field K] [CharZero K] (w : CartanWeyl)
    (α0 α1 α2 : Kˣ) (P : SatakeLaurent ℚ) :
    let β := satakeParamWeyl w α0 α1 α2
    satakeEval α0 α1 α2 (satakeWeylAct ℚ w P) = satakeEval β.1 β.2.1 β.2.2 P := by
  dsimp only
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v r =>
    rw [(satakeWeylAct_single_coeff ℚ w v r 0).1, satakeEval_single, satakeEval_single]
    congr 1
    have h1 : (α1 : K) ≠ 0 := α1.ne_zero
    have h2 : (α2 : K) ≠ 0 := α2.ne_zero
    cases w <;>
      simp only [satakeParamWeyl, cartanWeyl_smul_eval, Units.val_mul,
        Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
        zpow_sub₀ h1, zpow_sub₀ h2, inv_zpow, mul_zpow] <;>
      field_simp

end SatakeLaurentRing

/-! ### 2. $p$-Adic Coset Representatives and Genuine Spherical Hecke Algebra
$\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$ -/

section SphericalHeckeAlgebra

/-- Canonical $p$-adic quotient representative $m / p^k \in \mathbb{Q}_p$ for $m \in
\mathrm{Fin}(p^k)$. -/
noncomputable def satakePadicRep (p : ℕ) [Fact p.Prime] (k : ℕ) (m : Fin (p ^ k)) : ℚ_[p] :=
  (m.val : ℚ_[p]) * ((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p])

/-- Formula for `satakePadicRep`. -/
theorem satakePadicRep_eq (p : ℕ) [Fact p.Prime] (k : ℕ) (m : Fin (p ^ k)) :
    satakePadicRep p k m =
      (m.val : ℚ_[p]) * ((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) := by
  rfl

/-- Norm bound $\| \mathrm{satakePadicRep}\ p\ k\ m \|_p \le p^k$ and exact residue-class
uniqueness for `satakePadicRep`. -/
theorem satakePadicRep_existsUnique {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (∀ m : Fin (p ^ k), ‖satakePadicRep p k m‖ ≤ (p : ℝ) ^ k) ∧
    (∀ m1 m2 : Fin (p ^ k),
      ‖satakePadicRep p k m1 - satakePadicRep p k m2‖ ≤ 1 ↔ m1 = m2) ∧
    (∀ x : ℚ_[p], ‖x‖ ≤ (p : ℝ) ^ k →
      ∃! m : Fin (p ^ k), ‖x - satakePadicRep p k m‖ ≤ 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (zero_lt_one.trans hp1) k
  have hnorm_neg :
      ‖((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ) ^ k := by
    rw [cartan_norm_primeUnit_zpow, neg_neg, zpow_natCast]
  have hnorm_pos :
      ‖((cartanPrimeUnit p ^ (k : ℤ) : ℚ_[p]ˣ) : ℚ_[p])‖ = ((p : ℝ) ^ k)⁻¹ := by
    rw [cartan_norm_primeUnit_zpow, zpow_neg, zpow_natCast]
  have hnat_le : ∀ n : ℕ, ‖(n : ℚ_[p])‖ ≤ 1 := fun n ↦ by
    have h := Padic.norm_int_le_one (p := p) (n : ℤ)
    simpa using h
  have hbound : ∀ m : Fin (p ^ k), ‖satakePadicRep p k m‖ ≤ (p : ℝ) ^ k := by
    intro m; unfold satakePadicRep; rw [norm_mul, hnorm_neg]
    calc ‖(m.val : ℚ_[p])‖ * (p : ℝ) ^ k ≤ 1 * (p : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (hnat_le m.val) hpk_pos.le
      _ = (p : ℝ) ^ k := one_mul _
  have huniq : ∀ m1 m2 : Fin (p ^ k),
      ‖satakePadicRep p k m1 - satakePadicRep p k m2‖ ≤ 1 ↔ m1 = m2 := by
    intro m1 m2
    constructor
    · intro hle
      have hdiff : (((m1.val : ℤ) - (m2.val : ℤ) : ℤ) : ℚ_[p]) *
          ((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) =
          satakePadicRep p k m1 - satakePadicRep p k m2 := by
        unfold satakePadicRep; push_cast; ring
      rw [← hdiff, norm_mul, hnorm_neg] at hle
      have hle_z : ‖(((m1.val : ℤ) - (m2.val : ℤ) : ℤ) : ℚ_[p])‖ ≤
          (p : ℝ) ^ (-(k : ℤ)) := by
        have hmul := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpk_pos.le)
        rw [mul_assoc, mul_inv_cancel₀ hpk_pos.ne', mul_one, one_mul] at hmul
        simpa [zpow_neg, zpow_natCast] using hmul
      have hdvd : (p : ℤ) ^ k ∣ ((m1.val : ℤ) - (m2.val : ℤ)) := by
        have h := (Padic.norm_int_le_pow_iff_dvd ((m1.val : ℤ) - (m2.val : ℤ)) k).mp hle_z
        simpa [Nat.cast_pow] using h
      have hlt1 : (m1.val : ℤ) < (p : ℤ) ^ k := by exact_mod_cast m1.isLt
      have hlt2 : (m2.val : ℤ) < (p : ℤ) ^ k := by exact_mod_cast m2.isLt
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by
        have _hpkz : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (p : ℤ) ^ k * q ≤ -((p : ℤ) ^ k) := by nlinarith
          omega
        · have : (p : ℤ) ^ k ≤ (p : ℤ) ^ k * q := by nlinarith
          omega
      subst hq0; exact Fin.ext (by omega)
    · rintro rfl; simp
  refine ⟨hbound, huniq, fun x hx ↦ ?_⟩
  let z : ℚ_[p] := x * ((cartanPrimeUnit p ^ (k : ℤ) : ℚ_[p]ˣ) : ℚ_[p])
  have hz : ‖z‖ ≤ 1 := by
    simp only [z, norm_mul, hnorm_pos]
    calc ‖x‖ * ((p : ℝ) ^ k)⁻¹ ≤ (p : ℝ) ^ k * ((p : ℝ) ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right hx (inv_nonneg.mpr hpk_pos.le)
      _ = 1 := mul_inv_cancel₀ hpk_pos.ne'
  let zi : ℤ_[p] := ⟨z, hz⟩
  let m : Fin (p ^ k) := ⟨zi.appr k, PadicInt.appr_lt zi k⟩
  have hm_spec : ‖z - (m.val : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    have hsp := PadicInt.appr_spec k zi
    rwa [← PadicInt.norm_le_pow_iff_mem_span_pow] at hsp
  have hx_m : ‖x - satakePadicRep p k m‖ ≤ 1 := by
    have heq : x - satakePadicRep p k m =
        (z - (m.val : ℚ_[p])) * ((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) := by
      unfold satakePadicRep; simp only [z, sub_mul, mul_assoc]
      have h1 : ((cartanPrimeUnit p ^ (k : ℤ) : ℚ_[p]ˣ) : ℚ_[p]) *
          ((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) = 1 := by
        rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      rw [h1, mul_one]
    rw [heq, norm_mul, hnorm_neg]
    calc ‖z - (m.val : ℚ_[p])‖ * (p : ℝ) ^ k
        ≤ (p : ℝ) ^ (-(k : ℤ)) * (p : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hm_spec hpk_pos.le
      _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ hpk_pos.ne']
  refine ⟨m, hx_m, fun m' hm' ↦ (huniq m' m).mp ?_⟩
  have heq : satakePadicRep p k m' - satakePadicRep p k m =
      -(x - satakePadicRep p k m') + (x - satakePadicRep p k m) := by ring
  rw [heq]
  exact (Padic.nonarchimedean _ _).trans (max_le (by rwa [norm_neg]) hx_m)

/-- Exact count of residue representatives in `Fin (p ^ k)` with norm $\le p^j$ ($j \le k$):
there are exactly $p^j$ such representatives. -/
theorem satakePadicRep_card_le {p : ℕ} [Fact p.Prime] {j k : ℕ} (hjk : j ≤ k) :
    (Finset.univ.filter fun m : Fin (p ^ k) ↦ ‖satakePadicRep p k m‖ ≤ (p : ℝ) ^ j).card =
      p ^ j := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (zero_lt_one.trans hp1) k
  have hnorm_neg :
      ‖((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ) ^ k := by
    rw [cartan_norm_primeUnit_zpow, neg_neg, zpow_natCast]
  have hmem : ∀ m : Fin (p ^ k),
      ‖satakePadicRep p k m‖ ≤ (p : ℝ) ^ j ↔ p ^ (k - j) ∣ m.val := by
    intro m; unfold satakePadicRep; rw [norm_mul, hnorm_neg]
    have hpow : (p : ℝ) ^ j * ((p : ℝ) ^ k)⁻¹ = (p : ℝ) ^ (-((k - j : ℕ) : ℤ)) := by
      conv_lhs => rw [show k = (k - j) + j by omega, pow_add, mul_inv, ← mul_assoc,
        mul_comm ((p : ℝ) ^ j), mul_assoc,
        mul_inv_cancel₀ (pow_pos (zero_lt_one.trans hp1) j).ne', mul_one]
      rw [zpow_neg, zpow_natCast]
    have hiff : ‖(m.val : ℚ_[p])‖ * (p : ℝ) ^ k ≤ (p : ℝ) ^ j ↔
        ‖(m.val : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((k - j : ℕ) : ℤ)) := by
      rw [← hpow]
      exact ⟨fun h ↦ by
          have := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hpk_pos.le)
          rwa [mul_assoc, mul_inv_cancel₀ hpk_pos.ne', mul_one] at this,
        fun h ↦ by
          have := mul_le_mul_of_nonneg_right h hpk_pos.le
          rwa [mul_assoc, inv_mul_cancel₀ hpk_pos.ne', mul_one] at this⟩
    rw [hiff, show (m.val : ℚ_[p]) = ((m.val : ℤ) : ℚ_[p]) by norm_cast,
      Padic.norm_int_le_pow_iff_dvd]
    exact_mod_cast Iff.rfl
  have hbij :
      Finset.univ.filter (fun m : Fin (p ^ k) ↦ ‖satakePadicRep p k m‖ ≤ (p : ℝ) ^ j) =
      Finset.univ.image (fun r : Fin (p ^ j) ↦
        (⟨p ^ (k - j) * r.val, by
          calc p ^ (k - j) * r.val < p ^ (k - j) * p ^ j :=
                Nat.mul_lt_mul_of_pos_left r.isLt (pow_pos hp.pos _)
            _ = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hjk]⟩ : Fin (p ^ k))) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_image]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨r.val, by rw [← hr]⟩⟩
    have hr_lt : r < p ^ j := by
      have hlt := m.isLt
      rw [hr, show p ^ k = p ^ (k - j) * p ^ j by rw [← pow_add, Nat.sub_add_cancel hjk]] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    exact ⟨⟨r, hr_lt⟩, Fin.ext hr.symm⟩
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro r1 r2 hr
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (congrArg Fin.val hr))

/-- Exact count of residue representatives in `Fin (p ^ k)` with norm equal to $p^j$
($1 \le j \le k$): there are exactly $p^{j - 1} (p - 1)$ such representatives. -/
theorem satakePadicRep_card_eq {p : ℕ} [Fact p.Prime] {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    (Finset.univ.filter fun m : Fin (p ^ k) ↦ ‖satakePadicRep p k m‖ = (p : ℝ) ^ j).card =
      p ^ (j - 1) * (p - 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsplit :
      Finset.univ.filter (fun m : Fin (p ^ k) ↦ ‖satakePadicRep p k m‖ ≤ (p : ℝ) ^ j) =
      Finset.univ.filter (fun m : Fin (p ^ k) ↦
        ‖satakePadicRep p k m‖ ≤ (p : ℝ) ^ (j - 1)) ∪
      Finset.univ.filter (fun m : Fin (p ^ k) ↦ ‖satakePadicRep p k m‖ = (p : ℝ) ^ j) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun hle ↦ ?_, fun h ↦ h.elim
      (fun h1 ↦ le_trans h1 (pow_le_pow_right₀ hp1.le (Nat.sub_le j 1))) le_of_eq⟩
    by_cases heq : ‖satakePadicRep p k m‖ = (p : ℝ) ^ j
    · exact Or.inr heq
    · left
      have hlt : ‖satakePadicRep p k m‖ < (p : ℝ) ^ j := lt_of_le_of_ne hle heq
      by_cases h0 : satakePadicRep p k m = 0
      · rw [h0, norm_zero]; positivity
      · rw [Padic.norm_eq_zpow_neg_valuation h0, ← zpow_natCast] at hlt ⊢
        have hv := (zpow_lt_zpow_iff_right₀ hp1).mp hlt
        exact (zpow_le_zpow_iff_right₀ hp1).mpr (by omega)
  have hdisj : Disjoint
      (Finset.univ.filter fun m : Fin (p ^ k) ↦
        ‖satakePadicRep p k m‖ ≤ (p : ℝ) ^ (j - 1))
      (Finset.univ.filter fun m : Fin (p ^ k) ↦ ‖satakePadicRep p k m‖ = (p : ℝ) ^ j) := by
    rw [Finset.disjoint_filter]
    intro m _ h1 h2; rw [h2] at h1
    linarith [pow_lt_pow_right₀ hp1 (show j - 1 < j by omega)]
  have hcard := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hdisj, satakePadicRep_card_le hjk,
    satakePadicRep_card_le (le_trans (Nat.sub_le j 1) hjk)] at hcard
  have hpj : p ^ j = p ^ (j - 1) * p := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
  have hp_ge : 1 ≤ p := hp.one_le
  zify [hp_ge] at hcard hpj ⊢; nlinarith

/-- Left coset space $G / K_p = \mathrm{GSp}_4(\mathbb{Q}_p) / \mathrm{GSp}_4(\mathbb{Z}_p)$. -/
abbrev GSp4LeftCoset (p : ℕ) [Fact p.Prime] :=
  CartanGSp4 ℚ_[p] ⧸ cartanCompactSubgroup p

/-- Canonical dominant Cartan double-coset invariant $v \in X_*(T)^+$ of $g \in
\mathrm{GSp}_4(\mathbb{Q}_p)$ with $g \in K_p t_v K_p$. -/
noncomputable def cartanDomInvariant (p : ℕ) [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) :
    CartanDomCochar :=
  ⟨Classical.choose (cartan_decomp_existsUnique g),
    (Classical.choose_spec (cartan_decomp_existsUnique g)).1.1⟩

/-- Fundamental properties of `cartanDomInvariant`: double-coset membership, $K_p$-bi-invariance,
evaluation on $t_v$, and invariance under `cartanTranspose`. -/
theorem cartanDomInvariant_laws (p : ℕ) [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) :
    (∃ k1 ∈ cartanCompactSubgroup p, ∃ k2 ∈ cartanCompactSubgroup p,
      g = k1 * cartanCocharMat p (cartanDomInvariant p g).val * k2) ∧
    (∀ v : CartanDomCochar, cartanDomInvariant p g = v ↔
      ∃ k1 ∈ cartanCompactSubgroup p, ∃ k2 ∈ cartanCompactSubgroup p,
        g = k1 * cartanCocharMat p v.val * k2) ∧
    (∀ k1 ∈ cartanCompactSubgroup p, ∀ k2 ∈ cartanCompactSubgroup p,
      cartanDomInvariant p (k1 * g * k2) = cartanDomInvariant p g) ∧
    (∀ v : CartanDomCochar, cartanDomInvariant p (cartanCocharMat p v.val) = v) ∧
    cartanDomInvariant p (cartanTranspose g) = cartanDomInvariant p g := by
  have hmem : ∃ k1 ∈ cartanCompactSubgroup p, ∃ k2 ∈ cartanCompactSubgroup p,
      g = k1 * cartanCocharMat p (cartanDomInvariant p g).val * k2 :=
    (Classical.choose_spec (cartan_decomp_existsUnique g)).1.2
  have hiff : ∀ v : CartanDomCochar, cartanDomInvariant p g = v ↔
      ∃ k1 ∈ cartanCompactSubgroup p, ∃ k2 ∈ cartanCompactSubgroup p,
        g = k1 * cartanCocharMat p v.val * k2 := fun v ↦
    ⟨fun h ↦ h ▸ hmem, fun hv ↦ CartanDomCochar.ext
      ((Classical.choose_spec (cartan_decomp_existsUnique g)).2 v.val ⟨v.isDom, hv⟩).symm⟩
  refine ⟨hmem, hiff, ?_, ?_, ?_⟩
  · intro k1 hk1 k2 hk2
    rcases hmem with ⟨l1, hl1, l2, hl2, hgeq⟩
    exact CartanDomCochar.ext ((Classical.choose_spec (cartan_decomp_existsUnique (k1 * g * k2))).2
      (cartanDomInvariant p g).val ⟨(cartanDomInvariant p g).isDom,
        k1 * l1, (cartanCompactSubgroup p).mul_mem hk1 hl1,
        l2 * k2, (cartanCompactSubgroup p).mul_mem hl2 hk2, by
          conv_lhs => rw [hgeq]
          group⟩).symm
  · intro v
    exact CartanDomCochar.ext ((Classical.choose_spec (cartan_decomp_existsUnique
      (cartanCocharMat p v.val))).2 v.val ⟨v.isDom, 1, (cartanCompactSubgroup p).one_mem,
      1, (cartanCompactSubgroup p).one_mem, by simp⟩).symm
  · rcases hmem with ⟨k1, hk1, k2, hk2, hgeq⟩
    have hT : cartanTranspose g =
        cartanTranspose k2 * cartanCocharMat p (cartanDomInvariant p g).val *
          cartanTranspose k1 := by
      conv_lhs => rw [hgeq]
      rw [(cartanTranspose_laws _ _).2.1, (cartanTranspose_laws _ _).2.1,
        (cartanCocharMat_hom p _ 0).2.2.2, mul_assoc]
    exact CartanDomCochar.ext ((Classical.choose_spec (cartan_decomp_existsUnique
      (cartanTranspose g))).2 (cartanDomInvariant p g).val ⟨(cartanDomInvariant p g).isDom,
      cartanTranspose k2, cartanCompactSubgroup_transpose hk2,
      cartanTranspose k1, cartanCompactSubgroup_transpose hk1, hT⟩).symm

/-- Canonical Iwasawa cocharacter $v \in X_*(T)$ of a group element $g \in t_v N(\mathbb{Q}_p) K_p$.
-/
noncomputable def cartanIwasawaCocharG (p : ℕ) [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) :
    CartanCochar :=
  Classical.choose (cartan_iwasawa_decomp g)

/-- Characterization and right-$K_p$-invariance of `cartanIwasawaCocharG`. -/
theorem cartanIwasawaCocharG_spec (p : ℕ) [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) :
    (∃ x s1 s2 s3 : ℚ_[p], ∃ k ∈ cartanCompactSubgroup p,
      g = cartanCocharMat p (cartanIwasawaCocharG p g) * cartanUnipMat x s1 s2 s3 * k) ∧
    (∀ (v : CartanCochar) (x s1 s2 s3 : ℚ_[p]) (k : CartanGSp4 ℚ_[p]),
      k ∈ cartanCompactSubgroup p →
        g = cartanCocharMat p v * cartanUnipMat x s1 s2 s3 * k →
          cartanIwasawaCocharG p g = v) := by
  have hex : ∃ x s1 s2 s3 : ℚ_[p], ∃ k ∈ cartanCompactSubgroup p,
      g = cartanCocharMat p (cartanIwasawaCocharG p g) * cartanUnipMat x s1 s2 s3 * k :=
    Classical.choose_spec (cartan_iwasawa_decomp g)
  refine ⟨hex, ?_⟩
  rintro v x s1 s2 s3 k hk hgeq
  rcases hex with ⟨x', s1', s2', s3', k', hk', hgeq'⟩
  have heq : cartanCocharMat p (cartanIwasawaCocharG p g) * cartanUnipMat x' s1' s2' s3' *
      (k' * k⁻¹) = cartanCocharMat p v * cartanUnipMat x s1 s2 s3 := by
    calc _ = (cartanCocharMat p (cartanIwasawaCocharG p g) * cartanUnipMat x' s1' s2' s3' * k') *
          k⁻¹ := by group
      _ = (cartanCocharMat p v * cartanUnipMat x s1 s2 s3 * k) * k⁻¹ := by rw [← hgeq', hgeq]
      _ = cartanCocharMat p v * cartanUnipMat x s1 s2 s3 := by group
  exact ((cartan_iwasawa_unique _ v x' s1' s2' s3' x s1 s2 s3).mp
    ⟨k' * k⁻¹, (cartanCompactSubgroup p).mul_mem hk' ((cartanCompactSubgroup p).inv_mem hk),
      heq⟩).1

/-- Iwasawa cocharacter descended to the left coset space $G / K_p$. -/
noncomputable def cartanIwasawaCochar (p : ℕ) [Fact p.Prime] (x : GSp4LeftCoset p) :
    CartanCochar :=
  Quotient.liftOn' x (cartanIwasawaCocharG p) fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ cartanCompactSubgroup p := QuotientGroup.leftRel_apply.mp hab
    rcases (cartanIwasawaCocharG_spec p a).1 with ⟨x1, s1, s2, s3, k, hk, haeq⟩
    have hbeq : b = cartanCocharMat p (cartanIwasawaCocharG p a) * cartanUnipMat x1 s1 s2 s3 *
        (k * (a⁻¹ * b)) := by
      calc b = a * (a⁻¹ * b) := by group
        _ = (cartanCocharMat p (cartanIwasawaCocharG p a) * cartanUnipMat x1 s1 s2 s3 * k) *
              (a⁻¹ * b) := by rw [← haeq]
        _ = _ := by group
    exact ((cartanIwasawaCocharG_spec p b).2 _ x1 s1 s2 s3 _
      ((cartanCompactSubgroup p).mul_mem hk hmem) hbeq).symm

/-- Evaluation of `cartanIwasawaCochar` on cosets and left translation by
$t_v u \in B(\mathbb{Q}_p)$. -/
theorem cartanIwasawaCochar_laws (p : ℕ) [Fact p.Prime] (v : CartanCochar)
    (x s1 s2 s3 : ℚ_[p]) (g : CartanGSp4 ℚ_[p]) :
    cartanIwasawaCochar p (g : GSp4LeftCoset p) = cartanIwasawaCocharG p g ∧
      cartanIwasawaCochar p ((cartanCocharMat p v * cartanUnipMat x s1 s2 s3 : CartanGSp4 ℚ_[p]) :
        GSp4LeftCoset p) = v ∧
      cartanIwasawaCochar p ((cartanCocharMat p v * cartanUnipMat x s1 s2 s3 * g :
        CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) =
        v + cartanIwasawaCochar p (g : GSp4LeftCoset p) := by
  have h1 : cartanIwasawaCochar p (g : GSp4LeftCoset p) = cartanIwasawaCocharG p g := rfl
  have h2 : cartanIwasawaCochar p ((cartanCocharMat p v * cartanUnipMat x s1 s2 s3 :
      CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = v :=
    (cartanIwasawaCocharG_spec p _).2 v x s1 s2 s3 1 (cartanCompactSubgroup p).one_mem
      (mul_one _).symm
  refine ⟨h1, h2, ?_⟩
  rcases (cartanIwasawaCocharG_spec p g).1 with ⟨xg, s1g, s2g, s3g, kg, hkg, hgeq⟩
  set w := cartanIwasawaCocharG p g
  have hmul : cartanCocharMat p v * cartanUnipMat x s1 s2 s3 * g =
      cartanCocharMat p (v + w) *
        ((cartanCocharMat p (-w) * cartanUnipMat x s1 s2 s3 * (cartanCocharMat p (-w))⁻¹) *
          cartanUnipMat xg s1g s2g s3g) * kg := by
    rw [hgeq, (cartanCocharMat_hom p v w).2.1, (cartanCocharMat_hom p w 0).2.2.1]; group
  rw [cartanCocharMat_conj_unipMat, (cartanUnipMat_laws _ _ _ _ _ _ _ _).2.1] at hmul
  exact (cartanIwasawaCocharG_spec p _).2 (v + w) _ _ _ _ kg hkg hmul

/-- Support bound on Iwasawa parameters for elements of a dominant double coset $K_p t_v K_p$:
if $t_w u \in K_p t_v K_p$, then $w.c = v.c$, $v.c - v.a \le w.a, w.b \le v.a$, and
$2 v.c - v.a - v.b \le w.a + w.b \le v.a + v.b$. -/
theorem cartan_doubleCoset_iwasawa_bounds {p : ℕ} [Fact p.Prime] {v : CartanDomCochar}
    {w : CartanCochar} {x s1 s2 s3 : ℚ_[p]}
    (hmem : cartanDomInvariant p (cartanCocharMat p w * cartanUnipMat x s1 s2 s3) = v) :
    w.c = v.val.c ∧ v.val.c - v.val.a ≤ w.a ∧ w.a ≤ v.val.a ∧
      v.val.c - v.val.a ≤ w.b ∧ w.b ≤ v.val.a ∧
      w.a + w.b ≤ v.val.a + v.val.b ∧ 2 * v.val.c - v.val.a - v.val.b ≤ w.a + w.b ∧
      ‖x‖ ≤ (p : ℝ) ^ (2 * v.val.a - v.val.c) ∧
      ‖s2‖ ≤ (p : ℝ) ^ (2 * v.val.a - v.val.c) ∧
      ‖s3‖ ≤ (p : ℝ) ^ (2 * v.val.a - v.val.c) ∧
      ‖s1‖ ≤ (p : ℝ) ^ (4 * v.val.a - 2 * v.val.c) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := zero_le_one.trans hp1.le
  rcases ((cartanDomInvariant_laws p _).2.1 v).mp hmem with ⟨k1, hk1, k2, hk2, heq⟩
  have hk1' := (cartanCompactSubgroup_mem_iff k1).mp hk1
  have hk2' := (cartanCompactSubgroup_mem_iff k2).mp hk2
  have hc : w.c = v.val.c := by
    have hs : ‖((cartanCocharMat p w * cartanUnipMat x s1 s2 s3).sim : ℚ_[p])‖ =
        ‖((k1 * cartanCocharMat p v.val * k2).sim : ℚ_[p])‖ := by rw [heq]
    simp only [cartanGSp4_mul_sim, cartanCocharMat_sim, cartanUnipMat_sim, Units.val_mul,
      norm_mul, hk1'.1, hk2'.1, mul_one, one_mul] at hs
    rw [cartan_norm_primeUnit_zpow, cartan_norm_primeUnit_zpow] at hs
    have := (zpow_right_strictMono₀ hp1).injective hs; omega
  have hentry : ∀ i j : Fin 4,
      ‖(cartanCocharMat p w * cartanUnipMat x s1 s2 s3).mat i j‖ ≤
        (p : ℝ) ^ (v.val.a - v.val.c) := by
    rw [heq]; exact cartan_entry_norm_mul_compact hk1 hk2 (zpow_nonneg hp0 _)
      (cartanCocharMat_entry_norm_le v.isDom)
  have hmin : ∀ i1 i2 j1 j2 : Fin 4,
      ‖cartanMinor2 (cartanCocharMat p w * cartanUnipMat x s1 s2 s3).mat i1 i2 j1 j2‖ ≤
        (p : ℝ) ^ (v.val.a + v.val.b - 2 * v.val.c) := by
    rw [heq]; exact cartan_minor2_norm_mul_compact hk1 hk2 (cartanCocharMat_minor2_norm_le v.isDom)
  have hwa_lo : v.val.c - v.val.a ≤ w.a := by
    have h := hentry 0 0
    simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four, cartanCocharMat_mat_apply,
      cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval, ↓reduceIte, Fin.reduceEq,
      mul_zero, add_zero, mul_one] at h
    rw [cartan_norm_primeUnit_zpow] at h
    have := (zpow_le_zpow_iff_right₀ hp1).mp h; omega
  have hwb_lo : v.val.c - v.val.a ≤ w.b := by
    have h := hentry 1 1
    simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four, cartanCocharMat_mat_apply,
      cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval, ↓reduceIte, Fin.reduceEq,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    rw [cartan_norm_primeUnit_zpow] at h
    have := (zpow_le_zpow_iff_right₀ hp1).mp h; omega
  have hwa_hi : w.a ≤ v.val.a := by
    have h := hentry 2 2
    simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four, cartanCocharMat_mat_apply,
      cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval, ↓reduceIte, Fin.reduceEq,
      zero_mul, add_zero, zero_add, mul_one] at h
    rw [cartan_norm_primeUnit_zpow, neg_sub] at h
    have := (zpow_le_zpow_iff_right₀ hp1).mp h; omega
  have hwb_hi : w.b ≤ v.val.a := by
    have h := hentry 3 3
    simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four, cartanCocharMat_mat_apply,
      cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval, ↓reduceIte, Fin.reduceEq,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    rw [cartan_norm_primeUnit_zpow, neg_sub] at h
    have := (zpow_le_zpow_iff_right₀ hp1).mp h; omega
  have hm23 : w.a + w.b ≤ v.val.a + v.val.b := by
    have h := hmin 2 3 2 3; rw [cartanMinor2_eq] at h
    simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four, cartanCocharMat_mat_apply,
      cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval, ↓reduceIte, Fin.reduceEq,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero, norm_mul] at h
    rw [cartan_norm_primeUnit_zpow, cartan_norm_primeUnit_zpow,
      ← zpow_add₀ (zero_lt_one.trans hp1).ne'] at h
    have := (zpow_le_zpow_iff_right₀ hp1).mp h; omega
  have hm01 : 2 * v.val.c - v.val.a - v.val.b ≤ w.a + w.b := by
    have h := hmin 0 1 0 1; rw [cartanMinor2_eq] at h
    simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four, cartanCocharMat_mat_apply,
      cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval, ↓reduceIte, Fin.reduceEq,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero, norm_mul] at h
    rw [cartan_norm_primeUnit_zpow, cartan_norm_primeUnit_zpow,
      ← zpow_add₀ (zero_lt_one.trans hp1).ne'] at h
    have := (zpow_le_zpow_iff_right₀ hp1).mp h; omega
  have hmb : ∀ (e : ℤ) (z : ℚ_[p]),
      ‖((cartanPrimeUnit p ^ e : ℚ_[p]ˣ) : ℚ_[p]) * z‖ ≤
        (p : ℝ) ^ (v.val.a - v.val.c) →
      e ≤ v.val.a → ‖z‖ ≤ (p : ℝ) ^ (2 * v.val.a - v.val.c) := by
    intro e z hz he; rw [norm_mul, cartan_norm_primeUnit_zpow] at hz
    have h1 := mul_le_mul_of_nonneg_left hz (zpow_pos (zero_lt_one.trans hp1) e).le
    rw [← mul_assoc, ← zpow_add₀ (zero_lt_one.trans hp1).ne', add_neg_cancel, zpow_zero,
      one_mul, ← zpow_add₀ (zero_lt_one.trans hp1).ne'] at h1
    exact le_trans h1 (zpow_le_zpow_right₀ hp1.le (by omega))
  have hx : ‖x‖ ≤ (p : ℝ) ^ (2 * v.val.a - v.val.c) := hmb w.a x (by
    simpa [cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanVec4_eval, Matrix.mul_apply,
      Fin.sum_univ_four] using hentry 0 1) hwa_hi
  have hs2 : ‖s2‖ ≤ (p : ℝ) ^ (2 * v.val.a - v.val.c) := hmb w.b s2 (by
    simpa [cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanVec4_eval, Matrix.mul_apply,
      Fin.sum_univ_four] using hentry 1 2) hwb_hi
  have hs3 : ‖s3‖ ≤ (p : ℝ) ^ (2 * v.val.a - v.val.c) := hmb w.b s3 (by
    simpa [cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanVec4_eval, Matrix.mul_apply,
      Fin.sum_univ_four] using hentry 1 3) hwb_hi
  have hs1 : ‖s1‖ ≤ (p : ℝ) ^ (4 * v.val.a - 2 * v.val.c) := by
    have h02 := hmb w.a (s1 + x * s2) (by
      simpa [cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanVec4_eval, Matrix.mul_apply,
        Fin.sum_univ_four] using hentry 0 2) hwa_hi
    have hdom := (cartanIsDominant_iff v.val).mp v.isDom
    have hxs2 : ‖-(x * s2)‖ ≤ (p : ℝ) ^ (4 * v.val.a - 2 * v.val.c) := by
      rw [norm_neg, norm_mul]
      calc ‖x‖ * ‖s2‖
          ≤ (p : ℝ) ^ (2 * v.val.a - v.val.c) * (p : ℝ) ^ (2 * v.val.a - v.val.c) :=
            mul_le_mul hx hs2 (norm_nonneg _) (zpow_nonneg hp0 _)
        _ = (p : ℝ) ^ (4 * v.val.a - 2 * v.val.c) := by
            rw [← zpow_add₀ (zero_lt_one.trans hp1).ne']; congr 1; omega
    have h02' : ‖s1 + x * s2‖ ≤ (p : ℝ) ^ (4 * v.val.a - 2 * v.val.c) :=
      le_trans h02 (zpow_le_zpow_right₀ hp1.le (by omega))
    rw [show s1 = (s1 + x * s2) + -(x * s2) by ring]
    exact (Padic.nonarchimedean _ _).trans (max_le h02' hxs2)
  exact ⟨hc, hwa_lo, hwa_hi, hwb_lo, hwb_hi, hm23, hm01, hx, hs2, hs3, hs1⟩

/-- Every dominant double coset $K_p t_v K_p$ is a finite union of left $K_p$-cosets. -/
theorem cartan_doubleCoset_leftCosets_finite (p : ℕ) [Fact p.Prime] (v : CartanDomCochar) :
    Set.Finite {q : GSp4LeftCoset p |
      Quotient.liftOn' q (fun g ↦ cartanDomInvariant p g = v) (fun a b hab ↦ propext (by
        have hmem : a⁻¹ * b ∈ cartanCompactSubgroup p := QuotientGroup.leftRel_apply.mp hab
        have hEq : b = 1 * a * (a⁻¹ * b) := by group
        rw [hEq, (cartanDomInvariant_laws p a).2.2.1 1 (cartanCompactSubgroup p).one_mem
          (a⁻¹ * b) hmem]))} := by
  classical
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hdom := (cartanIsDominant_iff v.val).mp v.isDom
  let B : ℕ := (2 * v.val.a - v.val.c).toNat
  have hB : (B : ℤ) = 2 * v.val.a - v.val.c := Int.toNat_of_nonneg (by omega)
  let I : Finset ℤ := Finset.Icc (v.val.c - v.val.a) v.val.a
  let S : Finset (GSp4LeftCoset p) :=
    ((I ×ˢ I) ×ˢ
      ((Finset.univ : Finset (Fin (p ^ B))) ×ˢ (Finset.univ : Finset (Fin (p ^ (2 * B)))) ×ˢ
       (Finset.univ : Finset (Fin (p ^ B))) ×ˢ (Finset.univ : Finset (Fin (p ^ B))))).image
      fun t ↦ ((cartanCocharMat p ⟨t.1.1, t.1.2, v.val.c⟩ *
        cartanUnipMat (satakePadicRep p B t.2.1) (satakePadicRep p (2 * B) t.2.2.1)
          (satakePadicRep p B t.2.2.2.1) (satakePadicRep p B t.2.2.2.2) :
        CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)
  refine S.finite_toSet.subset fun q hq ↦ ?_
  induction q using Quotient.inductionOn' with
  | h g =>
    change cartanDomInvariant p g = v at hq
    rcases cartan_iwasawa_decomp g with ⟨w, x, s1, s2, s3, k, hk, hgeq⟩
    have hinv_tu : cartanDomInvariant p (cartanCocharMat p w * cartanUnipMat x s1 s2 s3) = v := by
      have h1 := (cartanDomInvariant_laws p (cartanCocharMat p w * cartanUnipMat x s1 s2 s3)).2.2.1
        1 (cartanCompactSubgroup p).one_mem k hk
      rw [one_mul, ← hgeq, hq] at h1
      exact h1.symm
    have hb := cartan_doubleCoset_iwasawa_bounds hinv_tu
    have hxB : ‖x‖ ≤ (p : ℝ) ^ B := by rw [← zpow_natCast, hB]; exact hb.2.2.2.2.2.2.2.1
    have hs2B : ‖s2‖ ≤ (p : ℝ) ^ B := by
      rw [← zpow_natCast, hB]; exact hb.2.2.2.2.2.2.2.2.1
    have hs3B : ‖s3‖ ≤ (p : ℝ) ^ B := by
      rw [← zpow_natCast, hB]; exact hb.2.2.2.2.2.2.2.2.2.1
    have hs1B : ‖s1‖ ≤ (p : ℝ) ^ (2 * B) := by
      rw [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat, hB,
        show 2 * (2 * v.val.a - v.val.c) = 4 * v.val.a - 2 * v.val.c by ring]
      exact hb.2.2.2.2.2.2.2.2.2.2
    rcases ((satakePadicRep_existsUnique B).2.2 x hxB).exists with ⟨mx, hmx⟩
    let dx := satakePadicRep p B mx - x
    have hdx : ‖dx‖ ≤ 1 := by rwa [show dx = -(x - satakePadicRep p B mx) by ring, norm_neg]
    rcases ((satakePadicRep_existsUnique B).2.2 s3 hs3B).exists with ⟨m3, hm3⟩
    let d3 := satakePadicRep p B m3 - s3
    have hd3 : ‖d3‖ ≤ 1 := by rwa [show d3 = -(s3 - satakePadicRep p B m3) by ring, norm_neg]
    have hs2' : ‖s2 - dx * s3‖ ≤ (p : ℝ) ^ B := by
      rw [sub_eq_add_neg]; refine (Padic.nonarchimedean _ _).trans (max_le hs2B ?_)
      rw [norm_neg, norm_mul]
      exact le_trans (mul_le_mul hdx hs3B (norm_nonneg _) zero_le_one) (by rw [one_mul])
    rcases ((satakePadicRep_existsUnique B).2.2 (s2 - dx * s3) hs2').exists with ⟨m2, hm2⟩
    let d2 := satakePadicRep p B m2 - (s2 - dx * s3)
    have hd2 : ‖d2‖ ≤ 1 := by
      rwa [show d2 = -((s2 - dx * s3) - satakePadicRep p B m2) by ring, norm_neg]
    have hs1' : ‖s1 - 2 * dx * s2 + dx ^ 2 * s3‖ ≤ (p : ℝ) ^ (2 * B) := by
      have h2B : (p : ℝ) ^ B ≤ (p : ℝ) ^ (2 * B) := pow_le_pow_right₀ hp1.le (by omega)
      have hnorm2 : ‖(2 : ℚ_[p])‖ ≤ 1 := by
        simpa using Padic.norm_int_le_one (p := p) (2 : ℤ)
      have ht1 : ‖-(2 * dx * s2)‖ ≤ (p : ℝ) ^ (2 * B) := by
        rw [norm_neg, norm_mul, norm_mul]
        have h2dx : ‖(2 : ℚ_[p])‖ * ‖dx‖ ≤ 1 := le_trans (mul_le_mul
          hnorm2 hdx (norm_nonneg _) zero_le_one) (by norm_num)
        exact le_trans (mul_le_mul h2dx (le_trans hs2B h2B) (norm_nonneg _) zero_le_one)
          (by rw [one_mul])
      have ht2 : ‖dx ^ 2 * s3‖ ≤ (p : ℝ) ^ (2 * B) := by
        rw [norm_mul, norm_pow]
        have hdx2 : ‖dx‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg dx]
        exact le_trans (mul_le_mul hdx2 (le_trans hs3B h2B) (norm_nonneg _) zero_le_one)
          (by rw [one_mul])
      rw [sub_eq_add_neg]
      exact (Padic.nonarchimedean _ _).trans
        (max_le ((Padic.nonarchimedean _ _).trans (max_le hs1B ht1)) ht2)
    rcases ((satakePadicRep_existsUnique (2 * B)).2.2 _ hs1').exists with ⟨m1, hm1⟩
    let d1 := satakePadicRep p (2 * B) m1 - (s1 - 2 * dx * s2 + dx ^ 2 * s3)
    have hd1 : ‖d1‖ ≤ 1 := by
      rwa [show d1 = -((s1 - 2 * dx * s2 + dx ^ 2 * s3) - satakePadicRep p (2 * B) m1) by ring,
        norm_neg]
    have huk : cartanUnipMat dx d1 d2 d3 ∈ cartanCompactSubgroup p :=
      (cartanUnipMat_mem_compact_iff dx d1 d2 d3).mpr ⟨hdx, hd1, hd2, hd3⟩
    have hprod : cartanUnipMat x s1 s2 s3 * cartanUnipMat dx d1 d2 d3 =
        cartanUnipMat (satakePadicRep p B mx) (satakePadicRep p (2 * B) m1)
          (satakePadicRep p B m2) (satakePadicRep p B m3) := by
      rw [(cartanUnipMat_laws x s1 s2 s3 dx d1 d2 d3).2.1]
      congr 1 <;> simp only [dx, d1, d2, d3] <;> ring
    have hw_eq : w = ⟨w.a, w.b, v.val.c⟩ := by ext <;> simp [hb.1]
    have hcoset : ((cartanCocharMat p ⟨w.a, w.b, v.val.c⟩ *
        cartanUnipMat (satakePadicRep p B mx) (satakePadicRep p (2 * B) m1)
          (satakePadicRep p B m2) (satakePadicRep p B m3) : CartanGSp4 ℚ_[p]) :
        GSp4LeftCoset p) = (g : GSp4LeftCoset p) := by
      rw [QuotientGroup.eq]
      have hrel : (cartanCocharMat p ⟨w.a, w.b, v.val.c⟩ *
          cartanUnipMat (satakePadicRep p B mx) (satakePadicRep p (2 * B) m1)
            (satakePadicRep p B m2) (satakePadicRep p B m3))⁻¹ * g =
          (cartanUnipMat dx d1 d2 d3)⁻¹ * k := by
        rw [hgeq, ← hw_eq, ← hprod]; group
      rw [hrel]
      exact (cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).inv_mem huk) hk
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨((w.a, w.b), (mx, m1, m2, m3)), ?_, hcoset⟩)
    simp only [Finset.mem_product, Finset.mem_univ, and_true, I, Finset.mem_Icc]
    exact ⟨⟨hb.2.1, hb.2.2.1⟩, ⟨hb.2.2.2.1, hb.2.2.2.2.1⟩⟩

/-- Element of the local spherical Hecke algebra $\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$:
a $K_p$-bi-invariant $\mathbb{Q}$-valued function on $\mathrm{GSp}_4(\mathbb{Q}_p)$ supported on
finitely many left $K_p$-cosets. -/
@[ext]
structure GSp4Hecke (p : ℕ) [Fact p.Prime] where
  /-- Underlying function on $\mathrm{GSp}_4(\mathbb{Q}_p)$. -/
  toFun : CartanGSp4 ℚ_[p] → ℚ
  /-- $K_p$-bi-invariance: $f(k_1 g k_2) = f(g)$ for all $k_1, k_2 \in K_p$. -/
  biInv : ∀ k1 ∈ cartanCompactSubgroup p, ∀ k2 ∈ cartanCompactSubgroup p,
    ∀ g : CartanGSp4 ℚ_[p], toFun (k1 * g * k2) = toFun g
  /-- Finiteness of support on the left coset space $G / K_p$. -/
  finSupp : Set.Finite (Function.support fun q : GSp4LeftCoset p ↦
    Quotient.liftOn' q toFun fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ cartanCompactSubgroup p := QuotientGroup.leftRel_apply.mp hab
      have hEq : b = 1 * a * (a⁻¹ * b) := by group
      rw [hEq, biInv 1 (cartanCompactSubgroup p).one_mem (a⁻¹ * b) hmem])

/-- Value of $f \in \mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$ descended to $G / K_p$. -/
noncomputable def gsp4HeckeCoset {p : ℕ} [Fact p.Prime] (f : GSp4Hecke p)
    (q : GSp4LeftCoset p) : ℚ :=
  Quotient.liftOn' q f.toFun fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ cartanCompactSubgroup p := QuotientGroup.leftRel_apply.mp hab
    have hEq : b = 1 * a * (a⁻¹ * b) := by group
    rw [hEq, f.biInv 1 (cartanCompactSubgroup p).one_mem (a⁻¹ * b) hmem]

/-- Evaluation and finite support of `gsp4HeckeCoset`. -/
theorem gsp4HeckeCoset_spec {p : ℕ} [Fact p.Prime] (f : GSp4Hecke p) (g : CartanGSp4 ℚ_[p]) :
    gsp4HeckeCoset f (g : GSp4LeftCoset p) = f.toFun g ∧
      Set.Finite (Function.support (gsp4HeckeCoset f)) := by
  exact ⟨rfl, f.finSupp⟩

/-- Transpose symmetry $f(g^T) = f(g)$ for every spherical Hecke function $f$ (Gelfand trick). -/
theorem gsp4Hecke_transpose {p : ℕ} [Fact p.Prime] (f : GSp4Hecke p) (g : CartanGSp4 ℚ_[p]) :
    f.toFun (cartanTranspose g) = f.toFun g := by
  rcases (cartanDomInvariant_laws p g).1 with ⟨k1, hk1, k2, hk2, hgeq⟩
  have hT : cartanTranspose g =
      cartanTranspose k2 * cartanCocharMat p (cartanDomInvariant p g).val *
        cartanTranspose k1 := by
    conv_lhs => rw [hgeq]
    rw [(cartanTranspose_laws _ _).2.1, (cartanTranspose_laws _ _).2.1,
      (cartanCocharMat_hom p _ 0).2.2.2, mul_assoc]
  rw [hT, f.biInv _ (cartanCompactSubgroup_transpose hk2) _ (cartanCompactSubgroup_transpose hk1)]
  conv_rhs => rw [hgeq, f.biInv k1 hk1 k2 hk2]

/-- Left translation equivalence $q \mapsto h \cdot q$ on $G / K_p$. -/
noncomputable def gsp4LeftMulEquiv {p : ℕ} [Fact p.Prime] (h : CartanGSp4 ℚ_[p]) :
    GSp4LeftCoset p ≃ GSp4LeftCoset p where
  toFun := fun q ↦ Quotient.liftOn' q
    (fun x ↦ ((h * x : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p))
    fun a b hab ↦ QuotientGroup.eq.mpr (by
      have hmem : a⁻¹ * b ∈ cartanCompactSubgroup p := QuotientGroup.leftRel_apply.mp hab
      simpa [mul_assoc] using hmem)
  invFun := fun q ↦ Quotient.liftOn' q
    (fun x ↦ ((h⁻¹ * x : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p))
    fun a b hab ↦ QuotientGroup.eq.mpr (by
      have hmem : a⁻¹ * b ∈ cartanCompactSubgroup p := QuotientGroup.leftRel_apply.mp hab
      simpa [mul_assoc] using hmem)
  left_inv q := Quotient.inductionOn' q fun x ↦ by
    change ((h⁻¹ * (h * x) : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = _; simp
  right_inv q := Quotient.inductionOn' q fun x ↦ by
    change ((h * (h⁻¹ * x) : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = _; simp

/-- Action of `gsp4LeftMulEquiv` on cosets. -/
theorem gsp4LeftMulEquiv_mk {p : ℕ} [Fact p.Prime] (h x : CartanGSp4 ℚ_[p]) :
    gsp4LeftMulEquiv h (x : GSp4LeftCoset p) = ((h * x : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) ∧
      (gsp4LeftMulEquiv h).symm (x : GSp4LeftCoset p) =
        ((h⁻¹ * x : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) := by
  exact ⟨rfl, rfl⟩

/-- Single summand $f_1(x) f_2(x^{-1} g)$ of Hecke convolution, descended to $x K_p \in G / K_p$.
-/
noncomputable def gsp4ConvTerm {p : ℕ} [Fact p.Prime] (f1 f2 : GSp4Hecke p)
    (g : CartanGSp4 ℚ_[p]) (q : GSp4LeftCoset p) : ℚ :=
  Quotient.liftOn' q (fun x ↦ f1.toFun x * f2.toFun (x⁻¹ * g)) fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ cartanCompactSubgroup p := QuotientGroup.leftRel_apply.mp hab
    have h1 : f1.toFun b = f1.toFun a := by
      have : b = 1 * a * (a⁻¹ * b) := by group
      rw [this, f1.biInv 1 (cartanCompactSubgroup p).one_mem _ hmem]
    have h2 : f2.toFun (b⁻¹ * g) = f2.toFun (a⁻¹ * g) := by
      have : b⁻¹ * g = (a⁻¹ * b)⁻¹ * (a⁻¹ * g) * 1 := by group
      rw [this, f2.biInv _ ((cartanCompactSubgroup p).inv_mem hmem) 1
        (cartanCompactSubgroup p).one_mem]
    rw [h1, h2]

/-- Evaluation and finite support of `gsp4ConvTerm`. -/
theorem gsp4ConvTerm_spec {p : ℕ} [Fact p.Prime] (f1 f2 : GSp4Hecke p)
    (g x : CartanGSp4 ℚ_[p]) :
    gsp4ConvTerm f1 f2 g (x : GSp4LeftCoset p) = f1.toFun x * f2.toFun (x⁻¹ * g) ∧
      (Function.support (gsp4ConvTerm f1 f2 g)).Finite := by
  refine ⟨by rfl, ?_⟩
  exact f1.finSupp.subset fun q hq ↦
    Quotient.inductionOn' q (fun _ h ↦ left_ne_zero_of_mul h) hq

/-- Left-coset convolution $(f_1 * f_2)(g) = \sum_{x K_p \in G / K_p} f_1(x) f_2(x^{-1} g)$ in
$\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$. -/
noncomputable def gsp4HeckeConv {p : ℕ} [Fact p.Prime] (f1 f2 : GSp4Hecke p) : GSp4Hecke p where
  toFun g := ∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm f1 f2 g q
  biInv k1 hk1 k2 hk2 g := by
    rw [← finsum_comp_equiv (gsp4LeftMulEquiv k1)]
    refine finsum_congr fun q ↦ ?_
    induction q using Quotient.inductionOn' with
    | h x =>
      change f1.toFun (k1 * x) * f2.toFun ((k1 * x)⁻¹ * (k1 * g * k2)) =
        f1.toFun x * f2.toFun (x⁻¹ * g)
      have h1 : f1.toFun (k1 * x) = f1.toFun x := by
        simpa [mul_one] using f1.biInv k1 hk1 1 (cartanCompactSubgroup p).one_mem x
      have h2 : f2.toFun ((k1 * x)⁻¹ * (k1 * g * k2)) = f2.toFun (x⁻¹ * g) := by
        have : (k1 * x)⁻¹ * (k1 * g * k2) = 1 * (x⁻¹ * g) * k2 := by group
        rw [this, f2.biInv 1 (cartanCompactSubgroup p).one_mem k2 hk2]
      rw [h1, h2]
  finSupp := by
    classical
    let S1 := f1.finSupp.toFinset
    let S2 := f2.finSupp.toFinset
    let S : Finset (GSp4LeftCoset p) :=
      (S1 ×ˢ S2).image fun pq ↦ ((Quotient.out pq.1 * Quotient.out pq.2 : CartanGSp4 ℚ_[p]) :
        GSp4LeftCoset p)
    refine S.finite_toSet.subset fun q hq ↦ ?_
    induction q using Quotient.inductionOn' with
    | h g =>
      change (∑ᶠ r : GSp4LeftCoset p, gsp4ConvTerm f1 f2 g r) ≠ 0 at hq
      have hex : ∃ r : GSp4LeftCoset p, gsp4ConvTerm f1 f2 g r ≠ 0 := by
        by_contra hall; push Not at hall; exact hq (by simp [hall])
      rcases hex with ⟨r, hr⟩
      have hr1 : r ∈ S1 := (Set.Finite.mem_toFinset _).mpr
        (Quotient.inductionOn' r (fun _ h ↦ left_ne_zero_of_mul h) hr)
      let r2 : GSp4LeftCoset p :=
        (((Quotient.out r)⁻¹ * g : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)
      have hr2 : r2 ∈ S2 := (Set.Finite.mem_toFinset _).mpr (by
        have hr_eq : gsp4ConvTerm f1 f2 g r =
            f1.toFun (Quotient.out r) * f2.toFun ((Quotient.out r)⁻¹ * g) := by
          conv_lhs => rw [← Quotient.out_eq' r]
          exact (gsp4ConvTerm_spec f1 f2 g (Quotient.out r)).1
        rw [hr_eq] at hr; exact right_ne_zero_of_mul hr)
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(r, r2), Finset.mem_product.mpr ⟨hr1, hr2⟩, QuotientGroup.eq.mpr ?_⟩)
      have hmem2 : (Quotient.out r2)⁻¹ * ((Quotient.out r)⁻¹ * g) ∈
          cartanCompactSubgroup p :=
        QuotientGroup.eq.mp (Quotient.out_eq' r2)
      simpa [mul_assoc] using hmem2

/-- Basis indicator function $\mathbf{1}_{K_p t_v K_p}$ in the spherical Hecke algebra. -/
noncomputable def gsp4HeckeBasis (p : ℕ) [Fact p.Prime] (v : CartanDomCochar) : GSp4Hecke p where
  toFun g := if cartanDomInvariant p g = v then 1 else 0
  biInv k1 hk1 k2 hk2 g := by rw [(cartanDomInvariant_laws p g).2.2.1 k1 hk1 k2 hk2]
  finSupp := (cartan_doubleCoset_leftCosets_finite p v).subset fun q hq ↦
    Quotient.inductionOn' q (fun g h ↦ by
      change (if cartanDomInvariant p g = v then (1 : ℚ) else 0) ≠ 0 at h
      by_contra hne; change cartanDomInvariant p g ≠ v at hne; exact h (by simp [hne])) hq

/-- Evaluation of `gsp4HeckeBasis p v` at $g \in \mathrm{GSp}_4(\mathbb{Q}_p)$. -/
theorem gsp4HeckeBasis_apply (p : ℕ) [Fact p.Prime] (v : CartanDomCochar)
    (g : CartanGSp4 ℚ_[p]) :
    (gsp4HeckeBasis p v).toFun g = if cartanDomInvariant p g = v then 1 else 0 := by rfl

/-- Multiplicative identity $\mathbf{1}_{K_p}$ of $\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$.
-/
noncomputable def gsp4HeckeOne (p : ℕ) [Fact p.Prime] : GSp4Hecke p :=
  gsp4HeckeBasis p ⟨0, (cartanIsDominant_iff 0).mpr ⟨le_rfl, by simp⟩⟩

/-- Zero element of $\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$. -/
noncomputable def gsp4HeckeZero (p : ℕ) [Fact p.Prime] : GSp4Hecke p where
  toFun _ := 0
  biInv _ _ _ _ _ := rfl
  finSupp := by
    have h : (Function.support fun q : GSp4LeftCoset p ↦
        Quotient.liftOn' q (fun _ : CartanGSp4 ℚ_[p] ↦ (0 : ℚ)) fun _ _ _ ↦ rfl) = ∅ := by
      ext q; induction q using Quotient.inductionOn' with | h _ => simp
    rw [h]; exact Set.finite_empty

/-- Pointwise addition on $\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$. -/
noncomputable def gsp4HeckeAdd {p : ℕ} [Fact p.Prime] (f1 f2 : GSp4Hecke p) : GSp4Hecke p where
  toFun g := f1.toFun g + f2.toFun g
  biInv k1 hk1 k2 hk2 g := by rw [f1.biInv k1 hk1 k2 hk2, f2.biInv k1 hk1 k2 hk2]
  finSupp := (f1.finSupp.union f2.finSupp).subset fun q hq ↦
    Quotient.inductionOn' q (fun g h ↦ by
      change f1.toFun g + f2.toFun g ≠ 0 at h
      by_contra hnot
      have h1 : f1.toFun g = 0 := by by_contra hne; exact hnot (Set.mem_union_left _ hne)
      have h2 : f2.toFun g = 0 := by by_contra hne; exact hnot (Set.mem_union_right _ hne)
      exact h (by rw [h1, h2, add_zero])) hq

/-- Pointwise negation on $\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$. -/
noncomputable def gsp4HeckeNeg {p : ℕ} [Fact p.Prime] (f : GSp4Hecke p) : GSp4Hecke p where
  toFun g := -f.toFun g
  biInv k1 hk1 k2 hk2 g := by rw [f.biInv k1 hk1 k2 hk2]
  finSupp := f.finSupp.subset fun q hq ↦ Quotient.inductionOn' q (fun _ h ↦ neg_ne_zero.mp h) hq

/-- Pointwise $\mathbb{Q}$-scalar multiplication on $\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p),
K_p)$. -/
noncomputable def gsp4HeckeSmul {p : ℕ} [Fact p.Prime] (r : ℚ) (f : GSp4Hecke p) :
    GSp4Hecke p where
  toFun g := r * f.toFun g
  biInv k1 hk1 k2 hk2 g := by rw [f.biInv k1 hk1 k2 hk2]
  finSupp := f.finSupp.subset fun q hq ↦
    Quotient.inductionOn' q (fun _ h ↦ right_ne_zero_of_mul h) hq

private lemma gsp4HeckeOne_mem_iff {p : ℕ} [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) :
    cartanDomInvariant p g = ⟨0, (cartanIsDominant_iff 0).mpr ⟨le_rfl, by simp⟩⟩ ↔
      g ∈ cartanCompactSubgroup p := by
  rw [(cartanDomInvariant_laws p g).2.1, (cartanCocharMat_hom p 0 0).1]
  constructor
  · rintro ⟨k1, hk1, k2, hk2, h⟩
    rw [h, mul_one]; exact (cartanCompactSubgroup p).mul_mem hk1 hk2
  · intro hg; exact ⟨g, hg, 1, (cartanCompactSubgroup p).one_mem, by simp⟩

private lemma gsp4HeckeOne_apply {p : ℕ} [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) :
    (g ∈ cartanCompactSubgroup p → (gsp4HeckeOne p).toFun g = 1) ∧
      (g ∉ cartanCompactSubgroup p → (gsp4HeckeOne p).toFun g = 0) :=
  ⟨fun hg ↦ by simp [gsp4HeckeOne, gsp4HeckeBasis_apply, (gsp4HeckeOne_mem_iff g).mpr hg],
   fun hg ↦ by simp [gsp4HeckeOne, gsp4HeckeBasis_apply, mt (gsp4HeckeOne_mem_iff g).mp hg]⟩

private lemma gsp4HeckeConv_comm {p : ℕ} [Fact p.Prime] (f1 f2 : GSp4Hecke p) :
    gsp4HeckeConv f1 f2 = gsp4HeckeConv f2 f1 := by
  ext g
  rw [← gsp4Hecke_transpose (gsp4HeckeConv f1 f2) g]
  change (∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm f1 f2 (cartanTranspose g) q) =
    ∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm f2 f1 g q
  have hrel : ∀ (h a b : CartanGSp4 ℚ_[p]), a⁻¹ * b ∈ cartanCompactSubgroup p →
      (cartanTranspose (a⁻¹ * h))⁻¹ * cartanTranspose (b⁻¹ * h) ∈
        cartanCompactSubgroup p := by
    intro h a b hmem
    have hEq : (cartanTranspose (a⁻¹ * h))⁻¹ * cartanTranspose (b⁻¹ * h) =
        cartanTranspose (a⁻¹ * b)⁻¹ := by
      rw [← (cartanTranspose_laws _ 1).2.2.2.2, ← (cartanTranspose_laws _ _).2.1]
      congr 1; group
    rw [hEq]; exact cartanCompactSubgroup_transpose ((cartanCompactSubgroup p).inv_mem hmem)
  let e : GSp4LeftCoset p ≃ GSp4LeftCoset p :=
    { toFun := fun q ↦ Quotient.liftOn' q (fun x ↦
        ((cartanTranspose (x⁻¹ * cartanTranspose g) : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p))
        fun a b hab ↦ QuotientGroup.eq.mpr (hrel _ a b (QuotientGroup.leftRel_apply.mp hab))
      invFun := fun q ↦ Quotient.liftOn' q (fun y ↦
        ((cartanTranspose (y⁻¹ * g) : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p))
        fun a b hab ↦ QuotientGroup.eq.mpr (hrel _ a b (QuotientGroup.leftRel_apply.mp hab))
      left_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ by
        change ((cartanTranspose ((cartanTranspose (x⁻¹ * cartanTranspose g))⁻¹ * g) :
          CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = _
        rw [← (cartanTranspose_laws _ 1).2.2.2.2, (cartanTranspose_laws _ _).2.1,
          (cartanTranspose_laws _ 1).2.2.1, mul_inv_rev, inv_inv, mul_inv_cancel_left]
      right_inv := fun q ↦ Quotient.inductionOn' q fun y ↦ by
        change ((cartanTranspose ((cartanTranspose (y⁻¹ * g))⁻¹ * cartanTranspose g) :
          CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = _
        rw [← (cartanTranspose_laws _ 1).2.2.2.2, (cartanTranspose_laws _ _).2.1,
          (cartanTranspose_laws _ 1).2.2.1, (cartanTranspose_laws _ 1).2.2.1,
          mul_inv_rev, inv_inv, mul_inv_cancel_left] }
  rw [← finsum_comp_equiv e.symm]
  refine finsum_congr fun q ↦ ?_
  induction q using Quotient.inductionOn' with
  | h y =>
    change f1.toFun (cartanTranspose (y⁻¹ * g)) *
        f2.toFun ((cartanTranspose (y⁻¹ * g))⁻¹ * cartanTranspose g) =
      f2.toFun y * f1.toFun (y⁻¹ * g)
    have h2 : (cartanTranspose (y⁻¹ * g))⁻¹ * cartanTranspose g = cartanTranspose y := by
      rw [← (cartanTranspose_laws _ 1).2.2.2.2, ← (cartanTranspose_laws _ _).2.1]
      congr 1; group
    rw [h2, gsp4Hecke_transpose f1, gsp4Hecke_transpose f2, mul_comm]

private lemma gsp4HeckeConv_smul_one_left {p : ℕ} [Fact p.Prime] (r : ℚ) (f : GSp4Hecke p) :
    gsp4HeckeConv (gsp4HeckeSmul r (gsp4HeckeOne p)) f = gsp4HeckeSmul r f := by
  ext g
  change (∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm (gsp4HeckeSmul r (gsp4HeckeOne p)) f g q) =
    r * f.toFun g
  have hsupp : Function.support (gsp4ConvTerm (gsp4HeckeSmul r (gsp4HeckeOne p)) f g) ⊆
      ({((1 : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)} : Finset (GSp4LeftCoset p)) := by
    intro q hq
    induction q using Quotient.inductionOn' with
    | h x =>
      change r * (gsp4HeckeOne p).toFun x * f.toFun (x⁻¹ * g) ≠ 0 at hq
      have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hq)
      have hx : x ∈ cartanCompactSubgroup p := by
        by_contra hnot; exact h1 ((gsp4HeckeOne_apply x).2 hnot)
      exact Finset.mem_coe.mpr (Finset.mem_singleton.mpr (QuotientGroup.eq.mpr (by
        simpa using (cartanCompactSubgroup p).inv_mem hx)))
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_singleton]
  change r * (gsp4HeckeOne p).toFun 1 * f.toFun (1⁻¹ * g) = r * f.toFun g
  rw [(gsp4HeckeOne_apply 1).1 (cartanCompactSubgroup p).one_mem, mul_one, inv_one, one_mul]

private lemma gsp4HeckeConv_assoc {p : ℕ} [Fact p.Prime] (a b c : GSp4Hecke p) :
    gsp4HeckeConv (gsp4HeckeConv a b) c = gsp4HeckeConv a (gsp4HeckeConv b c) := by
  classical
  ext g
  change (∑ᶠ q1 : GSp4LeftCoset p, gsp4ConvTerm (gsp4HeckeConv a b) c g q1) =
    ∑ᶠ q2 : GSp4LeftCoset p, gsp4ConvTerm a (gsp4HeckeConv b c) g q2
  let Sa := a.finSupp.toFinset
  let Sb := b.finSupp.toFinset
  let S12 : Finset (GSp4LeftCoset p) :=
    (Sa ×ˢ Sb).image fun pq ↦ ((Quotient.out pq.1 * Quotient.out pq.2 : CartanGSp4 ℚ_[p]) :
      GSp4LeftCoset p)
  have hS12_mem : ∀ (q2 : GSp4LeftCoset p) (x : CartanGSp4 ℚ_[p]), q2 ∈ Sa →
      b.toFun ((Quotient.out q2)⁻¹ * x) ≠ 0 → (x : GSp4LeftCoset p) ∈ (S12 : Set _) := by
    intro q2 x hq2 hb
    let r : GSp4LeftCoset p := (((Quotient.out q2)⁻¹ * x : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)
    have hrb : r ∈ Sb := (Set.Finite.mem_toFinset _).mpr hb
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(q2, r), Finset.mem_product.mpr ⟨hq2, hrb⟩, QuotientGroup.eq.mpr ?_⟩)
    simpa [mul_assoc] using QuotientGroup.eq.mp (Quotient.out_eq' r)
  have hS12_ab : Function.support (gsp4ConvTerm (gsp4HeckeConv a b) c g) ⊆ (S12 : Set _) := by
    intro q1 hq1
    have hab : gsp4HeckeCoset (gsp4HeckeConv a b) q1 ≠ 0 :=
      Quotient.inductionOn' q1 (fun _ h ↦ left_ne_zero_of_mul h) hq1
    induction q1 using Quotient.inductionOn' with
    | h x =>
      change (∑ᶠ q2 : GSp4LeftCoset p, gsp4ConvTerm a b x q2) ≠ 0 at hab
      have hex : ∃ q2 : GSp4LeftCoset p, gsp4ConvTerm a b x q2 ≠ 0 := by
        by_contra hall; push Not at hall; exact hab (by simp [hall])
      rcases hex with ⟨q2, hq2⟩
      have hq2a : q2 ∈ Sa := (Set.Finite.mem_toFinset _).mpr
        (Quotient.inductionOn' q2 (fun _ h ↦ left_ne_zero_of_mul h) hq2)
      have hq2' : gsp4ConvTerm a b x q2 =
          a.toFun (Quotient.out q2) * b.toFun ((Quotient.out q2)⁻¹ * x) := by
        conv_lhs => rw [← Quotient.out_eq' q2]
        exact (gsp4ConvTerm_spec a b x (Quotient.out q2)).1
      exact hS12_mem q2 x hq2a (right_ne_zero_of_mul (hq2' ▸ hq2))
  have hSa_sub : ∀ (h2 : GSp4Hecke p) (z : CartanGSp4 ℚ_[p]),
      Function.support (gsp4ConvTerm a h2 z) ⊆ (Sa : Set _) := fun h2 z q hq ↦
    Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr
      (Quotient.inductionOn' q (fun _ h ↦ left_ne_zero_of_mul h) hq))
  rw [finsum_eq_sum_of_support_subset _ hS12_ab,
    finsum_eq_sum_of_support_subset _ (hSa_sub (gsp4HeckeConv b c) g)]
  have hL : ∀ q1 ∈ S12, gsp4ConvTerm (gsp4HeckeConv a b) c g q1 =
      ∑ q2 ∈ Sa, a.toFun (Quotient.out q2) *
        b.toFun ((Quotient.out q2)⁻¹ * Quotient.out q1) *
        c.toFun ((Quotient.out q1)⁻¹ * g) := by
    intro q1 _
    have h1 : gsp4ConvTerm (gsp4HeckeConv a b) c g q1 =
        (∑ᶠ q2 : GSp4LeftCoset p, gsp4ConvTerm a b (Quotient.out q1) q2) *
          c.toFun ((Quotient.out q1)⁻¹ * g) := by
      conv_lhs => rw [← Quotient.out_eq' q1]
      exact (gsp4ConvTerm_spec (gsp4HeckeConv a b) c g (Quotient.out q1)).1
    rw [h1, finsum_eq_sum_of_support_subset _ (hSa_sub b (Quotient.out q1)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    congr 1; conv_lhs => rw [← Quotient.out_eq' q2]
    exact (gsp4ConvTerm_spec a b (Quotient.out q1) (Quotient.out q2)).1
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q2 hq2 ↦ ?_
  have hR : gsp4ConvTerm a (gsp4HeckeConv b c) g q2 =
      a.toFun (Quotient.out q2) *
        ∑ᶠ r : GSp4LeftCoset p, gsp4ConvTerm b c ((Quotient.out q2)⁻¹ * g) r := by
    conv_lhs => rw [← Quotient.out_eq' q2]
    exact (gsp4ConvTerm_spec a (gsp4HeckeConv b c) g (Quotient.out q2)).1
  rw [hR, ← finsum_comp_equiv (gsp4LeftMulEquiv (Quotient.out q2)).symm]
  have hsubR : Function.support (fun q1 : GSp4LeftCoset p ↦
      gsp4ConvTerm b c ((Quotient.out q2)⁻¹ * g)
        ((gsp4LeftMulEquiv (Quotient.out q2)).symm q1)) ⊆ (S12 : Set _) := by
    intro q1 hq1
    induction q1 using Quotient.inductionOn' with
    | h x =>
      change gsp4ConvTerm b c ((Quotient.out q2)⁻¹ * g)
        ((gsp4LeftMulEquiv (Quotient.out q2)).symm (x : GSp4LeftCoset p)) ≠ 0 at hq1
      rw [(gsp4LeftMulEquiv_mk _ _).2, (gsp4ConvTerm_spec _ _ _ _).1] at hq1
      exact hS12_mem q2 x hq2 (left_ne_zero_of_mul hq1)
  rw [finsum_eq_sum_of_support_subset _ hsubR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q1 _ ↦ ?_
  have hterm : gsp4ConvTerm b c ((Quotient.out q2)⁻¹ * g)
      ((gsp4LeftMulEquiv (Quotient.out q2)).symm q1) =
      b.toFun ((Quotient.out q2)⁻¹ * Quotient.out q1) *
        c.toFun ((Quotient.out q1)⁻¹ * g) := by
    have hq1_out : ((Quotient.out q1 : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p) = q1 :=
      Quotient.out_eq' q1
    have harg : ((Quotient.out q2)⁻¹ * Quotient.out q1)⁻¹ * ((Quotient.out q2)⁻¹ * g) =
        (Quotient.out q1)⁻¹ * g := by group
    conv_lhs => rw [← hq1_out]
    rw [(gsp4LeftMulEquiv_mk _ _).2, (gsp4ConvTerm_spec _ _ _ _).1, harg]
  rw [hterm, mul_assoc]

noncomputable instance instCommRingGSp4Hecke (p : ℕ) [Fact p.Prime] : CommRing (GSp4Hecke p) where
  zero := gsp4HeckeZero p
  one := gsp4HeckeOne p
  add := gsp4HeckeAdd
  neg := gsp4HeckeNeg
  mul := gsp4HeckeConv
  nsmul n f := gsp4HeckeSmul (n : ℚ) f
  zsmul n f := gsp4HeckeSmul (n : ℚ) f
  add_assoc _ _ _ := by ext g; exact add_assoc _ _ _
  zero_add _ := by ext g; exact zero_add _
  add_zero _ := by ext g; exact add_zero _
  neg_add_cancel _ := by ext g; exact neg_add_cancel _
  add_comm _ _ := by ext g; exact add_comm _ _
  nsmul_zero _ := by ext g; exact zero_mul _
  nsmul_succ n f := by
    ext g; change ((n + 1 : ℕ) : ℚ) * f.toFun g = (n : ℚ) * f.toFun g + f.toFun g
    push_cast; ring
  zsmul_zero' _ := by ext g; exact zero_mul _
  zsmul_succ' n f := by
    ext g; change ((n.succ : ℤ) : ℚ) * f.toFun g = (n : ℚ) * f.toFun g + f.toFun g
    push_cast; ring
  zsmul_neg' n f := by
    ext g; change ((Int.negSucc n : ℤ) : ℚ) * f.toFun g = -(((n + 1 : ℕ) : ℚ) * f.toFun g)
    push_cast; ring
  mul_comm f1 f2 := by exact gsp4HeckeConv_comm f1 f2
  mul_assoc a b c := by exact gsp4HeckeConv_assoc a b c
  left_distrib a b c := by
    ext g
    change (∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm a (gsp4HeckeAdd b c) g q) =
      (∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm a b g q) +
      (∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm a c g q)
    rw [← finsum_add_distrib (gsp4ConvTerm_spec a b g 1).2 (gsp4ConvTerm_spec a c g 1).2]
    exact finsum_congr fun q ↦ Quotient.inductionOn' q fun _ ↦ mul_add _ _ _
  right_distrib a b c := by
    ext g
    change (∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm (gsp4HeckeAdd a b) c g q) =
      (∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm a c g q) +
      (∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm b c g q)
    rw [← finsum_add_distrib (gsp4ConvTerm_spec a c g 1).2 (gsp4ConvTerm_spec b c g 1).2]
    exact finsum_congr fun q ↦ Quotient.inductionOn' q fun _ ↦ add_mul _ _ _
  zero_mul a := by
    ext g; change (∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm (gsp4HeckeZero p) a g q) = 0
    simp [show ∀ q, gsp4ConvTerm (gsp4HeckeZero p) a g q = 0 from
      fun q ↦ Quotient.inductionOn' q fun _ ↦ zero_mul _]
  mul_zero a := by
    ext g; change (∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm a (gsp4HeckeZero p) g q) = 0
    simp [show ∀ q, gsp4ConvTerm a (gsp4HeckeZero p) g q = 0 from
      fun q ↦ Quotient.inductionOn' q fun _ ↦ mul_zero _]
  one_mul a := by
    change gsp4HeckeConv (gsp4HeckeOne p) a = a
    have h1 : ∀ f : GSp4Hecke p, gsp4HeckeSmul 1 f = f := fun f ↦ by ext g; exact one_mul _
    simpa [h1] using gsp4HeckeConv_smul_one_left 1 a
  mul_one a := by
    change gsp4HeckeConv a (gsp4HeckeOne p) = a; rw [gsp4HeckeConv_comm]
    have h1 : ∀ f : GSp4Hecke p, gsp4HeckeSmul 1 f = f := fun f ↦ by ext g; exact one_mul _
    simpa [h1] using gsp4HeckeConv_smul_one_left 1 a

noncomputable instance instAlgebraRatGSp4Hecke (p : ℕ) [Fact p.Prime] :
    Algebra ℚ (GSp4Hecke p) where
  smul := gsp4HeckeSmul
  algebraMap :=
    { toFun := fun r ↦ gsp4HeckeSmul r (gsp4HeckeOne p)
      map_one' := by ext g; exact one_mul _
      map_mul' := fun r s ↦ by
        change gsp4HeckeSmul (r * s) (gsp4HeckeOne p) =
          gsp4HeckeConv (gsp4HeckeSmul r (gsp4HeckeOne p)) (gsp4HeckeSmul s (gsp4HeckeOne p))
        have h := gsp4HeckeConv_smul_one_left r (gsp4HeckeSmul s (gsp4HeckeOne p))
        ext g
        have hg := congrArg (fun f : GSp4Hecke p ↦ f.toFun g) h
        change (r * s) * (gsp4HeckeOne p).toFun g = _
        rw [mul_assoc]; exact hg.symm
      map_zero' := by ext g; exact zero_mul _
      map_add' := fun r s ↦ by ext g; exact add_mul _ _ _ }
  commutes' _ _ := mul_comm _ _
  smul_def' r f := by
    change gsp4HeckeSmul r f = gsp4HeckeConv (gsp4HeckeSmul r (gsp4HeckeOne p)) f
    exact (gsp4HeckeConv_smul_one_left r f).symm

/-- Pointwise evaluation formulas for the $\mathbb{Q}$-algebra operations on `GSp4Hecke p`. -/
theorem gsp4Hecke_algebra_apply {p : ℕ} [Fact p.Prime] (f1 f2 : GSp4Hecke p) (r : ℚ)
    (g : CartanGSp4 ℚ_[p]) :
    (0 : GSp4Hecke p).toFun g = 0 ∧
      (g ∈ cartanCompactSubgroup p → (1 : GSp4Hecke p).toFun g = 1) ∧
      (g ∉ cartanCompactSubgroup p → (1 : GSp4Hecke p).toFun g = 0) ∧
      (f1 + f2).toFun g = f1.toFun g + f2.toFun g ∧
      (-f1).toFun g = -f1.toFun g ∧
      (r • f1).toFun g = r * f1.toFun g ∧
      (f1 * f2).toFun g = ∑ᶠ q : GSp4LeftCoset p, gsp4ConvTerm f1 f2 g q := by
  exact ⟨rfl, (gsp4HeckeOne_apply g).1, (gsp4HeckeOne_apply g).2, rfl, rfl, rfl, rfl⟩

/-- Finite sums in `GSp4Hecke p` evaluate pointwise. -/
theorem gsp4Hecke_sum_apply {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (F : ι → GSp4Hecke p) (g : CartanGSp4 ℚ_[p]) :
    (∑ i ∈ s, F i).toFun g = ∑ i ∈ s, (F i).toFun g := by
  induction s using Finset.cons_induction with
  | empty => exact (gsp4Hecke_algebra_apply 0 0 0 g).1
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, (gsp4Hecke_algebra_apply _ _ 0 g).2.2.2.1, ih]

/-- Every element $f \in \mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$ decomposes as a finite
$\mathbb{Q}$-linear combination of the Cartan double-coset indicators `gsp4HeckeBasis p v`. -/
theorem gsp4Hecke_eq_sum_basis {p : ℕ} [Fact p.Prime] (f : GSp4Hecke p) :
    ∃ s : Finset CartanDomCochar,
      f = ∑ v ∈ s, f.toFun (cartanCocharMat p v.val) • gsp4HeckeBasis p v := by
  let s : Finset CartanDomCochar :=
    f.finSupp.toFinset.image fun q ↦ cartanDomInvariant p (Quotient.out q)
  refine ⟨s, ?_⟩
  ext g
  rw [gsp4Hecke_sum_apply]
  have hsmul : ∀ (r : ℚ) (h : GSp4Hecke p), (r • h).toFun g = r * h.toFun g :=
    fun r h ↦ (gsp4Hecke_algebra_apply h 0 r g).2.2.2.2.2.1
  simp only [hsmul, gsp4HeckeBasis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  by_cases hmem : cartanDomInvariant p g ∈ s
  · simp only [hmem, ↓reduceIte]
    rcases (cartanDomInvariant_laws p g).1 with ⟨k1, hk1, k2, hk2, hgeq⟩
    conv_lhs => rw [hgeq, f.biInv k1 hk1 k2 hk2]
  · simp only [hmem, ↓reduceIte]
    by_contra hne
    have hq : (g : GSp4LeftCoset p) ∈ f.finSupp.toFinset := (Set.Finite.mem_toFinset _).mpr hne
    have hin : cartanDomInvariant p (Quotient.out (g : GSp4LeftCoset p)) ∈ s :=
      Finset.mem_image_of_mem _ hq
    have heq : cartanDomInvariant p (Quotient.out (g : GSp4LeftCoset p)) =
        cartanDomInvariant p g := by
      have hk : (Quotient.out (g : GSp4LeftCoset p))⁻¹ * g ∈ cartanCompactSubgroup p :=
        QuotientGroup.eq.mp (Quotient.out_eq' (g : GSp4LeftCoset p))
      have hEq : g = 1 * Quotient.out (g : GSp4LeftCoset p) *
          ((Quotient.out (g : GSp4LeftCoset p))⁻¹ * g) := by group
      conv_rhs => rw [hEq]
      rw [(cartanDomInvariant_laws p _).2.2.1 1 (cartanCompactSubgroup p).one_mem _ hk]
    exact hmem (heq ▸ hin)

end SphericalHeckeAlgebra

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
