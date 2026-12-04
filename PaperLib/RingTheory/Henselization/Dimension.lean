module

public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.Etale.IndEtale
public import TauCeti.RingTheory.Henselization.Local

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.RingTheory.Depth.Flat
import TauCeti.RingTheory.Flat.Noetherian
import TauCeti.RingTheory.Henselization.Henselian
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.Henselization.Noetherian
import TauCeti.RingTheory.RegularLocalRing.Flat

/-!
# Stalk Unramifiedness, Krull Dimension, Depth, Cohen–Macaulayness, and Serre's Conditions

Let `R` be a commutative ring, `S` an ind-étale `R`-algebra (`TauCeti.Algebra.IndEtale R S`), and
`TauCeti.Henselization.algebra I` the henselization of `(R, I)` along an ideal `I ≤ ⊤`. This module
develops the stalkwise unramified structure of ind-étale algebras and deduces the behavior of
prime-ideal heights, Krull dimension, module and ring depth, Serre's conditions `(R_n)` and `(S_n)`,
Cohen–Macaulayness, and global regularity under pair and local henselization:

1. **Ind-étale algebras over a field and unconditional stalk unramifiedness**:
   When `K` is a field, every ind-étale `K`-algebra `S` is integral over `K`, von Neumann regular
   (`∀ x : S, ∃ y : S, x ^ 2 * y = x`), and reduced; every prime ideal `q` of `S` is maximal and
   its prime localization `Localization.AtPrime q` is a field. Over an arbitrary commutative ring
   `R` (without Noetherian hypotheses), for every prime `q` of an ind-étale `R`-algebra `S` lying
   over `p`, the fibre stalk `S_q ⧸ p S_q` is canonically a prime localization of the ind-étale
   `κ(p)`-algebra `κ(p) ⊗[R] S` and is therefore a field, forcing `(p R_p) S_q = p S_q = q S_q`.
   When `S` is Noetherian, flat local dimension, depth, and cotangent formulas yield
   `dim(S_q) = dim(R_{q ∩ R})`, `ht(q) = ht(q ∩ R)`, `depth(S_q) = depth(R_{q ∩ R})`, and
   `IsRegularLocalRing S_q ↔ IsRegularLocalRing R_{q ∩ R}`.
2. **Krull dimension and depth under henselization (Stacks Tags 06LK, 06LL)**:
   For any Noetherian commutative ring `R` and ideal `I`, `dim(R^{h,I}) ≤ dim(R)`, with equality
   whenever `I ≤ (⊥ : Ideal R).jacobson` (and in particular `dim(R^h) = dim(R)` for a Noetherian
   local ring `R`). For a Noetherian local ring `(R, 𝔪)` and finitely generated `R`-module `M`,
   `depth_{R^h}(R^h ⊗[R] M) = depth_R(M)` and `depth_{R^h}(R^h) = depth_R(R)`.
3. **Cohen–Macaulayness, Serre's conditions `(R_n)` and `(S_n)`, and global regularity
   (Stacks Tags 06LM, 06LN)**:
   For any Noetherian commutative ring `R` and ideal `I`, `(R_n)`, `(S_n)`, Cohen–Macaulayness, and
   global regularity ascend from `R` to `R^{h,I}`, and satisfy full `↔` equivalences whenever
   `I ≤ (⊥ : Ideal R).jacobson` (in particular for a local ring at its maximal ideal).
4. **Non-vacuity and strict dimension drop outside the Jacobson radical**:
   On `ℤ` at `(5)`, `ℤ^{h,(5)}` is a nontrivial 1-dimensional Cohen–Macaulay regular ring; on
   `ZMod 4` at `(2)`, `(ZMod 4)^{h,(2)}` is nontrivial and Cohen–Macaulay yet non-regular; and on
   `ZMod 2 × ℤ` at `I = Ideal.span {((0 : ZMod 2), (1 : ℤ))}`, `(ZMod 2 × ℤ)^{h,I}` is nontrivial
   of Krull dimension `0 < 1 = dim(ZMod 2 × ℤ)`, witnessing sharpness of the Jacobson-radical
   hypothesis.

## Main declarations

* `TauCeti.Algebra.IndEtale.isIntegral_of_field`,
  `TauCeti.Algebra.IndEtale.exists_sq_mul_eq_of_field`,
  `TauCeti.Algebra.IndEtale.isReduced_of_field`,
  `TauCeti.Algebra.IndEtale.isMaximal_of_isPrime_of_field`,
  `TauCeti.Algebra.IndEtale.isField_localization_atPrime_of_field`: integrality, von Neumann
  regularity, reducedness, prime maximality, and field prime localizations of ind-étale algebras
  over a field.
* `TauCeti.Algebra.IndEtale.isField_quotient_map_localization_atPrime`,
  `TauCeti.Algebra.IndEtale.map_localization_atPrime_eq_maximalIdeal`,
  `TauCeti.Algebra.IndEtale.map_maximalIdeal_localization_atPrime`: unconditional stalk
  unramifiedness `(p R_p) S_q = p S_q = q S_q` over any commutative ring.
* `TauCeti.Algebra.IndEtale.ringKrullDim_localization_atPrime_eq`,
  `TauCeti.Algebra.IndEtale.height_eq_height_under`,
  `TauCeti.Algebra.IndEtale.depth_localization_atPrime_eq`,
  `TauCeti.Algebra.IndEtale.isRegularLocalRing_localization_atPrime_iff`: stalk Krull dimension,
  prime height, stalk depth, and stalk regularity invariance for Noetherian ind-étale algebras.
* `TauCeti.Henselization.isField_quotient_map_localization_atPrime`,
  `TauCeti.Henselization.map_maximalIdeal_localization_atPrime`,
  `TauCeti.Henselization.ringKrullDim_localization_atPrime_eq`,
  `TauCeti.Henselization.height_eq_height_under`,
  `TauCeti.Henselization.depth_localization_atPrime_eq`,
  `TauCeti.Henselization.isRegularLocalRing_localization_atPrime_iff`: stalkwise specializations to
  pair henselizations `algebra I`.
* `TauCeti.Henselization.ringKrullDim_algebra_le`,
  `TauCeti.Henselization.ringKrullDim_algebra_eq_of_le_jacobson`,
  `TauCeti.Henselization.ringKrullDim_algebra_maximalIdeal`: Krull dimension upper bound and
  Jacobson/local equality under henselization (Stacks Tag 06LK).
* `TauCeti.Henselization.depth_tensorProduct_algebra`,
  `TauCeti.Henselization.depth_algebra_maximalIdeal`: module and ring depth preservation over local
  henselizations (Stacks Tag 06LL).
* `TauCeti.Henselization.satisfiesSerreR_algebra`,
  `TauCeti.Henselization.satisfiesSerreS_algebra`,
  `TauCeti.Henselization.isCohenMacaulay_algebra`,
  `TauCeti.Henselization.isRegularRing_algebra`,
  `TauCeti.Henselization.satisfiesSerreR_algebra_iff_of_le_jacobson`,
  `TauCeti.Henselization.satisfiesSerreR_algebra_maximalIdeal_iff`,
  `TauCeti.Henselization.satisfiesSerreS_algebra_iff_of_le_jacobson`,
  `TauCeti.Henselization.satisfiesSerreS_algebra_maximalIdeal_iff`,
  `TauCeti.Henselization.isCohenMacaulay_algebra_iff_of_le_jacobson`,
  `TauCeti.Henselization.isCohenMacaulay_algebra_maximalIdeal_iff`,
  `TauCeti.Henselization.isCohenMacaulay_self_algebra_maximalIdeal_iff`,
  `TauCeti.Henselization.isRegularRing_algebra_iff_of_le_jacobson`,
  `TauCeti.Henselization.isRegularRing_algebra_maximalIdeal_iff`: ascent and Jacobson/local
  equivalences for `(R_n)`, `(S_n)`, Cohen–Macaulayness, and global regularity (Stacks Tags 06LM,
  06LN).
* `TauCeti.Henselization.ringKrullDim_algebra_span_five_int`,
  `TauCeti.Henselization.not_isRegularRing_algebra_span_two_zmod_four`,
  `TauCeti.Henselization.ringKrullDim_algebra_span_zmod_two_prod_int`,
  `TauCeti.Henselization.exists_nontrivial_ringKrullDim_algebra_lt`: positive, negative, and strict
  dimension-drop sharpness witnesses.
-/

public section

open CategoryTheory Limits IsLocalRing TensorProduct Algebra.TensorProduct
open scoped Pointwise

universe u

private theorem depth_quotient_maximalIdeal {S : Type u} [CommRing S] [IsLocalRing S] :
    IsLocalRing.depth (ModuleCat.of S (S ⧸ maximalIdeal S)) = 0 := by
  rw [IsLocalRing.depth_eq_zero_iff_nontrivial_linearMap]
  exact nontrivial_of_ne (LinearMap.id : S ⧸ maximalIdeal S →ₗ[S] S ⧸ maximalIdeal S) 0
    fun h ↦ one_ne_zero (LinearMap.congr_fun h 1)

namespace TauCeti.Algebra.IndEtale

section Field

/-- Every ind-étale algebra over a field is integral over that field: each element comes from an
étale stage, which is finite-dimensional and hence integral over the base field. -/
instance isIntegral_of_field {K S : Type u} [Field K] [CommRing S] [Algebra K S] [IndEtale K S] :
    Algebra.IsIntegral K S := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨J, _, _, pres, hD⟩ := IndEtale.ind_etale (R := K) (S := S)
  obtain ⟨j, a, rfl⟩ := Concrete.isColimit_exists_rep pres.diag pres.isColimit x
  have := hD j
  have : Module.Finite K (pres.diag.obj j) :=
    Algebra.FormallyUnramified.finite_of_free K (pres.diag.obj j)
  exact (Algebra.IsIntegral.isIntegral (R := K) a).map (pres.cocone.ι.app j).hom

/-- Every ind-étale algebra over a field `K` is von Neumann regular: for every `x : S` there exists
`y : S` with `x ^ 2 * y = x`. Each étale stage is a finite product of fields, where componentwise
inversion supplies the witness. -/
theorem exists_sq_mul_eq_of_field (K : Type u) [Field K] {S : Type u} [CommRing S] [Algebra K S]
    [IndEtale K S] (x : S) : ∃ y : S, x ^ 2 * y = x := by
  obtain ⟨J, _, _, pres, hD⟩ := IndEtale.ind_etale (R := K) (S := S)
  obtain ⟨j, a, rfl⟩ := Concrete.isColimit_exists_rep pres.diag pres.isColimit x
  obtain ⟨I, _, Ai, _, _, e, _⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod K (pres.diag.obj j)).mp (hD j)
  let b : pres.diag.obj j := e.symm (fun i ↦ (e a i)⁻¹)
  have hb : a ^ 2 * b = a := by
    apply e.injective
    ext i
    simp only [b, map_mul, map_pow, AlgEquiv.apply_symm_apply, Pi.mul_apply, Pi.pow_apply]
    by_cases hi : e a i = 0
    · simp [hi]
    · rw [sq, mul_assoc, mul_inv_cancel₀ hi, mul_one]
  exact ⟨(pres.cocone.ι.app j).hom b, by rw [← map_pow, ← map_mul, hb]⟩

/-- Every ind-étale algebra over a field `K` is reduced. -/
theorem isReduced_of_field (K : Type u) [Field K] {S : Type u} [CommRing S] [Algebra K S]
    [IndEtale K S] : IsReduced S := by
  refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
  induction n with
  | zero =>
    rw [pow_zero] at hn
    have : Subsingleton S := subsingleton_of_zero_eq_one hn.symm
    exact Subsingleton.elim x 0
  | succ n ih =>
    rcases n with _ | m
    · simpa using hn
    · obtain ⟨y, hy⟩ := exists_sq_mul_eq_of_field K x
      apply ih
      calc
        x ^ (m + 1) = x ^ m * x := pow_succ x m
        _ = x ^ m * (x ^ 2 * y) := by rw [hy]
        _ = x ^ (m + 1 + 1) * y := by ring
        _ = 0 := by rw [hn, zero_mul]

/-- In an ind-étale algebra over a field `K`, every prime ideal is maximal. -/
theorem isMaximal_of_isPrime_of_field (K : Type u) [Field K] {S : Type u} [CommRing S]
    [Algebra K S] [IndEtale K S] (q : Ideal S) [q.IsPrime] : q.IsMaximal :=
  Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := K) q inferInstance

/-- In an ind-étale algebra over a field `K`, the localization at every prime ideal is a field:
every `x ∈ q` satisfies `(1 - x * y) * x = 0` for some `y : S` with `1 - x * y ∉ q`. -/
theorem isField_localization_atPrime_of_field (K : Type u) [Field K] {S : Type u} [CommRing S]
    [Algebra K S] [IndEtale K S] (q : Ideal S) [q.IsPrime] :
    IsField (Localization.AtPrime q) := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_eq_bot_iff_le_ker]
  intro x hx
  rw [RingHom.mem_ker]
  obtain ⟨y, hy⟩ := exists_sq_mul_eq_of_field K x
  have hs : 1 - x * y ∈ q.primeCompl := by
    intro hmem
    apply Ideal.IsPrime.ne_top' (I := q)
    rw [Ideal.eq_top_iff_one]
    have hxy : x * y ∈ q := q.mul_mem_right y hx
    simpa using q.add_mem hmem hxy
  exact (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q) x).mpr
    ⟨⟨1 - x * y, hs⟩, by dsimp; linear_combination -hy⟩

end Field

section Stalk

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [IndEtale R S]

/-- For an arbitrary commutative ring `R`, an ind-étale `R`-algebra `S`, and a prime ideal `q` of
`S` lying over `p`, the fibre stalk `S_q ⧸ p S_q` is a field without any Noetherian hypothesis. -/
theorem isField_quotient_map_localization_atPrime (p : Ideal R) [p.IsPrime] (q : Ideal S)
    [q.IsPrime] [q.LiesOver p] :
    IsField (Localization.AtPrime q ⧸ p.map (algebraMap R (Localization.AtPrime q))) := by
  obtain ⟨Q, _, hQ⟩ : ∃ Q : Ideal (p.Fiber S), Q.IsPrime ∧ Q.comap includeRight = q :=
    ⟨((PrimeSpectrum.primesOverOrderIsoFiber R S p) ⟨q, ‹_›, ‹_›⟩).asIdeal,
      ((PrimeSpectrum.primesOverOrderIsoFiber R S p) ⟨q, ‹_›, ‹_›⟩).isPrime,
      congrArg Subtype.val ((PrimeSpectrum.primesOverOrderIsoFiber R S p).symm_apply_apply _)⟩
  subst hQ
  set r := Q.comap (includeRight : S →ₐ[R] p.Fiber S)
  let := Localization.AtPrime.algebraOfLiesOver p r
  let e := (Ideal.Fiber.localizationAlgEquivQuotient p Q).toRingEquiv
  let em : Localization.AtPrime Q ≃*
      (Localization.AtPrime r ⧸ p.map (algebraMap R (Localization.AtPrime r))) :=
    { toEquiv := e.toEquiv, map_mul' := e.map_mul }
  exact em.symm.isField (isField_localization_atPrime_of_field p.ResidueField Q)

/-- For an arbitrary commutative ring `R` and ind-étale `R`-algebra `S`, if `q` is a prime ideal of
`S` lying over `p`, then `p` generates the maximal ideal `q S_q` of `Localization.AtPrime q`. -/
theorem map_localization_atPrime_eq_maximalIdeal (p : Ideal R) [p.IsPrime] (q : Ideal S)
    [q.IsPrime] [q.LiesOver p] :
    p.map (algebraMap R (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
  have hmax : (p.map (algebraMap R (Localization.AtPrime q))).IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
      (isField_quotient_map_localization_atPrime p q)
  exact IsLocalRing.eq_maximalIdeal hmax

variable (R) in
/-- Unconditional stalk unramifiedness for ind-étale algebras: for any commutative ring `R`,
ind-étale `R`-algebra `S`, and prime ideal `q` of `S`, the maximal ideal of `R_{q ∩ R}` maps onto
the maximal ideal of `S_q` along the canonical local homomorphism `R_{q ∩ R} → S_q`. -/
theorem map_maximalIdeal_localization_atPrime (q : Ideal S) [q.IsPrime] :
    (IsLocalRing.maximalIdeal (Localization.AtPrime (q.under R))).map
        (Localization.localRingHom (q.under R) q (algebraMap R S) rfl) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  change (IsLocalRing.maximalIdeal (Localization.AtPrime (q.under R))).map
      (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q)) = _
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  exact map_localization_atPrime_eq_maximalIdeal (q.under R) q

/-- For a Noetherian ind-étale `R`-algebra `S` and any prime ideal `q` of `S`, the local rings
`S_q` and `R_{q ∩ R}` have the same Krull dimension. Noetherianity of `R_{q ∩ R}` descends along
the faithfully flat local map `R_{q ∩ R} → S_q`. -/
theorem ringKrullDim_localization_atPrime_eq [IsNoetherianRing S] (q : Ideal S) [q.IsPrime] :
    ringKrullDim (Localization.AtPrime q) = ringKrullDim (Localization.AtPrime (q.under R)) := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  have : IsLocalHom (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom _ _ _ rfl
  have : Module.FaithfullyFlat (Localization.AtPrime (q.under R)) (Localization.AtPrime q) :=
    .of_flat_of_isLocalHom
  have : IsNoetherianRing (Localization.AtPrime (q.under R)) :=
    IsNoetherianRing.of_faithfullyFlat (Localization.AtPrime q)
  exact TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq
    (map_maximalIdeal_localization_atPrime R q)

/-- For a Noetherian ind-étale `R`-algebra `S`, every prime ideal `q` of `S` has the same height
as its contraction `q ∩ R` in `R`. -/
theorem height_eq_height_under [IsNoetherianRing S] (q : Ideal S) [q.IsPrime] :
    q.height = (q.under R).height := by
  have h := ringKrullDim_localization_atPrime_eq (R := R) q
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q,
    IsLocalization.AtPrime.ringKrullDim_eq_height (q.under R)] at h
  exact WithBot.coe_inj.mp h

/-- For a Noetherian ind-étale `R`-algebra `S` and any prime ideal `q` of `S`, the local rings
`S_q` and `R_{q ∩ R}` have the same depth. -/
theorem depth_localization_atPrime_eq [IsNoetherianRing S] (q : Ideal S) [q.IsPrime] :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q)) =
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (q.under R))
        (Localization.AtPrime (q.under R))) := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  have : IsLocalHom (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom _ _ _ rfl
  have : Module.FaithfullyFlat (Localization.AtPrime (q.under R)) (Localization.AtPrime q) :=
    .of_flat_of_isLocalHom
  have : IsNoetherianRing (Localization.AtPrime (q.under R)) :=
    IsNoetherianRing.of_faithfullyFlat (Localization.AtPrime q)
  have hmax : (maximalIdeal (Localization.AtPrime (q.under R))).map
      (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q)) =
        maximalIdeal (Localization.AtPrime q) :=
    map_maximalIdeal_localization_atPrime R q
  rw [IsLocalRing.depth_eq_add_of_flat (R := Localization.AtPrime (q.under R))
    (S := Localization.AtPrime q),
    IsLocalRing.depth_eq_of_linearEquiv (Submodule.quotEquivOfEq _ _ hmax),
    depth_quotient_maximalIdeal, add_zero]

/-- For a Noetherian ind-étale `R`-algebra `S` and any prime ideal `q` of `S`, `S_q` is a regular
local ring if and only if `R_{q ∩ R}` is a regular local ring. -/
theorem isRegularLocalRing_localization_atPrime_iff [IsNoetherianRing S] (q : Ideal S)
    [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) ↔
      IsRegularLocalRing (Localization.AtPrime (q.under R)) := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  exact TauCeti.isRegularLocalRing_iff_of_flat_of_map_maximalIdeal_eq
    (map_maximalIdeal_localization_atPrime R q)

end Stalk

end TauCeti.Algebra.IndEtale

namespace TauCeti.Henselization

section StalkUnramified

variable {R : Type u} [CommRing R]

/-- For any commutative ring `R`, ideal `I` of `R`, and prime ideal `q` of `algebra I`, the fibre
stalk `(algebra I)_q ⧸ (q ∩ R) (algebra I)_q` is a field. -/
theorem isField_quotient_map_localization_atPrime (I : Ideal R) (q : Ideal (algebra I))
    [q.IsPrime] :
    IsField (Localization.AtPrime q ⧸
      (q.under R).map (algebraMap R (Localization.AtPrime q))) :=
  Algebra.IndEtale.isField_quotient_map_localization_atPrime (q.under R) q

/-- Unconditional stalk unramifiedness for pair henselizations: for any commutative ring `R`, ideal
`I` of `R`, and prime ideal `q` of `algebra I`, the maximal ideal of `R_{q ∩ R}` generates the
maximal ideal of `(algebra I)_q`. -/
theorem map_maximalIdeal_localization_atPrime (I : Ideal R) (q : Ideal (algebra I)) [q.IsPrime] :
    (IsLocalRing.maximalIdeal (Localization.AtPrime (q.under R))).map
        (Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) :=
  Algebra.IndEtale.map_maximalIdeal_localization_atPrime R q

/-- Over a Noetherian commutative ring `R`, localizing `algebra I` at any prime ideal `q` preserves
the Krull dimension of the underlying stalk `R_{q ∩ R}`. -/
theorem ringKrullDim_localization_atPrime_eq [IsNoetherianRing R] (I : Ideal R)
    (q : Ideal (algebra I)) [q.IsPrime] :
    ringKrullDim (Localization.AtPrime q) = ringKrullDim (Localization.AtPrime (q.under R)) :=
  Algebra.IndEtale.ringKrullDim_localization_atPrime_eq q

/-- Over a Noetherian commutative ring `R`, every prime ideal `q` of `algebra I` has the same
height as its contraction `q ∩ R` in `R`. -/
theorem height_eq_height_under [IsNoetherianRing R] (I : Ideal R) (q : Ideal (algebra I))
    [q.IsPrime] : q.height = (q.under R).height :=
  Algebra.IndEtale.height_eq_height_under q

/-- Over a Noetherian commutative ring `R`, localizing `algebra I` at any prime ideal `q` preserves
the depth of the underlying stalk `R_{q ∩ R}`. -/
theorem depth_localization_atPrime_eq [IsNoetherianRing R] (I : Ideal R)
    (q : Ideal (algebra I)) [q.IsPrime] :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q)) =
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (q.under R))
        (Localization.AtPrime (q.under R))) :=
  Algebra.IndEtale.depth_localization_atPrime_eq q

/-- Over a Noetherian commutative ring `R`, the prime localization `(algebra I)_q` is a regular
local ring if and only if `R_{q ∩ R}` is a regular local ring. -/
theorem isRegularLocalRing_localization_atPrime_iff [IsNoetherianRing R] (I : Ideal R)
    (q : Ideal (algebra I)) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) ↔
      IsRegularLocalRing (Localization.AtPrime (q.under R)) :=
  Algebra.IndEtale.isRegularLocalRing_localization_atPrime_iff q

end StalkUnramified

section DimensionAndDepth

/-- For any Noetherian commutative ring `R` and ideal `I`, the Krull dimension of the pair
henselization `algebra I` is at most the Krull dimension of `R`. -/
theorem ringKrullDim_algebra_le {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    ringKrullDim (algebra I) ≤ ringKrullDim R := by
  refine (ringKrullDim_le_iff_height_le _).mpr fun q _ ↦ ?_
  rw [height_eq_height_under I q]
  exact Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'

/-- For a Noetherian commutative ring `R` and an ideal `I` contained in the Jacobson radical of
`R`, the pair henselization `algebra I` has the same Krull dimension as `R`. -/
theorem ringKrullDim_algebra_eq_of_le_jacobson {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} (hI : I ≤ (⊥ : Ideal R).jacobson) :
    ringKrullDim (algebra I) = ringKrullDim R := by
  refine le_antisymm (ringKrullDim_algebra_le I) ?_
  have := faithfullyFlat_of_le_jacobson I hI
  refine (ringKrullDim_le_iff_height_le _).mpr fun p _ ↦ ?_
  obtain ⟨q, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := algebra I) p
  have hqp : p = q.under R := Ideal.LiesOver.over
  subst hqp
  rw [← height_eq_height_under I q]
  exact Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'

/-- The henselization of a Noetherian local ring along its maximal ideal preserves Krull dimension
(Stacks Project, Tag 06LK). -/
@[stacks 06LK, simp]
theorem ringKrullDim_algebra_maximalIdeal (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ringKrullDim (algebra (maximalIdeal R)) = ringKrullDim R :=
  ringKrullDim_algebra_eq_of_le_jacobson (maximalIdeal_le_jacobson ⊥)

/-- Over a Noetherian local ring `(R, 𝔪)`, base change to the local henselization
`R^h = algebra 𝔪` preserves the depth of every finitely generated `R`-module `M`
(Stacks Project, Tag 06LL). -/
@[stacks 06LL, simp]
theorem depth_tensorProduct_algebra {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsLocalRing.depth (ModuleCat.of (algebra (maximalIdeal R))
      (algebra (maximalIdeal R) ⊗[R] M)) = IsLocalRing.depth (ModuleCat.of R M) := by
  set H := algebra (maximalIdeal R)
  have hmax : ((maximalIdeal R).map (algebraMap R H) • ⊤ : Submodule H H) = maximalIdeal H := by
    simpa using (maximalIdeal_eq_extended (maximalIdeal R)).symm
  rw [IsLocalRing.depth_tensorProduct_eq_add_of_flat (R := R) (S := H) (N := H) (M := M),
    IsLocalRing.depth_eq_of_linearEquiv (Submodule.quotEquivOfEq _ _ hmax),
    depth_quotient_maximalIdeal, add_zero]

/-- The henselization of a Noetherian local ring along its maximal ideal preserves ring depth
(Stacks Project, Tag 06LL). -/
@[stacks 06LL, simp]
theorem depth_algebra_maximalIdeal (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    IsLocalRing.depth (ModuleCat.of (algebra (maximalIdeal R)) (algebra (maximalIdeal R))) =
      IsLocalRing.depth (ModuleCat.of R R) := by
  rw [← depth_tensorProduct_algebra (R := R) R]
  exact (IsLocalRing.depth_eq_of_linearEquiv
    (TensorProduct.AlgebraTensorModule.rid R (algebra (maximalIdeal R))
      (algebra (maximalIdeal R)))).symm

end DimensionAndDepth

section CohenMacaulaySerreRegular

/-- Serre's condition `(R_n)` ascends from a Noetherian commutative ring `R` to its henselization
`algebra I` along any ideal `I`. -/
theorem satisfiesSerreR_algebra {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    {n : ℕ} (h : Ring.SatisfiesSerreR n R) :
    Ring.SatisfiesSerreR n (algebra I) := by
  rw [Ring.satisfiesSerreR_iff] at h ⊢
  intro q _ hq
  rw [height_eq_height_under I q] at hq
  exact (isRegularLocalRing_localization_atPrime_iff I q).mpr (h (q.under R) hq)

/-- Serre's condition `(S_n)` ascends from a Noetherian commutative ring `R` to its henselization
`algebra I` along any ideal `I`. -/
theorem satisfiesSerreS_algebra {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    {n : ℕ} (h : Module.SatisfiesSerreS n R R) :
    Module.SatisfiesSerreS n (algebra I) (algebra I) := by
  rw [Module.satisfiesSerreS_self_iff] at h ⊢
  intro q _
  rw [ringKrullDim_localization_atPrime_eq I q, depth_localization_atPrime_eq I q]
  exact h (q.under R)

/-- The henselization of a Cohen–Macaulay ring along any ideal is a Cohen–Macaulay ring. -/
instance isCohenMacaulay_algebra {R : Type u} [CommRing R] (I : Ideal R)
    [TauCeti.Ring.IsCohenMacaulay R] : TauCeti.Ring.IsCohenMacaulay (algebra I) :=
  TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mpr fun n ↦
    satisfiesSerreS_algebra I
      (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp ‹_› n)

/-- The henselization of a regular ring along any ideal is a regular ring. -/
instance isRegularRing_algebra {R : Type u} [CommRing R] (I : Ideal R) [IsRegularRing R] :
    IsRegularRing (algebra I) :=
  isRegularRing_iff.mpr fun q _ ↦
    (isRegularLocalRing_localization_atPrime_iff I q).mpr inferInstance

/-- When `I` lies in the Jacobson radical of a Noetherian commutative ring `R`, `algebra I`
satisfies Serre's condition `(R_n)` if and only if `R` does. -/
theorem satisfiesSerreR_algebra_iff_of_le_jacobson {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} {n : ℕ} (hI : I ≤ (⊥ : Ideal R).jacobson) :
    Ring.SatisfiesSerreR n (algebra I) ↔ Ring.SatisfiesSerreR n R := by
  refine ⟨fun h ↦ ?_, satisfiesSerreR_algebra I⟩
  have := faithfullyFlat_of_le_jacobson I hI
  rw [Ring.satisfiesSerreR_iff] at h ⊢
  intro p _ hp
  obtain ⟨q, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := algebra I) p
  have hqp : p = q.under R := Ideal.LiesOver.over
  subst hqp
  have hq : q.height ≤ n := by
    rwa [height_eq_height_under I q]
  exact (isRegularLocalRing_localization_atPrime_iff I q).mp (h q hq)

/-- Over a Noetherian local ring `R`, its henselization along the maximal ideal satisfies Serre's
condition `(R_n)` if and only if `R` does (Stacks Project, Tag 06LM). -/
@[stacks 06LM, simp]
theorem satisfiesSerreR_algebra_maximalIdeal_iff (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {n : ℕ} :
    Ring.SatisfiesSerreR n (algebra (maximalIdeal R)) ↔ Ring.SatisfiesSerreR n R :=
  satisfiesSerreR_algebra_iff_of_le_jacobson (maximalIdeal_le_jacobson ⊥)

/-- When `I` lies in the Jacobson radical of a Noetherian commutative ring `R`, `algebra I`
satisfies Serre's condition `(S_n)` if and only if `R` does. -/
theorem satisfiesSerreS_algebra_iff_of_le_jacobson {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} {n : ℕ} (hI : I ≤ (⊥ : Ideal R).jacobson) :
    Module.SatisfiesSerreS n (algebra I) (algebra I) ↔ Module.SatisfiesSerreS n R R := by
  refine ⟨fun h ↦ ?_, satisfiesSerreS_algebra I⟩
  have := faithfullyFlat_of_le_jacobson I hI
  rw [Module.satisfiesSerreS_self_iff] at h ⊢
  intro p _
  obtain ⟨q, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := algebra I) p
  have hqp : p = q.under R := Ideal.LiesOver.over
  subst hqp
  have hq := h q
  rwa [ringKrullDim_localization_atPrime_eq I q, depth_localization_atPrime_eq I q] at hq

/-- Over a Noetherian local ring `R`, its henselization along the maximal ideal satisfies Serre's
condition `(S_n)` if and only if `R` does (Stacks Project, Tag 06LM). -/
@[stacks 06LM, simp]
theorem satisfiesSerreS_algebra_maximalIdeal_iff (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {n : ℕ} :
    Module.SatisfiesSerreS n (algebra (maximalIdeal R)) (algebra (maximalIdeal R)) ↔
      Module.SatisfiesSerreS n R R :=
  satisfiesSerreS_algebra_iff_of_le_jacobson (maximalIdeal_le_jacobson ⊥)

/-- When `I` lies in the Jacobson radical of a commutative ring `R`, `algebra I` is a
Cohen–Macaulay ring if and only if `R` is (Noetherianity is included in `IsCohenMacaulay` on both
sides). -/
theorem isCohenMacaulay_algebra_iff_of_le_jacobson {R : Type u} [CommRing R] {I : Ideal R}
    (hI : I ≤ (⊥ : Ideal R).jacobson) :
    TauCeti.Ring.IsCohenMacaulay (algebra I) ↔ TauCeti.Ring.IsCohenMacaulay R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have : IsNoetherianRing R := (isNoetherianRing_iff_of_le_jacobson I hI).mp inferInstance
  exact TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mpr fun n ↦
    (satisfiesSerreS_algebra_iff_of_le_jacobson hI).mp
      (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp ‹_› n)

/-- A local ring is a Cohen–Macaulay ring if and only if its henselization along the maximal ideal
is a Cohen–Macaulay ring (Stacks Project, Tag 06LM). -/
@[stacks 06LM, simp]
theorem isCohenMacaulay_algebra_maximalIdeal_iff (R : Type u) [CommRing R] [IsLocalRing R] :
    TauCeti.Ring.IsCohenMacaulay (algebra (maximalIdeal R)) ↔ TauCeti.Ring.IsCohenMacaulay R :=
  isCohenMacaulay_algebra_iff_of_le_jacobson (maximalIdeal_le_jacobson ⊥)

/-- Over a Noetherian local ring `R`, its henselization along the maximal ideal is Cohen–Macaulay
as a module over itself if and only if `R` is (Stacks Project, Tag 06LM). -/
@[stacks 06LM, simp]
theorem isCohenMacaulay_self_algebra_maximalIdeal_iff (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    Module.IsCohenMacaulay (algebra (maximalIdeal R)) (algebra (maximalIdeal R)) ↔
      Module.IsCohenMacaulay R R := by
  rw [← TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing,
    ← TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing,
    isCohenMacaulay_algebra_maximalIdeal_iff]

/-- When `I` lies in the Jacobson radical of a commutative ring `R`, `algebra I` is a regular ring
if and only if `R` is (Noetherianity is included in `IsRegularRing` on both sides). -/
theorem isRegularRing_algebra_iff_of_le_jacobson {R : Type u} [CommRing R] {I : Ideal R}
    (hI : I ≤ (⊥ : Ideal R).jacobson) :
    IsRegularRing (algebra I) ↔ IsRegularRing R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have := faithfullyFlat_of_le_jacobson I hI
  exact TauCeti.IsRegularRing.of_faithfullyFlat (S := algebra I)

/-- A local ring is a regular ring if and only if its henselization along the maximal ideal is a
regular ring (Stacks Project, Tag 06LN). -/
@[stacks 06LN, simp]
theorem isRegularRing_algebra_maximalIdeal_iff (R : Type u) [CommRing R] [IsLocalRing R] :
    IsRegularRing (algebra (maximalIdeal R)) ↔ IsRegularRing R :=
  isRegularRing_algebra_iff_of_le_jacobson (maximalIdeal_le_jacobson ⊥)

end CohenMacaulaySerreRegular

section Witnesses

/-- Positive nontriviality, dimension, Cohen–Macaulay, and regularity witness: the henselization of
`ℤ` along `(5)` is a nontrivial 1-dimensional Cohen–Macaulay regular ring. -/
theorem ringKrullDim_algebra_span_five_int :
    Nontrivial (algebra (Ideal.span {(5 : ℤ)})) ∧
      ringKrullDim (algebra (Ideal.span {(5 : ℤ)})) = 1 ∧
      TauCeti.Ring.IsCohenMacaulay (algebra (Ideal.span {(5 : ℤ)})) ∧
      IsRegularRing (algebra (Ideal.span {(5 : ℤ)})) := by
  set I : Ideal ℤ := Ideal.span {(5 : ℤ)}
  have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hmax : I.IsMaximal := hp5.isMaximal_span_singleton
  have hnt : Nontrivial (algebra I) := (nontrivial_iff I).mpr hmax.ne_top
  have hm_under : (maximalIdeal (algebra I)).under ℤ = I := by
    change (maximalIdeal (algebra I)).comap (algebraMap ℤ (algebra I)) = I
    rw [maximalIdeal_eq_extended I, comap_extended I]
  have hne0 : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (by decide)
  have hdvr : IsDiscreteValuationRing (Localization.AtPrime I) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hne0
      (Localization.AtPrime I)
  have hdimI : (I.height : WithBot ℕ∞) = 1 := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height I (Localization.AtPrime I)]
    exact IsDiscreteValuationRing.ringKrullDim_eq_one (Localization.AtPrime I)
  have hdim : ringKrullDim (algebra I) = 1 := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      height_eq_height_under I (maximalIdeal (algebra I)), hm_under, hdimI]
  exact ⟨hnt, hdim, inferInstance, inferInstance⟩

/-- Negative non-tautology witness: the henselization of the non-reduced finite ring `ZMod 4` along
`(2)` is nontrivial and Cohen–Macaulay, yet not a regular ring. -/
theorem not_isRegularRing_algebra_span_two_zmod_four :
    Nontrivial (algebra (Ideal.span {(2 : ZMod 4)})) ∧
      TauCeti.Ring.IsCohenMacaulay (algebra (Ideal.span {(2 : ZMod 4)})) ∧
      ¬ IsRegularRing (algebra (Ideal.span {(2 : ZMod 4)})) := by
  set I : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  have hne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 4) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h1
    revert a ha
    decide
  have hnt : Nontrivial (algebra I) := (nontrivial_iff I).mpr hne
  have hcmZ4 : TauCeti.Ring.IsCohenMacaulay (ZMod 4) :=
    TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
  have hjac : I ≤ (⊥ : Ideal (ZMod 4)).jacobson := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.jacobson_bot, Ring.mem_jacobson_iff]
    intro y
    refine isUnit_iff_exists_inv.mpr ?_
    revert y
    decide
  refine ⟨hnt, inferInstance, ?_⟩
  rw [isRegularRing_algebra_iff_of_le_jacobson hjac]
  intro hreg
  have hred : IsReduced (ZMod 4) := TauCeti.IsRegularRing.isReduced
  have h2 : (2 : ZMod 4) = 0 := hred.eq_zero (2 : ZMod 4) ⟨2, by decide⟩
  exact absurd h2 (by decide)

/-- Sharpness witness outside the Jacobson radical: for the Noetherian product ring `ZMod 2 × ℤ`
and the non-Jacobson ideal `I = Ideal.span {((0 : ZMod 2), (1 : ℤ))}`, the pair henselization
`algebra I` is nontrivial (isomorphic to `ZMod 2`) of Krull dimension `0`, whereas
`ringKrullDim (ZMod 2 × ℤ) = 1`. -/
theorem ringKrullDim_algebra_span_zmod_two_prod_int :
    IsNoetherianRing (ZMod 2 × ℤ) ∧
      Nontrivial (algebra (Ideal.span {((0 : ZMod 2), (1 : ℤ))})) ∧
      ringKrullDim (algebra (Ideal.span {((0 : ZMod 2), (1 : ℤ))})) = 0 ∧
      ringKrullDim (ZMod 2 × ℤ) = 1 := by
  set I : Ideal (ZMod 2 × ℤ) := Ideal.span {((0 : ZMod 2), (1 : ℤ))}
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmem_iff (x : ZMod 2 × ℤ) : x ∈ I ↔ x.1 = 0 := by
    rw [Ideal.mem_span_singleton']
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hx ↦ ⟨(0, x.2), ?_⟩⟩
    · have := congrArg Prod.fst ha
      simpa using this.symm
    · ext
      · simp [hx]
      · simp
  have hIne : I ≠ ⊤ := by
    intro htop
    have : ((1 : ZMod 2), (0 : ℤ)) ∈ I := htop ▸ Submodule.mem_top
    exact one_ne_zero ((hmem_iff _).mp this)
  have hnt : Nontrivial (algebra I) := (nontrivial_iff I).mpr hIne
  let B0 : Neighbourhood.{0, 0} I :=
    ⟨CommAlgCat.of (ZMod 2 × ℤ) (ZMod 2 × ℤ), isNeighbourhood_self I⟩
  have hunit_mk : IsUnit (Ideal.Quotient.mk (I.map (algebraMap (ZMod 2 × ℤ) B0.obj))
      (algebraMap (ZMod 2 × ℤ) B0.obj ((1 : ZMod 2), (0 : ℤ)))) := by
    have hsub : (1 : B0.obj) - algebraMap (ZMod 2 × ℤ) B0.obj ((1 : ZMod 2), (0 : ℤ)) ∈
        I.map (algebraMap (ZMod 2 × ℤ) B0.obj) := by
      rw [← map_one (algebraMap (ZMod 2 × ℤ) B0.obj), ← map_sub]
      exact Ideal.mem_map_of_mem _ ((hmem_iff _).mpr rfl)
    have heq : Ideal.Quotient.mk (I.map (algebraMap (ZMod 2 × ℤ) B0.obj))
        (algebraMap (ZMod 2 × ℤ) B0.obj ((1 : ZMod 2), (0 : ℤ))) = 1 := by
      symm
      rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
      exact hsub
    rw [heq]
    exact isUnit_one
  have hunit : IsUnit (algebraMap (ZMod 2 × ℤ) (algebra I) ((1 : ZMod 2), (0 : ℤ))) := by
    have hu := isUnit_stage_of_isUnit_quotient I B0 hunit_mk
    rwa [(stage I B0).commutes] at hu
  have hext : extended I = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker]
    intro x hx
    rw [RingHom.mem_ker]
    have hx1 : x.1 = 0 := (hmem_iff x).mp hx
    have hmul : ((1 : ZMod 2), (0 : ℤ)) * x = 0 := by
      ext <;> simp [hx1]
    have hmap := congrArg (algebraMap (ZMod 2 × ℤ) (algebra I)) hmul
    rw [map_mul, map_zero] at hmap
    exact hunit.mul_right_eq_zero.mp hmap
  let f : ZMod 2 × ℤ →+* ZMod 2 := RingHom.fst (ZMod 2) ℤ
  have hf_surj : Function.Surjective f := Prod.fst_surjective
  have hf_ker : RingHom.ker f = I := by
    ext x
    exact (hmem_iff x).symm
  let eqZ2 : ((ZMod 2 × ℤ) ⧸ I) ≃+* ZMod 2 :=
    (Ideal.quotEquivOfEq hf_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hf_surj)
  let eqAlg : algebra I ≃+* ZMod 2 :=
    (RingEquiv.quotientBot (algebra I)).symm.trans <|
      (Ideal.quotEquivOfEq hext.symm).trans <|
        (RingEquiv.ofBijective _ (quotient_bijective I)).symm.trans eqZ2
  have hdimH : ringKrullDim (algebra I) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv eqAlg]
    exact ringKrullDim_eq_zero_of_field (ZMod 2)
  have hge : (1 : WithBot ℕ∞) ≤ ringKrullDim (ZMod 2 × ℤ) := by
    have hZ : ringKrullDim ℤ = 1 := IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField
    rw [← hZ]
    exact ringKrullDim_le_of_surjective (RingHom.snd (ZMod 2) ℤ) Prod.snd_surjective
  have hle1 : Ring.KrullDimLE 1 (ZMod 2 × ℤ) := by
    refine Ring.KrullDimLE.mk₁ fun P hP ↦ ?_
    obtain ⟨s, hs⟩ := (PrimeSpectrum.primeSpectrumProd (ZMod 2) ℤ).symm.surjective ⟨P, hP⟩
    have hPs : P = ((PrimeSpectrum.primeSpectrumProd (ZMod 2) ℤ).symm s).asIdeal :=
      congrArg PrimeSpectrum.asIdeal hs.symm
    rcases s with p | q
    · right
      rw [PrimeSpectrum.primeSpectrumProd_symm_inl_asIdeal] at hPs
      have hpmax : p.asIdeal.IsMaximal := Ideal.isMaximal_of_isPrime p.asIdeal
      rw [hPs, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      let g : ZMod 2 × ℤ →+* ZMod 2 ⧸ p.asIdeal :=
        (Ideal.Quotient.mk p.asIdeal).comp (RingHom.fst (ZMod 2) ℤ)
      have hg_surj : Function.Surjective g :=
        Ideal.Quotient.mk_surjective.comp Prod.fst_surjective
      have hg_ker : RingHom.ker g = p.asIdeal.prod (⊤ : Ideal ℤ) := by
        ext x
        rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_prod]
        exact ⟨fun hx ↦ ⟨hx, trivial⟩, fun hx ↦ hx.1⟩
      let eg : ((ZMod 2 × ℤ) ⧸ p.asIdeal.prod (⊤ : Ideal ℤ)) ≃+* ZMod 2 ⧸ p.asIdeal :=
        (Ideal.quotEquivOfEq hg_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hg_surj)
      exact eg.toMulEquiv.isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient p.asIdeal).mp hpmax)
    · rw [PrimeSpectrum.primeSpectrumProd_symm_inr_asIdeal] at hPs
      by_cases hq0 : q.asIdeal = ⊥
      · left
        rw [hPs, hq0] at hP ⊢
        rw [minimalPrimes_eq_minimals]
        refine ⟨hP, fun Q hQ hQP ↦ ?_⟩
        obtain ⟨t, ht⟩ := (PrimeSpectrum.primeSpectrumProd (ZMod 2) ℤ).symm.surjective ⟨Q, hQ⟩
        have hQt : Q = ((PrimeSpectrum.primeSpectrumProd (ZMod 2) ℤ).symm t).asIdeal :=
          congrArg PrimeSpectrum.asIdeal ht.symm
        rcases t with p' | q'
        · exfalso
          rw [PrimeSpectrum.primeSpectrumProd_symm_inl_asIdeal] at hQt
          have h01Q : ((0 : ZMod 2), (1 : ℤ)) ∈ Q := by
            rw [hQt]
            exact ⟨p'.asIdeal.zero_mem, trivial⟩
          have h01P : ((0 : ZMod 2), (1 : ℤ)) ∈ (⊤ : Ideal (ZMod 2)).prod (⊥ : Ideal ℤ) :=
            hQP h01Q
          exact one_ne_zero h01P.2
        · rw [PrimeSpectrum.primeSpectrumProd_symm_inr_asIdeal] at hQt
          rw [hQt]
          exact Ideal.prod_mono le_rfl bot_le
      · right
        have hqmax : q.asIdeal.IsMaximal := q.isPrime.isMaximal_of_ne_bot hq0
        rw [hPs, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
        let g : ZMod 2 × ℤ →+* ℤ ⧸ q.asIdeal :=
          (Ideal.Quotient.mk q.asIdeal).comp (RingHom.snd (ZMod 2) ℤ)
        have hg_surj : Function.Surjective g :=
          Ideal.Quotient.mk_surjective.comp Prod.snd_surjective
        have hg_ker : RingHom.ker g = (⊤ : Ideal (ZMod 2)).prod q.asIdeal := by
          ext x
          rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_prod]
          exact ⟨fun hx ↦ ⟨trivial, hx⟩, fun hx ↦ hx.2⟩
        let eg : ((ZMod 2 × ℤ) ⧸ (⊤ : Ideal (ZMod 2)).prod q.asIdeal) ≃+* ℤ ⧸ q.asIdeal :=
          (Ideal.quotEquivOfEq hg_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hg_surj)
        exact eg.toMulEquiv.isField
          ((Ideal.Quotient.maximal_ideal_iff_isField_quotient q.asIdeal).mp hqmax)
  have hle : ringKrullDim (ZMod 2 × ℤ) ≤ 1 := by
    simpa using Ring.krullDimLE_iff.mp hle1
  exact ⟨inferInstance, hnt, hdimH, le_antisymm hle hge⟩

/-- Outside the Jacobson radical, the inequality `ringKrullDim (algebra I) ≤ ringKrullDim R` can be
strict even when `R` is Noetherian and `algebra I` is nontrivial. -/
theorem exists_nontrivial_ringKrullDim_algebra_lt :
    ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (I : Ideal R),
      Nontrivial (algebra I) ∧ ringKrullDim (algebra I) < ringKrullDim R := by
  obtain ⟨hnoeth, hnt, hdim0, hdim1⟩ := ringKrullDim_algebra_span_zmod_two_prod_int
  refine ⟨ZMod 2 × ℤ, inferInstance, hnoeth, Ideal.span {((0 : ZMod 2), (1 : ℤ))}, hnt, ?_⟩
  rw [hdim0, hdim1]
  exact zero_lt_one

end Witnesses

end TauCeti.Henselization
