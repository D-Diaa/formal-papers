module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Localization.Defs

import PaperLib.Algebra.QuadraticAlgebra.Structure
import Mathlib.Algebra.QuadraticAlgebra.BaseChange
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Int.Basic
import TauCeti.Algebra.QuadraticAlgebra.Ideal
import TauCeti.Algebra.QuadraticAlgebra.Split

/-!
# Ideal Theory, Localization Compatibility, and Dedekind–Kummer Splitting

Ideal theory of `QuadraticAlgebra R a b` over commutative rings and fields, building on
`PaperLib.Algebra.QuadraticAlgebra.Structure` and `TauCeti.Algebra.QuadraticAlgebra`:

1. **Quotients, contraction, localization, and conjugate ideals**: `quotientMapIdealEquiv`
   identifies `QuadraticAlgebra R a b ⧸ I.map (algebraMap R _)` with
   `QuadraticAlgebra (R ⧸ I) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b)`;
   `comap_map_algebraMap_eq` recovers `I` under contraction; `isLocalization_mapRingHom`
   establishes base-change localization stability; `starIdeal` defines the involutive conjugate
   ideal, fixing extended ideals, preserving primality, maximality, and contraction to `R`, and
   relating membership to norms and traces.
2. **Ideal classification over a field**: complete ideal lattice classification in the split,
   double-root (ramified), and inert cases, together with the local-ring structure and nilradical
   identities of dual-number quadratic algebras.
3. **Dedekind–Kummer splitting**: inert, prime, radical, split, and ramified ideal factorization
   over any maximal ideal `P : Ideal R`, with concrete witnesses in `ℤ[i]`, `ℤ[2i]`, and `ℚ`.

## Main declarations

- `QuadraticAlgebra.quotientMapIdealEquiv`, `QuadraticAlgebra.comap_map_algebraMap_eq`,
  `QuadraticAlgebra.isLocalization_mapRingHom`, `QuadraticAlgebra.starIdeal`: quotient isomorphism
  by extended ideals, contraction, localization compatibility, and conjugate ideal involution.
- `QuadraticAlgebra.ideal_eq_of_roots`, `QuadraticAlgebra.ideal_eq_of_double_root`,
  `QuadraticAlgebra.ideal_eq_bot_or_top_of_forall_sq_ne`,
  `QuadraticAlgebra.isLocalRing_of_algEquiv_dualNumber`,
  `QuadraticAlgebra.nilradical_eq_span_symm_eps`,
  `QuadraticAlgebra.isMaximal_nilradical_of_algEquiv_dualNumber`,
  `QuadraticAlgebra.maximalIdeal_eq_nilradical_of_algEquiv_dualNumber`,
  `QuadraticAlgebra.nilradical_sq_eq_bot_of_algEquiv_dualNumber`: ideal classification over a field
  and local-ring dual-number structure.
- `QuadraticAlgebra.isMaximal_map_iff_forall_sq_ne`,
  `QuadraticAlgebra.isPrime_map_iff_forall_sq_ne`,
  `QuadraticAlgebra.isRadical_map_of_not_mem_discr`,
  `QuadraticAlgebra.exists_split_maximal_ideals_of_roots`,
  `QuadraticAlgebra.exists_unique_ramified_maximal_ideal_of_double_root`: Dedekind–Kummer
  splitting over maximal ideals and concrete witnesses in `ℤ[i]` and `ℤ[2i]`.
-/

@[expose] public section

namespace QuadraticAlgebra

/-! ### 1. Quotient by extended ideals and conjugate ideals -/

section QuotientAndStar

variable {R : Type*} [CommRing R]

/-- The canonical `R`-algebra isomorphism identifying
`QuadraticAlgebra R a b ⧸ I.map (algebraMap R _)` with
`QuadraticAlgebra (R ⧸ I) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b)`. -/
def quotientMapIdealEquiv (I : Ideal R) (a b : R) :
    (QuadraticAlgebra R a b ⧸ I.map (algebraMap R (QuadraticAlgebra R a b))) ≃ₐ[R]
      QuadraticAlgebra (R ⧸ I) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) :=
  let J := I.map (algebraMap R (QuadraticAlgebra R a b))
  let toHom : (QuadraticAlgebra R a b ⧸ J) →+*
      QuadraticAlgebra (R ⧸ I) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) :=
    Ideal.Quotient.lift J (mapRingHom (Ideal.Quotient.mk I) a b) fun z hz ↦ by
      rw [← RingHom.mem_ker, ker_mapRingHom, Ideal.mk_ker]; exact hz
  let baseLift : (R ⧸ I) →+* (QuadraticAlgebra R a b ⧸ J) :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp (algebraMap R (QuadraticAlgebra R a b)))
      fun r hr ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hr
  { toHom with
    invFun := fun z ↦ baseLift z.re + baseLift z.im * Ideal.Quotient.mk J ω
    left_inv := fun q ↦ Quotient.inductionOn' q fun z ↦ by
      change baseLift (Ideal.Quotient.mk I z.re) +
        baseLift (Ideal.Quotient.mk I z.im) * Ideal.Quotient.mk J ω = Ideal.Quotient.mk J z
      simp only [baseLift, Ideal.Quotient.lift_mk, RingHom.comp_apply, ← map_mul, ← map_add]
      congr 1; ext <;> simp
    right_inv := fun ⟨x, y⟩ ↦ Quotient.inductionOn₂' x y fun r s ↦ by
      change toHom (baseLift (Ideal.Quotient.mk I r) +
          baseLift (Ideal.Quotient.mk I s) * Ideal.Quotient.mk J ω) =
        ⟨Ideal.Quotient.mk I r, Ideal.Quotient.mk I s⟩
      simp only [baseLift, toHom, Ideal.Quotient.lift_mk, RingHom.comp_apply,
        ← map_mul (Ideal.Quotient.mk J), ← map_add (Ideal.Quotient.mk J)]
      ext <;> simp
    commutes' := fun r ↦ by
      change toHom (Ideal.Quotient.mk J (algebraMap R (QuadraticAlgebra R a b) r)) =
        algebraMap R (QuadraticAlgebra (R ⧸ I) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b)) r
      simp only [toHom, Ideal.Quotient.lift_mk]
      ext <;> simp [IsScalarTower.algebraMap_apply R (R ⧸ I)] }

/-- Explicit coordinate formula for `QuadraticAlgebra.quotientMapIdealEquiv` on cosets. -/
theorem quotientMapIdealEquiv_def (I : Ideal R) (a b : R) (z : QuadraticAlgebra R a b) :
    quotientMapIdealEquiv I a b
        (Ideal.Quotient.mk (I.map (algebraMap R (QuadraticAlgebra R a b))) z) =
      ⟨Ideal.Quotient.mk I z.re, Ideal.Quotient.mk I z.im⟩ :=
  rfl

/-- `quotientMapIdealEquiv` acts on cosets as `mapRingHom (Ideal.Quotient.mk I)`. -/
@[simp, grind =]
theorem quotientMapIdealEquiv_mk (I : Ideal R) (a b : R) (z : QuadraticAlgebra R a b) :
    quotientMapIdealEquiv I a b
        (Ideal.Quotient.mk (I.map (algebraMap R (QuadraticAlgebra R a b))) z) =
      mapRingHom (Ideal.Quotient.mk I) a b z :=
  rfl

/-- `QuadraticAlgebra.quotientMapIdealEquiv` sends the coset of `ω` to `ω`. -/
theorem quotientMapIdealEquiv_omega (I : Ideal R) (a b : R) :
    quotientMapIdealEquiv I a b
        (Ideal.Quotient.mk (I.map (algebraMap R (QuadraticAlgebra R a b))) ω) =
      ω := by
  simp

/-- Inverse of `QuadraticAlgebra.quotientMapIdealEquiv` on elements with lifted coordinates. -/
@[simp, grind =]
theorem quotientMapIdealEquiv_symm_mk_coords (I : Ideal R) (a b x y : R) :
    (quotientMapIdealEquiv I a b).symm ⟨Ideal.Quotient.mk I x, Ideal.Quotient.mk I y⟩ =
      Ideal.Quotient.mk (I.map (algebraMap R (QuadraticAlgebra R a b))) ⟨x, y⟩ := by
  apply (quotientMapIdealEquiv I a b).injective
  rw [AlgEquiv.apply_symm_apply, quotientMapIdealEquiv_def]

/-- The conjugate ideal of `J : Ideal (QuadraticAlgebra R a b)`, defined as the image of `J`
under `starAlgEquiv`. -/
def starIdeal {a b : R} (J : Ideal (QuadraticAlgebra R a b)) :
    Ideal (QuadraticAlgebra R a b) :=
  J.map starAlgEquiv.toRingHom

/-- Definitional formula for `QuadraticAlgebra.starIdeal`. -/
theorem starIdeal_def {a b : R} (J : Ideal (QuadraticAlgebra R a b)) :
    starIdeal J = J.map starAlgEquiv.toRingHom :=
  rfl

/-- `QuadraticAlgebra.starIdeal J` coincides with the preimage of `J` under `starAlgEquiv`. -/
theorem starIdeal_eq_comap {a b : R} (J : Ideal (QuadraticAlgebra R a b)) :
    starIdeal J = J.comap starAlgEquiv.toRingHom := by
  refine le_antisymm ?_ fun z hz ↦ ?_
  · rw [starIdeal_def, Ideal.map_le_iff_le_comap]
    intro z hz; change star (star z) ∈ J; simpa only [star_star] using hz
  · rw [starIdeal_def]
    have hmem := Ideal.mem_map_of_mem starAlgEquiv.toRingHom (show star z ∈ J from hz)
    change star (star z) ∈ _ at hmem; simpa only [star_star] using hmem

/-- An element lies in `starIdeal J` iff its conjugate lies in `J`. -/
@[simp, grind =]
theorem mem_starIdeal_iff {a b : R} {J : Ideal (QuadraticAlgebra R a b)}
    {z : QuadraticAlgebra R a b} :
    z ∈ starIdeal J ↔ star z ∈ J := by
  rw [starIdeal_eq_comap]; rfl

/-- Applying `starIdeal` twice recovers the original ideal. -/
@[simp]
theorem starIdeal_starIdeal {a b : R} (J : Ideal (QuadraticAlgebra R a b)) :
    starIdeal (starIdeal J) = J := by
  ext z; simp

/-- The conjugate ideal of a generated ideal is generated by the conjugate generators. -/
theorem starIdeal_span {a b : R} (s : Set (QuadraticAlgebra R a b)) :
    starIdeal (Ideal.span s) = Ideal.span (star '' s) := by
  rw [starIdeal_def, Ideal.map_span]; rfl

/-- Every ideal extended from the coefficient ring `R` is invariant under `starIdeal`. -/
theorem starIdeal_map_algebraMap (I : Ideal R) (a b : R) :
    starIdeal (I.map (algebraMap R (QuadraticAlgebra R a b))) =
      I.map (algebraMap R (QuadraticAlgebra R a b)) := by
  rw [starIdeal_def, Ideal.map_map]
  congr 1
  exact RingHom.ext fun r ↦ by
    change star (algebraMap R (QuadraticAlgebra R a b) r) = algebraMap R _ r
    ext <;> simp

/-- Contracting a conjugate ideal to `R` yields the same ideal as contracting the original
ideal. -/
theorem starIdeal_comap_algebraMap {a b : R} (J : Ideal (QuadraticAlgebra R a b)) :
    (starIdeal J).comap (algebraMap R (QuadraticAlgebra R a b)) =
      J.comap (algebraMap R (QuadraticAlgebra R a b)) := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_comap, mem_starIdeal_iff,
    show star (algebraMap R (QuadraticAlgebra R a b) x) = algebraMap R _ x by ext <;> simp]

/-- Pulling back an ideal along `mapRingHom f a b` commutes with `starIdeal`. -/
theorem starIdeal_comap_mapRingHom {S : Type*} [CommRing S] (f : R →+* S) (a b : R)
    (K : Ideal (QuadraticAlgebra S (f a) (f b))) :
    starIdeal (K.comap (mapRingHom f a b)) = (starIdeal K).comap (mapRingHom f a b) := by
  ext z; simp

/-- An ideal of `QuadraticAlgebra R a b` is maximal iff its conjugate ideal is maximal. -/
theorem starIdeal_isMaximal_iff {a b : R} {J : Ideal (QuadraticAlgebra R a b)} :
    (starIdeal J).IsMaximal ↔ J.IsMaximal := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [← starIdeal_starIdeal J, starIdeal_eq_comap]
    exact Ideal.comap_isMaximal_of_surjective starAlgEquiv.toRingHom starAlgEquiv.surjective
  · rw [starIdeal_eq_comap]
    exact Ideal.comap_isMaximal_of_surjective starAlgEquiv.toRingHom starAlgEquiv.surjective

/-- An ideal of `QuadraticAlgebra R a b` is prime iff its conjugate ideal is prime. -/
theorem starIdeal_isPrime_iff {a b : R} {J : Ideal (QuadraticAlgebra R a b)} :
    (starIdeal J).IsPrime ↔ J.IsPrime := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [← starIdeal_starIdeal J, starIdeal_eq_comap]
    exact Ideal.comap_isPrime starAlgEquiv.toRingHom (starIdeal J)
  · rw [starIdeal_eq_comap]
    exact Ideal.comap_isPrime starAlgEquiv.toRingHom J

/-- If `z ∈ J`, then `algebraMap R _ (norm z)` lies in `J`. -/
theorem algebraMap_norm_mem_of_mem {a b : R} {J : Ideal (QuadraticAlgebra R a b)}
    {z : QuadraticAlgebra R a b} (hz : z ∈ J) :
    algebraMap R (QuadraticAlgebra R a b) (norm z) ∈ J := by
  rw [algebraMap_norm_eq_mul_star]; exact J.mul_mem_right (star z) hz

/-- If `z` lies in `J ⊓ starIdeal J`, then `algebraMap R _ (trace z)` lies in `J`. -/
theorem algebraMap_trace_mem_of_mem_inf_starIdeal {a b : R} {J : Ideal (QuadraticAlgebra R a b)}
    {z : QuadraticAlgebra R a b} (hz : z ∈ J ⊓ starIdeal J) :
    algebraMap R (QuadraticAlgebra R a b) (trace z) ∈ J := by
  rw [algebraMap_trace_eq_add_star]; exact J.add_mem hz.1 (mem_starIdeal_iff.mp hz.2)

/-- Pulling back `Ideal.span {ω - r̄}` along `mapRingHom (Ideal.Quotient.mk I) a b` yields
`I.map algebraMap ⊔ Ideal.span {ω - r}`. -/
theorem comap_mapRingHom_span_omega_sub (I : Ideal R) (a b r : R) :
    (Ideal.span {(ω - algebraMap (R ⧸ I)
          (QuadraticAlgebra (R ⧸ I) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b))
          (Ideal.Quotient.mk I r))}).comap (mapRingHom (Ideal.Quotient.mk I) a b) =
      I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} := by
  set π := mapRingHom (Ideal.Quotient.mk I) a b
  have hπ_gen : π (ω - algebraMap R (QuadraticAlgebra R a b) r) =
      ω - algebraMap (R ⧸ I)
        (QuadraticAlgebra (R ⧸ I) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b))
        (Ideal.Quotient.mk I r) := by ext <;> simp [π]
  refine le_antisymm (fun z hz ↦ ?_) (sup_le (fun z hz ↦ ?_) ?_)
  · rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hz
    obtain ⟨q, hq⟩ := hz
    obtain ⟨w, rfl⟩ :=
      mapRingHom_surjective (Ideal.Quotient.mk I) a b Ideal.Quotient.mk_surjective q
    have hdiff : z - (ω - algebraMap R (QuadraticAlgebra R a b) r) * w ∈
        I.map (algebraMap R (QuadraticAlgebra R a b)) := by
      rw [← Ideal.mk_ker (I := I), ← ker_mapRingHom (Ideal.Quotient.mk I) a b, RingHom.mem_ker]
      change π (z - (ω - algebraMap R (QuadraticAlgebra R a b) r) * w) = 0
      rw [map_sub, map_mul, hπ_gen, sub_eq_zero]; exact hq
    rw [show z = (z - (ω - algebraMap R (QuadraticAlgebra R a b) r) * w) +
      (ω - algebraMap R (QuadraticAlgebra R a b) r) * w by ring]
    exact Submodule.add_mem_sup hdiff
      (Ideal.mul_mem_right w _ (Ideal.subset_span (Set.mem_singleton _)))
  · rw [Ideal.mem_comap]
    rw [show π z = 0 by rw [← RingHom.mem_ker, ker_mapRingHom, Ideal.mk_ker]; exact hz]
    exact Ideal.zero_mem _
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hπ_gen]
    exact Ideal.subset_span (Set.mem_singleton _)

end QuotientAndStar

section ContractionAndLocalization

/-- For every ideal `I` of a commutative semiring `R`, contracting the extended ideal
`I.map (algebraMap R (QuadraticAlgebra R a b))` along `algebraMap` recovers `I`. -/
theorem comap_map_algebraMap_eq {R : Type*} [CommSemiring R] (I : Ideal R) (a b : R) :
    (I.map (algebraMap R (QuadraticAlgebra R a b))).comap
      (algebraMap R (QuadraticAlgebra R a b)) = I := by
  ext r
  rw [Ideal.mem_comap, mem_map_algebraMap_iff]
  simp [I.zero_mem]

attribute [local instance] QuadraticAlgebra.algebra

/-- Base change of `QuadraticAlgebra R a b` to a localization `R_S` of `R` at `S : Submonoid R`
realizes `QuadraticAlgebra R_S (algebraMap R R_S a) (algebraMap R R_S b)` as the localization of
`QuadraticAlgebra R a b` at `Submonoid.map (algebraMap R _) S`. -/
theorem isLocalization_mapRingHom {R : Type*} [CommSemiring R] (S : Submonoid R)
    {R_S : Type*} [CommSemiring R_S] [Algebra R R_S] [IsLocalization S R_S] (a b : R) :
    IsLocalization (Submonoid.map (algebraMap R (QuadraticAlgebra R a b)) S)
      (QuadraticAlgebra R_S (algebraMap R R_S a) (algebraMap R R_S b)) := by
  change IsLocalization (Algebra.algebraMapSubmonoid (QuadraticAlgebra R a b) S) _
  rw [Algebra.isLocalization_iff_isPushout S R_S, Algebra.IsPushout.comm]
  exact QuadraticAlgebra.isPushout R_S a b

end ContractionAndLocalization

/-! ### 2. Ideal classification over a field -/

section RootIdeals

variable {R : Type*} [CommRing R] {a b : R}

/-- For a root `r` of `r ^ 2 = a + b * r`, membership in `Ideal.span {ω - algebraMap R _ r}` is
characterized by `z.re + r * z.im = 0`. -/
theorem mem_span_omega_sub_iff_of_sq_eq {r : R} (hr : r ^ 2 = a + b * r)
    {z : QuadraticAlgebra R a b} :
    z ∈ Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} ↔ z.re + r * z.im = 0 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hz ↦ ⟨algebraMap R (QuadraticAlgebra R a b) z.im, ?_⟩⟩
  · have hre := congrArg re hw; have him := congrArg im hw
    simp only [re_mul, im_mul, re_sub, im_sub, re_omega, im_omega, algebraMap_re, algebraMap_im,
      zero_sub, sub_zero, one_mul, mul_one] at hre him
    linear_combination hre + r * him - w.im * hr
  · ext
    · simp only [re_mul, re_sub, re_omega, algebraMap_re, im_sub, im_omega, algebraMap_im,
        zero_sub, sub_zero, mul_zero, add_zero]
      linear_combination hz
    · simp

/-- Conjugating `Ideal.span {ω - r}` when `b = r + s` yields `Ideal.span {ω - s}`. -/
theorem starIdeal_span_omega_sub_of_roots (r s : R) (hb : b = r + s) :
    starIdeal (Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r}) =
      Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) s} := by
  rw [starIdeal_span, Set.image_singleton, show star (ω - algebraMap R (QuadraticAlgebra R a b) r) =
    -(ω - algebraMap R (QuadraticAlgebra R a b) s) by ext <;> simp [hb], Ideal.span_singleton_neg]

/-- When `a = -(r * s)` and `b = r + s`, the product of `Ideal.span {ω - r}` and
`Ideal.span {ω - s}` is `⊥`. -/
theorem mul_span_omega_sub_of_roots (r s : R) (ha : a = -(r * s)) (hb : b = r + s) :
    Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} *
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) s} =
      ⊥ := by
  rw [Ideal.span_singleton_mul_span_singleton]
  have hprod : (ω - algebraMap R (QuadraticAlgebra R a b) r) *
      (ω - algebraMap R (QuadraticAlgebra R a b) s) = 0 := by
    ext
    · simp [ha]
    · simp [hb]; ring
  rw [hprod, Ideal.span_singleton_zero]

/-- When `a = -r ^ 2` and `b = 2 * r`, the square of `Ideal.span {ω - r}` is `⊥`. -/
theorem span_omega_sub_sq_eq_bot_of_double_root (r : R) (ha : a = -r ^ 2) (hb : b = 2 * r) :
    (Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r}) ^ 2 = ⊥ := by
  rw [sq]
  exact mul_span_omega_sub_of_roots r r (by simpa [sq] using ha) (by simpa [two_mul] using hb)

/-- When `b = 2 * r`, `Ideal.span {ω - r}` is invariant under `starIdeal`. -/
theorem starIdeal_span_omega_sub_of_double_root (r : R) (hb : b = 2 * r) :
    starIdeal (Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r}) =
      Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} :=
  starIdeal_span_omega_sub_of_roots r r (by simpa [two_mul] using hb)

/-- Over a nontrivial commutative ring `R`, the ideal `Ideal.span {ω - algebraMap R _ r}` is
nonzero. -/
theorem span_omega_sub_ne_bot [Nontrivial R] (r : R) :
    Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} ≠ ⊥ := by
  intro hbot
  have h0 : ω - algebraMap R (QuadraticAlgebra R a b) r = 0 := by
    rw [← Ideal.mem_bot, ← hbot]; exact Ideal.subset_span (Set.mem_singleton _)
  exact one_ne_zero (α := R) (by simpa using congrArg im h0)

/-- Over a nontrivial commutative ring `R`, when `a = -r ^ 2` and `b = 2 * r`, the zero ideal of
`QuadraticAlgebra R a b` is not prime. -/
theorem not_isPrime_bot_of_double_root [Nontrivial R] {r : R} (ha : a = -r ^ 2) (hb : b = 2 * r) :
    ¬ (⊥ : Ideal (QuadraticAlgebra R a b)).IsPrime := by
  intro hprime
  have hsq : Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} ^ 2 ≤ ⊥ :=
    (span_omega_sub_sq_eq_bot_of_double_root r ha hb).le
  rw [sq] at hsq
  exact span_omega_sub_ne_bot r (le_bot_iff.mp ((hprime.mul_le.mp hsq).elim id id))

end RootIdeals

/-- Over a reduced ring `R`, when `a = -r ^ 2` and `b = 2 * r`, the nilradical of
`QuadraticAlgebra R a b` is `Ideal.span {ω - algebraMap R _ r}`. -/
theorem nilradical_eq_span_omega_sub_of_double_root {R : Type*} [CommRing R] [IsReduced R]
    {a b : R} (r : R) (ha : a = -r ^ 2) (hb : b = 2 * r) :
    nilradical (QuadraticAlgebra R a b) =
      Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} := by
  ext z
  rw [mem_nilradical, isNilpotent_iff_of_double_root r ha hb,
    mem_span_omega_sub_iff_of_sq_eq (by rw [ha, hb]; ring)]

section FieldIdeals

variable {K : Type*} [Field K] {a b : K}

private theorem isMaximal_span_omega_sub_of_sq_eq {r : K} (hr : r ^ 2 = a + b * r) :
    (Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) r}).IsMaximal := by
  let φ : QuadraticAlgebra K a b →ₐ[K] K :=
    lift ⟨r, by simpa [sq, Algebra.algebraMap_eq_smul_one] using hr⟩
  have hker : RingHom.ker φ.toRingHom =
      Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) r} := by
    ext z
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      mem_span_omega_sub_iff_of_sq_eq hr]
    change z.re • (1 : K) + z.im • r = 0 ↔ z.re + r * z.im = 0; simp [mul_comm]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective φ.toRingHom fun c ↦
    ⟨algebraMap K (QuadraticAlgebra K a b) c, by simp [φ]⟩

/-- Over a field `K`, when `a = -(r * s)` and `b = r + s`, `Ideal.span {ω - r}` is maximal. -/
theorem isMaximal_span_omega_sub_of_roots (r s : K) (ha : a = -(r * s)) (hb : b = r + s) :
    (Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) r}).IsMaximal :=
  isMaximal_span_omega_sub_of_sq_eq (by rw [ha, hb]; ring)

/-- Over a field `K`, when `r ≠ s`, `a = -(r * s)`, and `b = r + s`, the two root ideals
`Ideal.span {ω - r}` and `Ideal.span {ω - s}` are distinct. -/
theorem span_omega_sub_ne_of_roots (r s : K) (hrs : r ≠ s) (ha : a = -(r * s)) (hb : b = r + s) :
    Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) r} ≠
      Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) s} := by
  intro heq
  have hmem : ω - algebraMap K (QuadraticAlgebra K a b) r ∈
      Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) s} := by
    rw [← heq]; exact Ideal.subset_span (Set.mem_singleton _)
  rw [mem_span_omega_sub_iff_of_sq_eq (by rw [ha, hb]; ring)] at hmem
  simp only [re_sub, re_omega, algebraMap_re, im_sub, im_omega, algebraMap_im, zero_sub, sub_zero,
    mul_one] at hmem
  exact hrs (by linear_combination -hmem)

/-- Over a field `K`, when `r ≠ s`, the ideals `Ideal.span {ω - r}` and `Ideal.span {ω - s}`
are comaximal (`IsCoprime`). -/
theorem isCoprime_span_omega_sub_of_roots (r s : K) (hrs : r ≠ s) :
    IsCoprime (Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) r})
      (Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) s}) := by
  rw [Ideal.isCoprime_iff_exists]
  refine ⟨algebraMap K (QuadraticAlgebra K a b) (-(r - s)⁻¹) *
      (ω - algebraMap K (QuadraticAlgebra K a b) r),
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)),
    algebraMap K (QuadraticAlgebra K a b) (r - s)⁻¹ *
      (ω - algebraMap K (QuadraticAlgebra K a b) s),
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)), ?_⟩
  have hne : r - s ≠ 0 := sub_ne_zero.mpr hrs
  ext
  · simp; field_simp [hne]; ring
  · simp

/-- Over a field `K`, when `r ≠ s`, `a = -(r * s)`, and `b = r + s`, the intersection of
`Ideal.span {ω - r}` and `Ideal.span {ω - s}` is `⊥`. -/
theorem inf_span_omega_sub_of_roots (r s : K) (hrs : r ≠ s) (ha : a = -(r * s)) (hb : b = r + s) :
    Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) r} ⊓
        Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) s} =
      ⊥ := by
  rw [← Ideal.mul_eq_inf_of_isCoprime (isCoprime_span_omega_sub_of_roots r s hrs)]
  exact mul_span_omega_sub_of_roots r s ha hb

/-- **Split ideal classification over a field.** When `r ≠ s`, `a = -(r * s)`, and `b = r + s`,
every ideal of `QuadraticAlgebra K a b` is `⊥`, `Ideal.span {ω - r}`, `Ideal.span {ω - s}`, or
`⊤`. -/
theorem ideal_eq_of_roots (r s : K) (hrs : r ≠ s) (ha : a = -(r * s)) (hb : b = r + s)
    (J : Ideal (QuadraticAlgebra K a b)) :
    J = ⊥ ∨
      J = Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) r} ∨
      J = Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) s} ∨
      J = ⊤ := by
  let e := algEquivProdOfRoots r s (sub_ne_zero.mpr hrs).isUnit ha hb
  let J' : Ideal (K × K) := J.map e.toRingHom
  have hmemJ : ∀ z : QuadraticAlgebra K a b, z ∈ J ↔ e z ∈ J' := fun z ↦ by
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w, hw, hwe⟩ ↦ e.injective hwe ▸ hw⟩
  have hfst : ∀ p ∈ J', p.1 ≠ 0 → ((1 : K), (0 : K)) ∈ J' := fun p hp hp1 ↦ by
    rw [show ((1 : K), (0 : K)) = (p.1⁻¹, 0) * p by ext <;> simp [inv_mul_cancel₀ hp1]]
    exact J'.mul_mem_left _ hp
  have hsnd : ∀ p ∈ J', p.2 ≠ 0 → ((0 : K), (1 : K)) ∈ J' := fun p hp hp2 ↦ by
    rw [show ((0 : K), (1 : K)) = (0, p.2⁻¹) * p by ext <;> simp [inv_mul_cancel₀ hp2]]
    exact J'.mul_mem_left _ hp
  by_cases h1 : ((1 : K), (0 : K)) ∈ J' <;> by_cases h2 : ((0 : K), (1 : K)) ∈ J'
  · right; right; right
    rw [Ideal.eq_top_iff_one, hmemJ, map_one,
      show (1 : K × K) = ((1 : K), (0 : K)) + ((0 : K), (1 : K)) by ext <;> simp]
    exact J'.add_mem h1 h2
  · right; right; left; ext z
    rw [hmemJ, mem_span_omega_sub_iff_of_sq_eq (by rw [ha, hb]; ring)]
    refine ⟨fun hz ↦ by_contra fun hne ↦ h2 (hsnd (e z) hz (by simpa [e] using hne)), fun hz ↦ ?_⟩
    rw [show e z = (z.re + r * z.im, 0) * ((1 : K), (0 : K)) by ext <;> simp [e, hz]]
    exact J'.mul_mem_left _ h1
  · right; left; ext z
    rw [hmemJ, mem_span_omega_sub_iff_of_sq_eq (by rw [ha, hb]; ring)]
    refine ⟨fun hz ↦ by_contra fun hne ↦ h1 (hfst (e z) hz (by simpa [e] using hne)), fun hz ↦ ?_⟩
    rw [show e z = (0, z.re + s * z.im) * ((0 : K), (1 : K)) by ext <;> simp [e, hz]]
    exact J'.mul_mem_left _ h2
  · left; ext z; rw [hmemJ, Ideal.mem_bot]
    refine ⟨fun hz ↦ e.injective (by
      rw [map_zero]
      exact Prod.ext (by_contra fun hne ↦ h1 (hfst (e z) hz hne))
        (by_contra fun hne ↦ h2 (hsnd (e z) hz hne))),
      fun hz ↦ by rw [hz, map_zero]; exact J'.zero_mem⟩

/-- Over a field `K`, when `a = -r ^ 2` and `b = 2 * r`, `Ideal.span {ω - r}` is maximal. -/
theorem isMaximal_span_omega_sub_of_double_root (r : K) (ha : a = -r ^ 2) (hb : b = 2 * r) :
    (Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) r}).IsMaximal :=
  isMaximal_span_omega_sub_of_sq_eq (by rw [ha, hb]; ring)

/-- **Ramified ideal classification over a field.** When `a = -r ^ 2` and `b = 2 * r`, every ideal
of `QuadraticAlgebra K a b` is `⊥`, `Ideal.span {ω - r}`, or `⊤`. -/
theorem ideal_eq_of_double_root (r : K) (ha : a = -r ^ 2) (hb : b = 2 * r)
    (J : Ideal (QuadraticAlgebra K a b)) :
    J = ⊥ ∨ J = Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) r} ∨ J = ⊤ := by
  set M : Ideal (QuadraticAlgebra K a b) :=
    Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) r}
  have hr : r ^ 2 = a + b * r := by rw [ha, hb]; ring
  by_cases hJ : J ≤ M
  · by_cases hbot : J = ⊥
    · exact Or.inl hbot
    · right; left; refine le_antisymm hJ ?_
      obtain ⟨z, hzJ, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hzM : z.re + r * z.im = 0 := (mem_span_omega_sub_iff_of_sq_eq hr).mp (hJ hzJ)
      have him : z.im ≠ 0 := fun him0 ↦ hz0 (by ext <;> [simpa [him0] using hzM; exact him0])
      have hgen : ω - algebraMap K (QuadraticAlgebra K a b) r =
          algebraMap K (QuadraticAlgebra K a b) z.im⁻¹ * z := by
        ext
        · have hre : z.re = -(r * z.im) := eq_neg_of_add_eq_zero_left hzM
          simp [hre, mul_comm r z.im, inv_mul_cancel_left₀ him]
        · simp [inv_mul_cancel₀ him]
      rw [Ideal.span_singleton_le_iff_mem, hgen]; exact J.mul_mem_left _ hzJ
  · right; right; rw [IsConcreteLE.not_le_iff_exists] at hJ
    obtain ⟨z, hzJ, hzM⟩ := hJ
    have hne : z.re + r * z.im ≠ 0 := mt (mem_span_omega_sub_iff_of_sq_eq hr).mpr hzM
    have hunit : IsUnit z := by
      rw [isUnit_iff_norm_isUnit, norm_eq_sq_of_double_root r ha hb z]
      exact (pow_ne_zero 2 hne).isUnit
    exact Ideal.eq_top_of_isUnit_mem J hzJ hunit

/-- Over a field `K`, when `a = -r ^ 2` and `b = 2 * r`, an ideal of `QuadraticAlgebra K a b` is
prime iff it equals `Ideal.span {ω - algebraMap K _ r}`. -/
theorem isPrime_iff_eq_span_omega_sub_of_double_root {r : K} (ha : a = -r ^ 2) (hb : b = 2 * r)
    (J : Ideal (QuadraticAlgebra K a b)) :
    J.IsPrime ↔ J = Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) r} := by
  refine ⟨fun hJ ↦ ?_, fun hJ ↦ hJ ▸ (isMaximal_span_omega_sub_of_double_root r ha hb).isPrime⟩
  rcases ideal_eq_of_double_root r ha hb J with rfl | h | rfl
  · exact False.elim (not_isPrime_bot_of_double_root ha hb hJ)
  · exact h
  · exact False.elim (hJ.ne_top rfl)

/-- Over a field `K`, when `a = -r ^ 2` and `b = 2 * r`, an ideal of `QuadraticAlgebra K a b` is
maximal iff it equals `Ideal.span {ω - algebraMap K _ r}`. -/
theorem isMaximal_iff_eq_span_omega_sub_of_double_root {r : K} (ha : a = -r ^ 2) (hb : b = 2 * r)
    (J : Ideal (QuadraticAlgebra K a b)) :
    J.IsMaximal ↔ J = Ideal.span {ω - algebraMap K (QuadraticAlgebra K a b) r} :=
  ⟨fun hJ ↦ (isPrime_iff_eq_span_omega_sub_of_double_root ha hb J).mp hJ.isPrime,
    fun hJ ↦ hJ ▸ isMaximal_span_omega_sub_of_double_root r ha hb⟩

/-- **Inert ideal classification over a field.** When `X^2 - b X - a` has no root in `K`, every
ideal of `QuadraticAlgebra K a b` is `⊥` or `⊤`. -/
theorem ideal_eq_bot_or_top_of_forall_sq_ne (h : ∀ r : K, r ^ 2 ≠ a + b * r)
    (J : Ideal (QuadraticAlgebra K a b)) : J = ⊥ ∨ J = ⊤ := by
  have : Fact (∀ r : K, r ^ 2 ≠ a + b * r) := ⟨h⟩
  exact Ideal.eq_bot_or_top J

/-- Over a field `K`, a quadratic algebra isomorphic to `DualNumber K` is a local ring. -/
theorem isLocalRing_of_algEquiv_dualNumber (e : QuadraticAlgebra K a b ≃ₐ[K] DualNumber K) :
    IsLocalRing (QuadraticAlgebra K a b) :=
  e.symm.toRingEquiv.isLocalRing

/-- Over a field `K`, if `e : QuadraticAlgebra K a b ≃ₐ[K] DualNumber K`, then the nilradical of
`QuadraticAlgebra K a b` is the principal ideal `Ideal.span {e.symm DualNumber.eps}`. -/
theorem nilradical_eq_span_symm_eps (e : QuadraticAlgebra K a b ≃ₐ[K] DualNumber K) :
    nilradical (QuadraticAlgebra K a b) = Ideal.span {e.symm (DualNumber.eps : DualNumber K)} := by
  ext z
  rw [mem_nilradical, Ideal.mem_span_singleton,
    ← IsNilpotent.map_iff e.injective, DualNumber.isNilpotent_iff_eps_dvd,
    ← map_dvd_iff e.toRingEquiv, AlgEquiv.coe_toRingEquiv, AlgEquiv.apply_symm_apply]

/-- Over a field `K`, if `e : QuadraticAlgebra K a b ≃ₐ[K] DualNumber K`, then
`nilradical (QuadraticAlgebra K a b)` is a maximal ideal. -/
theorem isMaximal_nilradical_of_algEquiv_dualNumber
    (e : QuadraticAlgebra K a b ≃ₐ[K] DualNumber K) :
    (nilradical (QuadraticAlgebra K a b)).IsMaximal := by
  obtain ⟨r, ha, hb⟩ := nonempty_algEquiv_dualNumber_iff_exists_double_root.mp ⟨e⟩
  rw [nilradical_eq_span_omega_sub_of_double_root r ha hb]
  exact isMaximal_span_omega_sub_of_double_root r ha hb

/-- Over a field `K`, if `e : QuadraticAlgebra K a b ≃ₐ[K] DualNumber K`, then the maximal ideal
of the local ring `QuadraticAlgebra K a b` coincides with its nilradical. -/
theorem maximalIdeal_eq_nilradical_of_algEquiv_dualNumber
    (e : QuadraticAlgebra K a b ≃ₐ[K] DualNumber K) :
    have := isLocalRing_of_algEquiv_dualNumber e
    IsLocalRing.maximalIdeal (QuadraticAlgebra K a b) = nilradical (QuadraticAlgebra K a b) :=
  have := isLocalRing_of_algEquiv_dualNumber e
  (IsLocalRing.eq_maximalIdeal (isMaximal_nilradical_of_algEquiv_dualNumber e)).symm

/-- Over a field `K`, if `e : QuadraticAlgebra K a b ≃ₐ[K] DualNumber K`, then the nilradical of
`QuadraticAlgebra K a b` has square zero. -/
theorem nilradical_sq_eq_bot_of_algEquiv_dualNumber
    (e : QuadraticAlgebra K a b ≃ₐ[K] DualNumber K) :
    nilradical (QuadraticAlgebra K a b) ^ 2 = ⊥ := by
  rw [nilradical_eq_span_symm_eps e, Ideal.span_singleton_pow, sq, ← map_mul,
    DualNumber.eps_mul_eps, map_zero, Ideal.span_singleton_eq_bot]

end FieldIdeals

/-! ### 3. Dedekind–Kummer splitting over maximal ideals -/

section DedekindKummer

variable {R : Type*} [CommRing R]

/-- **Inert Dedekind–Kummer criterion.** For a maximal ideal `P` of `R`, `P.map (algebraMap R _)`
is maximal in `QuadraticAlgebra R a b` iff `X^2 - b̄ X - ā` has no root in `R ⧸ P`. -/
theorem isMaximal_map_iff_forall_sq_ne (P : Ideal R) [P.IsMaximal] (a b : R) :
    (P.map (algebraMap R (QuadraticAlgebra R a b))).IsMaximal ↔
      ∀ r : R ⧸ P, r ^ 2 ≠ Ideal.Quotient.mk P a + Ideal.Quotient.mk P b * r := by
  let := Ideal.Quotient.field P
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient, ← isField_iff_forall_sq_ne]
  exact (quotientMapIdealEquiv P a b).toMulEquiv.isField_congr

/-- For a maximal ideal `P` of `R`, `P.map (algebraMap R _)` is prime in `QuadraticAlgebra R a b`
iff `X^2 - b̄ X - ā` has no root in `R ⧸ P` (equivalently, iff it is maximal). -/
theorem isPrime_map_iff_forall_sq_ne (P : Ideal R) [P.IsMaximal] (a b : R) :
    (P.map (algebraMap R (QuadraticAlgebra R a b))).IsPrime ↔
      ∀ r : R ⧸ P, r ^ 2 ≠ Ideal.Quotient.mk P a + Ideal.Quotient.mk P b * r := by
  let := Ideal.Quotient.field P
  rw [← isMaximal_map_iff_forall_sq_ne P a b]
  refine ⟨fun h ↦ ?_, fun h ↦ h.isPrime⟩
  let : (P.map (algebraMap R (QuadraticAlgebra R a b))).IsPrime := h
  let := Ideal.Quotient.isDomain (P.map (algebraMap R (QuadraticAlgebra R a b)))
  have hdom : IsDomain (QuadraticAlgebra (R ⧸ P) (Ideal.Quotient.mk P a)
      (Ideal.Quotient.mk P b)) :=
    (quotientMapIdealEquiv P a b).symm.toMulEquiv.isDomain _
  rw [isMaximal_map_iff_forall_sq_ne P a b]
  exact isField_iff_forall_sq_ne.mp (isDomain_iff_isField.mp hdom)

/-- For a maximal ideal `P` of `R`, if `discr a b ∉ P`, then the extended ideal
`P.map (algebraMap R (QuadraticAlgebra R a b))` is radical. -/
theorem isRadical_map_of_not_mem_discr (P : Ideal R) [P.IsMaximal] {a b : R}
    (hd : discr a b ∉ P) :
    (P.map (algebraMap R (QuadraticAlgebra R a b))).IsRadical := by
  let := Ideal.Quotient.field P
  rw [Ideal.isRadical_iff_quotient_reduced]
  have hred : IsReduced (QuadraticAlgebra (R ⧸ P) (Ideal.Quotient.mk P a)
      (Ideal.Quotient.mk P b)) := by
    refine isReduced_of_isRegular_discr (IsRegular.of_ne_zero ?_)
    change discr (algebraMap R (R ⧸ P) a) (algebraMap R (R ⧸ P) b) ≠ 0
    rw [discr_algebraMap]
    exact fun h0 ↦ hd (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  exact isReduced_of_injective (quotientMapIdealEquiv P a b)
    (quotientMapIdealEquiv P a b).injective

private theorem comap_mapRingHom_algebraMap_eq (P : Ideal R) [hP : P.IsMaximal] {a b : R}
    {K : Ideal (QuadraticAlgebra (R ⧸ P) (Ideal.Quotient.mk P a) (Ideal.Quotient.mk P b))}
    (hK : K ≠ ⊤) :
    (K.comap (mapRingHom (Ideal.Quotient.mk P) a b)).comap
        (algebraMap R (QuadraticAlgebra R a b)) =
      P := by
  refine (hP.eq_of_le ?_ fun x hx ↦ ?_).symm
  · intro htop; apply hK; rw [Ideal.eq_top_iff_one]
    have h1 : (1 : R) ∈ (K.comap (mapRingHom (Ideal.Quotient.mk P) a b)).comap
        (algebraMap R (QuadraticAlgebra R a b)) := htop ▸ Submodule.mem_top
    simpa using h1
  · rw [Ideal.mem_comap, Ideal.mem_comap]
    rw [show mapRingHom (Ideal.Quotient.mk P) a b (algebraMap R (QuadraticAlgebra R a b) x) = 0 by
      ext <;> simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]]
    exact K.zero_mem

private theorem isCoprime_comap_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : Function.Surjective f) {I J : Ideal B} (h : IsCoprime I J) :
    IsCoprime (I.comap f) (J.comap f) := by
  rw [Ideal.isCoprime_iff_exists] at h ⊢
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  obtain ⟨u, rfl⟩ := hf x; obtain ⟨v, rfl⟩ := hf y
  have hker : 1 - (u + v) ∈ I.comap f := by
    rw [Ideal.mem_comap, map_sub, map_one, map_add, hxy, sub_self]; exact I.zero_mem
  exact ⟨u + (1 - (u + v)), (I.comap f).add_mem hx hker, v, hy, by ring⟩

/-- **Split Dedekind–Kummer theorem.** Distinct roots `r ≠ s` of `X^2 - b̄ X - ā` in `R ⧸ P`
produce distinct, comaximal, conjugate maximal ideals `M₁, M₂` over `P` with
`P.map algebraMap = M₁ ⊓ M₂ = M₁ * M₂`, exhausting all prime ideals over `P`. -/
theorem exists_split_maximal_ideals_of_roots (P : Ideal R) [P.IsMaximal] {a b : R}
    (r s : R ⧸ P) (hrs : r ≠ s) (ha : Ideal.Quotient.mk P a = -(r * s))
    (hb : Ideal.Quotient.mk P b = r + s) :
    ∃ M₁ M₂ : Ideal (QuadraticAlgebra R a b),
      M₁.IsMaximal ∧ M₂.IsMaximal ∧ M₁ ≠ M₂ ∧ IsCoprime M₁ M₂ ∧
        starIdeal M₁ = M₂ ∧
        M₁.comap (algebraMap R (QuadraticAlgebra R a b)) = P ∧
        M₂.comap (algebraMap R (QuadraticAlgebra R a b)) = P ∧
        P.map (algebraMap R (QuadraticAlgebra R a b)) = M₁ ⊓ M₂ ∧
        P.map (algebraMap R (QuadraticAlgebra R a b)) = M₁ * M₂ ∧
        ∀ Q : Ideal (QuadraticAlgebra R a b), Q.IsPrime →
          P.map (algebraMap R (QuadraticAlgebra R a b)) ≤ Q → Q = M₁ ∨ Q = M₂ := by
  let := Ideal.Quotient.field P
  set π := mapRingHom (Ideal.Quotient.mk P) a b
  have hπ_surj : Function.Surjective π :=
    mapRingHom_surjective (Ideal.Quotient.mk P) a b Ideal.Quotient.mk_surjective
  have hπ_ker : RingHom.ker π = P.map (algebraMap R (QuadraticAlgebra R a b)) := by
    rw [ker_mapRingHom, Ideal.mk_ker]
  set K₁ : Ideal (QuadraticAlgebra (R ⧸ P) (Ideal.Quotient.mk P a) (Ideal.Quotient.mk P b)) :=
    Ideal.span {ω - algebraMap (R ⧸ P) _ r}
  set K₂ : Ideal (QuadraticAlgebra (R ⧸ P) (Ideal.Quotient.mk P a) (Ideal.Quotient.mk P b)) :=
    Ideal.span {ω - algebraMap (R ⧸ P) _ s}
  have hK₁_max : K₁.IsMaximal := isMaximal_span_omega_sub_of_roots r s ha hb
  have hK₂_max : K₂.IsMaximal :=
    isMaximal_span_omega_sub_of_roots s r (by rw [ha, mul_comm]) (by rw [hb, add_comm])
  have hcop : IsCoprime (K₁.comap π) (K₂.comap π) :=
    isCoprime_comap_of_surjective hπ_surj (isCoprime_span_omega_sub_of_roots r s hrs)
  have hinf : P.map (algebraMap R (QuadraticAlgebra R a b)) = K₁.comap π ⊓ K₂.comap π := by
    rw [← Ideal.comap_inf, inf_span_omega_sub_of_roots r s hrs ha hb,
      ← RingHom.ker_eq_comap_bot, hπ_ker]
  refine ⟨K₁.comap π, K₂.comap π,
    Ideal.comap_isMaximal_of_surjective π hπ_surj,
    Ideal.comap_isMaximal_of_surjective π hπ_surj, ?_, hcop,
    by rw [starIdeal_comap_mapRingHom, starIdeal_span_omega_sub_of_roots r s hb],
    comap_mapRingHom_algebraMap_eq P hK₁_max.ne_top,
    comap_mapRingHom_algebraMap_eq P hK₂_max.ne_top,
    hinf, by rw [Ideal.mul_eq_inf_of_isCoprime hcop, hinf], ?_⟩
  · intro heq; apply span_omega_sub_ne_of_roots r s hrs ha hb; change K₁ = K₂
    rw [← Ideal.map_comap_of_surjective π hπ_surj K₁, heq,
      Ideal.map_comap_of_surjective π hπ_surj K₂]
  · intro Q hQ hPQ
    have hkerQ : RingHom.ker π ≤ Q := by rwa [hπ_ker]
    have hQ_eq : (Q.map π).comap π = Q :=
      (Ideal.comap_map_of_surjective π hπ_surj Q).trans (sup_eq_left.mpr hkerQ)
    have hQmap_prime : (Q.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ_surj hkerQ
    rcases ideal_eq_of_roots r s hrs ha hb (Q.map π) with h | h | h | h
    · exfalso
      have hle : K₁ * K₂ ≤ Q.map π := by rw [mul_span_omega_sub_of_roots r s ha hb, h]
      rcases hQmap_prime.mul_le.mp hle with h1 | h2
      · exact span_omega_sub_ne_bot r (le_bot_iff.mp (h ▸ h1))
      · exact span_omega_sub_ne_bot s (le_bot_iff.mp (h ▸ h2))
    · exact Or.inl (by rw [← hQ_eq, h])
    · exact Or.inr (by rw [← hQ_eq, h])
    · exact False.elim (hQmap_prime.ne_top h)

/-- **Ramified Dedekind–Kummer theorem.** A double root `r` of `X^2 - b̄ X - ā` in `R ⧸ P`
produces a unique prime (and maximal) ideal `M` over `P`, with `starIdeal M = M`,
`P.map algebraMap < M`, `M ^ 2 ≤ P.map algebraMap`, and `(P.map algebraMap).radical = M`. -/
theorem exists_unique_ramified_maximal_ideal_of_double_root (P : Ideal R) [P.IsMaximal] {a b : R}
    (r : R ⧸ P) (ha : Ideal.Quotient.mk P a = -r ^ 2) (hb : Ideal.Quotient.mk P b = 2 * r) :
    ∃ M : Ideal (QuadraticAlgebra R a b),
      M.IsMaximal ∧
        M.comap (algebraMap R (QuadraticAlgebra R a b)) = P ∧
        starIdeal M = M ∧
        P.map (algebraMap R (QuadraticAlgebra R a b)) < M ∧
        M ^ 2 ≤ P.map (algebraMap R (QuadraticAlgebra R a b)) ∧
        (P.map (algebraMap R (QuadraticAlgebra R a b))).radical = M ∧
        ∀ Q : Ideal (QuadraticAlgebra R a b), Q.IsPrime →
          P.map (algebraMap R (QuadraticAlgebra R a b)) ≤ Q → Q = M := by
  let := Ideal.Quotient.field P
  set π := mapRingHom (Ideal.Quotient.mk P) a b
  have hπ_surj : Function.Surjective π :=
    mapRingHom_surjective (Ideal.Quotient.mk P) a b Ideal.Quotient.mk_surjective
  have hπ_ker : RingHom.ker π = P.map (algebraMap R (QuadraticAlgebra R a b)) := by
    rw [ker_mapRingHom, Ideal.mk_ker]
  set K : Ideal (QuadraticAlgebra (R ⧸ P) (Ideal.Quotient.mk P a) (Ideal.Quotient.mk P b)) :=
    Ideal.span {ω - algebraMap (R ⧸ P) _ r}
  have hK_max : K.IsMaximal := isMaximal_span_omega_sub_of_double_root r ha hb
  have hK_sq : K ^ 2 = ⊥ := span_omega_sub_sq_eq_bot_of_double_root r ha hb
  have hK_nil : nilradical _ = K := nilradical_eq_span_omega_sub_of_double_root r ha hb
  have hK_ne_bot : K ≠ ⊥ := span_omega_sub_ne_bot r
  refine ⟨K.comap π,
    Ideal.comap_isMaximal_of_surjective π hπ_surj,
    comap_mapRingHom_algebraMap_eq P hK_max.ne_top,
    by rw [starIdeal_comap_mapRingHom, starIdeal_span_omega_sub_of_double_root r hb], ?_, ?_, ?_,
    ?_⟩
  · rw [← hπ_ker, RingHom.ker_eq_comap_bot]
    refine lt_of_le_of_ne (Ideal.comap_mono bot_le) fun heq ↦ hK_ne_bot ?_
    rw [← Ideal.map_comap_of_surjective π hπ_surj K, ← heq,
      Ideal.map_comap_of_surjective π hπ_surj (⊥ : Ideal _)]
  · rw [← hπ_ker, RingHom.ker_eq_comap_bot, ← hK_sq, ← Ideal.map_le_iff_le_comap, Ideal.map_pow,
      Ideal.map_comap_of_surjective π hπ_surj]
  · rw [← hπ_ker, RingHom.ker_eq_comap_bot, ← Ideal.comap_radical]
    exact congrArg (Ideal.comap π) hK_nil
  · intro Q hQ hPQ
    have hkerQ : RingHom.ker π ≤ Q := by rwa [hπ_ker]
    have hQ_eq : (Q.map π).comap π = Q :=
      (Ideal.comap_map_of_surjective π hπ_surj Q).trans (sup_eq_left.mpr hkerQ)
    have hQmap_prime : (Q.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ_surj hkerQ
    rw [← hQ_eq, (isPrime_iff_eq_span_omega_sub_of_double_root ha hb (Q.map π)).mp hQmap_prime]

private theorem isMaximal_sup_span_omega_sub_of_double_root (P : Ideal R) [P.IsMaximal] {a b r : R}
    (ha : Ideal.Quotient.mk P a = -(Ideal.Quotient.mk P r) ^ 2)
    (hb : Ideal.Quotient.mk P b = 2 * Ideal.Quotient.mk P r) :
    (P.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
      Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r}).IsMaximal := by
  let := Ideal.Quotient.field P
  rw [← comap_mapRingHom_span_omega_sub P a b r]
  have : (Ideal.span {(ω - algebraMap (R ⧸ P)
      (QuadraticAlgebra (R ⧸ P) (Ideal.Quotient.mk P a) (Ideal.Quotient.mk P b))
      (Ideal.Quotient.mk P r))}).IsMaximal :=
    isMaximal_span_omega_sub_of_double_root (Ideal.Quotient.mk P r) ha hb
  exact Ideal.comap_isMaximal_of_surjective _
    (mapRingHom_surjective (Ideal.Quotient.mk P) a b Ideal.Quotient.mk_surjective)

end DedekindKummer

/-! ### 5. Concrete nontrivial witnesses in `ℤ[i]`, `ℤ[2i]`, and `ℚ` -/

section Witnesses

private theorem isMaximal_span_int_of_natPrime {p : ℕ} (hp : p.Prime) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible

/-- Concrete inert witness in `ℤ[i] = QuadraticAlgebra ℤ (-1) 0`: `(3)` is maximal. -/
theorem gaussianInt_span_three_isMaximal_witness :
    ((Ideal.span ({(3 : ℤ)} : Set ℤ)).map
      (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 0))).IsMaximal := by
  have : (Ideal.span ({(3 : ℤ)} : Set ℤ)).IsMaximal :=
    isMaximal_span_int_of_natPrime (p := 3) (by decide)
  rw [isMaximal_map_iff_forall_sq_ne]
  intro r hr
  obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [map_zero, zero_mul, add_zero, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hr
  obtain ⟨k, hk⟩ := hr
  set q := n / 3; set t := n % 3
  have hmod : 3 * (3 * q ^ 2 + 2 * q * t - k) + (t ^ 2 + 1) = 0 := by
    rw [show n = 3 * q + t from (Int.mul_ediv_add_emod n 3).symm] at hk; linear_combination hk
  have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht with h | h | h <;> (rw [h] at hmod; omega)

/-- Concrete split witness in `ℤ[i] = QuadraticAlgebra ℤ (-1) 0`: `(5)` splits into distinct,
comaximal, conjugate maximal ideals `M₁, M₂` over `(5)` with `(5) = M₁ ⊓ M₂ = M₁ * M₂`. -/
theorem gaussianInt_span_five_split_witness :
    let P : Ideal ℤ := Ideal.span {(5 : ℤ)}
    ∃ M₁ M₂ : Ideal (QuadraticAlgebra ℤ (-1) 0),
      M₁.IsMaximal ∧ M₂.IsMaximal ∧ M₁ ≠ M₂ ∧ IsCoprime M₁ M₂ ∧
        starIdeal M₁ = M₂ ∧
        M₁.comap (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 0)) = P ∧
        M₂.comap (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 0)) = P ∧
        P.map (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 0)) = M₁ ⊓ M₂ ∧
        P.map (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 0)) = M₁ * M₂ := by
  intro P
  have : P.IsMaximal := isMaximal_span_int_of_natPrime (p := 5) (by decide)
  have hrs : Ideal.Quotient.mk P (2 : ℤ) ≠ Ideal.Quotient.mk P (-2 : ℤ) := fun h ↦ by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h; obtain ⟨k, hk⟩ := h; omega
  have ha : Ideal.Quotient.mk P (-1 : ℤ) =
      -(Ideal.Quotient.mk P (2 : ℤ) * Ideal.Quotient.mk P (-2 : ℤ)) := by
    rw [← map_mul, ← map_neg, Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact ⟨-1, by norm_num⟩
  have hb : Ideal.Quotient.mk P (0 : ℤ) =
      Ideal.Quotient.mk P (2 : ℤ) + Ideal.Quotient.mk P (-2 : ℤ) := by rw [← map_add]; norm_num
  obtain ⟨M₁, M₂, h1, h2, hne, hcop, hstar, hc1, hc2, hinf, hmul, _⟩ :=
    exists_split_maximal_ideals_of_roots P (a := -1) (b := 0)
      (Ideal.Quotient.mk P 2) (Ideal.Quotient.mk P (-2)) hrs ha hb
  exact ⟨M₁, M₂, h1, h2, hne, hcop, hstar, hc1, hc2, hinf, hmul⟩

/-- Concrete ramified witness in `ℤ[i] = QuadraticAlgebra ℤ (-1) 0`: `(2)` ramifies with unique
maximal ideal `M` satisfying `M ^ 2 = (2)`. -/
theorem gaussianInt_span_two_ramified_witness :
    let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
    ∃ M : Ideal (QuadraticAlgebra ℤ (-1) 0),
      M.IsMaximal ∧
        M.comap (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 0)) = P ∧
        starIdeal M = M ∧
        P.map (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 0)) < M ∧
        M ^ 2 = P.map (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 0)) ∧
        (P.map (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 0))).radical = M := by
  intro P
  have : P.IsMaximal := isMaximal_span_int_of_natPrime (p := 2) (by decide)
  have ha : Ideal.Quotient.mk P (-1 : ℤ) = -(Ideal.Quotient.mk P (1 : ℤ)) ^ 2 := by
    rw [← map_pow, ← map_neg]; norm_num
  have hb : Ideal.Quotient.mk P (0 : ℤ) = 2 * Ideal.Quotient.mk P (1 : ℤ) := by
    rw [map_zero, map_one, mul_one, eq_comm, ← map_ofNat (Ideal.Quotient.mk P) 2,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨M, hmax, hcomap, hstar, hlt, hsq_le, hrad, huniq⟩ :=
    exists_unique_ramified_maximal_ideal_of_double_root P (a := -1) (b := 0)
      (Ideal.Quotient.mk P 1) ha hb
  refine ⟨M, hmax, hcomap, hstar, hlt, le_antisymm hsq_le ?_, hrad⟩
  have hM_eq : M = P.map (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 0)) ⊔
      Ideal.span {ω - algebraMap ℤ (QuadraticAlgebra ℤ (-1) 0) 1} :=
    (huniq _ (isMaximal_sup_span_omega_sub_of_double_root P ha hb).isPrime le_sup_left).symm
  have hM_mem : ω - (1 : QuadraticAlgebra ℤ (-1) 0) ∈ M := by
    rw [hM_eq]; exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
  rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  have h2 : algebraMap ℤ (QuadraticAlgebra ℤ (-1) 0) 2 = ω * (ω - 1) ^ 2 := by ext <;> simp [sq]
  rw [h2]; exact (M ^ 2).mul_mem_left ω (Ideal.pow_mem_pow hM_mem 2)

/-- Concrete non-maximal order witness in `ℤ[2i] = QuadraticAlgebra ℤ (-4) 0`: `(2)` ramifies with
unique maximal ideal `M` satisfying strict inclusion `M ^ 2 < (2)`. -/
theorem quadraticOrder_two_i_span_two_strict_ramified_witness :
    let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
    ∃ M : Ideal (QuadraticAlgebra ℤ (-4) 0),
      M.IsMaximal ∧
        M.comap (algebraMap ℤ (QuadraticAlgebra ℤ (-4) 0)) = P ∧
        starIdeal M = M ∧
        P.map (algebraMap ℤ (QuadraticAlgebra ℤ (-4) 0)) < M ∧
        M ^ 2 < P.map (algebraMap ℤ (QuadraticAlgebra ℤ (-4) 0)) ∧
        (P.map (algebraMap ℤ (QuadraticAlgebra ℤ (-4) 0))).radical = M := by
  intro P
  have : P.IsMaximal := isMaximal_span_int_of_natPrime (p := 2) (by decide)
  have ha : Ideal.Quotient.mk P (-4 : ℤ) = -(Ideal.Quotient.mk P (0 : ℤ)) ^ 2 := by
    rw [map_zero, sq, mul_zero, neg_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨-2, by norm_num⟩
  have hb : Ideal.Quotient.mk P (0 : ℤ) = 2 * Ideal.Quotient.mk P (0 : ℤ) := by simp
  obtain ⟨M, hmax, hcomap, hstar, hlt, hsq_le, hrad, huniq⟩ :=
    exists_unique_ramified_maximal_ideal_of_double_root P (a := -4) (b := 0)
      (Ideal.Quotient.mk P 0) ha hb
  refine ⟨M, hmax, hcomap, hstar, hlt, lt_of_le_of_ne hsq_le fun heq ↦ ?_, hrad⟩
  have hM_eq : M = P.map (algebraMap ℤ (QuadraticAlgebra ℤ (-4) 0)) ⊔
      Ideal.span {ω - algebraMap ℤ (QuadraticAlgebra ℤ (-4) 0) 0} :=
    (huniq _ (isMaximal_sup_span_omega_sub_of_double_root P ha hb).isPrime le_sup_left).symm
  have hM_le : M ≤ Ideal.span ({algebraMap ℤ (QuadraticAlgebra ℤ (-4) 0) 2, ω} :
      Set (QuadraticAlgebra ℤ (-4) 0)) := by
    rw [hM_eq]
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      exact Ideal.subset_span (by simp)
    · rw [map_zero, sub_zero, Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span (by simp)
  have h2_div : ∀ z ∈ M, (2 : ℤ) ∣ z.re := fun z hz ↦ by
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp (hM_le hz)
    have hre := congrArg re huv
    simp only [re_add, re_mul, algebraMap_re, algebraMap_im, re_omega, im_omega, mul_zero,
      add_zero, mul_one] at hre
    rw [← hre]; exact ⟨u.re - 2 * v.im, by ring⟩
  have h4_sq : ∀ z ∈ M ^ 2, (4 : ℤ) ∣ z.re := fun z hz ↦ by
    rw [sq] at hz
    refine Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_) (fun _ _ hx hy ↦ dvd_add hx hy)
    obtain ⟨kx, hkx⟩ := h2_div x hx; obtain ⟨ky, hky⟩ := h2_div y hy
    refine ⟨kx * ky - x.im * y.im, ?_⟩; simp only [re_mul, hkx, hky]; ring
  have h4_2 : (4 : ℤ) ∣ 2 := by
    simpa using h4_sq (algebraMap ℤ (QuadraticAlgebra ℤ (-4) 0) 2)
      (heq ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _)))
  omega

/-- Concrete reducedness and domain witnesses over `ℚ`: `QuadraticAlgebra ℚ (-1) 0` is a field,
`QuadraticAlgebra ℚ 1 0` is reduced but not a domain, and `QuadraticAlgebra ℚ 0 0` is not
reduced. -/
theorem rational_reduced_and_domain_witnesses :
    IsField (QuadraticAlgebra ℚ (-1) 0) ∧
      IsReduced (QuadraticAlgebra ℚ 1 0) ∧
      ¬ IsDomain (QuadraticAlgebra ℚ 1 0) ∧
      ¬ IsReduced (QuadraticAlgebra ℚ 0 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isField_iff_forall_sq_ne]; intro r hr; have hsq : 0 ≤ r ^ 2 := sq_nonneg r; linarith
  · rw [isReduced_iff_discr_ne_zero, discr_def]; norm_num
  · rw [isDomain_iff_isField, isField_iff_forall_sq_ne]; push Not; exact ⟨1, by norm_num⟩
  · rw [isReduced_iff_discr_ne_zero, discr_def]; norm_num

end Witnesses

end QuadraticAlgebra
