module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Data.ZMod.QuotientRing

import TauCeti.Algebra.Colimit.Ring

/-!
# Quotients, Stage Descent, and Permanence of Ring Properties Under Directed Colimits

This module develops quotient commutation, finite-family stage equalization, sharp stage-descent
characterizations, permanence of ring-theoretic and ideal-theoretic properties, and multivariate
polynomial lifting for universal and directed colimits of commutative rings (`Ring.DirectLimit`),
building directly on `TauCeti.Algebra.Colimit.Ring` and `TauCeti.Algebra.Colimit.CommonStage`.

1. **Simultaneous stage equalization (`PaperLib.DirectLimit.exists_forall_eq_of_finset`)**: in any
   directed system `(A, t)` over a preorder `ι` equipped with compatible maps `φ i : A i → L` whose
   pointwise kernel pairs become equal at later stages, any finite family `S : Finset (A i × A i)`
   equalized by `φ i` is simultaneously equalized at a single stage `k ≥ i`.
2. **Colimits commute with ring quotients (`PaperLib.Ring.DirectLimit.quotientRingEquiv`)**: for an
   arbitrary preorder `ι` (requiring neither nonemptiness, directedness, nor `DirectedSystem`) and
   any compatible family of ideals `I i ⊆ G i`, explicit `Ideal.Quotient.lift` and
   `Ring.DirectLimit.lift` homomorphisms assemble into a canonical ring isomorphism
   `(Ring.DirectLimit G f ⧸ ⨆ i, (I i).map (of G f i)) ≃+* Ring.DirectLimit (fun i ↦ G i ⧸ I i) _`,
   and `Ideal.quotientMap` preserves `DirectedSystem`.
3. **Sharp stage descent**: over a directed preorder with `[DirectedSystem G (f · · ·)]`, equality
   (`of_eq_of_iff`, `of_eq_of_iff'`), invertibility (`isUnit_of_iff`), vanishing powers and
   nilpotency (`of_pow_eq_zero_iff`, `isNilpotent_of_iff`), and idempotency
   (`isIdempotentElem_of_iff`) of stage elements in `Ring.DirectLimit G f` hold if and only if they
   hold at some stage `j ≥ i`.
4. **Permanence of ring and ideal properties**: over a nonempty directed preorder, we establish
   `nontrivial_iff` and `instNontrivial`, compute `nilradical_eq_iSup_map_of`, characterize and
   preserve reducedness (`isReduced_iff`, `isReduced`, `isReduced_iff_of_injective`), prove that a
   directed colimit of integral domains is an integral domain without assuming injective transition
   maps (`isDomain`), characterize properness (`iSup_map_of_eq_top_iff`), and prove permanence of
   prime and maximal ideals (`isPrime_iSup_map_of`, `isMaximal_iSup_map_of`).
5. **Multivariate polynomial lifting (`PaperLib.Ring.DirectLimit.MvPolynomial.exists_of`)** and
   **active witnesses**: every multivariate polynomial over `Ring.DirectLimit G f` lifts to a
   finite stage; we instantiate the theory on the infinite-variable polynomial colimit
   `varinjlim_n ℤ[X_0, ..., X_{n-1}]` with its prime augmentation ideal (quotient `≃+* ℤ`) and
   contrast with the non-prime, non-radical compatible ideal `4ℤ` (quotient `≃+* ZMod 4`).

## Main declarations

* `PaperLib.DirectLimit.exists_forall_eq_of_finset`: simultaneous stage equalization of a finite
  set of pairs equalized in a cocone.
* `PaperLib.Ring.DirectLimit.instDirectedSystemQuotientMap`: `Ideal.quotientMap` along a
  compatible family of two-sided ideals preserves `DirectedSystem`.
* `PaperLib.Ring.DirectLimit.quotientRingEquiv`: canonical ring equivalence
  `(Ring.DirectLimit G f ⧸ ⨆ i, (I i).map (of G f i)) ≃+* Ring.DirectLimit (fun i ↦ G i ⧸ I i) _`.
* `PaperLib.Ring.DirectLimit.of_eq_of_iff`, `PaperLib.Ring.DirectLimit.of_eq_of_iff'`,
  `PaperLib.Ring.DirectLimit.exists_forall_f_eq_of_finset`: stage-descent characterizations for
  equality of elements and finite families of pairs in `Ring.DirectLimit`.
* `PaperLib.Ring.DirectLimit.isUnit_of_iff`, `PaperLib.Ring.DirectLimit.of_pow_eq_zero_iff`,
  `PaperLib.Ring.DirectLimit.isNilpotent_of_iff`,
  `PaperLib.Ring.DirectLimit.isIdempotentElem_of_iff`: sharp stage-descent equivalences for units,
  powers, nilpotents, and idempotents.
* `PaperLib.Ring.DirectLimit.nontrivial_iff`, `PaperLib.Ring.DirectLimit.instNontrivial`,
  `PaperLib.Ring.DirectLimit.nilradical_eq_iSup_map_of`, `PaperLib.Ring.DirectLimit.isReduced_iff`,
  `PaperLib.Ring.DirectLimit.isReduced`, `PaperLib.Ring.DirectLimit.isDomain`: permanence of
  nontriviality, nilradicals, reducedness, and integral domains.
* `PaperLib.Ring.DirectLimit.iSup_map_of_eq_top_iff`,
  `PaperLib.Ring.DirectLimit.isPrime_iSup_map_of`,
  `PaperLib.Ring.DirectLimit.isMaximal_iSup_map_of`: properness, primality, and maximality of
  colimit ideals.
* `PaperLib.Ring.DirectLimit.MvPolynomial.exists_of`: lifting multivariate polynomials over a
  directed colimit of commutative rings to a finite stage.
* `PaperLib.Ring.DirectLimit.mvPolynomialFinAugmentationQuotientEquiv`,
  `PaperLib.Ring.DirectLimit.constIntSpanFourQuotientEquiv`: active domain/prime witness on
  `MvPolynomial (Fin n) ℤ` and non-prime/non-radical witness on `Ideal.span {(4 : ℤ)}`.

## References

* David Eisenbud, *Commutative Algebra*, Graduate Texts in Mathematics, Springer, 1995,
  DOI `10.1007/978-1-4612-5350-1`.
* Serge Lang, *Algebra*, Graduate Texts in Mathematics, Springer, 2002,
  DOI `10.1007/978-1-4613-0041-0`.
* Francis Borceux, *Handbook of Categorical Algebra*, Cambridge University Press, 1994,
  DOI `10.1017/cbo9780511525858`.
-/

public section

namespace PaperLib

namespace DirectLimit

variable {ι : Type*} [Preorder ι] {A : ι → Type*} {t : ∀ i j, i ≤ j → A i → A j}
  [DirectedSystem A (t · · ·)] {L : Type*} {φ : ∀ i, A i → L}

/-- Given compatible maps `φ i : A i → L` on a directed system `(A, t)` over a preorder `ι` such
that equal images in `L` become equal at some later stage, any finite set `S` of pairs in
`A i × A i` equalized by `φ i` is simultaneously equalized at a single stage `k ≥ i`. -/
theorem exists_forall_eq_of_finset
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    {i : ι} (S : Finset (A i × A i)) (hS : ∀ p ∈ S, φ i p.1 = φ i p.2) :
    ∃ k, ∃ hik : i ≤ k, ∀ p ∈ S, t i k hik p.1 = t i k hik p.2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨i, le_rfl, by simp⟩
  | insert p₀ S _ ih =>
    obtain ⟨j, hij, hj⟩ := ih fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hp₀ : φ j (t i j hij p₀.1) = φ j (t i j hij p₀.2) := by
      rw [hφt, hφt, hS p₀ (Finset.mem_insert_self p₀ S)]
    obtain ⟨k, hjk, hk⟩ := hker j _ _ hp₀
    refine ⟨k, hij.trans hjk, fun p hp ↦ ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · simpa only [DirectedSystem.map_map (f := (t · · ·))] using hk
    · simpa only [DirectedSystem.map_map (f := (t · · ·))] using congrArg (t j k hjk) (hj p hpS)

end DirectLimit

namespace Ring.DirectLimit

open _root_.Ring.DirectLimit

section DirectedSystemQuotient

variable {ι : Type*} [Preorder ι] {G : ι → Type*} [∀ i, Ring (G i)]
  {I : ∀ i, Ideal (G i)} [∀ i, (I i).IsTwoSided]
  {f : ∀ i j, i ≤ j → G i →+* G j} [DirectedSystem G (f · · ·)]

/-- Passing to quotient rings modulo a compatible family of two-sided ideals preserves the
`DirectedSystem` axioms. -/
scoped instance instDirectedSystemQuotientMap
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij)) :
    DirectedSystem (fun i ↦ G i ⧸ I i)
      (fun i j hij x ↦ Ideal.quotientMap (I j) (f i j hij) (hI i j hij) x) where
  map_self := fun ⦃_⦄ x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [DirectedSystem.map_self' f]
  map_map := fun ⦃_ _ _⦄ hij hjk x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [DirectedSystem.map_map' f]

end DirectedSystemQuotient

section QuotientEquiv

variable {ι : Type*} [Preorder ι] {G : ι → Type*} [∀ i, CommRing (G i)]
  {f : ∀ i j, i ≤ j → G i →+* G j} {I : ∀ i, Ideal (G i)}

/-- The colimit homomorphism induced by the stagewise quotient maps `G i →+* G i ⧸ I i` vanishes on
the colimit ideal `⨆ i, (I i).map (of G (f · · ·) i)` over any preorder `ι`. -/
theorem map_quotientMk_eq_zero_of_mem_iSup_map_of
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij)) :
    ∀ a ∈ ⨆ i, (I i).map (of G (f · · ·) i),
      map (fun i ↦ Ideal.Quotient.mk (I i))
        (fun i j hij ↦ (Ideal.quotientMap_comp_mk (hI i j hij)).symm) a = 0 := by
  suffices ⨆ i, (I i).map (of G (f · · ·) i) ≤
      RingHom.ker (map (fun i ↦ Ideal.Quotient.mk (I i))
        fun i j hij ↦ (Ideal.quotientMap_comp_mk (hI i j hij)).symm) from
    fun a ha ↦ RingHom.mem_ker.mp (this ha)
  refine iSup_le fun i ↦ Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
  rw [Ideal.mem_comap, RingHom.mem_ker, map_apply_of, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
    map_zero]

/-- For each stage `i`, the composite `G i →+* DirectLimit G f →+* DirectLimit G f ⧸ ⨆ l, ...`
vanishes on `I i`. -/
theorem quotientMk_of_eq_zero_of_mem (f : ∀ i j, i ≤ j → G i →+* G j)
    (I : ∀ i, Ideal (G i)) (i : ι) :
    ∀ a ∈ I i,
      ((Ideal.Quotient.mk (⨆ l, (I l).map (of G (f · · ·) l))).comp (of G (f · · ·) i)) a = 0 :=
  fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_iSup_of_mem i (Ideal.mem_map_of_mem _ ha))

/-- The stagewise quotient homomorphisms `G i ⧸ I i →+* DirectLimit G f ⧸ ⨆ l, ...` commute with the
induced quotient transition maps `Ideal.quotientMap`. -/
theorem quotientLift_mk_comp_of_quotientMap
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij)) :
    ∀ i j (hij : i ≤ j) (x : G i ⧸ I i),
      Ideal.Quotient.lift (I j)
        ((Ideal.Quotient.mk (⨆ l, (I l).map (of G (f · · ·) l))).comp (of G (f · · ·) j))
        (quotientMk_of_eq_zero_of_mem f I j)
        (Ideal.quotientMap (I j) (f i j hij) (hI i j hij) x) =
      Ideal.Quotient.lift (I i)
        ((Ideal.Quotient.mk (⨆ l, (I l).map (of G (f · · ·) l))).comp (of G (f · · ·) i))
        (quotientMk_of_eq_zero_of_mem f I i) x := by
  intro i j hij x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

/-- Colimits of commutative rings commute with quotients by compatible families of ideals over an
arbitrary preorder `ι`, with no nonemptiness, directedness, or `DirectedSystem` requirement. -/
noncomputable def quotientRingEquiv
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij)) :
    (_root_.Ring.DirectLimit G (f · · ·) ⧸ ⨆ i, (I i).map (of G (f · · ·) i)) ≃+*
      _root_.Ring.DirectLimit (fun i ↦ G i ⧸ I i)
        (fun i j hij x ↦ Ideal.quotientMap (I j) (f i j hij) (hI i j hij) x) :=
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift (⨆ i, (I i).map (of G (f · · ·) i))
      (map (fun i ↦ Ideal.Quotient.mk (I i))
        fun i j hij ↦ (Ideal.quotientMap_comp_mk (hI i j hij)).symm)
      (map_quotientMk_eq_zero_of_mem_iSup_map_of hI))
    (lift (fun i ↦ G i ⧸ I i)
      (fun i j hij x ↦ Ideal.quotientMap (I j) (f i j hij) (hI i j hij) x) _
      (fun i ↦ Ideal.Quotient.lift (I i)
        ((Ideal.Quotient.mk (⨆ l, (I l).map (of G (f · · ·) l))).comp (of G (f · · ·) i))
        (quotientMk_of_eq_zero_of_mem f I i))
      (quotientLift_mk_comp_of_quotientMap hI))
    (hom_ext _ fun i ↦ Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simp)
    (Ideal.Quotient.ringHom_ext <| hom_ext _ fun i ↦ RingHom.ext fun x ↦ by simp)

/-- The forward underlying ring homomorphism of `PaperLib.Ring.DirectLimit.quotientRingEquiv` is
the quotient lift of `Ring.DirectLimit.map` along the stagewise quotient projections. -/
theorem quotientRingEquiv_def
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij)) :
    (quotientRingEquiv hI).toRingHom =
      Ideal.Quotient.lift (⨆ i, (I i).map (of G (f · · ·) i))
        (map (fun i ↦ Ideal.Quotient.mk (I i))
          fun i j hij ↦ (Ideal.quotientMap_comp_mk (hI i j hij)).symm)
        (map_quotientMk_eq_zero_of_mem_iSup_map_of hI) := by
  rfl

/-- The inverse underlying ring homomorphism of `PaperLib.Ring.DirectLimit.quotientRingEquiv` is
the universal colimit lift of the stagewise quotient homomorphisms. -/
theorem quotientRingEquiv_symm_def
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij)) :
    (quotientRingEquiv hI).symm.toRingHom =
      lift (fun i ↦ G i ⧸ I i)
        (fun i j hij x ↦ Ideal.quotientMap (I j) (f i j hij) (hI i j hij) x) _
        (fun i ↦ Ideal.Quotient.lift (I i)
          ((Ideal.Quotient.mk (⨆ l, (I l).map (of G (f · · ·) l))).comp (of G (f · · ·) i))
          (quotientMk_of_eq_zero_of_mem f I i))
        (quotientLift_mk_comp_of_quotientMap hI) := by
  rfl

/-- Evaluating `PaperLib.Ring.DirectLimit.quotientRingEquiv` on a coset `Ideal.Quotient.mk _ z`
applies the induced colimit map of the stagewise quotient projections to `z`. -/
@[grind =]
theorem quotientRingEquiv_mk
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij))
    (z : _root_.Ring.DirectLimit G (f · · ·)) :
    quotientRingEquiv hI (Ideal.Quotient.mk (⨆ i, (I i).map (of G (f · · ·) i)) z) =
      map (fun i ↦ Ideal.Quotient.mk (I i))
        (fun i j hij ↦ (Ideal.quotientMap_comp_mk (hI i j hij)).symm) z := by
  rfl

/-- Evaluating `PaperLib.Ring.DirectLimit.quotientRingEquiv` on the coset of a stage element
`of G _ i x` yields the stage element of the coset `Ideal.Quotient.mk (I i) x`. -/
@[simp, grind =]
theorem quotientRingEquiv_mk_of
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij)) (i : ι) (x : G i) :
    quotientRingEquiv hI
        (Ideal.Quotient.mk (⨆ l, (I l).map (of G (f · · ·) l)) (of G (f · · ·) i x)) =
      of (fun i ↦ G i ⧸ I i)
        (fun i j hij x ↦ Ideal.quotientMap (I j) (f i j hij) (hI i j hij) x) i
        (Ideal.Quotient.mk (I i) x) := by
  rw [quotientRingEquiv_mk, map_apply_of]

/-- Evaluating `(PaperLib.Ring.DirectLimit.quotientRingEquiv hI).symm` on the stage element of a
coset `Ideal.Quotient.mk (I i) x` yields the coset of `of G _ i x` in the colimit quotient. -/
@[simp, grind =]
theorem quotientRingEquiv_symm_of_mk
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij)) (i : ι) (x : G i) :
    (quotientRingEquiv hI).symm
        (of (fun i ↦ G i ⧸ I i)
          (fun i j hij x ↦ Ideal.quotientMap (I j) (f i j hij) (hI i j hij) x) i
          (Ideal.Quotient.mk (I i) x)) =
      Ideal.Quotient.mk (⨆ l, (I l).map (of G (f · · ·) l)) (of G (f · · ·) i x) := by
  apply (quotientRingEquiv hI).injective
  rw [RingEquiv.apply_symm_apply, quotientRingEquiv_mk_of]

/-- Over any preorder `ι`, the kernel of the colimit homomorphism induced by the stagewise quotient
maps `G i →+* G i ⧸ I i` equals `⨆ i, (I i).map (of G (f · · ·) i)`. -/
theorem ker_map_quotientMk_eq_iSup_map_of
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij)) :
    RingHom.ker (map (fun i ↦ Ideal.Quotient.mk (I i))
        fun i j hij ↦ (Ideal.quotientMap_comp_mk (hI i j hij)).symm) =
      ⨆ i, (I i).map (of G (f · · ·) i) := by
  ext z
  rw [RingHom.mem_ker, ← quotientRingEquiv_mk hI,
    map_eq_zero_iff (quotientRingEquiv hI) (quotientRingEquiv hI).injective,
    Ideal.Quotient.eq_zero_iff_mem]

end QuotientEquiv

section StageDescent

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {G : ι → Type*} [∀ i, CommRing (G i)]
  {f : ∀ i j, i ≤ j → G i →+* G j} [DirectedSystem G (f · · ·)]

/-- Two elements at the same stage `i` become equal in `Ring.DirectLimit G f` if and only if they
become equal at some stage `j ≥ i`. -/
theorem of_eq_of_iff {i : ι} {x y : G i} :
    of G (f · · ·) i x = of G (f · · ·) i y ↔ ∃ j, ∃ hij : i ≤ j, f i j hij x = f i j hij y := by
  refine ⟨fun h ↦ ?_, fun ⟨j, hij, hj⟩ ↦ by rw [← of_f hij x, ← of_f hij y, hj]⟩
  have h0 : of G (f · · ·) i (x - y) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨j, hij, hj⟩ := of.zero_exact h0
  exact ⟨j, hij, sub_eq_zero.mp (by rwa [map_sub] at hj)⟩

/-- Two elements at stages `i` and `i'` become equal in `Ring.DirectLimit G f` if and only if there
exists a common upper stage `k` with `i ≤ k`, `i' ≤ k`, and `f i k hik x = f i' k hi'k x'`. -/
theorem of_eq_of_iff' {i i' : ι} {x : G i} {x' : G i'} :
    of G (f · · ·) i x = of G (f · · ·) i' x' ↔
      ∃ k, ∃ (hik : i ≤ k) (hi'k : i' ≤ k), f i k hik x = f i' k hi'k x' := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hik, hi'k, hk⟩ ↦ by rw [← of_f hik x, ← of_f hi'k x', hk]⟩
  obtain ⟨m, him, hi'm⟩ := exists_ge_ge i i'
  rw [← of_f him x, ← of_f hi'm x', of_eq_of_iff] at h
  obtain ⟨k, hmk, hk⟩ := h
  refine ⟨k, him.trans hmk, hi'm.trans hmk, ?_⟩
  simpa only [DirectedSystem.map_map' f] using hk

/-- Any finite family `S` of pairs in `G i × G i` equalized by `Ring.DirectLimit.of G f i` is
simultaneously equalized by `f i k` at a single stage `k ≥ i`. -/
theorem exists_forall_f_eq_of_finset {i : ι} (S : Finset (G i × G i))
    (hS : ∀ p ∈ S, of G (f · · ·) i p.1 = of G (f · · ·) i p.2) :
    ∃ k, ∃ hik : i ≤ k, ∀ p ∈ S, f i k hik p.1 = f i k hik p.2 :=
  PaperLib.DirectLimit.exists_forall_eq_of_finset
    (t := fun i j h ↦ f i j h) (φ := fun i ↦ of G (f · · ·) i)
    (fun _ _ h a ↦ of_f h a) (fun _ _ _ h ↦ of_eq_of_iff.mp h) S hS

/-- The image of `x : G i` in `Ring.DirectLimit G f` is a unit if and only if `f i j hij x` is a
unit in `G j` for some `j ≥ i`. -/
theorem isUnit_of_iff {i : ι} {x : G i} :
    IsUnit (of G (f · · ·) i x) ↔ ∃ j, ∃ hij : i ≤ j, IsUnit (f i j hij x) := by
  refine ⟨fun hx ↦ ?_, fun ⟨j, hij, hj⟩ ↦ of_f hij x ▸ hj.map (of G (f · · ·) j)⟩
  have : Nonempty ι := ⟨i⟩
  obtain ⟨u, hu⟩ := hx.exists_right_inv
  obtain ⟨m, v, rfl⟩ := exists_of u
  obtain ⟨k, hik, hmk⟩ := exists_ge_ge i m
  rw [← of_f hik x, ← of_f hmk v, ← map_mul, ← map_one (of G (f · · ·) k), of_eq_of_iff] at hu
  obtain ⟨j, hkj, hj⟩ := hu
  refine ⟨j, hik.trans hkj, .of_mul_eq_one (f m j (hmk.trans hkj) v) ?_⟩
  simpa [DirectedSystem.map_map' f] using hj

/-- For any `n : ℕ`, `(of G f i x) ^ n = 0` in `Ring.DirectLimit G f` if and only if
`(f i j hij x) ^ n = 0` in `G j` for some `j ≥ i`. -/
theorem of_pow_eq_zero_iff {i : ι} {x : G i} {n : ℕ} :
    of G (f · · ·) i x ^ n = 0 ↔ ∃ j, ∃ hij : i ≤ j, f i j hij x ^ n = 0 := by
  rw [← map_pow, ← map_zero (of G (f · · ·) i), of_eq_of_iff]
  simp_rw [map_pow, map_zero]

/-- The image of `x : G i` in `Ring.DirectLimit G f` is nilpotent if and only if `f i j hij x` is
nilpotent in `G j` for some `j ≥ i`. -/
theorem isNilpotent_of_iff {i : ι} {x : G i} :
    IsNilpotent (of G (f · · ·) i x) ↔ ∃ j, ∃ hij : i ≤ j, IsNilpotent (f i j hij x) := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨j, hij, n, hn⟩ ↦ ⟨n, of_pow_eq_zero_iff.mpr ⟨j, hij, hn⟩⟩⟩
  obtain ⟨j, hij, hj⟩ := of_pow_eq_zero_iff.mp hn
  exact ⟨j, hij, n, hj⟩

/-- The image of `x : G i` in `Ring.DirectLimit G f` is idempotent if and only if `f i j hij x` is
idempotent in `G j` for some `j ≥ i`. -/
theorem isIdempotentElem_of_iff {i : ι} {x : G i} :
    IsIdempotentElem (of G (f · · ·) i x) ↔ ∃ j, ∃ hij : i ≤ j, IsIdempotentElem (f i j hij x) := by
  simp_rw [IsIdempotentElem, ← map_mul, of_eq_of_iff]

end StageDescent

section Permanence

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {G : ι → Type*} [∀ i, CommRing (G i)]
  {f : ∀ i j, i ≤ j → G i →+* G j} [DirectedSystem G (f · · ·)]

/-- Over a nonempty directed preorder, `Ring.DirectLimit G f` is nontrivial if and only if every
stage `G i` is nontrivial. -/
theorem nontrivial_iff :
    Nontrivial (_root_.Ring.DirectLimit G (f · · ·)) ↔ ∀ i, Nontrivial (G i) := by
  refine ⟨fun _ i ↦ ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩, fun hG ↦ ?_⟩
  · exact zero_ne_one (α := _root_.Ring.DirectLimit G (f · · ·))
      (by simpa using congrArg (of G (f · · ·) i) h01)
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    rw [← map_zero (of G (f · · ·) i₀), ← map_one (of G (f · · ·) i₀), of_eq_of_iff] at h01
    obtain ⟨j, hij, hj⟩ := h01
    rw [map_zero, map_one] at hj
    have := hG j
    exact zero_ne_one hj

/-- A directed colimit of nontrivial commutative rings over a nonempty directed preorder is
nontrivial. -/
scoped instance instNontrivial [∀ i, Nontrivial (G i)] :
    Nontrivial (_root_.Ring.DirectLimit G (f · · ·)) :=
  nontrivial_iff.mpr inferInstance

/-- The nilradical of `Ring.DirectLimit G f` equals the colimit ideal generated by the images of
the stagewise nilradicals `nilradical (G i)`. -/
theorem nilradical_eq_iSup_map_of :
    nilradical (_root_.Ring.DirectLimit G (f · · ·)) =
      ⨆ i, (nilradical (G i)).map (of G (f · · ·) i) := by
  have hnil : ∀ i j (hij : i ≤ j),
      nilradical (G i) ≤ (nilradical (G j)).comap (f i j hij) :=
    fun i j hij _ hx ↦ mem_nilradical.mpr ((mem_nilradical.mp hx).map (f i j hij))
  ext z
  rw [mem_nilradical, mem_iSup_map_of_iff hnil]
  induction z using _root_.Ring.DirectLimit.induction_on with
  | ih m y =>
    refine ⟨fun hy ↦ ?_, fun ⟨i, x, hx, hxy⟩ ↦ hxy ▸ (mem_nilradical.mp hx).map (of G (f · · ·) i)⟩
    obtain ⟨j, hmj, hj⟩ := isNilpotent_of_iff.mp hy
    exact ⟨j, f m j hmj y, mem_nilradical.mpr hj, of_f hmj y⟩

/-- Sharp characterization of when `Ring.DirectLimit G f` is reduced: every nilpotent element at
any stage `G i` vanishes at some later stage `j ≥ i`. -/
theorem isReduced_iff :
    IsReduced (_root_.Ring.DirectLimit G (f · · ·)) ↔
      ∀ i (x : G i), IsNilpotent x → ∃ j, ∃ hij : i ≤ j, f i j hij x = 0 := by
  rw [_root_.isReduced_iff]
  refine ⟨fun h i x hx ↦ ?_, fun h z hz ↦ ?_⟩
  · have h0 := h (of G (f · · ·) i x) (hx.map (of G (f · · ·) i))
    rw [← map_zero (of G (f · · ·) i), of_eq_of_iff] at h0
    simpa only [map_zero] using h0
  · obtain ⟨i, y, rfl⟩ := exists_of z
    obtain ⟨j, hij, hj⟩ := isNilpotent_of_iff.mp hz
    obtain ⟨k, hjk, hk⟩ := h j (f i j hij y) hj
    rw [← of_f (hij.trans hjk) y, ← DirectedSystem.map_map' f hij hjk y, hk, map_zero]

/-- A directed colimit of reduced commutative rings over a nonempty directed preorder is reduced. -/
scoped instance isReduced [∀ i, IsReduced (G i)] :
    IsReduced (_root_.Ring.DirectLimit G (f · · ·)) :=
  isReduced_iff.mpr fun i _ hx ↦ ⟨i, le_rfl, by simp [hx.eq_zero]⟩

/-- When all transition homomorphisms `f i j hij` are injective, `Ring.DirectLimit G f` is reduced
if and only if every stage `G i` is reduced. -/
theorem isReduced_iff_of_injective
    (hf : ∀ i j (hij : i ≤ j), Function.Injective (f i j hij)) :
    IsReduced (_root_.Ring.DirectLimit G (f · · ·)) ↔ ∀ i, IsReduced (G i) := by
  rw [isReduced_iff]
  refine ⟨fun h i ↦ ⟨fun x hx ↦ ?_⟩, fun h i x hx ↦ ?_⟩
  · obtain ⟨j, hij, hj⟩ := h i x hx
    exact hf i j hij (by simpa using hj)
  · have := h i
    exact ⟨i, le_rfl, by simp [hx.eq_zero]⟩

/-- A directed colimit of integral domains over a nonempty directed preorder is an integral domain,
without assuming that the transition homomorphisms `f i j hij` are injective. -/
scoped instance isDomain [∀ i,
  IsDomain (G i)] : IsDomain (_root_.Ring.DirectLimit G (f · · ·)) := by
  have : NoZeroDivisors (_root_.Ring.DirectLimit G (f · · ·)) := ⟨fun {z w} hzw ↦ by
    obtain ⟨i₁, x₁, rfl⟩ := exists_of z
    obtain ⟨i₂, x₂, rfl⟩ := exists_of w
    obtain ⟨k, hi₁k, hi₂k⟩ := exists_ge_ge i₁ i₂
    rw [← of_f hi₁k x₁, ← of_f hi₂k x₂, ← map_mul, ← map_zero (of G (f · · ·) k),
      of_eq_of_iff] at hzw
    obtain ⟨j, hkj, hj⟩ := hzw
    rw [map_mul, map_zero, mul_eq_zero] at hj
    rcases hj with hj | hj
    · left
      rw [← of_f (hi₁k.trans hkj) x₁, ← DirectedSystem.map_map' f hi₁k hkj x₁, hj, map_zero]
    · right
      rw [← of_f (hi₂k.trans hkj) x₂, ← DirectedSystem.map_map' f hi₂k hkj x₂, hj, map_zero]⟩
  exact NoZeroDivisors.to_isDomain _

end Permanence

section PrimeMaximal

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {G : ι → Type*} [∀ i, CommRing (G i)]
  {f : ∀ i j, i ≤ j → G i →+* G j} [DirectedSystem G (f · · ·)]
  {I : ∀ i, Ideal (G i)}

/-- The colimit ideal `⨆ i, (I i).map (of G f i)` of a compatible family of ideals is the unit
ideal `⊤` if and only if `I i = ⊤` for some stage `i`. -/
theorem iSup_map_of_eq_top_iff
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij)) :
    ⨆ i, (I i).map (of G (f · · ·) i) = ⊤ ↔ ∃ i, I i = ⊤ := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ eq_top_iff.mpr (le_iSup_of_le i ?_)⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1 : of G (f · · ·) i₀ 1 ∈ ⨆ i, (I i).map (of G (f · · ·) i) := by simp [h]
    obtain ⟨j, hij, hj⟩ := exists_f_mem_of_of_mem_iSup_map hI h1
    exact ⟨j, (Ideal.eq_top_iff_one (I j)).mpr (by simpa using hj)⟩
  · rw [hi, Ideal.map_top]

/-- The colimit ideal `⨆ i, (I i).map (of G f i)` of a compatible family of ideals is proper if
and only if every `I i` is proper. -/
theorem iSup_map_of_ne_top_iff
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij)) :
    ⨆ i, (I i).map (of G (f · · ·) i) ≠ ⊤ ↔ ∀ i, I i ≠ ⊤ := by
  simp [iSup_map_of_eq_top_iff hI]

/-- If `I i` is a compatible family of prime ideals in a directed system of commutative rings over
a nonempty directed preorder, then `⨆ i, (I i).map (of G f i)` is prime in
`Ring.DirectLimit G f`. -/
theorem isPrime_iSup_map_of
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij))
    (hprime : ∀ i, (I i).IsPrime) :
    (⨆ i, (I i).map (of G (f · · ·) i)).IsPrime := by
  have : ∀ i, IsDomain (G i ⧸ I i) := fun i ↦ by
    have := hprime i
    exact Ideal.Quotient.isDomain (I i)
  have : DirectedSystem (fun i ↦ G i ⧸ I i)
      (fun i j hij x ↦ Ideal.quotientMap (I j) (f i j hij) (hI i j hij) x) :=
    instDirectedSystemQuotientMap hI
  exact (Ideal.Quotient.isDomain_iff_prime _).mp
    ((quotientRingEquiv hI).toMulEquiv.isDomain _)

/-- If `I i` is a compatible family of maximal ideals in a directed system of commutative rings over
a nonempty directed preorder, then `⨆ i, (I i).map (of G f i)` is maximal in
`Ring.DirectLimit G f`. -/
theorem isMaximal_iSup_map_of
    (hI : ∀ i j (hij : i ≤ j), I i ≤ (I j).comap (f i j hij))
    (hmax : ∀ i, (I i).IsMaximal) :
    (⨆ i, (I i).map (of G (f · · ·) i)).IsMaximal := by
  let _ : ∀ i, Field (G i ⧸ I i) := fun i ↦ by
    have := hmax i
    exact Ideal.Quotient.field (I i)
  have : DirectedSystem (fun i ↦ G i ⧸ I i)
      (fun i j hij x ↦ Ideal.quotientMap (I j) (f i j hij) (hI i j hij) x) :=
    instDirectedSystemQuotientMap hI
  let K := _root_.Ring.DirectLimit (fun i ↦ G i ⧸ I i)
      (fun i j hij x ↦ Ideal.quotientMap (I j) (f i j hij) (hI i j hij) x)
  let _ : Field K :=
    _root_.Field.DirectLimit.field _
      (fun i j hij ↦ Ideal.quotientMap (I j) (f i j hij) (hI i j hij))
  let e := quotientRingEquiv hI
  refine Ideal.Quotient.maximal_of_isField _
    { exists_pair_ne := ⟨0, 1, fun h01 ↦ zero_ne_one (α := K) (by simpa using congrArg e h01)⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha ↦ ⟨e.symm (e a)⁻¹, e.injective <| by
        rw [map_mul, e.apply_symm_apply,
          mul_inv_cancel₀ (fun he0 ↦ ha (e.injective (by simpa using he0))), map_one]⟩ }

end PrimeMaximal

section MvPolynomial

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {G : ι → Type*} [∀ i, CommRing (G i)]
  {f : ∀ i j, i ≤ j → G i →+* G j}

/-- Every multivariate polynomial over `Ring.DirectLimit G f` (indexed by an arbitrary variable type
`σ`) is the coefficientwise image of a multivariate polynomial over some stage `G i`. -/
nonrec theorem MvPolynomial.exists_of {σ : Type*}
    (P : _root_.MvPolynomial σ (_root_.Ring.DirectLimit G (f · · ·))) :
    ∃ i, ∃ p : _root_.MvPolynomial σ (G i),
      _root_.MvPolynomial.map (of G (f · · ·) i) p = P := by
  induction P using _root_.MvPolynomial.induction_on with
  | C z =>
    obtain ⟨i, a, rfl⟩ := exists_of z
    exact ⟨i, _root_.MvPolynomial.C a, _root_.MvPolynomial.map_C _ a⟩
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨i₁, p₁, rfl⟩ := ih₁
    obtain ⟨i₂, p₂, rfl⟩ := ih₂
    obtain ⟨k, hi₁k, hi₂k⟩ := exists_ge_ge i₁ i₂
    refine ⟨k, _root_.MvPolynomial.map (f i₁ k hi₁k) p₁ +
      _root_.MvPolynomial.map (f i₂ k hi₂k) p₂, ?_⟩
    rw [map_add, _root_.MvPolynomial.map_map, _root_.MvPolynomial.map_map, of_comp_f, of_comp_f]
  | mul_X P s ih =>
    obtain ⟨i, p, rfl⟩ := ih
    exact ⟨i, p * _root_.MvPolynomial.X s, by simp⟩

end MvPolynomial

section Witnesses

/-- Variable-inclusion homomorphisms `MvPolynomial.rename (Fin.castLE h)` equip the family of finite
multivariate polynomial semirings `MvPolynomial (Fin n) R` (`n : ℕ`) with a `DirectedSystem`
structure. -/
scoped instance instDirectedSystemMvPolynomialFinRename (R : Type*) [CommSemiring R] :
    DirectedSystem (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) R)
      (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) where
  map_self := fun ⦃_⦄ p ↦ by simp [Fin.castLE_rfl]
  map_map := fun ⦃_ _ _⦄ hij hjk p ↦ by
    rw [_root_.MvPolynomial.rename_rename, Fin.castLE_comp_castLE]

/-- Active domain witness: the directed colimit of `MvPolynomial (Fin n) ℤ` along `Fin.castLE`
variable inclusions is a nontrivial integral domain. -/
theorem mvPolynomialFinInt_isDomain :
    IsDomain (_root_.Ring.DirectLimit (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
      (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p)) :=
  inferInstance

/-- The augmentation ideals `RingHom.ker MvPolynomial.constantCoeff` on `MvPolynomial (Fin n) ℤ`
form a compatible family along `MvPolynomial.rename (Fin.castLE h)`. -/
theorem mvPolynomialFinAugmentation_compatible :
    ∀ m n (h : m ≤ n),
      RingHom.ker (_root_.MvPolynomial.constantCoeff (σ := Fin m) (R := ℤ)) ≤
        (RingHom.ker (_root_.MvPolynomial.constantCoeff (σ := Fin n) (R := ℤ))).comap
          (_root_.MvPolynomial.rename (Fin.castLE h)).toRingHom := by
  intro m n h p hp
  rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    _root_.MvPolynomial.constantCoeff_rename]
  exact RingHom.mem_ker.mp hp

/-- Active prime-ideal witness: the colimit ideal generated by the augmentation ideals
`RingHom.ker MvPolynomial.constantCoeff` in `varinjlim_n MvPolynomial (Fin n) ℤ` is prime. -/
theorem mvPolynomialFinAugmentation_isPrime :
    (⨆ n : ℕ,
      (RingHom.ker (_root_.MvPolynomial.constantCoeff (σ := Fin n) (R := ℤ))).map
        (of (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
          (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) n)).IsPrime :=
  isPrime_iSup_map_of mvPolynomialFinAugmentation_compatible fun _ ↦ RingHom.ker_isPrime _

/-- The universal colimit evaluation-at-zero homomorphism on `varinjlim_n MvPolynomial (Fin n) ℤ`
vanishes on the colimit augmentation ideal. -/
theorem mvPolynomialFinConstantCoeff_eq_zero_of_mem :
    ∀ a ∈ ⨆ n : ℕ,
      (RingHom.ker (_root_.MvPolynomial.constantCoeff (σ := Fin n) (R := ℤ))).map
        (of (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
          (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) n),
      lift (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
        (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) ℤ
        (fun _ ↦ _root_.MvPolynomial.constantCoeff)
        (fun _ _ _ p ↦ _root_.MvPolynomial.constantCoeff_rename _ p) a = 0 := by
  intro a ha
  obtain ⟨n, p, hp, rfl⟩ := (mem_iSup_map_of_iff mvPolynomialFinAugmentation_compatible).mp ha
  change lift (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
    (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) ℤ _ _
    (of (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
      (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) n p) = 0
  rw [lift_of]
  exact RingHom.mem_ker.mp hp

/-- Explicit ring isomorphism identifying the quotient of `varinjlim_n MvPolynomial (Fin n) ℤ`
modulo its colimit augmentation ideal with `ℤ`. -/
noncomputable def mvPolynomialFinAugmentationQuotientEquiv :
    (_root_.Ring.DirectLimit (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
        (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) ⧸
      ⨆ n : ℕ,
        (RingHom.ker (_root_.MvPolynomial.constantCoeff (σ := Fin n) (R := ℤ))).map
          (of (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
            (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) n)) ≃+*
      ℤ :=
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift _
      (lift (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
        (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) ℤ
        (fun _ ↦ _root_.MvPolynomial.constantCoeff)
        fun _ _ _ p ↦ _root_.MvPolynomial.constantCoeff_rename _ p)
      mvPolynomialFinConstantCoeff_eq_zero_of_mem)
    ((Ideal.Quotient.mk _).comp
      ((of (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
          (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) 0).comp
        (_root_.MvPolynomial.C : ℤ →+* _root_.MvPolynomial (Fin 0) ℤ)))
    (RingHom.ext fun z ↦ by
      simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, lift_of,
        _root_.MvPolynomial.constantCoeff_C, RingHom.id_apply])
    (Ideal.Quotient.ringHom_ext <| hom_ext _ fun n ↦ RingHom.ext fun p ↦ by
      simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, lift_of, RingHom.id_apply]
      have h0n : 0 ≤ n := Nat.zero_le n
      rw [← of_f (G := fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
          (f := fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p)
          h0n (_root_.MvPolynomial.C (_root_.MvPolynomial.constantCoeff p)),
        _root_.MvPolynomial.rename_C, Ideal.Quotient.eq,
        ← map_sub]
      refine Ideal.mem_iSup_of_mem n (Ideal.mem_map_of_mem _ ?_)
      rw [RingHom.mem_ker, map_sub, _root_.MvPolynomial.constantCoeff_C, sub_self])

/-- Definitional expansion of `mvPolynomialFinAugmentationQuotientEquiv` on underlying ring
homomorphisms. -/
theorem mvPolynomialFinAugmentationQuotientEquiv_def :
    mvPolynomialFinAugmentationQuotientEquiv.toRingHom =
      Ideal.Quotient.lift _
        (lift (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
          (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) ℤ
          (fun _ ↦ _root_.MvPolynomial.constantCoeff)
          fun _ _ _ p ↦ _root_.MvPolynomial.constantCoeff_rename _ p)
        mvPolynomialFinConstantCoeff_eq_zero_of_mem := by
  rfl

/-- Evaluating `mvPolynomialFinAugmentationQuotientEquiv` on the coset of a stage polynomial `p`
extracts its constant coefficient `MvPolynomial.constantCoeff p`. -/
@[simp, grind =]
theorem mvPolynomialFinAugmentationQuotientEquiv_mk_of
    (n : ℕ) (p : _root_.MvPolynomial (Fin n) ℤ) :
    mvPolynomialFinAugmentationQuotientEquiv
        (Ideal.Quotient.mk _
          (of (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
            (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) n p)) =
      _root_.MvPolynomial.constantCoeff p := by
  exact (congr($mvPolynomialFinAugmentationQuotientEquiv_def _)).trans <| by
    rw [Ideal.Quotient.lift_mk, lift_of]

/-- Evaluating `mvPolynomialFinAugmentationQuotientEquiv.symm` on `z : ℤ` yields the coset of the
stage-`0` constant polynomial `MvPolynomial.C z`. -/
@[grind =]
theorem mvPolynomialFinAugmentationQuotientEquiv_symm_apply (z : ℤ) :
    mvPolynomialFinAugmentationQuotientEquiv.symm z =
      Ideal.Quotient.mk _
        (of (fun n : ℕ ↦ _root_.MvPolynomial (Fin n) ℤ)
          (fun _ _ h p ↦ _root_.MvPolynomial.rename (Fin.castLE h) p) 0
          (_root_.MvPolynomial.C z)) := by
  apply mvPolynomialFinAugmentationQuotientEquiv.injective
  rw [RingEquiv.apply_symm_apply, mvPolynomialFinAugmentationQuotientEquiv_mk_of,
    _root_.MvPolynomial.constantCoeff_C]

/-- The colimit ideal generated by `Ideal.span {(4 : ℤ)}` on the constant directed system `ℕ → ℤ` is
proper (`≠ ⊤`). -/
theorem constIntSpanFour_ne_top :
    ⨆ n : ℕ,
      (Ideal.span {(4 : ℤ)}).map
        (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) n) ≠ ⊤ := by
  have : DirectedSystem (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) :=
    ⟨fun ⦃_⦄ _ ↦ rfl, fun ⦃_ _ _⦄ _ _ _ ↦ rfl⟩
  rw [iSup_map_of_ne_top_iff fun _ _ _ ↦ le_rfl]
  intro _ htop
  have h1 : (1 : ℤ) ∈ Ideal.span {(4 : ℤ)} := htop ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at h1
  omega

/-- The induced homomorphism from `varinjlim_n ℤ` to `ℤ ⧸ Ideal.span {(4 : ℤ)}` vanishes on the
colimit ideal generated by `4ℤ`. -/
theorem constIntSpanFour_eq_zero_of_mem :
    ∀ x ∈ ⨆ n : ℕ,
      (Ideal.span {(4 : ℤ)}).map
        (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) n),
      lift (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) (ℤ ⧸ Ideal.span {(4 : ℤ)})
        (fun _ ↦ Ideal.Quotient.mk (Ideal.span {(4 : ℤ)})) (fun _ _ _ _ ↦ rfl) x = 0 := by
  intro x hx
  obtain ⟨n, a, ha, rfl⟩ :=
    (mem_iSup_map_of_iff (f := fun _ _ _ ↦ RingHom.id ℤ) fun _ _ _ ↦ le_rfl).mp hx
  rw [lift_of]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

/-- Explicit ring isomorphism identifying the quotient of the constant colimit `varinjlim_n ℤ`
modulo the colimit ideal of `4ℤ` with `ZMod 4`. -/
noncomputable def constIntSpanFourQuotientEquiv :
    (_root_.Ring.DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) ⧸
      ⨆ n : ℕ,
        (Ideal.span {(4 : ℤ)}).map
          (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) n)) ≃+* ZMod 4 :=
  (RingEquiv.ofRingHom
    (Ideal.Quotient.lift _
      (lift (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) (ℤ ⧸ Ideal.span {(4 : ℤ)})
        (fun _ ↦ Ideal.Quotient.mk (Ideal.span {(4 : ℤ)})) fun _ _ _ _ ↦ rfl)
      constIntSpanFour_eq_zero_of_mem)
    (Ideal.Quotient.lift (Ideal.span {(4 : ℤ)})
      ((Ideal.Quotient.mk _).comp (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) 0))
      (quotientMk_of_eq_zero_of_mem (fun _ _ _ ↦ RingHom.id ℤ)
        (fun _ ↦ Ideal.span {(4 : ℤ)}) 0))
    (Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, lift_of, RingHom.id_apply])
    (Ideal.Quotient.ringHom_ext <| hom_ext _ fun n ↦ RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, lift_of, RingHom.id_apply]
      exact congrArg (Ideal.Quotient.mk _)
        (of_f (G := fun _ : ℕ ↦ ℤ) (f := fun _ _ _ ↦ ⇑(RingHom.id ℤ))
          (Nat.zero_le n) a).symm)).trans
    (Int.quotientSpanNatEquivZMod 4)

/-- Definitional expansion of `constIntSpanFourQuotientEquiv` on underlying ring homomorphisms. -/
theorem constIntSpanFourQuotientEquiv_def :
    constIntSpanFourQuotientEquiv.toRingHom =
      (Int.quotientSpanNatEquivZMod 4).toRingHom.comp
        (Ideal.Quotient.lift _
          (lift (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) (ℤ ⧸ Ideal.span {(4 : ℤ)})
            (fun _ ↦ Ideal.Quotient.mk (Ideal.span {(4 : ℤ)})) fun _ _ _ _ ↦ rfl)
          constIntSpanFour_eq_zero_of_mem) := by
  rfl

/-- Evaluating `constIntSpanFourQuotientEquiv` on the coset of a stage element `a : ℤ` yields the
residue class `(a : ZMod 4)`. -/
@[grind =]
theorem constIntSpanFourQuotientEquiv_mk_of (n : ℕ) (a : ℤ) :
    constIntSpanFourQuotientEquiv
        (Ideal.Quotient.mk _
          (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) n a)) =
      (a : ZMod 4) := by
  refine (congr($constIntSpanFourQuotientEquiv_def _)).trans ?_
  rw [RingHom.comp_apply, Ideal.Quotient.lift_mk, lift_of]
  exact congr($(Int.quotientSpanNatEquivZMod_comp_Quotient_mk 4) a)

/-- Evaluating `constIntSpanFourQuotientEquiv.symm` on `(a : ZMod 4)` yields the coset of the
stage-`0` integer `a` in the colimit quotient. -/
@[grind =]
theorem constIntSpanFourQuotientEquiv_symm_intCast (a : ℤ) :
    constIntSpanFourQuotientEquiv.symm (a : ZMod 4) =
      Ideal.Quotient.mk _
        (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) 0 a) := by
  apply constIntSpanFourQuotientEquiv.injective
  rw [RingEquiv.apply_symm_apply, constIntSpanFourQuotientEquiv_mk_of]

/-- Non-primality witness: the compatible family of proper ideals `Ideal.span {(4 : ℤ)}` on the
constant system `ℕ → ℤ` produces a colimit ideal that is NOT prime. -/
theorem constIntSpanFour_not_isPrime :
    ¬ (⨆ n : ℕ,
      (Ideal.span {(4 : ℤ)}).map
        (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) n)).IsPrime := by
  intro hprime
  let z := of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) 0 2
  have hmul : z * z ∈ ⨆ n : ℕ,
      (Ideal.span {(4 : ℤ)}).map (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) n) := by
    have h4 : of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) 0 4 ∈
        ⨆ n : ℕ, (Ideal.span {(4 : ℤ)}).map
          (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) n) :=
      Ideal.mem_iSup_of_mem 0 (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self 4))
    have hzz : z * z = of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) 0 4 := by
      rw [← map_mul]
      rfl
    exact hzz ▸ h4
  have hz : z ∈ ⨆ n : ℕ,
      (Ideal.span {(4 : ℤ)}).map (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) n) :=
    (hprime.mem_or_mem hmul).elim id id
  have h2 : ((2 : ℤ) : ZMod 4) = 0 := by
    rw [← constIntSpanFourQuotientEquiv_mk_of 0 2, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
  revert h2
  decide

/-- Non-radicality witness: the colimit ideal generated by `Ideal.span {(4 : ℤ)}` on the constant
system `ℕ → ℤ` is NOT radical. -/
theorem constIntSpanFour_not_isRadical :
    ¬ (⨆ n : ℕ,
      (Ideal.span {(4 : ℤ)}).map
        (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) n)).IsRadical := by
  intro hrad
  let z := of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) 0 2
  have hpow : z ^ 2 ∈ ⨆ n : ℕ,
      (Ideal.span {(4 : ℤ)}).map (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) n) := by
    have h4 : of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) 0 4 ∈
        ⨆ n : ℕ, (Ideal.span {(4 : ℤ)}).map
          (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) n) :=
      Ideal.mem_iSup_of_mem 0 (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self 4))
    have hzz : z ^ 2 = of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) 0 4 := by
      rw [← map_pow]
      rfl
    exact hzz ▸ h4
  have hz : z ∈ ⨆ n : ℕ,
      (Ideal.span {(4 : ℤ)}).map (of (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ ⇑(RingHom.id ℤ)) n) :=
    hrad ⟨2, hpow⟩
  have h2 : ((2 : ℤ) : ZMod 4) = 0 := by
    rw [← constIntSpanFourQuotientEquiv_mk_of 0 2, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
  revert h2
  decide

end Witnesses

end Ring.DirectLimit

end PaperLib
