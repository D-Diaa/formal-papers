module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.RingTheory.Nilpotent.Lemmas

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Amalgamated Algebras Along an Ideal

For commutative rings `R` and `S`, a ring homomorphism `φ : R →+* S`, and an ideal `J : Ideal S`,
this module develops the D'Anna–Finocchiaro–Fontana amalgamated algebra
`PaperLib.RingHom.amalgamation φ J := {(r, s) ∈ R × S | s - φ r ∈ J}` (`R ⋈^φ J`) as a canonical
`Subring (R × S)`:

1. **Subring structure, projections, and fiber-product equivalence**:
   `PaperLib.RingHom.amalgamation`, membership characterizations (`mem_amalgamation_iff`,
   `mem_amalgamation_iff_exists`), projections `amalgamationFst` and `amalgamationSnd`, canonical
   diagonal section `amalgamationIncl`, pullback isomorphism `amalgamationPullbackEquiv` onto
   `((Ideal.Quotient.mk J).comp φ).pullback (Ideal.Quotient.mk J)`, and boundary equivalences
   `amalgamationTopEquiv` and `amalgamationBotEquiv`.
2. **Extended ideals, quotients, radicals, and reducedness**:
   `PaperLib.RingHom.amalgamationIdeal` (`I ⋈^φ J`), order reflection (`amalgamationIdeal_le_iff`),
   the canonical quotient ring isomorphism `amalgamationQuotientEquiv` identifying
   `(R ⋈^φ J) ⧸ (I ⋈^φ J) ≃+* R ⧸ I`, radical commutation `radical_amalgamationIdeal`, prime and
   maximal ideal transfer, and the reducedness criterion `isReduced_amalgamation_iff`.

## Main definitions

- `PaperLib.RingHom.amalgamation`: the amalgamated algebra `R ⋈^φ J` as a `Subring (R × S)`.
- `PaperLib.RingHom.amalgamationFst`, `PaperLib.RingHom.amalgamationSnd`: coordinate projections.
- `PaperLib.RingHom.amalgamationIncl`: canonical diagonal section `R →+* amalgamation φ J`.
- `PaperLib.RingHom.amalgamationPullbackEquiv`: canonical fiber-product ring isomorphism.
- `PaperLib.RingHom.amalgamationTopEquiv`, `PaperLib.RingHom.amalgamationBotEquiv`: boundary
  isomorphisms at `J = ⊤` and `J = ⊥`.
- `PaperLib.RingHom.amalgamationIdeal`: the extended ideal `I ⋈^φ J` of `amalgamation φ J`.
- `PaperLib.RingHom.amalgamationQuotientEquiv`: quotient isomorphism
  `(amalgamation φ J ⧸ amalgamationIdeal φ J I) ≃+* R ⧸ I`.

## Main results

- `PaperLib.RingHom.mem_amalgamation_iff`, `PaperLib.RingHom.mem_amalgamation_iff_exists`:
  membership characterizations for `PaperLib.RingHom.amalgamation`.
- `PaperLib.RingHom.surjective_amalgamationFst`, `PaperLib.RingHom.injective_amalgamationIncl`:
  splitting properties of `amalgamationFst` and `amalgamationIncl`.
- `PaperLib.RingHom.amalgamationIdeal_le_iff`, `PaperLib.RingHom.amalgamationIdeal_eq_top_iff`:
  order reflection and top-ideal characterization for `PaperLib.RingHom.amalgamationIdeal`.
- `PaperLib.RingHom.radical_amalgamationIdeal`: radical commutation
  `√(I ⋈^φ J) = √I ⋈^φ J`.
- `PaperLib.RingHom.isPrime_amalgamationIdeal_iff`,
  `PaperLib.RingHom.isMaximal_amalgamationIdeal_iff`: prime and maximal ideal transfer.
- `PaperLib.RingHom.isReduced_amalgamation_iff`: reducedness characterization for `R ⋈^φ J`.

## References

- Marco D'Anna, Carmelo Antonio Finocchiaro, and Marco Fontana, *Amalgamated algebras along an
  ideal*, in *Commutative Algebra and its Applications*, De Gruyter, 2009,
  DOI `10.1515/9783110213188.155`.
- Jung Wook Lim and Dong Yeol Oh, *S-Noetherian properties on amalgamated algebras along an ideal*,
  Journal of Pure and Applied Algebra (2013), DOI `10.1016/j.jpaa.2013.11.003`.
-/

public section

namespace PaperLib.RingHom

section Basic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The D'Anna–Finocchiaro–Fontana amalgamation `R ⋈^φ J` of `R` with `S` along an ideal `J` of
`S` with respect to `φ : R →+* S`, realized as the subring of pairs `(r, s) ∈ R × S` satisfying
`s - φ r ∈ J`. -/
def amalgamation (φ : R →+* S) (J : Ideal S) : Subring (R × S) where
  carrier := {p : R × S | p.2 - φ p.1 ∈ J}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    have hEq : (p + q).2 - φ (p + q).1 = (p.2 - φ p.1) + (q.2 - φ q.1) := by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring
    rw [Set.mem_ofPred_eq, hEq]
    exact J.add_mem hp hq
  neg_mem' {p} hp := by
    have hEq : (-p).2 - φ (-p).1 = -(p.2 - φ p.1) := by
      simp only [Prod.fst_neg, Prod.snd_neg, map_neg]
      ring
    rw [Set.mem_ofPred_eq, hEq]
    exact J.neg_mem hp
  one_mem' := by simp
  mul_mem' {p q} hp hq := by
    have hEq : (p * q).2 - φ (p * q).1 = (p.2 - φ p.1) * q.2 + φ p.1 * (q.2 - φ q.1) := by
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
      ring
    rw [Set.mem_ofPred_eq, hEq]
    exact J.add_mem (J.mul_mem_right q.2 hp) (J.mul_mem_left (φ p.1) hq)

/-- Definitional carrier unfolding of `PaperLib.RingHom.amalgamation`. -/
theorem amalgamation_def (φ : R →+* S) (J : Ideal S) :
    (amalgamation φ J : Set (R × S)) = {p : R × S | p.2 - φ p.1 ∈ J} := by
  rfl

/-- An element `p : R × S` belongs to `amalgamation φ J` if and only if `p.2 - φ p.1 ∈ J`. -/
@[simp, grind =]
theorem mem_amalgamation_iff {φ : R →+* S} {J : Ideal S} {p : R × S} :
    p ∈ amalgamation φ J ↔ p.2 - φ p.1 ∈ J :=
  Iff.rfl

/-- Coordinatewise characterization of `PaperLib.RingHom.amalgamation`: `p ∈ amalgamation φ J` if
and only if `p.2 = φ p.1 + j` for some `j ∈ J`. -/
theorem mem_amalgamation_iff_exists {φ : R →+* S} {J : Ideal S} {p : R × S} :
    p ∈ amalgamation φ J ↔ ∃ j ∈ J, p.2 = φ p.1 + j := by
  rw [mem_amalgamation_iff]
  refine ⟨fun h ↦ ⟨p.2 - φ p.1, h, by ring⟩, fun ⟨j, hj, hEq⟩ ↦ ?_⟩
  rw [hEq, add_sub_cancel_left]
  exact hj

/-- The first coordinate projection `amalgamation φ J →+* R`. -/
def amalgamationFst (φ : R →+* S) (J : Ideal S) : amalgamation φ J →+* R :=
  (_root_.RingHom.fst R S).comp (amalgamation φ J).subtype

/-- Definitional unfolding of `PaperLib.RingHom.amalgamationFst`. -/
theorem amalgamationFst_def (φ : R →+* S) (J : Ideal S) :
    amalgamationFst φ J = (_root_.RingHom.fst R S).comp (amalgamation φ J).subtype := by
  rfl

/-- Applying `PaperLib.RingHom.amalgamationFst` extracts the first coordinate `x.1.1`. -/
@[simp, grind =]
theorem amalgamationFst_apply {φ : R →+* S} {J : Ideal S} (x : amalgamation φ J) :
    amalgamationFst φ J x = x.1.1 := by
  rfl

/-- The second coordinate projection `amalgamation φ J →+* S`. -/
def amalgamationSnd (φ : R →+* S) (J : Ideal S) : amalgamation φ J →+* S :=
  (_root_.RingHom.snd R S).comp (amalgamation φ J).subtype

/-- Definitional unfolding of `PaperLib.RingHom.amalgamationSnd`. -/
theorem amalgamationSnd_def (φ : R →+* S) (J : Ideal S) :
    amalgamationSnd φ J = (_root_.RingHom.snd R S).comp (amalgamation φ J).subtype := by
  rfl

/-- Applying `PaperLib.RingHom.amalgamationSnd` extracts the second coordinate `x.1.2`. -/
@[simp, grind =]
theorem amalgamationSnd_apply {φ : R →+* S} {J : Ideal S} (x : amalgamation φ J) :
    amalgamationSnd φ J x = x.1.2 := by
  rfl

/-- The canonical diagonal section `R →+* amalgamation φ J` sending `r` to `(r, φ r)`. -/
def amalgamationIncl (φ : R →+* S) (J : Ideal S) : R →+* amalgamation φ J where
  toFun r := ⟨(r, φ r), by simp⟩
  map_one' := Subtype.ext (Prod.ext rfl (map_one φ))
  map_mul' r₁ r₂ := Subtype.ext (Prod.ext rfl (map_mul φ r₁ r₂))
  map_zero' := Subtype.ext (Prod.ext rfl (map_zero φ))
  map_add' r₁ r₂ := Subtype.ext (Prod.ext rfl (map_add φ r₁ r₂))

/-- Definitional evaluation of `PaperLib.RingHom.amalgamationIncl` in `R × S`. -/
@[simp, grind =]
theorem coe_amalgamationIncl_apply {φ : R →+* S} {J : Ideal S} (r : R) :
    ((amalgamationIncl φ J r : amalgamation φ J) : R × S) = (r, φ r) := by
  rfl

/-- Composing `amalgamationFst` with `amalgamationIncl` yields the identity on `R`. -/
@[simp]
theorem amalgamationFst_comp_amalgamationIncl (φ : R →+* S) (J : Ideal S) :
    (amalgamationFst φ J).comp (amalgamationIncl φ J) = _root_.RingHom.id R := by
  ext r
  rfl

/-- Evaluating `amalgamationFst` on `amalgamationIncl r` gives `r`. -/
@[grind =]
theorem amalgamationFst_amalgamationIncl (φ : R →+* S) (J : Ideal S) (r : R) :
    amalgamationFst φ J (amalgamationIncl φ J r) = r := by
  rfl

/-- Composing `amalgamationSnd` with `amalgamationIncl` yields `φ`. -/
@[simp]
theorem amalgamationSnd_comp_amalgamationIncl (φ : R →+* S) (J : Ideal S) :
    (amalgamationSnd φ J).comp (amalgamationIncl φ J) = φ := by
  ext r
  rfl

/-- Evaluating `amalgamationSnd` on `amalgamationIncl r` gives `φ r`. -/
@[grind =]
theorem amalgamationSnd_amalgamationIncl (φ : R →+* S) (J : Ideal S) (r : R) :
    amalgamationSnd φ J (amalgamationIncl φ J r) = φ r := by
  rfl

/-- The first projection `PaperLib.RingHom.amalgamationFst` is surjective. -/
theorem surjective_amalgamationFst (φ : R →+* S) (J : Ideal S) :
    Function.Surjective (amalgamationFst φ J) :=
  fun r ↦ ⟨amalgamationIncl φ J r, rfl⟩

/-- The canonical section `PaperLib.RingHom.amalgamationIncl` is injective. -/
theorem injective_amalgamationIncl (φ : R →+* S) (J : Ideal S) :
    Function.Injective (amalgamationIncl φ J) :=
  Function.LeftInverse.injective (amalgamationFst_amalgamationIncl φ J)

/-- Canonical ring isomorphism identifying `amalgamation φ J` with the fiber product
`((Ideal.Quotient.mk J).comp φ).pullback (Ideal.Quotient.mk J)`. -/
def amalgamationPullbackEquiv (φ : R →+* S) (J : Ideal S) :
    amalgamation φ J ≃+* ((Ideal.Quotient.mk J).comp φ).pullback (Ideal.Quotient.mk J) where
  toFun x := ⟨x.1, by
    change Ideal.Quotient.mk J (φ x.1.1) = Ideal.Quotient.mk J x.1.2
    rw [eq_comm, Ideal.Quotient.eq]
    exact x.2⟩
  invFun y := ⟨y.1, by
    have hy : Ideal.Quotient.mk J (φ y.1.1) = Ideal.Quotient.mk J y.1.2 := y.2
    rw [eq_comm, Ideal.Quotient.eq] at hy
    exact hy⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Applying `amalgamationPullbackEquiv` preserves underlying pairs in `R × S`. -/
@[simp, grind =]
theorem coe_amalgamationPullbackEquiv_apply {φ : R →+* S} {J : Ideal S}
    (x : amalgamation φ J) :
    ((amalgamationPullbackEquiv φ J x : _) : R × S) = x.1 := by
  rfl

/-- Applying `(amalgamationPullbackEquiv).symm` preserves underlying pairs in `R × S`. -/
@[simp, grind =]
theorem coe_amalgamationPullbackEquiv_symm_apply {φ : R →+* S} {J : Ideal S}
    (y : ((Ideal.Quotient.mk J).comp φ).pullback (Ideal.Quotient.mk J)) :
    (((amalgamationPullbackEquiv φ J).symm y : amalgamation φ J) : R × S) = y.1 := by
  rfl

/-- At `J = ⊤`, the amalgamation `amalgamation φ ⊤` is canonically isomorphic to `R × S`. -/
def amalgamationTopEquiv (φ : R →+* S) : amalgamation φ ⊤ ≃+* R × S where
  toFun x := x.1
  invFun p := ⟨p, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Applying `amalgamationTopEquiv` returns the underlying pair in `R × S`. -/
@[simp, grind =]
theorem amalgamationTopEquiv_apply {φ : R →+* S} (x : amalgamation φ ⊤) :
    amalgamationTopEquiv φ x = x.1 := by
  rfl

/-- The inverse of `amalgamationTopEquiv` embeds `p : R × S` into `amalgamation φ ⊤`. -/
@[simp, grind =]
theorem coe_amalgamationTopEquiv_symm_apply {φ : R →+* S} (p : R × S) :
    (((amalgamationTopEquiv φ).symm p : amalgamation φ ⊤) : R × S) = p := by
  rfl

/-- At `J = ⊥`, the amalgamation `amalgamation φ ⊥` is canonically isomorphic to `R`. -/
def amalgamationBotEquiv (φ : R →+* S) : amalgamation φ ⊥ ≃+* R where
  toFun := amalgamationFst φ ⊥
  invFun := amalgamationIncl φ ⊥
  left_inv x := Subtype.ext (Prod.ext rfl (by
    have hx : x.1.2 - φ x.1.1 = 0 := Ideal.mem_bot.mp x.2
    exact (sub_eq_zero.mp hx).symm))
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Applying `amalgamationBotEquiv` returns `x.1.1`. -/
@[simp, grind =]
theorem amalgamationBotEquiv_apply {φ : R →+* S} (x : amalgamation φ ⊥) :
    amalgamationBotEquiv φ x = x.1.1 := by
  rfl

/-- The inverse of `amalgamationBotEquiv` maps `r` to `amalgamationIncl φ ⊥ r`. -/
@[simp, grind =]
theorem amalgamationBotEquiv_symm_apply {φ : R →+* S} (r : R) :
    (amalgamationBotEquiv φ).symm r = amalgamationIncl φ ⊥ r := by
  rfl

end Basic

section ExtendedIdeal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- For an ideal `I : Ideal R`, the extended ideal `I ⋈^φ J` in `amalgamation φ J`, consisting of
elements `(r, φ r + j)` with `r ∈ I` and `j ∈ J`. -/
def amalgamationIdeal (φ : R →+* S) (J : Ideal S) (I : Ideal R) : Ideal (amalgamation φ J) :=
  I.comap (amalgamationFst φ J)

/-- Definitional unfolding of `PaperLib.RingHom.amalgamationIdeal` as a comap along
`amalgamationFst`. -/
theorem amalgamationIdeal_def (φ : R →+* S) (J : Ideal S) (I : Ideal R) :
    amalgamationIdeal φ J I = I.comap (amalgamationFst φ J) := by
  rfl

/-- Membership characterization for `PaperLib.RingHom.amalgamationIdeal`:
`x ∈ amalgamationIdeal φ J I` if and only if `x.1.1 ∈ I`. -/
@[simp, grind =]
theorem mem_amalgamationIdeal_iff {φ : R →+* S} {J : Ideal S} {I : Ideal R}
    {x : amalgamation φ J} :
    x ∈ amalgamationIdeal φ J I ↔ x.1.1 ∈ I :=
  Iff.rfl

/-- Coordinatewise witness characterization of `PaperLib.RingHom.amalgamationIdeal`. -/
theorem mem_amalgamationIdeal_iff_exists {φ : R →+* S} {J : Ideal S} {I : Ideal R}
    {x : amalgamation φ J} :
    x ∈ amalgamationIdeal φ J I ↔ ∃ r ∈ I, ∃ j ∈ J, x.1 = (r, φ r + j) := by
  refine ⟨fun hx ↦ ?_, fun ⟨r, hr, j, _, hEq⟩ ↦ ?_⟩
  · obtain ⟨j, hj, hsnd⟩ := mem_amalgamation_iff_exists.mp x.2
    exact ⟨x.1.1, hx, j, hj, Prod.ext rfl hsnd⟩
  · change x.1.1 ∈ I
    rw [hEq]
    exact hr

/-- Inclusion of `amalgamationIdeal` preserves and reflects ideal inclusion in `R`. -/
@[simp, grind =]
theorem amalgamationIdeal_le_iff (φ : R →+* S) (J : Ideal S) {I₁ I₂ : Ideal R} :
    amalgamationIdeal φ J I₁ ≤ amalgamationIdeal φ J I₂ ↔ I₁ ≤ I₂ :=
  ⟨fun h r hr ↦ h (show amalgamationIncl φ J r ∈ amalgamationIdeal φ J I₁ from hr),
    fun h _ hx ↦ h hx⟩

/-- Extending `⊤` gives the top ideal of `amalgamation φ J`. -/
@[simp]
theorem amalgamationIdeal_top (φ : R →+* S) (J : Ideal S) :
    amalgamationIdeal φ J ⊤ = ⊤ :=
  Ideal.comap_top

/-- `amalgamationIdeal φ J I` is the top ideal if and only if `I = ⊤`. -/
@[simp, grind =]
theorem amalgamationIdeal_eq_top_iff (φ : R →+* S) (J : Ideal S) {I : Ideal R} :
    amalgamationIdeal φ J I = ⊤ ↔ I = ⊤ := by
  simp only [eq_top_iff]
  simpa only [amalgamationIdeal_top] using amalgamationIdeal_le_iff φ J (I₁ := ⊤) (I₂ := I)

/-- `amalgamationIdeal` commutes with binary infima. -/
theorem amalgamationIdeal_inf (φ : R →+* S) (J : Ideal S) (I₁ I₂ : Ideal R) :
    amalgamationIdeal φ J (I₁ ⊓ I₂) = amalgamationIdeal φ J I₁ ⊓ amalgamationIdeal φ J I₂ := by
  rfl

/-- `amalgamationIdeal` commutes with arbitrary indexed infima. -/
theorem amalgamationIdeal_iInf {ι : Sort*} (φ : R →+* S) (J : Ideal S) (I : ι → Ideal R) :
    amalgamationIdeal φ J (⨅ i, I i) = ⨅ i, amalgamationIdeal φ J (I i) := by
  ext x
  simp

/-- The D'Anna–Finocchiaro–Fontana canonical quotient isomorphism
`(amalgamation φ J ⧸ amalgamationIdeal φ J I) ≃+* R ⧸ I`. -/
noncomputable def amalgamationQuotientEquiv (φ : R →+* S) (J : Ideal S) (I : Ideal R) :
    (amalgamation φ J ⧸ amalgamationIdeal φ J I) ≃+* R ⧸ I where
  toFun := Ideal.Quotient.lift (amalgamationIdeal φ J I)
    ((Ideal.Quotient.mk I).comp (amalgamationFst φ J)) fun _ hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr hx
  invFun := Ideal.Quotient.lift I
    ((Ideal.Quotient.mk (amalgamationIdeal φ J I)).comp (amalgamationIncl φ J)) fun _ hr ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr hr
  left_inv x := Quotient.inductionOn x fun a ↦ by
    change Ideal.Quotient.mk (amalgamationIdeal φ J I) (amalgamationIncl φ J a.1.1) =
      Ideal.Quotient.mk (amalgamationIdeal φ J I) a
    rw [Ideal.Quotient.eq]
    change (amalgamationIncl φ J a.1.1 - a).1.1 ∈ I
    simp
  right_inv y := Quotient.inductionOn y fun r ↦ rfl
  map_mul' := map_mul _
  map_add' := map_add _

/-- Evaluating `amalgamationQuotientEquiv` on a quotient residue class applies `amalgamationFst`. -/
@[simp, grind =]
theorem amalgamationQuotientEquiv_mk (φ : R →+* S) (J : Ideal S) (I : Ideal R)
    (x : amalgamation φ J) :
    amalgamationQuotientEquiv φ J I (Ideal.Quotient.mk (amalgamationIdeal φ J I) x) =
      Ideal.Quotient.mk I x.1.1 := by
  rfl

/-- Evaluating `(amalgamationQuotientEquiv).symm` on `Ideal.Quotient.mk I r` yields the residue
class of `amalgamationIncl φ J r`. -/
@[simp, grind =]
theorem amalgamationQuotientEquiv_symm_mk (φ : R →+* S) (J : Ideal S) (I : Ideal R) (r : R) :
    (amalgamationQuotientEquiv φ J I).symm (Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk (amalgamationIdeal φ J I) (amalgamationIncl φ J r) := by
  rfl

/-- The radical of the extended ideal `I ⋈^φ J` equals `√I ⋈^φ J`. -/
theorem radical_amalgamationIdeal (φ : R →+* S) (J : Ideal S) (I : Ideal R) :
    (amalgamationIdeal φ J I).radical = amalgamationIdeal φ J I.radical := by
  ext x
  simp only [Ideal.mem_radical_iff, mem_amalgamationIdeal_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← amalgamationFst_apply, ← map_pow]
    exact hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change amalgamationFst φ J (x ^ n) ∈ I
    rwa [map_pow, amalgamationFst_apply]

/-- `I ⋈^φ J` is prime in `R ⋈^φ J` if and only if `I` is prime in `R`. -/
@[grind =]
theorem isPrime_amalgamationIdeal_iff (φ : R →+* S) (J : Ideal S) (I : Ideal R) :
    (amalgamationIdeal φ J I).IsPrime ↔ I.IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime, ← Ideal.Quotient.isDomain_iff_prime]
  exact (amalgamationQuotientEquiv φ J I).toMulEquiv.isDomain_iff

/-- `I ⋈^φ J` is maximal in `R ⋈^φ J` if and only if `I` is maximal in `R`. -/
@[grind =]
theorem isMaximal_amalgamationIdeal_iff (φ : R →+* S) (J : Ideal S) (I : Ideal R) :
    (amalgamationIdeal φ J I).IsMaximal ↔ I.IsMaximal := by
  constructor
  · intro h
    have hmap : (amalgamationIdeal φ J I).map (amalgamationFst φ J) = I :=
      Ideal.map_comap_of_surjective _ (surjective_amalgamationFst φ J) I
    rw [← hmap]
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective (amalgamationFst φ J)
      (surjective_amalgamationFst φ J) h with htop | hmax
    · rw [hmap] at htop
      exfalso
      exact h.ne_top ((amalgamationIdeal_eq_top_iff φ J).mpr htop)
    · exact hmax
  · intro _
    exact Ideal.comap_isMaximal_of_surjective (amalgamationFst φ J)
      (surjective_amalgamationFst φ J)

/-- `R ⋈^φ J` is reduced if and only if `R` is reduced and `J ⊓ nilradical S = ⊥`. -/
theorem isReduced_amalgamation_iff (φ : R →+* S) (J : Ideal S) :
    IsReduced (amalgamation φ J) ↔ IsReduced R ∧ J ⊓ nilradical S = ⊥ := by
  constructor
  · intro h
    refine ⟨⟨fun r hr ↦ ?_⟩, eq_bot_iff.mpr fun j ⟨hjJ, hjnil⟩ ↦ ?_⟩
    · have hincl : IsNilpotent (amalgamationIncl φ J r) := hr.map (amalgamationIncl φ J)
      exact injective_amalgamationIncl φ J
        ((h.eq_zero (amalgamationIncl φ J r) hincl).trans (map_zero _).symm)
    · obtain ⟨n, hn⟩ := hjnil
      let x : amalgamation φ J := ⟨(0, j), by simpa using hjJ⟩
      have hn' : j ^ (n + 1) = 0 := by
        rw [pow_succ, show j ^ n = 0 from hn, zero_mul]
      have hxnil : IsNilpotent x := ⟨n + 1, Subtype.ext <| by
        rw [Subring.coe_pow]
        ext
        · simp [x, zero_pow (Nat.succ_ne_zero n)]
        · simpa [x] using hn'⟩
      exact congrArg (fun p : R × S ↦ p.2) (congrArg Subtype.val (h.eq_zero x hxnil))
  · rintro ⟨hR, hJ⟩
    refine ⟨fun x hx ↦ ?_⟩
    have hfst : IsNilpotent x.1.1 := hx.map (amalgamationFst φ J)
    have hr0 : x.1.1 = 0 := hR.eq_zero _ hfst
    have hsJ : x.1.2 ∈ J := by
      have hx2 := x.2
      rw [mem_amalgamation_iff, hr0, map_zero, sub_zero] at hx2
      exact hx2
    have hsnd : IsNilpotent x.1.2 := hx.map (amalgamationSnd φ J)
    have hs0 : x.1.2 = 0 := Ideal.mem_bot.mp (hJ ▸ ⟨hsJ, hsnd⟩)
    exact Subtype.ext (Prod.ext hr0 hs0)

end ExtendedIdeal

end PaperLib.RingHom
