module

public import PaperLib.Algebra.Group.MonoidIdeal.Basic
public import Mathlib.GroupTheory.MonoidLocalization.MonoidWithZero

import Mathlib.Algebra.Group.Submonoid.Pointwise

/-!
# Localization of Ideals of Pointed Commutative Monoids

This module develops ideal extension, contraction, and saturation under localization
`Submonoid.LocalizationMap S N` (and `Localization S`) for pointed commutative monoids:

- `PaperLib.MonoidIdeal.locMap`: view a `Submonoid.LocalizationMap S N` (`CommMonoidWithZero`) as a
  pointed monoid homomorphism `M →*₀ N`.
- `PaperLib.MonoidIdeal.locExtend` (`I_S`) and `PaperLib.MonoidIdeal.locContract` (`K^c`):
  extension and contraction of ideals along a localization map.
- `PaperLib.MonoidIdeal.IsSaturated`: `S`-saturation `(I_S)^c = I`, equivalently
  `m * s ∈ I → m ∈ I` for `s ∈ S`.
- Correspondence and spectral preservation theorems:
  `(K^c)_S = K`, `(I ⊓ J)_S = I_S ⊓ J_S`, order isomorphisms between `MonoidIdeal N` and
  `S`-saturated ideals of `M` (both general and proper, plus disjointness from `S` when `0 ∉ S`),
  bijections on irreducible ideals (`IsIrreducible`), preservation of primary ideals disjoint from
  `S`, and the localization criterion for all primary ideals to be irreducible (via
  `nonUnitsIdeal M`, arbitrary prime ideals `P`, and `primeComplSubmonoid hP`).

## Main definitions

- `PaperLib.MonoidIdeal.locMap`, `PaperLib.MonoidIdeal.locExtend`,
  `PaperLib.MonoidIdeal.locContract`, `PaperLib.MonoidIdeal.IsSaturated`,
  `PaperLib.MonoidIdeal.locIdealEquiv`, `PaperLib.MonoidIdeal.locProperIdealEquiv`,
  `PaperLib.MonoidIdeal.locIrreducibleEquiv`, `PaperLib.MonoidIdeal.locProperIrreducibleEquiv`,
  `PaperLib.MonoidIdeal.primeComplSubmonoid`.

## Main results

- `PaperLib.MonoidIdeal.isSaturated_iff_mul_mem`,
  `PaperLib.MonoidIdeal.locExtend_locContract`,
  `PaperLib.MonoidIdeal.locExtend_inf`,
  `PaperLib.MonoidIdeal.isIrreducible_locContract_of_isIrreducible`,
  `PaperLib.MonoidIdeal.isIrreducible_locExtend_iff_of_isSaturated`,
  `PaperLib.MonoidIdeal.IsPrimary.isSaturated_of_disjoint`,
  `PaperLib.MonoidIdeal.IsPrimary.locExtend`,
  `PaperLib.MonoidIdeal.forall_isPrimary_isIrreducible_tfae`.

## References

* [F. Halter-Koch, *Ideal Systems: An Introduction to Multiplicative Ideal
  Theory*][halter_koch_1998] (1998), Marcel Dekker.
* [B. Stenström, *Flatness and localization over monoids*][stenstrom_1971] (1971), Mathematische
  Nachrichten, doi:10.1002/mana.19710480124.
* [A. Geroldinger and F. Halter-Koch, *Non-Unique Factorizations*][geroldinger_halter_koch_2006]
  (2006), Chapman and Hall/CRC, doi:10.1201/9781420003208.
* [P. A. Grillet, *Commutative Semigroups*][grillet_2001] (2001), Kluwer Academic Publishers,
  doi:10.1007/978-1-4757-3389-1.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah_macdonald_1969]
  (1969), Addison-Wesley.
-/

public section

open Set

namespace PaperLib.MonoidIdeal

section Localization

variable {M : Type*} [CommMonoidWithZero M] {S : Submonoid M} {N : Type*} [CommMonoidWithZero N]

/-- View a `Submonoid.LocalizationMap S N` on pointed commutative monoids as a `MonoidWithZeroHom`
`M →*₀ N`. -/
def locMap (f : S.LocalizationMap N) : M →*₀ N where
  toMonoidHom := f.toMonoidHom
  map_zero' := f.map_zero

lemma locMap_def (f : S.LocalizationMap N) :
    locMap f = { toMonoidHom := f.toMonoidHom, map_zero' := f.map_zero } := by rfl

@[simp, grind =]
lemma locMap_apply (f : S.LocalizationMap N) (m : M) : locMap f m = f m := by rfl

/-- Extension `I_S` of an ideal `I : MonoidIdeal M` along a localization map
`f : S.LocalizationMap N`. -/
def locExtend (f : S.LocalizationMap N) (I : MonoidIdeal M) : MonoidIdeal N :=
  I.map (locMap f)

lemma locExtend_def (f : S.LocalizationMap N) (I : MonoidIdeal M) :
    locExtend f I = I.map (locMap f) := by rfl

/-- Contraction `K^c` of an ideal `K : MonoidIdeal N` along a localization map
`f : S.LocalizationMap N`. -/
def locContract (f : S.LocalizationMap N) (K : MonoidIdeal N) : MonoidIdeal M :=
  K.comap (locMap f)

lemma locContract_def (f : S.LocalizationMap N) (K : MonoidIdeal N) :
    locContract f K = K.comap (locMap f) := by rfl

@[simp, grind =]
lemma mem_locContract {f : S.LocalizationMap N} {K : MonoidIdeal N} {m : M} :
    m ∈ locContract f K ↔ f m ∈ K := by
  rw [locContract_def, mem_comap, locMap_apply]

/-- Characterization of membership in `locExtend f I`: `z ∈ I_S` iff there exist `i ∈ I` and
`s : S` such that `z = f.mk' i s` (equivalently `z * f s = f i`). -/
lemma mem_locExtend_iff {f : S.LocalizationMap N} {I : MonoidIdeal M} {z : N} :
    z ∈ locExtend f I ↔ ∃ i ∈ I, ∃ s : S, z * f s = f i := by
  rw [locExtend_def, mem_map_iff]
  constructor
  · rintro ⟨i, hi, n, hn⟩
    obtain ⟨m, s, hms⟩ := f.mk'_surjective n
    refine ⟨i * m, I.mul_mem_right hi m, s, ?_⟩
    calc z * f s = (f i * n) * f s := by rw [← hn, locMap_apply]
      _ = f i * (n * f s) := mul_assoc _ _ _
      _ = f i * (f.mk' m s * f s) := by rw [hms]
      _ = f i * f m := by rw [f.mk'_spec]
      _ = f (i * m) := (map_mul f.toMonoidHom i m).symm
  · rintro ⟨i, hi, s, hzs⟩
    refine ⟨i, hi, f.mk' 1 s, ?_⟩
    have h1 : (locMap f) i * f.mk' 1 s = f.mk' i s := by
      rw [locMap_apply, ← f.mk'_one i, ← f.mk'_mul, mul_one, one_mul]
    rw [h1]
    exact (f.eq_mk'_iff_mul_eq.mpr hzs).symm

lemma mk'_mem_locExtend_iff {f : S.LocalizationMap N} {I : MonoidIdeal M} {m : M} {s : S} :
    f.mk' m s ∈ locExtend f I ↔ ∃ u : S, (u : M) * m ∈ I := by
  rw [mem_locExtend_iff]
  constructor
  · rintro ⟨i, hi, t, h⟩
    have h1 : f.mk' m s * f t = f i := h
    have h2 : f m * f t = f i * f s := by
      calc f m * f t = (f.mk' m s * f s) * f t := by rw [f.mk'_spec]
        _ = (f.mk' m s * f t) * f s := mul_right_comm _ _ _
        _ = f i * f s := by rw [h1]
    have h3 : f (m * t) = f (i * s) := by simpa only [map_mul] using h2
    obtain ⟨u, hu⟩ := f.exists_of_eq h3
    refine ⟨u * t, ?_⟩
    have hmem : (u : M) * (i * s) ∈ I := I.mul_mem_left u (I.mul_mem_right hi s)
    have heq : ((u * t : S) : M) * m = (u : M) * (i * s) := by
      simp only [Submonoid.coe_mul]
      calc ((u : M) * (t : M)) * m = (u : M) * (m * (t : M)) := by ac_rfl
        _ = (u : M) * (i * (s : M)) := hu
    exact heq ▸ hmem
  · rintro ⟨u, hu⟩
    refine ⟨(u : M) * m, hu, u * s, ?_⟩
    simp only [Submonoid.coe_mul, map_mul]
    calc f.mk' m s * (f u * f s) = (f.mk' m s * f s) * f u := by ac_rfl
      _ = f m * f u := by rw [f.mk'_spec]
      _ = f u * f m := mul_comm _ _

lemma locExtend_mono (f : S.LocalizationMap N) {I₁ I₂ : MonoidIdeal M} (h : I₁ ≤ I₂) :
    locExtend f I₁ ≤ locExtend f I₂ :=
  map_mono (locMap f) h

lemma locContract_mono (f : S.LocalizationMap N) {K₁ K₂ : MonoidIdeal N} (h : K₁ ≤ K₂) :
    locContract f K₁ ≤ locContract f K₂ :=
  comap_mono (locMap f) h

/-- Contracting and then extending recovers any ideal of the localization: `(K^c)_S = K`. -/
@[simp]
theorem locExtend_locContract (f : S.LocalizationMap N) (K : MonoidIdeal N) :
    locExtend f (locContract f K) = K := by
  refine le_antisymm (map_comap_le (locMap f) K) fun z hz ↦ ?_
  obtain ⟨m, s, rfl⟩ := f.mk'_surjective z
  have hm : m ∈ locContract f K := by
    rw [mem_locContract]
    have hmul : f m = f.mk' m s * f s := (f.mk'_spec m s).symm
    exact hmul ▸ K.mul_mem_right hz (f s)
  refine mem_locExtend_iff.mpr ⟨m, hm, s, ?_⟩
  exact f.mk'_spec m s

/-- An ideal `I` of `M` is *`S`-saturated* along `f` if `(I_S)^c = I`. -/
def IsSaturated (f : S.LocalizationMap N) (I : MonoidIdeal M) : Prop :=
  locContract f (locExtend f I) = I

lemma isSaturated_def (f : S.LocalizationMap N) (I : MonoidIdeal M) :
    IsSaturated f I = (locContract f (locExtend f I) = I) := by rfl

@[simp, grind =]
lemma isSaturated_iff {f : S.LocalizationMap N} {I : MonoidIdeal M} :
    IsSaturated f I ↔ locContract f (locExtend f I) = I := by rfl

/-- Elementwise criterion for `S`-saturation: `(I_S)^c = I` iff `u * m ∈ I → m ∈ I` for all
`u ∈ S` and `m ∈ M`. -/
lemma isSaturated_iff_mul_mem {f : S.LocalizationMap N} {I : MonoidIdeal M} :
    IsSaturated f I ↔ ∀ m : M, ∀ u : S, (u : M) * m ∈ I → m ∈ I := by
  rw [isSaturated_iff, le_antisymm_iff]
  constructor
  · intro h m u hu
    apply h.1
    rw [SetLike.mem_coe, mem_locContract, ← f.mk'_one m]
    exact mk'_mem_locExtend_iff.mpr ⟨u, hu⟩
  · intro h
    refine ⟨fun m hm ↦ ?_, le_comap_map (locMap f) I⟩
    rw [SetLike.mem_coe, mem_locContract, ← f.mk'_one m, mk'_mem_locExtend_iff] at hm
    obtain ⟨u, hu⟩ := hm
    exact h m u hu

/-- Every contracted ideal `K^c` is `S`-saturated. -/
lemma isSaturated_locContract (f : S.LocalizationMap N) (K : MonoidIdeal N) :
    IsSaturated f (locContract f K) := by
  rw [isSaturated_iff, locExtend_locContract]

/-- Extension of ideals along a localization commutes with binary intersections:
`(I ⊓ J)_S = I_S ⊓ J_S`. -/
@[simp]
theorem locExtend_inf (f : S.LocalizationMap N) (I J : MonoidIdeal M) :
    locExtend f (I ⊓ J) = locExtend f I ⊓ locExtend f J := by
  refine le_antisymm (le_inf (locExtend_mono f inf_le_left) (locExtend_mono f inf_le_right)) ?_
  intro z ⟨hzI, hzJ⟩
  obtain ⟨i, hi, s, hzs⟩ := mem_locExtend_iff.mp hzI
  obtain ⟨j, hj, t, hzt⟩ := mem_locExtend_iff.mp hzJ
  have h1 : f ((t : M) * i) = f ((s : M) * j) := by
    simp only [map_mul]
    calc f t * f i = f t * (z * f s) := by rw [hzs]
      _ = f s * (z * f t) := by ac_rfl
      _ = f s * f j := by rw [hzt]
  obtain ⟨u, hu⟩ := f.exists_of_eq h1
  have hmem : (u : M) * ((t : M) * i) ∈ I ⊓ J := by
    refine ⟨I.mul_mem_left (u : M) (I.mul_mem_left (t : M) hi), ?_⟩
    rw [hu]
    exact J.mul_mem_left (u : M) (J.mul_mem_left (s : M) hj)
  refine mem_locExtend_iff.mpr ⟨_, hmem, u * t * s, ?_⟩
  simp only [Submonoid.coe_mul, map_mul]
  calc z * (f u * f t * f s) = f u * f t * (z * f s) := by ac_rfl
    _ = f u * (f t * f i) := by rw [hzs]; ac_rfl

/-- Contraction of a proper ideal of `N` is proper in `M` and disjoint from `S`. -/
lemma IsProper.locContract {f : S.LocalizationMap N} {K : MonoidIdeal N} (hK : K.IsProper) :
    (locContract f K).IsProper ∧ Disjoint (locContract f K : Set M) S := by
  refine ⟨isProper_iff_one_notMem.mpr ?_, Set.disjoint_left.mpr fun s hsK hsS ↦ ?_⟩
  · simpa only [mem_locContract, Submonoid.LocalizationMap.toMonoidHom_apply, map_one] using
      isProper_iff_one_notMem.mp hK
  · have hunit : IsUnit (f s) := f.map_units ⟨s, hsS⟩
    have htop : span ({f s} : Set N) = ⊤ := span_singleton_eq_top_iff.mpr hunit
    have hle : span ({f s} : Set N) ≤ K := span_singleton_le_iff_mem.mpr (mem_locContract.mp hsK)
    rw [htop] at hle
    exact hK (top_unique hle)

/-- Extension of a saturated ideal is proper iff the ideal is proper (in particular, no `0 ∉ S`
assumption is needed for the equivalence because if `0 ∈ S` then `N` is trivial and `⊤` is the
only ideal of `N`, matching `M` when `I` is saturated). -/
lemma isProper_locExtend_iff {f : S.LocalizationMap N} {I : MonoidIdeal M}
    (hsat : IsSaturated f I) : (locExtend f I).IsProper ↔ I.IsProper := by
  constructor
  · intro h htop
    apply h
    rw [htop]
    refine top_unique fun z _ ↦ ?_
    obtain ⟨m, s, rfl⟩ := f.mk'_surjective z
    exact mem_locExtend_iff.mpr ⟨m, mem_top, s, f.mk'_spec m s⟩
  · intro hI htop
    have h1 : (1 : M) ∈ locContract f (locExtend f I) := by
      rw [mem_locContract, htop]
      exact mem_top
    rw [hsat] at h1
    exact isProper_iff_one_notMem.mp hI h1

/-- When `0 ∉ S`, extension of a proper `S`-saturated ideal is proper in `N`.
See `isProper_locExtend_iff` for the unconditional equivalence. -/
lemma isProper_locExtend_of_isSaturated {f : S.LocalizationMap N} {I : MonoidIdeal M}
    (h0 : (0 : M) ∉ S) (hsat : IsSaturated f I) (hI : I.IsProper) :
    (locExtend f I).IsProper :=
  have _ := h0
  (isProper_locExtend_iff hsat).mpr hI

/-- Order isomorphism between `MonoidIdeal N` and `S`-saturated ideals of `M`. -/
def locIdealEquiv (f : S.LocalizationMap N) :
    MonoidIdeal N ≃o {I : MonoidIdeal M // IsSaturated f I} where
  toFun K := ⟨locContract f K, isSaturated_locContract f K⟩
  invFun I := locExtend f I.1
  left_inv K := locExtend_locContract f K
  right_inv I := Subtype.ext I.2
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ locContract_mono f h⟩
    calc K₁ = locExtend f (locContract f K₁) := (locExtend_locContract f K₁).symm
      _ ≤ locExtend f (locContract f K₂) := locExtend_mono f h
      _ = K₂ := locExtend_locContract f K₂

@[simp, grind =]
lemma locIdealEquiv_apply (f : S.LocalizationMap N) (K : MonoidIdeal N) :
    (locIdealEquiv f K).1 = locContract f K := by rfl

@[simp, grind =]
lemma locIdealEquiv_symm_apply (f : S.LocalizationMap N)
    (I : {I : MonoidIdeal M // IsSaturated f I}) :
    (locIdealEquiv f).symm I = locExtend f I.1 := by rfl

/-- Order isomorphism between proper ideals of `N` and proper `S`-saturated ideals of `M`. -/
def locProperIdealEquiv (f : S.LocalizationMap N) :
    {K : MonoidIdeal N // K.IsProper} ≃o
      {I : MonoidIdeal M // I.IsProper ∧ IsSaturated f I} where
  toFun K := ⟨locContract f K.1, K.2.locContract.1, isSaturated_locContract f K.1⟩
  invFun I := ⟨locExtend f I.1, (isProper_locExtend_iff I.2.2).mpr I.2.1⟩
  left_inv K := Subtype.ext (locExtend_locContract f K.1)
  right_inv I := Subtype.ext I.2.2
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ locContract_mono f h⟩
    calc K₁.1 = locExtend f (locContract f K₁.1) := (locExtend_locContract f K₁.1).symm
      _ ≤ locExtend f (locContract f K₂.1) := locExtend_mono f h
      _ = K₂.1 := locExtend_locContract f K₂.1

@[simp, grind =]
lemma locProperIdealEquiv_apply (f : S.LocalizationMap N)
    (K : {K : MonoidIdeal N // K.IsProper}) :
    (locProperIdealEquiv f K).1 = locContract f K.1 := by rfl

@[simp, grind =]
lemma locProperIdealEquiv_symm_apply (f : S.LocalizationMap N)
    (I : {I : MonoidIdeal M // I.IsProper ∧ IsSaturated f I}) :
    ((locProperIdealEquiv f).symm I).1 = locExtend f I.1 := by rfl

/-- When `K` is an irreducible ideal of `N`, its contraction `K^c` is irreducible in `M`. -/
theorem isIrreducible_locContract_of_isIrreducible (f : S.LocalizationMap N)
    {K : MonoidIdeal N} (hK : K.IsIrreducible) : (locContract f K).IsIrreducible := by
  rw [isIrreducible_iff_isStronglyIrreducible] at hK ⊢
  intro A B hAB
  have hAB' : locExtend f A ⊓ locExtend f B ≤ K := by
    rw [← locExtend_inf, ← locExtend_locContract f K]
    exact locExtend_mono f hAB
  rcases hK _ _ hAB' with hA | hB
  · exact Or.inl ((le_comap_map (locMap f) A).trans (locContract_mono f hA))
  · exact Or.inr ((le_comap_map (locMap f) B).trans (locContract_mono f hB))

/-- Extension of an `S`-saturated irreducible ideal is irreducible in `N`. -/
theorem isIrreducible_locExtend_of_isSaturated (f : S.LocalizationMap N) {I : MonoidIdeal M}
    (hsat : IsSaturated f I) (hI : I.IsIrreducible) : (locExtend f I).IsIrreducible := by
  rw [isIrreducible_iff_isStronglyIrreducible] at hI ⊢
  intro A B hAB
  have hAB' : locContract f A ⊓ locContract f B ≤ I := by
    rw [← hsat, locContract_def, locContract_def, locContract_def, ← comap_inf]
    exact locContract_mono f hAB
  rcases hI _ _ hAB' with hA | hB
  · left
    calc A = locExtend f (locContract f A) := (locExtend_locContract f A).symm
      _ ≤ locExtend f I := locExtend_mono f hA
  · right
    calc B = locExtend f (locContract f B) := (locExtend_locContract f B).symm
      _ ≤ locExtend f I := locExtend_mono f hB

/-- Equivalence characterizing irreducibility of `I_S` for an `S`-saturated ideal `I`. -/
theorem isIrreducible_locExtend_iff_of_isSaturated (f : S.LocalizationMap N) {I : MonoidIdeal M}
    (hsat : IsSaturated f I) : (locExtend f I).IsIrreducible ↔ I.IsIrreducible :=
  ⟨fun h ↦ hsat ▸ isIrreducible_locContract_of_isIrreducible f h,
   fun h ↦ isIrreducible_locExtend_of_isSaturated f hsat h⟩

/-- Bijection between irreducible ideals of `N` and `S`-saturated irreducible ideals of `M`. -/
def locIrreducibleEquiv (f : S.LocalizationMap N) :
    {K : MonoidIdeal N // K.IsIrreducible} ≃
      {I : MonoidIdeal M // I.IsIrreducible ∧ IsSaturated f I} where
  toFun K := ⟨locContract f K.1,
    isIrreducible_locContract_of_isIrreducible f K.2, isSaturated_locContract f K.1⟩
  invFun I := ⟨locExtend f I.1, isIrreducible_locExtend_of_isSaturated f I.2.2 I.2.1⟩
  left_inv K := Subtype.ext (locExtend_locContract f K.1)
  right_inv I := Subtype.ext I.2.2

@[simp, grind =]
lemma locIrreducibleEquiv_apply (f : S.LocalizationMap N)
    (K : {K : MonoidIdeal N // K.IsIrreducible}) :
    (locIrreducibleEquiv f K).1 = locContract f K.1 := by rfl

@[simp, grind =]
lemma locIrreducibleEquiv_symm_apply (f : S.LocalizationMap N)
    (I : {I : MonoidIdeal M // I.IsIrreducible ∧ IsSaturated f I}) :
    ((locIrreducibleEquiv f).symm I).1 = locExtend f I.1 := by rfl

/-- Bijection between proper irreducible ideals of `N` and proper `S`-saturated irreducible
ideals of `M`. -/
def locProperIrreducibleEquiv (f : S.LocalizationMap N) :
    {K : MonoidIdeal N // K.IsProper ∧ K.IsIrreducible} ≃
      {I : MonoidIdeal M // I.IsProper ∧ I.IsIrreducible ∧ IsSaturated f I} where
  toFun K := ⟨locContract f K.1, K.2.1.locContract.1,
    isIrreducible_locContract_of_isIrreducible f K.2.2, isSaturated_locContract f K.1⟩
  invFun I := ⟨locExtend f I.1, (isProper_locExtend_iff I.2.2.2).mpr I.2.1,
    isIrreducible_locExtend_of_isSaturated f I.2.2.2 I.2.2.1⟩
  left_inv K := Subtype.ext (locExtend_locContract f K.1)
  right_inv I := Subtype.ext I.2.2.2

@[simp, grind =]
lemma locProperIrreducibleEquiv_apply (f : S.LocalizationMap N)
    (K : {K : MonoidIdeal N // K.IsProper ∧ K.IsIrreducible}) :
    (locProperIrreducibleEquiv f K).1 = locContract f K.1 := by rfl

@[simp, grind =]
lemma locProperIrreducibleEquiv_symm_apply (f : S.LocalizationMap N)
    (I : {I : MonoidIdeal M // I.IsProper ∧ I.IsIrreducible ∧ IsSaturated f I}) :
    ((locProperIrreducibleEquiv f).symm I).1 = locExtend f I.1 := by rfl

/-- Contraction of a primary ideal of `N` is primary in `M` (and disjoint from `S`). -/
lemma IsPrimary.locContract (f : S.LocalizationMap N) {K : MonoidIdeal N} (hK : K.IsPrimary) :
    (locContract f K).IsPrimary ∧ Disjoint (locContract f K : Set M) S :=
  ⟨hK.comap, hK.1.locContract.2⟩

/-- A primary ideal disjoint from `S` is automatically `S`-saturated. -/
lemma IsPrimary.isSaturated_of_disjoint (f : S.LocalizationMap N) {I : MonoidIdeal M}
    (hI : I.IsPrimary) (hdisj : Disjoint (I : Set M) S) : IsSaturated f I := by
  rw [isSaturated_iff_mul_mem]
  intro m u hum
  rcases hI.2 m u (by rwa [mul_comm]) with hm | ⟨k, _, huk⟩
  · exact hm
  · exact absurd huk (Set.disjoint_left.mp hdisj |>.mt (not_not.mpr (S.pow_mem u.2 k)))

/-- Extension of a primary ideal disjoint from `S` is primary in `N`. -/
lemma IsPrimary.locExtend (f : S.LocalizationMap N) {I : MonoidIdeal M} (hI : I.IsPrimary)
    (hdisj : Disjoint (I : Set M) S) : (locExtend f I).IsPrimary := by
  have hsat : IsSaturated f I := hI.isSaturated_of_disjoint f hdisj
  refine ⟨(isProper_locExtend_iff hsat).mpr hI.1, fun z₁ z₂ hz ↦ ?_⟩
  obtain ⟨a, s, rfl⟩ := f.mk'_surjective z₁
  obtain ⟨b, t, rfl⟩ := f.mk'_surjective z₂
  have hmul : f.mk' (a * b) (s * t) ∈ MonoidIdeal.locExtend f I := by
    rwa [f.mk'_mul]
  obtain ⟨u, hu⟩ := mk'_mem_locExtend_iff.mp hmul
  have hmem : a * (b * (u : M)) ∈ I := by
    rwa [show a * (b * (u : M)) = (u : M) * (a * b) by ac_rfl]
  rcases hI.2 a (b * (u : M)) hmem with ha | ⟨k, hk, hbuk⟩
  · left
    exact mk'_mem_locExtend_iff.mpr ⟨1, by simpa using ha⟩
  · right
    refine ⟨k, hk, ?_⟩
    have hpow : ∀ n : ℕ, (f.mk' b t) ^ n = f.mk' (b ^ n) (t ^ n) := by
      intro n
      induction n with
      | zero => simp [f.mk'_one]
      | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, f.mk'_mul]
    rw [hpow k]
    refine mk'_mem_locExtend_iff.mpr ⟨u ^ k, ?_⟩
    have heq : ((u ^ k : S) : M) * b ^ k = (b * (u : M)) ^ k := by
      simp only [SubmonoidClass.coe_pow]
      rw [mul_pow, mul_comm]
    exact heq ▸ hbuk

/-- If `I` is primary and irreducible with `Disjoint (I : Set M) S`, then `I_S` is irreducible and
primary in `N`. -/
lemma isIrreducible_and_isPrimary_locExtend (f : S.LocalizationMap N) {I : MonoidIdeal M}
    (hIirr : I.IsIrreducible) (hIprim : I.IsPrimary) (hdisj : Disjoint (I : Set M) S) :
    (locExtend f I).IsIrreducible ∧ (locExtend f I).IsPrimary :=
  ⟨isIrreducible_locExtend_of_isSaturated f (hIprim.isSaturated_of_disjoint f hdisj) hIirr,
   hIprim.locExtend f hdisj⟩

/-- The prime complement `S = Pᶜ` of a prime ideal `P` as a `Submonoid M`. -/
def primeComplSubmonoid {P : MonoidIdeal M} (hP : P.IsPrime) : Submonoid M where
  carrier := (P : Set M)ᶜ
  one_mem' := isProper_iff_one_notMem.mp hP.1
  mul_mem' {a b} ha hb hab := (hP.2 a b hab).elim ha hb

/-- Definitional unfolding of `MonoidIdeal.primeComplSubmonoid`. -/
lemma primeComplSubmonoid_def {P : MonoidIdeal M} (hP : P.IsPrime) :
    primeComplSubmonoid hP =
      { carrier := (P : Set M)ᶜ
        one_mem' := isProper_iff_one_notMem.mp hP.1
        mul_mem' := fun {a b} ha hb hab ↦ (hP.2 a b hab).elim ha hb } := by rfl

@[simp, grind =]
lemma mem_primeComplSubmonoid {P : MonoidIdeal M} (hP : P.IsPrime) {x : M} :
    x ∈ primeComplSubmonoid hP ↔ x ∉ P := by rfl

/-- Every ideal contained in `P` is disjoint from `primeComplSubmonoid hP`. -/
lemma disjoint_primeComplSubmonoid_of_le {I P : MonoidIdeal M} (hP : P.IsPrime) (hIP : I ≤ P) :
    Disjoint (I : Set M) (primeComplSubmonoid hP : Set M) :=
  Set.disjoint_compl_right_iff_subset.mpr hIP

/-- Localization criterion for every primary ideal of `M` to be irreducible: in a nontrivial
pointed commutative monoid `M` with unique maximal ideal `m = nonUnitsIdeal M`, the following are
equivalent:
1. Every primary ideal of `Localization (primeComplSubmonoid nonUnitsIdeal_isMaximal.isPrime)` is
   irreducible.
2. Every primary ideal of `M` is irreducible.
3. For every prime ideal `P` of `M`, every primary ideal of
   `Localization (primeComplSubmonoid hP)` is irreducible. -/
theorem forall_isPrimary_isIrreducible_tfae [Nontrivial M] :
    List.TFAE
      [∀ K : MonoidIdeal
          (Localization (primeComplSubmonoid (nonUnitsIdeal_isMaximal (M := M)).isPrime)),
        K.IsPrimary → K.IsIrreducible,
       ∀ I : MonoidIdeal M, I.IsPrimary → I.IsIrreducible,
       ∀ (P : MonoidIdeal M) (hP : P.IsPrime)
        (K : MonoidIdeal (Localization (primeComplSubmonoid hP))),
        K.IsPrimary → K.IsIrreducible] := by
  tfae_have 1 → 2 := by
    intro hloc I hI
    have hIle : I ≤ nonUnitsIdeal M := le_nonUnitsIdeal_of_isProper hI.1
    have hdisj :
        Disjoint (I : Set M)
          (primeComplSubmonoid (nonUnitsIdeal_isMaximal (M := M)).isPrime : Set M) :=
      disjoint_primeComplSubmonoid_of_le _ hIle
    let f := Localization.monoidOf (primeComplSubmonoid (nonUnitsIdeal_isMaximal (M := M)).isPrime)
    have hprim : (locExtend f I).IsPrimary := hI.locExtend f hdisj
    have hirr : (locExtend f I).IsIrreducible := hloc _ hprim
    have hsat : IsSaturated f I := hI.isSaturated_of_disjoint f hdisj
    exact (isIrreducible_locExtend_iff_of_isSaturated f hsat).mp hirr
  tfae_have 2 → 3 := by
    intro hM P hP K hK
    let f := Localization.monoidOf (primeComplSubmonoid hP)
    have hKc_prim : (locContract f K).IsPrimary := (hK.locContract f).1
    have hKc_irr : (locContract f K).IsIrreducible := hM _ hKc_prim
    have hsat : IsSaturated f (locContract f K) := isSaturated_locContract f K
    have hirr : (locExtend f (locContract f K)).IsIrreducible :=
      isIrreducible_locExtend_of_isSaturated f hsat hKc_irr
    rwa [locExtend_locContract] at hirr
  tfae_have 3 → 1 := by
    intro hP K hK
    exact hP (nonUnitsIdeal M) nonUnitsIdeal_isMaximal.isPrime K hK
  tfae_finish

end Localization

end PaperLib.MonoidIdeal
