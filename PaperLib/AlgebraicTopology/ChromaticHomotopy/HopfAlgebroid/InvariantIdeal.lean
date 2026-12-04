module

public import TauCeti.RingTheory.FormalGroup.CoordinateChange.HopfAlgebroid
public import TauCeti.RingTheory.FormalGroup.LazardRing.Indecomposable

import PaperLib.RingTheory.FormalGroup.Landweber
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Invariant Ideals of the Coordinate-Change Hopf Algebroid

Let `(L, Γ) = (LazardRing, MvPolynomial ℕ+ LazardRing)` be the strict coordinate-change Hopf
algebroid corepresenting one-dimensional commutative formal group laws and strict coordinate
changes, with left unit `η_L = MvPolynomial.C`, right unit `η_R = rightUnit`, counit `ε = counit`,
coproduct `Δ = coproduct`, and conjugation `c = conjugation`.

This module develops invariant ideals `I ⊴ L` (`IsHopfInvariantIdeal I`, defined by
`I.map rightUnit = I.map MvPolynomial.C`) and their quotient Hopf algebroids
`(L ⧸ I, Γ ⧸ extendedIdeal I)`: one-sided and conjugation characterizations, retraction identities,
strict-isomorphism transport, lattice/product/power/radical closure, Landweber height invariance
versus non-invariance of `augmentationIdeal`, and the descended quotient Hopf-algebroid structure
and universal property.

## Main declarations

- `PaperLib.LazardRing.IsHopfInvariantIdeal`, `PaperLib.LazardRing.extendedIdeal`,
  `PaperLib.LazardRing.mem_extendedIdeal_iff`, `PaperLib.LazardRing.isHopfInvariantIdeal_tfae`.
- `PaperLib.LazardRing.map_lift_eq_of_strictIso`,
  `PaperLib.LazardRing.le_ker_lift_iff_of_strictIso`.
- `PaperLib.LazardRing.instIsHopfInvariantIdealBot`,
  `PaperLib.LazardRing.instIsHopfInvariantIdealTop`,
  `PaperLib.LazardRing.instIsHopfInvariantIdealSup`,
  `PaperLib.LazardRing.isHopfInvariantIdeal_iSup`,
  `PaperLib.LazardRing.instIsHopfInvariantIdealMul`,
  `PaperLib.LazardRing.instIsHopfInvariantIdealPow`,
  `PaperLib.LazardRing.instIsHopfInvariantIdealInf`,
  `PaperLib.LazardRing.instIsHopfInvariantIdealRadical`.
- `PaperLib.LazardRing.instIsHopfInvariantIdealHeightIdeal`,
  `PaperLib.LazardRing.isPrime_ne_bot_ne_top_heightIdeal`,
  `PaperLib.LazardRing.isPrime_ne_bot_ne_top_span_natCast`,
  `PaperLib.LazardRing.not_isHopfInvariantIdeal_augmentationIdeal`.
- `PaperLib.LazardRing.quotientLeftUnit`, `PaperLib.LazardRing.quotientRightUnit`,
  `PaperLib.LazardRing.quotientCounit`, `PaperLib.LazardRing.quotientConjugation`,
  `PaperLib.LazardRing.quotientExtendedIdealRingEquiv`, `PaperLib.LazardRing.quotientRightFactor`,
  `PaperLib.LazardRing.quotientTensorLift`, `PaperLib.LazardRing.quotientCoproduct`,
  `PaperLib.LazardRing.quotientCoproduct_coassoc`,
  `PaperLib.LazardRing.quotientCoordinateChangeLift`.

## References

* J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press, 1974.
* P. S. Landweber, *Invariant regular ideals in Brown-Peterson homology*, Duke Math. J. **42**
  (1975), 499--505, doi:10.1215/s0012-7094-75-04247-7.
* P. S. Landweber, *Homological properties of comodules over $MU_*(MU)$ and $BP_*(BP)$*,
  Amer. J. Math. **98** (1976), 591--610, doi:10.2307/2373808.
* M. Hazewinkel, *Formal Groups and Applications*, Academic Press, 1978, ISBN 0-12-335150-2.
* D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea
  Publishing, 2003 (orig. 1986), doi:10.1090/chel/347.
-/
public section

noncomputable section

namespace PaperLib.LazardRing

open TauCeti TauCeti.LazardRing MvPolynomial

/-! ### 1. Invariant ideals and extended coordinate ideals -/

/-- An ideal `I` of `LazardRing` is **invariant** for the strict coordinate-change Hopf algebroid
`(L, L[b₁, b₂, …])` if its extensions along `rightUnit` and `MvPolynomial.C` coincide in
`MvPolynomial ℕ+ LazardRing`. -/
class IsHopfInvariantIdeal (I : Ideal LazardRing) : Prop where
  /-- Equality of right-unit and left-unit ideal extensions in `MvPolynomial ℕ+ LazardRing`. -/
  map_rightUnit_eq_map_C : I.map rightUnit = I.map MvPolynomial.C

/-- Equivalence between `IsHopfInvariantIdeal I` and `I.map rightUnit = I.map MvPolynomial.C`. -/
@[grind =]
theorem isHopfInvariantIdeal_iff {I : Ideal LazardRing} :
    IsHopfInvariantIdeal I ↔ I.map rightUnit = I.map MvPolynomial.C :=
  ⟨fun h ↦ h.map_rightUnit_eq_map_C, fun h ↦ ⟨h⟩⟩

/-- The **extended coordinate ideal** `I Γ = η_L(I) Γ` in `MvPolynomial ℕ+ LazardRing` generated
by the image of `I : Ideal LazardRing` along the left unit `MvPolynomial.C`. -/
def extendedIdeal (I : Ideal LazardRing) : Ideal (MvPolynomial ℕ+ LazardRing) :=
  I.map MvPolynomial.C

/-- Unfold `extendedIdeal` as `I.map MvPolynomial.C`. -/
theorem extendedIdeal_def (I : Ideal LazardRing) :
    extendedIdeal I = I.map MvPolynomial.C := by rw [extendedIdeal]

/-- A polynomial `p ∈ L[b₁, b₂, …]` belongs to `extendedIdeal I` if and only if every coefficient
of `p` belongs to `I`. -/
@[grind =]
theorem mem_extendedIdeal_iff {I : Ideal LazardRing} {p : MvPolynomial ℕ+ LazardRing} :
    p ∈ extendedIdeal I ↔ ∀ m : ℕ+ →₀ ℕ, p.coeff m ∈ I := by
  rw [extendedIdeal_def, MvPolynomial.mem_map_C_iff]

/-- For an invariant ideal `I`, the extension along `rightUnit` equals `extendedIdeal I`. -/
theorem map_rightUnit_eq_extendedIdeal (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    I.map rightUnit = extendedIdeal I := by
  rw [extendedIdeal_def, IsHopfInvariantIdeal.map_rightUnit_eq_map_C]

/-- Extending `I` along `C` and applying conjugation `c` yields the extension along `rightUnit`. -/
theorem map_conjugation_extendedIdeal (I : Ideal LazardRing) :
    (extendedIdeal I).map conjugation = I.map rightUnit := by
  rw [extendedIdeal_def, Ideal.map_map, conjugation_comp_C]

/-- Extending `I` along `rightUnit` and applying conjugation `c` yields `extendedIdeal I`. -/
theorem map_conjugation_map_rightUnit (I : Ideal LazardRing) :
    (I.map rightUnit).map conjugation = extendedIdeal I := by
  rw [extendedIdeal_def, Ideal.map_map, conjugation_comp_rightUnit]

/-! ### 2. Conjugation characterizations, retraction identities, and isomorphism transport -/

/-- One-sided right-to-left inclusion characterization of `IsHopfInvariantIdeal`. -/
theorem isHopfInvariantIdeal_iff_map_rightUnit_le {I : Ideal LazardRing} :
    IsHopfInvariantIdeal I ↔ I.map rightUnit ≤ I.map MvPolynomial.C := by
  rw [isHopfInvariantIdeal_iff]
  refine ⟨le_of_eq, fun h ↦ le_antisymm h ?_⟩
  calc
    I.map MvPolynomial.C = (I.map rightUnit).map conjugation := by
      rw [Ideal.map_map, conjugation_comp_rightUnit]
    _ ≤ (I.map MvPolynomial.C).map conjugation := Ideal.map_mono h
    _ = I.map rightUnit := by rw [Ideal.map_map, conjugation_comp_C]

/-- One-sided left-to-right inclusion characterization of `IsHopfInvariantIdeal`. -/
theorem isHopfInvariantIdeal_iff_map_C_le {I : Ideal LazardRing} :
    IsHopfInvariantIdeal I ↔ I.map MvPolynomial.C ≤ I.map rightUnit := by
  rw [isHopfInvariantIdeal_iff]
  refine ⟨ge_of_eq, fun h ↦ le_antisymm ?_ h⟩
  calc
    I.map rightUnit = (I.map MvPolynomial.C).map conjugation := by
      rw [Ideal.map_map, conjugation_comp_C]
    _ ≤ (I.map rightUnit).map conjugation := Ideal.map_mono h
    _ = I.map MvPolynomial.C := by rw [Ideal.map_map, conjugation_comp_rightUnit]

/-- Conjugation-stability characterization of `IsHopfInvariantIdeal` on `extendedIdeal I`. -/
theorem isHopfInvariantIdeal_iff_map_conjugation_extendedIdeal {I : Ideal LazardRing} :
    IsHopfInvariantIdeal I ↔ (extendedIdeal I).map conjugation = extendedIdeal I := by
  rw [isHopfInvariantIdeal_iff, map_conjugation_extendedIdeal, extendedIdeal_def]

/-- **Four-way characterization of Hopf-invariant ideals**: equality of left and right extensions,
either one-sided inclusion, and stability of `extendedIdeal I` under `conjugation` are equivalent.
-/
theorem isHopfInvariantIdeal_tfae (I : Ideal LazardRing) :
    [IsHopfInvariantIdeal I,
      I.map rightUnit ≤ I.map MvPolynomial.C,
      I.map MvPolynomial.C ≤ I.map rightUnit,
      (extendedIdeal I).map conjugation = extendedIdeal I].TFAE := by
  tfae_have 1 ↔ 2 := isHopfInvariantIdeal_iff_map_rightUnit_le
  tfae_have 1 ↔ 3 := isHopfInvariantIdeal_iff_map_C_le
  tfae_have 1 ↔ 4 := isHopfInvariantIdeal_iff_map_conjugation_extendedIdeal
  tfae_finish

/-- Pulling back `extendedIdeal I` along the left unit `MvPolynomial.C` recovers `I`. -/
@[simp, grind =]
theorem comap_C_extendedIdeal (I : Ideal LazardRing) :
    (extendedIdeal I).comap MvPolynomial.C = I := by
  ext x
  simp only [Ideal.mem_comap, mem_extendedIdeal_iff, MvPolynomial.coeff_C]
  exact ⟨fun h ↦ by simpa using h 0, fun hx m ↦ by split_ifs <;> simp [hx]⟩

/-- A constant polynomial `MvPolynomial.C x` lies in `extendedIdeal I` if and only if `x ∈ I`. -/
@[simp, grind =]
theorem C_mem_extendedIdeal_iff {I : Ideal LazardRing} {x : LazardRing} :
    MvPolynomial.C x ∈ extendedIdeal I ↔ x ∈ I := by
  rw [← Ideal.mem_comap, comap_C_extendedIdeal]

/-- Pushing `extendedIdeal I` forward along `counit` recovers `I` for every ideal `I`. -/
@[simp, grind =]
theorem map_counit_extendedIdeal (I : Ideal LazardRing) :
    (extendedIdeal I).map counit = I := by
  rw [extendedIdeal_def, Ideal.map_map, counit_comp_C, Ideal.map_id]

private lemma counit_rightUnit (x : LazardRing) : counit (rightUnit x) = x :=
  RingHom.congr_fun counit_comp_rightUnit x

/-- For an invariant ideal `I` and `x : LazardRing`, `rightUnit x` lies in `extendedIdeal I` if
and only if `x ∈ I`. -/
@[simp, grind =]
theorem rightUnit_mem_extendedIdeal_iff {I : Ideal LazardRing} [IsHopfInvariantIdeal I]
    {x : LazardRing} :
    rightUnit x ∈ extendedIdeal I ↔ x ∈ I := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hc : counit (rightUnit x) ∈ (extendedIdeal I).map counit :=
      Ideal.mem_map_of_mem counit hx
    rwa [counit_rightUnit, map_counit_extendedIdeal] at hc
  · rw [← map_rightUnit_eq_extendedIdeal I]
    exact Ideal.mem_map_of_mem rightUnit hx

/-- For an invariant ideal `I`, pulling back `extendedIdeal I` along `rightUnit` recovers `I`. -/
@[simp, grind =]
theorem comap_rightUnit_extendedIdeal (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    (extendedIdeal I).comap rightUnit = I := by
  ext x; exact rightUnit_mem_extendedIdeal_iff

/-- **Formal-isomorphism transport of invariant ideals**: if `I` is an invariant ideal of
`LazardRing` and `e : FormalGroupIso F₁ F₂` is a strict isomorphism between commutative formal
group laws over a commutative ring `R`, then `I` extends to the same ideal of `R` along the
classifying homomorphisms `lift ⟨F₁, ‹_›⟩` and `lift ⟨F₂, ‹_›⟩`. -/
theorem map_lift_eq_of_strictIso {R : Type*} [CommRing R] (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I] {F₁ F₂ : FormalGroup R} [F₁.IsComm] [F₂.IsComm]
    (e : FormalGroupIso F₁ F₂) [e.IsStrict] :
    I.map (lift ⟨F₁, inferInstance⟩) = I.map (lift ⟨F₂, inferInstance⟩) := by
  let φ₀ : FormalCoordinate R :=
    ⟨e.toHom.toPowerSeries, e.toHom.zero_constantCoeff, e.isUnit_coeff_one⟩
  have hmem : φ₀ ∈ (FormalCoordinate.linearCoeff (R := R)).ker := by
    rw [MonoidHom.mem_ker, ← Units.val_eq_one, FormalCoordinate.val_linearCoeff]
    exact FormalGroupIso.IsStrict.coeff_one (f := e)
  let h : MvPolynomial ℕ+ LazardRing →+* R :=
    coordinateChangeLift (⟨F₁, inferInstance⟩, ⟨φ₀, hmem⟩)
  have hL : h.comp MvPolynomial.C = lift ⟨F₁, inferInstance⟩ :=
    coordinateChangeLift_comp_C (⟨F₁, inferInstance⟩, ⟨φ₀, hmem⟩)
  have hsmul : φ₀ • F₁ = F₂ := e.toHom.smul_eq rfl
  have hR : h.comp rightUnit = lift ⟨F₂, inferInstance⟩ := by
    rw [coordinateChangeLift_comp_rightUnit]
    exact congrArg lift (Subtype.ext hsmul)
  rw [← hL, ← hR, ← Ideal.map_map, ← Ideal.map_map, IsHopfInvariantIdeal.map_rightUnit_eq_map_C]

/-- **Kernel invariance under strict formal isomorphisms**: for an invariant ideal `I` of
`LazardRing` and a strict isomorphism `e : FormalGroupIso F₁ F₂` between commutative formal group
laws over `R`, the classifying homomorphism of `F₁` annihilates `I` if and only if that of `F₂`
annihilates `I`. -/
theorem le_ker_lift_iff_of_strictIso {R : Type*} [CommRing R] (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I] {F₁ F₂ : FormalGroup R} [F₁.IsComm] [F₂.IsComm]
    (e : FormalGroupIso F₁ F₂) [e.IsStrict] :
    I ≤ RingHom.ker (lift ⟨F₁, inferInstance⟩) ↔ I ≤ RingHom.ker (lift ⟨F₂, inferInstance⟩) := by
  rw [← Ideal.map_eq_bot_iff_le_ker, ← Ideal.map_eq_bot_iff_le_ker,
    map_lift_eq_of_strictIso I e]

/-! ### 3. Quotient ring equivalence and lattice, product, power, and radical closure -/

/-- Descended left unit `η̄_L : L ⧸ I →+* Γ ⧸ I Γ` induced by `MvPolynomial.C`. -/
def quotientLeftUnit (I : Ideal LazardRing) :
    (LazardRing ⧸ I) →+* MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I :=
  Ideal.quotientMap (extendedIdeal I) MvPolynomial.C (by rw [comap_C_extendedIdeal])

/-- Unfold `quotientLeftUnit`. -/
theorem quotientLeftUnit_def (I : Ideal LazardRing) :
    quotientLeftUnit I =
      Ideal.quotientMap (extendedIdeal I) MvPolynomial.C (by rw [comap_C_extendedIdeal]) := by
  rw [quotientLeftUnit]

/-- Action of `quotientLeftUnit I` on a quotient class in `LazardRing ⧸ I`. -/
@[simp, grind =]
theorem quotientLeftUnit_mk (I : Ideal LazardRing) (x : LazardRing) :
    quotientLeftUnit I (Ideal.Quotient.mk I x) = Ideal.Quotient.mk (extendedIdeal I) (C x) := by
  rw [quotientLeftUnit_def, Ideal.quotientMap_mk]

/-- **Polynomial identification of `Γ ⧸ I Γ`**: for every ideal `I` of `LazardRing`, the quotient
`MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I` is canonically isomorphic as a ring to the
polynomial ring `MvPolynomial ℕ+ (LazardRing ⧸ I)`. -/
def quotientExtendedIdealRingEquiv (I : Ideal LazardRing) :
    (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) ≃+* MvPolynomial ℕ+ (LazardRing ⧸ I) :=
  (MvPolynomial.quotientEquivQuotientMvPolynomial I).symm.toRingEquiv

/-- Applying `quotientExtendedIdealRingEquiv I` to the quotient class of `p` reduces coefficients
modulo `I`. -/
@[simp, grind =]
theorem quotientExtendedIdealRingEquiv_mk (I : Ideal LazardRing)
    (p : MvPolynomial ℕ+ LazardRing) :
    quotientExtendedIdealRingEquiv I (Ideal.Quotient.mk (extendedIdeal I) p) =
      MvPolynomial.map (Ideal.Quotient.mk I) p := by
  have h : (quotientExtendedIdealRingEquiv I).toRingHom.comp
      (Ideal.Quotient.mk (extendedIdeal I)) = MvPolynomial.map (Ideal.Quotient.mk I) := by
    refine ringHom_ext' (RingHom.ext fun r ↦ ?_) fun i ↦ ?_
    · simp only [RingHom.comp_apply, MvPolynomial.map_C]
      refine (quotientExtendedIdealRingEquiv I).eq_symm_apply.mp ?_
      rw [quotientExtendedIdealRingEquiv]
      exact ((MvPolynomial.quotientEquivQuotientMvPolynomial I).commutes r).symm
    · simp only [RingHom.comp_apply, MvPolynomial.map_X]
      refine (quotientExtendedIdealRingEquiv I).eq_symm_apply.mp ?_
      rw [quotientExtendedIdealRingEquiv]
      exact (eval₂Hom_X' (quotientLeftUnit I)
        (fun i : ℕ+ ↦ Ideal.Quotient.mk (extendedIdeal I) (X i)) i).symm
  exact RingHom.congr_fun h p

/-- The inverse of `quotientExtendedIdealRingEquiv I` maps a constant polynomial `C x` to
`quotientLeftUnit I x`. -/
@[simp, grind =]
theorem quotientExtendedIdealRingEquiv_symm_C (I : Ideal LazardRing) (x : LazardRing ⧸ I) :
    (quotientExtendedIdealRingEquiv I).symm (C x) = quotientLeftUnit I x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (quotientExtendedIdealRingEquiv I).symm_apply_eq.mpr (by simp)

/-- The inverse of `quotientExtendedIdealRingEquiv I` maps an indeterminate `X i` to its quotient
class modulo `extendedIdeal I`. -/
@[simp, grind =]
theorem quotientExtendedIdealRingEquiv_symm_X (I : Ideal LazardRing) (i : ℕ+) :
    (quotientExtendedIdealRingEquiv I).symm (X i) =
      Ideal.Quotient.mk (extendedIdeal I) (X i) :=
  (quotientExtendedIdealRingEquiv I).symm_apply_eq.mpr (by simp)

/-- The zero ideal `⊥` of `LazardRing` is invariant. -/
instance instIsHopfInvariantIdealBot : IsHopfInvariantIdeal ⊥ where
  map_rightUnit_eq_map_C := by rw [Ideal.map_bot, Ideal.map_bot]

/-- The unit ideal `⊤` of `LazardRing` is invariant. -/
instance instIsHopfInvariantIdealTop : IsHopfInvariantIdeal ⊤ where
  map_rightUnit_eq_map_C := by rw [Ideal.map_top, Ideal.map_top]

/-- The sum `I ⊔ J` of two invariant ideals of `LazardRing` is invariant. -/
instance instIsHopfInvariantIdealSup (I J : Ideal LazardRing) [IsHopfInvariantIdeal I]
    [IsHopfInvariantIdeal J] : IsHopfInvariantIdeal (I ⊔ J) where
  map_rightUnit_eq_map_C := by
    rw [Ideal.map_sup, Ideal.map_sup, IsHopfInvariantIdeal.map_rightUnit_eq_map_C,
      IsHopfInvariantIdeal.map_rightUnit_eq_map_C]

/-- The supremum `⨆ α, I α` of an arbitrary family of invariant ideals of `LazardRing` is
invariant. -/
theorem isHopfInvariantIdeal_iSup {ι : Sort*} (I : ι → Ideal LazardRing)
    (hI : ∀ α, IsHopfInvariantIdeal (I α)) : IsHopfInvariantIdeal (⨆ α, I α) :=
  ⟨by simp_rw [Ideal.map_iSup, (hI _).map_rightUnit_eq_map_C]⟩

/-- Instance form of `isHopfInvariantIdeal_iSup`. -/
instance instIsHopfInvariantIdealISup {ι : Sort*} (I : ι → Ideal LazardRing)
    [hI : ∀ α, IsHopfInvariantIdeal (I α)] : IsHopfInvariantIdeal (⨆ α, I α) :=
  isHopfInvariantIdeal_iSup I hI

/-- The product `I * J` of two invariant ideals of `LazardRing` is invariant. -/
instance instIsHopfInvariantIdealMul (I J : Ideal LazardRing) [IsHopfInvariantIdeal I]
    [IsHopfInvariantIdeal J] : IsHopfInvariantIdeal (I * J) where
  map_rightUnit_eq_map_C := by
    rw [Ideal.map_mul, Ideal.map_mul, IsHopfInvariantIdeal.map_rightUnit_eq_map_C,
      IsHopfInvariantIdeal.map_rightUnit_eq_map_C]

/-- Every power `I ^ m` (`m : ℕ`) of an invariant ideal `I` of `LazardRing` is invariant. -/
instance instIsHopfInvariantIdealPow (I : Ideal LazardRing) [IsHopfInvariantIdeal I] (m : ℕ) :
    IsHopfInvariantIdeal (I ^ m) where
  map_rightUnit_eq_map_C := by
    rw [Ideal.map_pow, Ideal.map_pow, IsHopfInvariantIdeal.map_rightUnit_eq_map_C]

/-- Extending ideals along `MvPolynomial.C` commutes with binary intersections because
`MvPolynomial ℕ+ LazardRing` is free over `LazardRing`. -/
@[simp, grind =]
theorem extendedIdeal_inf (I J : Ideal LazardRing) :
    extendedIdeal (I ⊓ J) = extendedIdeal I ⊓ extendedIdeal J := by
  ext p; simp [mem_extendedIdeal_iff, forall_and]

/-- The binary intersection `I ⊓ J` of two invariant ideals of `LazardRing` is invariant. -/
instance instIsHopfInvariantIdealInf (I J : Ideal LazardRing) [IsHopfInvariantIdeal I]
    [IsHopfInvariantIdeal J] : IsHopfInvariantIdeal (I ⊓ J) := by
  rw [isHopfInvariantIdeal_iff_map_rightUnit_le, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, ← extendedIdeal_def, extendedIdeal_inf, Submodule.mem_inf,
    rightUnit_mem_extendedIdeal_iff, rightUnit_mem_extendedIdeal_iff]
  exact hx

/-- For any radical ideal `J` of `LazardRing`, `extendedIdeal J` is a radical ideal of
`MvPolynomial ℕ+ LazardRing`. -/
theorem isRadical_extendedIdeal_of_isRadical {J : Ideal LazardRing} (hJ : J.IsRadical) :
    (extendedIdeal J).IsRadical := by
  rw [Ideal.isRadical_iff_quotient_reduced]
  have : IsReduced (LazardRing ⧸ J) := (Ideal.isRadical_iff_quotient_reduced J).mp hJ
  exact isReduced_of_injective (quotientExtendedIdealRingEquiv J)
    (quotientExtendedIdealRingEquiv J).injective

/-- The radical `I.radical` of an invariant ideal `I` of `LazardRing` is invariant. -/
instance instIsHopfInvariantIdealRadical (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    IsHopfInvariantIdeal I.radical := by
  rw [isHopfInvariantIdeal_iff_map_rightUnit_le, Ideal.map_le_iff_le_comap]
  intro x ⟨k, hxk⟩
  rw [Ideal.mem_comap, ← extendedIdeal_def]
  refine isRadical_extendedIdeal_of_isRadical I.radical_isRadical ⟨k, ?_⟩
  rw [← map_pow]
  have hmem : rightUnit (x ^ k) ∈ extendedIdeal I := rightUnit_mem_extendedIdeal_iff.mpr hxk
  rw [extendedIdeal_def] at hmem ⊢
  exact Ideal.map_mono I.le_radical hmem

/-! ### 4. Landweber height ideals versus the augmentation ideal -/

/-- **Landweber height invariance**: for every `p n : ℕ`, the `n`-th height ideal
`formalGroup.heightIdeal p n` of the universal formal group law in `LazardRing` is an invariant
ideal of `(L, L[b₁, b₂, …])`. -/
instance instIsHopfInvariantIdealHeightIdeal (p n : ℕ) :
    IsHopfInvariantIdeal (formalGroup.heightIdeal p n) where
  map_rightUnit_eq_map_C := map_rightUnit_heightIdeal p n

/-- For every prime `p` and `n ≥ 1`, `formalGroup.heightIdeal p n` is a proper, nonzero, prime
invariant ideal of `LazardRing` (including `(p) = formalGroup.heightIdeal p 1`). -/
theorem isPrime_ne_bot_ne_top_heightIdeal {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    (formalGroup.heightIdeal p n).IsPrime ∧
      formalGroup.heightIdeal p n ≠ ⊥ ∧
      formalGroup.heightIdeal p n ≠ ⊤ ∧
      IsHopfInvariantIdeal (formalGroup.heightIdeal p n) := by
  refine ⟨isPrime_heightIdeal hp n, ?_, heightIdeal_ne_top hp n, inferInstance⟩
  have hlt : formalGroup.heightIdeal p 0 < formalGroup.heightIdeal p n :=
    heightIdeal_strictMono hp hn
  rw [formalGroup.heightIdeal_zero] at hlt
  exact hlt.ne'

/-- For every prime `p`, the scalar ideal `(p) = formalGroup.heightIdeal p 1` is a proper, nonzero,
prime invariant ideal of `LazardRing`. -/
theorem isPrime_ne_bot_ne_top_span_natCast {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : LazardRing)}).IsPrime ∧ Ideal.span {(p : LazardRing)} ≠ ⊥ ∧
      Ideal.span {(p : LazardRing)} ≠ ⊤ ∧ IsHopfInvariantIdeal (Ideal.span {(p : LazardRing)}) :=
  formalGroup.heightIdeal_one hp ▸ isPrime_ne_bot_ne_top_heightIdeal hp le_rfl

/-- Positive non-vacuity witness: for every prime `p` (`[Fact p.Prime]`), there exists a proper
nonzero prime invariant ideal of `LazardRing`. -/
theorem exists_proper_nonzero_prime_hopfInvariantIdeal (p : ℕ) [hp : Fact p.Prime] :
    ∃ I : Ideal LazardRing, I.IsPrime ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsHopfInvariantIdeal I :=
  ⟨formalGroup.heightIdeal p 1, isPrime_ne_bot_ne_top_heightIdeal hp.out le_rfl⟩

/-- The degree-`2` Lazard generator `generator 1 ∈ augmentationIdeal` is mapped by `rightUnit`
outside `extendedIdeal augmentationIdeal`. -/
theorem rightUnit_generator_one_notMem_extendedIdeal_augmentationIdeal :
    rightUnit (generator 1) ∉ extendedIdeal augmentationIdeal := by
  intro hmem
  rw [mem_extendedIdeal_iff] at hmem
  have h1 : (MvPolynomial.map augmentation) (rightUnit (generator 1)) = 0 := by
    ext d
    rw [MvPolynomial.coeff_map, mem_augmentationIdeal.mp (hmem d), AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
  have h2 := RingHom.congr_fun map_augmentation_comp_rightUnit (generator 1)
  rw [RingHom.comp_apply, h1] at h2
  have hcoeff := congrArg (fun p : MvPolynomial ℕ+ ℤ ↦ p.coeff (Finsupp.single (1 : ℕ+) 1)) h2.symm
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    coeff_single_hurewicz_generator, ↓reduceIte, PNat.one_coe] at hcoeff
  exact Nat.cast_ne_zero.mpr (lazardGcd_succ_ne_zero one_ne_zero) hcoeff

/-- **Non-invariance of the augmentation ideal**: `augmentationIdeal` is not an invariant ideal of
`(L, L[b₁, b₂, …])`. -/
theorem not_isHopfInvariantIdeal_augmentationIdeal :
    ¬ IsHopfInvariantIdeal augmentationIdeal := fun hinv ↦
  rightUnit_generator_one_notMem_extendedIdeal_augmentationIdeal
    ((@rightUnit_mem_extendedIdeal_iff augmentationIdeal hinv _).mpr
      (generator_mem_augmentationIdeal 1))

/-- Negative non-vacuity witness: there exists a proper nonzero ideal of `LazardRing` that is not
invariant under strict coordinate changes. -/
theorem exists_not_isHopfInvariantIdeal :
    ∃ I : Ideal LazardRing, I ≠ ⊥ ∧ I ≠ ⊤ ∧ ¬ IsHopfInvariantIdeal I := by
  refine ⟨augmentationIdeal, ?_, ?_, not_isHopfInvariantIdeal_augmentationIdeal⟩
  · intro hbot
    have hmem : generator 1 ∈ (⊥ : Ideal LazardRing) := hbot ▸ generator_mem_augmentationIdeal 1
    rw [Ideal.mem_bot] at hmem
    have h0 : rightUnit (generator 1) = 0 := by rw [hmem, map_zero]
    exact rightUnit_generator_one_notMem_extendedIdeal_augmentationIdeal (h0 ▸ zero_mem _)
  · intro htop
    have h1 : (1 : LazardRing) ∈ augmentationIdeal := htop ▸ Submodule.mem_top
    have h0 : (1 : ℤ) = 0 := by simpa using mem_augmentationIdeal.mp h1
    exact one_ne_zero h0

/-! ### 5. Quotient Hopf-algebroid structure and universal property -/

/-- Descended right unit `η̄_R : L ⧸ I →+* Γ ⧸ I Γ` for an invariant ideal `I` of `LazardRing`. -/
def quotientRightUnit (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    (LazardRing ⧸ I) →+* MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I :=
  Ideal.quotientMap (extendedIdeal I) rightUnit (by rw [comap_rightUnit_extendedIdeal])

/-- Unfold `quotientRightUnit`. -/
theorem quotientRightUnit_def (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    quotientRightUnit I =
      Ideal.quotientMap (extendedIdeal I) rightUnit (by rw [comap_rightUnit_extendedIdeal]) := by
  rw [quotientRightUnit]

/-- Action of `quotientRightUnit I` on a quotient class in `LazardRing ⧸ I`. -/
@[simp, grind =]
theorem quotientRightUnit_mk (I : Ideal LazardRing) [IsHopfInvariantIdeal I] (x : LazardRing) :
    quotientRightUnit I (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk (extendedIdeal I) (rightUnit x) := by
  rw [quotientRightUnit_def, Ideal.quotientMap_mk]

/-- Descended counit `ε̄ : Γ ⧸ I Γ →+* L ⧸ I` induced by `counit`. -/
def quotientCounit (I : Ideal LazardRing) :
    (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* LazardRing ⧸ I :=
  Ideal.quotientMap I counit (by rw [← Ideal.map_le_iff_le_comap, map_counit_extendedIdeal])

/-- Unfold `quotientCounit`. -/
theorem quotientCounit_def (I : Ideal LazardRing) :
    quotientCounit I =
      Ideal.quotientMap I counit (by rw [← Ideal.map_le_iff_le_comap, map_counit_extendedIdeal]) :=
  by rw [quotientCounit]

/-- Action of `quotientCounit I` on a quotient class in `Γ ⧸ I Γ`. -/
@[simp, grind =]
theorem quotientCounit_mk (I : Ideal LazardRing) (p : MvPolynomial ℕ+ LazardRing) :
    quotientCounit I (Ideal.Quotient.mk (extendedIdeal I) p) = Ideal.Quotient.mk I (counit p) := by
  rw [quotientCounit_def, Ideal.quotientMap_mk]

/-- Descended conjugation involution `c̄ : Γ ⧸ I Γ →+* Γ ⧸ I Γ` for an invariant ideal `I`. -/
def quotientConjugation (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+*
      MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I :=
  Ideal.quotientMap (extendedIdeal I) conjugation <| by
    rw [← Ideal.map_le_iff_le_comap, map_conjugation_extendedIdeal, map_rightUnit_eq_extendedIdeal]

/-- Unfold `quotientConjugation`. -/
theorem quotientConjugation_def (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    quotientConjugation I = Ideal.quotientMap (extendedIdeal I) conjugation (by
      rw [← Ideal.map_le_iff_le_comap, map_conjugation_extendedIdeal,
        map_rightUnit_eq_extendedIdeal]) := by rw [quotientConjugation]

/-- Action of `quotientConjugation I` on a quotient class in `Γ ⧸ I Γ`. -/
@[simp, grind =]
theorem quotientConjugation_mk (I : Ideal LazardRing) [IsHopfInvariantIdeal I]
    (p : MvPolynomial ℕ+ LazardRing) :
    quotientConjugation I (Ideal.Quotient.mk (extendedIdeal I) p) =
      Ideal.Quotient.mk (extendedIdeal I) (conjugation p) := by
  rw [quotientConjugation_def, Ideal.quotientMap_mk]

/-- `ε̄ ∘ η̄_L = id` on `LazardRing ⧸ I`. -/
@[simp, grind =]
theorem quotientCounit_comp_quotientLeftUnit (I : Ideal LazardRing) :
    (quotientCounit I).comp (quotientLeftUnit I) = RingHom.id (LazardRing ⧸ I) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simp

/-- Pointwise left-unit counit identity `ε̄ (η̄_L x) = x`. -/
@[simp, grind =]
theorem quotientCounit_quotientLeftUnit (I : Ideal LazardRing) (x : LazardRing ⧸ I) :
    quotientCounit I (quotientLeftUnit I x) = x :=
  RingHom.congr_fun (quotientCounit_comp_quotientLeftUnit I) x

/-- `ε̄ ∘ η̄_R = id` on `LazardRing ⧸ I` for an invariant ideal `I`. -/
@[simp, grind =]
theorem quotientCounit_comp_quotientRightUnit (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    (quotientCounit I).comp (quotientRightUnit I) = RingHom.id (LazardRing ⧸ I) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simp [counit_rightUnit]

/-- Pointwise right-unit counit identity `ε̄ (η̄_R x) = x` for an invariant ideal `I`. -/
@[simp, grind =]
theorem quotientCounit_quotientRightUnit (I : Ideal LazardRing) [IsHopfInvariantIdeal I]
    (x : LazardRing ⧸ I) :
    quotientCounit I (quotientRightUnit I x) = x :=
  RingHom.congr_fun (quotientCounit_comp_quotientRightUnit I) x

/-- `c̄ ∘ η̄_L = η̄_R` for an invariant ideal `I`. -/
@[simp, grind =]
theorem quotientConjugation_comp_quotientLeftUnit (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    (quotientConjugation I).comp (quotientLeftUnit I) = quotientRightUnit I :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simp

/-- Pointwise conjugation-left-unit identity `c̄ (η̄_L x) = η̄_R x` for an invariant ideal `I`. -/
@[simp, grind =]
theorem quotientConjugation_quotientLeftUnit (I : Ideal LazardRing) [IsHopfInvariantIdeal I]
    (x : LazardRing ⧸ I) :
    quotientConjugation I (quotientLeftUnit I x) = quotientRightUnit I x :=
  RingHom.congr_fun (quotientConjugation_comp_quotientLeftUnit I) x

/-- `c̄ ∘ η̄_R = η̄_L` for an invariant ideal `I`. -/
@[simp, grind =]
theorem quotientConjugation_comp_quotientRightUnit (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I] :
    (quotientConjugation I).comp (quotientRightUnit I) = quotientLeftUnit I :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simp

/-- Pointwise conjugation-right-unit identity `c̄ (η̄_R x) = η̄_L x` for an invariant ideal `I`. -/
@[simp, grind =]
theorem quotientConjugation_quotientRightUnit (I : Ideal LazardRing) [IsHopfInvariantIdeal I]
    (x : LazardRing ⧸ I) :
    quotientConjugation I (quotientRightUnit I x) = quotientLeftUnit I x :=
  RingHom.congr_fun (quotientConjugation_comp_quotientRightUnit I) x

/-- `c̄ ∘ c̄ = id` on `Γ ⧸ I Γ` for an invariant ideal `I`. -/
@[simp, grind =]
theorem quotientConjugation_comp_quotientConjugation (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I] :
    (quotientConjugation I).comp (quotientConjugation I) =
      RingHom.id (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun p ↦ by simp

/-- Pointwise involutivity `c̄ (c̄ q) = q` on `Γ ⧸ I Γ` for an invariant ideal `I`. -/
@[simp, grind =]
theorem quotientConjugation_quotientConjugation (I : Ideal LazardRing) [IsHopfInvariantIdeal I]
    (q : MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) :
    quotientConjugation I (quotientConjugation I q) = q :=
  RingHom.congr_fun (quotientConjugation_comp_quotientConjugation I) q

/-- `ε̄ ∘ c̄ = ε̄` on `Γ ⧸ I Γ` for an invariant ideal `I`. -/
@[simp, grind =]
theorem quotientCounit_comp_quotientConjugation (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    (quotientCounit I).comp (quotientConjugation I) = quotientCounit I :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun p ↦ by simp

/-- Pointwise counit-conjugation compatibility `ε̄ (c̄ q) = ε̄ q` for an invariant ideal `I`. -/
@[simp, grind =]
theorem quotientCounit_quotientConjugation (I : Ideal LazardRing) [IsHopfInvariantIdeal I]
    (q : MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) :
    quotientCounit I (quotientConjugation I q) = quotientCounit I q :=
  RingHom.congr_fun (quotientCounit_comp_quotientConjugation I) q

/-- Right-factor inclusion `Γ ⧸ I Γ →+* (Γ ⧸ I Γ)[b'₁, b'₂, …]` into the pushout tensor square
`(Γ ⧸ I Γ) ⊗_{L ⧸ I} (Γ ⧸ I Γ) = MvPolynomial ℕ+ (Γ ⧸ I Γ)`, induced by applying
`quotientRightUnit I` to coefficients under `quotientExtendedIdealRingEquiv I`. -/
def quotientRightFactor (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+*
      MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) :=
  (MvPolynomial.map (quotientRightUnit I)).comp (quotientExtendedIdealRingEquiv I).toRingHom

/-- Unfold `quotientRightFactor`. -/
theorem quotientRightFactor_def (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    quotientRightFactor I = (MvPolynomial.map (quotientRightUnit I)).comp
      (quotientExtendedIdealRingEquiv I).toRingHom := by rw [quotientRightFactor]

/-- Action of `quotientRightFactor I` on a quotient class in `Γ ⧸ I Γ`. -/
@[simp, grind =]
theorem quotientRightFactor_mk (I : Ideal LazardRing) [IsHopfInvariantIdeal I]
    (p : MvPolynomial ℕ+ LazardRing) :
    quotientRightFactor I (Ideal.Quotient.mk (extendedIdeal I) p) =
      MvPolynomial.map (Ideal.Quotient.mk (extendedIdeal I)) (MvPolynomial.map rightUnit p) := by
  have hcomp : (quotientRightFactor I).comp (Ideal.Quotient.mk (extendedIdeal I)) =
      (MvPolynomial.map (Ideal.Quotient.mk (extendedIdeal I))).comp
        (MvPolynomial.map rightUnit) :=
    ringHom_ext' (RingHom.ext fun r ↦ by simp [quotientRightFactor_def])
      fun i ↦ by simp [quotientRightFactor_def]
  exact RingHom.congr_fun hcomp p

/-- Composing `quotientRightFactor I` with `quotientLeftUnit I` equals `C ∘ quotientRightUnit I`. -/
@[simp, grind =]
theorem quotientRightFactor_comp_quotientLeftUnit (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I] :
    (quotientRightFactor I).comp (quotientLeftUnit I) = C.comp (quotientRightUnit I) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp)

/-- **Universal property of the quotient pushout square `(Γ ⧸ I Γ)[b'₁, b'₂, …]`**: ring
homomorphisms out of `MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I)` correspond
bijectively to pairs `(f, g)` of ring homomorphisms out of `Γ ⧸ I Γ` satisfying
`f ∘ quotientRightUnit I = g ∘ quotientLeftUnit I`. -/
def quotientTensorLift {R : Type*} [CommSemiring R] (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I] :
    {p : ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) ×
        ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) //
      p.1.comp (quotientRightUnit I) = p.2.comp (quotientLeftUnit I)} ≃
      (MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) where
  toFun p := eval₂Hom p.1.1 fun i : ℕ+ ↦ p.1.2 (Ideal.Quotient.mk (extendedIdeal I) (X i))
  invFun k := ⟨(k.comp C, k.comp (quotientRightFactor I)),
    Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp)⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext (RingHom.ext (eval₂Hom_C _ _)) ?_)
    refine Ideal.Quotient.ringHom_ext (ringHom_ext' ?_ fun i ↦ by simp)
    ext r; simpa using RingHom.congr_fun p.2 (Ideal.Quotient.mk I r)
  right_inv k := ringHom_ext' (RingHom.ext fun q ↦ by simp) fun i ↦ by simp

/-- Unfold `quotientTensorLift`. -/
theorem quotientTensorLift_def {R : Type*} [CommSemiring R] (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I]
    (p : {p : ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) ×
        ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) //
      p.1.comp (quotientRightUnit I) = p.2.comp (quotientLeftUnit I)}) :
    quotientTensorLift I p =
      eval₂Hom p.1.1 (fun i : ℕ+ ↦ p.1.2 (Ideal.Quotient.mk (extendedIdeal I) (X i))) := by
  rw [quotientTensorLift]; rfl

/-- Composing `quotientTensorLift I p` with the left-factor inclusion `C` recovers `p.1.1`. -/
@[simp, grind =]
theorem quotientTensorLift_comp_C {R : Type*} [CommSemiring R] (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I]
    (p : {p : ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) ×
        ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) //
      p.1.comp (quotientRightUnit I) = p.2.comp (quotientLeftUnit I)}) :
    (quotientTensorLift I p).comp C = p.1.1 :=
  congrArg (fun q ↦ q.1.1) ((quotientTensorLift I).left_inv p)

/-- Composing `quotientTensorLift I p` with `quotientRightFactor I` recovers `p.1.2`. -/
@[simp, grind =]
theorem quotientTensorLift_comp_quotientRightFactor {R : Type*} [CommSemiring R]
    (I : Ideal LazardRing) [IsHopfInvariantIdeal I]
    (p : {p : ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) ×
        ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) //
      p.1.comp (quotientRightUnit I) = p.2.comp (quotientLeftUnit I)}) :
    (quotientTensorLift I p).comp (quotientRightFactor I) = p.1.2 :=
  congrArg (fun q ↦ q.1.2) ((quotientTensorLift I).left_inv p)

/-- Evaluating `quotientTensorLift I p` on a constant polynomial `C q` gives `p.1.1 q`. -/
@[simp, grind =]
theorem quotientTensorLift_C {R : Type*} [CommSemiring R] (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I]
    (p : {p : ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) ×
        ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) //
      p.1.comp (quotientRightUnit I) = p.2.comp (quotientLeftUnit I)})
    (q : MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) :
    quotientTensorLift I p (C q) = p.1.1 q := by
  rw [quotientTensorLift_def, eval₂Hom_C]

/-- Evaluating `quotientTensorLift I p` on an indeterminate `X i` gives `p.1.2` on the class of
`X i`. -/
@[simp, grind =]
theorem quotientTensorLift_X {R : Type*} [CommSemiring R] (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I]
    (p : {p : ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) ×
        ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) //
      p.1.comp (quotientRightUnit I) = p.2.comp (quotientLeftUnit I)}) (i : ℕ+) :
    quotientTensorLift I p (X i) = p.1.2 (Ideal.Quotient.mk (extendedIdeal I) (X i)) := by
  rw [quotientTensorLift_def, eval₂Hom_X']

/-- The first factor of `(quotientTensorLift I).symm k` is `k.comp C`. -/
@[simp, grind =]
theorem quotientTensorLift_symm_apply_fst {R : Type*} [CommSemiring R] (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I]
    (k : MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) :
    ((quotientTensorLift I).symm k).1.1 = k.comp C := by
  rw [quotientTensorLift]; rfl

/-- The second factor of `(quotientTensorLift I).symm k` is `k.comp (quotientRightFactor I)`. -/
@[simp, grind =]
theorem quotientTensorLift_symm_apply_snd {R : Type*} [CommSemiring R] (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I]
    (k : MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) :
    ((quotientTensorLift I).symm k).1.2 = k.comp (quotientRightFactor I) := by
  rw [quotientTensorLift]; rfl

/-- Descended coproduct `Δ̄ : Γ ⧸ I Γ →+* (Γ ⧸ I Γ)[b'₁, b'₂, …]` induced by `coproduct`. -/
def quotientCoproduct (I : Ideal LazardRing) :
    (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+*
      MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) :=
  let π := Ideal.Quotient.mk (extendedIdeal I)
  Ideal.Quotient.lift (extendedIdeal I) ((MvPolynomial.map π).comp coproduct) fun p hp ↦ by
    have hle : I.map MvPolynomial.C ≤ RingHom.ker ((MvPolynomial.map π).comp coproduct) := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, coproduct_C, MvPolynomial.map_C,
        C_eq_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem (I := extendedIdeal I)).mpr
        (C_mem_extendedIdeal_iff.mpr hx)
    exact RingHom.mem_ker.mp (hle (extendedIdeal_def I ▸ hp))

/-- Action of `quotientCoproduct I` on a quotient class in `Γ ⧸ I Γ`. -/
@[simp, grind =]
theorem quotientCoproduct_mk (I : Ideal LazardRing) (p : MvPolynomial ℕ+ LazardRing) :
    quotientCoproduct I (Ideal.Quotient.mk (extendedIdeal I) p) =
      MvPolynomial.map (Ideal.Quotient.mk (extendedIdeal I)) (coproduct p) := by
  rw [quotientCoproduct, Ideal.Quotient.lift_mk]; rfl

/-- Left-unit law for the descended coproduct: `Δ̄ ∘ η̄_L = C ∘ η̄_L`. -/
@[simp, grind =]
theorem quotientCoproduct_comp_quotientLeftUnit (I : Ideal LazardRing) :
    (quotientCoproduct I).comp (quotientLeftUnit I) = C.comp (quotientLeftUnit I) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by simp)

/-- Right-unit law for the descended coproduct: `Δ̄ ∘ η̄_R = quotientRightFactor I ∘ η̄_R`. -/
@[simp, grind =]
theorem quotientCoproduct_comp_quotientRightUnit (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I] :
    (quotientCoproduct I).comp (quotientRightUnit I) =
      (quotientRightFactor I).comp (quotientRightUnit I) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by simp)

private lemma quotientTensorLift_comp_quotientCoproduct_mk (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I]
    (p : {p : ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+*
          (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I)) ×
        ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+*
          (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I)) //
      p.1.comp (quotientRightUnit I) = p.2.comp (quotientLeftUnit I)})
    (f₁ f₂ : MvPolynomial ℕ+ LazardRing →+* MvPolynomial ℕ+ LazardRing)
    (hf : f₁.comp rightUnit = f₂.comp C)
    (hf₁ : p.1.1.comp (Ideal.Quotient.mk (extendedIdeal I)) =
      (Ideal.Quotient.mk (extendedIdeal I)).comp f₁)
    (hf₂ : p.1.2.comp (Ideal.Quotient.mk (extendedIdeal I)) =
      (Ideal.Quotient.mk (extendedIdeal I)).comp f₂)
    (q : MvPolynomial ℕ+ LazardRing) :
    ((quotientTensorLift I p).comp (quotientCoproduct I))
        (Ideal.Quotient.mk (extendedIdeal I) q) =
      Ideal.Quotient.mk (extendedIdeal I) (((tensorLift ⟨(f₁, f₂), hf⟩).comp coproduct) q) := by
  have hmap :
      (quotientTensorLift I p).comp (MvPolynomial.map (Ideal.Quotient.mk (extendedIdeal I))) =
      (Ideal.Quotient.mk (extendedIdeal I)).comp (tensorLift ⟨(f₁, f₂), hf⟩) := by
    refine ringHom_ext' (RingHom.ext fun x ↦ ?_) fun i ↦ ?_
    · simpa only [RingHom.comp_apply, MvPolynomial.map_C, quotientTensorLift_C, tensorLift_C] using
        RingHom.congr_fun hf₁ x
    · simpa only [RingHom.comp_apply, MvPolynomial.map_X, quotientTensorLift_X, tensorLift_X] using
        RingHom.congr_fun hf₂ (X i)
  simpa only [RingHom.comp_apply, quotientCoproduct_mk] using
    RingHom.congr_fun hmap (coproduct q)

/-- **Left counit law on the quotient Hopf algebroid**: `(ε̄ ⊗ id) ∘ Δ̄ = id`. -/
theorem quotientTensorLift_counit_id_comp_quotientCoproduct (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I] :
    (quotientTensorLift I ⟨((quotientLeftUnit I).comp (quotientCounit I), RingHom.id _),
        Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp [counit_rightUnit])⟩).comp
      (quotientCoproduct I) =
    RingHom.id (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun q ↦ by
    simp only [RingHom.comp_apply, RingHom.id_apply]
    have h := quotientTensorLift_comp_quotientCoproduct_mk I
      ⟨((quotientLeftUnit I).comp (quotientCounit I), RingHom.id _),
        Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp [counit_rightUnit])⟩
      (C.comp counit) (RingHom.id _)
      (by rw [RingHom.comp_assoc, counit_comp_rightUnit, RingHom.comp_id, RingHom.id_comp])
      (RingHom.ext fun x ↦ by simp) (RingHom.ext fun _ ↦ rfl) q
    simpa [tensorLift_counit_id_comp_coproduct] using h

/-- **Right counit law on the quotient Hopf algebroid**: `(id ⊗ ε̄) ∘ Δ̄ = id`. -/
theorem quotientTensorLift_id_counit_comp_quotientCoproduct (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I] :
    (quotientTensorLift I ⟨(RingHom.id _, (quotientRightUnit I).comp (quotientCounit I)),
        Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp)⟩).comp
      (quotientCoproduct I) =
    RingHom.id (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun q ↦ by
    simp only [RingHom.comp_apply, RingHom.id_apply]
    have h := quotientTensorLift_comp_quotientCoproduct_mk I
      ⟨(RingHom.id _, (quotientRightUnit I).comp (quotientCounit I)),
        Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp)⟩
      (RingHom.id _) (rightUnit.comp counit)
      (by rw [RingHom.comp_assoc, counit_comp_C, RingHom.comp_id, RingHom.id_comp])
      (RingHom.ext fun _ ↦ rfl) (RingHom.ext fun x ↦ by simp) q
    simpa [tensorLift_id_counit_comp_coproduct] using h

/-- **Left antipode law on the quotient Hopf algebroid**: `μ ∘ (c̄ ⊗ id) ∘ Δ̄ = η̄_R ∘ ε̄`. -/
theorem quotientTensorLift_conjugation_id_comp_quotientCoproduct (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I] :
    (quotientTensorLift I ⟨(quotientConjugation I, RingHom.id _),
        Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp)⟩).comp
      (quotientCoproduct I) =
    (quotientRightUnit I).comp (quotientCounit I) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun q ↦ by
    have h := quotientTensorLift_comp_quotientCoproduct_mk I
      ⟨(quotientConjugation I, RingHom.id _),
        Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp)⟩
      conjugation (RingHom.id _)
      (by rw [conjugation_comp_rightUnit, RingHom.id_comp])
      (RingHom.ext fun x ↦ by simp) (RingHom.ext fun _ ↦ rfl) q
    simpa [tensorLift_conjugation_id_comp_coproduct] using h

/-- **Right antipode law on the quotient Hopf algebroid**: `μ ∘ (id ⊗ c̄) ∘ Δ̄ = η̄_L ∘ ε̄`. -/
theorem quotientTensorLift_id_conjugation_comp_quotientCoproduct (I : Ideal LazardRing)
    [IsHopfInvariantIdeal I] :
    (quotientTensorLift I ⟨(RingHom.id _, quotientConjugation I),
        Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp)⟩).comp
      (quotientCoproduct I) =
    (quotientLeftUnit I).comp (quotientCounit I) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun q ↦ by
    have h := quotientTensorLift_comp_quotientCoproduct_mk I
      ⟨(RingHom.id _, quotientConjugation I),
        Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp)⟩
      (RingHom.id _) conjugation
      (by rw [conjugation_comp_C, RingHom.id_comp])
      (RingHom.ext fun _ ↦ rfl) (RingHom.ext fun x ↦ by simp) q
    simpa [tensorLift_id_conjugation_comp_coproduct] using h

/-- **Coassociativity of the descended coproduct** `(Δ̄ ⊗ id) ∘ Δ̄ = (id ⊗ Δ̄) ∘ Δ̄` in the triple
pushout `MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I))`. -/
theorem quotientCoproduct_coassoc (I : Ideal LazardRing) [IsHopfInvariantIdeal I] :
    (quotientTensorLift (R := MvPolynomial ℕ+ (MvPolynomial ℕ+
        (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I))) I
      ⟨(C.comp (quotientCoproduct I),
        (MvPolynomial.map ((quotientRightFactor I).comp (quotientRightUnit I))).comp
          (quotientExtendedIdealRingEquiv I).toRingHom),
        Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp)⟩).comp
      (quotientCoproduct I) =
    (quotientTensorLift (R := MvPolynomial ℕ+ (MvPolynomial ℕ+
        (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I))) I
      ⟨((C : MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* _).comp C,
        (MvPolynomial.map (quotientRightFactor I)).comp (quotientCoproduct I)),
        Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp)⟩).comp
      (quotientCoproduct I) := by
  let π := Ideal.Quotient.mk (extendedIdeal I)
  let π₂ := MvPolynomial.map (σ := ℕ+) (MvPolynomial.map (σ := ℕ+) π)
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun q ↦ ?_)
  have hLHS :
      (quotientTensorLift (R := MvPolynomial ℕ+ (MvPolynomial ℕ+
          (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I))) I
        ⟨(C.comp (quotientCoproduct I),
          (MvPolynomial.map ((quotientRightFactor I).comp (quotientRightUnit I))).comp
            (quotientExtendedIdealRingEquiv I).toRingHom),
          Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp)⟩).comp
        (MvPolynomial.map π) =
      π₂.comp (tensorLift (R := MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing)))
        ⟨(C.comp coproduct, map ((map (σ := ℕ+) rightUnit).comp rightUnit)),
        RingHom.ext fun r ↦ by simp⟩) :=
    ringHom_ext' (RingHom.ext fun x ↦ by simp [π, π₂]) fun i ↦ by simp [π, π₂]
  have hfg : (quotientRightFactor I).comp π =
      (MvPolynomial.map π).comp (MvPolynomial.map rightUnit) :=
    RingHom.ext fun p ↦ quotientRightFactor_mk I p
  have hRHS :
      (quotientTensorLift (R := MvPolynomial ℕ+ (MvPolynomial ℕ+
          (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I))) I
        ⟨((C : MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* _).comp C,
          (MvPolynomial.map (quotientRightFactor I)).comp (quotientCoproduct I)),
          Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ by simp)⟩).comp
        (MvPolynomial.map π) =
      π₂.comp (tensorLift (R := MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing)))
        ⟨((C : MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing) →+* _).comp C,
        (map (map (σ := ℕ+) rightUnit)).comp coproduct),
        RingHom.ext fun r ↦ by simp⟩) := by
    refine ringHom_ext' (RingHom.ext fun x ↦ by simp [π, π₂]) fun i ↦ ?_
    simp only [RingHom.comp_apply, MvPolynomial.map_X, quotientTensorLift_X,
      tensorLift_X, quotientCoproduct_mk, π₂]
    rw [MvPolynomial.map_map, MvPolynomial.map_map, hfg]
  have hL := RingHom.congr_fun hLHS (coproduct q)
  have hR := RingHom.congr_fun hRHS (coproduct q)
  simp only [RingHom.comp_apply, quotientCoproduct_mk] at hL hR ⊢
  rw [hL, hR]
  exact congrArg π₂ (RingHom.congr_fun coproduct_coassoc q)

/-- **Universal property of `Γ ⧸ I Γ`**: ring homomorphisms
`(MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R` are in canonical bijection with pairs
`(F, φ)` consisting of a commutative formal group law `F` over `R` whose classifying map
`lift F` annihilates `I` and a strict coordinate `φ` over `R`. -/
def quotientCoordinateChangeLift {R : Type*} [CommRing R] (I : Ideal LazardRing) :
    {p : {F : FormalGroup R // F.IsComm} × (FormalCoordinate.linearCoeff (R := R)).ker //
        I ≤ RingHom.ker (lift p.1)} ≃
      ((MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) where
  toFun p :=
    Ideal.Quotient.lift (extendedIdeal I) (coordinateChangeLift p.val) fun q hq ↦ by
      have hle : extendedIdeal I ≤ RingHom.ker (coordinateChangeLift p.val) := by
        rw [extendedIdeal_def, Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, RingHom.mem_ker, coordinateChangeLift_C]
        exact RingHom.mem_ker.mp (p.property hx)
      exact RingHom.mem_ker.mp (hle hq)
  invFun g :=
    let f := g.comp (Ideal.Quotient.mk (extendedIdeal I))
    ⟨coordinateChangeLift.symm f, fun x hx ↦ by
      rw [RingHom.mem_ker, ← coordinateChangeLift_C (coordinateChangeLift.symm f) x,
        Equiv.apply_symm_apply, RingHom.comp_apply,
        (Ideal.Quotient.eq_zero_iff_mem (I := extendedIdeal I)).mpr
          (C_mem_extendedIdeal_iff.mpr hx),
        map_zero]⟩
  left_inv p := Subtype.ext <| by
    dsimp only; rw [Ideal.Quotient.lift_comp_mk, Equiv.symm_apply_apply]
  right_inv g := Ideal.Quotient.ringHom_ext <| by
    dsimp only; rw [Ideal.Quotient.lift_comp_mk, Equiv.apply_symm_apply]

/-- Applying `quotientCoordinateChangeLift I p` to the quotient class of `q` agrees with
`coordinateChangeLift p.val q`. -/
@[simp, grind =]
theorem quotientCoordinateChangeLift_mk {R : Type*} [CommRing R] (I : Ideal LazardRing)
    (p : {p : {F : FormalGroup R // F.IsComm} × (FormalCoordinate.linearCoeff (R := R)).ker //
      I ≤ RingHom.ker (lift p.1)})
    (q : MvPolynomial ℕ+ LazardRing) :
    quotientCoordinateChangeLift I p (Ideal.Quotient.mk (extendedIdeal I) q) =
      coordinateChangeLift p.val q := by
  rw [quotientCoordinateChangeLift]; rfl

/-- Composing `quotientCoordinateChangeLift I p` with `quotientLeftUnit I` recovers the descended
Lazard classifying map of `p.val.1`. -/
@[simp, grind =]
theorem quotientCoordinateChangeLift_comp_quotientLeftUnit {R : Type*} [CommRing R]
    (I : Ideal LazardRing)
    (p : {p : {F : FormalGroup R // F.IsComm} × (FormalCoordinate.linearCoeff (R := R)).ker //
      I ≤ RingHom.ker (lift p.1)}) :
    (quotientCoordinateChangeLift I p).comp (quotientLeftUnit I) =
      Ideal.Quotient.lift I (lift p.val.1) (fun _ hx ↦ RingHom.mem_ker.mp (p.property hx)) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by simp)

/-- For an invariant ideal `I`, transporting `F` along a strict coordinate `φ` preserves
annihilation of `I` by the Lazard classifying map. -/
theorem smul_mem_ker_lift_of_hopfInvariant {R : Type*} [CommRing R]
    (I : Ideal LazardRing) [IsHopfInvariantIdeal I]
    (p : {p : {F : FormalGroup R // F.IsComm} × (FormalCoordinate.linearCoeff (R := R)).ker //
      I ≤ RingHom.ker (lift p.1)}) :
    ∀ x ∈ I, (lift ⟨p.val.2.1 • p.val.1.1, have := p.val.1.2; inferInstance⟩) x = 0 := by
  have : p.val.1.1.IsComm := p.val.1.2
  have : (FormalGroup.smulIso p.val.2.1 p.val.1.1).IsStrict :=
    (FormalGroup.isStrict_smulIso_iff p.val.2.1 p.val.1.1).mpr (MonoidHom.mem_ker.mp p.val.2.2)
  have hker := (le_ker_lift_iff_of_strictIso I (FormalGroup.smulIso p.val.2.1 p.val.1.1)).mp
    p.property
  exact fun _ hx ↦ RingHom.mem_ker.mp (hker hx)

/-- Composing `quotientCoordinateChangeLift I p` with `quotientRightUnit I` recovers the descended
Lazard classifying map of the transported formal group law `p.val.2.1 • p.val.1.1`. -/
@[simp, grind =]
theorem quotientCoordinateChangeLift_comp_quotientRightUnit {R : Type*} [CommRing R]
    (I : Ideal LazardRing) [IsHopfInvariantIdeal I]
    (p : {p : {F : FormalGroup R // F.IsComm} × (FormalCoordinate.linearCoeff (R := R)).ker //
      I ≤ RingHom.ker (lift p.1)}) :
    (quotientCoordinateChangeLift I p).comp (quotientRightUnit I) =
      Ideal.Quotient.lift I
        (lift ⟨p.val.2.1 • p.val.1.1, have := p.val.1.2; inferInstance⟩)
        (smul_mem_ker_lift_of_hopfInvariant I p) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by
    simp only [RingHom.comp_apply, quotientRightUnit_mk, quotientCoordinateChangeLift_mk,
      Ideal.Quotient.lift_mk]
    exact RingHom.congr_fun (coordinateChangeLift_comp_rightUnit p.val) x)

/-- The first component of `(quotientCoordinateChangeLift I).symm g` is the formal group law
classified by `g ∘ quotientLeftUnit I`. -/
@[simp, grind =]
theorem quotientCoordinateChangeLift_symm_apply_fst {R : Type*} [CommRing R]
    (I : Ideal LazardRing)
    (g : (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) :
    ((quotientCoordinateChangeLift I).symm g).val.1 =
      lift.symm ((g.comp (quotientLeftUnit I)).comp (Ideal.Quotient.mk I)) := by
  have h : ((quotientCoordinateChangeLift I).symm g).val =
      coordinateChangeLift.symm (g.comp (Ideal.Quotient.mk (extendedIdeal I))) := by
    rw [quotientCoordinateChangeLift]; rfl
  rw [h, coordinateChangeLift_symm_apply_fst]
  exact congrArg lift.symm (RingHom.ext fun x ↦ by simp)

/-- The second component of `(quotientCoordinateChangeLift I).symm g` is the strict formal
coordinate whose coefficients are the images of the indeterminates `X i` under `g`. -/
@[simp, grind =]
theorem quotientCoordinateChangeLift_symm_apply_snd {R : Type*} [CommRing R]
    (I : Ideal LazardRing)
    (g : (MvPolynomial ℕ+ LazardRing ⧸ extendedIdeal I) →+* R) :
    ((quotientCoordinateChangeLift I).symm g).val.2 =
      FormalCoordinate.strictCoeffsEquiv
        fun i : ℕ+ ↦ g (Ideal.Quotient.mk (extendedIdeal I) (X i)) := by
  have h : ((quotientCoordinateChangeLift I).symm g).val =
      coordinateChangeLift.symm (g.comp (Ideal.Quotient.mk (extendedIdeal I))) := by
    rw [quotientCoordinateChangeLift]; rfl
  rw [h, coordinateChangeLift_symm_apply_snd]
  rfl

end PaperLib.LazardRing
