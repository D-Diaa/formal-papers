module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.AlgebraicGeometry.SpecialFiber.EffectiveCartier

import TauCeti.AlgebraicGeometry.SpecialFiber.Components

/-!
# Infinitesimal Special Fibers, Ideal-Sheaf Powers, and Order-of-Thickening Calculus

For a local commutative ring $(R, \mathfrak{m}_R)$ with residue field $k = R / \mathfrak{m}_R$,
closed point $s = [\mathfrak{m}_R] \in \mathrm{Spec}(R)$, and a scheme morphism
$f : X \to \mathrm{Spec}(R)$, this module constructs the canonical tower of infinitesimal special
fibers $X_n := X \times_{\mathrm{Spec}(R)} \mathrm{Spec}(R / \mathfrak{m}_R^{n+1})$, proves its
ideal-sheaf power law, zeroth-order comparison, and flat principal effective Cartier trivialization,
and characterizes the thickening hierarchy of its transition morphisms.

## Main declarations

* `PaperLib.AlgebraicGeometry.infinitesimalSpecialFiber`,
  `PaperLib.AlgebraicGeometry.infinitesimalSpecialFiberι`,
  `PaperLib.AlgebraicGeometry.maximalIdealQuotientFactor`,
  `PaperLib.AlgebraicGeometry.infinitesimalSpecialFiberTransition`: order-$n$ infinitesimal
  special fibers and transition morphisms.
* `PaperLib.AlgebraicGeometry.ker_infinitesimalSpecialFiberι_eq_pow`,
  `PaperLib.AlgebraicGeometry.infinitesimalSpecialFiberIsoSubscheme`,
  `PaperLib.AlgebraicGeometry.quotientMaximalIdealPowOneEquivResidueField`,
  `PaperLib.AlgebraicGeometry.specialFiberIsoInfinitesimalZero`,
  `PaperLib.AlgebraicGeometry.isEffectiveCartier_ker_infinitesimalSpecialFiberι`,
  `PaperLib.AlgebraicGeometry.unitIsoKerInfinitesimalSpecialFiberι`,
  `PaperLib.AlgebraicGeometry.mk_toInvertibleSheaf_ker_infinitesimalSpecialFiberι`: ideal-sheaf
  power law, zeroth-order comparison $X_s \cong X_0$, effective Cartier structure, and Picard
  triviality.
* `PaperLib.AlgebraicGeometry.isThickening_infinitesimalSpecialFiberTransition`,
  `PaperLib.AlgebraicGeometry.range_infinitesimalSpecialFiberι`,
  `PaperLib.AlgebraicGeometry.isFirstOrderThickening_infinitesimalSpecialFiberTransition_of_le`,
  `PaperLib.AlgebraicGeometry.isFirstOrderThickening_infinitesimalSpecialFiberTransition_id_iff`,
  `PaperLib.AlgebraicGeometry.not_isFirstOrderThickening_transition_zero_two_powerSeries_rat`:
  thickenings, topological invariance, first-order criterion, and separation witnesses over
  $\mathbb{Q}[\![X]\!]$.

## References

* D. Eisenbud and J. Harris, *The Geometry of Schemes*, Graduate Texts in Mathematics 197,
  Springer, 2000, doi:10.1007/b97680.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  doi:10.1007/978-1-4757-3849-0.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics 6,
  Oxford University Press, 2002, doi:10.1093/oso/9780198502845.001.0001.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8, Cambridge
  University Press, 1987, doi:10.1017/cbo9781139171762.

## Tags

scheme, special fiber, infinitesimal neighborhood, thickening, first-order thickening,
effective Cartier divisor
-/

public section

noncomputable section

open CategoryTheory Limits Opposite IsLocalRing TauCeti TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-! ### 1. Order-$n$ Infinitesimal Special Fibers and Transition Morphisms -/

section Definitions

variable (R : Type u) [CommRing R] [IsLocalRing R]
variable (n : ℕ) {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- The order-$n$ infinitesimal special fiber
$X_n := X \times_{\mathrm{Spec}(R)} \mathrm{Spec}(R / \mathfrak{m}_R^{n+1})$ of a scheme $X$ over
a local commutative ring $R$. -/
noncomputable abbrev infinitesimalSpecialFiber :
    Over (Spec (.of (R ⧸ maximalIdeal R ^ (n + 1)))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)))))).obj
    (Over.mk toBase)

/-- Explicit pullback definition of `PaperLib.AlgebraicGeometry.infinitesimalSpecialFiber`. -/
lemma infinitesimalSpecialFiber_def :
    infinitesimalSpecialFiber R n toBase =
      (Over.pullback
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)))))).obj
        (Over.mk toBase) := rfl

/-- The canonical first projection $\iota_n : X_n \to X$ from the order-$n$ infinitesimal special
fiber to the ambient scheme $X$. -/
noncomputable abbrev infinitesimalSpecialFiberι :
    (infinitesimalSpecialFiber R n toBase).left ⟶ X :=
  pullback.fst toBase
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)))))

/-- Explicit pullback-projection definition of
`PaperLib.AlgebraicGeometry.infinitesimalSpecialFiberι`. -/
lemma infinitesimalSpecialFiberι_def :
    infinitesimalSpecialFiberι R n toBase =
      pullback.fst toBase
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))))) := rfl

/-- The structure morphism $f_n : X_n \to \mathrm{Spec}(R / \mathfrak{m}_R^{n+1})$ of $X_n$ is the
second pullback projection. -/
@[simp, grind =]
lemma infinitesimalSpecialFiber_hom :
    (infinitesimalSpecialFiber R n toBase).hom =
      pullback.snd toBase
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))))) := rfl

/-- The projections $\iota_n$ and $f_n$ commute over $\mathrm{Spec}(R)$. -/
@[reassoc (attr := simp), grind =]
lemma infinitesimalSpecialFiberι_toBase :
    infinitesimalSpecialFiberι R n toBase ≫ toBase =
      (infinitesimalSpecialFiber R n toBase).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)))) :=
  pullback.condition

/-- The defining square of the order-$n$ infinitesimal special fiber is a pullback square. -/
lemma isPullback_infinitesimalSpecialFiber :
    IsPullback (infinitesimalSpecialFiberι R n toBase)
      (infinitesimalSpecialFiber R n toBase).hom toBase
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))))) := by
  rw [infinitesimalSpecialFiber_hom]
  exact IsPullback.of_hasPullback _ _

/-- For every $n \in \mathbb{N}$, $\mathrm{Spec}(R / \mathfrak{m}_R^{n+1}) \to \mathrm{Spec}(R)$ is
a closed immersion. -/
lemma isClosedImmersion_Spec_map_quotient_maximalIdeal_pow :
    IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))))) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- For every $n \in \mathbb{N}$, the projection $\iota_n : X_n \to X$ is a closed immersion. -/
lemma isClosedImmersion_infinitesimalSpecialFiberι :
    IsClosedImmersion (infinitesimalSpecialFiberι R n toBase) := by
  let : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))))) :=
    isClosedImmersion_Spec_map_quotient_maximalIdeal_pow R n
  exact inferInstance

end Definitions

section Transitions

variable (R : Type u) [CommRing R] [IsLocalRing R]
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- For $m \le n$, the canonical surjective quotient ring homomorphism
$q_{m, n} : R / \mathfrak{m}_R^{n+1} \twoheadrightarrow R / \mathfrak{m}_R^{m+1}$ induced by
$\mathfrak{m}_R^{n+1} \subseteq \mathfrak{m}_R^{m+1}$. -/
def maximalIdealQuotientFactor {m n : ℕ} (hmn : m ≤ n) :
    (R ⧸ maximalIdeal R ^ (n + 1)) →+* (R ⧸ maximalIdeal R ^ (m + 1)) :=
  Ideal.quotientMap (maximalIdeal R ^ (m + 1)) (RingHom.id R)
    (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))

/-- Explicit `Ideal.quotientMap` presentation of
`PaperLib.AlgebraicGeometry.maximalIdealQuotientFactor`. -/
lemma maximalIdealQuotientFactor_def {m n : ℕ} (hmn : m ≤ n) :
    maximalIdealQuotientFactor R hmn =
      Ideal.quotientMap (maximalIdeal R ^ (m + 1)) (RingHom.id R)
        (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn)) := by
  rw [maximalIdealQuotientFactor]

/-- Agreement of `PaperLib.AlgebraicGeometry.maximalIdealQuotientFactor` with
`Ideal.Quotient.factor`. -/
lemma maximalIdealQuotientFactor_eq_factor {m n : ℕ} (hmn : m ≤ n) :
    maximalIdealQuotientFactor R hmn =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn)) := by
  ext x; rfl

/-- Evaluation of $q_{m, n}$ on the class of $r \in R$ modulo $\mathfrak{m}_R^{n+1}$. -/
@[simp, grind =]
lemma maximalIdealQuotientFactor_mk {m n : ℕ} (hmn : m ≤ n) (r : R) :
    maximalIdealQuotientFactor R hmn (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)) r) =
      Ideal.Quotient.mk (maximalIdeal R ^ (m + 1)) r := by
  rw [maximalIdealQuotientFactor]; rfl

/-- Composing $q_{m, n}$ with the quotient map modulo $\mathfrak{m}_R^{n+1}$ gives the quotient
map modulo $\mathfrak{m}_R^{m+1}$. -/
@[simp, grind =]
lemma maximalIdealQuotientFactor_comp_mk {m n : ℕ} (hmn : m ≤ n) :
    (maximalIdealQuotientFactor R hmn).comp (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))) =
      Ideal.Quotient.mk (maximalIdeal R ^ (m + 1)) := by
  ext r; simp

/-- For $m = n$, the quotient transition $q_{n, n}$ is the identity ring homomorphism. -/
@[simp, grind =]
lemma maximalIdealQuotientFactor_refl {n : ℕ} (h : n ≤ n) :
    maximalIdealQuotientFactor R h = RingHom.id (R ⧸ maximalIdeal R ^ (n + 1)) := by
  apply Ideal.Quotient.ringHom_ext; ext r; simp

/-- Functoriality of quotient transitions: $q_{m, n} \circ q_{n, p} = q_{m, p}$ for
$m \le n \le p$. -/
@[simp, grind =]
lemma maximalIdealQuotientFactor_comp {m n p : ℕ} (hmn : m ≤ n) (hnp : n ≤ p) :
    (maximalIdealQuotientFactor R hmn).comp (maximalIdealQuotientFactor R hnp) =
      maximalIdealQuotientFactor R (hmn.trans hnp) := by
  apply Ideal.Quotient.ringHom_ext; ext r; simp

/-- Pointwise functoriality of quotient transitions: $q_{m, n}(q_{n, p}(x)) = q_{m, p}(x)$. -/
@[simp, grind =]
lemma maximalIdealQuotientFactor_apply_maximalIdealQuotientFactor
    {m n p : ℕ} (hmn : m ≤ n) (hnp : n ≤ p) (x : R ⧸ maximalIdeal R ^ (p + 1)) :
    maximalIdealQuotientFactor R hmn (maximalIdealQuotientFactor R hnp x) =
      maximalIdealQuotientFactor R (hmn.trans hnp) x := by
  rw [← RingHom.comp_apply, maximalIdealQuotientFactor_comp]

/-- The quotient transition homomorphism $q_{m, n}$ is surjective for every $m \le n$. -/
lemma maximalIdealQuotientFactor_surjective {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (maximalIdealQuotientFactor R hmn) := by
  rw [maximalIdealQuotientFactor_eq_factor]
  exact Ideal.Quotient.factor_surjective _

/-- Compatibility of $\mathrm{Spec}(q_{m, n})$ with the closed immersions into
$\mathrm{Spec}(R)$. -/
@[reassoc (attr := simp), grind =]
lemma Spec_map_maximalIdealQuotientFactor_comp_mk {m n : ℕ} (hmn : m ≤ n) :
    Spec.map (CommRingCat.ofHom (maximalIdealQuotientFactor R hmn)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (m + 1)))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, maximalIdealQuotientFactor_comp_mk]

/-- For $m \le n$, the canonical infinitesimal transition morphism $\tau_{m, n} : X_m \to X_n$
induced by $\iota_m$ and $\mathrm{Spec}(q_{m, n}) \circ f_m$. -/
noncomputable def infinitesimalSpecialFiberTransition {m n : ℕ} (hmn : m ≤ n) :
    (infinitesimalSpecialFiber R m toBase).left ⟶
      (infinitesimalSpecialFiber R n toBase).left :=
  (isPullback_infinitesimalSpecialFiber R n toBase).lift
    (infinitesimalSpecialFiberι R m toBase)
    ((infinitesimalSpecialFiber R m toBase).hom ≫
      Spec.map (CommRingCat.ofHom (maximalIdealQuotientFactor R hmn)))
    (by rw [Category.assoc, Spec_map_maximalIdealQuotientFactor_comp_mk,
      infinitesimalSpecialFiberι_toBase])

/-- Explicit pullback-lift formula for
`PaperLib.AlgebraicGeometry.infinitesimalSpecialFiberTransition`. -/
lemma infinitesimalSpecialFiberTransition_def {m n : ℕ} (hmn : m ≤ n) :
    infinitesimalSpecialFiberTransition R toBase hmn =
      (isPullback_infinitesimalSpecialFiber R n toBase).lift
        (infinitesimalSpecialFiberι R m toBase)
        ((infinitesimalSpecialFiber R m toBase).hom ≫
          Spec.map (CommRingCat.ofHom (maximalIdealQuotientFactor R hmn)))
        (by rw [Category.assoc, Spec_map_maximalIdealQuotientFactor_comp_mk,
          infinitesimalSpecialFiberι_toBase]) := by
  rw [infinitesimalSpecialFiberTransition]

/-- Compatibility of $\tau_{m, n} : X_m \to X_n$ with the projections $\iota_n$ and $\iota_m$ to
$X$. -/
@[reassoc (attr := simp), grind =]
lemma infinitesimalSpecialFiberTransition_comp_infinitesimalSpecialFiberι
    {m n : ℕ} (hmn : m ≤ n) :
    infinitesimalSpecialFiberTransition R toBase hmn ≫
        infinitesimalSpecialFiberι R n toBase =
      infinitesimalSpecialFiberι R m toBase :=
  (isPullback_infinitesimalSpecialFiber R n toBase).lift_fst _ _ _

/-- Compatibility of $\tau_{m, n} : X_m \to X_n$ with the structure morphisms $f_m$ and $f_n$. -/
@[reassoc, grind =]
lemma infinitesimalSpecialFiberTransition_comp_hom {m n : ℕ} (hmn : m ≤ n) :
    infinitesimalSpecialFiberTransition R toBase hmn ≫
        (infinitesimalSpecialFiber R n toBase).hom =
      (infinitesimalSpecialFiber R m toBase).hom ≫
        Spec.map (CommRingCat.ofHom (maximalIdealQuotientFactor R hmn)) :=
  (isPullback_infinitesimalSpecialFiber R n toBase).lift_snd _ _ _

/-- Simp-normal form of `infinitesimalSpecialFiberTransition_comp_hom` in terms of
`pullback.snd`. -/
@[reassoc (attr := simp), grind =]
lemma infinitesimalSpecialFiberTransition_comp_snd {m n : ℕ} (hmn : m ≤ n) :
    infinitesimalSpecialFiberTransition R toBase hmn ≫
        pullback.snd toBase
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))))) =
      (infinitesimalSpecialFiber R m toBase).hom ≫
        Spec.map (CommRingCat.ofHom (maximalIdealQuotientFactor R hmn)) :=
  (isPullback_infinitesimalSpecialFiber R n toBase).lift_snd _ _ _

/-- Uniqueness characterization of $\tau_{m, n} : X_m \to X_n$ by its compositions with both
projections of $X_n$. -/
theorem eq_infinitesimalSpecialFiberTransition_iff {m n : ℕ} (hmn : m ≤ n)
    (g : (infinitesimalSpecialFiber R m toBase).left ⟶
      (infinitesimalSpecialFiber R n toBase).left) :
    g = infinitesimalSpecialFiberTransition R toBase hmn ↔
      g ≫ infinitesimalSpecialFiberι R n toBase = infinitesimalSpecialFiberι R m toBase ∧
        g ≫ (infinitesimalSpecialFiber R n toBase).hom =
          (infinitesimalSpecialFiber R m toBase).hom ≫
            Spec.map (CommRingCat.ofHom (maximalIdealQuotientFactor R hmn)) := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨infinitesimalSpecialFiberTransition_comp_infinitesimalSpecialFiberι R toBase hmn,
      infinitesimalSpecialFiberTransition_comp_hom R toBase hmn⟩
  · exact (isPullback_infinitesimalSpecialFiber R n toBase).hom_ext
      (h1.trans
        (infinitesimalSpecialFiberTransition_comp_infinitesimalSpecialFiberι R toBase hmn).symm)
      (h2.trans (infinitesimalSpecialFiberTransition_comp_hom R toBase hmn).symm)

end Transitions

/-! ### 2. Ideal-Sheaf Power Law, Zeroth-Order Comparison, and Principal Cartier Structure -/

section IdealPowerAndZero

variable (R : Type u) [CommRing R] [IsLocalRing R]
variable (n : ℕ) {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- The kernel ideal sheaf of $\iota_n : X_n \hookrightarrow X$ is the quasi-coherent ideal sheaf
$(\mathfrak{m}_R^{n+1}) \cdot \mathcal{O}_X$. -/
theorem ker_infinitesimalSpecialFiberι :
    (infinitesimalSpecialFiberι R n toBase).ker =
      Scheme.IdealSheafData.ofIdealTop
        ((maximalIdeal R ^ (n + 1)).map
          (toBase.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom)) := by
  have := isClosedImmersion_Spec_map_quotient_maximalIdeal_pow R n
  rw [infinitesimalSpecialFiberι, Scheme.Hom.ker_pullback_fst_Spec_map, CommRingCat.hom_ofHom,
    Ideal.mk_ker]

/-- **Ideal-sheaf power law for infinitesimal special fibers.** For every $n \in \mathbb{N}$,
$\ker(\iota_n) = (\ker(\iota_s))^{n+1}$. -/
theorem ker_infinitesimalSpecialFiberι_eq_pow :
    (infinitesimalSpecialFiberι R n toBase).ker = (specialFiberι R toBase).ker ^ (n + 1) := by
  rw [ker_infinitesimalSpecialFiberι, ker_specialFiberι, Ideal.map_pow,
    Scheme.IdealSheafData.ofIdealTop_pow]

/-- Canonical closed-subscheme isomorphism $X_n \cong V((\ker \iota_s)^{n+1})$. -/
noncomputable def infinitesimalSpecialFiberIsoSubscheme :
    (infinitesimalSpecialFiber R n toBase).left ≅
      ((specialFiberι R toBase).ker ^ (n + 1)).subscheme :=
  let : IsClosedImmersion (infinitesimalSpecialFiberι R n toBase) :=
    isClosedImmersion_infinitesimalSpecialFiberι R n toBase
  have h := (Scheme.IdealSheafData.ker_subschemeι _).trans
    (ker_infinitesimalSpecialFiberι_eq_pow R n toBase).symm
  let : IsIso (IsClosedImmersion.lift _ (infinitesimalSpecialFiberι R n toBase) h.le) :=
    IsClosedImmersion.isIso_lift _ (infinitesimalSpecialFiberι R n toBase) h
  asIso (IsClosedImmersion.lift _ (infinitesimalSpecialFiberι R n toBase) h.le)

/-- Compatibility of `(infinitesimalSpecialFiberIsoSubscheme R n toBase).hom` with `subschemeι`
and $\iota_n$. -/
@[reassoc (attr := simp), grind =]
lemma infinitesimalSpecialFiberIsoSubscheme_hom_subschemeι :
    (infinitesimalSpecialFiberIsoSubscheme R n toBase).hom ≫
        ((specialFiberι R toBase).ker ^ (n + 1)).subschemeι =
      infinitesimalSpecialFiberι R n toBase := by
  let : IsClosedImmersion (infinitesimalSpecialFiberι R n toBase) :=
    isClosedImmersion_infinitesimalSpecialFiberι R n toBase
  exact IsClosedImmersion.lift_fac _ _ _

/-- Compatibility of `(infinitesimalSpecialFiberIsoSubscheme R n toBase).inv` with $\iota_n$ and
`subschemeι`. -/
@[reassoc (attr := simp), grind =]
lemma infinitesimalSpecialFiberIsoSubscheme_inv_infinitesimalSpecialFiberι :
    (infinitesimalSpecialFiberIsoSubscheme R n toBase).inv ≫
        infinitesimalSpecialFiberι R n toBase =
      ((specialFiberι R toBase).ker ^ (n + 1)).subschemeι := by
  rw [Iso.inv_comp_eq, infinitesimalSpecialFiberIsoSubscheme_hom_subschemeι]

/-- The closed subscheme cut out by $(\ker \iota_s)^{n+1}$ fits into a cartesian square over
$\mathrm{Spec}(R)$ and $\mathrm{Spec}(R / \mathfrak{m}_R^{n+1})$. -/
theorem isPullback_subschemeι_infinitesimalSpecialFiber :
    IsPullback (((specialFiberι R toBase).ker ^ (n + 1)).subschemeι)
      ((infinitesimalSpecialFiberIsoSubscheme R n toBase).inv ≫
        (infinitesimalSpecialFiber R n toBase).hom)
      toBase (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))))) :=
  (isPullback_infinitesimalSpecialFiber R n toBase).of_iso
    (infinitesimalSpecialFiberIsoSubscheme R n toBase) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans
      (infinitesimalSpecialFiberIsoSubscheme_hom_subschemeι R n toBase).symm)
    (by rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]) (by simp) (by simp)

/-- Canonical ring isomorphism $R / \mathfrak{m}_R^1 \xrightarrow{\sim} k$. -/
def quotientMaximalIdealPowOneEquivResidueField :
    (R ⧸ maximalIdeal R ^ 1) ≃+* ResidueField R :=
  Ideal.quotEquivOfEq (pow_one (maximalIdeal R))

/-- Explicit `Ideal.quotEquivOfEq` formula for
`PaperLib.AlgebraicGeometry.quotientMaximalIdealPowOneEquivResidueField`. -/
lemma quotientMaximalIdealPowOneEquivResidueField_def :
    quotientMaximalIdealPowOneEquivResidueField R =
      Ideal.quotEquivOfEq (pow_one (maximalIdeal R)) := by
  rw [quotientMaximalIdealPowOneEquivResidueField]

/-- Evaluation of $R / \mathfrak{m}_R^1 \xrightarrow{\sim} k$ on residue classes modulo
$\mathfrak{m}_R^1$. -/
@[simp, grind =]
lemma quotientMaximalIdealPowOneEquivResidueField_mk (r : R) :
    quotientMaximalIdealPowOneEquivResidueField R (Ideal.Quotient.mk (maximalIdeal R ^ 1) r) =
      residue R r := by
  rw [quotientMaximalIdealPowOneEquivResidueField]; rfl

/-- Evaluation of the inverse $k \xrightarrow{\sim} R / \mathfrak{m}_R^1$ on `residue R r`. -/
@[simp, grind =]
lemma quotientMaximalIdealPowOneEquivResidueField_symm_residue (r : R) :
    (quotientMaximalIdealPowOneEquivResidueField R).symm (residue R r) =
      Ideal.Quotient.mk (maximalIdeal R ^ 1) r := by
  rw [quotientMaximalIdealPowOneEquivResidueField]; rfl

/-- Evaluation of `(quotientMaximalIdealPowOneEquivResidueField R).symm` on `algebraMap` images. -/
lemma quotientMaximalIdealPowOneEquivResidueField_symm_algebraMap (r : R) :
    (quotientMaximalIdealPowOneEquivResidueField R).symm (algebraMap R (ResidueField R) r) =
      Ideal.Quotient.mk (maximalIdeal R ^ 1) r := by
  rw [ResidueField.algebraMap_eq, quotientMaximalIdealPowOneEquivResidueField_symm_residue]

/-- Canonical scheme isomorphism $\mathrm{Spec}(R / \mathfrak{m}_R^1) \cong \mathrm{Spec}(k)$
induced by `PaperLib.AlgebraicGeometry.quotientMaximalIdealPowOneEquivResidueField`. -/
noncomputable def specQuotientMaximalIdealPowOneIso :
    Spec (.of (R ⧸ maximalIdeal R ^ 1)) ≅ Spec (.of (ResidueField R)) :=
  Scheme.Spec.mapIso (quotientMaximalIdealPowOneEquivResidueField R).symm.toCommRingCatIso.op

/-- Explicit `Scheme.Spec.mapIso` definition of
`PaperLib.AlgebraicGeometry.specQuotientMaximalIdealPowOneIso`. -/
lemma specQuotientMaximalIdealPowOneIso_def :
    specQuotientMaximalIdealPowOneIso R =
      Scheme.Spec.mapIso
        (quotientMaximalIdealPowOneEquivResidueField R).symm.toCommRingCatIso.op := by
  rw [specQuotientMaximalIdealPowOneIso]

/-- Compatibility of `(specQuotientMaximalIdealPowOneIso R).hom` with the residue-field closed
immersion into $\mathrm{Spec}(R)$. -/
@[reassoc (attr := simp), grind =]
lemma specQuotientMaximalIdealPowOneIso_hom_residue :
    (specQuotientMaximalIdealPowOneIso R).hom ≫
        Spec.map (CommRingCat.ofHom (residue R)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ 1))) := by
  dsimp [specQuotientMaximalIdealPowOneIso, quotientMaximalIdealPowOneEquivResidueField]
  rw [← Spec.map_comp]; congr 1

/-- Compatibility of `PaperLib.AlgebraicGeometry.specQuotientMaximalIdealPowOneIso` with
`algebraMap R (ResidueField R)`. -/
@[reassoc]
lemma specQuotientMaximalIdealPowOneIso_hom_algebraMap :
    (specQuotientMaximalIdealPowOneIso R).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ 1))) := by
  rw [ResidueField.algebraMap_eq, specQuotientMaximalIdealPowOneIso_hom_residue]

/-- Compatibility of `(specQuotientMaximalIdealPowOneIso R).inv` with the closed immersion of
$\mathrm{Spec}(R / \mathfrak{m}_R^1)$ into $\mathrm{Spec}(R)$. -/
@[reassoc (attr := simp), grind =]
lemma specQuotientMaximalIdealPowOneIso_inv_mk :
    (specQuotientMaximalIdealPowOneIso R).inv ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ 1))) =
      Spec.map (CommRingCat.ofHom (residue R)) := by
  rw [Iso.inv_comp_eq, specQuotientMaximalIdealPowOneIso_hom_residue]

/-- After composing with `(specQuotientMaximalIdealPowOneIso R).inv`, $X_s$ forms a pullback square
over $\mathrm{Spec}(R / \mathfrak{m}_R^1)$. -/
lemma isPullback_specialFiber_infinitesimalZero :
    IsPullback (specialFiberι R toBase)
      ((specialFiber R toBase).hom ≫ (specQuotientMaximalIdealPowOneIso R).inv)
      toBase (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ 1)))) := by
  refine (isPullback_specialFiber R toBase).of_iso (Iso.refl _) (Iso.refl _)
    (specQuotientMaximalIdealPowOneIso R).symm (Iso.refl _) ?_ rfl (by simp) ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · simp [ResidueField.algebraMap_eq]

/-- **Zeroth-order comparison isomorphism $X_s \cong X_0$.** At $n = 0$, the special fiber $X_s$ is
canonically isomorphic to the zeroth-order infinitesimal special fiber $X_0$. -/
noncomputable def specialFiberIsoInfinitesimalZero :
    (specialFiber R toBase).left ≅ (infinitesimalSpecialFiber R 0 toBase).left :=
  (isPullback_specialFiber_infinitesimalZero R toBase).isoIsPullback X
    (Spec (.of (R ⧸ maximalIdeal R ^ 1))) (isPullback_infinitesimalSpecialFiber R 0 toBase)

/-- Compatibility of `(specialFiberIsoInfinitesimalZero R toBase).hom` with $\iota_0$ and
$\iota_s$. -/
@[reassoc (attr := simp), grind =]
lemma specialFiberIsoInfinitesimalZero_hom_infinitesimalSpecialFiberι :
    (specialFiberIsoInfinitesimalZero R toBase).hom ≫
        infinitesimalSpecialFiberι R 0 toBase =
      specialFiberι R toBase :=
  (isPullback_specialFiber_infinitesimalZero R toBase).isoIsPullback_hom_fst _ _
    (isPullback_infinitesimalSpecialFiber R 0 toBase)

/-- Compatibility of `(specialFiberIsoInfinitesimalZero R toBase).inv` with $\iota_s$ and
$\iota_0$. -/
@[reassoc (attr := simp), grind =]
lemma specialFiberIsoInfinitesimalZero_inv_specialFiberι :
    (specialFiberIsoInfinitesimalZero R toBase).inv ≫ specialFiberι R toBase =
      infinitesimalSpecialFiberι R 0 toBase :=
  (isPullback_specialFiber_infinitesimalZero R toBase).isoIsPullback_inv_fst _ _
    (isPullback_infinitesimalSpecialFiber R 0 toBase)

/-- Compatibility of $X_s \xrightarrow{\sim} X_0$ with the base projections to $\mathrm{Spec}(k)$
and $\mathrm{Spec}(R / \mathfrak{m}_R^1)$. -/
@[reassoc, grind =]
lemma specialFiberIsoInfinitesimalZero_hom_hom :
    (specialFiberIsoInfinitesimalZero R toBase).hom ≫
        (infinitesimalSpecialFiber R 0 toBase).hom =
      (specialFiber R toBase).hom ≫ (specQuotientMaximalIdealPowOneIso R).inv :=
  (isPullback_specialFiber_infinitesimalZero R toBase).isoIsPullback_hom_snd _ _
    (isPullback_infinitesimalSpecialFiber R 0 toBase)

/-- Simp-normal form of `specialFiberIsoInfinitesimalZero_hom_hom` in terms of `pullback.snd`. -/
@[reassoc (attr := simp), grind =]
lemma specialFiberIsoInfinitesimalZero_hom_snd :
    (specialFiberIsoInfinitesimalZero R toBase).hom ≫
        pullback.snd toBase
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ 1)))) =
      (specialFiber R toBase).hom ≫ (specQuotientMaximalIdealPowOneIso R).inv :=
  specialFiberIsoInfinitesimalZero_hom_hom R toBase

/-- Compatibility of $X_0 \xrightarrow{\sim} X_s$ with the base projections to
$\mathrm{Spec}(R / \mathfrak{m}_R^1)$ and $\mathrm{Spec}(k)$. -/
@[reassoc, grind =]
lemma specialFiberIsoInfinitesimalZero_inv_hom :
    (specialFiberIsoInfinitesimalZero R toBase).inv ≫ (specialFiber R toBase).hom =
      (infinitesimalSpecialFiber R 0 toBase).hom ≫ (specQuotientMaximalIdealPowOneIso R).hom := by
  rw [Iso.inv_comp_eq, ← Category.assoc, specialFiberIsoInfinitesimalZero_hom_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Simp-normal form of `specialFiberIsoInfinitesimalZero_inv_hom` in terms of `pullback.snd`. -/
@[simp, reassoc, grind =]
lemma specialFiberIsoInfinitesimalZero_inv_snd :
    (specialFiberIsoInfinitesimalZero R toBase).inv ≫
        pullback.snd toBase (Spec.map (CommRingCat.ofHom (residue R))) =
      (infinitesimalSpecialFiber R 0 toBase).hom ≫ (specQuotientMaximalIdealPowOneIso R).hom := by
  have h := specialFiberIsoInfinitesimalZero_inv_hom R toBase
  simp only [specialFiber_hom, ResidueField.algebraMap_eq] at h
  exact h

end IdealPowerAndZero

section PrincipalAndCartier

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable (n : ℕ) {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) {π : R}

/-- When $\mathfrak{m}_R = (\pi)$ is principal, $\ker(\iota_n)$ is globally generated by
$f^\#(\pi)^{n+1} \in \Gamma(X, \mathcal{O}_X)$. -/
theorem ker_infinitesimalSpecialFiberι_eq_ofIdealTop_span (hπ : maximalIdeal R = Ideal.span {π}) :
    (infinitesimalSpecialFiberι R n toBase).ker =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {(toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π)) ^ (n + 1)}) := by
  rw [ker_infinitesimalSpecialFiberι_eq_pow, ker_specialFiberι_eq_ofIdealTop_span toBase hπ,
    ← Scheme.IdealSheafData.ofIdealTop_pow, Ideal.span_singleton_pow]

private lemma ideal_ker_infinitesimalSpecialFiberι
    (hπ : maximalIdeal R = Ideal.span {π}) (U : X.affineOpens) :
    (infinitesimalSpecialFiberι R n toBase).ker.ideal U = Ideal.span
      {X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op
        ((toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π)) ^ (n + 1))} := by
  rw [ker_infinitesimalSpecialFiberι_eq_ofIdealTop_span n toBase hπ,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]

variable [Flat toBase]

/-- **Order-$n$ infinitesimal special fibers as effective Cartier divisors.** If
$\mathfrak{m}_R = (\pi)$ is generated by a nonzerodivisor $\pi \in R$ and
$f : X \to \mathrm{Spec}(R)$ is flat, then $\ker(\iota_n)$ is an effective Cartier ideal sheaf. -/
theorem isEffectiveCartier_ker_infinitesimalSpecialFiberι
    (hπ : maximalIdeal R = Ideal.span {π}) (hreg : IsSMulRegular R π) :
    (infinitesimalSpecialFiberι R n toBase).ker.IsEffectiveCartier := by
  rw [ker_infinitesimalSpecialFiberι_eq_ofIdealTop_span n toBase hπ, ← map_pow, ← map_pow]
  exact toBase.isEffectiveCartier_ofIdealTop_span_appTop
    (Scheme.isSMulRegular_ΓSpecIso_inv (hreg.pow (n + 1)))

/-- **Global trivialization of $\ker(\iota_n)$.** When $\mathfrak{m}_R = (\pi)$ is generated by a
nonzerodivisor $\pi \in R$ and $f : X \to \mathrm{Spec}(R)$ is flat, multiplication by
$f^\#(\pi)^{n+1}$ is an isomorphism $\mathcal{O}_X \xrightarrow{\sim} \ker(\iota_n)$. -/
def unitIsoKerInfinitesimalSpecialFiberι
    (hπ : maximalIdeal R = Ideal.span {π}) (hreg : IsSMulRegular R π) :
    SheafOfModules.unit X.ringCatSheaf ≅ (infinitesimalSpecialFiberι R n toBase).ker.sheaf :=
  (infinitesimalSpecialFiberι R n toBase).ker.unitIsoOfForallIdealEqSpan
    (fun U ↦ by
      rw [← map_pow, ← map_pow]
      exact toBase.isSMulRegular_map_appTop
        (Scheme.isSMulRegular_ΓSpecIso_inv (hreg.pow (n + 1))) U)
    (ideal_ker_infinitesimalSpecialFiberι n toBase hπ)

/-- Evaluation formula for `PaperLib.AlgebraicGeometry.unitIsoKerInfinitesimalSpecialFiberι` via
multiplication by the restriction of $f^\#(\pi)^{n+1}$. -/
@[grind =]
lemma sheafι_app_unitIsoKerInfinitesimalSpecialFiberι_hom
    (hπ : maximalIdeal R = Ideal.span {π}) (hreg : IsSMulRegular R π)
    (V : X.Opens) (r : Γ(X, V)) :
    Scheme.Modules.Hom.app (infinitesimalSpecialFiberι R n toBase).ker.sheafι V
        ((unitIsoKerInfinitesimalSpecialFiberι n toBase hπ hreg).hom.val.app (op V) r) =
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        ((toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π)) ^ (n + 1)) * r := by
  rw [unitIsoKerInfinitesimalSpecialFiberι]
  exact Scheme.IdealSheafData.sheafι_app_unitIsoOfForallIdealEqSpan_hom _ _ _ V r

/-- **Triviality of the Picard class of $\ker(\iota_n)$.** When $\mathfrak{m}_R = (\pi)$ is
generated by a nonzerodivisor $\pi \in R$ and $f : X \to \mathrm{Spec}(R)$ is flat, the invertible
sheaf associated to $\ker(\iota_n)$ has trivial class in $\mathrm{Pic}(X)$. -/
theorem mk_toInvertibleSheaf_ker_infinitesimalSpecialFiberι
    (hπ : maximalIdeal R = Ideal.span {π}) (hreg : IsSMulRegular R π)
    (h : (infinitesimalSpecialFiberι R n toBase).ker.IsEffectiveCartier) :
    AlgebraicGeometry.LineBundleClass.mk h.toInvertibleSheaf = 1 := by
  rw [AlgebraicGeometry.LineBundleClass.mk_eq_one_iff,
    Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
  exact ⟨(unitIsoKerInfinitesimalSpecialFiberι n toBase hπ hreg).symm⟩

end PrincipalAndCartier

section DiscreteValuationRing

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (n : ℕ) {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [Flat toBase]

/-- Over a discrete valuation ring $R$, every order-$n$ infinitesimal special fiber of a flat
morphism $f : X \to \mathrm{Spec}(R)$ is an effective Cartier divisor on $X$. -/
theorem isEffectiveCartier_ker_infinitesimalSpecialFiberι_of_isDiscreteValuationRing :
    (infinitesimalSpecialFiberι R n toBase).ker.IsEffectiveCartier := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact isEffectiveCartier_ker_infinitesimalSpecialFiberι n toBase
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ)
    (IsSMulRegular.of_ne_zero hπ.ne_zero)

/-- Over a discrete valuation ring $R$, the invertible ideal sheaf of every order-$n$ infinitesimal
special fiber of a flat morphism $f : X \to \mathrm{Spec}(R)$ has trivial class in
$\mathrm{Pic}(X)$. -/
@[simp]
theorem mk_toInvertibleSheaf_ker_infinitesimalSpecialFiberι_of_isDiscreteValuationRing
    (h : (infinitesimalSpecialFiberι R n toBase).ker.IsEffectiveCartier) :
    AlgebraicGeometry.LineBundleClass.mk h.toInvertibleSheaf = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact mk_toInvertibleSheaf_ker_infinitesimalSpecialFiberι n toBase
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ)
    (IsSMulRegular.of_ne_zero hπ.ne_zero) h

end DiscreteValuationRing

/-! ### 3. Thickening Hierarchy, First-Order Criterion, and Concrete Separation Witnesses -/

section ThickeningHierarchy

variable (R : Type u) [CommRing R] [IsLocalRing R]
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- Reflexivity of infinitesimal transitions: $\tau_{n, n} = \mathrm{id}_{X_n}$. -/
@[simp, grind =]
theorem infinitesimalSpecialFiberTransition_refl {n : ℕ} (h : n ≤ n) :
    infinitesimalSpecialFiberTransition R toBase h =
      𝟙 (infinitesimalSpecialFiber R n toBase).left := by
  symm; rw [eq_infinitesimalSpecialFiberTransition_iff]; simp

/-- Functoriality of infinitesimal transitions: for $m \le n \le p$,
`τ_{m, n} ≫ τ_{n, p} = τ_{m, p}` ($\tau_{n, p} \circ \tau_{m, n} = \tau_{m, p}$). -/
@[reassoc (attr := simp), grind =]
theorem infinitesimalSpecialFiberTransition_trans {m n p : ℕ} (hmn : m ≤ n) (hnp : n ≤ p) :
    infinitesimalSpecialFiberTransition R toBase hmn ≫
        infinitesimalSpecialFiberTransition R toBase hnp =
      infinitesimalSpecialFiberTransition R toBase (hmn.trans hnp) := by
  rw [eq_infinitesimalSpecialFiberTransition_iff]
  refine ⟨by simp, ?_⟩
  rw [Category.assoc, infinitesimalSpecialFiberTransition_comp_hom,
    infinitesimalSpecialFiberTransition_comp_hom_assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, maximalIdealQuotientFactor_comp]

/-- For every $m \le n$, $\tau_{m, n} : X_m \to X_n$, $f_m$, $f_n$, and $\mathrm{Spec}(q_{m, n})$
form a pullback square in the category of schemes. -/
theorem isPullback_infinitesimalSpecialFiberTransition {m n : ℕ} (hmn : m ≤ n) :
    IsPullback (infinitesimalSpecialFiberTransition R toBase hmn)
      (infinitesimalSpecialFiber R m toBase).hom
      (infinitesimalSpecialFiber R n toBase).hom
      (Spec.map (CommRingCat.ofHom (maximalIdealQuotientFactor R hmn))) := by
  refine IsPullback.of_right ?_ (infinitesimalSpecialFiberTransition_comp_hom R toBase hmn)
    (isPullback_infinitesimalSpecialFiber R n toBase)
  simpa using isPullback_infinitesimalSpecialFiber R m toBase

/-- For all $m \le n$ in $\mathbb{N}$, $\mathrm{Spec}(q_{m, n}) :
\mathrm{Spec}(R / \mathfrak{m}_R^{m+1}) \hookrightarrow \mathrm{Spec}(R / \mathfrak{m}_R^{n+1})$ is
a thickening of schemes. -/
theorem isThickening_Spec_map_maximalIdealQuotientFactor {m n : ℕ} (hmn : m ≤ n) :
    IsThickening (Spec.map (CommRingCat.ofHom (maximalIdealQuotientFactor R hmn))) := by
  rw [maximalIdealQuotientFactor_eq_factor]
  have hle : maximalIdeal R ^ (n + 1) ≤ maximalIdeal R ^ (m + 1) :=
    Ideal.pow_le_pow_right (Nat.succ_le_succ hmn)
  rw [IsThickening.SpecMap_iff _ (Ideal.Quotient.factor_surjective hle),
    CommRingCat.hom_ofHom, Ideal.Quotient.factor_ker]
  intro y hy
  rcases Ideal.mem_image_of_mem_map_of_surjective _ Ideal.Quotient.mk_surjective hy with
    ⟨x, hx, rfl⟩
  refine mem_nilradical.mpr ⟨n + 1, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  have hpow : x ^ (n + 1) ∈ (maximalIdeal R ^ (m + 1)) ^ (n + 1) := Ideal.pow_mem_pow hx (n + 1)
  rw [← pow_mul] at hpow
  exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) hpow

/-- **Every infinitesimal transition $\tau_{m, n} : X_m \hookrightarrow X_n$ ($m \le n$) is a
thickening of schemes.** -/
theorem isThickening_infinitesimalSpecialFiberTransition {m n : ℕ} (hmn : m ≤ n) :
    IsThickening (infinitesimalSpecialFiberTransition R toBase hmn) :=
  MorphismProperty.of_isPullback
    (isPullback_infinitesimalSpecialFiberTransition R toBase hmn).flip
    (isThickening_Spec_map_maximalIdealQuotientFactor R hmn)

/-- Every infinitesimal transition $\tau_{m, n} : X_m \to X_n$ ($m \le n$) is a closed immersion. -/
theorem isClosedImmersion_infinitesimalSpecialFiberTransition {m n : ℕ} (hmn : m ≤ n) :
    IsClosedImmersion (infinitesimalSpecialFiberTransition R toBase hmn) :=
  (isThickening_infinitesimalSpecialFiberTransition R toBase hmn).toIsClosedImmersion

/-- Every infinitesimal transition $\tau_{m, n} : X_m \to X_n$ ($m \le n$) is a universal
homeomorphism. -/
theorem isUniversalHomeomorphism_infinitesimalSpecialFiberTransition {m n : ℕ} (hmn : m ≤ n) :
    IsUniversalHomeomorphism (infinitesimalSpecialFiberTransition R toBase hmn) :=
  let : IsThickening (infinitesimalSpecialFiberTransition R toBase hmn) :=
    isThickening_infinitesimalSpecialFiberTransition R toBase hmn
  inferInstance

/-- **Topological invariance across the infinitesimal tower.** For every $n \in \mathbb{N}$, the
underlying image of $\iota_n : X_n \hookrightarrow X$ equals $f^{-1}(\{s\}) \subseteq X$. -/
theorem range_infinitesimalSpecialFiberι (n : ℕ) :
    Set.range (infinitesimalSpecialFiberι R n toBase) = toBase ⁻¹' {closedPoint R} := by
  let : IsThickening (infinitesimalSpecialFiberTransition R toBase (Nat.zero_le n)) :=
    isThickening_infinitesimalSpecialFiberTransition R toBase (Nat.zero_le n)
  have hsurj0 : Function.Surjective
      (infinitesimalSpecialFiberTransition R toBase (Nat.zero_le n)) :=
    (infinitesimalSpecialFiberTransition R toBase (Nat.zero_le n)).surjective
  have h0 : Set.range (infinitesimalSpecialFiberι R 0 toBase) =
      Set.range (specialFiberι R toBase) := by
    calc Set.range (infinitesimalSpecialFiberι R 0 toBase)
        = Set.range ((specialFiberIsoInfinitesimalZero R toBase).inv ≫ specialFiberι R toBase) :=
          congrArg (fun g : (infinitesimalSpecialFiber R 0 toBase).left ⟶ X ↦ Set.range g)
            (specialFiberIsoInfinitesimalZero_inv_specialFiberι R toBase).symm
      _ = Set.range (specialFiberι R toBase ∘ (specialFiberIsoInfinitesimalZero R toBase).inv) :=
          congrArg Set.range (funext fun x ↦ Scheme.Hom.comp_apply _ _ x)
      _ = Set.range (specialFiberι R toBase) :=
          (specialFiberIsoInfinitesimalZero R toBase).inv.surjective.range_comp _
  calc Set.range (infinitesimalSpecialFiberι R n toBase)
      = Set.range (infinitesimalSpecialFiberι R n toBase ∘
          infinitesimalSpecialFiberTransition R toBase (Nat.zero_le n)) :=
        (hsurj0.range_comp _).symm
    _ = Set.range (infinitesimalSpecialFiberTransition R toBase (Nat.zero_le n) ≫
          infinitesimalSpecialFiberι R n toBase) :=
        congrArg Set.range (funext fun x ↦ (Scheme.Hom.comp_apply _ _ x).symm)
    _ = Set.range (infinitesimalSpecialFiberι R 0 toBase) :=
        congrArg (fun g : (infinitesimalSpecialFiber R 0 toBase).left ⟶ X ↦ Set.range g)
          (infinitesimalSpecialFiberTransition_comp_infinitesimalSpecialFiberι R toBase
            (Nat.zero_le n))
    _ = Set.range (specialFiberι R toBase) := h0
    _ = toBase ⁻¹' {closedPoint R} := range_specialFiberι R toBase

/-- Sharp ideal-power criterion for $\mathrm{Spec}(q_{m, n})$ ($m \le n$) to be a first-order
thickening: it holds if and only if $\mathfrak{m}_R^{2m + 2} \subseteq \mathfrak{m}_R^{n + 1}$. -/
theorem isFirstOrderThickening_Spec_map_maximalIdealQuotientFactor_iff {m n : ℕ} (hmn : m ≤ n) :
    IsFirstOrderThickening (Spec.map (CommRingCat.ofHom (maximalIdealQuotientFactor R hmn))) ↔
      maximalIdeal R ^ (2 * m + 2) ≤ maximalIdeal R ^ (n + 1) := by
  rw [maximalIdealQuotientFactor_eq_factor,
    IsFirstOrderThickening.SpecMap_quotient_factor_iff, ← pow_mul]
  have hexp : (m + 1) * 2 = 2 * m + 2 := by omega
  rw [hexp]

/-- **Sufficient order bound for first-order thickenings.** Whenever $m \le n$ and
$n \le 2m + 1$, $\tau_{m, n} : X_m \hookrightarrow X_n$ is a first-order thickening. -/
theorem isFirstOrderThickening_infinitesimalSpecialFiberTransition_of_le
    {m n : ℕ} (hmn : m ≤ n) (hord : n ≤ 2 * m + 1) :
    IsFirstOrderThickening (infinitesimalSpecialFiberTransition R toBase hmn) :=
  MorphismProperty.of_isPullback
    (isPullback_infinitesimalSpecialFiberTransition R toBase hmn).flip
    ((isFirstOrderThickening_Spec_map_maximalIdealQuotientFactor_iff R hmn).mpr
      (Ideal.pow_le_pow_right (by omega)))

/-- Every successive step $\tau_{n, n+1} : X_n \hookrightarrow X_{n+1}$ is a first-order
thickening. -/
theorem isFirstOrderThickening_infinitesimalSpecialFiberSucc (n : ℕ) :
    IsFirstOrderThickening (infinitesimalSpecialFiberTransition R toBase (Nat.le_succ n)) :=
  isFirstOrderThickening_infinitesimalSpecialFiberTransition_of_le R toBase
    (Nat.le_succ n) (by omega)

/-- **Sharp converse on $X = \mathrm{Spec}(R)$.** For $\mathrm{id}_{\mathrm{Spec}(R)}$ and any
$m \le n$, $\tau_{m, n}$ is a first-order thickening if and only if
$\mathfrak{m}_R^{2m + 2} \subseteq \mathfrak{m}_R^{n + 1}$. -/
theorem isFirstOrderThickening_infinitesimalSpecialFiberTransition_id_iff
    {m n : ℕ} (hmn : m ≤ n) :
    IsFirstOrderThickening
        (infinitesimalSpecialFiberTransition R (𝟙 (Spec (.of R))) hmn) ↔
      maximalIdeal R ^ (2 * m + 2) ≤ maximalIdeal R ^ (n + 1) := by
  have hiso_m : IsIso (infinitesimalSpecialFiber R m (𝟙 (Spec (.of R)))).hom := by
    rw [infinitesimalSpecialFiber_hom]; infer_instance
  have hiso_n : IsIso (infinitesimalSpecialFiber R n (𝟙 (Spec (.of R)))).hom := by
    rw [infinitesimalSpecialFiber_hom]; infer_instance
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsFirstOrderThickening.{u}
      (infinitesimalSpecialFiberTransition R (𝟙 (Spec (.of R))) hmn)
      (infinitesimalSpecialFiber R n (𝟙 (Spec (.of R)))).hom,
    infinitesimalSpecialFiberTransition_comp_hom,
    MorphismProperty.cancel_left_of_respectsIso @IsFirstOrderThickening.{u}
      (infinitesimalSpecialFiber R m (𝟙 (Spec (.of R)))).hom,
    isFirstOrderThickening_Spec_map_maximalIdealQuotientFactor_iff]

/-- Canonical isomorphism identifying the order-$n$ infinitesimal special fiber of
$\mathrm{id}_{\mathrm{Spec}(R)}$ with $\mathrm{Spec}(R / \mathfrak{m}_R^{n+1})$. -/
noncomputable def infinitesimalSpecialFiberIdIso (n : ℕ) :
    (infinitesimalSpecialFiber R n (𝟙 (Spec (.of R)))).left ≅
      Spec (.of (R ⧸ maximalIdeal R ^ (n + 1))) :=
  asIso (pullback.snd (𝟙 (Spec (.of R)))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))))))

/-- The forward map of `infinitesimalSpecialFiberIdIso` is the second pullback projection
`pullback.snd`. -/
@[simp, grind =]
lemma infinitesimalSpecialFiberIdIso_hom (n : ℕ) :
    (infinitesimalSpecialFiberIdIso R n).hom =
      pullback.snd (𝟙 (Spec (.of R)))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))))) := by
  rw [infinitesimalSpecialFiberIdIso, asIso_hom]

/-- Composing `(infinitesimalSpecialFiberIdIso R n).inv` with `pullback.snd` yields the identity
on $\mathrm{Spec}(R / \mathfrak{m}_R^{n+1})$. -/
@[reassoc (attr := simp), grind =]
lemma infinitesimalSpecialFiberIdIso_inv_hom (n : ℕ) :
    (infinitesimalSpecialFiberIdIso R n).inv ≫
        pullback.snd (𝟙 (Spec (.of R)))
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))))) =
      𝟙 (Spec (.of (R ⧸ maximalIdeal R ^ (n + 1)))) := by
  rw [← infinitesimalSpecialFiberIdIso_hom, Iso.inv_hom_id]

/-- For every local ring $R$ and $n \in \mathbb{N}$, $X_n$ of $\mathrm{id}_{\mathrm{Spec}(R)}$ is
nonempty. -/
theorem nonempty_infinitesimalSpecialFiber_id (n : ℕ) :
    Nonempty (infinitesimalSpecialFiber R n (𝟙 (Spec (.of R)))).left := by
  have hnt : Nontrivial (R ⧸ maximalIdeal R ^ (n + 1)) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ (maximalIdeal.isMaximal R).ne_top
      (eq_top_iff.mpr ((le_top.trans_eq htop.symm).trans (Ideal.pow_le_self (Nat.succ_ne_zero n))))
  exact Nonempty.map (infinitesimalSpecialFiberIdIso R n).inv
    (PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt)

/-- For every local ring $R$, $X_0$ of $\mathrm{id}_{\mathrm{Spec}(R)}$ is reduced. -/
theorem isReduced_infinitesimalSpecialFiber_zero_id :
    IsReduced (infinitesimalSpecialFiber R 0 (𝟙 (Spec (.of R)))).left := by
  let e := quotientMaximalIdealPowOneEquivResidueField R
  have : IsReduced (Spec (.of (R ⧸ maximalIdeal R ^ 1))) :=
    (affine_isReduced_iff (.of (R ⧸ maximalIdeal R ^ 1))).mpr
      (isReduced_of_injective e.toRingHom e.injective)
  exact isReduced_of_isOpenImmersion (infinitesimalSpecialFiberIdIso R 0).hom

end ThickeningHierarchy

section PowerSeriesWitnesses

/-- Over any field $k$, $\mathrm{Spec}(k[\![X]\!])$ is nontrivial: $[(0)] \ne [(X)]$. -/
scoped instance instNontrivialSpecPowerSeries (k : Type u) [Field k] :
    Nontrivial (Spec (.of (PowerSeries k))) :=
  ⟨⟨(⟨⊥, inferInstance⟩ : Spec (.of (PowerSeries k))), closedPoint (PowerSeries k), fun h ↦
    PowerSeries.not_isField
      (IsLocalRing.isField_iff_maximalIdeal_eq.mpr (congrArg PrimeSpectrum.asIdeal h).symm)⟩⟩

/-- Over $\mathbb{Q}[\![X]\!]$, $X_0$ of $\mathrm{id}_{\mathrm{Spec}(\mathbb{Q}[\![X]\!])}$ is
nonempty. -/
theorem nonempty_infinitesimalSpecialFiber_zero_powerSeries_rat :
    Nonempty (infinitesimalSpecialFiber (PowerSeries ℚ) 0
      (𝟙 (Spec (.of (PowerSeries ℚ))))).left :=
  nonempty_infinitesimalSpecialFiber_id (PowerSeries ℚ) 0

/-- Over $\mathbb{Q}[\![X]\!]$, $X_0$ of $\mathrm{id}_{\mathrm{Spec}(\mathbb{Q}[\![X]\!])}$ is
reduced. -/
theorem isReduced_infinitesimalSpecialFiber_zero_powerSeries_rat :
    IsReduced (infinitesimalSpecialFiber (PowerSeries ℚ) 0
      (𝟙 (Spec (.of (PowerSeries ℚ))))).left :=
  isReduced_infinitesimalSpecialFiber_zero_id (PowerSeries ℚ)

/-- Over $\mathbb{Q}[\![X]\!]$, $\tau_{0, 1} : X_0 \hookrightarrow X_1$ on
$\mathrm{Spec}(\mathbb{Q}[\![X]\!])$ is a first-order thickening. -/
theorem isFirstOrderThickening_transition_zero_one_powerSeries_rat :
    IsFirstOrderThickening
      (infinitesimalSpecialFiberTransition (PowerSeries ℚ)
        (𝟙 (Spec (.of (PowerSeries ℚ)))) (Nat.zero_le 1)) :=
  isFirstOrderThickening_infinitesimalSpecialFiberSucc (PowerSeries ℚ)
    (𝟙 (Spec (.of (PowerSeries ℚ)))) 0

/-- Over $k[\![X]\!]$ for any field $k$, $X_1$ of $\mathrm{id}_{\mathrm{Spec}(k[\![X]\!])}$ is not
reduced because the residue class of $X$ modulo $(X^2)$ is nonzero with square zero. -/
theorem not_isReduced_infinitesimalSpecialFiber_one_powerSeries (k : Type u) [Field k] :
    ¬ IsReduced
      (infinitesimalSpecialFiber (PowerSeries k) 1 (𝟙 (Spec (.of (PowerSeries k))))).left := by
  intro hred
  have hspec : IsReduced (Spec (.of (PowerSeries k ⧸ maximalIdeal (PowerSeries k) ^ 2))) :=
    isReduced_of_isOpenImmersion (infinitesimalSpecialFiberIdIso (PowerSeries k) 1).inv
  have hring : _root_.IsReduced (PowerSeries k ⧸ maximalIdeal (PowerSeries k) ^ 2) :=
    (affine_isReduced_iff (.of (PowerSeries k ⧸ maximalIdeal (PowerSeries k) ^ 2))).mp hspec
  have hnil : IsNilpotent
      (Ideal.Quotient.mk (maximalIdeal (PowerSeries k) ^ 2) PowerSeries.X) := by
    refine ⟨2, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, PowerSeries.maximalIdeal_eq_span_X,
      Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  have hmem : (PowerSeries.X : PowerSeries k) ∈ maximalIdeal (PowerSeries k) ^ 2 :=
    Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff] at hmem
  have h1 := hmem 1 (by omega)
  simp at h1

/-- Over $\mathbb{Q}[\![X]\!]$, $X_1$ of $\mathrm{id}_{\mathrm{Spec}(\mathbb{Q}[\![X]\!])}$ is not
reduced. -/
theorem not_isReduced_infinitesimalSpecialFiber_one_powerSeries_rat :
    ¬ IsReduced
      (infinitesimalSpecialFiber (PowerSeries ℚ) 1 (𝟙 (Spec (.of (PowerSeries ℚ))))).left :=
  not_isReduced_infinitesimalSpecialFiber_one_powerSeries ℚ

/-- In $k[\![X]\!]$ over a field $k$, $X^2 \in \mathfrak{m}_{k[\![X]\!]}^2$. -/
theorem X_sq_mem_maximalIdeal_sq_powerSeries (k : Type u) [Field k] :
    (PowerSeries.X : PowerSeries k) ^ 2 ∈ maximalIdeal (PowerSeries k) ^ 2 := by
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton_self _

/-- In $k[\![X]\!]$ over a field $k$, $X^2 \notin \mathfrak{m}_{k[\![X]\!]}^3$, witnessed by
`PowerSeries.coeff 2`. -/
theorem X_sq_notMem_maximalIdeal_cube_powerSeries (k : Type u) [Field k] :
    (PowerSeries.X : PowerSeries k) ^ 2 ∉ maximalIdeal (PowerSeries k) ^ 3 := by
  intro hmem
  have hcoeff : ∀ f ∈ maximalIdeal (PowerSeries k) ^ 3, PowerSeries.coeff 2 f = 0 := by
    intro f hf
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff] at hf
    exact hf 2 (by omega)
  have h2 := hcoeff _ hmem
  simp at h2

/-- Over $\mathbb{Q}[\![X]\!]$, $\tau_{0, 2} : X_0 \hookrightarrow X_2$ on
$\mathrm{id}_{\mathrm{Spec}(\mathbb{Q}[\![X]\!])}$ is a thickening. -/
theorem isThickening_transition_zero_two_powerSeries_rat :
    IsThickening
      (infinitesimalSpecialFiberTransition (PowerSeries ℚ)
        (𝟙 (Spec (.of (PowerSeries ℚ)))) (Nat.zero_le 2)) :=
  isThickening_infinitesimalSpecialFiberTransition (PowerSeries ℚ)
    (𝟙 (Spec (.of (PowerSeries ℚ)))) (Nat.zero_le 2)

/-- Over $k[\![X]\!]$ for any field $k$, $\tau_{0, 2} : X_0 \hookrightarrow X_2$ on
$\mathrm{id}_{\mathrm{Spec}(k[\![X]\!])}$ is not a first-order thickening because
$X^2 \in \mathfrak{m}^2 \setminus \mathfrak{m}^3$. -/
theorem not_isFirstOrderThickening_transition_zero_two_powerSeries (k : Type u) [Field k] :
    ¬ IsFirstOrderThickening
      (infinitesimalSpecialFiberTransition (PowerSeries k)
        (𝟙 (Spec (.of (PowerSeries k)))) (Nat.zero_le 2)) := by
  rw [isFirstOrderThickening_infinitesimalSpecialFiberTransition_id_iff]
  exact fun hle ↦ X_sq_notMem_maximalIdeal_cube_powerSeries k
    (hle (X_sq_mem_maximalIdeal_sq_powerSeries k))

/-- Over $\mathbb{Q}[\![X]\!]$, $\tau_{0, 2} : X_0 \hookrightarrow X_2$ on
$\mathrm{id}_{\mathrm{Spec}(\mathbb{Q}[\![X]\!])}$ is not a first-order thickening. -/
theorem not_isFirstOrderThickening_transition_zero_two_powerSeries_rat :
    ¬ IsFirstOrderThickening
      (infinitesimalSpecialFiberTransition (PowerSeries ℚ)
        (𝟙 (Spec (.of (PowerSeries ℚ)))) (Nat.zero_le 2)) :=
  not_isFirstOrderThickening_transition_zero_two_powerSeries ℚ

/-- Combined domain-authentic separation witness on the nontrivial scheme
$X = \mathrm{Spec}(\mathbb{Q}[\![X]\!])$: $X_0$ is nonempty and reduced,
$\tau_{0, 1} : X_0 \hookrightarrow X_1$ is a first-order thickening into a non-reduced scheme $X_1$,
and $\tau_{0, 2} : X_0 \hookrightarrow X_2$ is a thickening that is not a first-order thickening. -/
private theorem infinitesimalSpecialFiber_powerSeries_rat_witness :
    Nontrivial (Spec (.of (PowerSeries ℚ))) ∧
      Nonempty (infinitesimalSpecialFiber (PowerSeries ℚ) 0
        (𝟙 (Spec (.of (PowerSeries ℚ))))).left ∧
      IsReduced (infinitesimalSpecialFiber (PowerSeries ℚ) 0
        (𝟙 (Spec (.of (PowerSeries ℚ))))).left ∧
      IsFirstOrderThickening
        (infinitesimalSpecialFiberTransition (PowerSeries ℚ)
          (𝟙 (Spec (.of (PowerSeries ℚ)))) (Nat.zero_le 1)) ∧
      ¬ IsReduced (infinitesimalSpecialFiber (PowerSeries ℚ) 1
        (𝟙 (Spec (.of (PowerSeries ℚ))))).left ∧
      IsThickening
        (infinitesimalSpecialFiberTransition (PowerSeries ℚ)
          (𝟙 (Spec (.of (PowerSeries ℚ)))) (Nat.zero_le 2)) ∧
      ¬ IsFirstOrderThickening
        (infinitesimalSpecialFiberTransition (PowerSeries ℚ)
          (𝟙 (Spec (.of (PowerSeries ℚ)))) (Nat.zero_le 2)) :=
  ⟨inferInstance,
    nonempty_infinitesimalSpecialFiber_zero_powerSeries_rat,
    isReduced_infinitesimalSpecialFiber_zero_powerSeries_rat,
    isFirstOrderThickening_transition_zero_one_powerSeries_rat,
    not_isReduced_infinitesimalSpecialFiber_one_powerSeries_rat,
    isThickening_transition_zero_two_powerSeries_rat,
    not_isFirstOrderThickening_transition_zero_two_powerSeries_rat⟩

end PowerSeriesWitnesses

end PaperLib.AlgebraicGeometry

end

end
