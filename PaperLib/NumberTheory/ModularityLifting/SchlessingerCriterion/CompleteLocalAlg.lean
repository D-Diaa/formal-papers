module

public import PaperLib.AlgebraicGeometry.ArtinModuli.PowerSeriesHull
public import PaperLib.AlgebraicGeometry.ArtinModuli.VersalHull
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Complete Noetherian Local Augmented Algebras, Pro-Represented Functors, and Pro-Yoneda

Under standard Lean axioms, this module develops complete Noetherian local augmented
$\mathcal{O}$-algebras (`SchlessingerHull.CNLAlg`), Artinian local quotients (`cnlQuotArtin`),
covariant pro-represented functors (`proRepFunctor`), Schlessinger's conditions `(H0)`–`(H4)`,
the reduced relative $\mathcal{O}$-cotangent $k$-vector space (`ReducedCotangent`) with dual
tangent isomorphism (`proRepTangentEquiv`), and the Pro-Yoneda equivalence (`proYonedaEquiv`,
`proYonedaIsoEquiv`), following Schlessinger (*Trans. Amer. Math. Soc.* **130** (1968), 208–222),
Mazur (*Galois Groups over $\mathbb{Q}$*, MSRI Publ. **16** (1989), Section 1.2), and Böckle
(*Deformations of Galois representations*, Birkhäuser (2013), Sections 1.1–1.2).

## Main declarations

- `SchlessingerHull.IsResidueAlgebra`, `instIsResidueAlgebraSelf`, `instIsResidueAlgebraPadicInt`,
  `CNLAlg`, `CNLAlg.ker_aug`, `CNLAlg.quotient`, `CNLHom`, `CNLEquiv`, `artinToCNLAlg`.
- `SchlessingerHull.exists_maximalIdeal_pow_eq_bot`, `cnlQuotArtin`, `maximalIdeal_cnlQuotArtin`,
  `cnlQuotArtinHom`, `proRepFunctor`, `proRepFunctor_mem_maximalIdeal`,
  `proRepFunctor_vanishes_on_pow`, `existsUnique_factor_cnlQuotArtin`,
  `existsUnique_factor_cnlPowQuotArtin`.
- `SchlessingerHull.instHasSchlessingerH0ProRepFunctor`,
  `instPreservesSchlessingerPullbacksProRepFunctor`, `hasSchlessingerH1_proRepFunctor`,
  `hasSchlessingerH2_proRepFunctor`, `hasSchlessingerH4_proRepFunctor`, `ReducedCotangent`,
  `instModuleFiniteReducedCotangent`, `proRepTangentEquiv`, `instHasSchlessingerH3ProRepFunctor`,
  `finrank_tangentSpace_proRepFunctor`, `natTransOfCNLHom`, `cnlHomOfNatTrans`, `proYonedaEquiv`,
  `proYonedaIsoEquiv`.
- `SchlessingerHull.baseCNLAlg`, `padicIntCNLAlg`, `finrank_reducedCotangent_baseCNLAlg`,
  `dualNumbersCNLAlg`, `finrank_reducedCotangent_dualNumbersCNLAlg`,
  `not_isAdicComplete_localization_span_X`.
-/

@[expose] public section

open CategoryTheory IsLocalRing DualNumber TrivSqZeroExt
open scoped DualNumber Polynomial

universe u

namespace SchlessingerHull

open TauCeti.Deformation TauCeti.Deformation.ArtinLocalAlg

/-! ### 1. Coefficient Residue Algebras and Complete Noetherian Local Augmented Algebras -/

section CNLAlgDefs
/-- `IsResidueAlgebra O k` asserts `algebraMap O k` is surjective with kernel `maximalIdeal O`. -/
class IsResidueAlgebra (O k : Type u) [CommRing O] [IsLocalRing O] [Field k] [Algebra O k] :
    Prop where
  /-- Surjectivity of `algebraMap O k : O →+* k`. -/
  surjective : Function.Surjective (algebraMap O k)
  /-- Identification of `RingHom.ker (algebraMap O k)` with `IsLocalRing.maximalIdeal O`. -/
  ker_eq : RingHom.ker (algebraMap O k) = IsLocalRing.maximalIdeal O

/-- Characterization of `IsResidueAlgebra O k` as surjectivity and maximal-ideal kernel. -/
@[simp, grind =] theorem isResidueAlgebra_iff (O k : Type u) [CommRing O] [IsLocalRing O]
    [Field k] [Algebra O k] : IsResidueAlgebra O k ↔
      Function.Surjective (algebraMap O k) ∧
        RingHom.ker (algebraMap O k) = IsLocalRing.maximalIdeal O :=
  ⟨fun h ↦ ⟨h.surjective, h.ker_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
/-- Smart constructor for `IsResidueAlgebra O k` from surjectivity of `algebraMap O k`. -/
theorem IsResidueAlgebra.of_surjective {O k : Type u} [CommRing O] [IsLocalRing O] [Field k]
    [Algebra O k] (hsurj : Function.Surjective (algebraMap O k)) : IsResidueAlgebra O k :=
  ⟨hsurj, eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hsurj)⟩
/-- Every field `k` is a residue algebra over itself via the identity homomorphism. -/
scoped instance instIsResidueAlgebraSelf (k : Type u) [Field k] : IsResidueAlgebra k k :=
  IsResidueAlgebra.of_surjective Function.surjective_id
/-- Scoped `ℤ_[p]`-algebra structure on `ZMod p` induced by `PadicInt.toZMod`. -/
noncomputable scoped instance instAlgebraPadicIntZMod (p : ℕ) [Fact p.Prime] :
    Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
/-- Elementwise formula for `algebraMap ℤ_[p] (ZMod p)`. -/
@[scoped simp] theorem algebraMap_padicInt_zmod_apply (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    algebraMap ℤ_[p] (ZMod p) x = PadicInt.toZMod x := rfl
/-- For every prime `p`, `(ℤ_[p], ZMod p)` is a mixed-characteristic `IsResidueAlgebra`. -/
scoped instance instIsResidueAlgebraPadicInt (p : ℕ) [Fact p.Prime] :
    IsResidueAlgebra ℤ_[p] (ZMod p) :=
  ⟨ZMod.ringHom_surjective PadicInt.toZMod, PadicInt.ker_toZMod⟩

/-- A *complete Noetherian local augmented `O`-algebra* (`R ∈ Ĉ_O`) with residue field `k`. -/
structure CNLAlg (O k : Type u) [CommRing O] [Field k] [Algebra O k] where
  /-- Underlying carrier type of `R`. -/
  carrier : Type u
  /-- Commutative ring structure on `carrier`. -/
  [commRing : CommRing carrier]
  /-- `O`-algebra structure on `carrier`. -/
  [algebra : Algebra O carrier]
  /-- Noetherian ring property of `carrier`. -/
  [isNoetherianRing : IsNoetherianRing carrier]
  /-- Local ring property of `carrier`. -/
  [isLocalRing : IsLocalRing carrier]
  /-- `𝔪_R`-adic Hausdorffness and completeness of `carrier`. -/
  [isAdicComplete : IsAdicComplete (IsLocalRing.maximalIdeal carrier) carrier]
  /-- Surjective `O`-algebra augmentation `π_R : R →ₐ[O] k`. -/
  aug : carrier →ₐ[O] k
  /-- Surjectivity of `aug`. -/
  aug_surjective : Function.Surjective aug

attribute [scoped instance] CNLAlg.commRing CNLAlg.algebra CNLAlg.isNoetherianRing
  CNLAlg.isLocalRing CNLAlg.isAdicComplete

namespace CNLAlg
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]
/-- On any `R : CNLAlg O k`, `RingHom.ker R.aug` equals `IsLocalRing.maximalIdeal R.carrier`. -/
theorem ker_aug (R : CNLAlg O k) : RingHom.ker R.aug = IsLocalRing.maximalIdeal R.carrier :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective R.aug R.aug_surjective)
/-- An element of `R.carrier` maps to `0` under `R.aug` iff it lies in `maximalIdeal R.carrier`. -/
@[simp, grind =] theorem aug_eq_zero_iff {R : CNLAlg O k} {x : R.carrier} :
    R.aug x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R.carrier := by rw [← RingHom.mem_ker, ker_aug]
/-- An element of `R.carrier` is a unit iff its augmentation in `k` is nonzero. -/
theorem isUnit_iff_aug_ne_zero {R : CNLAlg O k} {x : R.carrier} : IsUnit x ↔ R.aug x ≠ 0 := by
  rw [Ne, aug_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]
/-- Under `[IsResidueAlgebra O k]`, `map (algebraMap O R) (maximalIdeal O) ≤ maximalIdeal R`. -/
theorem map_maximalIdeal_base_le [IsLocalRing O] [IsResidueAlgebra O k] (R : CNLAlg O k) :
    Ideal.map (algebraMap O R.carrier) (maximalIdeal O) ≤ maximalIdeal R.carrier :=
  Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
    rw [Ideal.mem_comap, ← aug_eq_zero_iff, R.aug.commutes]
    rwa [← IsResidueAlgebra.ker_eq (O := O) (k := k)] at ha
/-- Hausdorffness criterion: elements agreeing modulo `𝔪_R^{n+1}` for all `n` are equal. -/
theorem eq_of_mk_pow_succ_eq (R : CNLAlg O k) {x y : R.carrier}
    (h : ∀ n : ℕ, Ideal.Quotient.mk (maximalIdeal R.carrier ^ (n + 1)) x =
      Ideal.Quotient.mk (maximalIdeal R.carrier ^ (n + 1)) y) : x = y := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := maximalIdeal R.carrier) (x - y) fun m ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  cases m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    trivial
  | succ n => exact Ideal.Quotient.eq.mp (h n)
/-- Chosen preimage in `R.carrier` of a residue scalar `c : k` under `R.aug`. -/
noncomputable def augLift (R : CNLAlg O k) (c : k) : R.carrier := (R.aug_surjective c).choose
/-- Defining property `R.aug (R.augLift c) = c`. -/
@[simp, grind =] theorem aug_augLift (R : CNLAlg O k) (c : k) : R.aug (R.augLift c) = c :=
  (R.aug_surjective c).choose_spec
end CNLAlg

/-- Morphisms in `Ĉ_O`: augmentation-preserving `O`-algebra homomorphisms `R → S`. -/
@[ext] structure CNLHom {O k : Type u} [CommRing O] [Field k] [Algebra O k]
    (R S : CNLAlg O k) where
  /-- Underlying `O`-algebra homomorphism `R.carrier →ₐ[O] S.carrier`. -/
  hom : R.carrier →ₐ[O] S.carrier
  /-- Augmentation compatibility `S.aug.comp hom = R.aug`. -/
  aug_comp : S.aug.comp hom = R.aug

namespace CNLHom
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]
/-- Elementwise augmentation compatibility for `f : CNLHom R S`. -/
@[simp, grind =] theorem aug_apply {R S : CNLAlg O k} (f : CNLHom R S) (x : R.carrier) :
    S.aug (f.hom x) = R.aug x := DFunLike.congr_fun f.aug_comp x
/-- Identity morphism of `R : CNLAlg O k`. -/
def id (R : CNLAlg O k) : CNLHom R R := ⟨AlgHom.id O R.carrier, AlgHom.comp_id R.aug⟩
/-- Underlying `AlgHom` of `CNLHom.id R`. -/
@[simp, grind =] theorem id_hom (R : CNLAlg O k) : (id R).hom = AlgHom.id O R.carrier := rfl
/-- Composition of morphisms in `CNLHom`: `(g.comp f).hom = g.hom.comp f.hom`. -/
def comp {R S T : CNLAlg O k} (g : CNLHom S T) (f : CNLHom R S) : CNLHom R T :=
  ⟨g.hom.comp f.hom, by rw [← AlgHom.comp_assoc, g.aug_comp, f.aug_comp]⟩
/-- Underlying `AlgHom` of `g.comp f`. -/
@[simp, grind =] theorem comp_hom {R S T : CNLAlg O k} (g : CNLHom S T) (f : CNLHom R S) :
    (g.comp f).hom = g.hom.comp f.hom := rfl
/-- Right identity law for `CNLHom.comp`. -/
@[simp, grind =] theorem comp_id {R S : CNLAlg O k} (f : CNLHom R S) : f.comp (id R) = f :=
  CNLHom.ext (AlgHom.ext fun _ ↦ rfl)
/-- Left identity law for `CNLHom.comp`. -/
@[simp, grind =] theorem id_comp {R S : CNLAlg O k} (f : CNLHom R S) : (id S).comp f = f :=
  CNLHom.ext (AlgHom.ext fun _ ↦ rfl)
/-- Associativity of `CNLHom.comp`. -/
theorem comp_assoc {R S T U : CNLAlg O k} (h : CNLHom T U) (g : CNLHom S T) (f : CNLHom R S) :
    (h.comp g).comp f = h.comp (g.comp f) := CNLHom.ext (AlgHom.ext fun _ ↦ rfl)
/-- Every morphism `f : CNLHom R S` is a local homomorphism. -/
scoped instance isLocalHom {R S : CNLAlg O k} (f : CNLHom R S) : IsLocalHom f.hom where
  map_nonunit a ha := by
    rw [CNLAlg.isUnit_iff_aug_ne_zero, f.aug_apply] at ha
    exact CNLAlg.isUnit_iff_aug_ne_zero.mpr ha
/-- Every morphism `f : CNLHom R S` maps `maximalIdeal R.carrier` into `maximalIdeal S.carrier`. -/
theorem mem_maximalIdeal {R S : CNLAlg O k} (f : CNLHom R S) {x : R.carrier}
    (hx : x ∈ maximalIdeal R.carrier) : f.hom x ∈ maximalIdeal S.carrier :=
  CNLAlg.aug_eq_zero_iff.mp ((f.aug_apply x).trans (CNLAlg.aug_eq_zero_iff.mpr hx))
/-- Ideal-pushforward form of locality: `map f (maximalIdeal R) ≤ maximalIdeal S`. -/
theorem map_maximalIdeal_le {R S : CNLAlg O k} (f : CNLHom R S) :
    Ideal.map f.hom.toRingHom (maximalIdeal R.carrier) ≤ maximalIdeal S.carrier :=
  Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ f.mem_maximalIdeal hx
end CNLHom

/-- Isomorphisms in `Ĉ_O`: augmentation-preserving `O`-algebra equivalences `R ≃ S`. -/
@[ext] structure CNLEquiv {O k : Type u} [CommRing O] [Field k] [Algebra O k]
    (R S : CNLAlg O k) where
  /-- Underlying `O`-algebra equivalence `R.carrier ≃ₐ[O] S.carrier`. -/
  equiv : R.carrier ≃ₐ[O] S.carrier
  /-- Augmentation compatibility `S.aug.comp equiv.toAlgHom = R.aug`. -/
  aug_comp : S.aug.comp equiv.toAlgHom = R.aug

namespace CNLEquiv
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]
/-- Underlying `CNLHom R S` of an isomorphism `e : CNLEquiv R S`. -/
def toCNLHom {R S : CNLAlg O k} (e : CNLEquiv R S) : CNLHom R S := ⟨e.equiv.toAlgHom, e.aug_comp⟩
/-- Elementwise augmentation compatibility for `e : CNLEquiv R S`. -/
@[simp, grind =] theorem aug_apply {R S : CNLAlg O k} (e : CNLEquiv R S) (x : R.carrier) :
    S.aug (e.equiv x) = R.aug x := DFunLike.congr_fun e.aug_comp x
/-- Identity isomorphism of `R : CNLAlg O k`. -/
def refl (R : CNLAlg O k) : CNLEquiv R R := ⟨AlgEquiv.refl, AlgHom.comp_id R.aug⟩
/-- Inverse isomorphism `CNLEquiv S R` of `e : CNLEquiv R S`. -/
def symm {R S : CNLAlg O k} (e : CNLEquiv R S) : CNLEquiv S R :=
  ⟨e.equiv.symm, AlgHom.ext fun s ↦
    (e.aug_apply (e.equiv.symm s)).symm.trans (congrArg S.aug (e.equiv.apply_symm_apply s))⟩
/-- Composition of isomorphisms `e₁ : CNLEquiv R S` and `e₂ : CNLEquiv S T`. -/
def trans {R S T : CNLAlg O k} (e₁ : CNLEquiv R S) (e₂ : CNLEquiv S T) : CNLEquiv R T :=
  ⟨e₁.equiv.trans e₂.equiv, AlgHom.ext fun r ↦ (e₂.aug_apply (e₁.equiv r)).trans (e₁.aug_apply r)⟩
/-- Left inverse law for `CNLEquiv.symm` and `CNLEquiv.trans`. -/
@[simp, grind =] theorem symm_trans_self {R S : CNLAlg O k} (e : CNLEquiv R S) :
    e.symm.trans e = refl S := CNLEquiv.ext (AlgEquiv.ext e.equiv.apply_symm_apply)
/-- Right inverse law for `CNLEquiv.symm` and `CNLEquiv.trans`. -/
@[simp, grind =] theorem self_trans_symm {R S : CNLAlg O k} (e : CNLEquiv R S) :
    e.trans e.symm = refl R := CNLEquiv.ext (AlgEquiv.ext e.equiv.symm_apply_apply)
/-- Construct a `CNLEquiv R S` from mutually inverse `CNLHom` morphisms. -/
def ofCNLHomInv {R S : CNLAlg O k} (f : CNLHom R S) (g : CNLHom S R)
    (hfg : g.comp f = CNLHom.id R) (hgf : f.comp g = CNLHom.id S) : CNLEquiv R S :=
  ⟨AlgEquiv.ofAlgHom f.hom g.hom (congrArg CNLHom.hom hgf) (congrArg CNLHom.hom hfg), f.aug_comp⟩
end CNLEquiv
end CNLAlgDefs

/-! ### 2. Artinian Quotients and Nilpotent Factorization -/

section ArtinQuotients
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]
/-- For every `A : ArtinLocalAlg O k`, some power of `maximalIdeal A.obj.left` is zero. -/
theorem exists_maximalIdeal_pow_eq_bot (A : ArtinLocalAlg O k) :
    ∃ N : ℕ, IsLocalRing.maximalIdeal A.obj.left ^ N = ⊥ := by
  have hjac : Ring.jacobson A.obj.left = maximalIdeal A.obj.left := by
    rw [← Ideal.jacobson_bot, jacobson_eq_maximalIdeal (⊥ : Ideal A.obj.left) bot_ne_top]
  rw [← hjac]
  exact IsArtinianRing.isNilpotent_jacobson A.obj.left
/-- Positive-exponent form of `exists_maximalIdeal_pow_eq_bot`: `∃ N ≥ 1, 𝔪_A^N = ⊥`. -/
theorem exists_pos_maximalIdeal_pow_eq_bot (A : ArtinLocalAlg O k) :
    ∃ N : ℕ, 1 ≤ N ∧ IsLocalRing.maximalIdeal A.obj.left ^ N = ⊥ := by
  obtain ⟨N, hN⟩ := exists_maximalIdeal_pow_eq_bot A
  exact ⟨max N 1, le_max_right N 1,
    eq_bot_iff.mpr ((Ideal.pow_le_pow_right (le_max_left N 1)).trans hN.le)⟩
/-- Any commutative ring `S` modulo a nilpotent ideal `I ^ N = ⊥` is `I`-adically complete. -/
theorem isAdicComplete_of_pow_eq_bot {S : Type*} [CommRing S] {I : Ideal S} {N : ℕ}
    (hN : I ^ N = ⊥) : IsAdicComplete I S where
  toIsHausdorff := ⟨fun x hx ↦ by
    have hmem := hx N
    rwa [SModEq.zero, smul_eq_mul, Ideal.mul_top, hN, Ideal.mem_bot] at hmem⟩
  toIsPrecomplete := ⟨fun f hf ↦ ⟨f N, fun n ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    rcases le_or_gt n N with hle | hgt
    · have hmn := hf hle
      rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hmn
    · have hmn := hf hgt.le
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hN, Ideal.mem_bot, sub_eq_zero] at hmn
      rw [← hmn, sub_self]
      exact zero_mem _⟩⟩
/-- Canonical inclusion `C_O ↪ Ĉ_O`: every Artinian local augmented `O`-algebra is complete. -/
def artinToCNLAlg (A : ArtinLocalAlg O k) : CNLAlg O k :=
  let hpow := exists_maximalIdeal_pow_eq_bot A
  let _ : IsAdicComplete (maximalIdeal A.obj.left) A.obj.left :=
    isAdicComplete_of_pow_eq_bot hpow.choose_spec
  ⟨A.obj.left, A.augmentation, A.augmentation_surjective⟩
/-- Carrier of `artinToCNLAlg A` is `A.obj.left`. -/
@[simp, grind =] theorem artinToCNLAlg_carrier (A : ArtinLocalAlg O k) :
    (artinToCNLAlg A).carrier = A.obj.left := rfl
/-- Augmentation of `artinToCNLAlg A` is `A.augmentation`. -/
@[simp, grind =] theorem artinToCNLAlg_aug (A : ArtinLocalAlg O k) :
    (artinToCNLAlg A).aug = A.augmentation := rfl
/-- Any quotient `S ⧸ I` of a local ring `S` by `I ≤ maximalIdeal S` is a local ring. -/
theorem isLocalRing_quotient_of_le_maximalIdeal {S : Type*} [CommRing S] [IsLocalRing S]
    {I : Ideal S} (hI_le : I ≤ maximalIdeal S) : IsLocalRing (S ⧸ I) := by
  have _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hI_le)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
/-- Any quotient `S ⧸ I` of a Noetherian local ring `S` with `𝔪_S^N ≤ I ≤ 𝔪_S` is Artinian. -/
theorem isArtinianRing_quotient_of_pow_le {S : Type*} [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] {I : Ideal S} (hI_le : I ≤ maximalIdeal S)
    (hI_pow : ∃ N : ℕ, maximalIdeal S ^ N ≤ I) : IsArtinianRing (S ⧸ I) := by
  let _ : IsLocalRing (S ⧸ I) := isLocalRing_quotient_of_le_maximalIdeal hI_le
  obtain ⟨N, hN⟩ := hI_pow
  have hmax : maximalIdeal (S ⧸ I) = (maximalIdeal S).map (Ideal.Quotient.mk I) := by
    refine (eq_maximalIdeal (Ideal.IsMaximal.map_of_surjective_of_ker_le
      Ideal.Quotient.mk_surjective ?_)).symm
    rw [Ideal.mk_ker]
    exact hI_le
  have hkd : Ring.KrullDimLE 0 (S ⧸ I) := Ring.krullDimLE_zero_iff.mpr fun P hP ↦ by
    have hpow_le : maximalIdeal (S ⧸ I) ^ N ≤ P := by
      rw [hmax, ← Ideal.map_pow]
      refine Ideal.map_le_iff_le_comap.mpr (hN.trans fun x hx ↦ ?_)
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact P.zero_mem
    rw [le_antisymm (le_maximalIdeal hP.ne_top) (hP.le_of_pow_le hpow_le)]
    exact maximalIdeal.isMaximal _
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
/-- Descended `O`-algebra augmentation `(R.carrier ⧸ I) →ₐ[O] k` for `I ≤ maximalIdeal R`. -/
def cnlQuotAug (R : CNLAlg O k) (I : Ideal R.carrier)
    (hI_le : I ≤ maximalIdeal R.carrier) : (R.carrier ⧸ I) →ₐ[O] k :=
  Ideal.Quotient.liftₐ I R.aug fun _ hx ↦ CNLAlg.aug_eq_zero_iff.mpr (hI_le hx)
/-- Evaluation of `cnlQuotAug R I hI_le` on `Ideal.Quotient.mk I r`. -/
@[simp, grind =] theorem cnlQuotAug_mk (R : CNLAlg O k) (I : Ideal R.carrier)
    (hI_le : I ≤ maximalIdeal R.carrier) (r : R.carrier) :
    cnlQuotAug R I hI_le (Ideal.Quotient.mk I r) = R.aug r := rfl
/-- Surjectivity of `cnlQuotAug R I hI_le`. -/
theorem cnlQuotAug_surjective (R : CNLAlg O k) (I : Ideal R.carrier)
    (hI_le : I ≤ maximalIdeal R.carrier) : Function.Surjective (cnlQuotAug R I hI_le) :=
  fun c ↦ let ⟨r, hr⟩ := R.aug_surjective c
    ⟨Ideal.Quotient.mk I r, hr⟩
/-- Complete Noetherian local quotient `R ⧸ J ∈ Ĉ_O` for `J ≤ maximalIdeal R.carrier`. -/
def CNLAlg.quotient (R : CNLAlg O k) (J : Ideal R.carrier)
    (hJ : J ≤ maximalIdeal R.carrier) : CNLAlg O k :=
  let _ : IsLocalRing (R.carrier ⧸ J) := isLocalRing_quotient_of_le_maximalIdeal hJ
  let hne : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R.carrier).ne_top hJ
  let _ : IsAdicComplete (maximalIdeal (R.carrier ⧸ J)) (R.carrier ⧸ J) :=
    isAdicComplete_quotient_maximalIdeal J hne
  ⟨R.carrier ⧸ J, cnlQuotAug R J hJ, cnlQuotAug_surjective R J hJ⟩
/-- Canonical projection morphism `R → R ⧸ J` in `CNLHom` for `J ≤ maximalIdeal R.carrier`. -/
def CNLHom.quotientMk (R : CNLAlg O k) (J : Ideal R.carrier)
    (hJ : J ≤ maximalIdeal R.carrier) : CNLHom R (R.quotient J hJ) :=
  ⟨Ideal.Quotient.mkₐ O J, AlgHom.ext fun _ ↦ rfl⟩
/-- Artinian local `O`-algebra quotient `R ⧸ I ∈ C_O` for `𝔪_R^N ≤ I ≤ 𝔪_R`. -/
def cnlQuotArtin (R : CNLAlg O k) (I : Ideal R.carrier) (hI_le : I ≤ maximalIdeal R.carrier)
    (hI_pow : ∃ N : ℕ, maximalIdeal R.carrier ^ N ≤ I) : ArtinLocalAlg O k :=
  @ArtinLocalAlg.mk' O _ k _ _ (R.carrier ⧸ I) _ _
    (isArtinianRing_quotient_of_pow_le hI_le hI_pow)
    (isLocalRing_quotient_of_le_maximalIdeal hI_le)
    (cnlQuotAug R I hI_le) (cnlQuotAug_surjective R I hI_le)
/-- Augmentation formula for `cnlQuotArtin R I hI_le hI_pow`. -/
theorem cnlQuotArtin_augmentation_eq (R : CNLAlg O k) (I : Ideal R.carrier)
    (hI_le : I ≤ maximalIdeal R.carrier) (hI_pow : ∃ N : ℕ, maximalIdeal R.carrier ^ N ≤ I) :
    (cnlQuotArtin R I hI_le hI_pow).augmentation = cnlQuotAug R I hI_le :=
  @ArtinLocalAlg.augmentation_mk' O _ k _ _ (R.carrier ⧸ I) _ _
    (isArtinianRing_quotient_of_pow_le hI_le hI_pow)
    (isLocalRing_quotient_of_le_maximalIdeal hI_le) _ _
/-- Augmentation of `cnlQuotArtin R I hI_le hI_pow` evaluated on `Ideal.Quotient.mk I r`. -/
@[scoped simp, grind =] theorem cnlQuotArtin_augmentation_mk (R : CNLAlg O k) (I : Ideal R.carrier)
    (hI_le : I ≤ maximalIdeal R.carrier) (hI_pow : ∃ N : ℕ, maximalIdeal R.carrier ^ N ≤ I)
    (r : R.carrier) : (cnlQuotArtin R I hI_le hI_pow).augmentation
      (Ideal.Quotient.mk I r : R.carrier ⧸ I) = R.aug r := by
  rw [cnlQuotArtin_augmentation_eq]
  rfl
/-- The maximal ideal of `cnlQuotArtin R I hI_le hI_pow` is `(maximalIdeal R).map mk`. -/
theorem maximalIdeal_cnlQuotArtin (R : CNLAlg O k) (I : Ideal R.carrier)
    (hI_le : I ≤ maximalIdeal R.carrier) (hI_pow : ∃ N : ℕ, maximalIdeal R.carrier ^ N ≤ I) :
    maximalIdeal (cnlQuotArtin R I hI_le hI_pow).obj.left =
      (maximalIdeal R.carrier).map (Ideal.Quotient.mk I) := by
  let _ : IsLocalRing (R.carrier ⧸ I) := isLocalRing_quotient_of_le_maximalIdeal hI_le
  refine (eq_maximalIdeal (Ideal.IsMaximal.map_of_surjective_of_ker_le
    Ideal.Quotient.mk_surjective ?_)).symm
  rw [Ideal.mk_ker]
  exact hI_le

/-- Covariant functor `h_R : ArtinLocalAlg O k ⥤ Type u` pro-represented by `R : CNLAlg O k`. -/
def proRepFunctor (R : CNLAlg O k) : ArtinLocalAlg O k ⥤ Type u where
  obj A := { φ : R.carrier →ₐ[O] A.obj.left // A.augmentation.comp φ = R.aug }
  map f := TypeCat.ofHom fun φ ↦
    ⟨f.hom.left.hom.comp φ.1, by rw [← AlgHom.comp_assoc, ArtinLocalAlg.augmentation_comp, φ.2]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
/-- Object formula for `proRepFunctor R`. -/
theorem proRepFunctor_obj (R : CNLAlg O k) (A : ArtinLocalAlg O k) :
    (proRepFunctor R).obj A =
      { φ : R.carrier →ₐ[O] A.obj.left // A.augmentation.comp φ = R.aug } := rfl
/-- Underlying `AlgHom` of `(proRepFunctor R).map f φ`. -/
@[scoped simp, grind =] theorem proRepFunctor_map_coe {R : CNLAlg O k} {A B : ArtinLocalAlg O k}
    (f : A ⟶ B) (φ : (proRepFunctor R).obj A) :
    ((proRepFunctor R).map f φ).1 = f.hom.left.hom.comp φ.1 := rfl
/-- Elementwise evaluation of `(proRepFunctor R).map f φ` at `r : R.carrier`. -/
@[scoped simp, grind =] theorem proRepFunctor_map_apply {R : CNLAlg O k} {A B : ArtinLocalAlg O k}
    (f : A ⟶ B) (φ : (proRepFunctor R).obj A) (r : R.carrier) :
    ((proRepFunctor R).map f φ).1 r = f.hom.left.hom (φ.1 r) := rfl
/-- Elementwise augmentation identity `A.augmentation (φ.1 r) = R.aug r` for `φ ∈ h_R(A)`. -/
@[scoped simp] theorem proRepFunctor_augmentation_apply {R : CNLAlg O k} {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor R).obj A) (r : R.carrier) :
    A.augmentation (φ.1 r) = R.aug r := DFunLike.congr_fun φ.2 r
/-- Canonical quotient point `R → R ⧸ I` inside `(proRepFunctor R).obj (cnlQuotArtin R I ...)`. -/
def cnlQuotPoint (R : CNLAlg O k) (I : Ideal R.carrier) (hI_le : I ≤ maximalIdeal R.carrier)
    (hI_pow : ∃ N : ℕ, maximalIdeal R.carrier ^ N ≤ I) :
    (proRepFunctor R).obj (cnlQuotArtin R I hI_le hI_pow) :=
  ⟨Ideal.Quotient.mkₐ O I, AlgHom.ext fun r ↦ cnlQuotArtin_augmentation_mk R I hI_le hI_pow r⟩
/-- Evaluation of `cnlQuotPoint R I hI_le hI_pow` at `r : R.carrier`. -/
@[scoped simp, grind =] theorem cnlQuotPoint_apply (R : CNLAlg O k) (I : Ideal R.carrier)
    (hI_le : I ≤ maximalIdeal R.carrier) (hI_pow : ∃ N : ℕ, maximalIdeal R.carrier ^ N ≤ I)
    (r : R.carrier) : (cnlQuotPoint R I hI_le hI_pow).1 r =
      (Ideal.Quotient.mk I r : R.carrier ⧸ I) := rfl

section QuotTransitions
variable (R : CNLAlg O k) {I₁ I₂ I₃ : Ideal R.carrier}
  {h₁ : I₁ ≤ maximalIdeal R.carrier} {hp₁ : ∃ N : ℕ, maximalIdeal R.carrier ^ N ≤ I₁}
  {h₂ : I₂ ≤ maximalIdeal R.carrier} {hp₂ : ∃ N : ℕ, maximalIdeal R.carrier ^ N ≤ I₂}
  {h₃ : I₃ ≤ maximalIdeal R.carrier} {hp₃ : ∃ N : ℕ, maximalIdeal R.carrier ^ N ≤ I₃}
/-- Canonical transition morphism `cnlQuotArtin R I₁ ⟶ cnlQuotArtin R I₂` for `I₁ ≤ I₂`. -/
def cnlQuotArtinHom (hle : I₁ ≤ I₂) : cnlQuotArtin R I₁ h₁ hp₁ ⟶ cnlQuotArtin R I₂ h₂ hp₂ :=
  ArtinLocalAlg.homMk' (Ideal.Quotient.factorₐ O hle) <| by
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (cnlQuotArtin R I₂ h₂ hp₂).augmentation (Ideal.Quotient.mk I₂ r : R.carrier ⧸ I₂) =
      (cnlQuotArtin R I₁ h₁ hp₁).augmentation (Ideal.Quotient.mk I₁ r : R.carrier ⧸ I₁)
    rw [cnlQuotArtin_augmentation_mk, cnlQuotArtin_augmentation_mk]
/-- Evaluation of `cnlQuotArtinHom R hle` on `Ideal.Quotient.mk I₁ r`. -/
@[scoped simp, grind =] theorem cnlQuotArtinHom_apply_mk (hle : I₁ ≤ I₂) (r : R.carrier) :
    (cnlQuotArtinHom R (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂) hle).hom.left.hom
      (Ideal.Quotient.mk I₁ r : R.carrier ⧸ I₁) = (Ideal.Quotient.mk I₂ r : R.carrier ⧸ I₂) :=
  DFunLike.congr_fun
    (ArtinLocalAlg.homMk'_hom_left_hom (A := cnlQuotArtin R I₁ h₁ hp₁)
      (B := cnlQuotArtin R I₂ h₂ hp₂) (Ideal.Quotient.factorₐ O hle) _) (Ideal.Quotient.mk I₁ r)
/-- Surjectivity of the transition morphism `cnlQuotArtinHom R hle`. -/
theorem cnlQuotArtinHom_surjective (hle : I₁ ≤ I₂) :
    Function.Surjective
      (cnlQuotArtinHom R (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂) hle).hom.left.hom :=
  fun y ↦ let ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := I₂) y
    ⟨Ideal.Quotient.mk I₁ r, (cnlQuotArtinHom_apply_mk R hle r).trans hr⟩
/-- Functoriality of `cnlQuotArtinHom` under composition of ideal inclusions. -/
theorem cnlQuotArtinHom_comp (h₁₂ : I₁ ≤ I₂) (h₂₃ : I₂ ≤ I₃) :
    cnlQuotArtinHom R (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂) h₁₂ ≫
      cnlQuotArtinHom R (h₁ := h₂) (hp₁ := hp₂) (h₂ := h₃) (hp₂ := hp₃) h₂₃ =
      cnlQuotArtinHom R (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₃) (hp₂ := hp₃) (h₁₂.trans h₂₃) := by
  ext x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := I₁) x
  change (cnlQuotArtinHom R (h₁ := h₂) (hp₁ := hp₂) (h₂ := h₃) (hp₂ := hp₃) h₂₃).hom.left.hom
      ((cnlQuotArtinHom R (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂) h₁₂).hom.left.hom
        (Ideal.Quotient.mk I₁ r)) =
    (cnlQuotArtinHom R (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₃) (hp₂ := hp₃)
      (h₁₂.trans h₂₃)).hom.left.hom (Ideal.Quotient.mk I₁ r)
  rw [cnlQuotArtinHom_apply_mk, cnlQuotArtinHom_apply_mk, cnlQuotArtinHom_apply_mk]
/-- Identity law `cnlQuotArtinHom R le_rfl = 𝟙 _`. -/
@[simp] theorem cnlQuotArtinHom_refl :
    cnlQuotArtinHom R (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₁) (hp₂ := hp₁) le_rfl = 𝟙 _ := by
  ext x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := I₁) x
  exact cnlQuotArtinHom_apply_mk R le_rfl r
/-- Pushing `cnlQuotPoint R I₁` forward along `cnlQuotArtinHom R hle` gives `cnlQuotPoint R I₂`. -/
@[scoped simp, grind =] theorem cnlQuotArtinHom_map_cnlQuotPoint (hle : I₁ ≤ I₂) :
    (proRepFunctor R).map
      (cnlQuotArtinHom R (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂) hle)
      (cnlQuotPoint R I₁ h₁ hp₁) = cnlQuotPoint R I₂ h₂ hp₂ := by
  apply Subtype.ext
  ext r
  rw [proRepFunctor_map_apply, cnlQuotPoint_apply, cnlQuotPoint_apply, cnlQuotArtinHom_apply_mk]
end QuotTransitions

/-- Power-of-maximal-ideal Artinian quotient `R ⧸ 𝔪_R^N ∈ C_O` for `1 ≤ N`. -/
def cnlPowQuotArtin (R : CNLAlg O k) (N : ℕ) (hN : 1 ≤ N) : ArtinLocalAlg O k :=
  cnlQuotArtin R (maximalIdeal R.carrier ^ N)
    (Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp hN)) ⟨N, le_rfl⟩
/-- Canonical `N`-th adic quotient point `p_N ∈ h_R(R ⧸ 𝔪_R^N)` for `1 ≤ N`. -/
def cnlPowQuotPoint (R : CNLAlg O k) (N : ℕ) (hN : 1 ≤ N) :
    (proRepFunctor R).obj (cnlPowQuotArtin R N hN) :=
  cnlQuotPoint R (maximalIdeal R.carrier ^ N)
    (Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp hN)) ⟨N, le_rfl⟩
/-- Evaluation of `cnlPowQuotPoint R N hN` at `r : R.carrier`. -/
@[scoped simp, grind =] theorem cnlPowQuotPoint_apply (R : CNLAlg O k) (N : ℕ) (hN : 1 ≤ N)
    (r : R.carrier) : (cnlPowQuotPoint R N hN).1 r =
      (Ideal.Quotient.mk (maximalIdeal R.carrier ^ N) r :
        R.carrier ⧸ maximalIdeal R.carrier ^ N) := rfl
/-- Every `φ ∈ (proRepFunctor R).obj A` maps `maximalIdeal R.carrier` into `maximalIdeal A`. -/
theorem proRepFunctor_mem_maximalIdeal {R : CNLAlg O k} {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor R).obj A) {x : R.carrier} (hx : x ∈ maximalIdeal R.carrier) :
    φ.1 x ∈ maximalIdeal A.obj.left := by
  rw [← ArtinLocalAlg.augmentation_eq_zero_iff, proRepFunctor_augmentation_apply]
  exact CNLAlg.aug_eq_zero_iff.mpr hx
/-- Ideal-pushforward form of `proRepFunctor_mem_maximalIdeal`. -/
theorem proRepFunctor_map_maximalIdeal_le {R : CNLAlg O k} {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor R).obj A) :
    Ideal.map φ.1.toRingHom (maximalIdeal R.carrier) ≤ maximalIdeal A.obj.left :=
  Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ proRepFunctor_mem_maximalIdeal φ hx
/-- When `maximalIdeal A.obj.left ^ N = ⊥`, every `φ ∈ h_R(A)` vanishes on `maximalIdeal R ^ N`. -/
theorem proRepFunctor_vanishes_on_pow {R : CNLAlg O k} {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor R).obj A) {N : ℕ} (hN : maximalIdeal A.obj.left ^ N = ⊥) :
    maximalIdeal R.carrier ^ N ≤ RingHom.ker φ.1.toRingHom := by
  have hpow := Ideal.pow_right_mono (proRepFunctor_map_maximalIdeal_le φ) N
  rwa [← Ideal.map_pow, hN, le_bot_iff, Ideal.map_eq_bot_iff_le_ker] at hpow
/-- Every `φ ∈ h_R(A)` vanishing on `I` factors uniquely through `cnlQuotArtin R I hI_le hI_pow`. -/
theorem existsUnique_factor_cnlQuotArtin {R : CNLAlg O k} {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor R).obj A) (I : Ideal R.carrier) (hI_le : I ≤ maximalIdeal R.carrier)
    (hI_pow : ∃ N : ℕ, maximalIdeal R.carrier ^ N ≤ I) (hker : I ≤ RingHom.ker φ.1.toRingHom) :
    ∃! f : cnlQuotArtin R I hI_le hI_pow ⟶ A,
      (proRepFunctor R).map f (cnlQuotPoint R I hI_le hI_pow) = φ := by
  let ψ : (cnlQuotArtin R I hI_le hI_pow).obj.left →ₐ[O] A.obj.left :=
    Ideal.Quotient.liftₐ I φ.1 fun _ hx ↦ hker hx
  have haug : A.augmentation.comp ψ = (cnlQuotArtin R I hI_le hI_pow).augmentation := by
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    change A.augmentation (φ.1 r) =
      (cnlQuotArtin R I hI_le hI_pow).augmentation (Ideal.Quotient.mk I r)
    rw [proRepFunctor_augmentation_apply, cnlQuotArtin_augmentation_mk]
  refine ⟨ArtinLocalAlg.homMk' ψ haug, Subtype.ext (AlgHom.ext fun r ↦ ?_), fun g hg ↦ ?_⟩
  · exact DFunLike.congr_fun
      (ArtinLocalAlg.homMk'_hom_left_hom (A := cnlQuotArtin R I hI_le hI_pow) (B := A) ψ haug)
      (Ideal.Quotient.mk I r)
  · ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    have hr := DFunLike.congr_fun (congrArg Subtype.val hg) r
    rw [proRepFunctor_map_apply, cnlQuotPoint_apply] at hr
    exact hr.trans (DFunLike.congr_fun
      (ArtinLocalAlg.homMk'_hom_left_hom (A := cnlQuotArtin R I hI_le hI_pow) (B := A) ψ haug)
      (Ideal.Quotient.mk I r)).symm
/-- Nilpotent factorization through `R ⧸ 𝔪_R^N` when `1 ≤ N` and `𝔪_A^N = ⊥`. -/
theorem existsUnique_factor_cnlPowQuotArtin {R : CNLAlg O k} {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor R).obj A) {N : ℕ} (hN : 1 ≤ N) (hpow : maximalIdeal A.obj.left ^ N = ⊥) :
    ∃! f : cnlPowQuotArtin R N hN ⟶ A,
      (proRepFunctor R).map f (cnlPowQuotPoint R N hN) = φ :=
  existsUnique_factor_cnlQuotArtin φ (maximalIdeal R.carrier ^ N)
    (Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp hN)) ⟨N, le_rfl⟩
    (proRepFunctor_vanishes_on_pow φ hpow)
end ArtinQuotients

/-! ### 3. Schlessinger Conditions, Reduced Cotangent Space, and Pro-Yoneda Lemma -/

section SchlessingerAndCotangent
section Pullbacks
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]
/-- `(proRepFunctor R).obj (residue O k)` has the unique inhabitant `R.aug`. -/
@[instance_reducible] def uniqueProRepFunctorResidue (R : CNLAlg O k) :
    Unique ((proRepFunctor R).obj (ArtinLocalAlg.residue O k)) where
  default := ⟨R.aug, AlgHom.ext fun r ↦
    DFunLike.congr_fun (ArtinLocalAlg.augmentation_residue (Λ := O) (k := k)) (R.aug r)⟩
  uniq φ := Subtype.ext <| AlgHom.ext fun r ↦
    (DFunLike.congr_fun (ArtinLocalAlg.augmentation_residue (Λ := O) (k := k))
      (φ.1 r)).symm.trans (DFunLike.congr_fun φ.2 r)
/-- Every pro-represented functor `proRepFunctor R` satisfies Schlessinger's `(H0)`. -/
scoped instance instHasSchlessingerH0ProRepFunctor (R : CNLAlg O k) :
    HasSchlessingerH0 (proRepFunctor R) := ⟨⟨uniqueProRepFunctorResidue R⟩⟩
/-- `proRepFunctor R` preserves pullbacks along surjective morphisms in `ArtinLocalAlg O k`. -/
theorem bijective_schlessingerPullbackMap_proRepFunctor (R : CNLAlg O k)
    {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (proRepFunctor R) f g hg) := by
  refine ⟨fun φ₁ φ₂ h ↦ ?_, fun ⟨⟨φ', φ''⟩, hfg⟩ ↦ ?_⟩
  · apply Subtype.ext
    ext r
    have h₁ := DFunLike.congr_fun (congrArg Subtype.val (congrArg (fun p ↦ p.1.1) h)) r
    have h₂ := DFunLike.congr_fun (congrArg Subtype.val (congrArg (fun p ↦ p.1.2) h)) r
    simp only [schlessingerPullbackMap_apply_fst, schlessingerPullbackMap_apply_snd,
      proRepFunctor_map_apply, ArtinLocalAlg.pullbackFst_hom_left_hom_apply,
      ArtinLocalAlg.pullbackSnd_hom_left_hom_apply] at h₁ h₂
    exact Subtype.ext (Prod.ext h₁ h₂)
  · let ψ : R.carrier →ₐ[O] (ArtinLocalAlg.pullback f g hg).obj.left :=
      (φ'.1.prod φ''.1).codRestrict (AlgHom.pullback f.hom.left.hom g.hom.left.hom) fun r ↦
        DFunLike.congr_fun (congrArg Subtype.val hfg) r
    have haug : (ArtinLocalAlg.pullback f g hg).augmentation.comp ψ = R.aug := by
      ext r
      rw [AlgHom.comp_apply, ArtinLocalAlg.augmentation_pullback_apply]
      exact proRepFunctor_augmentation_apply φ' r
    let z : (proRepFunctor R).obj (ArtinLocalAlg.pullback f g hg) := ⟨ψ, haug⟩
    refine ⟨z, Subtype.ext (Prod.ext (Subtype.ext (AlgHom.ext fun r ↦ ?_))
      (Subtype.ext (AlgHom.ext fun r ↦ ?_)))⟩
    · rw [schlessingerPullbackMap_apply_fst, proRepFunctor_map_apply,
        ArtinLocalAlg.pullbackFst_hom_left_hom_apply]
      rfl
    · rw [schlessingerPullbackMap_apply_snd, proRepFunctor_map_apply,
        ArtinLocalAlg.pullbackSnd_hom_left_hom_apply]
      rfl
/-- `PreservesSchlessingerPullbacks` instance for `proRepFunctor R`. -/
scoped instance instPreservesSchlessingerPullbacksProRepFunctor (R : CNLAlg O k) :
    PreservesSchlessingerPullbacks (proRepFunctor R) where
  bijective_pullback f g hg := bijective_schlessingerPullbackMap_proRepFunctor R f g hg
/-- Every pro-represented functor `proRepFunctor R` satisfies Schlessinger's `(H1)`. -/
theorem hasSchlessingerH1_proRepFunctor (R : CNLAlg O k) :
    HasSchlessingerH1 (proRepFunctor R) := inferInstance
/-- Every pro-represented functor `proRepFunctor R` satisfies Schlessinger's `(H2)`. -/
theorem hasSchlessingerH2_proRepFunctor (R : CNLAlg O k) :
    HasSchlessingerH2 (proRepFunctor R) := inferInstance
/-- Every pro-represented functor `proRepFunctor R` satisfies Schlessinger's `(H4)`. -/
theorem hasSchlessingerH4_proRepFunctor (R : CNLAlg O k) :
    HasSchlessingerH4 (proRepFunctor R) := inferInstance
end Pullbacks

/-- The square of the maximal ideal `(ε)` of `k[ε]` is zero. -/
theorem maximalIdeal_dualNumbers_sq_eq_bot (k : Type u) [Field k] :
    maximalIdeal k[ε] ^ 2 = (⊥ : Ideal k[ε]) := by
  rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.span_singleton_pow, sq, eps_mul_eps,
    Ideal.span_singleton_eq_bot]

section Cotangent
variable (O : Type u) [CommRing O] [IsLocalRing O] {k : Type u} [Field k] [Algebra O k]
/-- The first-order cotangent subideal `𝔪_O R + 𝔪_R^2 ≤ R` of `R : CNLAlg O k`. -/
def cotangentSubideal (R : CNLAlg O k) : Ideal R.carrier :=
  Ideal.map (algebraMap O R.carrier) (maximalIdeal O) ⊔ maximalIdeal R.carrier ^ 2
/-- Under `[IsResidueAlgebra O k]`, `cotangentSubideal O R ≤ maximalIdeal R.carrier`. -/
theorem cotangentSubideal_le_maximalIdeal [IsResidueAlgebra O k] (R : CNLAlg O k) :
    cotangentSubideal O R ≤ maximalIdeal R.carrier :=
  sup_le R.map_maximalIdeal_base_le (Ideal.pow_le_self two_ne_zero)
/-- Submodule `(𝔪_O R + 𝔪_R^2) ∩ 𝔪_R` inside `↥(IsLocalRing.maximalIdeal R.carrier)`. -/
def cotangentSubmodule (R : CNLAlg O k) : Submodule R.carrier ↥(maximalIdeal R.carrier) :=
  Submodule.comap (maximalIdeal R.carrier).subtype (cotangentSubideal O R)
/-- The *reduced relative `O`-cotangent space* `𝔱_R^* := 𝔪_R / (𝔪_O R + 𝔪_R^2)` of `R`. -/
def ReducedCotangent (R : CNLAlg O k) : Type u :=
  ↥(maximalIdeal R.carrier) ⧸ cotangentSubmodule O R

/-- Additive group structure on the reduced relative `O`-cotangent space `ReducedCotangent O R`. -/
scoped instance instAddCommGroupReducedCotangent (R : CNLAlg O k) :
    AddCommGroup (ReducedCotangent O R) :=
  Submodule.Quotient.addCommGroup (cotangentSubmodule O R)

variable {O}
/-- Quotient projection `𝔪_R → ReducedCotangent O R`. -/
def ReducedCotangent.mk (R : CNLAlg O k) (x : maximalIdeal R.carrier) : ReducedCotangent O R :=
  Quotient.mk'' x
/-- Surjectivity of `ReducedCotangent.mk R`. -/
theorem ReducedCotangent.mk_surjective (R : CNLAlg O k) :
    Function.Surjective (ReducedCotangent.mk (O := O) R) :=
  fun q ↦ Quotient.inductionOn' q fun x ↦ ⟨x, rfl⟩
/-- `ReducedCotangent.mk R 0 = 0`. -/
@[simp, grind =] theorem ReducedCotangent.mk_zero (R : CNLAlg O k) :
    ReducedCotangent.mk (O := O) R 0 = 0 := rfl
/-- Additivity of `ReducedCotangent.mk R`. -/
@[simp, grind =] theorem ReducedCotangent.mk_add (R : CNLAlg O k)
    (x y : maximalIdeal R.carrier) : ReducedCotangent.mk (O := O) R (x + y) =
      ReducedCotangent.mk (O := O) R x + ReducedCotangent.mk (O := O) R y := rfl
/-- Subtraction compatibility of `ReducedCotangent.mk R`. -/
@[simp, grind =] theorem ReducedCotangent.mk_sub (R : CNLAlg O k)
    (x y : maximalIdeal R.carrier) : ReducedCotangent.mk (O := O) R (x - y) =
      ReducedCotangent.mk (O := O) R x - ReducedCotangent.mk (O := O) R y := rfl
/-- `ReducedCotangent.mk R x = 0` iff `x.1 ∈ cotangentSubideal O R`. -/
@[simp, grind =] theorem ReducedCotangent.mk_eq_zero_iff {R : CNLAlg O k}
    {x : maximalIdeal R.carrier} :
    ReducedCotangent.mk (O := O) R x = 0 ↔ x.1 ∈ cotangentSubideal O R := by
  rw [ReducedCotangent.mk, Submodule.Quotient.mk''_eq_mk]
  exact Submodule.Quotient.mk_eq_zero (cotangentSubmodule O R)
/-- Equality of `ReducedCotangent.mk R` classes modulo `cotangentSubideal O R`. -/
theorem ReducedCotangent.mk_eq_mk_iff {R : CNLAlg O k} {x y : maximalIdeal R.carrier} :
    ReducedCotangent.mk (O := O) R x = ReducedCotangent.mk (O := O) R y ↔
      (x - y).1 ∈ cotangentSubideal O R := by
  rw [← sub_eq_zero, ← ReducedCotangent.mk_sub, ReducedCotangent.mk_eq_zero_iff]
/-- Eliminate out of `ReducedCotangent O R` from a function on `maximalIdeal R.carrier`. -/
def ReducedCotangent.lift (R : CNLAlg O k) {α : Sort*} (f : maximalIdeal R.carrier → α)
    (hf : ∀ x₁ x₂ : maximalIdeal R.carrier,
      (x₁ - x₂).1 ∈ cotangentSubideal O R → f x₁ = f x₂) (q : ReducedCotangent O R) : α :=
  Quotient.liftOn' q f fun x₁ x₂ h ↦
    hf x₁ x₂ ((Submodule.quotientRel_def (cotangentSubmodule O R)).mp h)
/-- Evaluation of `ReducedCotangent.lift R f hf` on `ReducedCotangent.mk R x`. -/
@[simp, grind =] theorem ReducedCotangent.lift_mk (R : CNLAlg O k) {α : Sort*}
    (f : maximalIdeal R.carrier → α)
    (hf : ∀ x₁ x₂ : maximalIdeal R.carrier,
      (x₁ - x₂).1 ∈ cotangentSubideal O R → f x₁ = f x₂)
    (x : maximalIdeal R.carrier) :
    ReducedCotangent.lift (O := O) R f hf (ReducedCotangent.mk (O := O) R x) = f x := rfl

/-- Congruence of `R`-module scaling modulo `cotangentSubideal O R` when `R.aug r₁ = R.aug r₂`. -/
theorem smul_sub_mem_cotangentSubideal {R : CNLAlg O k} {r₁ r₂ : R.carrier}
    (hr : R.aug r₁ = R.aug r₂) {x₁ x₂ : maximalIdeal R.carrier}
    (hx : (x₁ - x₂).1 ∈ cotangentSubideal O R) : (r₁ • x₁ - r₂ • x₂).1 ∈ cotangentSubideal O R := by
  have hdiff_m : r₁ - r₂ ∈ maximalIdeal R.carrier :=
    CNLAlg.aug_eq_zero_iff.mp (by rw [map_sub, hr, sub_self])
  have hmul_sq : (r₁ - r₂) * x₁.1 ∈ cotangentSubideal O R := by
    refine Ideal.mem_sup_right ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul hdiff_m x₁.2
  have hid : (r₁ • x₁ - r₂ • x₂).1 = (r₁ - r₂) * x₁.1 + r₂ * (x₁.1 - x₂.1) := by
    change r₁ * x₁.1 - r₂ * x₂.1 = (r₁ - r₂) * x₁.1 + r₂ * (x₁.1 - x₂.1)
    ring
  rw [hid]
  exact add_mem hmul_sq ((cotangentSubideal O R).mul_mem_left r₂ hx)
/-- Scaling `ReducedCotangent.mk R x` by `r₁` or `r₂` with equal augmentation agrees. -/
theorem ReducedCotangent.mk_smul_eq_of_aug_eq {R : CNLAlg O k} {r₁ r₂ : R.carrier}
    (hr : R.aug r₁ = R.aug r₂) (x : maximalIdeal R.carrier) :
    ReducedCotangent.mk (O := O) R (r₁ • x) = ReducedCotangent.mk (O := O) R (r₂ • x) :=
  ReducedCotangent.mk_eq_mk_iff.mpr (smul_sub_mem_cotangentSubideal hr (by simp))
/-- Scalar multiplication of `c : k` on `ReducedCotangent O R` via `R.augLift c`. -/
noncomputable def ReducedCotangent.smul (R : CNLAlg O k) (c : k) (q : ReducedCotangent O R) :
    ReducedCotangent O R :=
  ReducedCotangent.lift (O := O) R (fun x ↦ ReducedCotangent.mk (O := O) R (R.augLift c • x))
    (fun _ _ hx ↦ ReducedCotangent.mk_eq_mk_iff.mpr (smul_sub_mem_cotangentSubideal rfl hx)) q
/-- Evaluation of `ReducedCotangent.smul R c` on `ReducedCotangent.mk R x`. -/
@[simp, grind =] theorem ReducedCotangent.smul_mk (R : CNLAlg O k) (c : k)
    (x : maximalIdeal R.carrier) :
    ReducedCotangent.smul (O := O) R c (ReducedCotangent.mk (O := O) R x) =
      ReducedCotangent.mk (O := O) R (R.augLift c • x) := rfl

/-- Canonical `k`-vector space structure on `ReducedCotangent O R`. -/
noncomputable scoped instance instModuleReducedCotangent (R : CNLAlg O k) :
    Module k (ReducedCotangent O R) where
  smul := ReducedCotangent.smul (O := O) R
  one_smul q := by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q
    refine (ReducedCotangent.mk_smul_eq_of_aug_eq (r₁ := R.augLift 1) (r₂ := 1) ?_ x).trans
      (congrArg (ReducedCotangent.mk (O := O) R) (one_smul _ x))
    rw [R.aug_augLift, map_one]
  mul_smul a b q := by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q
    refine (ReducedCotangent.mk_smul_eq_of_aug_eq
      (r₁ := R.augLift (a * b)) (r₂ := R.augLift a * R.augLift b) ?_ x).trans
      (congrArg (ReducedCotangent.mk (O := O) R) (mul_smul _ _ x))
    rw [R.aug_augLift, map_mul, R.aug_augLift, R.aug_augLift]
  smul_zero c := by
    change ReducedCotangent.mk (O := O) R (R.augLift c • 0) = 0
    rw [smul_zero, ReducedCotangent.mk_zero]
  smul_add c q₁ q₂ := by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q₁
    obtain ⟨y, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q₂
    change ReducedCotangent.smul (O := O) R c
        (ReducedCotangent.mk (O := O) R x + ReducedCotangent.mk (O := O) R y) =
      ReducedCotangent.smul (O := O) R c (ReducedCotangent.mk (O := O) R x) +
        ReducedCotangent.smul (O := O) R c (ReducedCotangent.mk (O := O) R y)
    rw [← ReducedCotangent.mk_add, ReducedCotangent.smul_mk, ReducedCotangent.smul_mk,
      ReducedCotangent.smul_mk, smul_add, ReducedCotangent.mk_add]
  add_smul a b q := by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q
    change ReducedCotangent.smul (O := O) R (a + b) (ReducedCotangent.mk (O := O) R x) =
      ReducedCotangent.smul (O := O) R a (ReducedCotangent.mk (O := O) R x) +
        ReducedCotangent.smul (O := O) R b (ReducedCotangent.mk (O := O) R x)
    rw [ReducedCotangent.smul_mk, ReducedCotangent.smul_mk, ReducedCotangent.smul_mk,
      ← ReducedCotangent.mk_add, ← add_smul]
    refine ReducedCotangent.mk_smul_eq_of_aug_eq
      (r₁ := R.augLift (a + b)) (r₂ := R.augLift a + R.augLift b) ?_ x
    rw [R.aug_augLift, map_add, R.aug_augLift, R.aug_augLift]
  zero_smul q := by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q
    change ReducedCotangent.smul (O := O) R 0 (ReducedCotangent.mk (O := O) R x) = 0
    rw [ReducedCotangent.smul_mk]
    refine (ReducedCotangent.mk_smul_eq_of_aug_eq (r₁ := R.augLift 0) (r₂ := 0) ?_ x).trans ?_
    · rw [R.aug_augLift, map_zero]
    · rw [zero_smul, ReducedCotangent.mk_zero]

/-- Scalar action formula `(R.aug r) • ReducedCotangent.mk R x = ReducedCotangent.mk R (r • x)`. -/
@[scoped simp] theorem ReducedCotangent.aug_smul_mk (R : CNLAlg O k) (r : R.carrier)
    (x : maximalIdeal R.carrier) :
    R.aug r • ReducedCotangent.mk (O := O) R x = ReducedCotangent.mk (O := O) R (r • x) :=
  ReducedCotangent.mk_smul_eq_of_aug_eq (r₁ := R.augLift (R.aug r)) (r₂ := r)
    (R.aug_augLift (R.aug r)) x
/-- Base-ring scalar action `(algebraMap O k a) • mk R x = mk R (algebraMap O R.carrier a • x)`. -/
@[scoped simp] theorem ReducedCotangent.algebraMap_smul_mk (R : CNLAlg O k) (a : O)
    (x : maximalIdeal R.carrier) : algebraMap O k a • ReducedCotangent.mk (O := O) R x =
      ReducedCotangent.mk (O := O) R (algebraMap O R.carrier a • x) := by
  rw [← R.aug.commutes a, ReducedCotangent.aug_smul_mk]
/-- Since `R.carrier` is Noetherian, `ReducedCotangent O R` is finite-dimensional over `k`. -/
scoped instance instModuleFiniteReducedCotangent (R : CNLAlg O k) :
    Module.Finite k (ReducedCotangent O R) := by
  classical
  obtain ⟨s, hs⟩ : (⊤ : Submodule R.carrier ↥(maximalIdeal R.carrier)).FG :=
    IsNoetherian.noetherian _
  let t : Finset (ReducedCotangent O R) := s.image (ReducedCotangent.mk (O := O) R)
  let K : Submodule k (ReducedCotangent O R) := Submodule.span k (t : Set (ReducedCotangent O R))
  have htop : K = ⊤ := eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q
    have hx : x ∈ Submodule.span R.carrier (s : Set ↥(maximalIdeal R.carrier)) := by
      rw [hs]
      trivial
    refine Submodule.span_induction (p := fun y _ ↦ ReducedCotangent.mk (O := O) R y ∈ K)
      (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
      (K.zero_mem)
      (fun u v _ _ hu hv ↦ (ReducedCotangent.mk_add R u v).symm ▸ K.add_mem hu hv)
      (fun r u _ hu ↦ ?_) hx
    rw [← ReducedCotangent.aug_smul_mk]
    exact K.smul_mem (R.aug r) hu
  exact ⟨⟨t, htop⟩⟩

/-- Functorial `k`-linear pushforward `ReducedCotangent O R →ₗ[k] ReducedCotangent O S`. -/
noncomputable def ReducedCotangent.map {R S : CNLAlg O k} (f : CNLHom R S) :
    ReducedCotangent O R →ₗ[k] ReducedCotangent O S where
  toFun := ReducedCotangent.lift (O := O) R
    (fun x ↦ ReducedCotangent.mk (O := O) S ⟨f.hom x.1, f.mem_maximalIdeal x.2⟩)
    fun x₁ x₂ hx ↦ by
      rw [ReducedCotangent.mk_eq_mk_iff]
      change f.hom x₁.1 - f.hom x₂.1 ∈ cotangentSubideal O S
      rw [← map_sub]
      have hmap : Ideal.map f.hom.toRingHom (cotangentSubideal O R) ≤ cotangentSubideal O S := by
        refine Ideal.map_le_iff_le_comap.mpr (sup_le ?_ ?_)
        · refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
          rw [Ideal.mem_comap, Ideal.mem_comap]
          change f.hom (algebraMap O R.carrier a) ∈ cotangentSubideal O S
          rw [f.hom.commutes a]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem (algebraMap O S.carrier) ha)
        · rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
          exact (Ideal.pow_right_mono f.map_maximalIdeal_le 2).trans le_sup_right
      exact hmap (Ideal.mem_map_of_mem f.hom.toRingHom hx)
  map_add' q₁ q₂ := by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q₁
    obtain ⟨y, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q₂
    rw [← ReducedCotangent.mk_add, ReducedCotangent.lift_mk, ReducedCotangent.lift_mk,
      ReducedCotangent.lift_mk, ← ReducedCotangent.mk_add]
    exact congrArg (ReducedCotangent.mk (O := O) S) (Subtype.ext (map_add f.hom x.1 y.1))
  map_smul' c q := by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q
    obtain ⟨r, rfl⟩ := R.aug_surjective c
    rw [RingHom.id_apply, ReducedCotangent.aug_smul_mk, ReducedCotangent.lift_mk,
      ReducedCotangent.lift_mk, ← f.aug_apply r, ReducedCotangent.aug_smul_mk]
    exact congrArg (ReducedCotangent.mk (O := O) S) (Subtype.ext (map_mul f.hom r x.1))
/-- Evaluation of `ReducedCotangent.map f` on `ReducedCotangent.mk R x`. -/
@[simp, grind =] theorem ReducedCotangent.map_mk {R S : CNLAlg O k} (f : CNLHom R S)
    (x : maximalIdeal R.carrier) :
    ReducedCotangent.map (O := O) f (ReducedCotangent.mk (O := O) R x) =
      ReducedCotangent.mk (O := O) S ⟨f.hom x.1, f.mem_maximalIdeal x.2⟩ := rfl
/-- `k`-linear equivalence `ReducedCotangent O R ≃ₗ[k] ReducedCotangent O S` for `CNLEquiv R S`. -/
noncomputable def ReducedCotangent.mapEquiv {R S : CNLAlg O k} (e : CNLEquiv R S) :
    ReducedCotangent O R ≃ₗ[k] ReducedCotangent O S :=
  LinearEquiv.ofLinearMap (ReducedCotangent.map (O := O) e.toCNLHom)
    (ReducedCotangent.map (O := O) e.symm.toCNLHom)
    (LinearMap.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) S q
      rw [LinearMap.comp_apply, LinearMap.id_apply, ReducedCotangent.map_mk,
        ReducedCotangent.map_mk]
      exact congrArg (ReducedCotangent.mk (O := O) S) (Subtype.ext (e.equiv.apply_symm_apply x.1)))
    (LinearMap.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q
      rw [LinearMap.comp_apply, LinearMap.id_apply, ReducedCotangent.map_mk,
        ReducedCotangent.map_mk]
      exact congrArg (ReducedCotangent.mk (O := O) R) (Subtype.ext (e.equiv.symm_apply_apply x.1)))

section TangentIso
variable (O) [IsResidueAlgebra O k]
/-- Every dual-number morphism `φ ∈ h_R(k[ε])` vanishes on `cotangentSubideal O R`. -/
theorem cotangentSubideal_le_ker_dualNumbers (R : CNLAlg O k)
    (φ : (proRepFunctor R).obj (ArtinLocalAlg.dualNumbers O k)) :
    cotangentSubideal O R ≤ RingHom.ker φ.1.toRingHom := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_)
    (proRepFunctor_vanishes_on_pow φ (maximalIdeal_dualNumbers_sq_eq_bot k))
  rw [Ideal.mem_comap, RingHom.mem_ker]
  change φ.1 (algebraMap O R.carrier a) = 0
  rw [φ.1.commutes a]
  have ha0 : algebraMap O k a = 0 := by
    rwa [← RingHom.mem_ker, IsResidueAlgebra.ker_eq (O := O) (k := k)]
  change (algebraMap k k[ε]) (algebraMap O k a) = 0
  rw [ha0, map_zero]

/-- Canonical first-order differential `R.carrier → ReducedCotangent O R`. -/
noncomputable def cotangentDiff (R : CNLAlg O k) (r : R.carrier) : ReducedCotangent O R :=
  let a := ((IsResidueAlgebra.surjective (O := O) (k := k)) (R.aug r)).choose
  ReducedCotangent.mk (O := O) R ⟨r - algebraMap O R.carrier a, by
    rw [← CNLAlg.aug_eq_zero_iff, map_sub, R.aug.commutes,
      ((IsResidueAlgebra.surjective (O := O) (k := k)) (R.aug r)).choose_spec, sub_self]⟩
/-- Independence of `cotangentDiff O R r` from the chosen residue lift `a : O`. -/
theorem cotangentDiff_eq_of_algebraMap_eq (R : CNLAlg O k) (r : R.carrier) (a : O)
    (ha : algebraMap O k a = R.aug r) : cotangentDiff O R r = ReducedCotangent.mk (O := O) R
      ⟨r - algebraMap O R.carrier a, by
        rw [← CNLAlg.aug_eq_zero_iff, map_sub, R.aug.commutes, ha, sub_self]⟩ := by
  let a₀ := ((IsResidueAlgebra.surjective (O := O) (k := k)) (R.aug r)).choose
  have ha₀ : algebraMap O k a₀ = R.aug r :=
    ((IsResidueAlgebra.surjective (O := O) (k := k)) (R.aug r)).choose_spec
  change ReducedCotangent.mk (O := O) R ⟨r - algebraMap O R.carrier a₀, _⟩ = _
  rw [← sub_eq_zero, ← ReducedCotangent.mk_sub, ReducedCotangent.mk_eq_zero_iff]
  change (r - algebraMap O R.carrier a₀) - (r - algebraMap O R.carrier a) ∈ cotangentSubideal O R
  have hrew : (r - algebraMap O R.carrier a₀) - (r - algebraMap O R.carrier a) =
      algebraMap O R.carrier (a - a₀) := by
    rw [map_sub]
    ring
  rw [hrew]
  refine Ideal.mem_sup_left (Ideal.mem_map_of_mem (algebraMap O R.carrier) ?_)
  rw [← IsResidueAlgebra.ker_eq (O := O) (k := k), RingHom.mem_ker, map_sub, ha, ha₀, sub_self]
/-- On `x : maximalIdeal R.carrier`, `cotangentDiff O R x.1 = ReducedCotangent.mk R x`. -/
@[simp] theorem cotangentDiff_mem_maximalIdeal (R : CNLAlg O k) (x : maximalIdeal R.carrier) :
    cotangentDiff O R x.1 = ReducedCotangent.mk (O := O) R x := by
  have h0 : algebraMap O k 0 = R.aug x.1 := by rw [map_zero, CNLAlg.aug_eq_zero_iff.mpr x.2]
  rw [cotangentDiff_eq_of_algebraMap_eq O R x.1 0 h0]
  exact congrArg (ReducedCotangent.mk (O := O) R) (Subtype.ext (by simp))
/-- `cotangentDiff O R` vanishes on `algebraMap O R.carrier a`. -/
@[simp] theorem cotangentDiff_algebraMap (R : CNLAlg O k) (a : O) :
    cotangentDiff O R (algebraMap O R.carrier a) = 0 := by
  rw [cotangentDiff_eq_of_algebraMap_eq O R (algebraMap O R.carrier a) a (R.aug.commutes a).symm]
  exact (congrArg (ReducedCotangent.mk (O := O) R) (Subtype.ext (sub_self _))).trans
    (ReducedCotangent.mk_zero R)
/-- Additivity of `cotangentDiff O R`. -/
theorem cotangentDiff_add (R : CNLAlg O k) (r₁ r₂ : R.carrier) :
    cotangentDiff O R (r₁ + r₂) = cotangentDiff O R r₁ + cotangentDiff O R r₂ := by
  obtain ⟨a₁, ha₁⟩ := IsResidueAlgebra.surjective (O := O) (k := k) (R.aug r₁)
  obtain ⟨a₂, ha₂⟩ := IsResidueAlgebra.surjective (O := O) (k := k) (R.aug r₂)
  have h12 : algebraMap O k (a₁ + a₂) = R.aug (r₁ + r₂) := by rw [map_add, map_add, ha₁, ha₂]
  rw [cotangentDiff_eq_of_algebraMap_eq O R r₁ a₁ ha₁,
    cotangentDiff_eq_of_algebraMap_eq O R r₂ a₂ ha₂,
    cotangentDiff_eq_of_algebraMap_eq O R (r₁ + r₂) (a₁ + a₂) h12, ← ReducedCotangent.mk_add]
  refine congrArg (ReducedCotangent.mk (O := O) R) (Subtype.ext ?_)
  change r₁ + r₂ - algebraMap O R.carrier (a₁ + a₂) =
    (r₁ - algebraMap O R.carrier a₁) + (r₂ - algebraMap O R.carrier a₂)
  rw [map_add]
  ring
/-- Leibniz derivation law for `cotangentDiff O R`. -/
theorem cotangentDiff_mul (R : CNLAlg O k) (r₁ r₂ : R.carrier) :
    cotangentDiff O R (r₁ * r₂) =
      R.aug r₁ • cotangentDiff O R r₂ + R.aug r₂ • cotangentDiff O R r₁ := by
  obtain ⟨a₁, ha₁⟩ := IsResidueAlgebra.surjective (O := O) (k := k) (R.aug r₁)
  obtain ⟨a₂, ha₂⟩ := IsResidueAlgebra.surjective (O := O) (k := k) (R.aug r₂)
  have h12 : algebraMap O k (a₁ * a₂) = R.aug (r₁ * r₂) := by rw [map_mul, map_mul, ha₁, ha₂]
  rw [cotangentDiff_eq_of_algebraMap_eq O R r₁ a₁ ha₁,
    cotangentDiff_eq_of_algebraMap_eq O R r₂ a₂ ha₂,
    cotangentDiff_eq_of_algebraMap_eq O R (r₁ * r₂) (a₁ * a₂) h12,
    ← ha₁, ← ha₂, ReducedCotangent.algebraMap_smul_mk, ReducedCotangent.algebraMap_smul_mk,
    ← ReducedCotangent.mk_add, ← sub_eq_zero, ← ReducedCotangent.mk_sub,
    ReducedCotangent.mk_eq_zero_iff]
  let m₁ : R.carrier := r₁ - algebraMap O R.carrier a₁
  let m₂ : R.carrier := r₂ - algebraMap O R.carrier a₂
  have hm₁ : m₁ ∈ maximalIdeal R.carrier := by
    rw [← CNLAlg.aug_eq_zero_iff, map_sub, R.aug.commutes, ha₁, sub_self]
  have hm₂ : m₂ ∈ maximalIdeal R.carrier := by
    rw [← CNLAlg.aug_eq_zero_iff, map_sub, R.aug.commutes, ha₂, sub_self]
  change (r₁ * r₂ - algebraMap O R.carrier (a₁ * a₂)) -
      (algebraMap O R.carrier a₁ * m₂ + algebraMap O R.carrier a₂ * m₁) ∈ cotangentSubideal O R
  have hid : (r₁ * r₂ - algebraMap O R.carrier (a₁ * a₂)) -
      (algebraMap O R.carrier a₁ * m₂ + algebraMap O R.carrier a₂ * m₁) = m₁ * m₂ := by
    dsimp only [m₁, m₂]
    rw [map_mul]
    ring
  rw [hid]
  refine Ideal.mem_sup_right ?_
  rw [pow_two]
  exact Ideal.mul_mem_mul hm₁ hm₂

/-- Canonical `k`-linear isomorphism `TangentSpace (proRepFunctor R) ≃ₗ[k]
Module.Dual k (ReducedCotangent O R)` restricting dual-number morphisms to `𝔪_R`. -/
noncomputable def proRepTangentEquiv (R : CNLAlg O k) :
    TangentSpace (proRepFunctor R) ≃ₗ[k] Module.Dual k (ReducedCotangent O R) where
  toFun v :=
    let φ : R.carrier →ₐ[O] k[ε] := v.val.1
    { toFun := ReducedCotangent.lift (O := O) R (fun x ↦ (φ x.1).snd) fun x₁ x₂ hx ↦ by
        have h0 : φ (x₁.1 - x₂.1) = 0 := cotangentSubideal_le_ker_dualNumbers O R v.val hx
        rw [map_sub, sub_eq_zero] at h0
        exact congrArg TrivSqZeroExt.snd h0
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q₁
        obtain ⟨y, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q₂
        rw [← ReducedCotangent.mk_add, ReducedCotangent.lift_mk, ReducedCotangent.lift_mk,
          ReducedCotangent.lift_mk]
        change (φ (x.1 + y.1)).snd = (φ x.1).snd + (φ y.1).snd
        rw [map_add, snd_add]
      map_smul' := fun c q ↦ by
        obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q
        obtain ⟨r, rfl⟩ := R.aug_surjective c
        rw [RingHom.id_apply, ReducedCotangent.aug_smul_mk, ReducedCotangent.lift_mk,
          ReducedCotangent.lift_mk]
        change (φ (r * x.1)).snd = R.aug r * (φ x.1).snd
        have hrf : (φ r).fst = R.aug r :=
          (ArtinLocalAlg.dualNumbers_augmentation_apply (v.val.1 r)).symm.trans
            (proRepFunctor_augmentation_apply v.val r)
        have hxf : (φ x.1).fst = 0 :=
          (ArtinLocalAlg.dualNumbers_augmentation_apply (v.val.1 x.1)).symm.trans
            ((proRepFunctor_augmentation_apply v.val x.1).trans (CNLAlg.aug_eq_zero_iff.mpr x.2))
        rw [map_mul, DualNumber.snd_mul, hrf, hxf, mul_zero, add_zero] }
  invFun ℓ :=
    let ψ : R.carrier →ₐ[O] k[ε] :=
      { toFun := fun r ↦ inl (R.aug r) + inr (ℓ (cotangentDiff O R r))
        map_one' := by
          have h1 : cotangentDiff O R 1 = 0 := by
            rw [← map_one (algebraMap O R.carrier), cotangentDiff_algebraMap]
          rw [map_one, h1, map_zero, inr_zero, add_zero]
          exact inl_one k
        map_mul' := fun r₁ r₂ ↦ TrivSqZeroExt.ext
          (by rw [map_mul, fst_add, fst_inl, fst_inr, add_zero, TrivSqZeroExt.fst_mul,
                fst_add, fst_inl, fst_inr, add_zero, fst_add, fst_inl, fst_inr, add_zero])
          (by
            rw [snd_add, snd_inl, snd_inr, zero_add, cotangentDiff_mul O R r₁ r₂, map_add,
              map_smul, map_smul, smul_eq_mul, smul_eq_mul, DualNumber.snd_mul,
              fst_add, fst_inl, fst_inr, add_zero, fst_add, fst_inl, fst_inr, add_zero,
              snd_add, snd_inl, snd_inr, zero_add, snd_add, snd_inl, snd_inr, zero_add]
            ring)
        map_zero' := by
          have h0 : cotangentDiff O R 0 = 0 := by
            rw [← map_zero (algebraMap O R.carrier), cotangentDiff_algebraMap]
          rw [map_zero, h0, map_zero, inr_zero, add_zero]
          exact inl_zero k
        map_add' := fun r₁ r₂ ↦ TrivSqZeroExt.ext
          (by rw [map_add, fst_add, fst_inl, fst_inr, add_zero, fst_add,
                fst_add, fst_inl, fst_inr, add_zero, fst_add, fst_inl, fst_inr, add_zero])
          (by
            rw [snd_add, snd_inl, snd_inr, zero_add, snd_add, snd_add, snd_inl, snd_inr, zero_add,
              snd_add, snd_inl, snd_inr, zero_add, cotangentDiff_add O R r₁ r₂]
            exact map_add ℓ _ _)
        commutes' := fun a ↦ by
          rw [R.aug.commutes a, cotangentDiff_algebraMap O R a, map_zero, inr_zero, add_zero]
          rfl }
    ⟨⟨ψ, AlgHom.ext fun r ↦
      (ArtinLocalAlg.dualNumbers_augmentation_apply _).trans (add_zero (R.aug r))⟩⟩
  left_inv v := TangentSpace.ext <| Subtype.ext <| AlgHom.ext fun r ↦ by
    let φ : R.carrier →ₐ[O] k[ε] := v.val.1
    obtain ⟨a, ha⟩ := IsResidueAlgebra.surjective (O := O) (k := k) (R.aug r)
    have hdiff := cotangentDiff_eq_of_algebraMap_eq O R r a ha
    have hfst : (φ r).fst = R.aug r :=
      (ArtinLocalAlg.dualNumbers_augmentation_apply (v.val.1 r)).symm.trans
        (proRepFunctor_augmentation_apply v.val r)
    have hsnd_alg : (φ (algebraMap O R.carrier a)).snd = 0 := by
      rw [φ.commutes a]
      rfl
    have hsnd : (φ (r - algebraMap O R.carrier a)).snd = (φ r).snd := by
      rw [map_sub, snd_sub, hsnd_alg, sub_zero]
    change (inl (R.aug r) + inr (ReducedCotangent.lift (O := O) R (fun x ↦ (φ x.1).snd)
      (fun x₁ x₂ hx ↦ by
        have h0 : φ (x₁.1 - x₂.1) = 0 := cotangentSubideal_le_ker_dualNumbers O R v.val hx
        rw [map_sub, sub_eq_zero] at h0
        exact congrArg TrivSqZeroExt.snd h0) (cotangentDiff O R r)) : k[ε]) = φ r
    rw [hdiff, ReducedCotangent.lift_mk, hsnd, ← hfst]
    exact inl_fst_add_inr_snd_eq (φ r)
  right_inv ℓ := LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q
    change (inl (R.aug x.1) + inr (ℓ (cotangentDiff O R x.1)) : k[ε]).snd =
      ℓ (ReducedCotangent.mk (O := O) R x)
    rw [snd_add, snd_inl, snd_inr, zero_add, cotangentDiff_mem_maximalIdeal O R x]
  map_add' u v := LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q
    obtain ⟨z, hz⟩ := (bijective_schlessingerPullbackMap_proRepFunctor R
      (toResidue (dualNumbers O k)) (toResidue (dualNumbers O k))
      (toResidue_surjective (dualNumbers O k))).2 ⟨⟨u.val, v.val⟩,
      ((uniqueProRepFunctorResidue R).uniq _).trans ((uniqueProRepFunctorResidue R).uniq _).symm⟩
    have hadd := TangentSpace.add_val_of_map (proRepFunctor R) (z := z) (x := u) (y := v)
      (congrArg (fun p ↦ p.1.1) hz) (congrArg (fun p ↦ p.1.2) hz)
    have hz1 := DFunLike.congr_fun (congrArg Subtype.val (congrArg (fun p ↦ p.1.1) hz)) x.1
    have hz2 := DFunLike.congr_fun (congrArg Subtype.val (congrArg (fun p ↦ p.1.2) hz)) x.1
    simp only [schlessingerPullbackMap_apply_fst, schlessingerPullbackMap_apply_snd,
      proRepFunctor_map_apply, ArtinLocalAlg.pullbackFst_hom_left_hom_apply,
      ArtinLocalAlg.pullbackSnd_hom_left_hom_apply] at hz1 hz2
    change ((u + v).val.1 x.1 : k[ε]).snd = (u.val.1 x.1 : k[ε]).snd + (v.val.1 x.1 : k[ε]).snd
    rw [hadd, proRepFunctor_map_apply, ArtinLocalAlg.addDualNumbers_hom_left_hom_apply, ← hz1,
      ← hz2]
    simp
  map_smul' c v := LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q
    rw [RingHom.id_apply]
    change ((c • v).val.1 x.1 : k[ε]).snd = c * (v.val.1 x.1 : k[ε]).snd
    rw [TangentSpace.smul_val, proRepFunctor_map_apply,
      ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr]
    simp
/-- Explicit evaluation of `proRepTangentEquiv O R v` on `ReducedCotangent.mk R x`. -/
@[simp, grind =] theorem proRepTangentEquiv_apply_mk (R : CNLAlg O k)
    (v : TangentSpace (proRepFunctor R)) (x : maximalIdeal R.carrier) :
    proRepTangentEquiv O R v (ReducedCotangent.mk (O := O) R x) = (v.val.1 x.1 : k[ε]).snd := rfl
end TangentIso

/-- Under `[IsResidueAlgebra O k]`, `proRepFunctor R` satisfies Schlessinger's `(H3)`. -/
scoped instance instHasSchlessingerH3ProRepFunctor [IsResidueAlgebra O k] (R : CNLAlg O k) :
    HasSchlessingerH3 (proRepFunctor R) where
  finite_tangentSpace :=
    Module.Finite.equiv (M := Module.Dual k (ReducedCotangent O R))
      (proRepTangentEquiv O R).symm
/-- Dimension identity `finrank k (TangentSpace (proRepFunctor R)) =
finrank k (ReducedCotangent O R)`. -/
theorem finrank_tangentSpace_proRepFunctor [IsResidueAlgebra O k] (R : CNLAlg O k) :
    Module.finrank k (TangentSpace (proRepFunctor R)) =
      Module.finrank k (ReducedCotangent O R) :=
  (proRepTangentEquiv O R).finrank_eq.trans Subspace.dual_finrank_eq
end Cotangent
end SchlessingerAndCotangent

/-! ### 4. The Pro-Yoneda Lemma -/

section ProYoneda
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]
/-- Natural transformation `proRepFunctor R ⟶ proRepFunctor S` induced by `ψ : CNLHom S R`. -/
def natTransOfCNLHom {R S : CNLAlg O k} (ψ : CNLHom S R) :
    proRepFunctor R ⟶ proRepFunctor S where
  app _ := TypeCat.ofHom fun φ ↦ ⟨φ.1.comp ψ.hom, by rw [← AlgHom.comp_assoc, φ.2, ψ.aug_comp]⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
/-- Underlying `AlgHom` of `(natTransOfCNLHom ψ).app A φ`. -/
@[scoped simp, grind =] theorem natTransOfCNLHom_app_coe {R S : CNLAlg O k} (ψ : CNLHom S R)
    (A : ArtinLocalAlg O k) (φ : (proRepFunctor R).obj A) :
    ((natTransOfCNLHom ψ).app A φ).1 = φ.1.comp ψ.hom := rfl
/-- Elementwise evaluation of `(natTransOfCNLHom ψ).app A φ` at `s : S.carrier`. -/
@[scoped simp, grind =] theorem natTransOfCNLHom_app_apply {R S : CNLAlg O k} (ψ : CNLHom S R)
    (A : ArtinLocalAlg O k) (φ : (proRepFunctor R).obj A) (s : S.carrier) :
    ((natTransOfCNLHom ψ).app A φ).1 s = φ.1 (ψ.hom s) := rfl
/-- `natTransOfCNLHom` sends `CNLHom.id R` to `𝟙 (proRepFunctor R)`. -/
@[simp, grind =] theorem natTransOfCNLHom_id (R : CNLAlg O k) :
    natTransOfCNLHom (CNLHom.id R) = 𝟙 (proRepFunctor R) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subtype.ext (AlgHom.ext fun _ ↦ rfl))
/-- Contravariant functoriality of `natTransOfCNLHom` under `CNLHom.comp`. -/
@[simp, grind =] theorem natTransOfCNLHom_comp {R S T : CNLAlg O k} (ψ₂ : CNLHom S R)
    (ψ₁ : CNLHom T S) :
    natTransOfCNLHom (ψ₂.comp ψ₁) = natTransOfCNLHom ψ₂ ≫ natTransOfCNLHom ψ₁ :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subtype.ext (AlgHom.ext fun _ ↦ rfl))

/-- Existence of an adic lift in `R.carrier` for `η : proRepFunctor R ⟶ proRepFunctor S` at `s`. -/
theorem exists_adic_lift_of_natTrans {R S : CNLAlg O k}
    (η : proRepFunctor R ⟶ proRepFunctor S) (s : S.carrier) :
    ∃ r : R.carrier, ∀ n : ℕ,
      (Ideal.Quotient.mk (maximalIdeal R.carrier ^ (n + 1)) r :
        R.carrier ⧸ maximalIdeal R.carrier ^ (n + 1)) =
        (η.app (cnlPowQuotArtin R (n + 1) (Nat.succ_pos n))
          (cnlPowQuotPoint R (n + 1) (Nat.succ_pos n))).1 s := by
  let 𝔪 := maximalIdeal R.carrier
  let ψn : ∀ n : ℕ, (proRepFunctor S).obj (cnlPowQuotArtin R (n + 1) (Nat.succ_pos n)) :=
    fun n ↦ η.app (cnlPowQuotArtin R (n + 1) (Nat.succ_pos n))
      (cnlPowQuotPoint R (n + 1) (Nat.succ_pos n))
  choose f hf using fun n : ℕ ↦ Ideal.Quotient.mk_surjective (I := 𝔪 ^ (n + 1)) ((ψn n).1 s)
  have hcompat : ∀ {m n : ℕ}, m ≤ n → f m - f n ∈ 𝔪 ^ (m + 1) := fun {m n} hmn ↦ by
    let q := cnlQuotArtinHom R
      (h₁ := Ideal.pow_le_self (Nat.succ_ne_zero n)) (hp₁ := ⟨n + 1, le_rfl⟩)
      (h₂ := Ideal.pow_le_self (Nat.succ_ne_zero m)) (hp₂ := ⟨m + 1, le_rfl⟩)
      (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))
    have hnat := NatTrans.naturality_apply η q (cnlPowQuotPoint R (n + 1) (Nat.succ_pos n))
    rw [cnlPowQuotPoint, cnlQuotArtinHom_map_cnlQuotPoint] at hnat
    have hval : q.hom.left.hom ((ψn n).1 s) = (ψn m).1 s :=
      DFunLike.congr_fun (congrArg Subtype.val hnat.symm) s
    rw [← hf n, cnlQuotArtinHom_apply_mk, ← hf m] at hval
    exact Ideal.Quotient.eq.mp hval.symm
  obtain ⟨r, hr⟩ := IsPrecomplete.prec (I := 𝔪) inferInstance (f := f) fun {m n} hmn ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right (Nat.le_succ m) (hcompat hmn)
  refine ⟨r, fun n ↦ ?_⟩
  have hr1 : f (n + 1) - r ∈ 𝔪 ^ (n + 1) := by
    have h := hr (n + 1)
    rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
  have hfn : r - f n ∈ 𝔪 ^ (n + 1) := by
    have hid : r - f n = -((f n - f (n + 1)) + (f (n + 1) - r)) := by ring
    rw [hid]
    exact neg_mem (add_mem (hcompat (Nat.le_succ n)) hr1)
  exact (Ideal.Quotient.eq.mpr hfn).trans (hf n)

/-- Inverse Pro-Yoneda construction: `η : proRepFunctor R ⟶ proRepFunctor S` gives `CNLHom S R`. -/
noncomputable def cnlHomOfNatTrans {R S : CNLAlg O k}
    (η : proRepFunctor R ⟶ proRepFunctor S) : CNLHom S R :=
  let liftFn : S.carrier → R.carrier := fun s ↦ (exists_adic_lift_of_natTrans η s).choose
  have hlift : ∀ (s : S.carrier) (n : ℕ),
      (Ideal.Quotient.mk (maximalIdeal R.carrier ^ (n + 1)) (liftFn s) :
        R.carrier ⧸ maximalIdeal R.carrier ^ (n + 1)) =
        (η.app (cnlPowQuotArtin R (n + 1) (Nat.succ_pos n))
          (cnlPowQuotPoint R (n + 1) (Nat.succ_pos n))).1 s :=
    fun s ↦ (exists_adic_lift_of_natTrans η s).choose_spec
  { hom :=
      { toFun := liftFn
        map_one' := R.eq_of_mk_pow_succ_eq fun n ↦ (hlift 1 n).trans (map_one _)
        map_mul' := fun s₁ s₂ ↦ R.eq_of_mk_pow_succ_eq fun n ↦ by
          rw [hlift (s₁ * s₂) n, map_mul, map_mul, hlift s₁ n, hlift s₂ n]
          rfl
        map_zero' := R.eq_of_mk_pow_succ_eq fun n ↦ (hlift 0 n).trans (map_zero _)
        map_add' := fun s₁ s₂ ↦ R.eq_of_mk_pow_succ_eq fun n ↦ by
          rw [hlift (s₁ + s₂) n, map_add, map_add, hlift s₁ n, hlift s₂ n]
          rfl
        commutes' := fun a ↦ R.eq_of_mk_pow_succ_eq fun n ↦
          (hlift (algebraMap O S.carrier a) n).trans ((η.app _ _).1.commutes a) }
    aug_comp := AlgHom.ext fun s ↦ by
      have h0 := congrArg (cnlPowQuotArtin R 1 le_rfl).augmentation (hlift s 0)
      exact (cnlQuotArtin_augmentation_mk R (maximalIdeal R.carrier ^ 1)
        (Ideal.pow_le_self one_ne_zero) ⟨1, le_rfl⟩ (liftFn s)).symm.trans
        (h0.trans (proRepFunctor_augmentation_apply _ s)) }
/-- Defining modulo-`𝔪_R^{n+1}` characterization of `cnlHomOfNatTrans η`. -/
@[scoped simp, grind =] theorem cnlHomOfNatTrans_mk_pow_succ {R S : CNLAlg O k}
    (η : proRepFunctor R ⟶ proRepFunctor S) (s : S.carrier) (n : ℕ) :
    (Ideal.Quotient.mk (maximalIdeal R.carrier ^ (n + 1)) ((cnlHomOfNatTrans η).hom s) :
      R.carrier ⧸ maximalIdeal R.carrier ^ (n + 1)) =
      (η.app (cnlPowQuotArtin R (n + 1) (Nat.succ_pos n))
        (cnlPowQuotPoint R (n + 1) (Nat.succ_pos n))).1 s :=
  (exists_adic_lift_of_natTrans η s).choose_spec n
/-- Left inverse of Pro-Yoneda: `cnlHomOfNatTrans (natTransOfCNLHom ψ) = ψ`. -/
@[simp, grind =] theorem cnlHomOfNatTrans_natTransOfCNLHom {R S : CNLAlg O k} (ψ : CNLHom S R) :
    cnlHomOfNatTrans (natTransOfCNLHom ψ) = ψ :=
  CNLHom.ext <| AlgHom.ext fun s ↦ R.eq_of_mk_pow_succ_eq fun n ↦ by
    rw [cnlHomOfNatTrans_mk_pow_succ, natTransOfCNLHom_app_apply, cnlPowQuotPoint_apply]
/-- Right inverse of Pro-Yoneda: `natTransOfCNLHom (cnlHomOfNatTrans η) = η`. -/
@[simp, grind =] theorem natTransOfCNLHom_cnlHomOfNatTrans {R S : CNLAlg O k}
    (η : proRepFunctor R ⟶ proRepFunctor S) : natTransOfCNLHom (cnlHomOfNatTrans η) = η :=
  NatTrans.ext <| funext fun A ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext <|
    AlgHom.ext fun s ↦ by
      obtain ⟨N, hN1, hpow⟩ := exists_pos_maximalIdeal_pow_eq_bot A
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN1
      obtain ⟨f, hf, _⟩ := existsUnique_factor_cnlPowQuotArtin φ (Nat.succ_pos n) hpow
      have hnat := NatTrans.naturality_apply η f (cnlPowQuotPoint R (n + 1) (Nat.succ_pos n))
      rw [hf] at hnat
      have hval := DFunLike.congr_fun (congrArg Subtype.val hnat.symm) s
      rw [proRepFunctor_map_apply, ← cnlHomOfNatTrans_mk_pow_succ η s n] at hval
      have hfr := DFunLike.congr_fun (congrArg Subtype.val hf) ((cnlHomOfNatTrans η).hom s)
      rw [proRepFunctor_map_apply, cnlPowQuotPoint_apply] at hfr
      exact hfr.symm.trans hval

/-- **Pro-Yoneda Lemma**: bijection `CNLHom S R ≃ (proRepFunctor R ⟶ proRepFunctor S)`. -/
noncomputable def proYonedaEquiv (R S : CNLAlg O k) :
    CNLHom S R ≃ (proRepFunctor R ⟶ proRepFunctor S) :=
  ⟨natTransOfCNLHom, cnlHomOfNatTrans,
    cnlHomOfNatTrans_natTransOfCNLHom, natTransOfCNLHom_cnlHomOfNatTrans⟩
/-- Contravariant functoriality of `cnlHomOfNatTrans` under composition. -/
@[simp, grind =] theorem cnlHomOfNatTrans_comp {R S T : CNLAlg O k}
    (η₁ : proRepFunctor R ⟶ proRepFunctor S) (η₂ : proRepFunctor S ⟶ proRepFunctor T) :
    cnlHomOfNatTrans (η₁ ≫ η₂) = (cnlHomOfNatTrans η₁).comp (cnlHomOfNatTrans η₂) := by
  apply (proYonedaEquiv R T).injective
  change natTransOfCNLHom (cnlHomOfNatTrans (η₁ ≫ η₂)) =
    natTransOfCNLHom ((cnlHomOfNatTrans η₁).comp (cnlHomOfNatTrans η₂))
  rw [natTransOfCNLHom_cnlHomOfNatTrans, natTransOfCNLHom_comp,
    natTransOfCNLHom_cnlHomOfNatTrans, natTransOfCNLHom_cnlHomOfNatTrans]
/-- `cnlHomOfNatTrans` sends `𝟙 (proRepFunctor R)` to `CNLHom.id R`. -/
@[simp, grind =] theorem cnlHomOfNatTrans_id (R : CNLAlg O k) :
    cnlHomOfNatTrans (𝟙 (proRepFunctor R)) = CNLHom.id R := by
  rw [← natTransOfCNLHom_id R, cnlHomOfNatTrans_natTransOfCNLHom]
/-- Natural isomorphism `proRepFunctor R ≅ proRepFunctor S` induced by `e : CNLEquiv S R`. -/
def natIsoOfCNLEquiv {R S : CNLAlg O k} (e : CNLEquiv S R) :
    proRepFunctor R ≅ proRepFunctor S where
  hom := natTransOfCNLHom e.toCNLHom
  inv := natTransOfCNLHom e.symm.toCNLHom
  hom_inv_id := by
    rw [← natTransOfCNLHom_comp]
    have hcomp : e.toCNLHom.comp e.symm.toCNLHom = CNLHom.id R :=
      CNLHom.ext (AlgHom.ext fun r ↦ e.equiv.apply_symm_apply r)
    rw [hcomp, natTransOfCNLHom_id]
  inv_hom_id := by
    rw [← natTransOfCNLHom_comp]
    have hcomp : e.symm.toCNLHom.comp e.toCNLHom = CNLHom.id S :=
      CNLHom.ext (AlgHom.ext fun s ↦ e.equiv.symm_apply_apply s)
    rw [hcomp, natTransOfCNLHom_id]
/-- Inverse Pro-Yoneda on isomorphisms: `proRepFunctor R ≅ proRepFunctor S` gives `CNLEquiv S R`. -/
noncomputable def cnlEquivOfNatIso {R S : CNLAlg O k}
    (e : proRepFunctor R ≅ proRepFunctor S) : CNLEquiv S R :=
  CNLEquiv.ofCNLHomInv (cnlHomOfNatTrans e.hom) (cnlHomOfNatTrans e.inv)
    (by rw [← cnlHomOfNatTrans_comp, e.inv_hom_id, cnlHomOfNatTrans_id])
    (by rw [← cnlHomOfNatTrans_comp, e.hom_inv_id, cnlHomOfNatTrans_id])
/-- **Pro-Yoneda Equivalence on Isomorphisms**:
`CNLEquiv S R ≃ (proRepFunctor R ≅ proRepFunctor S)`. -/
noncomputable def proYonedaIsoEquiv (R S : CNLAlg O k) :
    CNLEquiv S R ≃ (proRepFunctor R ≅ proRepFunctor S) where
  toFun := natIsoOfCNLEquiv
  invFun := cnlEquivOfNatIso
  left_inv e := CNLEquiv.ext <| AlgEquiv.ext fun s ↦
    congrArg (fun f ↦ f.hom s) (cnlHomOfNatTrans_natTransOfCNLHom e.toCNLHom)
  right_inv e := Iso.ext <| NatTrans.ext <| funext fun A ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    congrArg (fun η ↦ η.app A φ) (natTransOfCNLHom_cnlHomOfNatTrans e.hom)
end ProYoneda

/-! ### 5. Concrete Non-Vacuity and Completeness Sharpness Witnesses -/

section Witnesses
/-- Rigid base object `O ∈ Ĉ_O` attached to any complete Noetherian local `(O, k)`. -/
def baseCNLAlg (O k : Type u) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Field k] [Algebra O k]
    [IsResidueAlgebra O k] : CNLAlg O k :=
  ⟨O, Algebra.ofId O k, IsResidueAlgebra.surjective (O := O) (k := k)⟩
/-- Concrete mixed-characteristic DVR witness `ℤ_[p] ∈ Ĉ_{ℤ_[p]}` over `ZMod p`. -/
noncomputable def padicIntCNLAlg (p : ℕ) [Fact p.Prime] : CNLAlg ℤ_[p] (ZMod p) :=
  baseCNLAlg ℤ_[p] (ZMod p)
/-- The reduced relative `O`-cotangent space of `baseCNLAlg O k` is trivial (`Subsingleton`). -/
scoped instance instSubsingletonReducedCotangentBase
    (O k : Type u) [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Field k] [Algebra O k]
    [IsResidueAlgebra O k] : Subsingleton (ReducedCotangent O (baseCNLAlg O k)) :=
  ⟨fun q₁ q₂ ↦ by
    obtain ⟨x₁, rfl⟩ := ReducedCotangent.mk_surjective (O := O) (baseCNLAlg O k) q₁
    obtain ⟨x₂, rfl⟩ := ReducedCotangent.mk_surjective (O := O) (baseCNLAlg O k) q₂
    rw [← sub_eq_zero, ← ReducedCotangent.mk_sub, ReducedCotangent.mk_eq_zero_iff]
    refine Ideal.mem_sup_left ?_
    change (x₁ - x₂).1 ∈ Ideal.map (RingHom.id O) (maximalIdeal O)
    rw [Ideal.map_id]
    exact (x₁ - x₂).2⟩
/-- Rigid base witness: `finrank k (ReducedCotangent O (baseCNLAlg O k)) = 0`. -/
@[scoped simp] theorem finrank_reducedCotangent_baseCNLAlg (O k : Type u) [CommRing O]
    [IsNoetherianRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [Field k] [Algebra O k] [IsResidueAlgebra O k] :
    Module.finrank k (ReducedCotangent O (baseCNLAlg O k)) = 0 :=
  Module.finrank_zero_of_subsingleton

/-- Dual-number object `k[ε] ∈ Ĉ_k` over any field `k`. -/
def dualNumbersCNLAlg (k : Type u) [Field k] : CNLAlg k k :=
  artinToCNLAlg (ArtinLocalAlg.dualNumbers k k)
/-- Extract the `ε`-coefficient on `(dualNumbersCNLAlg k).carrier`. -/
def dualNumbersSnd (k : Type u) [Field k] (x : (dualNumbersCNLAlg k).carrier) : k :=
  (x : k[ε]).snd
/-- Explicit `1`-dimensional `k`-linear equivalence `ReducedCotangent k (dualNumbersCNLAlg k) ≃ₗ[k]
k` extracting the `ε`-coefficient. -/
noncomputable def dualNumbersReducedCotangentEquiv (k : Type u) [Field k] :
    ReducedCotangent k (dualNumbersCNLAlg k) ≃ₗ[k] k where
  toFun := ReducedCotangent.lift (O := k) (dualNumbersCNLAlg k)
    (fun x ↦ dualNumbersSnd k x.1) fun x₁ x₂ hx ↦ by
      have hbot : cotangentSubideal k (dualNumbersCNLAlg k) = ⊥ :=
        eq_bot_iff.mpr (sup_le (by rw [maximalIdeal_eq_bot (R := k), Ideal.map_bot])
          (maximalIdeal_dualNumbers_sq_eq_bot k).le)
      change x₁.1 - x₂.1 ∈ cotangentSubideal k (dualNumbersCNLAlg k) at hx
      rw [hbot, Ideal.mem_bot, sub_eq_zero] at hx
      exact congrArg (dualNumbersSnd k) hx
  map_add' q₁ q₂ := by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := k) (dualNumbersCNLAlg k) q₁
    obtain ⟨y, rfl⟩ := ReducedCotangent.mk_surjective (O := k) (dualNumbersCNLAlg k) q₂
    rw [← ReducedCotangent.mk_add, ReducedCotangent.lift_mk, ReducedCotangent.lift_mk,
      ReducedCotangent.lift_mk]
    rfl
  map_smul' c q := by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := k) (dualNumbersCNLAlg k) q
    let r : (dualNumbersCNLAlg k).carrier := (inl c : k[ε])
    let xv : k[ε] := x.1
    have hc : (dualNumbersCNLAlg k).aug r = c :=
      (ArtinLocalAlg.dualNumbers_augmentation_apply (inl c)).trans (fst_inl k c)
    rw [RingHom.id_apply, ← hc, ReducedCotangent.aug_smul_mk, ReducedCotangent.lift_mk,
      ReducedCotangent.lift_mk]
    change ((inl c : k[ε]) * xv).snd = (dualNumbersCNLAlg k).aug r * xv.snd
    rw [hc, DualNumber.snd_mul, fst_inl, snd_inl, zero_mul, add_zero]
  invFun c := ReducedCotangent.mk (O := k) (dualNumbersCNLAlg k)
    ⟨inr c, ArtinLocalAlg.inr_mem_maximalIdeal_dualNumbers k k c⟩
  left_inv q := by
    obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := k) (dualNumbersCNLAlg k) q
    have hfst0 : (x.1 : k[ε]).fst = 0 :=
      (ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff (Λ := k)).mp x.2
    rw [ReducedCotangent.lift_mk]
    refine congrArg (ReducedCotangent.mk (O := k) (dualNumbersCNLAlg k)) (Subtype.ext ?_)
    exact TrivSqZeroExt.ext ((fst_inr k _).trans hfst0.symm) (snd_inr k _)
  right_inv c := snd_inr k c
/-- Non-trivial tangent witness: `finrank k (ReducedCotangent k (dualNumbersCNLAlg k)) = 1`. -/
@[scoped simp] theorem finrank_reducedCotangent_dualNumbersCNLAlg (k : Type u) [Field k] :
    Module.finrank k (ReducedCotangent k (dualNumbersCNLAlg k)) = 1 :=
  (dualNumbersReducedCotangentEquiv k).finrank_eq.trans (Module.finrank_self k)

/-- The ideal `(X) ⊆ k[X]` over any field `k` is prime. -/
local instance instIsPrimeSpanX (k : Type u) [Field k] :
    (Ideal.span {(Polynomial.X : k[X])}).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
private theorem dvd_of_X_pow_dvd_mul_of_coeff_zero_ne_zero {k : Type u} [Field k] :
    ∀ {N : ℕ} {h f : k[X]}, h.coeff 0 ≠ 0 → Polynomial.X ^ N ∣ h * f → Polynomial.X ^ N ∣ f
  | 0, _, _, _, _ => by simp
  | N + 1, h, f, hh0, ⟨g, hg⟩ => by
    have h0 : (h * f).coeff 0 = 0 := by
      rw [hg, pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
    rw [Polynomial.mul_coeff_zero] at h0
    obtain ⟨f₁, rfl⟩ : Polynomial.X ∣ f :=
      Polynomial.X_dvd_iff.mpr ((mul_eq_zero.mp h0).resolve_left hh0)
    have hmul : Polynomial.X * (h * f₁) = Polynomial.X * (Polynomial.X ^ N * g) := by
      calc
        Polynomial.X * (h * f₁) = h * (Polynomial.X * f₁) := by ring
        _ = Polynomial.X ^ (N + 1) * g := hg
        _ = Polynomial.X * (Polynomial.X ^ N * g) := by rw [pow_succ', mul_assoc]
    rw [pow_succ']
    exact mul_dvd_mul_left Polynomial.X (dvd_of_X_pow_dvd_mul_of_coeff_zero_ne_zero hh0
      ⟨g, mul_left_cancel₀ (Polynomial.X_ne_zero (R := k)) hmul⟩)

/-- **Completeness sharpness**: for any field `k`, `Localization.AtPrime (Ideal.span {X})` is a
Noetherian local `k`-algebra whose maximal ideal is *not* adically complete. -/
theorem not_isAdicComplete_localization_span_X (k : Type u) [Field k] :
    ¬ IsAdicComplete
      (maximalIdeal (Localization.AtPrime (Ideal.span {(Polynomial.X : k[X])})))
      (Localization.AtPrime (Ideal.span {(Polynomial.X : k[X])})) := by
  intro hcomp
  let P : Ideal k[X] := Ideal.span {(Polynomial.X : k[X])}
  let Rloc := Localization.AtPrime P
  let 𝔪 := maximalIdeal Rloc
  have hmax : 𝔪 = Ideal.span {algebraMap k[X] Rloc Polynomial.X} := by
    refine (Localization.AtPrime.map_eq_maximalIdeal (I := P)).symm.trans ?_
    rw [Ideal.map_span, Set.image_singleton]
  let lac : ℕ → k[X] := fun m ↦ ∑ j ∈ Finset.range m, Polynomial.X ^ (2 ^ j)
  let seq : ℕ → Rloc := fun m ↦ algebraMap k[X] Rloc (lac m)
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → seq m ≡ seq n [SMOD (𝔪 ^ m • ⊤ : Submodule Rloc Rloc)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hmax, Ideal.span_singleton_pow]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hdiff : seq m - seq (m + d) =
        -(algebraMap k[X] Rloc (∑ i ∈ Finset.range d, Polynomial.X ^ (2 ^ (m + i)))) := by
      dsimp only [seq, lac]
      rw [Finset.sum_range_add, map_add]
      ring
    rw [hdiff]
    refine neg_mem ?_
    rw [map_sum]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right m i).trans Nat.lt_two_pow_self.le)
    rw [hc, pow_add, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := 𝔪) hcomp.toIsPrecomplete (f := seq) hcauchy
  obtain ⟨⟨p, q⟩, hLpq⟩ := IsLocalization.mk'_surjective P.primeCompl L
  change IsLocalization.mk' Rloc p q = L at hLpq
  have hq0 : q.1.coeff 0 ≠ 0 := fun h0 ↦ q.2 (Ideal.mem_span_singleton.mpr
    (Polynomial.X_dvd_iff.mpr h0))
  let n : ℕ := p.natDegree + q.1.natDegree + 2
  let N : ℕ := 2 ^ (n + 1)
  have hLN := hL N
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hmax, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hLN
  obtain ⟨z, hz⟩ := hLN
  obtain ⟨⟨a, u⟩, hzu⟩ := IsLocalization.mk'_surjective P.primeCompl z
  change IsLocalization.mk' Rloc a u = z at hzu
  have hu0 : u.1.coeff 0 ≠ 0 := fun h0 ↦ u.2 (Ideal.mem_span_singleton.mpr
    (Polynomial.X_dvd_iff.mpr h0))
  have hmk : IsLocalization.mk' Rloc (q.1 * lac N - p) q =
      IsLocalization.mk' Rloc (Polynomial.X ^ N * a) u := by
    have hleft : IsLocalization.mk' Rloc (q.1 * lac N - p) q = seq N - L := by
      rw [← hLpq, show seq N = IsLocalization.mk' Rloc (lac N) (1 : P.primeCompl) from
        (IsLocalization.mk'_one Rloc (lac N)).symm, ← IsLocalization.mk'_sub]
      exact congrArg₂ (IsLocalization.mk' Rloc) (by simp [mul_comm]) (one_mul q).symm
    have hright : IsLocalization.mk' Rloc (Polynomial.X ^ N * a) u =
        (algebraMap k[X] Rloc Polynomial.X) ^ N * z := by
      rw [← hzu, ← map_pow, IsLocalization.mul_mk'_eq_mk'_of_mul]
    rw [hleft, hright, hz]
  obtain ⟨w, hw⟩ := (IsLocalization.mk'_eq_iff_eq.mp hmk |>
    (IsLocalization.eq_iff_exists P.primeCompl Rloc).mp)
  have hw0 : w.1.coeff 0 ≠ 0 := fun h0 ↦ w.2 (Ideal.mem_span_singleton.mpr
    (Polynomial.X_dvd_iff.mpr h0))
  have hwu0 : (w.1 * u.1).coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero]
    exact mul_ne_zero hw0 hu0
  obtain ⟨g, hg⟩ : Polynomial.X ^ N ∣ q.1 * lac N - p :=
    dvd_of_X_pow_dvd_mul_of_coeff_zero_ne_zero hwu0 ⟨w.1 * q.1 * a, by linear_combination hw⟩
  have hcoeff0 : (q.1 * lac N - p).coeff (2 ^ n) = 0 := by
    rw [hg, Polynomial.coeff_X_pow_mul']
    exact ite_eq_right (not_le_of_gt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)))
  have hp_zero : p.coeff (2 ^ n) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((show p.natDegree < n by omega).trans
      Nat.lt_two_pow_self)
  have hsum_split : (q.1 * lac N).coeff (2 ^ n) = q.1.coeff 0 := by
    obtain ⟨rem, hN_eq⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ N from Nat.lt_two_pow_self.le)
    have hlac : lac N = (∑ j ∈ Finset.range n, Polynomial.X ^ (2 ^ j)) +
        Polynomial.X ^ (2 ^ n) + ∑ i ∈ Finset.range rem, Polynomial.X ^ (2 ^ (n + 1 + i)) := by
      dsimp only [lac]
      rw [hN_eq, Finset.sum_range_add, Finset.sum_range_succ]
    rw [hlac, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have hlow : (q.1 * ∑ j ∈ Finset.range n, Polynomial.X ^ (2 ^ j)).coeff (2 ^ n) = 0 := by
      rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj_le : 2 ^ j ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_le : 2 ^ j ≤ 2 ^ n := hj_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Polynomial.coeff_mul_X_pow', ite_eq_left hpow_le]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hn_pos : 1 ≤ n := by omega
      have h2n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ, mul_two]
      have hdeg_lt : q.1.natDegree < 2 ^ (n - 1) :=
        lt_of_le_of_lt (show q.1.natDegree ≤ n - 1 by omega) Nat.lt_two_pow_self
      omega
    have hmid : (q.1 * Polynomial.X ^ (2 ^ n)).coeff (2 ^ n) = q.1.coeff 0 := by
      rw [Polynomial.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self]
    have hhigh :
        (q.1 * ∑ i ∈ Finset.range rem, Polynomial.X ^ (2 ^ (n + 1 + i))).coeff (2 ^ n) = 0 := by
      rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hgt : 2 ^ n < 2 ^ (n + 1 + i) := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [Polynomial.coeff_mul_X_pow', ite_eq_right (not_le_of_gt hgt)]
    rw [hlow, hmid, hhigh, zero_add, add_zero]
  rw [Polynomial.coeff_sub, hsum_split, hp_zero, sub_zero] at hcoeff0
  exact hq0 hcoeff0
end Witnesses

end SchlessingerHull
