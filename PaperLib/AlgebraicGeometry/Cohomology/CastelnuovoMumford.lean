module

public import PaperLib.AlgebraicGeometry.Picard.Ample
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# Castelnuovo–Mumford Regularity and Hyperplane Persistence

Let `X` be a scheme and `L : InvertibleSheaf X` an invertible `𝒪_X`-module with dual `L.dual`.
Extending `InvertibleSheaf.npow` to integer exponents `m : ℤ` yields `InvertibleSheaf.zpow L m`
(`L^{⊗ m}`), satisfying `[L^{⊗ m}] = [L]^m` in `LineBundleClass X` and
`(L.zpow m).obj ⊗ (L.zpow k).obj ≅ (L.zpow (m + k)).obj` for all `m, k : ℤ`.

An `𝒪_X`-module `F` is **Castelnuovo–Mumford `m`-regular with respect to `L`**
(`Scheme.Modules.IsCastelnuovoMumfordRegular L F m`) if for every integer `i > 0`,
`Hⁱ(X, F ⊗ L^{⊗ (m - i)}) = 0`. On `Proj 𝒜` for an `ℕ`-graded commutative ring `𝒜`, an
`𝒪_{Proj 𝒜}`-module `F` is **Castelnuovo–Mumford `m`-regular**
(`AlgebraicGeometry.Proj.IsCastelnuovoMumfordRegular 𝒜 F m`) if `Hⁱ(Proj 𝒜, F ⊗ 𝒪(m - i)) = 0` for
every `i > 0`.

This module develops the structural calculus of Castelnuovo–Mumford regularity, Mumford's upward
persistence theorem along hyperplane / effective-Cartier slice sequences, and the exact regularity
threshold of twisting sheaves on projective space `ℙ^r_R = Proj(Sym_R M)`:

* **Integer tensor powers (`InvertibleSheaf.zpow`)**: evaluation rules on nonnegative and negative
  integers, Picard class compatibility `mk_zpow`, dual comparison `nonempty_zpow_neg_one_iso_dual`,
  and monoidal additivity `nonempty_tensor_zpow_iso`.
* **Structural and short-exact-sequence laws**: invariance under `𝒪_X`-module isomorphisms and
  Picard-equivalent polarization bundles, twist-shift equivalences
  `isCastelnuovoMumfordRegular_tensor_zpow_iff` and
  `Proj.isCastelnuovoMumfordRegular_tensor_twistingSheaf_iff`, equivalence of `Proj`-regularity with
  `𝒪(1)`-regularity when `Proj 𝒜` is covered by degree-`1` standard opens
  (`Proj.isCastelnuovoMumfordRegular_iff_scheme`), finite biproduct characterization
  `isCastelnuovoMumfordRegular_biproduct_iff`, and the three short-exact-sequence permanence and
  section-lifting rules (`IsCastelnuovoMumfordRegular.X₂`, `IsCastelnuovoMumfordRegular.X₃`,
  `subsingleton_cohomology_X₁_of_two_le`, and `isCastelnuovoMumfordRegular_X₁_iff`).
* **Mumford's hyperplane upward-persistence theorem**: for any short exact sequence
  `0 → F ⊗ L^∨ → F → Q → 0` (and concretely for the sequence
  `0 → F ⊗ I → F → F ⊗ i_* 𝒪_{V(I)} → 0` attached to an effective Cartier ideal sheaf `I` of divisor
  class `[L]` and a finite locally free `𝒪_X`-module `F`), `m`-regularity of `F` together with
  `(m + k + 1)`-regularity of `Q` for all `k : ℕ` implies `(m + k)`-regularity of `F` for all
  `k : ℕ`, vanishing of `Hⁱ(X, F ⊗ L^{⊗ n})` for all `i > 0` and `n ≥ m - i`, and surjectivity of
  the global-section restriction `Γ(X, F ⊗ L^{⊗ n}) → Γ(X, Q ⊗ L^{⊗ n})` for all `n ≥ m`.
* **Exact regularity threshold on `ℙ^r_R`**: for a free `R`-module `M` with a basis `b` of
  cardinality `r + 1` (`r ≥ 1`), `𝒪(d)` is `m`-regular whenever `m ≥ -d`, and over any nonzero
  commutative ring `R` (`[Nontrivial R]`), `𝒪(d)` is `m`-regular if and only if `m ≥ -d`, witnessed
  concretely by `𝒪` and `𝒪(2)` on `ℙ²_ℚ`.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.zpow`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_zpow`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_zpow_neg_one_iso_dual`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_tensor_zpow_iso`
* `AlgebraicGeometry.Scheme.Modules.IsCastelnuovoMumfordRegular`,
  `AlgebraicGeometry.Proj.IsCastelnuovoMumfordRegular`
* `AlgebraicGeometry.Scheme.Modules.isCastelnuovoMumfordRegular_iff_of_iso`,
  `AlgebraicGeometry.Scheme.Modules.isCastelnuovoMumfordRegular_iff_of_mk_eq`,
  `AlgebraicGeometry.Scheme.Modules.isCastelnuovoMumfordRegular_tensor_zpow_iff`,
  `AlgebraicGeometry.Scheme.Modules.isCastelnuovoMumfordRegular_biproduct_iff`,
  `AlgebraicGeometry.Proj.isCastelnuovoMumfordRegular_tensor_twistingSheaf_iff`,
  `AlgebraicGeometry.Proj.isCastelnuovoMumfordRegular_iff_scheme`
* `AlgebraicGeometry.Scheme.Modules.shortExact_map_tensorRight`,
  `AlgebraicGeometry.Scheme.Modules.IsCastelnuovoMumfordRegular.X₂`,
  `AlgebraicGeometry.Scheme.Modules.IsCastelnuovoMumfordRegular.X₃`,
  `AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₁_of_two_le`,
  `AlgebraicGeometry.Scheme.Modules.isCastelnuovoMumfordRegular_X₁_iff`,
  `AlgebraicGeometry.Scheme.Modules.isCastelnuovoMumfordRegular_X₁_iff_sections_surjective`
* `AlgebraicGeometry.Scheme.Modules.IsCastelnuovoMumfordRegular.add_one_of_hyperplane`,
  `AlgebraicGeometry.Scheme.Modules.IsCastelnuovoMumfordRegular.add_nat_of_hyperplane`,
  `AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_zpow_of_hyperplane`,
  `AlgebraicGeometry.Scheme.Modules.surjective_sections_zpow_of_hyperplane`,
  `Scheme.IdealSheafData.effectiveCartierTensorComplex`,
  `Scheme.IdealSheafData.shortExact_effectiveCartierTensorComplex`,
  `Scheme.IdealSheafData.isCastelnuovoMumfordRegular_add_nat_of_isEffectiveCartier`,
  `Scheme.IdealSheafData.subsingleton_cohomology_zpow_of_isEffectiveCartier`,
  `Scheme.IdealSheafData.surjective_sections_zpow_of_isEffectiveCartier`
* `Module.Basis.isCastelnuovoMumfordRegular_twistingSheaf_of_neg_le`,
  `Module.Basis.isCastelnuovoMumfordRegular_twistingSheaf_iff`,
  `Module.Basis.isCastelnuovoMumfordRegular_twistingSheaf_zero_iff`,
  `Module.Basis.isCastelnuovoMumfordRegular_twistingSheaf_zero_zero`,
  `Module.Basis.not_isCastelnuovoMumfordRegular_twistingSheaf_zero_neg_one`
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits BraidedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

/-! ### 1. Integer tensor powers of invertible sheaves -/

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

section ZPow

variable {X : Scheme.{u}}

/-- The integer tensor power `L^{⊗ m}` (`m : ℤ`) of an invertible sheaf `L` on `X`, extending
`InvertibleSheaf.npow` on nonnegative integers and setting `L^{⊗ (-(n + 1))} = (L^∨)^{⊗ (n + 1)}`
on negative integers. -/
noncomputable def zpow (L : InvertibleSheaf X) : ℤ → InvertibleSheaf X
  | Int.ofNat n => npow L n
  | Int.negSucc n => npow (dual L) (n + 1)

/-- Definitional unfolding of `InvertibleSheaf.zpow` by case analysis on `m : ℤ`. -/
theorem zpow_def (L : InvertibleSheaf X) (m : ℤ) :
    L.zpow m = Int.casesOn m (fun n ↦ npow L n) (fun n ↦ npow (dual L) (n + 1)) := by
  cases m <;> rfl

/-- On a nonnegative integer `Int.ofNat n`, `L.zpow` agrees with `InvertibleSheaf.npow L n`. -/
@[grind =]
theorem zpow_ofNat (L : InvertibleSheaf X) (n : ℕ) :
    L.zpow (Int.ofNat n) = npow L n := by
  rfl

/-- On a natural number cast `(n : ℤ)`, `L.zpow` agrees with `InvertibleSheaf.npow L n`. -/
@[simp, grind =]
theorem zpow_natCast (L : InvertibleSheaf X) (n : ℕ) :
    L.zpow (n : ℤ) = npow L n := by
  rfl

/-- The zeroth tensor power `L.zpow 0` is the trivial invertible sheaf `trivial X`. -/
@[simp, grind =]
theorem zpow_zero (L : InvertibleSheaf X) :
    L.zpow 0 = trivial X := by
  change npow L 0 = trivial X
  exact npow_zero L

/-- The first tensor power `L.zpow 1` is `tensorProduct (trivial X) L`. -/
@[simp, grind =]
theorem zpow_one (L : InvertibleSheaf X) :
    L.zpow 1 = tensorProduct (trivial X) L := by
  change npow L 1 = tensorProduct (trivial X) L
  rw [npow_succ, npow_zero]

/-- On a negative integer `Int.negSucc n = -(n + 1)`, `L.zpow` is `npow (dual L) (n + 1)`. -/
@[simp, grind =]
theorem zpow_negSucc (L : InvertibleSheaf X) (n : ℕ) :
    L.zpow (Int.negSucc n) = npow (dual L) (n + 1) := by
  rfl

/-- In the Picard group `LineBundleClass X`, the class of `L.zpow m` is `(LineBundleClass.mk L) ^ m`
for every `m : ℤ`. -/
@[simp, grind =]
theorem mk_zpow (L : InvertibleSheaf X) (m : ℤ) :
    LineBundleClass.mk (L.zpow m) = LineBundleClass.mk L ^ m := by
  cases m with
  | ofNat n =>
    change LineBundleClass.mk (npow L n) = LineBundleClass.mk L ^ (n : ℤ)
    rw [mk_npow, _root_.zpow_natCast]
  | negSucc n =>
    change LineBundleClass.mk (npow (dual L) (n + 1)) = LineBundleClass.mk L ^ Int.negSucc n
    rw [mk_npow, ← LineBundleClass.inv_mk, _root_.zpow_negSucc, inv_pow]

/-- `L.zpow 1` has underlying `𝒪_X`-module canonically isomorphic to `L.obj`. -/
theorem nonempty_zpow_one_iso (L : InvertibleSheaf X) :
    Nonempty ((L.zpow 1).obj ≅ L.obj) := by
  rw [← LineBundleClass.mk_eq_mk_iff, mk_zpow, _root_.zpow_one]

/-- `L.zpow (-1)` has underlying `𝒪_X`-module isomorphic to `(InvertibleSheaf.dual L).obj`. -/
theorem nonempty_zpow_neg_one_iso_dual (L : InvertibleSheaf X) :
    Nonempty ((L.zpow (-1)).obj ≅ (dual L).obj) := by
  rw [← LineBundleClass.mk_eq_mk_iff, mk_zpow, zpow_neg_one, LineBundleClass.inv_mk]

/-- Monoidal additivity of integer tensor powers: for all `m, k : ℤ`, the monoidal tensor product
`(L.zpow m).obj ⊗ (L.zpow k).obj` in `X.Modules` is isomorphic to `(L.zpow (m + k)).obj`. -/
theorem nonempty_tensor_zpow_iso (L : InvertibleSheaf X) (m k : ℤ) :
    Nonempty ((L.zpow m).obj ⊗ (L.zpow k).obj ≅ (L.zpow (m + k)).obj) := by
  have hmk : LineBundleClass.mk (tensorProduct (L.zpow m) (L.zpow k)) =
      LineBundleClass.mk (L.zpow (m + k)) := by
    rw [LineBundleClass.mk_tensorProduct, mk_zpow, mk_zpow, mk_zpow, zpow_add]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨(tensorProductObjIso (L.zpow m) (L.zpow k)).symm ≪≫ e⟩

end ZPow

end TauCeti.AlgebraicGeometry.InvertibleSheaf

/-! ### 2. Castelnuovo–Mumford regularity on schemes and `Proj` -/

namespace AlgebraicGeometry.Scheme.Modules

section DefinitionAndStructuralLaws

variable {X : Scheme.{u}}

private lemma isLocallyFree_invertibleObj (L : InvertibleSheaf X) : L.obj.IsLocallyFree :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsLocallyFree

private lemma isFiniteType_invertibleObj (L : InvertibleSheaf X) : L.obj.IsFiniteType :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsFiniteType

private lemma subsingleton_cohomology_congr {M N : X.Modules} (e : M ≅ N) (i : ℕ) :
    Subsingleton (Cohomology M i) ↔ Subsingleton (Cohomology N i) :=
  ((cohomologyFunctor X i).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

/-- An `𝒪_X`-module `F` is **Castelnuovo–Mumford `m`-regular with respect to an invertible sheaf
`L`** (`m : ℤ`) if `Hⁱ(X, F ⊗ L^{⊗ (m - i)}) = 0` for every positive integer `i > 0`. -/
def IsCastelnuovoMumfordRegular (L : InvertibleSheaf X) (F : X.Modules) (m : ℤ) : Prop :=
  ∀ i : ℕ, 0 < i → Subsingleton (Cohomology (F ⊗ (L.zpow (m - i)).obj) i)

/-- Definitional unfolding of `Scheme.Modules.IsCastelnuovoMumfordRegular` as vanishing of
`Hⁱ(X, F ⊗ L^{⊗ (m - i)})` for all `i > 0`. -/
theorem isCastelnuovoMumfordRegular_def (L : InvertibleSheaf X) (F : X.Modules) (m : ℤ) :
    IsCastelnuovoMumfordRegular L F m =
      (∀ i : ℕ, 0 < i → Subsingleton (Cohomology (F ⊗ (L.zpow (m - i)).obj) i)) := by
  rfl

/-- An `𝒪_X`-module `F` is Castelnuovo–Mumford `m`-regular with respect to `L` if and only if
`Hⁱ(X, F ⊗ L^{⊗ (m - i)})` is subsingleton for every `i > 0`. -/
@[simp, grind =]
theorem isCastelnuovoMumfordRegular_iff {L : InvertibleSheaf X} {F : X.Modules} {m : ℤ} :
    IsCastelnuovoMumfordRegular L F m ↔
      ∀ i : ℕ, 0 < i → Subsingleton (Cohomology (F ⊗ (L.zpow (m - i)).obj) i) :=
  Iff.rfl

/-- If `F` is `m`-regular with respect to `L`, then `H¹(X, F ⊗ L^{⊗ (m - 1)}) = 0`. -/
theorem IsCastelnuovoMumfordRegular.subsingleton_cohomology_one {L : InvertibleSheaf X}
    {F : X.Modules} {m : ℤ} (hF : IsCastelnuovoMumfordRegular L F m) :
    Subsingleton (Cohomology (F ⊗ (L.zpow (m - 1)).obj) 1) := by
  simpa using hF 1 Nat.one_pos

/-- Castelnuovo–Mumford `m`-regularity is invariant under isomorphism of `𝒪_X`-modules. -/
theorem isCastelnuovoMumfordRegular_iff_of_iso {L : InvertibleSheaf X} {F G : X.Modules}
    (e : F ≅ G) (m : ℤ) :
    IsCastelnuovoMumfordRegular L F m ↔ IsCastelnuovoMumfordRegular L G m := by
  simp only [isCastelnuovoMumfordRegular_iff]
  exact forall₂_congr fun i _ ↦ subsingleton_cohomology_congr (whiskerRightIso e _) i

/-- Castelnuovo–Mumford `m`-regularity depends on the polarization invertible sheaf `L` only through
its isomorphism class `[L] ∈ Pic(X)`. -/
theorem isCastelnuovoMumfordRegular_iff_of_mk_eq {L₁ L₂ : InvertibleSheaf X}
    (hL : LineBundleClass.mk L₁ = LineBundleClass.mk L₂) (F : X.Modules) (m : ℤ) :
    IsCastelnuovoMumfordRegular L₁ F m ↔ IsCastelnuovoMumfordRegular L₂ F m := by
  simp only [isCastelnuovoMumfordRegular_iff]
  refine forall₂_congr fun i _ ↦ ?_
  have hz : LineBundleClass.mk (L₁.zpow (m - i)) = LineBundleClass.mk (L₂.zpow (m - i)) := by
    rw [InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow, hL]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hz
  exact subsingleton_cohomology_congr (whiskerLeftIso F e) i

/-- **Twist-shift equivalence for Castelnuovo–Mumford regularity.** For all `m, k : ℤ`,
`F ⊗ L^{⊗ k}` is `(m - k)`-regular with respect to `L` if and only if `F` is `m`-regular with
respect to `L`. -/
@[grind =]
theorem isCastelnuovoMumfordRegular_tensor_zpow_iff (L : InvertibleSheaf X) (F : X.Modules)
    (m k : ℤ) :
    IsCastelnuovoMumfordRegular L (F ⊗ (L.zpow k).obj) (m - k) ↔
      IsCastelnuovoMumfordRegular L F m := by
  simp only [isCastelnuovoMumfordRegular_iff]
  refine forall₂_congr fun i _ ↦ ?_
  obtain ⟨ez⟩ := L.nonempty_tensor_zpow_iso k (m - k - i)
  have hadd : k + (m - k - (i : ℤ)) = m - i := by ring
  let e : (F ⊗ (L.zpow k).obj) ⊗ (L.zpow (m - k - i)).obj ≅ F ⊗ (L.zpow (m - i)).obj :=
    α_ F (L.zpow k).obj (L.zpow (m - k - i)).obj ≪≫
      whiskerLeftIso F (ez ≪≫ eqToIso (by rw [hadd]))
  exact subsingleton_cohomology_congr e i

/-- Over a commutative ring `R`, a finite biproduct `⨁_{j : J} F j` on a scheme over `Spec R` is
`m`-regular with respect to `L` if and only if every summand `F j` is `m`-regular with respect to
`L`. -/
theorem isCastelnuovoMumfordRegular_biproduct_iff (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] {J : Type*} [Finite J] (F : J → X.Modules) [HasBiproduct F]
    (L : InvertibleSheaf X) (m : ℤ) :
    IsCastelnuovoMumfordRegular L (⨁ F) m ↔ ∀ j, IsCastelnuovoMumfordRegular L (F j) m := by
  cases nonempty_fintype J
  let _ : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  simp only [isCastelnuovoMumfordRegular_iff]
  have hcomm : (∀ j (i : ℕ), 0 < i → Subsingleton (Cohomology (F j ⊗ (L.zpow (m - i)).obj) i)) ↔
      (∀ (i : ℕ), 0 < i → ∀ j, Subsingleton (Cohomology (F j ⊗ (L.zpow (m - i)).obj) i)) :=
    ⟨fun h i hi j ↦ h j i hi, fun h j i hi ↦ h i hi j⟩
  rw [hcomm]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let E : X.Modules := (L.zpow (m - i)).obj
  let e₁ : (⨁ F) ⊗ E ≅ ⨁ fun k : Fin (Fintype.card J) ↦ F (eJ.symm k) ⊗ E :=
    whiskerRightIso
      (biproduct.whiskerEquiv (f := F) (g := fun k ↦ F (eJ.symm k)) eJ
        (fun j ↦ eqToIso (congrArg F (eJ.symm_apply_apply j)))) E ≪≫
      rightDistributor (fun k ↦ F (eJ.symm k)) E
  let e₂ := cohomologyBiproductLinearEquiv R (fun k ↦ F (eJ.symm k) ⊗ E) i
  refine (subsingleton_cohomology_congr e₁ i).trans <|
    e₂.toEquiv.subsingleton_congr.trans
      ⟨fun h j ↦ ?_, fun h ↦ @Pi.instSubsingleton _ _ fun k ↦ h (eJ.symm k)⟩
  have hk : Subsingleton (Cohomology (F (eJ.symm (eJ j)) ⊗ E) i) := by
    refine ⟨fun x y ↦ ?_⟩
    classical
    have hxy := @Subsingleton.elim _ h (Pi.single (eJ j) x) (Pi.single (eJ j) y)
    simpa using congrFun hxy (eJ j)
  simpa only [Equiv.symm_apply_apply] using hk

end DefinitionAndStructuralLaws

/-! ### 3. Short exact sequence laws for Castelnuovo–Mumford regularity -/

section ShortExactLaws

variable {X : Scheme.{u}}

/-- Tensoring on the right with a finite locally free `𝒪_X`-module preserves short exact sequences
of `𝒪_X`-modules. -/
theorem shortExact_map_tensorRight (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (S.map (tensorRight E)).ShortExact :=
  ShortComplex.shortExact_of_iso
    (ShortComplex.mapNatIso S (BraidedCategory.tensorLeftIsoTensorRight E))
    (shortExact_map_tensorLeft E hS)

private lemma shortExact_map_tensorRight_zpow (L : InvertibleSheaf X) (n : ℤ)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (S.map (tensorRight (L.zpow n).obj)).ShortExact := by
  have _ : (L.zpow n).obj.IsLocallyFree := isLocallyFree_invertibleObj (L.zpow n)
  have _ : (L.zpow n).obj.IsFiniteType := isFiniteType_invertibleObj (L.zpow n)
  exact shortExact_map_tensorRight (L.zpow n).obj hS

private lemma cohomologyMap_zero_surjective_iff_sections {M N : X.Modules} (f : M ⟶ N) :
    Function.Surjective (cohomologyMap f 0) ↔ Function.Surjective ⇑(f.app ⊤) := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h ((cohomologyZeroEquiv N).symm y)
    exact ⟨cohomologyZeroEquiv M x, by
      rw [← cohomologyZeroEquiv_cohomologyMap, hx, AddEquiv.apply_symm_apply]⟩
  · intro h y
    obtain ⟨x, hx⟩ := h (cohomologyZeroEquiv N y)
    refine ⟨(cohomologyZeroEquiv M).symm x, (cohomologyZeroEquiv N).injective ?_⟩
    rw [cohomologyZeroEquiv_cohomologyMap, AddEquiv.apply_symm_apply, hx]

private lemma subsingleton_cohomology_X₁_one_iff_surjective {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₂ : Subsingleton (Cohomology S.X₂ 1)) :
    Subsingleton (Cohomology S.X₁ 1) ↔ Function.Surjective (cohomologyMap S.g 0) := by
  refine ⟨cohomologyMap_surjective hS 0 1 rfl, fun hsurj ↦ ⟨fun a b ↦ ?_⟩⟩
  have hδsurj := cohomologyδ_surjective hS 0 1 rfl h₂
  obtain ⟨u, rfl⟩ := hδsurj a
  obtain ⟨v, rfl⟩ := hδsurj b
  obtain ⟨x, rfl⟩ := hsurj u
  obtain ⟨y, rfl⟩ := hsurj v
  have hex := exact_cohomologyMap_cohomologyδ hS 0 1 rfl
  rw [hex.apply_apply_eq_zero, hex.apply_apply_eq_zero]

/-- **Short exact sequence rule (a).** In a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0` of
`𝒪_X`-modules, if `S.X₁` and `S.X₃` are `m`-regular with respect to `L`, then `S.X₂` is `m`-regular
with respect to `L`. -/
theorem IsCastelnuovoMumfordRegular.X₂ {L : InvertibleSheaf X} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) {m : ℤ}
    (h₁ : IsCastelnuovoMumfordRegular L S.X₁ m) (h₃ : IsCastelnuovoMumfordRegular L S.X₃ m) :
    IsCastelnuovoMumfordRegular L S.X₂ m := fun i hi ↦
  subsingleton_cohomology_X₂ (shortExact_map_tensorRight_zpow L (m - i) hS) i (h₁ i hi) (h₃ i hi)

/-- **Short exact sequence rule (b).** In a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0` of
`𝒪_X`-modules, if `S.X₁` is `(m + 1)`-regular and `S.X₂` is `m`-regular with respect to `L`, then
`S.X₃` is `m`-regular with respect to `L`. -/
theorem IsCastelnuovoMumfordRegular.X₃ {L : InvertibleSheaf X} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) {m : ℤ}
    (h₁ : IsCastelnuovoMumfordRegular L S.X₁ (m + 1))
    (h₂ : IsCastelnuovoMumfordRegular L S.X₂ m) :
    IsCastelnuovoMumfordRegular L S.X₃ m := fun i hi ↦ by
  have hshift : m + 1 - ((i + 1 : ℕ) : ℤ) = m - i := by push_cast; ring
  have h₁' : Subsingleton (Cohomology (S.X₁ ⊗ (L.zpow (m - i)).obj) (i + 1)) := by
    simpa only [hshift] using h₁ (i + 1) (Nat.succ_pos i)
  exact subsingleton_cohomology_X₃ (shortExact_map_tensorRight_zpow L (m - i) hS)
    i (i + 1) rfl (h₂ i hi) h₁'

/-- **Short exact sequence rule (c), higher degrees.** In a short exact sequence
`0 → S.X₁ → S.X₂ → S.X₃ → 0` of `𝒪_X`-modules, if `S.X₂` is `m`-regular and `S.X₃` is
`(m - 1)`-regular with respect to `L`, then `Hⁱ(X, S.X₁ ⊗ L^{⊗ (m - i)}) = 0` for every `i ≥ 2`. -/
theorem subsingleton_cohomology_X₁_of_two_le {L : InvertibleSheaf X} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) {m : ℤ}
    (h₂ : IsCastelnuovoMumfordRegular L S.X₂ m)
    (h₃ : IsCastelnuovoMumfordRegular L S.X₃ (m - 1))
    {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (Cohomology (S.X₁ ⊗ (L.zpow (m - i)).obj) i) := by
  have hi_pos : 0 < i := by omega
  have hi1_pos : 0 < i - 1 := by omega
  have hshift : m - 1 - ((i - 1 : ℕ) : ℤ) = m - i := by omega
  have h₃' : Subsingleton (Cohomology (S.X₃ ⊗ (L.zpow (m - i)).obj) (i - 1)) := by
    simpa only [hshift] using h₃ (i - 1) hi1_pos
  exact subsingleton_cohomology_X₁ (shortExact_map_tensorRight_zpow L (m - i) hS)
    (i - 1) i (by omega) h₃' (h₂ i hi_pos)

/-- **Short exact sequence rule (c), full characterization via `H⁰`.** In a short exact sequence
`0 → S.X₁ → S.X₂ → S.X₃ → 0` of `𝒪_X`-modules where `S.X₂` is `m`-regular and `S.X₃` is
`(m - 1)`-regular with respect to `L`, `S.X₁` is `m`-regular with respect to `L` if and only if the
degree-zero cohomology map `H⁰(X, S.X₂ ⊗ L^{⊗ (m - 1)}) → H⁰(X, S.X₃ ⊗ L^{⊗ (m - 1)})` is
surjective. -/
theorem isCastelnuovoMumfordRegular_X₁_iff {L : InvertibleSheaf X} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) {m : ℤ}
    (h₂ : IsCastelnuovoMumfordRegular L S.X₂ m)
    (h₃ : IsCastelnuovoMumfordRegular L S.X₃ (m - 1)) :
    IsCastelnuovoMumfordRegular L S.X₁ m ↔
      Function.Surjective (cohomologyMap (S.g ▷ (L.zpow (m - 1)).obj) 0) := by
  have hSm1 := shortExact_map_tensorRight_zpow L (m - 1) hS
  have h1_iff : Subsingleton (Cohomology (S.X₁ ⊗ (L.zpow (m - 1)).obj) 1) ↔
      Function.Surjective (cohomologyMap (S.g ▷ (L.zpow (m - 1)).obj) 0) :=
    subsingleton_cohomology_X₁_one_iff_surjective hSm1 h₂.subsingleton_cohomology_one
  refine ⟨fun h₁ ↦ h1_iff.mp h₁.subsingleton_cohomology_one, fun hsurj i hi ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hi2
  · simpa using h1_iff.mpr hsurj
  · exact subsingleton_cohomology_X₁_of_two_le hS h₂ h₃ hi2

/-- Global-section form of `isCastelnuovoMumfordRegular_X₁_iff`: when `S.X₂` is `m`-regular and
`S.X₃` is `(m - 1)`-regular with respect to `L`, `S.X₁` is `m`-regular with respect to `L` if and
only if `(S.g ▷ (L.zpow (m - 1)).obj).app ⊤` is surjective on global sections. -/
theorem isCastelnuovoMumfordRegular_X₁_iff_sections_surjective {L : InvertibleSheaf X}
    {S : ShortComplex X.Modules} (hS : S.ShortExact) {m : ℤ}
    (h₂ : IsCastelnuovoMumfordRegular L S.X₂ m)
    (h₃ : IsCastelnuovoMumfordRegular L S.X₃ (m - 1)) :
    IsCastelnuovoMumfordRegular L S.X₁ m ↔
      Function.Surjective ⇑((S.g ▷ (L.zpow (m - 1)).obj).app ⊤) :=
  (isCastelnuovoMumfordRegular_X₁_iff hS h₂ h₃).trans
    (cohomologyMap_zero_surjective_iff_sections _)

end ShortExactLaws

/-! ### 4. Mumford's hyperplane upward-persistence theorem -/

section HyperplanePersistence

variable {X : Scheme.{u}}

/-- **Single-step hyperplane upward persistence.** Let `0 → S.X₁ → S.X₂ → S.X₃ → 0` be a short exact
sequence of `𝒪_X`-modules with `S.X₁ ≅ F ⊗ L^∨` and `S.X₂ ≅ F`. If `F` is `t`-regular and `S.X₃`
is `(t + 1)`-regular with respect to `L`, then `F` is `(t + 1)`-regular with respect to `L`. -/
theorem IsCastelnuovoMumfordRegular.add_one_of_hyperplane {L : InvertibleSheaf X} {F : X.Modules}
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (e₁ : S.X₁ ≅ F ⊗ (InvertibleSheaf.dual L).obj) (e₂ : S.X₂ ≅ F) {t : ℤ}
    (hF : IsCastelnuovoMumfordRegular L F t)
    (h₃ : IsCastelnuovoMumfordRegular L S.X₃ (t + 1)) :
    IsCastelnuovoMumfordRegular L F (t + 1) := by
  obtain ⟨ed⟩ := L.nonempty_zpow_neg_one_iso_dual
  have hX₁ : IsCastelnuovoMumfordRegular L S.X₁ (t + 1) := by
    rw [isCastelnuovoMumfordRegular_iff_of_iso (e₁ ≪≫ whiskerLeftIso F ed.symm),
      show t + 1 = t - (-1 : ℤ) by ring, isCastelnuovoMumfordRegular_tensor_zpow_iff]
    exact hF
  exact (isCastelnuovoMumfordRegular_iff_of_iso e₂ (t + 1)).mp
    (IsCastelnuovoMumfordRegular.X₂ hS hX₁ h₃)

/-- **Mumford's hyperplane upward-persistence theorem (a).** Let `0 → S.X₁ → S.X₂ → S.X₃ → 0` be a
short exact sequence of `𝒪_X`-modules with `S.X₁ ≅ F ⊗ L^∨` and `S.X₂ ≅ F`. If `F` is `m`-regular
with respect to `L` and `S.X₃` is `(m + k + 1)`-regular with respect to `L` for all `k : ℕ`, then
`F` is `(m + k)`-regular with respect to `L` for all `k : ℕ`. -/
theorem IsCastelnuovoMumfordRegular.add_nat_of_hyperplane {L : InvertibleSheaf X} {F : X.Modules}
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (e₁ : S.X₁ ≅ F ⊗ (InvertibleSheaf.dual L).obj) (e₂ : S.X₂ ≅ F) {m : ℤ}
    (hF : IsCastelnuovoMumfordRegular L F m)
    (h₃ : ∀ k : ℕ, IsCastelnuovoMumfordRegular L S.X₃ (m + k + 1))
    (k : ℕ) :
    IsCastelnuovoMumfordRegular L F (m + k) := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact ih.add_one_of_hyperplane hS e₁ e₂ (h₃ k)

/-- **Mumford's hyperplane upward-persistence theorem (b): vanishing cone.** Under the hypotheses of
`IsCastelnuovoMumfordRegular.add_nat_of_hyperplane`, `Hⁱ(X, F ⊗ L^{⊗ n}) = 0` for every integer
`i > 0` and every `n ≥ m - i`. -/
theorem subsingleton_cohomology_zpow_of_hyperplane {L : InvertibleSheaf X} {F : X.Modules}
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (e₁ : S.X₁ ≅ F ⊗ (InvertibleSheaf.dual L).obj) (e₂ : S.X₂ ≅ F) {m : ℤ}
    (hF : IsCastelnuovoMumfordRegular L F m)
    (h₃ : ∀ k : ℕ, IsCastelnuovoMumfordRegular L S.X₃ (m + k + 1))
    {i : ℕ} (hi : 0 < i) {n : ℤ} (hn : m - i ≤ n) :
    Subsingleton (Cohomology (F ⊗ (L.zpow n).obj) i) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
  have hn_eq : n = m + (k : ℤ) - i := by omega
  rw [hn_eq]
  exact hF.add_nat_of_hyperplane hS e₁ e₂ h₃ k i hi

/-- **Mumford's hyperplane upward-persistence theorem (c): global-section surjectivity.** Under the
hypotheses of `IsCastelnuovoMumfordRegular.add_nat_of_hyperplane`, for every `n ≥ m`, the twisted
global-section map `Γ(X, S.X₂ ⊗ L^{⊗ n}) → Γ(X, S.X₃ ⊗ L^{⊗ n})` is surjective. -/
theorem surjective_sections_zpow_of_hyperplane {L : InvertibleSheaf X} {F : X.Modules}
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (e₁ : S.X₁ ≅ F ⊗ (InvertibleSheaf.dual L).obj) (e₂ : S.X₂ ≅ F) {m : ℤ}
    (hF : IsCastelnuovoMumfordRegular L F m)
    (h₃ : ∀ k : ℕ, IsCastelnuovoMumfordRegular L S.X₃ (m + k + 1))
    {n : ℤ} (hn : m ≤ n) :
    Function.Surjective ⇑((S.g ▷ (L.zpow n).obj).app ⊤) := by
  have hSn := shortExact_map_tensorRight_zpow L n hS
  refine sections_surjective hSn ?_
  obtain ⟨ed⟩ := L.nonempty_zpow_neg_one_iso_dual
  obtain ⟨ez⟩ := L.nonempty_tensor_zpow_iso (-1) n
  have hadd : (-1 : ℤ) + n = n - 1 := by ring
  let eker : S.X₁ ⊗ (L.zpow n).obj ≅ F ⊗ (L.zpow (n - 1)).obj :=
    whiskerRightIso (e₁ ≪≫ whiskerLeftIso F ed.symm) (L.zpow n).obj ≪≫
      α_ F (L.zpow (-1)).obj (L.zpow n).obj ≪≫
      whiskerLeftIso F (ez ≪≫ eqToIso (by rw [hadd]))
  refine (subsingleton_cohomology_congr eker 1).mpr ?_
  exact subsingleton_cohomology_zpow_of_hyperplane hS e₁ e₂ hF h₃ Nat.one_pos (by omega)

end HyperplanePersistence

end AlgebraicGeometry.Scheme.Modules

/-! ### 5. Effective Cartier divisor instantiation of hyperplane persistence -/

namespace AlgebraicGeometry.Scheme.IdealSheafData

section EffectiveCartierPersistence

variable {X : Scheme.{u}}

/-- The short exact sequence `0 → F ⊗ I → F → F ⊗ ι_* 𝒪_{V(I)} → 0` obtained by tensoring the
fundamental closed-subscheme sequence `0 → I → 𝒪_X → ι_* 𝒪_{V(I)} → 0` on the left with `F` and
identifying `F ⊗ 𝒪_X` with `F` via the right unitor `ρ_ F`. -/
noncomputable def effectiveCartierTensorComplex (I : X.IdealSheafData) (F : X.Modules) :
    ShortComplex X.Modules :=
  let S₀ := (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft F)
  ShortComplex.mk (S₀.f ≫ (ρ_ F).hom) ((ρ_ F).inv ≫ S₀.g)
    (by rw [Category.assoc, Iso.hom_inv_id_assoc, S₀.zero])

/-- Definitional unfolding of `effectiveCartierTensorComplex I F`. -/
theorem effectiveCartierTensorComplex_def (I : X.IdealSheafData) (F : X.Modules) :
    effectiveCartierTensorComplex I F =
      let S₀ := (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft F)
      ShortComplex.mk (S₀.f ≫ (ρ_ F).hom) ((ρ_ F).inv ≫ S₀.g)
        (by rw [Category.assoc, Iso.hom_inv_id_assoc, S₀.zero]) := by
  rfl

/-- The first term `X₁` of `effectiveCartierTensorComplex I F` is `F ⊗ I.sheaf`. -/
@[simp, grind =]
theorem effectiveCartierTensorComplex_X₁ (I : X.IdealSheafData) (F : X.Modules) :
    (effectiveCartierTensorComplex I F).X₁ = F ⊗ I.sheaf := by
  rfl

/-- The middle term `X₂` of `effectiveCartierTensorComplex I F` is `F`. -/
@[simp, grind =]
theorem effectiveCartierTensorComplex_X₂ (I : X.IdealSheafData) (F : X.Modules) :
    (effectiveCartierTensorComplex I F).X₂ = F := by
  rfl

/-- The third term `X₃` of `effectiveCartierTensorComplex I F` is `F ⊗ ι_* 𝒪_{V(I)}`. -/
@[simp, grind =]
theorem effectiveCartierTensorComplex_X₃ (I : X.IdealSheafData) (F : X.Modules) :
    (effectiveCartierTensorComplex I F).X₃ =
      F ⊗ (Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf) := by
  rfl

/-- For a finite locally free `𝒪_X`-module `F`, `I.effectiveCartierTensorComplex F` is short
exact. -/
theorem shortExact_effectiveCartierTensorComplex (I : X.IdealSheafData) (F : X.Modules)
    [F.IsLocallyFree] [F.IsFiniteType] :
    (effectiveCartierTensorComplex I F).ShortExact := by
  let S₀ := (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft F)
  have e : S₀ ≅ effectiveCartierTensorComplex I F :=
    ShortComplex.isoMk (Iso.refl _) (ρ_ F) (Iso.refl _)
      (Category.id_comp _).symm
      (by
        change (ρ_ F).hom ≫ (ρ_ F).inv ≫ S₀.g = S₀.g ≫ 𝟙 S₀.X₃
        rw [Iso.hom_inv_id_assoc, Category.comp_id])
  exact ShortComplex.shortExact_of_iso e (I.shortExact_tensor_toPushforwardSubscheme F)

private lemma nonempty_iso_dual_of_mk_eq_inv {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹) :
    Nonempty (I.sheaf ≅ (InvertibleSheaf.dual L).obj) := by
  rw [LineBundleClass.inv_mk] at hL
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hL
  exact ⟨eqToIso hI.toInvertibleSheaf_obj.symm ≪≫ e⟩

/-- Single-step upward regularity persistence for a finite locally free `𝒪_X`-module `F` along an
effective Cartier ideal sheaf `I` of Picard class `[I] = [L]⁻¹` (equivalently `[𝒪_X(D)] = [L]`). -/
theorem isCastelnuovoMumfordRegular_add_one_of_isEffectiveCartier {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    {F : X.Modules} [F.IsLocallyFree] [F.IsFiniteType] {t : ℤ}
    (hF : Scheme.Modules.IsCastelnuovoMumfordRegular L F t)
    (hQ : Scheme.Modules.IsCastelnuovoMumfordRegular L
      (F ⊗ (Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf)) (t + 1)) :
    Scheme.Modules.IsCastelnuovoMumfordRegular L F (t + 1) := by
  obtain ⟨eI⟩ := nonempty_iso_dual_of_mk_eq_inv hI hL
  exact hF.add_one_of_hyperplane (I.shortExact_effectiveCartierTensorComplex F)
    (whiskerLeftIso F eI) (Iso.refl F) hQ

/-- **Effective Cartier upward persistence (a).** Let `I` be an effective Cartier ideal sheaf on `X`
of class `[I] = [L]⁻¹` (so that its divisor line bundle `𝒪_X(D) = I^∨` has class `[L]`), and let `F`
be a finite locally free `𝒪_X`-module. If `F` is `m`-regular with respect to `L` and the restricted
module `F ⊗ ι_* 𝒪_{V(I)}` is `(m + k + 1)`-regular with respect to `L` for all `k : ℕ`, then `F` is
`(m + k)`-regular with respect to `L` for all `k : ℕ`. -/
theorem isCastelnuovoMumfordRegular_add_nat_of_isEffectiveCartier {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    {F : X.Modules} [F.IsLocallyFree] [F.IsFiniteType] {m : ℤ}
    (hF : Scheme.Modules.IsCastelnuovoMumfordRegular L F m)
    (hQ : ∀ k : ℕ, Scheme.Modules.IsCastelnuovoMumfordRegular L
      (F ⊗ (Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf)) (m + k + 1))
    (k : ℕ) :
    Scheme.Modules.IsCastelnuovoMumfordRegular L F (m + k) := by
  obtain ⟨eI⟩ := nonempty_iso_dual_of_mk_eq_inv hI hL
  exact hF.add_nat_of_hyperplane (I.shortExact_effectiveCartierTensorComplex F)
    (whiskerLeftIso F eI) (Iso.refl F) hQ k

/-- **Effective Cartier upward persistence (b): vanishing cone.** Under the hypotheses of
`isCastelnuovoMumfordRegular_add_nat_of_isEffectiveCartier`, `Hⁱ(X, F ⊗ L^{⊗ n}) = 0` for all
`i > 0` and `n ≥ m - i`. -/
theorem subsingleton_cohomology_zpow_of_isEffectiveCartier {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    {F : X.Modules} [F.IsLocallyFree] [F.IsFiniteType] {m : ℤ}
    (hF : Scheme.Modules.IsCastelnuovoMumfordRegular L F m)
    (hQ : ∀ k : ℕ, Scheme.Modules.IsCastelnuovoMumfordRegular L
      (F ⊗ (Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf)) (m + k + 1))
    {i : ℕ} (hi : 0 < i) {n : ℤ} (hn : m - i ≤ n) :
    Subsingleton (Cohomology (F ⊗ (L.zpow n).obj) i) := by
  obtain ⟨eI⟩ := nonempty_iso_dual_of_mk_eq_inv hI hL
  exact Scheme.Modules.subsingleton_cohomology_zpow_of_hyperplane
    (I.shortExact_effectiveCartierTensorComplex F) (whiskerLeftIso F eI) (Iso.refl F) hF hQ hi hn

/-- **Effective Cartier upward persistence (c): global-section surjectivity.** Under the hypotheses
of `isCastelnuovoMumfordRegular_add_nat_of_isEffectiveCartier`, for every `n ≥ m`, global sections
of `F ⊗ L^{⊗ n}` restrict surjectively onto global sections of
`(F ⊗ ι_* 𝒪_{V(I)}) ⊗ L^{⊗ n}`. -/
theorem surjective_sections_zpow_of_isEffectiveCartier {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    {F : X.Modules} [F.IsLocallyFree] [F.IsFiniteType] {m : ℤ}
    (hF : Scheme.Modules.IsCastelnuovoMumfordRegular L F m)
    (hQ : ∀ k : ℕ, Scheme.Modules.IsCastelnuovoMumfordRegular L
      (F ⊗ (Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf)) (m + k + 1))
    {n : ℤ} (hn : m ≤ n) :
    Function.Surjective ⇑(((I.effectiveCartierTensorComplex F).g ▷ (L.zpow n).obj).app ⊤) := by
  obtain ⟨eI⟩ := nonempty_iso_dual_of_mk_eq_inv hI hL
  exact Scheme.Modules.surjective_sections_zpow_of_hyperplane
    (I.shortExact_effectiveCartierTensorComplex F) (whiskerLeftIso F eI) (Iso.refl F) hF hQ hn

/-- Dual-parameterized form of `isCastelnuovoMumfordRegular_add_nat_of_isEffectiveCartier`: when
`[I] = [K]` for an invertible ideal sheaf `I`, upward persistence holds with respect to the divisor
line bundle `K^∨`. -/
theorem isCastelnuovoMumfordRegular_dual_add_nat_of_isEffectiveCartier {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) {K : InvertibleSheaf X}
    (hK : LineBundleClass.mk hI.toInvertibleSheaf = LineBundleClass.mk K)
    {F : X.Modules} [F.IsLocallyFree] [F.IsFiniteType] {m : ℤ}
    (hF : Scheme.Modules.IsCastelnuovoMumfordRegular (InvertibleSheaf.dual K) F m)
    (hQ : ∀ k : ℕ, Scheme.Modules.IsCastelnuovoMumfordRegular (InvertibleSheaf.dual K)
      (F ⊗ (Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf)) (m + k + 1))
    (k : ℕ) :
    Scheme.Modules.IsCastelnuovoMumfordRegular (InvertibleSheaf.dual K) F (m + k) :=
  isCastelnuovoMumfordRegular_add_nat_of_isEffectiveCartier hI
    (by rw [← LineBundleClass.inv_mk, inv_inv, hK]) hF hQ k

end EffectiveCartierPersistence

end AlgebraicGeometry.Scheme.IdealSheafData

/-! ### 6. Regularity on `Proj 𝒜` and exact threshold on projective space `ℙ^r_R` -/

namespace AlgebraicGeometry.Proj

section ProjRegularity

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- An `𝒪_{Proj 𝒜}`-module `F` is **Castelnuovo–Mumford `m`-regular on `Proj 𝒜`** (`m : ℤ`) if
`Hⁱ(Proj 𝒜, F ⊗ 𝒪(m - i)) = 0` for every integer `i > 0`. -/
def IsCastelnuovoMumfordRegular (F : (Proj 𝒜).Modules) (m : ℤ) : Prop :=
  ∀ i : ℕ, 0 < i → Subsingleton (Cohomology (F ⊗ twistingSheaf 𝒜 (m - i)) i)

/-- Definitional unfolding of `Proj.IsCastelnuovoMumfordRegular` as vanishing of
`Hⁱ(Proj 𝒜, F ⊗ 𝒪(m - i))` for all `i > 0`. -/
theorem isCastelnuovoMumfordRegular_def (F : (Proj 𝒜).Modules) (m : ℤ) :
    IsCastelnuovoMumfordRegular 𝒜 F m =
      (∀ i : ℕ, 0 < i → Subsingleton (Cohomology (F ⊗ twistingSheaf 𝒜 (m - i)) i)) := by
  rfl

/-- An `𝒪_{Proj 𝒜}`-module `F` is Castelnuovo–Mumford `m`-regular on `Proj 𝒜` if and only if
`Hⁱ(Proj 𝒜, F ⊗ 𝒪(m - i))` is subsingleton for every `i > 0`. -/
@[simp, grind =]
theorem isCastelnuovoMumfordRegular_iff {F : (Proj 𝒜).Modules} {m : ℤ} :
    IsCastelnuovoMumfordRegular 𝒜 F m ↔
      ∀ i : ℕ, 0 < i → Subsingleton (Cohomology (F ⊗ twistingSheaf 𝒜 (m - i)) i) :=
  Iff.rfl

/-- If `F` is `m`-regular on `Proj 𝒜`, then `H¹(Proj 𝒜, F ⊗ 𝒪(m - 1)) = 0`. -/
theorem IsCastelnuovoMumfordRegular.subsingleton_cohomology_one {F : (Proj 𝒜).Modules} {m : ℤ}
    (hF : IsCastelnuovoMumfordRegular 𝒜 F m) :
    Subsingleton (Cohomology (F ⊗ twistingSheaf 𝒜 (m - 1)) 1) := by
  simpa using hF 1 Nat.one_pos

/-- Castelnuovo–Mumford `m`-regularity on `Proj 𝒜` is invariant under isomorphism of
`𝒪_{Proj 𝒜}`-modules. -/
theorem isCastelnuovoMumfordRegular_iff_of_iso {F G : (Proj 𝒜).Modules} (e : F ≅ G) (m : ℤ) :
    IsCastelnuovoMumfordRegular 𝒜 F m ↔ IsCastelnuovoMumfordRegular 𝒜 G m := by
  simp only [isCastelnuovoMumfordRegular_iff]
  exact forall₂_congr fun i _ ↦
    ((cohomologyFunctor (Proj 𝒜) i).mapIso
      (whiskerRightIso e _)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

variable {𝒜}

/-- Monoidal isomorphism `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)` in `(Proj 𝒜).Modules` when `Proj 𝒜` is covered
by standard opens of homogeneous elements of degree `1`. -/
noncomputable def twistingSheafMonoidalIso {ι : Type u} (f : ι → A) (hf : ∀ α, f α ∈ 𝒜 1)
    (hcover : ⨆ α, basicOpen 𝒜 (f α) = ⊤) (m n : ℤ) :
    twistingSheaf 𝒜 m ⊗ twistingSheaf 𝒜 n ≅ twistingSheaf 𝒜 (m + n) :=
  let L₁ : InvertibleSheaf (Proj 𝒜) :=
    ⟨twistingSheaf 𝒜 m, isInvertible_twistingSheaf_of_iSup_eq_top f hf hcover m⟩
  let L₂ : InvertibleSheaf (Proj 𝒜) :=
    ⟨twistingSheaf 𝒜 n, isInvertible_twistingSheaf_of_iSup_eq_top f hf hcover n⟩
  (InvertibleSheaf.tensorProductObjIso L₁ L₂).symm ≪≫
    Scheme.Modules.isoOfSheafIso (Proj 𝒜)
      (eqToIso (InvertibleSheaf.tensorProduct_obj L₁ L₂) ≪≫
        twistingSheaf.tensorProductIso f hf hcover m n)

/-- **Comparison between `Proj`-regularity and scheme regularity with respect to `𝒪(1)`.** When
`Proj 𝒜` is covered by standard opens `D₊(f α)` of homogeneous elements `f α ∈ 𝒜 1` of degree `1`,
Castelnuovo–Mumford `m`-regularity on `Proj 𝒜` coincides with `m`-regularity with respect to the
invertible sheaf `𝒪(1)`. -/
theorem isCastelnuovoMumfordRegular_iff_scheme {ι : Type u} (f : ι → A) (hf : ∀ α, f α ∈ 𝒜 1)
    (hcover : ⨆ α, basicOpen 𝒜 (f α) = ⊤) (F : (Proj 𝒜).Modules) (m : ℤ) :
    IsCastelnuovoMumfordRegular 𝒜 F m ↔
      Scheme.Modules.IsCastelnuovoMumfordRegular
        ⟨twistingSheaf 𝒜 1, isInvertible_twistingSheaf_of_iSup_eq_top f hf hcover 1⟩ F m := by
  let L₁ : InvertibleSheaf (Proj 𝒜) :=
    ⟨twistingSheaf 𝒜 1, isInvertible_twistingSheaf_of_iSup_eq_top f hf hcover 1⟩
  simp only [isCastelnuovoMumfordRegular_iff, Scheme.Modules.isCastelnuovoMumfordRegular_iff]
  refine forall₂_congr fun i _ ↦ ?_
  have hmk : LineBundleClass.mk ⟨twistingSheaf 𝒜 (m - i),
      isInvertible_twistingSheaf_of_iSup_eq_top f hf hcover (m - i)⟩ =
      LineBundleClass.mk (L₁.zpow (m - i)) := by
    rw [InvertibleSheaf.mk_zpow]
    exact lineBundleClass_twistingSheaf_eq_zpow f hf hcover (m - i)
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ((cohomologyFunctor (Proj 𝒜) i).mapIso
    (whiskerLeftIso F e)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

/-- **Twist-shift law on `Proj 𝒜`.** When `Proj 𝒜` is covered by degree-`1` standard opens
`D₊(f α)` (`f α ∈ 𝒜 1`), `F ⊗ 𝒪(k)` is `(m - k)`-regular on `Proj 𝒜` if and only if `F` is
`m`-regular on `Proj 𝒜`. -/
theorem isCastelnuovoMumfordRegular_tensor_twistingSheaf_iff {ι : Type u} (f : ι → A)
    (hf : ∀ α, f α ∈ 𝒜 1) (hcover : ⨆ α, basicOpen 𝒜 (f α) = ⊤)
    (F : (Proj 𝒜).Modules) (m k : ℤ) :
    IsCastelnuovoMumfordRegular 𝒜 (F ⊗ twistingSheaf 𝒜 k) (m - k) ↔
      IsCastelnuovoMumfordRegular 𝒜 F m := by
  let L₁ : InvertibleSheaf (Proj 𝒜) :=
    ⟨twistingSheaf 𝒜 1, isInvertible_twistingSheaf_of_iSup_eq_top f hf hcover 1⟩
  have hmk : LineBundleClass.mk ⟨twistingSheaf 𝒜 k,
      isInvertible_twistingSheaf_of_iSup_eq_top f hf hcover k⟩ =
      LineBundleClass.mk (L₁.zpow k) := by
    rw [InvertibleSheaf.mk_zpow]
    exact lineBundleClass_twistingSheaf_eq_zpow f hf hcover k
  obtain ⟨ek⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  rw [isCastelnuovoMumfordRegular_iff_scheme f hf hcover,
    isCastelnuovoMumfordRegular_iff_scheme f hf hcover,
    Scheme.Modules.isCastelnuovoMumfordRegular_iff_of_iso (whiskerLeftIso F ek),
    Scheme.Modules.isCastelnuovoMumfordRegular_tensor_zpow_iff]

end ProjRegularity

end AlgebraicGeometry.Proj

namespace Module.Basis

open TauCeti.SymmetricAlgebra

section ProjectiveSpaceThreshold

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
  {κ : Type*} [Fintype κ]

local notation "𝒜" => homogeneousSubmodule R M

private lemma nonempty_negativeExponents_of_le [Nonempty κ] {n : ℤ}
    (hn : n ≤ -(Fintype.card κ : ℤ)) :
    Nonempty (negativeExponents κ n) := by
  classical
  let i₀ : κ := Classical.arbitrary κ
  let e : κ → ℤ := fun i ↦ if i = i₀ then n + (Fintype.card κ : ℤ) - 1 else -1
  refine ⟨⟨e, ?_⟩⟩
  rw [mem_negativeExponents]
  refine ⟨?_, fun i ↦ ?_⟩
  · have hsum : ∑ i : κ, e i = e i₀ + ∑ i ∈ Finset.univ.erase i₀, e i :=
      (Finset.add_sum_erase Finset.univ e (Finset.mem_univ i₀)).symm
    have herase : ∑ i ∈ Finset.univ.erase i₀, e i =
        ∑ _i ∈ Finset.univ.erase i₀, (-1 : ℤ) :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.ne_of_mem_erase hi)
    rw [hsum, herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ]
    have hpos : 1 ≤ Fintype.card κ := Fintype.card_pos
    simp only [e, ite_true, nsmul_eq_mul]
    omega
  · dsimp only [e]
    split_ifs <;> omega

/-- **Regularity of twisting sheaves on `ℙ^r_R` above the threshold.** Let `M` be a free `R`-module
with a finite basis `b` indexed by `κ` of cardinality `r + 1`, and write `ℙ^r_R = Proj (Sym_R M)`.
Over an arbitrary commutative ring `R`, if `-d ≤ m`, then `𝒪(d)` is Castelnuovo–Mumford `m`-regular
on `ℙ^r_R`. -/
theorem isCastelnuovoMumfordRegular_twistingSheaf_of_neg_le (b : Module.Basis κ R M) {r : ℕ}
    (hκ : Fintype.card κ = r + 1) {d m : ℤ} (hm : -d ≤ m) :
    Proj.IsCastelnuovoMumfordRegular 𝒜 (Proj.twistingSheaf 𝒜 d) m := by
  intro i hi
  have hcover := iSup_basicOpen_ι_eq_top R M id (by simp)
  let e := Proj.twistingSheafMonoidalIso (_root_.SymmetricAlgebra.ι R M)
    (ι_mem_homogeneousSubmodule R M) hcover d (m - i)
  refine (((cohomologyFunctor (Proj 𝒜) i).mapIso
    e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr).mpr ?_
  have _ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  rcases lt_or_ge i (Fintype.card κ) with hilt | hige
  · refine b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt ?_ hi
    omega
  · exact b.subsingleton_cohomology_proj_of_card_le _ i hige

/-- **Sharp Castelnuovo–Mumford regularity threshold of `𝒪(d)` on `ℙ^r_R`.** Over any nonzero
commutative ring `R`, if `M` has a finite basis `b` indexed by `κ` of cardinality `r + 1` with
`r ≥ 1`, then `𝒪(d)` is Castelnuovo–Mumford `m`-regular on `Proj (Sym_R M)` if and only if
`-d ≤ m`. -/
theorem isCastelnuovoMumfordRegular_twistingSheaf_iff [Nontrivial R] (b : Module.Basis κ R M)
    {r : ℕ} (hr : 1 ≤ r) (hκ : Fintype.card κ = r + 1) (d m : ℤ) :
    Proj.IsCastelnuovoMumfordRegular 𝒜 (Proj.twistingSheaf 𝒜 d) m ↔ -d ≤ m := by
  refine ⟨fun hreg ↦ ?_, b.isCastelnuovoMumfordRegular_twistingSheaf_of_neg_le hκ⟩
  by_contra hlt
  have hcover := iSup_basicOpen_ι_eq_top R M id (by simp)
  let e := Proj.twistingSheafMonoidalIso (_root_.SymmetricAlgebra.ι R M)
    (ι_mem_homogeneousSubmodule R M) hcover d (m - r)
  have hsub : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (d + (m - r))) r) :=
    (((cohomologyFunctor (Proj 𝒜) r).mapIso
      e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr).mp (hreg r hr)
  obtain ⟨r₀, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hcard : Fintype.card κ = r₀ + 2 := by omega
  obtain ⟨φ⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf (d + (m - ↑(r₀ + 1))) hcard
  have _ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨e₀⟩ := nonempty_negativeExponents_of_le (κ := κ) (n := d + (m - ↑(r₀ + 1))) (by omega)
  classical
  have hsub_fin : Subsingleton (negativeExponents κ (d + (m - ↑(r₀ + 1))) →₀ R) :=
    φ.symm.toEquiv.subsingleton_congr.mpr hsub
  have h10 : (1 : R) = 0 := by
    have heq := @Subsingleton.elim _ hsub_fin (Finsupp.single e₀ 1) 0
    simpa using congrArg (fun f : negativeExponents κ _ →₀ R ↦ f e₀) heq
  exact one_ne_zero h10

/-- On `ℙ^r_R` (`r ≥ 1`) over a nonzero commutative ring `R`, the structure sheaf `𝒪(0)` is
`m`-regular if and only if `0 ≤ m`. -/
theorem isCastelnuovoMumfordRegular_twistingSheaf_zero_iff [Nontrivial R] (b : Module.Basis κ R M)
    {r : ℕ} (hr : 1 ≤ r) (hκ : Fintype.card κ = r + 1) (m : ℤ) :
    Proj.IsCastelnuovoMumfordRegular 𝒜 (Proj.twistingSheaf 𝒜 0) m ↔ 0 ≤ m := by
  simpa using b.isCastelnuovoMumfordRegular_twistingSheaf_iff hr hκ 0 m

/-- Over any commutative ring `R`, `𝒪(0)` on `ℙ^r_R` is `0`-regular. -/
theorem isCastelnuovoMumfordRegular_twistingSheaf_zero_zero (b : Module.Basis κ R M) {r : ℕ}
    (hκ : Fintype.card κ = r + 1) :
    Proj.IsCastelnuovoMumfordRegular 𝒜 (Proj.twistingSheaf 𝒜 0) 0 :=
  b.isCastelnuovoMumfordRegular_twistingSheaf_of_neg_le hκ (by simp)

/-- Over any nonzero commutative ring `R` and `r ≥ 1`, `𝒪(0)` on `ℙ^r_R` is not `(-1)`-regular. -/
theorem not_isCastelnuovoMumfordRegular_twistingSheaf_zero_neg_one [Nontrivial R]
    (b : Module.Basis κ R M) {r : ℕ} (hr : 1 ≤ r) (hκ : Fintype.card κ = r + 1) :
    ¬ Proj.IsCastelnuovoMumfordRegular 𝒜 (Proj.twistingSheaf 𝒜 0) (-1) := by
  rw [b.isCastelnuovoMumfordRegular_twistingSheaf_zero_iff hr hκ]
  omega

end ProjectiveSpaceThreshold

end Module.Basis

/-! ### 7. Concrete witnesses on `ℙ²_ℚ` -/

namespace AlgebraicGeometry.Proj

section ProjectivePlaneWitnesses

local notation "𝒜₂" => TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 3 → ℚ)

/-- On `ℙ²_ℚ = Proj (Sym_ℚ (ℚ³))`, `𝒪(0)` is Castelnuovo–Mumford `0`-regular. -/
theorem isCastelnuovoMumfordRegular_projectivePlane_rat_zero :
    IsCastelnuovoMumfordRegular 𝒜₂ (twistingSheaf 𝒜₂ 0) 0 :=
  (Pi.basisFun ℚ (Fin 3)).isCastelnuovoMumfordRegular_twistingSheaf_zero_zero
    (r := 2) (by decide)

/-- On `ℙ²_ℚ = Proj (Sym_ℚ (ℚ³))`, `𝒪(0)` is not Castelnuovo–Mumford `(-1)`-regular. -/
theorem not_isCastelnuovoMumfordRegular_projectivePlane_rat_zero_neg_one :
    ¬ IsCastelnuovoMumfordRegular 𝒜₂ (twistingSheaf 𝒜₂ 0) (-1) :=
  (Pi.basisFun ℚ (Fin 3)).not_isCastelnuovoMumfordRegular_twistingSheaf_zero_neg_one
    (r := 2) (by decide) (by decide)

/-- On `ℙ²_ℚ = Proj (Sym_ℚ (ℚ³))`, `𝒪(2)` is Castelnuovo–Mumford `(-2)`-regular. -/
theorem isCastelnuovoMumfordRegular_projectivePlane_rat_two_neg_two :
    IsCastelnuovoMumfordRegular 𝒜₂ (twistingSheaf 𝒜₂ 2) (-2) :=
  ((Pi.basisFun ℚ (Fin 3)).isCastelnuovoMumfordRegular_twistingSheaf_iff
    (r := 2) (by decide) (by decide) 2 (-2)).mpr (by omega)

/-- On `ℙ²_ℚ = Proj (Sym_ℚ (ℚ³))`, `𝒪(2)` is not Castelnuovo–Mumford `(-3)`-regular. -/
theorem not_isCastelnuovoMumfordRegular_projectivePlane_rat_two_neg_three :
    ¬ IsCastelnuovoMumfordRegular 𝒜₂ (twistingSheaf 𝒜₂ 2) (-3) := by
  rw [(Pi.basisFun ℚ (Fin 3)).isCastelnuovoMumfordRegular_twistingSheaf_iff
    (r := 2) (by decide) (by decide)]
  omega

/-- Non-vacuity witness on `ℙ²_ℚ` (`[Nontrivial ℚ]`): existence of a `0`-regular module with respect
to `𝒪(1)` and of a non-`0`-regular module with respect to `𝒪(1)`. -/
theorem exists_and_exists_not_isCastelnuovoMumfordRegular_projectivePlane_rat :
    (∃ F : (Proj 𝒜₂).Modules, IsCastelnuovoMumfordRegular 𝒜₂ F 0) ∧
    (∃ F : (Proj 𝒜₂).Modules, ¬ IsCastelnuovoMumfordRegular 𝒜₂ F 0) :=
  ⟨⟨twistingSheaf 𝒜₂ 0, isCastelnuovoMumfordRegular_projectivePlane_rat_zero⟩,
    ⟨twistingSheaf 𝒜₂ (-1), by
      rw [(Pi.basisFun ℚ (Fin 3)).isCastelnuovoMumfordRegular_twistingSheaf_iff
        (r := 2) (by decide) (by decide)]
      omega⟩⟩

end ProjectivePlaneWitnesses

end AlgebraicGeometry.Proj
