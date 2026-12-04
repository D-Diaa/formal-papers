module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Category.GradedModuleCat.Ideal

/-!
# Degree Truncations of Graded Modules and Graded Algebras

Let `A` be a `k`-algebra equipped with a nonnegative `ℤ`-grading `𝒜 : ℤ → Submodule k A`
(`∀ i < 0, 𝒜 i = ⊥`). For any graded `A`-module `M : TauCeti.GradedModuleCat 𝒜` and cutoff degree
`e : ℤ`, the degree truncation `M_{\ge e} = \bigoplus_{i \ge e} M_i` is an `A`-submodule of `M`
because negative-degree scalars vanish, so scalar multiplication cannot lower internal degrees below
`e`. Equipping `M_{\ge e}` with the induced homogeneous submodule grading makes `M ↦ M_{\ge e}`
functorial on `TauCeti.GradedModuleCat 𝒜` with a natural degree-`0` monomorphism `M_{\ge e} ⟶ M`.

This file develops the submodule, ideal, and categorical API for degree truncations, proves their
homogeneous piece characterizations, support-above-`e` identities, antitonicity, grading-shift and
Serre-twist commutation (`(M{d})_{\ge e} ≅ (M_{\ge e - d}){d}` and
`M(a)_{\ge e} ≅ (M_{\ge a + e})(a)`), commutation with arbitrary indexed direct sums and graded
free modules, and concrete nontrivial benchmark witnesses on standard `ℤ`-graded
`MvPolynomial (Fin 1) ℚ`.

## Main declarations

* `PaperLib.GradedModuleCat.truncateSubmodule`, `PaperLib.GradedModuleCat.truncateObj`,
  `PaperLib.GradedModuleCat.truncateInclusion`, `PaperLib.GradedModuleCat.truncateMap`,
  `PaperLib.GradedModuleCat.truncateMapIso`: degree-`e` module truncation `M_{\ge e}`, its canonical
  monomorphism into `M`, and its functorial action on morphisms and isomorphisms.
* `PaperLib.GradedAlgebra.truncateIdeal`, `PaperLib.GradedAlgebra.isHomogeneous_truncateIdeal`,
  `PaperLib.GradedModuleCat.truncateRegularIsoOfIdeal`: homogeneous truncation left ideal
  `A_{\ge e}` and canonical graded isomorphism `(A)_{\ge e} ≅ ofIdeal 𝒜 A_{\ge e}`.
* `PaperLib.GradedModuleCat.truncateObj_piece_eq_bot_of_lt`,
  `PaperLib.GradedModuleCat.truncateObjPieceEquiv`, `PaperLib.GradedModuleCat.truncateObjIsoSelf`,
  `PaperLib.GradedAlgebra.truncateIdeal_eq_top_of_nonpos`,
  `PaperLib.GradedModuleCat.truncateRegularIsoSelfOfNonpos`,
  `PaperLib.GradedModuleCat.truncateSubmodule_anti`, `PaperLib.GradedAlgebra.truncateIdeal_anti`:
  piece characterizations, support-above-`e` isomorphisms, and antitonicity in `e`.
* `PaperLib.GradedModuleCat.truncateShiftObjIso`, `PaperLib.GradedModuleCat.truncateSerreTwistIso`,
  `PaperLib.GradedModuleCat.truncateDirectSumIso`, `PaperLib.GradedModuleCat.truncateFreeIso`:
  commutation of degree truncation with `shiftObj`, Serre twists, arbitrary direct sums, and graded
  free modules.
* `PaperLib.GradedAlgebra.truncateIdeal_mvPolynomial_fin_one_rat_eq_span`,
  `PaperLib.GradedAlgebra.bot_lt_truncateIdeal_mvPolynomial_fin_one_rat_two`,
  `PaperLib.GradedAlgebra.truncateIdeal_mvPolynomial_fin_one_rat_two_lt_top`: polynomial-ring
  identifications `ℚ[x]_{\ge e} = (x^e)` and strict nontriviality witnesses at `e = 2`.

## References

* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*][Eisenbud1995] (1995),
  Graduate Texts in Mathematics **150**, Springer-Verlag, New York, doi:10.1007/978-1-4612-5350-1,
  ISBN 978-0-387-94268-1.
* [W. Bruns and J. Herzog, *Cohen-Macaulay Rings*][brunsHerzog1998] (1998), Revised ed., Cambridge
  Studies in Advanced Mathematics **39**, Cambridge University Press,
  doi:10.1017/cbo9780511608681, ISBN 0-521-56674-6.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced Mathematics
  **38**, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136, ISBN 978-0-521-43500-0.
* A. Beilinson, V. Ginzburg, and W. Soergel, "Koszul Duality Patterns in Representation Theory",
  *Journal of the American Mathematical Society* **9** (1996), no. 2, 473–527,
  doi:10.1090/s0894-0347-96-00192-0.
* J. Herzog and S. B. Iyengar, "Koszul modules", *Journal of Pure and Applied Algebra* **201**
  (2005), no. 1-3, 154–188, doi:10.1016/j.jpaa.2004.12.037.
-/

public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe v w uk uA

/-! ### 1. Module Truncations `M_{\ge e}` and Functoriality -/

namespace PaperLib.GradedModuleCat

open TauCeti.GradedModuleCat

section ModuleTruncation

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [_root_.GradedAlgebra 𝒜]

/-- The degree-`e` truncation `A`-submodule `M_{\ge e} = \bigoplus_{i \ge e} M_i` of a graded
`𝒜`-module `M` over a nonnegatively `ℤ`-graded algebra `𝒜` (`∀ i < 0, 𝒜 i = ⊥`), consisting of
elements whose homogeneous components vanish in every degree `i < e`. -/
@[expose]
def truncateSubmodule (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    Submodule A M where
  carrier := {x : M | ∀ i < e, (_root_.DirectSum.decompose M.grading.piece x i : M) = 0}
  zero_mem' _ _ := by simp
  add_mem' {x y} hx hy i hi := by
    rw [_root_.DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add,
      hx i hi, hy i hi, add_zero]
  smul_mem' a x hx i hi := by
    classical
    conv_lhs => rw [← _root_.DirectSum.sum_support_decompose M.grading.piece x]
    rw [Finset.smul_sum, _root_.DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hje : j < e
    · rw [hx j hje, smul_zero, _root_.DirectSum.decompose_zero, DFinsupp.zero_apply,
        Submodule.coe_zero]
    · have hsmul := _root_.DirectSum.coe_decompose_smul_add_of_right_mem 𝒜 M.grading.piece
        (_root_.DirectSum.decompose M.grading.piece x j).property (a := a) (i := i - j)
      rw [sub_add_cancel] at hsmul
      have ha0 : (_root_.DirectSum.decompose 𝒜 a (i - j) : A) = 0 := by
        simpa only [h𝒜 (i - j) (by omega), Submodule.mem_bot] using
          (_root_.DirectSum.decompose 𝒜 a (i - j)).property
      rw [hsmul, ha0, zero_smul]

/-- Definitional unfolding of the underlying set of `truncateSubmodule`. -/
theorem truncateSubmodule_def (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (e : ℤ) :
    (truncateSubmodule M h𝒜 e : Set M) =
      {x : M | ∀ i < e, (_root_.DirectSum.decompose M.grading.piece x i : M) = 0} := by
  rfl

/-- Membership in `truncateSubmodule M h𝒜 e` means vanishing of all homogeneous components in
degrees `i < e`. -/
@[grind =]
theorem mem_truncateSubmodule_iff (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (e : ℤ) (x : M) :
    x ∈ truncateSubmodule M h𝒜 e ↔
      ∀ i < e, (_root_.DirectSum.decompose M.grading.piece x i : M) = 0 := by
  rfl

/-- Every homogeneous element of `M` in degree `i ≥ e` lies in `truncateSubmodule M h𝒜 e`. -/
theorem mem_truncateSubmodule_of_mem_piece (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {e i : ℤ} (hi : e ≤ i) {x : M} (hx : x ∈ M.grading.piece i) :
    x ∈ truncateSubmodule M h𝒜 e := by
  rw [mem_truncateSubmodule_iff]
  exact fun _ hj ↦ _root_.DirectSum.decompose_of_mem_ne M.grading.piece hx (by omega)

/-- The truncation submodule `truncateSubmodule M h𝒜 e`, viewed as a `k`-submodule, is homogeneous
for `M.grading.piece`. -/
theorem isHomogeneous_truncateSubmodule (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    _root_.DirectSum.SetLike.IsHomogeneous M.grading.piece
      ((truncateSubmodule M h𝒜 e).restrictScalars k) := by
  intro j x hx
  rw [Submodule.restrictScalars_mem, mem_truncateSubmodule_iff] at hx ⊢
  intro i hi
  by_cases hji : j = i
  · subst hji
    rw [hx j hi, _root_.DirectSum.decompose_zero, DFinsupp.zero_apply, Submodule.coe_zero]
  · exact _root_.DirectSum.decompose_of_mem_ne M.grading.piece
      (_root_.DirectSum.decompose M.grading.piece x j).property hji

/-- `truncateSubmodule M h𝒜 e` is homogeneous as an `A`-submodule for `M.grading.piece`. -/
theorem isHomogeneous_truncateSubmodule_self (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    _root_.DirectSum.SetLike.IsHomogeneous M.grading.piece (truncateSubmodule M h𝒜 e) :=
  fun j _ hx ↦ isHomogeneous_truncateSubmodule M h𝒜 e j hx

/-- Restricting scalars of `truncateSubmodule M h𝒜 e` to `k` recovers the internal direct sum
`⨆ (i : ℤ) (_ : e ≤ i), M.grading.piece i` of homogeneous pieces in degrees `≥ e`. -/
theorem truncateSubmodule_restrictScalars_eq_iSup (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    (truncateSubmodule M h𝒜 e).restrictScalars k =
      ⨆ (i : ℤ) (_ : e ≤ i), M.grading.piece i := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun _ hi _ hy ↦
    mem_truncateSubmodule_of_mem_piece M h𝒜 hi hy)
  classical
  rw [Submodule.restrictScalars_mem, mem_truncateSubmodule_iff] at hx
  rw [← _root_.DirectSum.sum_support_decompose M.grading.piece x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : i < e
  · rw [hx i hi]
    exact Submodule.zero_mem _
  · exact Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem (by omega : e ≤ i)
        (_root_.DirectSum.decompose M.grading.piece x i).property)

/-- The degree-`e` truncation `M_{\ge e}` bundled as an object of `TauCeti.GradedModuleCat 𝒜`,
carrying the submodule internal grading inherited from `M`. -/
abbrev truncateObj (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    TauCeti.GradedModuleCat.{v} 𝒜 where
  carrier := truncateSubmodule M h𝒜 e
  isAddCommGroup := Submodule.addCommGroup _
  isModule := Submodule.module _
  isModuleBase := Submodule.module' _
  grading := M.grading.submodule (truncateSubmodule M h𝒜 e)
    (isHomogeneous_truncateSubmodule_self M h𝒜 e)
  gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ by
    rw [TauCeti.InternalGrading.mem_submodule_piece] at hx ⊢
    exact SetLike.GradedSMul.smul_mem (B := M.grading.piece) ha hx⟩

/-- Membership in the degree-`i` piece of `truncateObj M h𝒜 e` is ambient degree-`i`
membership. -/
@[grind =]
theorem mem_truncateObj_piece_iff (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (e i : ℤ) (x : truncateObj M h𝒜 e) :
    x ∈ (truncateObj M h𝒜 e).grading.piece i ↔ (x : M) ∈ M.grading.piece i :=
  TauCeti.InternalGrading.mem_submodule_piece ..

/-- The canonical degree-`0` submodule inclusion morphism `M_{\ge e} ⟶ M` in
`TauCeti.GradedModuleCat 𝒜`. -/
@[expose]
def truncateInclusion (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    truncateObj M h𝒜 e ⟶ M :=
  ofHom (truncateSubmodule M h𝒜 e).subtype <|
    TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
      simpa only [add_zero, Submodule.subtype_apply] using
        (mem_truncateObj_piece_iff M h𝒜 e p x).mp hx

@[simp]
theorem hom_truncateInclusion (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (e : ℤ) :
    (truncateInclusion M h𝒜 e).hom = (truncateSubmodule M h𝒜 e).subtype :=
  rfl

@[simp, grind =]
theorem truncateInclusion_apply (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (e : ℤ) (x : truncateObj M h𝒜 e) :
    (truncateInclusion M h𝒜 e).hom x = (x : M) :=
  rfl

/-- The canonical inclusion `truncateInclusion M h𝒜 e : truncateObj M h𝒜 e ⟶ M` is a
monomorphism in `TauCeti.GradedModuleCat 𝒜`. -/
instance instMonoTruncateInclusion (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (e : ℤ) :
    Mono (truncateInclusion M h𝒜 e) :=
  (TauCeti.GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective

/-- Any morphism `f : M ⟶ N` in `TauCeti.GradedModuleCat 𝒜` carries `truncateSubmodule M h𝒜 e` into
`truncateSubmodule N h𝒜 e`. -/
theorem map_mem_truncateSubmodule {M N : TauCeti.GradedModuleCat.{v} 𝒜} (f : M ⟶ N)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) {x : M} (hx : x ∈ truncateSubmodule M h𝒜 e) :
    f.hom x ∈ truncateSubmodule N h𝒜 e := by
  rw [mem_truncateSubmodule_iff] at hx ⊢
  intro i hi
  have hmap := f.isHomogeneous.map_decompose i x
  rw [add_zero, hx i hi, map_zero] at hmap
  exact hmap.symm

/-- Functorial action of degree-`e` truncation on a graded morphism `f : M ⟶ N`. -/
@[expose]
def truncateMap {M N : TauCeti.GradedModuleCat.{v} 𝒜} (f : M ⟶ N) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (e : ℤ) :
    truncateObj M h𝒜 e ⟶ truncateObj N h𝒜 e :=
  ofHom
    ((f.hom.comp (truncateSubmodule M h𝒜 e).subtype).codRestrict
      (truncateSubmodule N h𝒜 e) fun x ↦ map_mem_truncateSubmodule f h𝒜 e x.2)
    (TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
      rw [add_zero, mem_truncateObj_piece_iff]
      exact map_mem f ((mem_truncateObj_piece_iff M h𝒜 e p x).mp hx))

/-- Definitional formula for the underlying `A`-linear map of `truncateMap`. -/
theorem hom_truncateMap {M N : TauCeti.GradedModuleCat.{v} 𝒜} (f : M ⟶ N)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    (truncateMap f h𝒜 e).hom =
      (f.hom.comp (truncateSubmodule M h𝒜 e).subtype).codRestrict
        (truncateSubmodule N h𝒜 e) (fun x ↦ map_mem_truncateSubmodule f h𝒜 e x.2) :=
  rfl

@[simp, grind =]
theorem coe_truncateMap_apply {M N : TauCeti.GradedModuleCat.{v} 𝒜} (f : M ⟶ N)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) (x : truncateObj M h𝒜 e) :
    ((truncateMap f h𝒜 e).hom x : N) = f.hom (x : M) :=
  rfl

/-- Naturality of `truncateInclusion` with respect to `truncateMap`. -/
@[reassoc (attr := simp)]
theorem truncateMap_truncateInclusion {M N : TauCeti.GradedModuleCat.{v} 𝒜} (f : M ⟶ N)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    truncateMap f h𝒜 e ≫ truncateInclusion N h𝒜 e = truncateInclusion M h𝒜 e ≫ f :=
  rfl

@[simp]
theorem truncateMap_id (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    truncateMap (𝟙 M) h𝒜 e = 𝟙 (truncateObj M h𝒜 e) :=
  hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl

@[simp]
theorem truncateMap_comp {M N P : TauCeti.GradedModuleCat.{v} 𝒜} (f : M ⟶ N) (g : N ⟶ P)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    truncateMap (f ≫ g) h𝒜 e = truncateMap f h𝒜 e ≫ truncateMap g h𝒜 e :=
  hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- Degree-`e` truncation preserves graded module isomorphisms `M ≅ N`. -/
@[expose]
def truncateMapIso {M N : TauCeti.GradedModuleCat.{v} 𝒜} (f : M ≅ N) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (e : ℤ) :
    truncateObj M h𝒜 e ≅ truncateObj N h𝒜 e where
  hom := truncateMap f.hom h𝒜 e
  inv := truncateMap f.inv h𝒜 e
  hom_inv_id := by rw [← truncateMap_comp, Iso.hom_inv_id, truncateMap_id]
  inv_hom_id := by rw [← truncateMap_comp, Iso.inv_hom_id, truncateMap_id]

@[simp]
theorem truncateMapIso_hom {M N : TauCeti.GradedModuleCat.{v} 𝒜} (f : M ≅ N)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    (truncateMapIso f h𝒜 e).hom = truncateMap f.hom h𝒜 e :=
  rfl

@[simp]
theorem truncateMapIso_inv {M N : TauCeti.GradedModuleCat.{v} 𝒜} (f : M ≅ N)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    (truncateMapIso f h𝒜 e).inv = truncateMap f.inv h𝒜 e :=
  rfl

end ModuleTruncation

end PaperLib.GradedModuleCat

/-! ### 2. Truncation Ideals of Nonnegatively Graded Algebras -/

namespace PaperLib.GradedAlgebra

section TruncateIdeal

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]

/-- The degree-`e` truncation left ideal `A_{\ge e} = \bigoplus_{i \ge e} 𝒜 i` of a nonnegatively
`ℤ`-graded algebra `𝒜` (`∀ i < 0, 𝒜 i = ⊥`), defined as the module truncation of the regular
graded `A`-module. -/
@[expose]
def truncateIdeal (𝒜 : ℤ → Submodule k A) [_root_.GradedAlgebra 𝒜] (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (e : ℤ) :
    Ideal A :=
  PaperLib.GradedModuleCat.truncateSubmodule (TauCeti.GradedModuleCat.regular (𝒜 := 𝒜)) h𝒜 e

/-- Definitional identification of `PaperLib.GradedAlgebra.truncateIdeal` with `truncateSubmodule`
on the regular graded module. -/
theorem truncateIdeal_def (𝒜 : ℤ → Submodule k A) [_root_.GradedAlgebra 𝒜] (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (e : ℤ) :
    truncateIdeal 𝒜 h𝒜 e =
      PaperLib.GradedModuleCat.truncateSubmodule (TauCeti.GradedModuleCat.regular (𝒜 := 𝒜)) h𝒜
        e := by
  rfl

private theorem coe_decompose_ofDecomposition_eq (𝒜 : ℤ → Submodule k A) [_root_.GradedAlgebra 𝒜]
    (x : A) (i : ℤ) :
    (DirectSum.decompose (TauCeti.InternalGrading.ofDecomposition 𝒜).piece x i : A) =
      (DirectSum.decompose 𝒜 x i : A) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous p y =>
    have hy : (y : A) ∈ (TauCeti.InternalGrading.ofDecomposition 𝒜).piece p := by
      rw [TauCeti.InternalGrading.ofDecomposition_piece]
      exact y.property
    by_cases hpi : p = i
    · subst hpi
      rw [DirectSum.decompose_of_mem_same _ hy, DirectSum.decompose_of_mem_same 𝒜 y.property]
    · rw [DirectSum.decompose_of_mem_ne _ hy hpi, DirectSum.decompose_of_mem_ne 𝒜 y.property hpi]
  | add x y hx hy =>
    rw [DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add,
      DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add, hx, hy]

/-- Membership in `truncateIdeal 𝒜 h𝒜 e` means vanishing of all homogeneous components in
degrees `i < e`. -/
@[grind =]
theorem mem_truncateIdeal_iff (𝒜 : ℤ → Submodule k A) [_root_.GradedAlgebra 𝒜]
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) (x : A) :
    x ∈ truncateIdeal 𝒜 h𝒜 e ↔ ∀ i < e, (DirectSum.decompose 𝒜 x i : A) = 0 := by
  rw [truncateIdeal_def, PaperLib.GradedModuleCat.mem_truncateSubmodule_iff]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  rw [coe_decompose_ofDecomposition_eq 𝒜 x i]

/-- Every homogeneous element of `𝒜 i` in degree `i ≥ e` belongs to `truncateIdeal 𝒜 h𝒜 e`. -/
theorem mem_truncateIdeal_of_mem_piece (𝒜 : ℤ → Submodule k A) [_root_.GradedAlgebra 𝒜]
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {e i : ℤ} (hi : e ≤ i) {x : A} (hx : x ∈ 𝒜 i) :
    x ∈ truncateIdeal 𝒜 h𝒜 e := by
  rw [mem_truncateIdeal_iff]
  exact fun _ hj ↦ DirectSum.decompose_of_mem_ne 𝒜 hx (by omega)

/-- The truncation left ideal `truncateIdeal 𝒜 h𝒜 e` is homogeneous with respect to `𝒜`. -/
theorem isHomogeneous_truncateIdeal (𝒜 : ℤ → Submodule k A) [_root_.GradedAlgebra 𝒜]
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    (truncateIdeal 𝒜 h𝒜 e).IsHomogeneous 𝒜 :=
  (TauCeti.InternalGrading.isHomogeneous_ofDecomposition_piece_iff 𝒜
    ((truncateIdeal 𝒜 h𝒜 e).restrictScalars k)).mp
      (PaperLib.GradedModuleCat.isHomogeneous_truncateSubmodule
        (TauCeti.GradedModuleCat.regular (𝒜 := 𝒜)) h𝒜 e)

/-- Restricting scalars of `truncateIdeal 𝒜 h𝒜 e` to `k` equals `⨆ (i : ℤ) (_ : e ≤ i), 𝒜 i`. -/
theorem truncateIdeal_restrictScalars_eq_iSup (𝒜 : ℤ → Submodule k A) [_root_.GradedAlgebra 𝒜]
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    (truncateIdeal 𝒜 h𝒜 e).restrictScalars k = ⨆ (i : ℤ) (_ : e ≤ i), 𝒜 i := by
  rw [truncateIdeal_def,
    PaperLib.GradedModuleCat.truncateSubmodule_restrictScalars_eq_iSup
      (TauCeti.GradedModuleCat.regular (𝒜 := 𝒜)) h𝒜 e]
  simp only [TauCeti.InternalGrading.ofDecomposition_piece]

/-- For a nonnegatively graded algebra `𝒜` and any `e ≤ 0`, `truncateIdeal 𝒜 h𝒜 e = ⊤`. -/
theorem truncateIdeal_eq_top_of_nonpos (𝒜 : ℤ → Submodule k A) [_root_.GradedAlgebra 𝒜]
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {e : ℤ} (he : e ≤ 0) :
    truncateIdeal 𝒜 h𝒜 e = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_truncateIdeal_iff]
  intro i hi
  simpa only [h𝒜 i (lt_of_lt_of_le hi he), Submodule.mem_bot] using
    (DirectSum.decompose 𝒜 x i).property

/-- Antitonicity of truncation ideals: for `e₁ ≤ e₂`, `A_{\ge e₂} ≤ A_{\ge e₁}`. -/
theorem truncateIdeal_anti (𝒜 : ℤ → Submodule k A) [_root_.GradedAlgebra 𝒜]
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {e₁ e₂ : ℤ} (he : e₁ ≤ e₂) :
    truncateIdeal 𝒜 h𝒜 e₂ ≤ truncateIdeal 𝒜 h𝒜 e₁ :=
  fun x hx ↦ (mem_truncateIdeal_iff 𝒜 h𝒜 e₁ x).mpr fun i hi ↦
    (mem_truncateIdeal_iff 𝒜 h𝒜 e₂ x).mp hx i (lt_of_lt_of_le hi he)

/-- `e ↦ truncateIdeal 𝒜 h𝒜 e` is an antitone descending ideal filtration of `A`. -/
theorem antitone_truncateIdeal (𝒜 : ℤ → Submodule k A) [_root_.GradedAlgebra 𝒜]
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) :
    Antitone (truncateIdeal 𝒜 h𝒜) :=
  fun _ _ he ↦ truncateIdeal_anti 𝒜 h𝒜 he

end TruncateIdeal

end PaperLib.GradedAlgebra

/-! ### 3. Piece Characterizations, Boundary Identities, Shift Laws, and Direct Sums -/

namespace PaperLib.GradedModuleCat

open TauCeti.GradedModuleCat

section DirectSumCongr

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

/-- Underlying `A`-linear equivalence attached to an isomorphism in
`TauCeti.GradedModuleCat 𝒜`. -/
@[expose]
def isoToLinearEquiv {M N : TauCeti.GradedModuleCat.{v} 𝒜} (φ : M ≅ N) : M ≃ₗ[A] N :=
  LinearEquiv.ofLinearMap φ.hom.hom φ.inv.hom
    (by rw [← TauCeti.GradedModuleCat.hom_comp, Iso.inv_hom_id, TauCeti.GradedModuleCat.hom_id])
    (by rw [← TauCeti.GradedModuleCat.hom_comp, Iso.hom_inv_id, TauCeti.GradedModuleCat.hom_id])

/-- Componentwise graded isomorphisms induce a canonical graded isomorphism between direct sums. -/
@[expose]
def directSumCongrIso {J : Type w} {M N : J → TauCeti.GradedModuleCat.{v} 𝒜}
    (φ : ∀ j, M j ≅ N j) :
    directSumObj M ≅ directSumObj N :=
  isoMk (_root_.DirectSum.congrLinearEquiv fun j ↦ isoToLinearEquiv (φ j))
    fun p x ↦ by
      rw [TauCeti.InternalGrading.directSum_piece,
        TauCeti.InternalGrading.mem_directSumPiece_iff,
        TauCeti.InternalGrading.directSum_piece,
        TauCeti.InternalGrading.mem_directSumPiece_iff]
      refine forall_congr' fun j ↦ ?_
      have hj :
          (_root_.DirectSum.congrLinearEquiv (fun j ↦ isoToLinearEquiv (φ j)) x) j =
            (φ j).hom.hom (x j) := by
        rw [_root_.DirectSum.coe_congrLinearEquiv, _root_.DirectSum.lmap_apply]
        rfl
      rw [hj]
      refine ⟨fun hx ↦ map_mem (φ j).hom hx, fun hy ↦ ?_⟩
      have hinv : (φ j).inv.hom ((φ j).hom.hom (x j)) = x j := by
        rw [← LinearMap.comp_apply, ← TauCeti.GradedModuleCat.hom_comp, Iso.hom_inv_id,
          TauCeti.GradedModuleCat.hom_id, LinearMap.id_apply]
      exact hinv ▸ map_mem (φ j).inv hy

@[simp, grind =]
theorem directSumCongrIso_hom_apply {J : Type w} {M N : J → TauCeti.GradedModuleCat.{v} 𝒜}
    (φ : ∀ j, M j ≅ N j) (x : directSumObj M) (j : J) :
    (directSumCongrIso φ).hom.hom x j = (φ j).hom.hom (x j) := by
  change (_root_.DirectSum.congrLinearEquiv (fun j ↦ isoToLinearEquiv (φ j)) x) j = _
  rw [_root_.DirectSum.coe_congrLinearEquiv, _root_.DirectSum.lmap_apply]
  rfl

@[simp, grind =]
theorem directSumCongrIso_inv_apply {J : Type w} {M N : J → TauCeti.GradedModuleCat.{v} 𝒜}
    (φ : ∀ j, M j ≅ N j) (y : directSumObj N) (j : J) :
    (directSumCongrIso φ).inv.hom y j = (φ j).inv.hom (y j) := by
  change (_root_.DirectSum.congrLinearEquiv (fun j ↦ (isoToLinearEquiv (φ j)).symm) y) j = _
  rw [_root_.DirectSum.coe_congrLinearEquiv, _root_.DirectSum.lmap_apply]
  rfl

/-- Homogeneous projection in `M.shiftObj d` at degree `i` equals homogeneous projection in `M`
at degree `i - d`. -/
theorem decompose_shiftObj_piece (M : TauCeti.GradedModuleCat.{v} 𝒜) (d : ℤ) (x : M) (i : ℤ) :
    (_root_.DirectSum.decompose (M.shiftObj d).grading.piece x i : M) =
      (_root_.DirectSum.decompose M.grading.piece x (i - d) : M) := by
  induction x using _root_.DirectSum.Decomposition.inductionOn M.grading.piece with
  | zero => simp
  | @homogeneous p y =>
    have hy_shift : (y : M) ∈ (M.shiftObj d).grading.piece (p + d) :=
      (M.mem_shiftObj_piece_iff d (p + d) (y : M)).mpr (by simp)
    by_cases hpi : p = i - d
    · have hpd : p + d = i := by omega
      subst hpd
      rw [_root_.DirectSum.decompose_of_mem_same (M.shiftObj d).grading.piece hy_shift,
        add_sub_cancel_right, _root_.DirectSum.decompose_of_mem_same M.grading.piece y.property]
    · have hpd : p + d ≠ i := by omega
      rw [_root_.DirectSum.decompose_of_mem_ne (M.shiftObj d).grading.piece hy_shift hpd,
        _root_.DirectSum.decompose_of_mem_ne M.grading.piece y.property hpi]
  | add x y hx hy =>
    rw [_root_.DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add,
      _root_.DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add, hx, hy]

/-- Homogeneous projection in `directSumObj N` commutes with taking the `j`-th coordinate. -/
theorem decompose_directSumObj_apply {J : Type w} (N : J → TauCeti.GradedModuleCat.{v} 𝒜)
    (x : directSumObj N) (i : ℤ) (j : J) :
    (_root_.DirectSum.decompose (directSumObj N).grading.piece x i : directSumObj N) j =
      (_root_.DirectSum.decompose (N j).grading.piece (x j) i : N j) := by
  have hhom : TauCeti.LinearMap.IsHomogeneous (_root_.DirectSum.component A J (fun j ↦ N j) j)
      (directSumObj N).grading.piece (N j).grading.piece 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
      rw [add_zero]
      exact (TauCeti.InternalGrading.mem_directSumPiece_iff (fun j ↦ (N j).grading) p y).mp
        (by simpa only [TauCeti.InternalGrading.directSum_piece] using hy) j
  have hmap := hhom.map_decompose i x
  rw [add_zero] at hmap
  exact hmap

end DirectSumCongr

section TruncationCalculus

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [_root_.GradedAlgebra 𝒜]

/-- Canonical isomorphism in `TauCeti.GradedModuleCat 𝒜` identifying `truncateObj regular h𝒜 e`
with the homogeneous-ideal object attached to `PaperLib.GradedAlgebra.truncateIdeal 𝒜 h𝒜 e`. -/
@[expose]
def truncateRegularIsoOfIdeal (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    truncateObj (regular (𝒜 := 𝒜)) h𝒜 e ≅
      ofIdeal 𝒜 (PaperLib.GradedAlgebra.truncateIdeal 𝒜 h𝒜 e)
        (PaperLib.GradedAlgebra.isHomogeneous_truncateIdeal 𝒜 h𝒜 e) :=
  isoMk (LinearEquiv.refl A (PaperLib.GradedAlgebra.truncateIdeal 𝒜 h𝒜 e)) fun p x ↦ by
    rw [mem_truncateObj_piece_iff, mem_ofIdeal_piece_iff,
      TauCeti.InternalGrading.ofDecomposition_piece]
    rfl

@[simp, grind =]
theorem coe_truncateRegularIsoOfIdeal_hom_apply (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ)
    (x : truncateObj (regular (𝒜 := 𝒜)) h𝒜 e) :
    (((truncateRegularIsoOfIdeal h𝒜 e).hom.hom x :
        ofIdeal 𝒜 (PaperLib.GradedAlgebra.truncateIdeal 𝒜 h𝒜 e)
          (PaperLib.GradedAlgebra.isHomogeneous_truncateIdeal 𝒜 h𝒜 e)) : A) = (x : A) :=
  rfl

@[simp, grind =]
theorem coe_truncateRegularIsoOfIdeal_inv_apply (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ)
    (x : ofIdeal 𝒜 (PaperLib.GradedAlgebra.truncateIdeal 𝒜 h𝒜 e)
      (PaperLib.GradedAlgebra.isHomogeneous_truncateIdeal 𝒜 h𝒜 e)) :
    (((truncateRegularIsoOfIdeal h𝒜 e).inv.hom x :
        truncateObj (regular (𝒜 := 𝒜)) h𝒜 e) : A) = (x : A) :=
  rfl

/-- For every degree `i < e`, the `i`-th homogeneous piece of `truncateObj M h𝒜 e` vanishes. -/
theorem truncateObj_piece_eq_bot_of_lt (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {e i : ℤ} (hi : i < e) :
    (truncateObj M h𝒜 e).grading.piece i = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply Subtype.ext
  have hxM : (x : M) ∈ M.grading.piece i := (mem_truncateObj_piece_iff M h𝒜 e i x).mp hx
  rw [Submodule.coe_zero, ← _root_.DirectSum.decompose_of_mem_same M.grading.piece hxM]
  exact (mem_truncateSubmodule_iff M h𝒜 e (x : M)).mp x.property i hi

/-- For every degree `i ≥ e`, the canonical inclusion induces a `k`-linear equivalence between the
`i`-th homogeneous piece of `truncateObj M h𝒜 e` and `M.grading.piece i`. -/
@[expose]
def truncateObjPieceEquiv (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    {e i : ℤ} (hi : e ≤ i) :
    (truncateObj M h𝒜 e).grading.piece i ≃ₗ[k] M.grading.piece i where
  toFun x := ⟨(x.1 : M), (mem_truncateObj_piece_iff M h𝒜 e i x.1).mp x.2⟩
  invFun y := ⟨⟨(y : M), mem_truncateSubmodule_of_mem_piece M h𝒜 hi y.2⟩,
    (mem_truncateObj_piece_iff M h𝒜 e i _).mpr y.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Definitional evaluation formula for `truncateObjPieceEquiv`. -/
theorem truncateObjPieceEquiv_def (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    {e i : ℤ} (hi : e ≤ i) (x : (truncateObj M h𝒜 e).grading.piece i) :
    truncateObjPieceEquiv M h𝒜 hi x =
      ⟨(x.1 : M), (mem_truncateObj_piece_iff M h𝒜 e i x.1).mp x.2⟩ :=
  rfl

@[simp, grind =]
theorem coe_truncateObjPieceEquiv_apply (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {e i : ℤ} (hi : e ≤ i)
    (x : (truncateObj M h𝒜 e).grading.piece i) :
    ((truncateObjPieceEquiv M h𝒜 hi x : M.grading.piece i) : M) = (x.1 : M) :=
  rfl

@[simp, grind =]
theorem coe_truncateObjPieceEquiv_symm_apply (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {e i : ℤ} (hi : e ≤ i) (y : M.grading.piece i) :
    ((((truncateObjPieceEquiv M h𝒜 hi).symm y :
        (truncateObj M h𝒜 e).grading.piece i).1 : truncateObj M h𝒜 e) : M) = (y : M) :=
  rfl

/-- If `M` has vanishing homogeneous pieces below `e`, then `truncateSubmodule M h𝒜 e = ⊤`. -/
theorem truncateSubmodule_eq_top_of_piece_eq_bot (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {e : ℤ} (hM : ∀ i < e, M.grading.piece i = ⊥) :
    truncateSubmodule M h𝒜 e = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_truncateSubmodule_iff]
  intro i hi
  simpa only [hM i hi, Submodule.mem_bot] using
    (_root_.DirectSum.decompose M.grading.piece x i).property

/-- If `M` has vanishing homogeneous pieces below `e`, the canonical inclusion `M_{\ge e} ⟶ M` is
an isomorphism in `TauCeti.GradedModuleCat 𝒜`. -/
@[expose]
def truncateObjIsoSelf (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    {e : ℤ} (hM : ∀ i < e, M.grading.piece i = ⊥) :
    truncateObj M h𝒜 e ≅ M :=
  isoMk (LinearEquiv.ofTop (truncateSubmodule M h𝒜 e)
    (truncateSubmodule_eq_top_of_piece_eq_bot M h𝒜 hM)) fun p x ↦
      mem_truncateObj_piece_iff M h𝒜 e p x

@[simp]
theorem truncateObjIsoSelf_hom (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    {e : ℤ} (hM : ∀ i < e, M.grading.piece i = ⊥) :
    (truncateObjIsoSelf M h𝒜 hM).hom = truncateInclusion M h𝒜 e :=
  rfl

@[simp, grind =]
theorem coe_truncateObjIsoSelf_inv_apply (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {e : ℤ} (hM : ∀ i < e, M.grading.piece i = ⊥) (x : M) :
    (((truncateObjIsoSelf M h𝒜 hM).inv.hom x : truncateObj M h𝒜 e) : M) = x :=
  rfl

/-- For `e ≤ 0`, the degree-`e` truncation of the regular graded module is canonically isomorphic
to `regular` via `truncateInclusion`. -/
@[expose]
def truncateRegularIsoSelfOfNonpos (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {e : ℤ} (he : e ≤ 0) :
    truncateObj (regular (𝒜 := 𝒜)) h𝒜 e ≅ regular :=
  truncateObjIsoSelf (regular (𝒜 := 𝒜)) h𝒜 fun i hi ↦ by
    rw [TauCeti.InternalGrading.ofDecomposition_piece]
    exact h𝒜 i (lt_of_lt_of_le hi he)

@[simp]
theorem truncateRegularIsoSelfOfNonpos_hom (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) {e : ℤ} (he : e ≤ 0) :
    (truncateRegularIsoSelfOfNonpos h𝒜 he).hom =
      truncateInclusion (regular (𝒜 := 𝒜)) h𝒜 e :=
  rfl

@[simp, grind =]
theorem coe_truncateRegularIsoSelfOfNonpos_inv_apply (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    {e : ℤ} (he : e ≤ 0) (x : A) :
    (((truncateRegularIsoSelfOfNonpos h𝒜 he).inv.hom x :
        truncateObj (regular (𝒜 := 𝒜)) h𝒜 e) : A) = x :=
  rfl

/-- Antitonicity of module truncations: for `e₁ ≤ e₂`, `M_{\ge e₂} ≤ M_{\ge e₁}`. -/
theorem truncateSubmodule_anti (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    {e₁ e₂ : ℤ} (he : e₁ ≤ e₂) :
    truncateSubmodule M h𝒜 e₂ ≤ truncateSubmodule M h𝒜 e₁ :=
  fun x hx i hi ↦ (mem_truncateSubmodule_iff M h𝒜 e₂ x).mp hx i (lt_of_lt_of_le hi he)

/-- `e ↦ truncateSubmodule M h𝒜 e` is an antitone descending filtration of `M`. -/
theorem antitone_truncateSubmodule (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) :
    Antitone (truncateSubmodule M h𝒜) :=
  fun _ _ he ↦ truncateSubmodule_anti M h𝒜 he

/-! ### 4. Shift, Serre Twist, Direct-Sum, and Free-Module Commutation -/

/-- An element of `M` lies in `truncateSubmodule (M.shiftObj d) h𝒜 e` if and only if it lies in
`truncateSubmodule M h𝒜 (e - d)`. -/
@[grind =]
theorem mem_truncateSubmodule_shiftObj_iff (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (d e : ℤ) (x : M) :
    x ∈ truncateSubmodule (M.shiftObj d) h𝒜 e ↔ x ∈ truncateSubmodule M h𝒜 (e - d) := by
  rw [mem_truncateSubmodule_iff, mem_truncateSubmodule_iff]
  constructor
  · intro hx j hj
    have h := hx (j + d) (by omega)
    rwa [decompose_shiftObj_piece M d x (j + d), add_sub_cancel_right] at h
  · intro hx i hi
    rw [decompose_shiftObj_piece M d x i]
    exact hx (i - d) (by omega)

/-- On underlying `A`-submodules of `M`, `(M.shiftObj d)_{\ge e} = M_{\ge e - d}`. -/
@[simp]
theorem truncateSubmodule_shiftObj (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (d e : ℤ) :
    truncateSubmodule (M.shiftObj d) h𝒜 e = truncateSubmodule M h𝒜 (e - d) :=
  Submodule.ext (mem_truncateSubmodule_shiftObj_iff M h𝒜 d e)

/-- **Shift commutation for module truncations**: `(M{d})_{\ge e} ≅ (M_{\ge e - d}){d}` in
`TauCeti.GradedModuleCat 𝒜`, acting as the identity on underlying elements of `M`. -/
@[expose]
def truncateShiftObjIso (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (d e : ℤ) :
    truncateObj (M.shiftObj d) h𝒜 e ≅ (truncateObj M h𝒜 (e - d)).shiftObj d :=
  isoMk
    { toFun := fun x ↦ ⟨x.1, (mem_truncateSubmodule_shiftObj_iff M h𝒜 d e x.1).mp x.2⟩
      invFun := fun y ↦ ⟨y.1, (mem_truncateSubmodule_shiftObj_iff M h𝒜 d e y.1).mpr y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
    fun p x ↦ by
      rw [mem_truncateObj_piece_iff, M.mem_shiftObj_piece_iff d p (x : M),
        (truncateObj M h𝒜 (e - d)).mem_shiftObj_piece_iff d p, mem_truncateObj_piece_iff]
      rfl

@[simp, grind =]
theorem coe_truncateShiftObjIso_hom_apply (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (d e : ℤ) (x : truncateObj (M.shiftObj d) h𝒜 e) :
    (((truncateShiftObjIso M h𝒜 d e).hom.hom x :
        (truncateObj M h𝒜 (e - d)).shiftObj d) : M) = (x : M) :=
  rfl

@[simp, grind =]
theorem coe_truncateShiftObjIso_inv_apply (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (d e : ℤ) (y : (truncateObj M h𝒜 (e - d)).shiftObj d) :
    (((truncateShiftObjIso M h𝒜 d e).inv.hom y :
        truncateObj (M.shiftObj d) h𝒜 e) : M) = (y : M) :=
  rfl

/-- **Commutative-algebra Serre twist commutation**: writing `M(a) = M.shiftObj (-a)` so that
`M(a)_p = M_{a + p}`, degree-`e` truncation satisfies `M(a)_{\ge e} ≅ (M_{\ge a + e})(a)` in
`TauCeti.GradedModuleCat 𝒜`. -/
@[expose]
def truncateSerreTwistIso (M : TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (a e : ℤ) :
    truncateObj (M.shiftObj (-a)) h𝒜 e ≅ (truncateObj M h𝒜 (a + e)).shiftObj (-a) :=
  isoMk
    { toFun := fun x ↦ ⟨x.1, by
        have hx := (mem_truncateSubmodule_shiftObj_iff M h𝒜 (-a) e x.1).mp x.2
        rwa [show e - -a = a + e by omega] at hx⟩
      invFun := fun y ↦ ⟨y.1, by
        apply (mem_truncateSubmodule_shiftObj_iff M h𝒜 (-a) e y.1).mpr
        rw [show e - -a = a + e by omega]
        exact y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
    fun p x ↦ by
      rw [mem_truncateObj_piece_iff, M.mem_shiftObj_piece_iff (-a) p (x : M),
        (truncateObj M h𝒜 (a + e)).mem_shiftObj_piece_iff (-a) p, mem_truncateObj_piece_iff]
      rfl

@[simp, grind =]
theorem coe_truncateSerreTwistIso_hom_apply (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (a e : ℤ) (x : truncateObj (M.shiftObj (-a)) h𝒜 e) :
    (((truncateSerreTwistIso M h𝒜 a e).hom.hom x :
        (truncateObj M h𝒜 (a + e)).shiftObj (-a)) : M) = (x : M) :=
  rfl

@[simp, grind =]
theorem coe_truncateSerreTwistIso_inv_apply (M : TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (a e : ℤ) (y : (truncateObj M h𝒜 (a + e)).shiftObj (-a)) :
    (((truncateSerreTwistIso M h𝒜 a e).inv.hom y :
        truncateObj (M.shiftObj (-a)) h𝒜 e) : M) = (y : M) :=
  rfl

/-- Membership in `truncateSubmodule (directSumObj N) h𝒜 e` is tested coordinatewise across
`J`. -/
@[grind =]
theorem mem_truncateSubmodule_directSumObj_iff {J : Type w} (N : J → TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) (x : directSumObj N) :
    x ∈ truncateSubmodule (directSumObj N) h𝒜 e ↔
      ∀ j, x j ∈ truncateSubmodule (N j) h𝒜 e := by
  simp_rw [mem_truncateSubmodule_iff]
  constructor
  · intro hx j i hi
    rw [← decompose_directSumObj_apply N x i j, hx i hi, DFinsupp.zero_apply]
  · intro hx i hi
    ext j
    rw [decompose_directSumObj_apply N x i j, hx j i hi, DFinsupp.zero_apply]

/-- `truncateSubmodule (directSumObj N) h𝒜 e` agrees with `TauCeti.DirectSum.piSubmodule` of the
summand truncations. -/
theorem truncateSubmodule_directSumObj_eq_piSubmodule {J : Type w}
    (N : J → TauCeti.GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    truncateSubmodule (directSumObj N) h𝒜 e =
      TauCeti.DirectSum.piSubmodule (fun j ↦ truncateSubmodule (N j) h𝒜 e) := by
  ext x
  rw [mem_truncateSubmodule_directSumObj_iff, TauCeti.DirectSum.mem_piSubmodule_iff]

/-- **Arbitrary direct-sum commutation for module truncations**: for any index type `J` and family
`N : J → TauCeti.GradedModuleCat 𝒜`, `(⨁ j, N j)_{\ge e} ≅ ⨁ j, (N j)_{\ge e}` in
`TauCeti.GradedModuleCat 𝒜`. -/
@[expose]
def truncateDirectSumIso {J : Type w} (N : J → TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    truncateObj (directSumObj N) h𝒜 e ≅ directSumObj (fun j ↦ truncateObj (N j) h𝒜 e) := by
  let ev : truncateObj (directSumObj N) h𝒜 e ≃ₗ[A]
      directSumObj (fun j ↦ truncateObj (N j) h𝒜 e) :=
    (LinearEquiv.ofEq _ _ (truncateSubmodule_directSumObj_eq_piSubmodule N h𝒜 e)).trans
      (TauCeti.DirectSum.piSubmoduleEquiv fun j ↦ truncateSubmodule (N j) h𝒜 e).symm
  refine isoMk ev fun p x ↦ ?_
  rw [mem_truncateObj_piece_iff, TauCeti.InternalGrading.directSum_piece,
    TauCeti.InternalGrading.mem_directSumPiece_iff, TauCeti.InternalGrading.directSum_piece,
    TauCeti.InternalGrading.mem_directSumPiece_iff]
  refine forall_congr' fun j ↦ ?_
  have hj : ((ev x j : truncateObj (N j) h𝒜 e) : N j) = (x : directSumObj N) j :=
    TauCeti.DirectSum.piSubmoduleEquiv_symm_apply
      (fun j ↦ truncateSubmodule (N j) h𝒜 e) _ j
  rw [mem_truncateObj_piece_iff, hj]

@[simp, grind =]
theorem coe_truncateDirectSumIso_hom_apply {J : Type w} (N : J → TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) (x : truncateObj (directSumObj N) h𝒜 e) (j : J) :
    (((truncateDirectSumIso N h𝒜 e).hom.hom x j : truncateObj (N j) h𝒜 e) : N j) =
      (x : directSumObj N) j :=
  TauCeti.DirectSum.piSubmoduleEquiv_symm_apply
    (fun j ↦ truncateSubmodule (N j) h𝒜 e) _ j

@[simp, grind =]
theorem coe_truncateDirectSumIso_inv_apply {J : Type w} (N : J → TauCeti.GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ)
    (y : directSumObj (fun j ↦ truncateObj (N j) h𝒜 e)) (j : J) :
    (((truncateDirectSumIso N h𝒜 e).inv.hom y :
        truncateObj (directSumObj N) h𝒜 e) : directSumObj N) j =
      (y j : N j) := by
  have hcoe : (((truncateDirectSumIso N h𝒜 e).inv.hom y :
      truncateObj (directSumObj N) h𝒜 e) : directSumObj N) =
      TauCeti.DirectSum.piInclusion (fun j ↦ truncateSubmodule (N j) h𝒜 e) y := by
    refine Eq.trans (b := ((TauCeti.DirectSum.piSubmoduleEquiv
        (fun j ↦ truncateSubmodule (N j) h𝒜 e) y :
        TauCeti.DirectSum.piSubmodule fun j ↦ truncateSubmodule (N j) h𝒜 e) : directSumObj N))
      ?_ (TauCeti.DirectSum.piSubmoduleEquiv_apply (fun j ↦ truncateSubmodule (N j) h𝒜 e) y)
    exact LinearEquiv.coe_ofEq_apply (truncateSubmodule_directSumObj_eq_piSubmodule N h𝒜 e).symm _
  rw [hcoe, TauCeti.DirectSum.piInclusion_apply]

/-- **Truncation of a graded free module**: for any basis degree family `d : J → ℤ`,
`(free 𝒜 d)_{\ge e} ≅ ⨁ j, (A_{\ge e - d j}){d j}` in `TauCeti.GradedModuleCat 𝒜`. -/
@[expose]
def truncateFreeIso {J : Type w} (d : J → ℤ) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    truncateObj (free 𝒜 d) h𝒜 e ≅
      directSumObj (fun j ↦ (truncateObj (regular (𝒜 := 𝒜)) h𝒜 (e - d j)).shiftObj (d j)) :=
  truncateDirectSumIso (fun j ↦ (regular (𝒜 := 𝒜)).shiftObj (d j)) h𝒜 e ≪≫
    directSumCongrIso (fun j ↦ truncateShiftObjIso (regular (𝒜 := 𝒜)) h𝒜 (d j) e)

/-- Definitional factorization of `truncateFreeIso` via `truncateDirectSumIso` and
`truncateShiftObjIso`. -/
theorem truncateFreeIso_def {J : Type w} (d : J → ℤ) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (e : ℤ) :
    truncateFreeIso d h𝒜 e =
      (truncateDirectSumIso (fun j ↦ (regular (𝒜 := 𝒜)).shiftObj (d j)) h𝒜 e ≪≫
        directSumCongrIso (fun j ↦ truncateShiftObjIso (regular (𝒜 := 𝒜)) h𝒜 (d j) e)) :=
  rfl

@[simp, grind =]
theorem coe_truncateFreeIso_hom_apply {J : Type w} (d : J → ℤ) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (e : ℤ) (x : truncateObj (free 𝒜 d) h𝒜 e) (j : J) :
    ((((truncateFreeIso d h𝒜 e).hom.hom x j :
        (truncateObj (regular (𝒜 := 𝒜)) h𝒜 (e - d j)).shiftObj (d j)) :
      truncateObj (regular (𝒜 := 𝒜)) h𝒜 (e - d j)) : A) = (x : free 𝒜 d) j := by
  rw [truncateFreeIso_def, Iso.trans_hom, TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
    directSumCongrIso_hom_apply, coe_truncateShiftObjIso_hom_apply,
    coe_truncateDirectSumIso_hom_apply]

@[simp, grind =]
theorem coe_truncateFreeIso_inv_apply {J : Type w} (d : J → ℤ) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (e : ℤ)
    (y : directSumObj (fun j ↦ (truncateObj (regular (𝒜 := 𝒜)) h𝒜 (e - d j)).shiftObj (d j)))
    (j : J) :
    (((truncateFreeIso d h𝒜 e).inv.hom y : truncateObj (free 𝒜 d) h𝒜 e) : free 𝒜 d) j =
      ((y j : truncateObj (regular (𝒜 := 𝒜)) h𝒜 (e - d j)) : A) := by
  rw [truncateFreeIso_def, Iso.trans_inv, TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
    coe_truncateDirectSumIso_inv_apply, directSumCongrIso_inv_apply,
    coe_truncateShiftObjIso_inv_apply]

end TruncationCalculus

end PaperLib.GradedModuleCat

/-! ### 5. Concrete Polynomial Benchmark Witnesses -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-- In the unit-weight `ℤ`-grading on `MvPolynomial σ R`, every negative degree submodule
`weightedHomogeneousSubmodule R (fun _ ↦ 1) i` (`i < 0`) is `⊥`. -/
theorem weightedHomogeneousSubmodule_one_eq_bot_of_neg (R σ : Type*) [CommSemiring R]
    {i : ℤ} (hi : i < 0) :
    weightedHomogeneousSubmodule R (fun _ : σ ↦ (1 : ℤ)) i = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  rw [mem_weightedHomogeneousSubmodule] at hp
  refine hp.eq_zero_of_no_monomials fun d ↦ ?_
  have hnonneg : (0 : ℤ) ≤ Finsupp.weight (fun _ : σ ↦ (1 : ℤ)) d := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_nonneg fun _ _ ↦ nsmul_nonneg (by norm_num) _
  omega

end PaperLib.MvPolynomial

namespace PaperLib.GradedAlgebra

section MvPolynomialWitness

attribute [local instance] _root_.MvPolynomial.weightedGradedAlgebra

/-- Over any commutative ring `R`, the degree-`(e : ℤ)` truncation ideal of the unit-weight
`ℤ`-graded univariate polynomial ring `MvPolynomial (Fin 1) R` equals `Ideal.span {X 0 ^ e}`. -/
theorem truncateIdeal_mvPolynomial_fin_one_eq_span (R : Type*) [CommRing R] (e : ℕ) :
    truncateIdeal (_root_.MvPolynomial.weightedHomogeneousSubmodule R (fun _ : Fin 1 ↦ (1 : ℤ)))
      (fun _ hi ↦
        PaperLib.MvPolynomial.weightedHomogeneousSubmodule_one_eq_bot_of_neg R (Fin 1) hi)
      (e : ℤ) =
      Ideal.span {_root_.MvPolynomial.X 0 ^ e} := by
  let w : Fin 1 → ℤ := fun _ ↦ 1
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · rw [mem_truncateIdeal_iff] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hd_single : d = Finsupp.single (0 : Fin 1) (d 0) :=
      Finsupp.ext fun s ↦ by rw [Fin.eq_zero s, Finsupp.single_eq_same]
    have hwt : Finsupp.weight w d = (d 0 : ℤ) := by
      rw [hd_single]
      simp [w, Finsupp.weight_apply]
    have hle : e ≤ d 0 := by
      by_contra hlt
      have hcomp0 : _root_.MvPolynomial.weightedHomogeneousComponent w (d 0 : ℤ) p = 0 := by
        rw [← _root_.MvPolynomial.weightedDecomposition.decompose'_apply R w p (d 0 : ℤ)]
        exact hp (d 0 : ℤ) (by omega)
      have hcoeff := congrArg (fun q : _root_.MvPolynomial (Fin 1) R ↦ q.coeff d) hcomp0
      rw [_root_.MvPolynomial.coeff_weightedHomogeneousComponent,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hwt))] at hcoeff
      simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
      exact (_root_.MvPolynomial.mem_support_iff.mp hd) hcoeff
    have hprod : (d.prod fun n k ↦ _root_.MvPolynomial.X (R := R) n ^ k) =
        _root_.MvPolynomial.X 0 ^ (d 0 - e) * _root_.MvPolynomial.X 0 ^ e := by
      conv_lhs => rw [hd_single, ← Nat.sub_add_cancel hle]
      rw [Finsupp.prod_single_index (by simp), pow_add]
    have hmon : _root_.MvPolynomial.monomial d (p.coeff d) =
        (_root_.MvPolynomial.C (p.coeff d) * _root_.MvPolynomial.X 0 ^ (d 0 - e)) *
          _root_.MvPolynomial.X 0 ^ e := by
      rw [_root_.MvPolynomial.monomial_eq, hprod, mul_assoc]
    rw [hmon]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    refine mem_truncateIdeal_of_mem_piece _ _ le_rfl ?_
    rw [_root_.MvPolynomial.mem_weightedHomogeneousSubmodule]
    simpa only [w, nsmul_one] using (_root_.MvPolynomial.isWeightedHomogeneous_X R w 0).pow e

/-- **Concrete truncation-ideal identification on `MvPolynomial (Fin 1) ℚ`**: for every `e : ℕ`,
`ℚ[x]_{\ge e} = Ideal.span {X 0 ^ e}`. -/
theorem truncateIdeal_mvPolynomial_fin_one_rat_eq_span (e : ℕ) :
    truncateIdeal (_root_.MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Fin 1 ↦ (1 : ℤ)))
      (fun _ hi ↦
        PaperLib.MvPolynomial.weightedHomogeneousSubmodule_one_eq_bot_of_neg ℚ (Fin 1) hi)
      (e : ℤ) =
      Ideal.span {_root_.MvPolynomial.X 0 ^ e} :=
  truncateIdeal_mvPolynomial_fin_one_eq_span ℚ e

/-- **Concrete nontriviality witness (`⊥ < ℚ[x]_{\ge 2}`)**: at cutoff `e = 2`, the truncation
ideal of standard `ℤ`-graded `MvPolynomial (Fin 1) ℚ` is strictly larger than `⊥`. -/
theorem bot_lt_truncateIdeal_mvPolynomial_fin_one_rat_two :
    ⊥ < truncateIdeal
      (_root_.MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Fin 1 ↦ (1 : ℤ)))
      (fun _ hi ↦
        PaperLib.MvPolynomial.weightedHomogeneousSubmodule_one_eq_bot_of_neg ℚ (Fin 1) hi) 2 := by
  rw [bot_lt_iff_ne_bot, Submodule.ne_bot_iff]
  refine ⟨_root_.MvPolynomial.X 0 ^ 2, ?_, ?_⟩
  · have hspan := truncateIdeal_mvPolynomial_fin_one_rat_eq_span 2
    norm_num at hspan
    rw [hspan]
    exact Ideal.mem_span_singleton_self _
  · intro h0
    have heval := congrArg (_root_.MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℚ))) h0
    simp at heval

/-- **Concrete properness witness (`ℚ[x]_{\ge 2} < ⊤`)**: at cutoff `e = 2`, the truncation ideal
of standard `ℤ`-graded `MvPolynomial (Fin 1) ℚ` is a proper ideal (`< ⊤`). -/
theorem truncateIdeal_mvPolynomial_fin_one_rat_two_lt_top :
    truncateIdeal (_root_.MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Fin 1 ↦ (1 : ℤ)))
      (fun _ hi ↦
        PaperLib.MvPolynomial.weightedHomogeneousSubmodule_one_eq_bot_of_neg ℚ (Fin 1) hi) 2 <
      ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hspan := truncateIdeal_mvPolynomial_fin_one_rat_eq_span 2
  norm_num at hspan
  have h1 : (1 : _root_.MvPolynomial (Fin 1) ℚ) ∈
      Ideal.span {_root_.MvPolynomial.X (0 : Fin 1) ^ 2} := by
    rw [← hspan, htop]
    exact Submodule.mem_top
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h1
  have heval := congrArg (_root_.MvPolynomial.aeval (0 : Fin 1 → ℚ)) hq
  simp at heval

/-- **Strict descending filtration step (`ℚ[x]_{\ge 2} < ℚ[x]_{\ge 1}`)**: on standard `ℤ`-graded
`MvPolynomial (Fin 1) ℚ`, `X 0` witnesses strict containment between degrees `2` and `1`. -/
theorem truncateIdeal_mvPolynomial_fin_one_rat_two_lt_one :
    truncateIdeal (_root_.MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Fin 1 ↦ (1 : ℤ)))
      (fun _ hi ↦
        PaperLib.MvPolynomial.weightedHomogeneousSubmodule_one_eq_bot_of_neg ℚ (Fin 1) hi) 2 <
    truncateIdeal (_root_.MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Fin 1 ↦ (1 : ℤ)))
      (fun _ hi ↦
        PaperLib.MvPolynomial.weightedHomogeneousSubmodule_one_eq_bot_of_neg ℚ (Fin 1) hi) 1 := by
  refine lt_of_le_of_ne (truncateIdeal_anti _ _ (by omega)) fun hEq ↦ ?_
  have hspan1 := truncateIdeal_mvPolynomial_fin_one_rat_eq_span 1
  have hspan2 := truncateIdeal_mvPolynomial_fin_one_rat_eq_span 2
  rw [Nat.cast_one, pow_one] at hspan1
  norm_num at hspan2
  have hX1 : (_root_.MvPolynomial.X 0 : _root_.MvPolynomial (Fin 1) ℚ) ∈
      Ideal.span {_root_.MvPolynomial.X (0 : Fin 1) ^ 2} := by
    rw [← hspan2, hEq, hspan1]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hX1
  have hcoeff :=
    congrArg (fun p : _root_.MvPolynomial (Fin 1) ℚ ↦ p.coeff (Finsupp.single 0 1)) hq
  rw [sq, ← mul_assoc, show Finsupp.single (0 : Fin 1) 1 = 0 + Finsupp.single 0 1 by simp,
    _root_.MvPolynomial.coeff_mul_X, ← _root_.MvPolynomial.constantCoeff_eq, map_mul,
    _root_.MvPolynomial.constantCoeff_X, mul_zero, zero_add] at hcoeff
  simp at hcoeff

end MvPolynomialWitness

end PaperLib.GradedAlgebra

end
