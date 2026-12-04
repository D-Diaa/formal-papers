module

public import Mathlib.Algebra.Star.Free
public import TauCeti.LinearAlgebra.FreeAlgebra

import TauCeti.Algebra.FreeMonoid.Antidiagonal

/-!
# Word-Basis Coordinates, Reversal Duality, and Functoriality for Free Algebras

Given a commutative semiring `R` and a generator alphabet `X`, the free unital associative
`R`-algebra `FreeAlgebra R X` carries the word basis `FreeAlgebra.basisFreeMonoid R X` indexed by
`FreeMonoid X` (`TauCeti.basisFreeMonoid_apply`). This module develops the dual word-coordinate
functionals, word-reversal duality, and covariant functoriality along alphabet maps:

1. **Word-basis coordinates and reversal duality**: `FreeAlgebra.coeff R w` extracts the
   `R`-linear coordinate of `w : FreeMonoid X` with respect to `basisFreeMonoid R X`, giving
   word-basis orthogonality, basis extensionality (`FreeAlgebra.ext_coeff`), explicit formulas on
   scalars, generators, and products via prefix-suffix word cuts (`FreeAlgebra.coeff_mul`), and
   intertwining with Mathlib's word-reversal involution `star` (`FreeAlgebra.star_basisFreeMonoid`,
   `FreeAlgebra.coeff_star`, `FreeAlgebra.reverseLinearEquiv`).
2. **Covariant functoriality**: `FreeAlgebra.map` and `FreeAlgebra.mapEquiv` lift maps and
   equivalences of generator alphabets to `R`-algebra homomorphisms and equivalences, compatible
   with word-basis vectors, word reversal, and contravariant coordinate pullback
   (`FreeAlgebra.coeff_map_equiv`).

## Main declarations

- `FreeAlgebra.coeff`, `FreeAlgebra.coeff_def`, `FreeAlgebra.repr_basisFreeMonoid_apply`,
  `FreeAlgebra.coeff_eq_monoidAlgebra_coeff`, `FreeAlgebra.coeff_list_prod_map_ι`,
  `FreeAlgebra.coeff_basisFreeMonoid`, `FreeAlgebra.ext_coeff`, `FreeAlgebra.coeff_iff`,
  `FreeAlgebra.coeff_algebraMap`, `FreeAlgebra.coeff_one`, `FreeAlgebra.coeff_ι`,
  `FreeAlgebra.coeff_mul_antidiag`, `FreeAlgebra.coeff_mul`.
- `FreeAlgebra.star_list_prod_map_ι`, `FreeAlgebra.star_basisFreeMonoid`,
  `FreeAlgebra.reverseLinearEquiv`, `FreeAlgebra.coeff_star`.
- `FreeAlgebra.map`, `FreeAlgebra.map_def`, `FreeAlgebra.map_ι`, `FreeAlgebra.map_id`,
  `FreeAlgebra.map_comp`, `FreeAlgebra.map_basisFreeMonoid`, `FreeAlgebra.star_map`,
  `FreeAlgebra.mapEquiv`, `FreeAlgebra.mapEquiv_def`, `FreeAlgebra.coeff_map_equiv`.
-/

@[expose] public section

namespace FreeAlgebra

/-! ### 1. Word-basis coordinates and reversal duality -/

section WordCoordinates

variable {R X : Type*} [CommSemiring R]

variable (R) in
/-- The `R`-linear coordinate functional extracting the coefficient of a word `w : FreeMonoid X`
in the word basis `FreeAlgebra.basisFreeMonoid R X` of `FreeAlgebra R X`. -/
noncomputable def coeff (w : FreeMonoid X) : FreeAlgebra R X →ₗ[R] R :=
  (basisFreeMonoid R X).coord w

theorem coeff_def (w : FreeMonoid X) :
    coeff R w = (basisFreeMonoid R X).coord w :=
  rfl

@[grind =]
theorem repr_basisFreeMonoid_apply (w : FreeMonoid X) (x : FreeAlgebra R X) :
    ((basisFreeMonoid R X).repr x) w = coeff R w x :=
  rfl

/-- Under `FreeAlgebra.equivMonoidAlgebraFreeMonoid`, `FreeAlgebra.coeff R w` agrees with
`MonoidAlgebra.coeff` at `w`. -/
theorem coeff_eq_monoidAlgebra_coeff (w : FreeMonoid X) (x : FreeAlgebra R X) :
    coeff R w x = (equivMonoidAlgebraFreeMonoid x).coeff w := by
  simp [coeff, basisFreeMonoid]

/-- Coordinate evaluation of an ordered generator product `(l.map (ι R)).prod` against a word `w`.
Because `TauCeti.basisFreeMonoid_apply` normalizes `basisFreeMonoid R X v` to
`(v.toList.map (ι R)).prod`, this serves as the `simp`-normal form of word-basis orthogonality. -/
@[simp, grind =]
theorem coeff_list_prod_map_ι [DecidableEq X] (w : FreeMonoid X) (l : List X) :
    coeff R w (l.map (ι R)).prod = if l = w.toList then 1 else 0 := by
  let _ : DecidableEq (FreeMonoid X) := FreeMonoid.toListEquiv.decidableEq
  have hprod : (l.map (ι R)).prod = basisFreeMonoid R X (FreeMonoid.ofList l) := by simp
  rw [hprod, coeff, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  congr 1
  exact propext ⟨fun h ↦ by simpa using congrArg FreeMonoid.toList h, fun h ↦ FreeMonoid.ext h⟩

/-- Orthogonality of `FreeAlgebra.coeff` on word-basis vectors `basisFreeMonoid R X v`. -/
@[grind =]
theorem coeff_basisFreeMonoid [DecidableEq X] (w v : FreeMonoid X) :
    coeff R w (basisFreeMonoid R X v) = if v.toList = w.toList then 1 else 0 := by
  simp

/-- The `w`-coordinate of the basis vector `basisFreeMonoid R X w` is `1`. -/
theorem coeff_basisFreeMonoid_self (w : FreeMonoid X) :
    coeff R w (basisFreeMonoid R X w) = 1 := by
  classical simp

/-- The `w`-coordinate of `basisFreeMonoid R X v` vanishes whenever `v ≠ w`. -/
theorem coeff_basisFreeMonoid_of_ne {w v : FreeMonoid X} (h : v ≠ w) :
    coeff R w (basisFreeMonoid R X v) = 0 := by
  classical simp [show v.toList ≠ w.toList from fun heq ↦ h (FreeMonoid.ext heq)]

/-- Two elements of `FreeAlgebra R X` are equal when all of their word-basis coordinates agree. -/
theorem ext_coeff {x y : FreeAlgebra R X}
    (h : ∀ w : FreeMonoid X, coeff R w x = coeff R w y) : x = y :=
  (basisFreeMonoid R X).ext_elem h

/-- Two elements of `FreeAlgebra R X` are equal if and only if all of their word-basis coordinates
agree. -/
theorem coeff_iff {x y : FreeAlgebra R X} :
    x = y ↔ ∀ w : FreeMonoid X, coeff R w x = coeff R w y :=
  ⟨fun h _ ↦ h ▸ rfl, ext_coeff⟩

/-- Word-basis coordinates of a scalar `algebraMap R (FreeAlgebra R X) r`. -/
@[simp, grind =]
theorem coeff_algebraMap (w : FreeMonoid X) (r : R) :
    coeff R w (algebraMap R (FreeAlgebra R X) r) = if w.toList = [] then r else 0 := by
  classical
  have h1 : algebraMap R (FreeAlgebra R X) r = r • (([] : List X).map (ι R)).prod := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h1, map_smul, coeff_list_prod_map_ι, smul_eq_mul]
  by_cases hw : w.toList = [] <;> simp [hw, Ne.symm]

@[grind =]
theorem coeff_one_algebraMap (r : R) :
    coeff R (1 : FreeMonoid X) (algebraMap R (FreeAlgebra R X) r) = r := by
  simp

/-- Word-basis coordinates of `1 : FreeAlgebra R X`. -/
@[simp, grind =]
theorem coeff_one (w : FreeMonoid X) :
    coeff R w (1 : FreeAlgebra R X) = if w.toList = [] then 1 else 0 := by
  simpa using coeff_algebraMap (R := R) w 1

@[grind =]
theorem coeff_one_one :
    coeff R (1 : FreeMonoid X) (1 : FreeAlgebra R X) = 1 := by
  simp

/-- Word-basis coordinates of a generator `ι R a`. -/
@[simp, grind =]
theorem coeff_ι [DecidableEq X] (w : FreeMonoid X) (a : X) :
    coeff R w (ι R a) = if w.toList = [a] then 1 else 0 := by
  have ha : ι R a = (([a] : List X).map (ι R)).prod := by simp
  rw [ha, coeff_list_prod_map_ι]
  by_cases hw : w.toList = [a] <;> simp [hw, Ne.symm]

@[simp, grind =]
theorem coeff_of_ι_self (a : X) :
    coeff R (FreeMonoid.of a) (ι R a) = 1 := by
  classical simp

/-- Antidiagonal decomposition of `coeff R w (x * y)` over any finite set of factorizations
`u * v = w` in `FreeMonoid X`. -/
theorem coeff_mul_antidiag (w : FreeMonoid X) (x y : FreeAlgebra R X)
    (s : Finset (FreeMonoid X × FreeMonoid X))
    (hs : ∀ {p : FreeMonoid X × FreeMonoid X}, p ∈ s ↔ p.1 * p.2 = w) :
    coeff R w (x * y) = ∑ p ∈ s, coeff R p.1 x * coeff R p.2 y := by
  simp only [coeff_eq_monoidAlgebra_coeff, map_mul]
  exact MonoidAlgebra.coeff_mul_antidiag _ _ w s hs

/-- Deconcatenation word-cut formula for the `w`-coordinate of a product `x * y` in
`FreeAlgebra R X`: summing over all `k ≤ w.toList.length` splits `w` uniquely into its prefix of
length `k` and suffix after `k`. -/
theorem coeff_mul (w : FreeMonoid X) (x y : FreeAlgebra R X) :
    coeff R w (x * y) =
      ∑ k ∈ Finset.range (w.toList.length + 1),
        coeff R (FreeMonoid.ofList (w.toList.take k)) x *
          coeff R (FreeMonoid.ofList (w.toList.drop k)) y := by
  rw [coeff_mul_antidiag w x y (Finset.mulAntidiagonal w) Finset.mem_mulAntidiagonal,
    FreeMonoid.sum_mulAntidiagonal]

@[simp, grind =]
theorem star_list_prod_map_ι (l : List X) :
    star (l.map (ι R)).prod = (l.reverse.map (ι R)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Word-reversal equivariance of `FreeAlgebra.basisFreeMonoid` with respect to `star` on
`FreeAlgebra R X` and `FreeMonoid X`. -/
@[grind =]
theorem star_basisFreeMonoid (w : FreeMonoid X) :
    star (basisFreeMonoid R X w) = basisFreeMonoid R X (star w) := by
  have hstar : (star w).toList = w.toList.reverse := rfl
  simp [hstar]

variable (R X) in
/-- The involutive `R`-linear word-reversal equivalence `FreeAlgebra R X ≃ₗ[R] FreeAlgebra R X`
induced by Mathlib's `star` operation on `FreeAlgebra R X`. -/
def reverseLinearEquiv : FreeAlgebra R X ≃ₗ[R] FreeAlgebra R X where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' r x := by
    dsimp only [RingHom.id_apply]
    rw [Algebra.smul_def, star_mul, star_algebraMap, ← Algebra.commutes, ← Algebra.smul_def]

@[simp, grind =]
theorem reverseLinearEquiv_apply (x : FreeAlgebra R X) :
    reverseLinearEquiv R X x = star x :=
  rfl

@[simp]
theorem reverseLinearEquiv_symm :
    (reverseLinearEquiv R X).symm = reverseLinearEquiv R X :=
  rfl

@[simp]
theorem reverseLinearEquiv_trans_self :
    (reverseLinearEquiv R X).trans (reverseLinearEquiv R X) = LinearEquiv.refl R _ := by
  ext x; exact star_star x

/-- Word-basis coordinates intertwine `star` on `FreeAlgebra R X` with word reversal `star` on
`FreeMonoid X`. -/
@[simp, grind =]
theorem coeff_star (w : FreeMonoid X) (x : FreeAlgebra R X) :
    coeff R w (star x) = coeff R (star w) x := by
  classical
  refine LinearMap.congr_fun (f := (coeff R w).comp (reverseLinearEquiv R X).toLinearMap)
    (g := coeff R (star w)) ((basisFreeMonoid R X).ext fun v ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, reverseLinearEquiv_apply,
    star_basisFreeMonoid, coeff_basisFreeMonoid]
  have heq : ((star v).toList = w.toList) ↔ (v.toList = (star w).toList) := by
    change v.toList.reverse = w.toList ↔ v.toList = w.toList.reverse
    exact ⟨fun h ↦ by rw [← h, List.reverse_reverse], fun h ↦ by rw [h, List.reverse_reverse]⟩
  simp [heq]

end WordCoordinates

/-! ### 2. Covariant functoriality along alphabet maps -/

section Functoriality

variable {R X Y Z : Type*} [CommSemiring R]

variable (R) in
/-- The functorial `R`-algebra homomorphism `FreeAlgebra R X →ₐ[R] FreeAlgebra R Y` induced by a
map of generator alphabets `f : X → Y`. -/
def map (f : X → Y) : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y :=
  lift R (ι R ∘ f)

theorem map_def (f : X → Y) :
    map R f = lift R (ι R ∘ f) :=
  rfl

@[simp, grind =]
theorem map_ι (f : X → Y) (x : X) :
    map R f (ι R x) = ι R (f x) :=
  lift_ι_apply _ x

@[simp]
theorem map_id :
    map R (id : X → X) = AlgHom.id R (FreeAlgebra R X) := by
  ext x; simp

/-- Functoriality of `FreeAlgebra.map` under composition of alphabet maps. -/
theorem map_comp (g : Y → Z) (f : X → Y) :
    (map R g).comp (map R f) = map R (g ∘ f) := by
  ext x; simp

@[simp, grind =]
theorem map_apply_map (g : Y → Z) (f : X → Y) (x : FreeAlgebra R X) :
    map R g (map R f x) = map R (g ∘ f) x :=
  AlgHom.congr_fun (map_comp g f) x

@[simp, grind =]
theorem map_list_prod_map_ι (f : X → Y) (l : List X) :
    map R f (l.map (ι R)).prod = ((l.map f).map (ι R)).prod := by
  rw [map_list_prod, List.map_map, List.map_map, map_def, ι_comp_lift]

/-- `FreeAlgebra.map R f` sends the word-basis vector `basisFreeMonoid R X w` to
`basisFreeMonoid R Y (FreeMonoid.map f w)`. -/
@[grind =]
theorem map_basisFreeMonoid (f : X → Y) (w : FreeMonoid X) :
    map R f (basisFreeMonoid R X w) = basisFreeMonoid R Y (FreeMonoid.map f w) := by
  simp

@[simp, grind =]
theorem star_map (f : X → Y) (x : FreeAlgebra R X) :
    star (map R f x) = map R f (star x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a => simp
  | mul u v ihu ihv => simp [ihu, ihv]
  | add u v ihu ihv => simp [ihu, ihv]

variable (R) in
/-- The `R`-algebra equivalence `FreeAlgebra R X ≃ₐ[R] FreeAlgebra R Y` induced by an equivalence
of generator alphabets `e : X ≃ Y`. -/
def mapEquiv (e : X ≃ Y) : FreeAlgebra R X ≃ₐ[R] FreeAlgebra R Y :=
  AlgEquiv.ofAlgHom (map R e) (map R e.symm)
    ((map_comp e e.symm).trans <| by rw [e.self_comp_symm, map_id])
    ((map_comp e.symm e).trans <| by rw [e.symm_comp_self, map_id])

theorem mapEquiv_def (e : X ≃ Y) :
    mapEquiv R e = AlgEquiv.ofAlgHom (map R e) (map R e.symm)
      ((map_comp e e.symm).trans <| by rw [e.self_comp_symm, map_id])
      ((map_comp e.symm e).trans <| by rw [e.symm_comp_self, map_id]) :=
  rfl

@[simp, grind =]
theorem mapEquiv_apply (e : X ≃ Y) (x : FreeAlgebra R X) :
    mapEquiv R e x = map R e x :=
  rfl

@[simp, grind =]
theorem mapEquiv_symm_apply (e : X ≃ Y) (y : FreeAlgebra R Y) :
    (mapEquiv R e).symm y = map R e.symm y :=
  rfl

@[simp]
theorem mapEquiv_refl :
    mapEquiv R (Equiv.refl X) = AlgEquiv.refl := by
  ext x; simp

@[simp]
theorem mapEquiv_trans (e₁ : X ≃ Y) (e₂ : Y ≃ Z) :
    (mapEquiv R e₁).trans (mapEquiv R e₂) = mapEquiv R (e₁.trans e₂) := by
  ext x; simp [Function.comp_def]

/-- Coordinates transform contravariantly along `FreeAlgebra.map` applied to an equivalence. -/
@[simp, grind =]
theorem coeff_map_equiv (e : X ≃ Y) (w : FreeMonoid Y) (x : FreeAlgebra R X) :
    coeff R w (map R e x) = coeff R (FreeMonoid.map e.symm w) x := by
  classical
  refine LinearMap.congr_fun (f := (coeff R w).comp (map R e).toLinearMap)
    (g := coeff R (FreeMonoid.map e.symm w)) ((basisFreeMonoid R X).ext fun v ↦ ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_basisFreeMonoid,
    coeff_basisFreeMonoid]
  have heq : ((FreeMonoid.map e v).toList = w.toList) =
      (v.toList = (FreeMonoid.map e.symm w).toList) := propext <| by
    simp only [FreeMonoid.toList_map]
    exact ⟨fun h ↦ by rw [← h, List.map_map]; simp [Function.comp_def],
      fun h ↦ by rw [h, List.map_map]; simp [Function.comp_def]⟩
  congr 1

end Functoriality

end FreeAlgebra
