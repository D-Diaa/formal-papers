module

public import Mathlib.RingTheory.DualNumber
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Scheme.Opens

import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus
import TauCeti.RingTheory.Length

/-!
# Coefficient Change, Prime Cycles, Geometric Multiplicities, and Fundamental Cycles

This module develops scalar extension of algebraic cycles, prime cycles of scheme points and
integral closed subschemes, geometric stalk multiplicities, fundamental cycles of locally
Noetherian schemes and closed subschemes, Fulton's principal closed subscheme identity
`[V(a)]_X = div(a)`, and non-reduced multiplicity-two witnesses over dual numbers:

1. **Coefficient change** (`Function.locallyFinsuppWithin.mapRangeAddMonoidHom`,
   `AlgebraicGeometry.AlgebraicCycle.changeCoeff`): postcomposition of locally finitely supported
   functions along `M →+ N` and scalar extension of cycles along `R →+* S`, with functoriality,
   injectivity, monotonicity, pushforward compatibility, and degree compatibility.
2. **Prime cycles and integral closed subschemes** (`AlgebraicGeometry.AlgebraicCycle.primeCycle`,
   `AlgebraicGeometry.AlgebraicCycle.ofIntegralSubscheme`): decidability-free singleton indicator
   cycles `[x]`, support, positivity, injectivity, pushforward, residue-degree evaluation,
   dimension-graded membership, and cycles `[V]_X = i_* [η_V]` of integral closed subschemes.
3. **Geometric multiplicity, fundamental cycle, and closed-subscheme cycle**
   (`AlgebraicGeometry.Scheme.geometricMultiplicity`,
   `AlgebraicGeometry.AlgebraicCycle.fundamentalCycle`,
   `AlgebraicGeometry.AlgebraicCycle.subschemeCycle`,
   `TauCeti.AlgebraicGeometry.Chow.subschemeChowClass`): intrinsic Artinian stalk length at
   codimension-zero points, exact `ℕ∞` cast agreement and positivity criteria on locally
   Noetherian schemes, multiplicity one in the reduced case, open-immersion invariance, local
   finiteness of codimension-zero points, fundamental cycles `[Z]` and `[V(I)]_X`, and
   pure-dimension Chow classes.
4. **Principal closed subscheme cycle equals principal cycle**
   (`AlgebraicGeometry.AlgebraicCycle.subschemeCycle_ofIdealTop_span_singleton`): `[V(a)]_X =
   div(a)` for nonzero `a ∈ Γ(X, ⊤)` on an integral locally Noetherian scheme `X` (Fulton,
   *Intersection Theory*, Lemma 1.5; Stacks Tag `02RN`).
5. **Non-reduced multiplicity-two witness over dual numbers**
   (`AlgebraicGeometry.Scheme.geometricMultiplicity_spec_dualNumber`,
   `AlgebraicGeometry.AlgebraicCycle.fundamentalCycle_spec_dualNumber`): `Spec(K[ε])` over a field
   `K` is a non-reduced one-point scheme with multiplicity `2` and `[Spec(K[ε])] = 2 [z_0] ≠ [z_0]`,
   contrasted with `[Spec(K)] = [s_0]`.

## Main declarations

- `Function.locallyFinsuppWithin.mapRangeAddMonoidHom`: postcomposition along `M →+ N`.
- `AlgebraicGeometry.AlgebraicCycle.changeCoeff`,
  `AlgebraicGeometry.AlgebraicCycle.changeCoeff_map`,
  `AlgebraicGeometry.AlgebraicCycle.degree_changeCoeff`: scalar extension of cycles and
  pushforward/degree compatibility.
- `AlgebraicGeometry.AlgebraicCycle.primeCycle`,
  `AlgebraicGeometry.AlgebraicCycle.ofIntegralSubscheme`: prime cycles and integral-subscheme
  cycles.
- `AlgebraicGeometry.Scheme.geometricMultiplicity`,
  `AlgebraicGeometry.Scheme.coe_geometricMultiplicity_of_coheight_eq_zero`: geometric stalk
  multiplicity and exact `ℕ∞` length agreement on locally Noetherian schemes.
- `AlgebraicGeometry.AlgebraicCycle.fundamentalCycle`,
  `AlgebraicGeometry.AlgebraicCycle.subschemeCycle`,
  `TauCeti.AlgebraicGeometry.Chow.subschemeChowClass`: fundamental cycles of schemes and closed
  subschemes and their pure-dimension Chow classes.
- `AlgebraicGeometry.AlgebraicCycle.subschemeCycle_ofIdealTop_span_singleton`: `[V(a)]_X = div(a)`.
- `AlgebraicGeometry.Scheme.geometricMultiplicity_spec_dualNumber`,
  `AlgebraicGeometry.AlgebraicCycle.fundamentalCycle_spec_dualNumber`: dual-number multiplicity-two
  witness.
-/

public section

open AlgebraicGeometry CategoryTheory Order Topology TopologicalSpace

universe u

/-! ### 1. Additive coefficient change on `Function.locallyFinsuppWithin` -/

namespace Function.locallyFinsuppWithin

section AddMonoid

variable {X : Type*} [TopologicalSpace X] {U : Set X}
variable {M N P : Type*} [AddMonoid M] [AddMonoid N] [AddMonoid P]

/-- Postcomposition with an additive monoid homomorphism `φ : M →+ N` as an additive monoid
homomorphism on functions with locally finite support within `U`. -/
def mapRangeAddMonoidHom (φ : M →+ N) :
    locallyFinsuppWithin U M →+ locallyFinsuppWithin U N where
  toFun := mapRange φ φ.map_zero
  map_zero' := by ext x; exact φ.map_zero
  map_add' c d := by ext x; exact φ.map_add (c x) (d x)

/-- Definitional unfolding of `locallyFinsuppWithin.mapRangeAddMonoidHom`. -/
lemma mapRangeAddMonoidHom_def (φ : M →+ N) (c : locallyFinsuppWithin U M) :
    mapRangeAddMonoidHom (U := U) φ c = c.mapRange φ φ.map_zero := (rfl)

@[simp, grind =]
lemma mapRangeAddMonoidHom_apply (φ : M →+ N) (c : locallyFinsuppWithin U M) (x : X) :
    mapRangeAddMonoidHom (U := U) φ c x = φ (c x) := (rfl)

@[simp]
lemma mapRangeAddMonoidHom_id :
    mapRangeAddMonoidHom (U := U) (AddMonoidHom.id M) =
      AddMonoidHom.id (locallyFinsuppWithin U M) := by ext c x; rfl

/-- Postcomposition with `AddMonoidHom.id M` fixes every locally finitely supported function. -/
lemma mapRangeAddMonoidHom_id_apply (c : locallyFinsuppWithin U M) :
    mapRangeAddMonoidHom (AddMonoidHom.id M) c = c := by simp

/-- `mapRangeAddMonoidHom` is functorial under composition of additive monoid homomorphisms. -/
lemma mapRangeAddMonoidHom_comp (ψ : N →+ P) (φ : M →+ N) :
    mapRangeAddMonoidHom (U := U) (ψ.comp φ) =
      (mapRangeAddMonoidHom ψ).comp (mapRangeAddMonoidHom φ) := by ext c x; rfl

/-- Pointwise form of functoriality for `mapRangeAddMonoidHom`. -/
lemma mapRangeAddMonoidHom_comp_apply (ψ : N →+ P) (φ : M →+ N)
    (c : locallyFinsuppWithin U M) :
    mapRangeAddMonoidHom (ψ.comp φ) c =
      mapRangeAddMonoidHom ψ (mapRangeAddMonoidHom φ c) := by ext x; rfl

/-- Postcomposition along `φ : M →+ N` can only shrink the support. -/
lemma support_mapRangeAddMonoidHom_subset (φ : M →+ N) (c : locallyFinsuppWithin U M) :
    (mapRangeAddMonoidHom φ c).support ⊆ c.support := c.support_mapRange_subset φ φ.map_zero

/-- Postcomposition along an injective `φ : M →+ N` preserves the support. -/
lemma support_mapRangeAddMonoidHom_of_injective {φ : M →+ N} (hφ : Function.Injective φ)
    (c : locallyFinsuppWithin U M) :
    (mapRangeAddMonoidHom φ c).support = c.support := by
  ext x; simp [Function.mem_support, map_eq_zero_iff φ hφ]

/-- Postcomposition on locally finitely supported functions preserves injectivity. -/
lemma mapRangeAddMonoidHom_injective {φ : M →+ N} (hφ : Function.Injective φ) :
    Function.Injective (mapRangeAddMonoidHom (U := U) φ) := fun _ _ h ↦ by
  ext x; exact hφ (DFunLike.congr_fun h x)

/-- Monotone additive monoid homomorphisms preserve pointwise inequalities. -/
@[gcongr]
lemma mapRangeAddMonoidHom_mono [Preorder M] [Preorder N] {φ : M →+ N} (hφ : Monotone φ)
    {c d : locallyFinsuppWithin U M} (hcd : c ≤ d) :
    mapRangeAddMonoidHom φ c ≤ mapRangeAddMonoidHom φ d := fun x ↦ hφ (hcd x)

end AddMonoid

end Function.locallyFinsuppWithin

/-! ### 2. Scalar extension, prime cycles, and cycles of integral closed subschemes -/

namespace AlgebraicGeometry.AlgebraicCycle

section ChangeCoeff

variable {X Y : Scheme.{u}} {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]

/-- Scalar extension (coefficient change) of algebraic cycles on `X` along `φ : R →+* S`, acting
pointwise by `(changeCoeff φ c) x = φ (c x)`. -/
def changeCoeff (φ : R →+* S) : AlgebraicCycle X R →+ AlgebraicCycle X S :=
  Function.locallyFinsuppWithin.mapRangeAddMonoidHom φ.toAddMonoidHom

/-- Definitional unfolding of `AlgebraicCycle.changeCoeff`. -/
lemma changeCoeff_def (φ : R →+* S) :
    changeCoeff (X := X) φ =
      Function.locallyFinsuppWithin.mapRangeAddMonoidHom φ.toAddMonoidHom := (rfl)

@[simp, grind =]
lemma changeCoeff_apply (φ : R →+* S) (c : AlgebraicCycle X R) (x : X) :
    changeCoeff φ c x = φ (c x) := (rfl)

/-- Coefficient change along the identity ring homomorphism is the identity on cycles. -/
@[simp]
lemma changeCoeff_id :
    changeCoeff (X := X) (RingHom.id R) = AddMonoidHom.id (AlgebraicCycle X R) := by ext c x; rfl

/-- Coefficient change along `RingHom.id R` fixes every cycle. -/
lemma changeCoeff_id_apply (c : AlgebraicCycle X R) : changeCoeff (RingHom.id R) c = c := by simp

/-- Coefficient change of cycles is covariantly functorial under composition of semiring maps. -/
lemma changeCoeff_comp (ψ : S →+* T) (φ : R →+* S) :
    changeCoeff (X := X) (ψ.comp φ) = (changeCoeff ψ).comp (changeCoeff φ) := by ext c x; rfl

/-- Pointwise form of functoriality for `AlgebraicCycle.changeCoeff`. -/
lemma changeCoeff_comp_apply (ψ : S →+* T) (φ : R →+* S) (c : AlgebraicCycle X R) :
    changeCoeff (ψ.comp φ) c = changeCoeff ψ (changeCoeff φ c) := by ext x; rfl

/-- Coefficient change along `φ : R →+* S` can only shrink the support of a cycle. -/
lemma support_changeCoeff_subset (φ : R →+* S) (c : AlgebraicCycle X R) :
    (changeCoeff φ c).support ⊆ c.support :=
  Function.locallyFinsuppWithin.support_mapRangeAddMonoidHom_subset φ.toAddMonoidHom c

/-- Coefficient change along an injective semiring homomorphism preserves cycle support. -/
lemma support_changeCoeff_of_injective {φ : R →+* S} (hφ : Function.Injective φ)
    (c : AlgebraicCycle X R) : (changeCoeff φ c).support = c.support :=
  Function.locallyFinsuppWithin.support_mapRangeAddMonoidHom_of_injective hφ c

/-- Coefficient change along an injective semiring homomorphism is injective on cycles. -/
lemma changeCoeff_injective {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (changeCoeff (X := X) φ) :=
  Function.locallyFinsuppWithin.mapRangeAddMonoidHom_injective hφ

/-- Coefficient change along a monotone semiring homomorphism preserves pointwise inequalities. -/
@[gcongr]
lemma changeCoeff_mono [Preorder R] [Preorder S] {φ : R →+* S} (hφ : Monotone φ)
    {c d : AlgebraicCycle X R} (hcd : c ≤ d) : changeCoeff φ c ≤ changeCoeff φ d :=
  Function.locallyFinsuppWithin.mapRangeAddMonoidHom_mono hφ hcd

/-- Over lattice-ordered coefficient semirings, a monotone semiring homomorphism induces a
monotone coefficient-change map on algebraic cycles. -/
lemma monotone_changeCoeff [Lattice R] [Lattice S] {φ : R →+* S} (hφ : Monotone φ) :
    Monotone (changeCoeff (X := X) φ) := fun _ _ hcd ↦ changeCoeff_mono hφ hcd

/-- Coefficient change commutes with weighted pushforward along any quasi-compact morphism. -/
lemma changeCoeff_map (f : X ⟶ Y) [QuasiCompact f] {N : Type*} [DecidableEq N]
    (wx : X → N) (wy : Y → N) (φ : R →+* S) (c : AlgebraicCycle X R) :
    changeCoeff φ (map f wx wy c) = map f wx wy (changeCoeff φ c) := by
  ext y; simp only [changeCoeff_apply, map, Function.locallyFinsupp.map_apply]
  have hfin : (f ⁻¹' {y} ∩ Function.support fun x ↦ c x * (mapCoeff f wx wy x : R)).Finite :=
    (finite_preimage_singleton_inter_support f c y).subset
      (Set.inter_subset_inter_right _ (Function.support_mul_subset_left _ _))
  change φ.toAddMonoidHom (∑ᶠ x ∈ f ⁻¹' {y}, c x * (mapCoeff f wx wy x : R)) = _
  rw [φ.toAddMonoidHom.map_finsum_mem' hfin]
  exact finsum_mem_congr rfl fun x _ ↦ by simp

/-- On a quasi-compact scheme, coefficient change commutes with the zero-cycle degree. -/
lemma degree_changeCoeff [CompactSpace X] (f : X ⟶ Y) (φ : R →+* S) (c : AlgebraicCycle X R) :
    degree f (changeCoeff φ c) = φ (degree f c) := by
  simp only [degree_apply, changeCoeff_apply]
  have hfin : (Function.support fun x : X ↦ f.residueDegree x • c x).Finite :=
    (Function.locallyFinsupp.finite_support c).subset fun x hx hc ↦ hx (by simp [hc])
  change _ = φ.toAddMonoidHom (∑ᶠ x, f.residueDegree x • c x)
  rw [eq_comm, φ.toAddMonoidHom.map_finsum hfin]
  exact finsum_congr fun x ↦ map_nsmul φ (f.residueDegree x) (c x)

end ChangeCoeff

section PrimeCycle

variable {X Y W : Scheme.{u}}

/-- The prime cycle `[x] ∈ Z(X)` associated to `x : X`, taking value `1` at `x` and `0` elsewhere,
defined without `[DecidableEq X]`. -/
noncomputable def primeCycle (x : X) : AlgebraicCycle X ℤ := by
  classical exact Function.locallyFinsuppWithin.single x 1

/-- Under `[DecidableEq X]`, `primeCycle x` coincides with `locallyFinsuppWithin.single x 1`. -/
lemma primeCycle_def [DecidableEq X] (x : X) :
    primeCycle x = Function.locallyFinsuppWithin.single x 1 := by
  ext z; unfold primeCycle; by_cases hz : z = x <;> simp [hz]

@[simp, grind =]
lemma primeCycle_apply_self (x : X) : primeCycle x x = 1 := by
  classical rw [primeCycle_def]; simp

/-- The prime cycle `[x]` vanishes at every point `z ≠ x`. -/
lemma primeCycle_apply_of_ne {x z : X} (hz : z ≠ x) : primeCycle x z = 0 := by
  classical rw [primeCycle_def]; simp [hz]

/-- Under `[DecidableEq X]`, `primeCycle x z` equals `1` if `z = x` and `0` otherwise. -/
lemma primeCycle_apply [DecidableEq X] (x z : X) :
    primeCycle x z = if z = x then 1 else 0 := by
  rw [primeCycle_def, Function.locallyFinsuppWithin.single_apply]

/-- The support of `[x]` is `{x}`. -/
@[simp]
lemma support_primeCycle (x : X) : (primeCycle x).support = {x} := by
  ext z; by_cases hz : z = x
  · subst hz; simp
  · simp [primeCycle_apply_of_ne hz, hz]

/-- Every prime cycle `[x]` is nonzero. -/
lemma primeCycle_ne_zero (x : X) : primeCycle x ≠ 0 := fun h ↦ by
  simpa using DFunLike.congr_fun h x

/-- Every prime cycle `[x]` is effective (`0 ≤ [x]`). -/
lemma primeCycle_nonneg (x : X) : 0 ≤ primeCycle x := fun z ↦ by
  by_cases hz : z = x
  · subst hz; simp
  · simp [primeCycle_apply_of_ne hz]

/-- Every prime cycle `[x]` is strictly positive in `Z(X)`. -/
lemma primeCycle_pos (x : X) : 0 < primeCycle x :=
  lt_of_le_of_ne (primeCycle_nonneg x) (primeCycle_ne_zero x).symm

/-- The prime-cycle map `x ↦ [x]` is injective. -/
lemma primeCycle_injective : Function.Injective (primeCycle (X := X)) := fun x _ h ↦ by
  by_contra hne
  have := DFunLike.congr_fun h x
  rw [primeCycle_apply_self, primeCycle_apply_of_ne hne] at this
  exact one_ne_zero this

@[simp]
lemma primeCycle_inj {x y : X} : primeCycle x = primeCycle y ↔ x = y := primeCycle_injective.eq_iff

/-- Weighted pushforward of `[x]` along a quasi-compact morphism scales `[f(x)]` by
`mapCoeff f wx wy x`. -/
lemma map_primeCycle (f : X ⟶ Y) [QuasiCompact f] {N : Type*} [DecidableEq N]
    (wx : X → N) (wy : Y → N) (x : X) :
    map f wx wy (primeCycle x) = (mapCoeff f wx wy x : ℤ) • primeCycle (f x) := by
  classical
  ext y; simp only [map, Function.locallyFinsupp.map_apply,
    Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = f x
  · subst hy
    have hsupp : (f ⁻¹' {f x} ∩
        Function.support fun z ↦ primeCycle x z * (mapCoeff f wx wy z : ℤ)) ⊆
          (({x} : Finset X) : Set X) := by
      rintro z ⟨_, hz⟩; rw [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hzx; exact hz (by simp [primeCycle_apply_of_ne hzx])
    rw [finsum_mem_eq_sum_of_subset _ hsupp (by simp), Finset.sum_singleton,
      primeCycle_apply_self, primeCycle_apply_self, one_mul, mul_one]
  · rw [primeCycle_apply_of_ne hy, mul_zero]
    exact finsum_mem_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rw [primeCycle_apply_of_ne (fun h ↦ hy (h ▸ hz).symm), zero_mul]

/-- Height-weighted pushforward along a closed immersion sends `[y]` to `[i(y)]`. -/
@[simp]
lemma map_height_primeCycle_of_isClosedImmersion (i : W ⟶ X) [IsClosedImmersion i] (y : W) :
    map i height height (primeCycle y) = primeCycle (i y) := by
  ext x; by_cases hx : x ∈ Set.range i
  · obtain ⟨w, rfl⟩ := hx; rw [map_height_apply_of_isClosedImmersion]
    by_cases hwy : w = y
    · subst hwy; simp
    · rw [primeCycle_apply_of_ne hwy,
        primeCycle_apply_of_ne (i.isClosedEmbedding.injective.ne hwy)]
  · rw [map_apply_eq_zero_of_notMem_range _ _ _ _ hx,
      primeCycle_apply_of_ne fun h ↦ hx ⟨y, h.symm⟩]

/-- On a quasi-compact scheme, `deg_f([x]) = [κ(x) : κ(f(x))]`. -/
@[simp]
lemma degree_primeCycle [CompactSpace X] (f : X ⟶ Y) (x : X) :
    degree f (primeCycle x) = (f.residueDegree x : ℤ) := by
  classical rw [primeCycle_def, degree_single, nsmul_one]

/-- `[x] ∈ Z_k(X)` if and only if `x` has specialization height `k`. -/
lemma primeCycle_mem_cyclesOfDimension_iff {x : X} {k : ℤ} :
    primeCycle x ∈ TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X k ↔
      x ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X k := by
  rw [TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff, support_primeCycle,
    Set.singleton_subset_iff]

end PrimeCycle

section IntegralSubscheme

variable {V X : Scheme.{u}}

/-- The cycle `[V]_X := i_* [η_V] ∈ Z(X)` of an integral closed subscheme `i : V ⟶ X`. -/
noncomputable def ofIntegralSubscheme (i : V ⟶ X) [IsClosedImmersion i] [IsIntegral V] :
    AlgebraicCycle X ℤ := map i height height (primeCycle (genericPoint V))

/-- Definitional unfolding of `AlgebraicCycle.ofIntegralSubscheme`. -/
lemma ofIntegralSubscheme_def (i : V ⟶ X) [IsClosedImmersion i] [IsIntegral V] :
    ofIntegralSubscheme i = map i height height (primeCycle (genericPoint V)) := (rfl)

/-- The cycle `[V]_X` of an integral closed subscheme `i : V ⟶ X` equals `[i(η_V)]`. -/
lemma ofIntegralSubscheme_eq_primeCycle (i : V ⟶ X) [IsClosedImmersion i] [IsIntegral V] :
    ofIntegralSubscheme i = primeCycle (i (genericPoint V)) :=
  map_height_primeCycle_of_isClosedImmersion i (genericPoint V)

@[simp]
lemma support_ofIntegralSubscheme (i : V ⟶ X) [IsClosedImmersion i] [IsIntegral V] :
    (ofIntegralSubscheme i).support = {i (genericPoint V)} := by
  rw [ofIntegralSubscheme_eq_primeCycle, support_primeCycle]

/-- The cycle `[V]_X` of an integral closed subscheme is strictly positive. -/
lemma ofIntegralSubscheme_pos (i : V ⟶ X) [IsClosedImmersion i] [IsIntegral V] :
    0 < ofIntegralSubscheme i := by rw [ofIntegralSubscheme_eq_primeCycle]; exact primeCycle_pos _

/-- The cycle of the reduced induced closed subscheme on `closure {x}` is `[x]`. -/
lemma ofIntegralSubscheme_vanishingIdeal_closure_singleton (x : X) :
    ofIntegralSubscheme
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι =
        primeCycle x := by
  rw [ofIntegralSubscheme_eq_primeCycle,
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton]

end IntegralSubscheme

end AlgebraicGeometry.AlgebraicCycle

/-! ### 3. Geometric multiplicity and local finiteness of codimension-zero points -/

namespace AlgebraicGeometry.Scheme

/-- Any closed subscheme cut out by a quasi-coherent ideal sheaf on a locally Noetherian scheme is
locally Noetherian. -/
instance IdealSheafData.instIsLocallyNoetherianSubscheme {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) : IsLocallyNoetherian I.subscheme :=
  LocallyOfFiniteType.isLocallyNoetherian I.subschemeι

section GeometricMultiplicity

/-- The geometric multiplicity `m_Z(x)` of a scheme `Z` at `x : Z`, equal to
`(Module.length 𝒪_{Z,x} 𝒪_{Z,x}).toNat` when `coheight x = 0` (and `length < ⊤`), and `0`
otherwise. -/
noncomputable def geometricMultiplicity (Z : Scheme.{u}) (x : Z) : ℕ := by
  classical
  exact if coheight x = 0 then (Module.length (Z.presheaf.stalk x) (Z.presheaf.stalk x)).toNat
    else 0

/-- Explicit formula for `Scheme.geometricMultiplicity` under `[Decidable (coheight x = 0)]`. -/
lemma geometricMultiplicity_def (Z : Scheme.{u}) (x : Z) [Decidable (coheight x = 0)] :
    Z.geometricMultiplicity x =
      if coheight x = 0 then (Module.length (Z.presheaf.stalk x) (Z.presheaf.stalk x)).toNat
      else 0 := by
  unfold geometricMultiplicity; by_cases hx : coheight x = 0 <;> simp [hx]

/-- At a codimension-zero point `x`, `m_Z(x)` is `(Module.length 𝒪_{Z,x} 𝒪_{Z,x}).toNat`. -/
lemma geometricMultiplicity_of_coheight_eq_zero {Z : Scheme.{u}} {x : Z} (hx : coheight x = 0) :
    Z.geometricMultiplicity x =
      (Module.length (Z.presheaf.stalk x) (Z.presheaf.stalk x)).toNat := by
  unfold geometricMultiplicity; simp [hx]

@[simp]
lemma geometricMultiplicity_of_coheight_ne_zero {Z : Scheme.{u}} {x : Z} (hx : coheight x ≠ 0) :
    Z.geometricMultiplicity x = 0 := by unfold geometricMultiplicity; simp [hx]

/-- If the stalk `𝒪_{Z,x}` has infinite length, `Z.geometricMultiplicity x` defaults to `0`. -/
lemma geometricMultiplicity_of_length_eq_top {Z : Scheme.{u}} {x : Z}
    (hlen : Module.length (Z.presheaf.stalk x) (Z.presheaf.stalk x) = ⊤) :
    Z.geometricMultiplicity x = 0 := by unfold geometricMultiplicity; simp [hlen]

/-- Every stalk `𝒪_{Z,x}` is nonzero and hence has strictly positive module length over itself. -/
theorem length_stalk_pos (Z : Scheme.{u}) (x : Z) :
    0 < Module.length (Z.presheaf.stalk x) (Z.presheaf.stalk x) := by
  rw [pos_iff_ne_zero, ne_eq, Module.length_eq_zero_iff]; exact not_subsingleton _

/-- Geometric multiplicity is invariant under open immersions. -/
lemma geometricMultiplicity_eq_of_isOpenImmersion {U Z : Scheme.{u}} (f : U ⟶ Z)
    [IsOpenImmersion f] (u : U) : Z.geometricMultiplicity (f u) = U.geometricMultiplicity u := by
  have hcoht : coheight (f u) = coheight u := coheight_eq_of_isOpenImmersion f
  by_cases hu : coheight u = 0
  · rw [geometricMultiplicity_of_coheight_eq_zero (hcoht.trans hu),
      geometricMultiplicity_of_coheight_eq_zero hu]
    let e := (asIso (f.stalkMap u)).commRingCatIsoToRingEquiv
    have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
    let lmap : Z.presheaf.stalk (f u) →ₛₗ[e.toRingHom] U.presheaf.stalk u :=
      { toFun := e, map_add' := e.map_add, map_smul' := e.map_mul }
    rw [LinearMap.length_eq_of_bijective lmap e.bijective]
  · rw [geometricMultiplicity_of_coheight_ne_zero (hcoht.symm ▸ hu),
      geometricMultiplicity_of_coheight_ne_zero hu]

/-- On a scheme with Noetherian underlying space, `{x | coheight x = 0}` is finite. -/
lemma finite_coheight_eq_zero_of_noetherianSpace (W : Scheme.{u}) [NoetherianSpace W] :
    {x : W | coheight x = 0}.Finite := by
  have hinj : Set.InjOn (fun x : W ↦ closure ({x} : Set W)) Set.univ := fun x _ y _ h ↦
    ((specializes_iff_closure_subset.mpr h.le).antisymm
      (specializes_iff_closure_subset.mpr h.ge)).eq.symm
  refine ((NoetherianSpace.finite_irreducibleComponents (α := W)).preimage
    (hinj.mono (Set.subset_univ _))).subset fun x hx ↦ ?_
  have hmax : IsMax x := coheight_eq_zero.mp hx
  refine ⟨isIrreducible_singleton.closure, fun T hT hxT ↦ ?_⟩
  have hTc : IsIrreducible (closure T) := hT.closure
  set η : W := hTc.genericPoint
  have hη : closure ({η} : Set W) = closure T := hTc.closure_genericPoint isClosed_closure
  have hxη : x ≤ η := specializes_iff_mem_closure.mpr
    (hη ▸ subset_closure (hxT (subset_closure (Set.mem_singleton x))))
  exact subset_closure.trans (hη.symm.subset.trans (specializes_iff_closure_subset.mp (hmax hxη)))

end GeometricMultiplicity

section LocallyNoetherian

variable {Z : Scheme.{u}} [IsLocallyNoetherian Z]

/-- At any codimension-zero point `x` of a locally Noetherian scheme `Z`, `𝒪_{Z,x}` is Artinian. -/
theorem isArtinianRing_stalk_of_coheight_eq_zero {x : Z} (hx : coheight x = 0) :
    IsArtinianRing (Z.presheaf.stalk x) := by
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hx]
  rfl

/-- At any codimension-zero point `x` of a locally Noetherian scheme `Z`, `𝒪_{Z,x}` has finite
module length over itself. -/
theorem length_stalk_lt_top_of_coheight_eq_zero {x : Z} (hx : coheight x = 0) :
    Module.length (Z.presheaf.stalk x) (Z.presheaf.stalk x) < ⊤ := by
  have := isArtinianRing_stalk_of_coheight_eq_zero hx
  exact lt_top_iff_ne_top.mpr (Module.length_ne_top_iff.mpr
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩))

/-- At any codimension-zero point `x` of a locally Noetherian scheme `Z`, `m_Z(x)` casts without
loss to `Module.length 𝒪_{Z,x} 𝒪_{Z,x}` in `ℕ∞`. -/
theorem coe_geometricMultiplicity_of_coheight_eq_zero {x : Z} (hx : coheight x = 0) :
    (Z.geometricMultiplicity x : ℕ∞) =
      Module.length (Z.presheaf.stalk x) (Z.presheaf.stalk x) := by
  rw [geometricMultiplicity_of_coheight_eq_zero hx]
  exact ENat.natCast_toNat (length_stalk_lt_top_of_coheight_eq_zero hx).ne

/-- On a locally Noetherian scheme, `m_Z(x) > 0` if and only if `coheight x = 0`. -/
@[simp]
theorem geometricMultiplicity_pos_iff {x : Z} :
    0 < Z.geometricMultiplicity x ↔ coheight x = 0 := by
  refine ⟨fun hpos ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hne; exact lt_irrefl 0 (geometricMultiplicity_of_coheight_ne_zero hne ▸ hpos)
  · have hlt := Z.length_stalk_pos x
    rw [← coe_geometricMultiplicity_of_coheight_eq_zero hx] at hlt
    exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hlt

/-- On a locally Noetherian scheme, `m_Z(x) = 0` if and only if `coheight x ≠ 0`. -/
@[simp]
theorem geometricMultiplicity_eq_zero_iff {x : Z} :
    Z.geometricMultiplicity x = 0 ↔ coheight x ≠ 0 := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, geometricMultiplicity_pos_iff, not_not]

/-- On a reduced locally Noetherian scheme, every codimension-zero point has multiplicity `1`. -/
theorem geometricMultiplicity_eq_one_of_coheight_eq_zero [IsReduced Z] {x : Z}
    (hx : coheight x = 0) : Z.geometricMultiplicity x = 1 := by
  have : IsArtinianRing (Z.presheaf.stalk x) := isArtinianRing_stalk_of_coheight_eq_zero hx
  set R := Z.presheaf.stalk x
  have hbot : IsLocalRing.maximalIdeal R = ⊥ := by
    rw [← Ring.KrullDimLE.nilradical_eq_maximalIdeal, nilradical_eq_zero, Ideal.zero_eq_bot]
  have hlen : Module.length R R = 1 := by
    rw [((Submodule.quotEquivOfEqBot (IsLocalRing.maximalIdeal R) hbot).symm).length_eq,
      Ideal.length_quotient_eq_one]
  have hcoe := coe_geometricMultiplicity_of_coheight_eq_zero hx
  rw [hlen] at hcoe; exact_mod_cast hcoe

/-- On a locally Noetherian scheme `Z`, `{x : Z | coheight x = 0}` is locally finite. -/
theorem exists_mem_nhds_finite_inter_coheight_eq_zero (z : Z) :
    ∃ t ∈ 𝓝 z, (t ∩ {x : Z | coheight x = 0}).Finite := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have : IsNoetherianRing Γ(Z, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace (Scheme.Opens.toScheme U) := noetherianSpace_of_isAffineOpen U hU
  refine ⟨U, U.isOpen.mem_nhds hzU,
    ((finite_coheight_eq_zero_of_noetherianSpace (Scheme.Opens.toScheme U)).image
      (Scheme.Opens.ι U)).subset ?_⟩
  rintro x ⟨hxU, hx0⟩
  obtain ⟨u, rfl⟩ : x ∈ Set.range (Scheme.Opens.ι U) := by rwa [Scheme.Opens.range_ι]
  exact ⟨u, (coheight_eq_of_isOpenImmersion (Scheme.Opens.ι U)).symm.trans hx0, rfl⟩

end LocallyNoetherian

end AlgebraicGeometry.Scheme

/-! ### 4. Fundamental cycle of a locally Noetherian scheme and closed-subscheme cycles -/

namespace AlgebraicGeometry.AlgebraicCycle

section FundamentalCycle

/-- The fundamental cycle `[Z] ∈ Z(Z)` of a locally Noetherian scheme `Z` (Stacks Tag `02QS`,
Fulton, *Intersection Theory*, §1.5). -/
noncomputable def fundamentalCycle (Z : Scheme.{u}) [IsLocallyNoetherian Z] :
    AlgebraicCycle Z ℤ where
  toFun x := (Z.geometricMultiplicity x : ℤ)
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' z _ := by
    obtain ⟨t, ht, hfin⟩ := Z.exists_mem_nhds_finite_inter_coheight_eq_zero z
    refine ⟨t, ht, hfin.subset fun x ⟨hxt, hxsupp⟩ ↦ ⟨hxt, ?_⟩⟩
    rwa [Function.mem_support, ne_eq, Int.natCast_eq_zero,
      Scheme.geometricMultiplicity_eq_zero_iff, not_not] at hxsupp

/-- Definitional unfolding of `AlgebraicCycle.fundamentalCycle` as a function `Z → ℤ`. -/
lemma fundamentalCycle_def (Z : Scheme.{u}) [IsLocallyNoetherian Z] :
    (fundamentalCycle Z : Z → ℤ) = fun x ↦ (Z.geometricMultiplicity x : ℤ) := (rfl)

@[simp, grind =]
lemma fundamentalCycle_apply (Z : Scheme.{u}) [IsLocallyNoetherian Z] (x : Z) :
    fundamentalCycle Z x = (Z.geometricMultiplicity x : ℤ) := (rfl)

/-- The support of `[Z]` consists precisely of the codimension-zero points of `Z`. -/
@[simp]
theorem support_fundamentalCycle (Z : Scheme.{u}) [IsLocallyNoetherian Z] :
    (fundamentalCycle Z).support = {x : Z | coheight x = 0} := by
  ext x; rw [Function.mem_support, fundamentalCycle_apply, ne_eq, Int.natCast_eq_zero,
    Scheme.geometricMultiplicity_eq_zero_iff, not_not]; rfl

/-- The fundamental cycle `[Z]` is effective (`0 ≤ [Z]`). -/
theorem fundamentalCycle_nonneg (Z : Scheme.{u}) [IsLocallyNoetherian Z] :
    0 ≤ fundamentalCycle Z := fun x ↦ Int.natCast_nonneg (Z.geometricMultiplicity x)

@[simp]
theorem fundamentalCycle_of_isEmpty (Z : Scheme.{u}) [IsLocallyNoetherian Z] [IsEmpty Z] :
    fundamentalCycle Z = 0 := by ext x; exact isEmptyElim x

/-- The fundamental cycle `[Z]` vanishes if and only if `Z` is empty. -/
theorem fundamentalCycle_eq_zero_iff (Z : Scheme.{u}) [IsLocallyNoetherian Z] :
    fundamentalCycle Z = 0 ↔ IsEmpty Z := by
  refine ⟨fun h0 ↦ ⟨fun z ↦ ?_⟩, fun _ ↦ fundamentalCycle_of_isEmpty Z⟩
  set S : Set ℕ∞ := coheight '' {y : Z | z ≤ y}
  obtain ⟨_, ⟨ξ, hξz, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := ℕ∞)).has_min S ⟨coheight z, z, show z ≤ z from le_rfl, rfl⟩
  have hmax : IsMax ξ := fun y hξy ↦ by
    by_contra hyξ
    exact hmin (coheight y) ⟨y, hξz.trans hξy, rfl⟩
      (coheight_strictAnti ⟨hξy, hyξ⟩ (TauCeti.AlgebraicGeometry.Scheme.coheight_lt_top y))
  have hpos : 0 < Z.geometricMultiplicity ξ :=
    Scheme.geometricMultiplicity_pos_iff.mpr (coheight_eq_zero.mpr hmax)
  have happ := DFunLike.congr_fun h0 ξ
  rw [fundamentalCycle_apply, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
    Int.natCast_eq_zero] at happ
  exact hpos.ne' happ

/-- On an integral locally Noetherian scheme `Z`, `[Z] = [η_Z]`. -/
@[simp]
theorem fundamentalCycle_eq_primeCycle_of_isIntegral (Z : Scheme.{u}) [IsIntegral Z]
    [IsLocallyNoetherian Z] : fundamentalCycle Z = primeCycle (genericPoint Z) := by
  ext x; rw [fundamentalCycle_apply]
  by_cases hx : x = genericPoint Z
  · subst hx
    rw [Scheme.geometricMultiplicity_eq_one_of_coheight_eq_zero
      (coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint),
      primeCycle_apply_self, Nat.cast_one]
  · have hne0 : coheight x ≠ 0 := by
      rwa [ne_eq, coheight_eq_zero, TauCeti.AlgebraicGeometry.Scheme.isMax_iff_eq_genericPoint]
    rw [Scheme.geometricMultiplicity_of_coheight_ne_zero hne0, primeCycle_apply_of_ne hx,
      Nat.cast_zero]

/-- Height-weighted pushforward along an isomorphism transports fundamental cycles. -/
theorem map_height_fundamentalCycle_of_isIso {Z Z' : Scheme.{u}} [IsLocallyNoetherian Z]
    [IsLocallyNoetherian Z'] (e : Z ⟶ Z') [IsIso e] :
    map e height height (fundamentalCycle Z) = fundamentalCycle Z' := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  rw [map_height_apply_of_isClosedImmersion, fundamentalCycle_apply, fundamentalCycle_apply,
    Scheme.geometricMultiplicity_eq_of_isOpenImmersion e x]

end FundamentalCycle

section SubschemeCycle

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The cycle `[V(I)]_X := (ι_I)_* [V(I)] ∈ Z(X)` of the closed subscheme cut out by
`I : X.IdealSheafData`. -/
noncomputable def subschemeCycle (I : X.IdealSheafData) : AlgebraicCycle X ℤ :=
  map I.subschemeι height height (fundamentalCycle I.subscheme)

/-- Definitional unfolding of `AlgebraicCycle.subschemeCycle`. -/
lemma subschemeCycle_def (I : X.IdealSheafData) :
    subschemeCycle I = map I.subschemeι height height (fundamentalCycle I.subscheme) := (rfl)

@[simp]
lemma subschemeCycle_apply_subschemeι (I : X.IdealSheafData) (y : I.subscheme) :
    subschemeCycle I (I.subschemeι y) = (I.subscheme.geometricMultiplicity y : ℤ) := by
  rw [subschemeCycle_def, map_height_apply_of_isClosedImmersion, fundamentalCycle_apply]

/-- The closed-subscheme cycle `[V(I)]_X` vanishes outside `supp(I)`. -/
lemma subschemeCycle_apply_of_notMem_support (I : X.IdealSheafData) {x : X}
    (hx : x ∉ (I.support : Set X)) : subschemeCycle I x = 0 := by
  rw [subschemeCycle_def]
  exact map_apply_eq_zero_of_notMem_range _ _ _ _ (by rwa [I.range_subschemeι])

/-- The support of `[V(I)]_X` is contained in `supp(I) ⊆ X`. -/
theorem support_subschemeCycle_subset (I : X.IdealSheafData) :
    (subschemeCycle I).support ⊆ (I.support : Set X) := by
  rw [subschemeCycle_def, ← I.range_subschemeι]; exact support_map_subset_range _ _ _ _

/-- Every closed-subscheme cycle `[V(I)]_X` is effective (`0 ≤ [V(I)]_X`). -/
theorem subschemeCycle_nonneg (I : X.IdealSheafData) : 0 ≤ subschemeCycle I := fun x ↦ by
  by_cases hx : x ∈ Set.range I.subschemeι
  · obtain ⟨y, rfl⟩ := hx; rw [subschemeCycle_apply_subschemeι]; exact Int.natCast_nonneg _
  · rw [I.range_subschemeι] at hx; rw [subschemeCycle_apply_of_notMem_support I hx]; rfl

/-- `[V(𝒪_X)]_X = 0`. -/
@[simp]
theorem subschemeCycle_top : subschemeCycle (⊤ : X.IdealSheafData) = 0 := by
  ext x; exact subschemeCycle_apply_of_notMem_support ⊤ (by simp)

/-- `[V(0)]_X = [X]`. -/
@[simp]
theorem subschemeCycle_bot : subschemeCycle (⊥ : X.IdealSheafData) = fundamentalCycle X := by
  rw [subschemeCycle_def]; exact map_height_fundamentalCycle_of_isIso _

/-- `[V(I_{closure {x}})]_X = [x]`. -/
@[simp]
theorem subschemeCycle_vanishingIdeal_closure_singleton (x : X) :
    subschemeCycle (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩) =
      primeCycle x := by
  rw [subschemeCycle_def, fundamentalCycle_eq_primeCycle_of_isIntegral,
    map_height_primeCycle_of_isClosedImmersion,
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton]

/-- If every codimension-zero point of `V(I)` has specialization height `k`, then `[V(I)]_X` lies
in `Z_k(X)`. -/
theorem subschemeCycle_mem_cyclesOfDimension {I : X.IdealSheafData} {k : ℤ}
    (hI : ∀ y : I.subscheme, coheight y = 0 →
      y ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension I.subscheme k) :
    subschemeCycle I ∈ TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X k := by
  rw [TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff, subschemeCycle_def,
    support_map_height_of_isClosedImmersion, support_fundamentalCycle]
  rintro _ ⟨y, hy, rfl⟩; have hyk := hI y hy
  rwa [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height,
    ← TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension]

end SubschemeCycle

end AlgebraicGeometry.AlgebraicCycle

namespace TauCeti.AlgebraicGeometry.Chow

/-- The canonical Chow class in `CH_k(X)` of a closed subscheme `V(I) ⊆ X` whose codimension-zero
points all have specialization height `k`. -/
noncomputable def subschemeChowClass {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) {k : ℤ}
    (hI : ∀ y : I.subscheme, coheight y = 0 → y ∈ pointsOfDimension I.subscheme k) :
    ChowGroup X k :=
  cycleClass ⟨AlgebraicCycle.subschemeCycle I,
    AlgebraicCycle.subschemeCycle_mem_cyclesOfDimension hI⟩

/-- Definitional unfolding of `Chow.subschemeChowClass`. -/
lemma subschemeChowClass_def {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) {k : ℤ}
    (hI : ∀ y : I.subscheme, coheight y = 0 → y ∈ pointsOfDimension I.subscheme k) :
    subschemeChowClass I hI =
      cycleClass ⟨AlgebraicCycle.subschemeCycle I,
        AlgebraicCycle.subschemeCycle_mem_cyclesOfDimension hI⟩ := (rfl)

@[simp]
lemma subschemeChowClass_top {X : Scheme.{u}} [IsLocallyNoetherian X] {k : ℤ}
    (hI : ∀ y : (⊤ : X.IdealSheafData).subscheme, coheight y = 0 →
      y ∈ pointsOfDimension (⊤ : X.IdealSheafData).subscheme k) :
    subschemeChowClass (⊤ : X.IdealSheafData) hI = 0 := by
  rw [subschemeChowClass_def, cycleClass_eq_zero_iff]
  convert (RatEquiv X k).zero_mem
  ext x; exact DFunLike.congr_fun AlgebraicCycle.subschemeCycle_top x

end TauCeti.AlgebraicGeometry.Chow

/-! ### 5. Principal closed subscheme cycle equals principal cycle (`[V(a)]_X = div(a)`) -/

namespace AlgebraicGeometry.AlgebraicCycle

section PrincipalSubscheme

private lemma ker_subschemeι_stalkMap {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (y : I.subscheme) (hyU : I.subschemeι y ∈ U) :
    RingHom.ker (I.subschemeι.stalkMap y).hom =
      (I.ideal ⟨U, hU⟩).map (X.presheaf.germ U (I.subschemeι y) hyU).hom := by
  have hV : IsAffineOpen (I.subschemeι ⁻¹ᵁ U) := hU.preimage I.subschemeι
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨I.subschemeι y, hyU⟩
  let _ : Algebra Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) (I.subscheme.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk I.subscheme.presheaf ⟨y, hyU⟩
  have := hU.isLocalization_stalk ⟨I.subschemeι y, hyU⟩
  have := hV.isLocalization_stalk ⟨y, hyU⟩
  set φ := (I.subschemeι.app U).hom
  have hsurj : Function.Surjective φ := I.subschemeι_app_surjective ⟨U, hU⟩
  have hkerφ : RingHom.ker φ = I.ideal ⟨U, hU⟩ := I.ker_subschemeι_app ⟨U, hU⟩
  set PX := (hU.primeIdealOf ⟨I.subschemeι y, hyU⟩).asIdeal
  set PZ := (hV.primeIdealOf ⟨y, hyU⟩).asIdeal
  have hcomm (r : Γ(X, U)) : (I.subschemeι.stalkMap y) (algebraMap Γ(X, U) _ r) =
      algebraMap Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) _ (φ r) :=
    Scheme.Hom.germ_stalkMap_apply I.subschemeι U y hyU r
  have hcomap : PZ.comap φ = PX := by
    ext r
    have h1 :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk (I.subschemeι y)) PX r).not
    have h2 :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (I.subscheme.presheaf.stalk y) PZ (φ r)).not
    rw [Ideal.mem_comap, ← not_not (a := φ r ∈ PZ), ← Ideal.mem_primeCompl_iff, ← h2,
      ← hcomm r, isUnit_map_iff (I.subschemeι.stalkMap y).hom, h1, Ideal.mem_primeCompl_iff,
      not_not]
  refine le_antisymm ?_ ?_
  · intro z hz; rw [RingHom.mem_ker] at hz
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj PX.primeCompl z
    have hrs' : z * algebraMap Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) s =
        algebraMap Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) r := hrs
    have h0 : algebraMap _ (I.subscheme.presheaf.stalk y) (φ r) = 0 := by
      have := congrArg (I.subschemeι.stalkMap y).hom hrs'
      rw [map_mul, hz, zero_mul, hcomm] at this; exact this.symm
    obtain ⟨⟨t', ht'⟩, ht'r⟩ :=
      (IsLocalization.map_eq_zero_iff PZ.primeCompl (I.subscheme.presheaf.stalk y) (φ r)).mp h0
    obtain ⟨t, rfl⟩ := hsurj t'
    have htPX : t ∈ PX.primeCompl := by
      rw [Ideal.mem_primeCompl_iff, ← hcomap, Ideal.mem_comap]; exact ht'
    have htrI : t * r ∈ I.ideal ⟨U, hU⟩ := by rw [← hkerφ, RingHom.mem_ker, map_mul]; exact ht'r
    have hsU : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) s) :=
      IsLocalization.map_units _ s
    have htU : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) t) :=
      IsLocalization.map_units _ (⟨t, htPX⟩ : PX.primeCompl)
    have hz_eq : algebraMap Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) (t * r) =
        algebraMap Γ(X, U) _ (t * s) * z := by rw [map_mul, map_mul, ← hrs']; ring
    obtain ⟨u, hu⟩ := htU.mul hsU
    have hmul : algebraMap Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) (t * s) = ↑u := by
      rw [map_mul]; exact hu.symm
    rw [hmul] at hz_eq
    rw [show z = ↑u⁻¹ * algebraMap Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) (t * r) by
      rw [hz_eq, Units.inv_mul_cancel_left]]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ htrI)
  · rw [Ideal.map_le_iff_le_comap]; intro r hr
    have hφr : φ r = 0 := RingHom.mem_ker.mp (hkerφ.symm ▸ hr)
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (I.subschemeι.stalkMap y) (algebraMap Γ(X, U) _ r) = 0
    rw [hcomm r, hφr, map_zero]

/-- On an integral scheme `X`, a nonzero global section `a ∈ Γ(X, ⊤)` maps to a nonzero element of
`K(X)`. -/
theorem germToFunctionField_top_ne_zero {X : Scheme.{u}} [IsIntegral X] {a : Γ(X, ⊤)}
    (ha : a ≠ 0) : X.germToFunctionField ⊤ a ≠ 0 :=
  (map_ne_zero_iff (X.germToFunctionField ⊤).hom (X.germToFunctionField_injective ⊤)).mpr ha

/-- **Fulton's Principal Subscheme Cycle Lemma (Stacks Tag `02RN`).** For any nonzero global
section `a ∈ Γ(X, ⊤)` on a locally Noetherian integral scheme `X`, `[V(a)]_X = div(r_a)`. -/
theorem subschemeCycle_ofIdealTop_span_singleton {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {a : Γ(X, ⊤)} (ha : a ≠ 0) :
    subschemeCycle (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})) =
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div
        (Units.mk0 (X.germToFunctionField ⊤ a) (germToFunctionField_top_ne_zero ha)) := by
  let I : X.IdealSheafData := Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})
  have hsupp : (I.support : Set X) = X.zeroLocus (U := ⊤) {a} := by
    rw [Scheme.IdealSheafData.coe_support_ofIdealTop, X.zeroLocus_span]
  ext x; rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply, Units.val_mk0]
  by_cases hx : x ∈ (I.support : Set X)
  · obtain ⟨y, rfl⟩ : x ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
    rw [subschemeCycle_apply_subschemeι]
    have hcoht_iff : coheight y = 0 ↔ coheight (I.subschemeι y) = 1 := by
      rw [coheight_eq_zero]
      have hle : ∀ y₁ y₂ : I.subscheme, y₁ ≤ y₂ ↔ I.subschemeι y₁ ≤ I.subschemeι y₂ :=
        fun _ _ ↦ I.subschemeι.isClosedEmbedding.isInducing.specializes_iff.symm
      have hmax_iff : IsMax y ↔ Maximal (· ∈ X.zeroLocus (U := ⊤) {a}) (I.subschemeι y) := by
        refine ⟨fun hy ↦ ⟨hsupp ▸ hx, fun z hz hyz ↦ ?_⟩, fun hy y' hyy' ↦ ?_⟩
        · obtain ⟨y', rfl⟩ : z ∈ Set.range I.subschemeι := by
            rw [I.range_subschemeι, hsupp]; exact hz
          exact (hle y' y).mp (hy ((hle y y').mpr hyz))
        · have hy'_mem : I.subschemeι y' ∈ X.zeroLocus (U := ⊤) {a} := by
            rw [← hsupp, ← I.range_subschemeι]; exact Set.mem_range_self y'
          exact (hle y' y).mpr (hy.2 hy'_mem ((hle y y').mp hyy'))
      rw [hmax_iff, TauCeti.AlgebraicGeometry.Scheme.maximal_mem_zeroLocus_iff ha]
      exact and_iff_right (hsupp ▸ hx)
    by_cases hx1 : coheight (I.subschemeι y) = 1
    · rw [Scheme.geometricMultiplicity_of_coheight_eq_zero (hcoht_iff.mpr hx1)]
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (I.subschemeι y)) isOpen_univ
      let R := X.presheaf.stalk (I.subschemeι y)
      let S := I.subscheme.presheaf.stalk y
      let ax : R := X.presheaf.germ ⊤ (I.subschemeι y) trivial a
      have hker : RingHom.ker (I.subschemeι.stalkMap y).hom = Ideal.span {ax} := by
        rw [ker_subschemeι_stalkMap I hU y hxU, Scheme.IdealSheafData.ofIdealTop_ideal,
          Ideal.map_map, ← CommRingCat.hom_comp,
          X.presheaf.germ_res (homOfLE le_top) (I.subschemeι y) hxU, Ideal.map_span,
          Set.image_singleton]
      have hsurj : Function.Surjective (I.subschemeι.stalkMap y).hom :=
        I.subschemeι.stalkMap_surjective y
      have : RingHomSurjective (I.subschemeι.stalkMap y).hom := ⟨hsurj⟩
      let eRing : R ⧸ RingHom.ker (I.subschemeι.stalkMap y).hom ≃+* S :=
        RingHom.quotientKerEquivOfSurjective hsurj
      let lmap : (R ⧸ RingHom.ker (I.subschemeι.stalkMap y).hom) →ₛₗ[(I.subschemeι.stalkMap y).hom]
          S :=
        { toFun := eRing, map_add' := eRing.map_add,
          map_smul' := fun r q ↦ by
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
            change eRing (Ideal.Quotient.mk _ (r * b)) = _; rw [map_mul, map_mul]; rfl }
      have hlen : Module.length S S = Module.length R (R ⧸ Ideal.span {ax}) := by
        rw [← LinearMap.length_eq_of_bijective lmap eRing.bijective, hker]
      have hax_ne : ax ≠ 0 := fun h ↦
        ha (germ_injective_of_isIntegral X (U := ⊤) (I.subschemeι y) trivial
          (h.trans (map_zero _).symm))
      have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx1.le
      have hax_nzd : ax ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hax_ne
      rw [eq_comm, Scheme.ord_eq_iff hx1 (germToFunctionField_top_ne_zero ha), Scheme.ordHom,
        ← X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := I.subschemeι y) trivial,
        Ring.ordFrac_eq_ord R,
        ← Ring.ordMonoidWithZeroHom_eq_ordMonoidHom ⟨ax, hax_nzd⟩]
      refine congrArg (fun n : ℤ ↦ (WithZero.coe (Multiplicative.ofAdd n))) ?_
      rw [show (Ring.ordMonoidHom ⟨ax, hax_nzd⟩).toAdd = (Ring.ord R ax).toNat from rfl,
        Ring.ord, ← hlen]
    · rw [Scheme.geometricMultiplicity_of_coheight_ne_zero (mt hcoht_iff.mp hx1), Nat.cast_zero,
        Scheme.ord_eq_zero_of_coheight_neq_one hx1]
  · rw [subschemeCycle_apply_of_notMem_support I hx]
    by_cases hx1 : coheight x = 1
    · have hx_open : x ∈ X.basicOpen a := by
        rwa [hsupp, Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe, not_not] at hx
      exact ((TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_eq_zero_iff
        ha (x := x) trivial hx1).mpr hx_open).symm
    · exact (Scheme.ord_eq_zero_of_coheight_neq_one hx1 _).symm

end PrincipalSubscheme

end AlgebraicGeometry.AlgebraicCycle

/-! ### 6. Non-reduced multiplicity-two witness on `Spec(K[ε])` and reduced contrast -/

namespace AlgebraicGeometry.Scheme

/-- Over any field `K`, the spectrum `Spec(K[ε])` of the dual numbers has a unique point. -/
instance instUniqueSpecDualNumber (K : Type u) [Field K] :
    Unique (Spec (.of (DualNumber K))) :=
  inferInstanceAs (Unique (PrimeSpectrum (DualNumber K)))

/-- Over any field `K`, `Spec(K[ε])` is not reduced because `ε ≠ 0` satisfies `ε ^ 2 = 0`. -/
theorem not_isReduced_spec_dualNumber (K : Type u) [Field K] :
    ¬ IsReduced (Spec (.of (DualNumber K))) := by
  rw [affine_isReduced_iff]; exact DualNumber.not_isReduced

/-- Over any field `K`, the unique point of `Spec(K[ε])` has geometric multiplicity `2`. -/
@[simp]
theorem geometricMultiplicity_spec_dualNumber (K : Type u) [Field K] :
    (Spec (.of (DualNumber K))).geometricMultiplicity default = 2 := by
  have hcoht : coheight (default : Spec (.of (DualNumber K))) = 0 :=
    coheight_eq_zero.mpr fun y _ ↦ (Subsingleton.elim y default).le
  rw [geometricMultiplicity_of_coheight_eq_zero hcoht]
  set R := DualNumber K
  set I : Submodule R R := Ideal.span {DualNumber.eps}
  have hmax : (I : Ideal R) = IsLocalRing.maximalIdeal R :=
    DualNumber.maximalIdeal_eq_span_singleton_eps.symm
  have hlenQ : Module.length R (R ⧸ I) = 1 := by
    rw [hmax, Ideal.length_quotient_eq_one]
  let f : R →ₗ[R] R := LinearMap.toSpanSingleton R R DualNumber.eps
  have hran : LinearMap.range f = I := (LinearMap.span_singleton_eq_range R R DualNumber.eps).symm
  have hker : LinearMap.ker f = I := by
    ext x; exact (TauCeti.dualNumber_mul_eps_exact x).trans (SetLike.ext_iff.mp hran x)
  have hlenI : Module.length R I = 1 := by
    rw [← hran, ← (LinearMap.quotKerEquivRange f).length_eq, hker, hlenQ]
  have hlenR : Module.length R R = 2 := by
    have hexact := Module.length_eq_add_of_exact _ _
      (LinearMap.ker I.mkQ).injective_subtype (Submodule.mkQ_surjective I)
      (LinearMap.exact_subtype_ker_map I.mkQ)
    rw [Submodule.ker_mkQ I, hlenI, hlenQ] at hexact; exact hexact
  let p : PrimeSpectrum R := default
  have hp : p.asIdeal = IsLocalRing.maximalIdeal R :=
    Ring.KrullDimLE.eq_maximalIdeal_of_isPrime p.asIdeal
  have hu : p.asIdeal.primeCompl ≤ IsUnit.submonoid R := fun s hs ↦
    not_not.mp ((IsLocalRing.mem_maximalIdeal s).not.mp (hp ▸ hs))
  let eStalk : R ≃+* (Spec (.of R)).presheaf.stalk (default : Spec (.of R)) :=
    (IsLocalization.atUnits R p.asIdeal.primeCompl hu).toRingEquiv.trans
      (Spec.stalkIso (.of R) p).commRingCatIsoToRingEquiv.symm
  have : RingHomSurjective eStalk.toRingHom := ⟨eStalk.surjective⟩
  let lmap : R →ₛₗ[eStalk.toRingHom] (Spec (.of R)).presheaf.stalk (default : Spec (.of R)) :=
    { toFun := eStalk, map_add' := eStalk.map_add, map_smul' := eStalk.map_mul }
  rw [← LinearMap.length_eq_of_bijective lmap eStalk.bijective, hlenR]; rfl

/-- Over any field `K`, the unique point of `Spec(K)` has geometric multiplicity `1`. -/
@[simp]
theorem geometricMultiplicity_spec_field (K : Type u) [Field K] :
    (Spec (.of K)).geometricMultiplicity default = 1 :=
  geometricMultiplicity_eq_one_of_coheight_eq_zero
    (coheight_eq_zero.mpr fun y _ ↦ (Subsingleton.elim y default).le)

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.AlgebraicCycle

/-- Over any field `K`, `[Spec(K[ε])] = 2 [z_0]` at the unique point `z_0 = default`. -/
@[simp]
theorem fundamentalCycle_spec_dualNumber (K : Type u) [Field K] :
    fundamentalCycle (Spec (.of (DualNumber K))) = (2 : ℤ) • primeCycle default := by
  ext x; rw [Unique.eq_default x, fundamentalCycle_apply,
    Scheme.geometricMultiplicity_spec_dualNumber, Function.locallyFinsuppWithin.coe_zsmul,
    Pi.smul_apply, primeCycle_apply_self, smul_eq_mul, mul_one]; rfl

/-- Over any field `K`, `[Spec(K[ε])] ≠ [z_0]`, witnessing that nilpotents strictly increase
fundamental-cycle multiplicities. -/
theorem fundamentalCycle_spec_dualNumber_ne_primeCycle (K : Type u) [Field K] :
    fundamentalCycle (Spec (.of (DualNumber K))) ≠ primeCycle default := by
  intro h; have happ := DFunLike.congr_fun h default
  rw [fundamentalCycle_apply, Scheme.geometricMultiplicity_spec_dualNumber,
    primeCycle_apply_self] at happ; omega

/-- Over any field `K`, `[Spec(K)] = [s_0]` at the unique point `s_0 = default`. -/
theorem fundamentalCycle_spec_field (K : Type u) [Field K] :
    fundamentalCycle (Spec (.of K)) = primeCycle default := by
  rw [fundamentalCycle_eq_primeCycle_of_isIntegral, Unique.eq_default (genericPoint _)]

end AlgebraicGeometry.AlgebraicCycle
