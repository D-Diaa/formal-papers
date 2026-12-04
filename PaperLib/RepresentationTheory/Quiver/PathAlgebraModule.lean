module

public import PaperLib.CategoryTheory.Abelian.LocallyNoetherian
public import PaperLib.CategoryTheory.Abelian.ObjectLength.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Data.ZMod.Basic
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.Basic

import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths

/-!
# Quiver Representations over Arbitrary Associative Unital Rings and Path-Algebra Modules

For an arbitrary associative unital ring `A` (possibly noncommutative) and a quiver `Q` with a
finite set of vertices (`[Finite Q]`), `TauCeti.pathAlgebra A Q` carries a unital ring structure
whose unit `1 = ∑ v, eᵥ` is the sum of the vertex idempotents. This module develops:

1. **The coefficient ring homomorphism `TauCeti.PathAlgebra.coeffRingHom`**:
   `r ↦ r • (1 : pathAlgebra A Q)` is a unital ring homomorphism `A →+* pathAlgebra A Q` even when
   `A` is noncommutative; every scalar image commutes with every basis path `ofPath x` and every
   vertex idempotent `vertexIdempotent A v`, agrees with `algebraMap A (pathAlgebra A Q)` over a
   commutative semiring, and is injective whenever `Q` is nonempty.
2. **The ring-level equivalence `TauCeti.quiverRepRingEquivalence`**:
   For any `[Ring A]`, `[Quiver.{w} Q]`, and `[Finite Q]` (including empty vertex sets and
   subsingleton rings), an explicit additive equivalence of categories
   `TauCeti.QuiverRep.{u, v, w, t} A Q ≌ ModuleCat.{t} (TauCeti.pathAlgebra A Q)` sending a left
   `A[Q]`-module `N` to the representation `v ↦ {x : N | eᵥ • x = x}` (with `A`-action restricted
   along `coeffRingHom`) and a representation `M` to the shrunk direct sum `⨁ v : Q, M.obj v`,
   together with explicit `@[simp]` object/morphism characterizations, `Functor.Additive` instances,
   and the ring isomorphism between `TauCeti.pathAlgebra A Q` and the opposite endomorphism ring of
   the regular representation corresponding to `ModuleCat.of (pathAlgebra A Q) (pathAlgebra A Q)`.
3. **Transfer of chain conditions and local Noetherianity**:
   Preservation and reflection of `IsNoetherianObject`, `IsArtinianObject`, and
   `IsFiniteLengthObject` across `quiverRepRingEquivalence`, the Grothendieck abelian instance on
   `QuiverRep A Q`, and exact equivalences relating `IsLocallyNoetherianCat (QuiverRep A Q)` to
   `IsNoetherianRing (pathAlgebra A Q)` and `IsArtinianRing (pathAlgebra A Q)` to Artinianity of
   the regular representation.
4. **Noncommutative `[Nontrivial]` witnesses**:
   A genuinely noncommutative left Noetherian ring `Matrix (Fin 2) (Fin 2) (ZMod 2)` over the $A_2$
   quiver `TauCeti.Quiver.Kronecker (Fin 1)` (whose path algebra is finite, noncommutative, and left
   Noetherian), paired with a negative witness (`ℕ → ℤ` on the one-loop quiver) whose path algebra
   fails to be left Noetherian.

## Main declarations

* `TauCeti.PathAlgebra.coeffRingHom` (with `coeffRingHom_apply`, `coeffRingHom_eq_sum`,
  `coeffRingHom_mul_ofPath`, `ofPath_mul_coeffRingHom`, `coeffRingHom_mul_ofPath_comm`,
  `coeffRingHom_mul_vertexIdempotent_comm`, `coeffRingHom_eq_algebraMap`,
  `coeffRingHom_injective`, `subsingleton_of_isEmpty`): the coefficient ring embedding and its
  commutation and injectivity properties.
* `TauCeti.QuiverRep.ringVertexComponent`, `ringPathMap`, `ringVertexProjection`,
  `ringVertexComponentMap`, `ringOfModule`, `ringHomOfModule`, `ringOfModuleFunctor`,
  `ringOfModuleFunctorFullyFaithful`, `ringAsModule`, `ringAsModuleEquiv`, `ringAsModuleIso`,
  `ringAsModuleShrink`, `ringAsModuleShrinkIso`, and `TauCeti.quiverRepRingEquivalence` (with
  `quiverRepRingEquivalence_inverse`, `quiverRepRingEquivalenceFunctorObjShrinkIso`,
  `quiverRepRingEquivalenceFunctorObjIso`,
  `quiverRepRingEquivalenceFunctorObjLinearEquivDirectSum`,
  `quiverRepRingEquivalenceFunctorObjLinearEquivPi`): the additive equivalence
  `QuiverRep A Q ≌ ModuleCat (pathAlgebra A Q)` over arbitrary associative unital rings.
* `TauCeti.QuiverRep.regularRep`, `TauCeti.PathAlgebra.ringEquivEndRegularRepMulOpposite`: the
  regular representation and its opposite endomorphism ring isomorphism with `pathAlgebra A Q`.
* `TauCeti.QuiverRep.isNoetherianObject_ringEquiv_iff`, `isArtinianObject_ringEquiv_iff`,
  `isFiniteLengthObject_ringEquiv_iff`, `isGrothendieckAbelian_of_finite`,
  `isLocallyNoetherianCat_iff_isNoetherianRing_pathAlgebra`,
  `isLocallyNoetherianCat_iff_isNoetherianRing_pathAlgebra_sameUniv`,
  `isArtinianRing_pathAlgebra_iff_isArtinianObject_regularRep`,
  `isNoetherianRing_pathAlgebra_iff_isNoetherianObject_regularRep`: transfer of chain conditions,
  Grothendieck abelian structure, and local Noetherianity.
* `TauCeti.PathAlgebra.noncommMatrixTwoRing`, `exists_not_comm_noncommMatrixTwoRing`,
  `exists_not_comm_pathAlgebra_noncommMatrixTwo_a2`,
  `isNoetherianRing_pathAlgebra_noncommMatrixTwo_a2`,
  `isLocallyNoetherianCat_quiverRep_noncommMatrixTwo_a2`,
  `not_isNoetherianRing_pathAlgebra_natArrowInt_oneLoop`,
  `not_isLocallyNoetherianCat_quiverRep_natArrowInt_oneLoop`: genuinely noncommutative positive
  and negative `[Nontrivial]` witnesses.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v w t

/-! ### Coefficient ring homomorphism for arbitrary semirings -/

namespace PathAlgebra

section CoeffRingHom

variable (A : Type u) (Q : Type v) [Semiring A] [_root_.Quiver.{w} Q]

/-- **The canonical coefficient ring homomorphism `A →+* pathAlgebra A Q`** for any (possibly
noncommutative) associative unital semiring `A` and finite-vertex quiver `Q`, sending `r` to
`r • 1 = ∑ v : Q, single ⟨v, v, nil⟩ r`. -/
noncomputable def coeffRingHom [Finite Q] : A →+* pathAlgebra A Q where
  toFun r := r • (1 : pathAlgebra A Q)
  map_one' := one_smul A (1 : pathAlgebra A Q)
  map_mul' r s := by
    let _ := Fintype.ofFinite Q
    rw [one_def, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single u]
    · simp only [vertexIdempotent_eq_single, smul_single, mul_one, single_mul_single_of_comp,
        _root_.Quiver.Path.comp_nil]
    · intro v _ hvu
      simp only [vertexIdempotent_eq_single, smul_single, mul_one]
      exact single_mul_single_of_not_composable hvu r s
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  map_zero' := zero_smul A (1 : pathAlgebra A Q)
  map_add' r s := add_smul r s (1 : pathAlgebra A Q)

/-- Definitional formula for `coeffRingHom A Q r`. -/
theorem coeffRingHom_def [Finite Q] (r : A) :
    coeffRingHom A Q r = r • (1 : pathAlgebra A Q) := (rfl)

/-- Applying `coeffRingHom A Q` scales the unit `1` of the path algebra. -/
@[grind =]
theorem coeffRingHom_apply [Finite Q] (r : A) :
    coeffRingHom A Q r = r • (1 : pathAlgebra A Q) := (rfl)

/-- Over any `Fintype Q`, `coeffRingHom A Q r` expands as the sum over all vertices of the
`r`-scaled trivial path. -/
theorem coeffRingHom_eq_sum [Fintype Q] (r : A) :
    coeffRingHom A Q r =
      ∑ v : Q, single (⟨v, v, _root_.Quiver.Path.nil⟩ : Quiver.TotalPath Q) r := by
  rw [coeffRingHom_apply, one_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [vertexIdempotent_eq_single, smul_single, mul_one]

variable {A Q}

/-- Multiplying a basis path on the left by `coeffRingHom A Q r` scales its coefficient on the
left (yielding `single x r`). -/
@[grind =]
theorem coeffRingHom_mul_ofPath [Finite Q] (r : A) (x : Quiver.TotalPath Q) :
    coeffRingHom A Q r * ofPath x = single x r := by
  rw [coeffRingHom_apply, smul_mul_assoc, one_mul, single_eq_smul_ofPath]

/-- Multiplying a basis path on the right by `coeffRingHom A Q r` also yields `single x r`, even
when `A` is noncommutative. -/
@[simp, grind =]
theorem ofPath_mul_coeffRingHom [Finite Q] (x : Quiver.TotalPath Q) (r : A) :
    ofPath x * coeffRingHom A Q r = single x r := by
  let _ := Fintype.ofFinite Q
  rw [coeffRingHom_eq_sum, Finset.mul_sum, Finset.sum_eq_single x.1]
  · rw [ofPath_eq_single, single_mul_single, Quiver.TotalPath.mul?_nil_right, Option.elim_some,
      one_mul]
  · intro v _ hv
    rw [ofPath_eq_single]
    exact single_mul_single_of_not_composable hv 1 r
  · exact fun hx ↦ absurd (Finset.mem_univ x.1) hx

/-- **Basis-path commutativity**: every coefficient `coeffRingHom A Q r` commutes with every basis
path `ofPath x`, even when `A` is noncommutative. -/
theorem coeffRingHom_mul_ofPath_comm [Finite Q] (r : A) (x : Quiver.TotalPath Q) :
    coeffRingHom A Q r * ofPath x = ofPath x * coeffRingHom A Q r := by
  rw [coeffRingHom_mul_ofPath, ofPath_mul_coeffRingHom]

/-- Every coefficient `coeffRingHom A Q r` commutes with every vertex idempotent
`vertexIdempotent A v`, even when `A` is noncommutative. -/
theorem coeffRingHom_mul_vertexIdempotent_comm [Finite Q] (r : A) (v : Q) :
    coeffRingHom A Q r * vertexIdempotent A v = vertexIdempotent A v * coeffRingHom A Q r := by
  rw [vertexIdempotent_eq_ofPath]
  exact coeffRingHom_mul_ofPath_comm r ⟨v, v, _root_.Quiver.Path.nil⟩

/-- Left multiplication by `coeffRingHom A Q r` agrees with the left `A`-module action on
`pathAlgebra A Q`. -/
@[simp, grind =]
theorem coeffRingHom_mul [Finite Q] (r : A) (f : pathAlgebra A Q) :
    coeffRingHom A Q r * f = r • f := by
  rw [coeffRingHom_apply, smul_mul_assoc, one_mul]

/-- The coordinate of `coeffRingHom A Q r` on the trivial path at `v` is `r`. -/
@[simp, grind =]
theorem pathAlgebraBasis_repr_coeffRingHom_nil [Finite Q] (r : A) (v : Q) :
    (pathAlgebraBasis A Q).repr (coeffRingHom A Q r) ⟨v, v, _root_.Quiver.Path.nil⟩ = r := by
  let _ := Fintype.ofFinite Q
  rw [coeffRingHom_eq_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single v]
  · rw [pathAlgebraBasis_repr_single, Finsupp.single_eq_same]
  · intro u _ huv
    rw [pathAlgebraBasis_repr_single, Finsupp.single_eq_of_ne']
    exact fun h ↦ huv (congrArg (fun p : Quiver.TotalPath Q ↦ p.1) h)
  · exact fun hv ↦ absurd (Finset.mem_univ v) hv

variable (A Q)

/-- When `Q` is nonempty, `coeffRingHom A Q` is injective. -/
theorem coeffRingHom_injective [Finite Q] [Nonempty Q] :
    Function.Injective (coeffRingHom A Q) := by
  obtain ⟨v⟩ := ‹Nonempty Q›
  intro r s hrs
  have h := congrArg (fun f : pathAlgebra A Q ↦
    (pathAlgebraBasis A Q).repr f ⟨v, v, _root_.Quiver.Path.nil⟩) hrs
  simpa only [pathAlgebraBasis_repr_coeffRingHom_nil] using h

/-- When `Q` has no vertices, the path algebra `pathAlgebra A Q` is a subsingleton. -/
instance subsingleton_of_isEmpty [IsEmpty Q] : Subsingleton (pathAlgebra A Q) := by
  have : IsEmpty (Quiver.TotalPath Q) := ⟨fun x ↦ IsEmpty.false x.1⟩
  exact inferInstanceAs (Subsingleton (Quiver.TotalPath Q →₀ A))

/-- Over a commutative semiring, `coeffRingHom k Q` coincides with
`algebraMap k (pathAlgebra k Q)`. -/
theorem coeffRingHom_eq_algebraMap {k : Type u} [CommSemiring k] [Finite Q] :
    coeffRingHom k Q = algebraMap k (pathAlgebra k Q) := by
  ext r
  rw [coeffRingHom_apply, Algebra.algebraMap_eq_smul_one]

end CoeffRingHom

end PathAlgebra

/-! ### Module-to-representation functor over an arbitrary associative unital ring -/

namespace QuiverRep

open PathAlgebra

section RingModuleToRep

variable (A : Type u) (Q : Type v) [Ring A] [_root_.Quiver.{w} Q]

/-- The vertex `A`-submodule `{x : N | eᵥ • x = x}` of a left `pathAlgebra A Q`-module `N`, where
`A` acts by restriction of scalars along `PathAlgebra.coeffRingHom A Q`. Because `eᵥ` commutes
with every `coeffRingHom A Q r` even for noncommutative `A`, this is an `A`-submodule of
`N` equipped with its restricted `A`-module structure `Module.compHom N (coeffRingHom A Q)`. -/
noncomputable def ringVertexComponent [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q)) (v : Q) :
    let _ : Module A N := Module.compHom N (coeffRingHom A Q)
    Submodule A N :=
  let _ : Module A N := Module.compHom N (coeffRingHom A Q)
  { carrier := {x : N | (vertexIdempotent A v : pathAlgebra A Q) • x = x}
    add_mem' := fun {x y} hx hy ↦ by
      change (vertexIdempotent A v : pathAlgebra A Q) • (x + y) = x + y
      rw [smul_add, hx, hy]
    zero_mem' := smul_zero (vertexIdempotent A v : pathAlgebra A Q)
    smul_mem' := fun r x hx ↦ by
      change (vertexIdempotent A v : pathAlgebra A Q) • (coeffRingHom A Q r • x) =
        coeffRingHom A Q r • x
      rw [smul_smul, ← coeffRingHom_mul_vertexIdempotent_comm, mul_smul, hx] }

/-- Definitional carrier membership for `ringVertexComponent A Q N v`. -/
@[simp, grind =]
theorem mem_ringVertexComponent_iff [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q)) (v : Q)
    (x : N) : x ∈ ringVertexComponent A Q N v ↔ (vertexIdempotent A v : pathAlgebra A Q) • x = x :=
  Iff.rfl

/-- Left multiplication by a path `p : a ⟶ b` lands in `ringVertexComponent A Q N b`. -/
theorem ofPath_smul_mem_ringVertexComponent [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q))
    {a b : Q} (p : _root_.Quiver.Path a b) (x : N) :
    (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • x ∈ ringVertexComponent A Q N b := by
  change (vertexIdempotent A b : pathAlgebra A Q) • ((ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • x) = _
  rw [smul_smul, vertexIdempotent_mul_ofPath]

/-- Left multiplication by a path `p : a ⟶ b` annihilates `ringVertexComponent A Q N c` for
`c ≠ a`. -/
theorem ofPath_smul_eq_zero_of_ne_of_mem_ringVertexComponent [Finite Q]
    (N : ModuleCat.{t} (pathAlgebra A Q)) {a b c : Q} (p : _root_.Quiver.Path a b) (h : c ≠ a)
    {x : N} (hx : x ∈ ringVertexComponent A Q N c) :
    (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • x = 0 := by
  have hx' : (vertexIdempotent A c : pathAlgebra A Q) • x = x := hx
  rw [← hx', smul_smul, ofPath_mul_vertexIdempotent_of_ne _ h, zero_smul]

/-- The `A`-linear structure map `eₐ N →ₗ[A] e_b N` given by left multiplication by `ofPath p`. -/
noncomputable def ringPathMap [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q)) {a b : Q}
    (p : _root_.Quiver.Path a b) :
    ringVertexComponent A Q N a →ₗ[A] ringVertexComponent A Q N b where
  toFun x := ⟨(ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • x.1,
    ofPath_smul_mem_ringVertexComponent A Q N p x.1⟩
  map_add' x y := Subtype.ext (smul_add _ x.1 y.1)
  map_smul' r x := Subtype.ext <| by
    change (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • (coeffRingHom A Q r • x.1) =
      coeffRingHom A Q r • ((ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • x.1)
    rw [smul_smul, smul_smul, coeffRingHom_mul_ofPath_comm]

/-- Elementwise formula for `ringPathMap A Q N p`. -/
@[simp, grind =]
theorem coe_ringPathMap_apply [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q)) {a b : Q}
    (p : _root_.Quiver.Path a b) (x : ringVertexComponent A Q N a) :
    (ringPathMap A Q N p x).1 = (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • x.1 := (rfl)

/-- The trivial path acts as the identity on `ringVertexComponent A Q N a`. -/
@[simp]
theorem ringPathMap_nil [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q)) (a : Q) :
    ringPathMap A Q N (_root_.Quiver.Path.nil : _root_.Quiver.Path a a) = LinearMap.id := by
  ext x
  change (ofPath ⟨a, a, _root_.Quiver.Path.nil⟩ : pathAlgebra A Q) • x.1 = x.1
  rw [← vertexIdempotent_eq_ofPath]
  exact x.2

/-- Concatenation of paths composes the structure maps `ringPathMap`. -/
@[simp]
theorem ringPathMap_comp [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q)) {a b c : Q}
    (p : _root_.Quiver.Path a b) (q : _root_.Quiver.Path b c) :
    ringPathMap A Q N (p.comp q) = (ringPathMap A Q N q).comp (ringPathMap A Q N p) := by
  ext x
  change (ofPath ⟨a, c, p.comp q⟩ : pathAlgebra A Q) • x.1 =
    (ofPath ⟨b, c, q⟩ : pathAlgebra A Q) • ((ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • x.1)
  rw [smul_smul, ofPath_mul_ofPath_of_comp q p]

/-- The `A`-linear projection `N →ₗ[A] eᵥ N` sending `x` to `eᵥ • x`. -/
noncomputable def ringVertexProjection [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q)) (v : Q) :
    let _ : Module A N := Module.compHom N (coeffRingHom A Q)
    N →ₗ[A] ringVertexComponent A Q N v :=
  let _ : Module A N := Module.compHom N (coeffRingHom A Q)
  { toFun := fun x ↦ ⟨(vertexIdempotent A v : pathAlgebra A Q) • x, by
      rw [vertexIdempotent_eq_ofPath]
      exact ofPath_smul_mem_ringVertexComponent A Q N _root_.Quiver.Path.nil x⟩
    map_add' := fun x y ↦ Subtype.ext (smul_add _ x y)
    map_smul' := fun r x ↦ Subtype.ext <| by
      change (vertexIdempotent A v : pathAlgebra A Q) • (coeffRingHom A Q r • x) =
        coeffRingHom A Q r • ((vertexIdempotent A v : pathAlgebra A Q) • x)
      rw [smul_smul, smul_smul, coeffRingHom_mul_vertexIdempotent_comm] }

/-- Elementwise formula for `ringVertexProjection A Q N v`. -/
@[simp, grind =]
theorem coe_ringVertexProjection_apply [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q)) (v : Q)
    (x : N) : (ringVertexProjection A Q N v x).1 = (vertexIdempotent A v : pathAlgebra A Q) • x :=
  (rfl)

/-- The vertex projections sum to the identity on `N`. -/
theorem sum_coe_ringVertexProjection [Fintype Q] (N : ModuleCat.{t} (pathAlgebra A Q)) (x : N) :
    (∑ v : Q, (ringVertexProjection A Q N v x).1) = x := by
  simp only [coe_ringVertexProjection_apply, ← Finset.sum_smul, ← one_def, one_smul]

/-- `ringVertexProjection` fixes elements already in `ringVertexComponent A Q N v`. -/
theorem coe_ringVertexProjection_apply_of_mem [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q))
    {v : Q} {x : N} (hx : x ∈ ringVertexComponent A Q N v) :
    (ringVertexProjection A Q N v x).1 = x := hx

/-- `ringVertexProjection` at `u` annihilates `ringVertexComponent A Q N v` for `u ≠ v`. -/
theorem coe_ringVertexProjection_apply_eq_zero_of_ne [Finite Q]
    (N : ModuleCat.{t} (pathAlgebra A Q)) {u v : Q} (h : u ≠ v) {x : N}
    (hx : x ∈ ringVertexComponent A Q N v) :
    (ringVertexProjection A Q N u x).1 = 0 := by
  have hx' : (vertexIdempotent A v : pathAlgebra A Q) • x = x := hx
  change (vertexIdempotent A u : pathAlgebra A Q) • x = 0
  rw [← hx', smul_smul, vertexIdempotent_mul_vertexIdempotent_of_ne h, zero_smul]

/-- Restriction of a `pathAlgebra A Q`-module morphism `f : M ⟶ N` to the vertex component at
`v`. -/
noncomputable def ringVertexComponentMap [Finite Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (f : M ⟶ N) (v : Q) : ringVertexComponent A Q M v →ₗ[A] ringVertexComponent A Q N v where
  toFun x := ⟨f.hom x.1, by
    change (vertexIdempotent A v : pathAlgebra A Q) • f.hom x.1 = f.hom x.1
    rw [← f.hom.map_smul, (mem_ringVertexComponent_iff A Q M v x.1).mp x.2]⟩
  map_add' x y := Subtype.ext (map_add f.hom x.1 y.1)
  map_smul' r x := Subtype.ext (f.hom.map_smul (coeffRingHom A Q r) x.1)

/-- Elementwise formula for `ringVertexComponentMap A Q f v`. -/
@[simp, grind =]
theorem coe_ringVertexComponentMap_apply [Finite Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (f : M ⟶ N) (v : Q) (x : ringVertexComponent A Q M v) :
    (ringVertexComponentMap A Q f v x).1 = f.hom x.1 := (rfl)

/-- `ringVertexComponentMap` preserves identities. -/
@[simp]
theorem ringVertexComponentMap_id [Finite Q] (M : ModuleCat.{t} (pathAlgebra A Q)) (v : Q) :
    ringVertexComponentMap A Q (𝟙 M) v = LinearMap.id := LinearMap.ext fun _ ↦ rfl

/-- `ringVertexComponentMap` preserves compositions. -/
@[simp]
theorem ringVertexComponentMap_comp [Finite Q] {M N P : ModuleCat.{t} (pathAlgebra A Q)}
    (f : M ⟶ N) (g : N ⟶ P) (v : Q) :
    ringVertexComponentMap A Q (f ≫ g) v =
      (ringVertexComponentMap A Q g v).comp (ringVertexComponentMap A Q f v) :=
  LinearMap.ext fun _ ↦ rfl

/-- `ringVertexComponentMap` commutes with `ringPathMap`. -/
@[simp]
theorem ringVertexComponentMap_comp_ringPathMap [Finite Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (f : M ⟶ N) {a b : Q} (p : _root_.Quiver.Path a b) :
    (ringVertexComponentMap A Q f b).comp (ringPathMap A Q M p) =
      (ringPathMap A Q N p).comp (ringVertexComponentMap A Q f a) := by
  ext x
  exact f.hom.map_smul (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) x.1

/-- **The representation of `Q` over `A` attached to a left `pathAlgebra A Q`-module `N`**: puts
`eᵥ N` at each vertex `v` and acts along each path `p` by left multiplication. -/
@[expose]
noncomputable def ringOfModule [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q)) :
    QuiverRep.{u, v, w, t} A Q where
  obj v := ModuleCat.of A (ringVertexComponent A Q N v)
  map p := ModuleCat.ofHom (ringPathMap A Q N p)
  map_id v := by
    have h : ringPathMap A Q N (𝟙 v) = LinearMap.id := ringPathMap_nil A Q N v
    rw [h]; rfl
  map_comp p q := by
    have h : ringPathMap A Q N (p ≫ q) = (ringPathMap A Q N q).comp (ringPathMap A Q N p) :=
      ringPathMap_comp A Q N p q
    rw [h, ModuleCat.ofHom_comp]

/-- The vertex module of `ringOfModule A Q N` at `v` is `ringVertexComponent A Q N v`. -/
@[simp]
theorem ringOfModule_obj [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q)) (v : Q) :
    (ringOfModule A Q N).obj v = ModuleCat.of A (ringVertexComponent A Q N v) := rfl

/-- A path acts on `ringOfModule A Q N` via `ringPathMap A Q N p`. -/
@[simp]
theorem ringOfModule_map [Finite Q] (N : ModuleCat.{t} (pathAlgebra A Q)) {a b : Q}
    (p : _root_.Quiver.Path a b) :
    (ringOfModule A Q N).map p = ModuleCat.ofHom (ringPathMap A Q N p) := rfl

/-- The morphism of representations induced by a `pathAlgebra A Q`-module morphism `f : M ⟶ N`. -/
noncomputable def ringHomOfModule [Finite Q] {M N : ModuleCat.{t} (pathAlgebra A Q)} (f : M ⟶ N) :
    ringOfModule A Q M ⟶ ringOfModule A Q N where
  app v := ModuleCat.ofHom (ringVertexComponentMap A Q f v)
  naturality {a b} p :=
    congrArg ModuleCat.ofHom (ringVertexComponentMap_comp_ringPathMap A Q f (a := a) (b := b) p)

/-- Vertex component of `ringHomOfModule A Q f` at `v`. -/
@[simp]
theorem ringHomOfModule_app [Finite Q] {M N : ModuleCat.{t} (pathAlgebra A Q)} (f : M ⟶ N)
    (v : Q) : (ringHomOfModule A Q f).app v = ModuleCat.ofHom (ringVertexComponentMap A Q f v) :=
  (rfl)

/-- `ringHomOfModule` sends `𝟙 M` to `𝟙 (ringOfModule A Q M)`. -/
@[simp]
theorem ringHomOfModule_id [Finite Q] (M : ModuleCat.{t} (pathAlgebra A Q)) :
    ringHomOfModule A Q (𝟙 M) = 𝟙 (ringOfModule A Q M) := by
  refine NatTrans.ext (funext fun v ↦ ?_)
  change Q at v
  rw [ringHomOfModule_app, ringVertexComponentMap_id]
  exact ModuleCat.ofHom_id

/-- `ringHomOfModule` preserves compositions. -/
@[simp]
theorem ringHomOfModule_comp [Finite Q] {M N P : ModuleCat.{t} (pathAlgebra A Q)}
    (f : M ⟶ N) (g : N ⟶ P) :
    ringHomOfModule A Q (f ≫ g) = ringHomOfModule A Q f ≫ ringHomOfModule A Q g := by
  refine NatTrans.ext (funext fun v ↦ ?_)
  change Q at v
  rw [ringHomOfModule_app, ringVertexComponentMap_comp]
  exact ModuleCat.ofHom_comp (ringVertexComponentMap A Q f v) (ringVertexComponentMap A Q g v)

/-- The component of a representation morphism `φ : ringOfModule A Q M ⟶ ringOfModule A Q N` at
vertex `v`, typed as an `A`-linear map between vertex components. -/
noncomputable def ringHomComponent [Finite Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (φ : ringOfModule A Q M ⟶ ringOfModule A Q N) (v : Q) :
    ringVertexComponent A Q M v →ₗ[A] ringVertexComponent A Q N v := (φ.app v).hom

/-- Naturality of `φ` expressed on `ringHomComponent`. -/
theorem ringHomComponent_comp_ringPathMap [Finite Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (φ : ringOfModule A Q M ⟶ ringOfModule A Q N) {a b : Q} (p : _root_.Quiver.Path a b) :
    (ringHomComponent A Q φ b).comp (ringPathMap A Q M p) =
      (ringPathMap A Q N p).comp (ringHomComponent A Q φ a) :=
  congrArg ModuleCat.Hom.hom (φ.naturality p)

private noncomputable def ringModuleHomFun [Fintype Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (φ : ringOfModule A Q M ⟶ ringOfModule A Q N) (x : M) : N :=
  ∑ v : Q, (ringHomComponent A Q φ v (ringVertexProjection A Q M v x)).1

private theorem ringModuleHomFun_zero [Fintype Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (φ : ringOfModule A Q M ⟶ ringOfModule A Q N) : ringModuleHomFun A Q φ 0 = 0 := by
  simp [ringModuleHomFun]

private theorem ringModuleHomFun_add [Fintype Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (φ : ringOfModule A Q M ⟶ ringOfModule A Q N) (x y : M) :
    ringModuleHomFun A Q φ (x + y) = ringModuleHomFun A Q φ x + ringModuleHomFun A Q φ y := by
  simp only [ringModuleHomFun, map_add, Submodule.coe_add, Finset.sum_add_distrib]

private theorem ringModuleHomFun_coeff_smul [Fintype Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (φ : ringOfModule A Q M ⟶ ringOfModule A Q N) (r : A) (x : M) :
    ringModuleHomFun A Q φ (coeffRingHom A Q r • x) =
      coeffRingHom A Q r • ringModuleHomFun A Q φ x := by
  simp only [ringModuleHomFun, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hp : ringVertexProjection A Q M v (coeffRingHom A Q r • x) =
      r • ringVertexProjection A Q M v x := Subtype.ext <| by
    change (vertexIdempotent A v : pathAlgebra A Q) • (coeffRingHom A Q r • x) =
      coeffRingHom A Q r • ((vertexIdempotent A v : pathAlgebra A Q) • x)
    rw [smul_smul, smul_smul, coeffRingHom_mul_vertexIdempotent_comm]
  rw [hp, map_smul]; rfl

private theorem ringModuleHomFun_apply_of_mem [Fintype Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (φ : ringOfModule A Q M ⟶ ringOfModule A Q N) {v : Q} (x : ringVertexComponent A Q M v) :
    ringModuleHomFun A Q φ x.1 = (ringHomComponent A Q φ v x).1 := by
  have hfix : ringVertexProjection A Q M v x.1 = x :=
    Subtype.ext (coe_ringVertexProjection_apply_of_mem A Q M x.2)
  have hkill : ∀ u : Q, u ≠ v → ringVertexProjection A Q M u x.1 = 0 := fun u hu ↦
    Subtype.ext (coe_ringVertexProjection_apply_eq_zero_of_ne A Q M hu x.2)
  change (∑ u : Q, (ringHomComponent A Q φ u (ringVertexProjection A Q M u x.1)).1) =
    (ringHomComponent A Q φ v x).1
  rw [Finset.sum_eq_single v]
  · rw [hfix]
  · intro u _ hu; rw [hkill u hu, map_zero, ZeroMemClass.coe_zero]
  · exact fun hv ↦ absurd (Finset.mem_univ v) hv

private theorem ringModuleHomFun_ofPath_smul [Fintype Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (φ : ringOfModule A Q M ⟶ ringOfModule A Q N) {a b : Q} (p : _root_.Quiver.Path a b) (x : M) :
    ringModuleHomFun A Q φ ((ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • x) =
      (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • ringModuleHomFun A Q φ x := by
  have hmem : (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • x ∈ ringVertexComponent A Q M b :=
    ofPath_smul_mem_ringVertexComponent A Q M p x
  have hleft : ringModuleHomFun A Q φ ((ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • x) =
      (ringHomComponent A Q φ b ⟨_, hmem⟩).1 :=
    ringModuleHomFun_apply_of_mem A Q φ ⟨_, hmem⟩
  have hstep : (⟨_, hmem⟩ : ringVertexComponent A Q M b) =
      ringPathMap A Q M p (ringVertexProjection A Q M a x) :=
    Subtype.ext <| by
      change (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • x =
        (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • ((vertexIdempotent A a : pathAlgebra A Q) • x)
      rw [smul_smul, ofPath_mul_vertexIdempotent]
  have hnat := congrArg
    (fun ψ : ringVertexComponent A Q M a →ₗ[A] ringVertexComponent A Q N b ↦
      (ψ (ringVertexProjection A Q M a x)).1)
    (ringHomComponent_comp_ringPathMap A Q φ p)
  rw [hleft, hstep]
  refine .trans (by simpa using hnat) ?_
  change (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) •
      (ringHomComponent A Q φ a (ringVertexProjection A Q M a x)).1 =
    (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) •
      (∑ u : Q, (ringHomComponent A Q φ u (ringVertexProjection A Q M u x)).1)
  rw [Finset.smul_sum, Finset.sum_eq_single a]
  · intro u _ hu
    exact ofPath_smul_eq_zero_of_ne_of_mem_ringVertexComponent A Q N p hu
      (ringHomComponent A Q φ u (ringVertexProjection A Q M u x)).2
  · exact fun ha ↦ absurd (Finset.mem_univ a) ha

/-- The `pathAlgebra A Q`-module morphism recovered by gluing the vertex components of a morphism
`φ : ringOfModule A Q M ⟶ ringOfModule A Q N`. -/
noncomputable def moduleHomOfRingRepHom [Finite Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (φ : ringOfModule A Q M ⟶ ringOfModule A Q N) : M ⟶ N :=
  let _ := Fintype.ofFinite Q
  ModuleCat.ofHom
    { toFun := ringModuleHomFun A Q φ
      map_add' := ringModuleHomFun_add A Q φ
      map_smul' := fun f x ↦ by
        induction f using PathAlgebra.induction_linear with
        | zero => rw [zero_smul, RingHom.id_apply, zero_smul, ringModuleHomFun_zero]
        | add f₁ f₂ ih₁ ih₂ =>
          rw [add_smul, RingHom.id_apply, add_smul, ringModuleHomFun_add, ih₁, ih₂,
            RingHom.id_apply, RingHom.id_apply]
        | single y c =>
          obtain ⟨a, b, p⟩ := y
          rw [← coeffRingHom_mul_ofPath c ⟨a, b, p⟩, RingHom.id_apply, mul_smul, mul_smul,
            ringModuleHomFun_coeff_smul, ringModuleHomFun_ofPath_smul] }

/-- Explicit sum formula for `moduleHomOfRingRepHom A Q φ`. -/
theorem moduleHomOfRingRepHom_apply [Fintype Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (φ : ringOfModule A Q M ⟶ ringOfModule A Q N) (x : M) :
    (moduleHomOfRingRepHom A Q φ) x =
      ∑ v : Q, (ringHomComponent A Q φ v (ringVertexProjection A Q M v x)).1 := by
  change (∑ v ∈ (@Finset.univ Q (Fintype.ofFinite Q)),
      (ringHomComponent A Q φ v (ringVertexProjection A Q M v x)).1) =
    ∑ v : Q, (ringHomComponent A Q φ v (ringVertexProjection A Q M v x)).1
  exact Finset.sum_congr (congrArg (@Finset.univ Q) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

/-- Faithfulness of `ringHomOfModule`. -/
theorem ringHomOfModule_injective [Finite Q] {M N : ModuleCat.{t} (pathAlgebra A Q)} :
    Function.Injective (ringHomOfModule (M := M) (N := N) A Q) := by
  intro f g hfg
  have hcomp : ∀ v : Q, ringVertexComponentMap A Q f v = ringVertexComponentMap A Q g v := by
    intro v
    have h := congrArg (fun φ : ringOfModule A Q M ⟶ ringOfModule A Q N ↦ φ.app v) hfg
    rw [ringHomOfModule_app, ringHomOfModule_app] at h
    simpa using congrArg ModuleCat.Hom.hom h
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  have key : ∀ v : Q,
      f.hom (ringVertexProjection A Q M v x).1 = g.hom (ringVertexProjection A Q M v x).1 :=
    fun v ↦ congrArg
      (fun ψ : ringVertexComponent A Q M v →ₗ[A] ringVertexComponent A Q N v ↦
        (ψ (ringVertexProjection A Q M v x)).1)
      (hcomp v)
  let _ := Fintype.ofFinite Q
  calc
    f.hom x = f.hom (∑ v : Q, (ringVertexProjection A Q M v x).1) :=
        congrArg f.hom (sum_coe_ringVertexProjection A Q M x).symm
    _ = ∑ v : Q, f.hom (ringVertexProjection A Q M v x).1 := map_sum f.hom _ _
    _ = ∑ v : Q, g.hom (ringVertexProjection A Q M v x).1 := Finset.sum_congr rfl fun v _ ↦ key v
    _ = g.hom (∑ v : Q, (ringVertexProjection A Q M v x).1) := (map_sum g.hom _ _).symm
    _ = g.hom x := congrArg g.hom (sum_coe_ringVertexProjection A Q M x)

/-- Left inverse identity: `ringHomOfModule` inverts `moduleHomOfRingRepHom`. -/
@[simp]
theorem ringHomOfModule_moduleHomOfRingRepHom [Finite Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (φ : ringOfModule A Q M ⟶ ringOfModule A Q N) :
    ringHomOfModule A Q (moduleHomOfRingRepHom A Q φ) = φ := by
  let _ := Fintype.ofFinite Q
  refine NatTrans.ext (funext fun v ↦ ?_)
  change Q at v
  rw [ringHomOfModule_app]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
  have h1 : ((ModuleCat.ofHom
      (ringVertexComponentMap A Q (moduleHomOfRingRepHom A Q φ) v)).hom x).1 =
      (moduleHomOfRingRepHom A Q φ) x.1 := rfl
  rw [moduleHomOfRingRepHom_apply] at h1
  exact h1.trans (ringModuleHomFun_apply_of_mem A Q φ x)

/-- Right inverse identity: `moduleHomOfRingRepHom` inverts `ringHomOfModule`. -/
@[simp]
theorem moduleHomOfRingRepHom_ringHomOfModule [Finite Q] {M N : ModuleCat.{t} (pathAlgebra A Q)}
    (f : M ⟶ N) : moduleHomOfRingRepHom A Q (ringHomOfModule A Q f) = f :=
  ringHomOfModule_injective A Q (ringHomOfModule_moduleHomOfRingRepHom A Q (ringHomOfModule A Q f))

/-- **The module-to-representation functor over an arbitrary associative unital ring `A`**:
`ModuleCat.{t} (pathAlgebra A Q) ⥤ QuiverRep.{u, v, w, t} A Q`. -/
@[expose]
noncomputable def ringOfModuleFunctor [Finite Q] :
    ModuleCat.{t} (pathAlgebra A Q) ⥤ QuiverRep.{u, v, w, t} A Q where
  obj M := ringOfModule A Q M
  map f := ringHomOfModule A Q f
  map_id M := ringHomOfModule_id A Q M
  map_comp f g := ringHomOfModule_comp A Q f g

/-- Object formula for `ringOfModuleFunctor A Q`. -/
@[simp]
theorem ringOfModuleFunctor_obj [Finite Q] (M : ModuleCat.{t} (pathAlgebra A Q)) :
    (ringOfModuleFunctor A Q).obj M = ringOfModule A Q M := rfl

/-- Morphism formula for `ringOfModuleFunctor A Q`. -/
@[simp]
theorem ringOfModuleFunctor_map [Finite Q] {M N : ModuleCat.{t} (pathAlgebra A Q)} (f : M ⟶ N) :
    (ringOfModuleFunctor A Q).map f = ringHomOfModule A Q f := rfl

/-- `ringOfModuleFunctor A Q` is fully faithful, with explicit inverse `moduleHomOfRingRepHom`. -/
noncomputable def ringOfModuleFunctorFullyFaithful [Finite Q] :
    (ringOfModuleFunctor.{u, v, w, t} A Q).FullyFaithful where
  preimage {_ _} φ := moduleHomOfRingRepHom A Q φ
  map_preimage φ := ringHomOfModule_moduleHomOfRingRepHom A Q φ
  preimage_map f := moduleHomOfRingRepHom_ringHomOfModule A Q f

instance instFullRingOfModuleFunctor [Finite Q] : (ringOfModuleFunctor.{u, v, w, t} A Q).Full :=
  (ringOfModuleFunctorFullyFaithful A Q).full

instance instFaithfulRingOfModuleFunctor [Finite Q] :
    (ringOfModuleFunctor.{u, v, w, t} A Q).Faithful :=
  (ringOfModuleFunctorFullyFaithful A Q).faithful

/-- `ringOfModuleFunctor A Q` is an additive functor. -/
instance instAdditiveRingOfModuleFunctor [Finite Q] :
    (ringOfModuleFunctor.{u, v, w, t} A Q).Additive where
  map_add {M N f g} := by
    have key : ∀ v : Q,
        ringVertexComponentMap A Q (f + g) v =
          ringVertexComponentMap A Q f v + ringVertexComponentMap A Q g v :=
      fun v ↦ LinearMap.ext fun y ↦ Subtype.ext <| by
        change (f + g).hom y.1 = f.hom y.1 + g.hom y.1
        rw [ModuleCat.hom_add, LinearMap.add_apply]
    refine NatTrans.ext (funext fun v ↦ ?_)
    rw [NatTrans.app_add]
    change Q at v
    rw [ringOfModuleFunctor_map, ringOfModuleFunctor_map, ringOfModuleFunctor_map,
      ringHomOfModule_app, ringHomOfModule_app, ringHomOfModule_app, key v]
    exact ModuleCat.ofHom_add _ _

end RingModuleToRep

/-! ### Representation-to-module construction and essential surjectivity over arbitrary rings -/

section RingRepToModule

variable (A : Type u) (Q : Type v) [Ring A] [_root_.Quiver.{w} Q] [DecidableEq Q]
variable (M : QuiverRep.{u, v, w, t} A Q)

/-- The `A`-linear endomorphism of `⨁ v : Q, M.obj v` by which a basis path `x : a ⟶ b` acts:
project onto vertex `a`, apply `M.map p`, and include at vertex `b`. -/
noncomputable def ringPathEnd (x : Quiver.TotalPath Q) :
    Module.End A (DirectSum Q (vertexSpace A Q M)) :=
  (DirectSum.lof A Q (vertexSpace A Q M) x.2.1).comp
    ((mapₗ A Q M x.2.2).comp (DirectSum.component A Q (vertexSpace A Q M) x.1))

/-- Elementwise formula for `ringPathEnd A Q M x`. -/
theorem ringPathEnd_apply (x : Quiver.TotalPath Q) (z : DirectSum Q (vertexSpace A Q M)) :
    ringPathEnd A Q M x z = DirectSum.lof A Q (vertexSpace A Q M) x.2.1
      (mapₗ A Q M x.2.2 (DirectSum.component A Q (vertexSpace A Q M) x.1 z)) :=
  (rfl)

/-- Composable paths compose under `ringPathEnd` in later-factor-first order. -/
theorem ringPathEnd_mul_of_comp {a b c : Q} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path c a) :
    ringPathEnd A Q M ⟨a, b, p⟩ * ringPathEnd A Q M ⟨c, a, q⟩ =
      ringPathEnd A Q M ⟨c, b, q.comp p⟩ := by
  refine LinearMap.ext fun z ↦ ?_
  rw [mul_apply_eq_comp, ringPathEnd_apply, ringPathEnd_apply, ringPathEnd_apply,
    mapₗ_comp A Q M q p]
  exact congrArg _ (congrArg _ (DirectSum.component.lof_self A a _))

/-- Non-composable paths multiply to zero under `ringPathEnd`. -/
theorem ringPathEnd_mul_of_not_composable {x y : Quiver.TotalPath Q} (h : y.2.1 ≠ x.1) :
    ringPathEnd A Q M x * ringPathEnd A Q M y = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  have key : DirectSum.component A Q (vertexSpace A Q M) x.1 (ringPathEnd A Q M y z) = 0 := by
    rw [ringPathEnd_apply]
    exact (DirectSum.component.of A x.1 y.2.1 _).trans (dite_eq_right h)
  rw [mul_apply_eq_comp, ringPathEnd_apply, key, map_zero, map_zero, LinearMap.zero_apply]

/-- The trivial-path endomorphisms sum to the identity on `⨁ v : Q, M.obj v`. -/
theorem sum_ringPathEnd_nil [Fintype Q] :
    ∑ v : Q, ringPathEnd A Q M ⟨v, v, _root_.Quiver.Path.nil⟩ = 1 := by
  refine LinearMap.ext fun z ↦ ?_
  rw [LinearMap.sum_apply]
  simp only [ringPathEnd_apply, mapₗ_nil, LinearMap.id_coe, id_eq,
    ← DirectSum.apply_eq_component, one_apply_eq_self, DirectSum.lof_eq_of]
  exact DirectSum.sum_univ_of z

private noncomputable def ringSingleEnd (x : Quiver.TotalPath Q) (r : A) :
    AddMonoid.End (DirectSum Q (vertexSpace A Q M)) where
  toFun z := r • ringPathEnd A Q M x z
  map_zero' := by simp
  map_add' z w := by rw [map_add, smul_add]

private theorem ringSingleEnd_apply (x : Quiver.TotalPath Q) (r : A)
    (z : DirectSum Q (vertexSpace A Q M)) :
    ringSingleEnd A Q M x r z = r • ringPathEnd A Q M x z :=
  rfl

private theorem ringSingleEnd_zero (x : Quiver.TotalPath Q) :
    ringSingleEnd A Q M x 0 = 0 := by
  refine AddMonoidHom.ext fun z ↦ ?_
  exact (ringSingleEnd_apply A Q M x 0 z).trans (zero_smul A _)

private theorem ringSingleEnd_add (x : Quiver.TotalPath Q) (r s : A) :
    ringSingleEnd A Q M x (r + s) = ringSingleEnd A Q M x r + ringSingleEnd A Q M x s := by
  refine AddMonoidHom.ext fun z ↦ ?_
  exact (ringSingleEnd_apply A Q M x (r + s) z).trans (add_smul r s _)

private theorem ringSingleEnd_mul_of_comp {a b c : Q} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path c a) (r s : A) :
    ringSingleEnd A Q M ⟨a, b, p⟩ r * ringSingleEnd A Q M ⟨c, a, q⟩ s =
      ringSingleEnd A Q M ⟨c, b, q.comp p⟩ (r * s) := by
  refine AddMonoidHom.ext fun z ↦ ?_
  change r • ringPathEnd A Q M ⟨a, b, p⟩ (s • ringPathEnd A Q M ⟨c, a, q⟩ z) =
    (r * s) • ringPathEnd A Q M ⟨c, b, q.comp p⟩ z
  rw [map_smul, smul_smul, ← mul_apply_eq_comp, ringPathEnd_mul_of_comp]

private theorem ringSingleEnd_mul_of_not_composable {x y : Quiver.TotalPath Q} (h : y.2.1 ≠ x.1)
    (r s : A) :
    ringSingleEnd A Q M x r * ringSingleEnd A Q M y s = 0 := by
  refine AddMonoidHom.ext fun z ↦ ?_
  change r • ringPathEnd A Q M x (s • ringPathEnd A Q M y z) = 0
  rw [map_smul, smul_smul, ← mul_apply_eq_comp, ringPathEnd_mul_of_not_composable A Q M h,
    LinearMap.zero_apply, smul_zero]

private noncomputable def ringToEndAux (f : pathAlgebra A Q) :
    AddMonoid.End (DirectSum Q (vertexSpace A Q M)) :=
  Finsupp.sum ((pathAlgebraBasis A Q).repr f) fun x r ↦ ringSingleEnd A Q M x r

private theorem ringToEndAux_zero : ringToEndAux A Q M 0 = 0 := by
  simp [ringToEndAux]

private theorem ringToEndAux_add (f g : pathAlgebra A Q) :
    ringToEndAux A Q M (f + g) = ringToEndAux A Q M f + ringToEndAux A Q M g := by
  simp only [ringToEndAux, map_add]
  exact Finsupp.sum_add_index' (fun x ↦ ringSingleEnd_zero A Q M x)
    (fun x r s ↦ ringSingleEnd_add A Q M x r s)

private theorem ringToEndAux_single (x : Quiver.TotalPath Q) (r : A) :
    ringToEndAux A Q M (single x r) = ringSingleEnd A Q M x r := by
  simp only [ringToEndAux, pathAlgebraBasis_repr_single]
  exact Finsupp.sum_single_index (ringSingleEnd_zero A Q M x)

private theorem ringToEndAux_mul (f g : pathAlgebra A Q) :
    ringToEndAux A Q M (f * g) = ringToEndAux A Q M f * ringToEndAux A Q M g := by
  induction f using PathAlgebra.induction_linear with
  | zero => simp [ringToEndAux_zero]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, ringToEndAux_add, ringToEndAux_add, ih₁, ih₂, add_mul]
  | single x r =>
    induction g using PathAlgebra.induction_linear with
    | zero => simp [ringToEndAux_zero]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [mul_add, ringToEndAux_add, ringToEndAux_add, ih₁, ih₂, mul_add]
    | single y s =>
      obtain ⟨a, b, p⟩ := x
      obtain ⟨c, a', q⟩ := y
      by_cases h : a' = a
      · subst h
        rw [single_mul_single_of_comp, ringToEndAux_single, ringToEndAux_single,
          ringToEndAux_single, ringSingleEnd_mul_of_comp]
      · rw [single_mul_single_of_not_composable h, ringToEndAux_zero, ringToEndAux_single,
          ringToEndAux_single, ringSingleEnd_mul_of_not_composable A Q M h]

private theorem addMonoidEnd_sum_apply {ι : Type*} {G : Type*} [AddCommMonoid G] (s : Finset ι)
    (f : ι → AddMonoid.End G) (z : G) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congrArg (f i z + ·) ih

section RingAsModule

variable [Finite Q]

/-- **The ring homomorphism `pathAlgebra A Q →+* AddMonoid.End (⨁ v : Q, M.obj v)`** equipping
`⨁ v : Q, M.obj v` with its left `pathAlgebra A Q`-module structure for an arbitrary (possibly
noncommutative) ring `A`. -/
noncomputable def ringToEnd :
    pathAlgebra A Q →+* AddMonoid.End (DirectSum Q (vertexSpace A Q M)) where
  toFun := ringToEndAux A Q M
  map_zero' := ringToEndAux_zero A Q M
  map_add' := ringToEndAux_add A Q M
  map_mul' := ringToEndAux_mul A Q M
  map_one' := by
    let _ := Fintype.ofFinite Q
    rw [one_def]
    have hsum : ringToEndAux A Q M (∑ v : Q, vertexIdempotent A v) =
        ∑ v : Q, ringToEndAux A Q M (vertexIdempotent A v) := by
      induction (Finset.univ : Finset Q) using Finset.induction_on with
      | empty => simp [ringToEndAux_zero]
      | insert v s hv ih =>
        rw [Finset.sum_insert hv, Finset.sum_insert hv, ringToEndAux_add, ih]
    rw [hsum]
    refine AddMonoidHom.ext fun z ↦ ?_
    change (∑ v : Q, ringToEndAux A Q M (vertexIdempotent A v)) z = z
    rw [addMonoidEnd_sum_apply]
    have h1 := LinearMap.congr_fun (sum_ringPathEnd_nil A Q M) z
    rw [LinearMap.sum_apply, one_apply_eq_self] at h1
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans h1
    rw [vertexIdempotent_eq_single, ringToEndAux_single, ringSingleEnd_apply, one_smul]

/-- Action of a scaled basis path `single x r` under `ringToEnd A Q M`. -/
@[simp, grind =]
theorem ringToEnd_single_apply (x : Quiver.TotalPath Q) (r : A)
    (z : DirectSum Q (vertexSpace A Q M)) :
    ringToEnd A Q M (single x r) z = r • ringPathEnd A Q M x z := by
  change ringToEndAux A Q M (single x r) z = _
  rw [ringToEndAux_single, ringSingleEnd_apply]

/-- Action of a basis path `ofPath x` under `ringToEnd A Q M`. -/
@[simp, grind =]
theorem ringToEnd_ofPath_apply (x : Quiver.TotalPath Q) (z : DirectSum Q (vertexSpace A Q M)) :
    ringToEnd A Q M (ofPath x) z = ringPathEnd A Q M x z := by
  rw [ofPath_eq_single, ringToEnd_single_apply, one_smul]

/-- Action of a coefficient `coeffRingHom A Q r` under `ringToEnd A Q M`: recovers the natural
left `A`-module action on `⨁ v : Q, M.obj v`. -/
@[simp, grind =]
theorem ringToEnd_coeffRingHom_apply (r : A) (z : DirectSum Q (vertexSpace A Q M)) :
    ringToEnd A Q M (coeffRingHom A Q r) z = r • z := by
  let _ := Fintype.ofFinite Q
  rw [coeffRingHom_eq_sum, map_sum, addMonoidEnd_sum_apply]
  have h1 := LinearMap.congr_fun (sum_ringPathEnd_nil A Q M) z
  rw [LinearMap.sum_apply, one_apply_eq_self] at h1
  calc
    (∑ v : Q, ringToEnd A Q M (single ⟨v, v, _root_.Quiver.Path.nil⟩ r) z)
        = ∑ v : Q, r • ringPathEnd A Q M ⟨v, v, _root_.Quiver.Path.nil⟩ z :=
          Finset.sum_congr rfl fun v _ ↦ ringToEnd_single_apply A Q M _ r z
    _ = r • ∑ v : Q, ringPathEnd A Q M ⟨v, v, _root_.Quiver.Path.nil⟩ z :=
          (Finset.smul_sum).symm
    _ = r • z := by rw [h1]

/-- The left `pathAlgebra A Q`-module carrier `⨁ v : Q, M.obj v` associated to a representation
`M : QuiverRep A Q`, living in `Type max v t`. -/
@[expose]
def ringAsModule : Type max v t := DirectSum Q (vertexSpace A Q M)

instance instAddCommGroupRingAsModule : AddCommGroup (ringAsModule A Q M) :=
  inferInstanceAs (AddCommGroup (DirectSum Q (vertexSpace A Q M)))

/-- The left `pathAlgebra A Q`-module structure on `ringAsModule A Q M`, induced by `ringToEnd`. -/
noncomputable instance instModulePathAlgebraRingAsModule :
    Module (pathAlgebra A Q) (ringAsModule A Q M) :=
  Module.compHom (DirectSum Q (vertexSpace A Q M)) (ringToEnd A Q M)

/-- The bundled `ModuleCat.{max v t} (pathAlgebra A Q)` object carried by `ringAsModule A Q M`. -/
@[expose]
noncomputable def ringAsModuleCat : ModuleCat.{max v t} (pathAlgebra A Q) :=
  ModuleCat.of (pathAlgebra A Q) (ringAsModule A Q M)

/-- Underlying `A`-linear equivalence identifying `ringAsModuleCat A Q M` (with scalars restricted
along `coeffRingHom A Q`) with the direct sum `⨁ v : Q, M.obj v`. -/
noncomputable def ringAsModuleEquiv :
    let _ : Module A (ringAsModuleCat A Q M) :=
      Module.compHom (ringAsModuleCat A Q M) (coeffRingHom A Q)
    ringAsModuleCat A Q M ≃ₗ[A] DirectSum Q (vertexSpace A Q M) :=
  let _ : Module A (ringAsModuleCat A Q M) :=
    Module.compHom (ringAsModuleCat A Q M) (coeffRingHom A Q)
  { toFun := id
    invFun := id
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun r x ↦ ringToEnd_coeffRingHom_apply A Q M r x }

/-- Under `ringAsModuleEquiv`, `pathAlgebra A Q` acts via `ringToEnd`. -/
@[simp, grind =]
theorem ringAsModuleEquiv_map_smul (f : pathAlgebra A Q) (x : ringAsModuleCat A Q M) :
    ringAsModuleEquiv A Q M (f • x) = ringToEnd A Q M f (ringAsModuleEquiv A Q M x) :=
  (rfl)

/-- Inclusion of vertex space `M.obj v` into `ringAsModuleCat A Q M` (as an `A`-linear map). -/
noncomputable def ringOfVertex (v : Q) :
    let _ : Module A (ringAsModuleCat A Q M) :=
      Module.compHom (ringAsModuleCat A Q M) (coeffRingHom A Q)
    vertexSpace A Q M v →ₗ[A] ringAsModuleCat A Q M :=
  let _ : Module A (ringAsModuleCat A Q M) :=
    Module.compHom (ringAsModuleCat A Q M) (coeffRingHom A Q)
  (ringAsModuleEquiv A Q M).symm.toLinearMap.comp (DirectSum.lof A Q (vertexSpace A Q M) v)

/-- Projection from `ringAsModuleCat A Q M` onto vertex space `M.obj v` (as an `A`-linear map). -/
noncomputable def ringToVertex (v : Q) :
    let _ : Module A (ringAsModuleCat A Q M) :=
      Module.compHom (ringAsModuleCat A Q M) (coeffRingHom A Q)
    ringAsModuleCat A Q M →ₗ[A] vertexSpace A Q M v :=
  let _ : Module A (ringAsModuleCat A Q M) :=
    Module.compHom (ringAsModuleCat A Q M) (coeffRingHom A Q)
  (DirectSum.component A Q (vertexSpace A Q M) v).comp (ringAsModuleEquiv A Q M).toLinearMap

/-- `ringAsModuleEquiv` sends `ringOfVertex v z` to `DirectSum.lof v z`. -/
@[simp]
theorem ringAsModuleEquiv_ringOfVertex (v : Q) (z : vertexSpace A Q M v) :
    ringAsModuleEquiv A Q M (ringOfVertex A Q M v z) = DirectSum.lof A Q (vertexSpace A Q M) v z :=
  (rfl)

/-- Projection `ringToVertex v` inverts `ringOfVertex v`. -/
@[simp]
theorem ringToVertex_ringOfVertex (v : Q) (z : vertexSpace A Q M v) :
    ringToVertex A Q M v (ringOfVertex A Q M v z) = z :=
  DirectSum.component.lof_self A v z

/-- `ringOfVertex v` is injective. -/
theorem ringOfVertex_injective (v : Q) : Function.Injective (ringOfVertex A Q M v) :=
  Function.LeftInverse.injective (ringToVertex_ringOfVertex A Q M v)

/-- A basis path `p : a ⟶ b` acts on `ringAsModuleCat A Q M` by transporting the `a`-component along
`M.map p` into the `b`-summand. -/
theorem ofPath_smul_ringAsModule {a b : Q} (p : _root_.Quiver.Path a b)
    (x : ringAsModuleCat A Q M) :
    (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • x =
      ringOfVertex A Q M b (mapₗ A Q M p (ringToVertex A Q M a x)) := by
  apply (ringAsModuleEquiv A Q M).injective
  rw [ringAsModuleEquiv_map_smul, ringToEnd_ofPath_apply, ringPathEnd_apply,
    ringAsModuleEquiv_ringOfVertex]
  rfl

/-- A basis path `p : a ⟶ b` acts on `ringOfVertex a z` as `ringOfVertex b (M.map p z)`. -/
@[simp]
theorem ofPath_smul_ringOfVertex {a b : Q} (p : _root_.Quiver.Path a b)
    (z : vertexSpace A Q M a) :
    (ofPath ⟨a, b, p⟩ : pathAlgebra A Q) • ringOfVertex A Q M a z =
      ringOfVertex A Q M b (mapₗ A Q M p z) := by
  rw [ofPath_smul_ringAsModule, ringToVertex_ringOfVertex]

/-- The vertex idempotent `eᵥ` acts on `ringAsModuleCat A Q M` as projection onto the
`v`-summand. -/
@[simp]
theorem vertexIdempotent_smul_ringAsModule (v : Q) (x : ringAsModuleCat A Q M) :
    (vertexIdempotent A v : pathAlgebra A Q) • x =
      ringOfVertex A Q M v (ringToVertex A Q M v x) := by
  rw [vertexIdempotent_eq_ofPath, ofPath_smul_ringAsModule, mapₗ_nil, LinearMap.id_coe, id_eq]

/-- The `v`-th vertex component of `ringAsModuleCat A Q M` is the range of `ringOfVertex v`. -/
theorem ringVertexComponent_ringAsModule (v : Q) :
    let _ : Module A (ringAsModuleCat A Q M) :=
      Module.compHom (ringAsModuleCat A Q M) (coeffRingHom A Q)
    ringVertexComponent A Q (ringAsModuleCat A Q M) v = LinearMap.range (ringOfVertex A Q M v) := by
  let _ : Module A (ringAsModuleCat A Q M) :=
    Module.compHom (ringAsModuleCat A Q M) (coeffRingHom A Q)
  refine Submodule.ext fun x ↦ ?_
  rw [mem_ringVertexComponent_iff, LinearMap.mem_range]
  constructor
  · intro h
    refine ⟨ringToVertex A Q M v x, ?_⟩
    rw [← vertexIdempotent_smul_ringAsModule, h]
  · rintro ⟨z, rfl⟩
    rw [vertexIdempotent_smul_ringAsModule, ringToVertex_ringOfVertex]

/-- `A`-linear isomorphism between `M.obj v` and `ringVertexComponent A Q (ringAsModuleCat M) v`. -/
noncomputable def ringVertexComponentEquiv (v : Q) :
    vertexSpace A Q M v ≃ₗ[A] ringVertexComponent A Q (ringAsModuleCat A Q M) v :=
  let _ : Module A (ringAsModuleCat A Q M) :=
    Module.compHom (ringAsModuleCat A Q M) (coeffRingHom A Q)
  (LinearEquiv.ofInjective (ringOfVertex A Q M v) (ringOfVertex_injective A Q M v)).trans
    (LinearEquiv.ofEq _ _ (ringVertexComponent_ringAsModule A Q M v).symm)

/-- Underlying value of `ringVertexComponentEquiv v z`. -/
@[simp]
theorem coe_ringVertexComponentEquiv_apply (v : Q) (z : vertexSpace A Q M v) :
    (ringVertexComponentEquiv A Q M v z).1 = ringOfVertex A Q M v z :=
  (rfl)

/-- `ringVertexComponentEquiv` intertwines `M.map p` with `ringPathMap`. -/
@[simp]
theorem ringPathMap_ringVertexComponentEquiv {a b : Q} (p : _root_.Quiver.Path a b)
    (z : vertexSpace A Q M a) :
    ringPathMap A Q (ringAsModuleCat A Q M) p (ringVertexComponentEquiv A Q M a z) =
      ringVertexComponentEquiv A Q M b (mapₗ A Q M p z) := by
  apply Subtype.ext
  exact ofPath_smul_ringOfVertex A Q M p z

private theorem ringVertexComponentEquiv_symm_ringPathMap {a b : Q} (p : _root_.Quiver.Path a b)
    (y : ringVertexComponent A Q (ringAsModuleCat A Q M) a) :
    (ringVertexComponentEquiv A Q M b).symm (ringPathMap A Q (ringAsModuleCat A Q M) p y) =
      mapₗ A Q M p ((ringVertexComponentEquiv A Q M a).symm y) := by
  rw [LinearEquiv.symm_apply_eq, ← ringPathMap_ringVertexComponentEquiv]
  exact congrArg _ ((ringVertexComponentEquiv A Q M a).apply_symm_apply y).symm

/-- Smallness of `ringAsModule A Q M` in the representation universe `t`: because `Q` is finite,
the direct sum `⨁ v : Q, M.obj v` has a model in `Type t`. -/
instance small_ringAsModule : Small.{t} (ringAsModule A Q M) :=
  inferInstanceAs (Small.{t} (Π₀ i, vertexSpace A Q M i))

/-- The small model of `ringAsModule A Q M` in `ModuleCat.{t} (pathAlgebra A Q)`. -/
noncomputable def ringAsModuleShrink : ModuleCat.{t} (pathAlgebra A Q) :=
  ModuleCat.of (pathAlgebra A Q) (Shrink.{t} (ringAsModule A Q M))

/-- `pathAlgebra A Q`-linear isomorphism between `ringAsModuleShrink A Q M` and
`ringAsModuleCat A Q M`. -/
noncomputable def ringAsModuleShrinkEquiv :
    (ringAsModuleShrink A Q M : Type t) ≃ₗ[pathAlgebra A Q]
      (ringAsModuleCat A Q M : Type max v t) :=
  Shrink.linearEquiv (pathAlgebra A Q) (ringAsModule A Q M)

private noncomputable def ringVertexComponentShrinkEquiv (a : Q) :
    ringVertexComponent A Q (ringAsModuleShrink A Q M) a ≃ₗ[A]
      ringVertexComponent A Q (ringAsModuleCat A Q M) a where
  toFun x :=
    ⟨(ringAsModuleShrinkEquiv A Q M) x.1, by
      change (vertexIdempotent A a : pathAlgebra A Q) • (ringAsModuleShrinkEquiv A Q M) x.1 =
        (ringAsModuleShrinkEquiv A Q M) x.1
      rw [← (ringAsModuleShrinkEquiv A Q M).map_smul,
        (mem_ringVertexComponent_iff A Q (ringAsModuleShrink A Q M) a x.1).mp x.2]⟩
  invFun y :=
    ⟨(ringAsModuleShrinkEquiv A Q M).symm y.1, by
      change (vertexIdempotent A a : pathAlgebra A Q) • (ringAsModuleShrinkEquiv A Q M).symm y.1 =
        (ringAsModuleShrinkEquiv A Q M).symm y.1
      rw [← (ringAsModuleShrinkEquiv A Q M).symm.map_smul,
        (mem_ringVertexComponent_iff A Q (ringAsModuleCat A Q M) a y.1).mp y.2]⟩
  left_inv x := Subtype.ext ((ringAsModuleShrinkEquiv A Q M).symm_apply_apply _)
  right_inv y := Subtype.ext ((ringAsModuleShrinkEquiv A Q M).apply_symm_apply _)
  map_add' x y := Subtype.ext ((ringAsModuleShrinkEquiv A Q M).map_add _ _)
  map_smul' r x := Subtype.ext ((ringAsModuleShrinkEquiv A Q M).map_smul (coeffRingHom A Q r) _)

private noncomputable def ringVertexShrinkEquiv (a : Q) :
    ringVertexComponent A Q (ringAsModuleShrink A Q M) a ≃ₗ[A] vertexSpace A Q M a :=
  (ringVertexComponentShrinkEquiv A Q M a).trans (ringVertexComponentEquiv A Q M a).symm

private theorem ringVertexShrinkEquiv_ringPathMap {a b : Q} (p : _root_.Quiver.Path a b)
    (x : ringVertexComponent A Q (ringAsModuleShrink A Q M) a) :
    ringVertexShrinkEquiv A Q M b (ringPathMap A Q (ringAsModuleShrink A Q M) p x) =
      mapₗ A Q M p (ringVertexShrinkEquiv A Q M a x) := by
  have hstep : ringVertexComponentShrinkEquiv A Q M b
      (ringPathMap A Q (ringAsModuleShrink A Q M) p x) =
      ringPathMap A Q (ringAsModuleCat A Q M) p (ringVertexComponentShrinkEquiv A Q M a x) :=
    Subtype.ext ((ringAsModuleShrinkEquiv A Q M).map_smul (ofPath ⟨a, b, p⟩) _)
  change (ringVertexComponentEquiv A Q M b).symm
      (ringVertexComponentShrinkEquiv A Q M b (ringPathMap A Q (ringAsModuleShrink A Q M) p x)) = _
  rw [hstep]
  exact ringVertexComponentEquiv_symm_ringPathMap A Q M p _

/-- **Essential surjectivity in the representation universe `t`**: the representation carried by
`ringAsModuleShrink A Q M` is naturally isomorphic to `M`. -/
noncomputable def ringAsModuleShrinkIso :
    ringOfModule A Q (ringAsModuleShrink A Q M) ≅ M :=
  NatIso.ofComponents (fun a ↦ (ringVertexShrinkEquiv A Q M a).toModuleIso)
    fun {a b} p ↦ by
      change Q at a
      change Q at b
      exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ ringVertexShrinkEquiv_ringPathMap A Q M p x)

end RingAsModule

end RingRepToModule

section RingAsModuleIsoMax

variable (A : Type u) (Q : Type v) [Ring A] [_root_.Quiver.{w} Q] [Finite Q] [DecidableEq Q]
variable (M : QuiverRep.{u, v, w, max v t} A Q)

/-- In the direct-sum universe `max v t`, the representation carried by `ringAsModuleCat A Q M` is
canonically isomorphic to `M`. -/
noncomputable def ringAsModuleIso :
    ringOfModule A Q (ringAsModuleCat A Q M) ≅ M :=
  NatIso.ofComponents (fun a ↦ (ringVertexComponentEquiv A Q M a).toModuleIso.symm)
    fun {a b} p ↦ by
      change Q at a
      change Q at b
      exact ModuleCat.hom_ext
        (LinearMap.ext fun x ↦ ringVertexComponentEquiv_symm_ringPathMap A Q M p x)

end RingAsModuleIsoMax

/-! ### The additive categorical equivalence `QuiverRep A Q ≌ ModuleCat (pathAlgebra A Q)` -/

section RingEquivalence

variable (A : Type u) (Q : Type v) [Ring A] [_root_.Quiver.{w} Q] [Finite Q]

/-- `ringOfModuleFunctor A Q` is essentially surjective for any ring `A` and finite-vertex quiver
`Q`. -/
instance instEssSurjRingOfModuleFunctor : (ringOfModuleFunctor.{u, v, w, t} A Q).EssSurj where
  mem_essImage M := by
    classical
    exact ⟨ringAsModuleShrink A Q M, ⟨ringAsModuleShrinkIso A Q M⟩⟩

/-- `ringOfModuleFunctor A Q` is an equivalence of categories. -/
instance instIsEquivalenceRingOfModuleFunctor :
    (ringOfModuleFunctor.{u, v, w, t} A Q).IsEquivalence where

/-- **Equivalence between quiver representations over an arbitrary associative unital ring `A`
and left modules over the path algebra `pathAlgebra A Q`** (for any finite-vertex quiver `Q`). -/
noncomputable def _root_.TauCeti.quiverRepRingEquivalence :
    QuiverRep.{u, v, w, t} A Q ≌ ModuleCat.{t} (pathAlgebra A Q) :=
  (ringOfModuleFunctor.{u, v, w, t} A Q).asEquivalence.symm

/-- The inverse functor of `TauCeti.quiverRepRingEquivalence` is `ringOfModuleFunctor A Q`. -/
@[simp]
theorem _root_.TauCeti.quiverRepRingEquivalence_inverse :
    (quiverRepRingEquivalence.{u, v, w, t} A Q).inverse = ringOfModuleFunctor A Q :=
  (rfl)

/-- The forward functor of `TauCeti.quiverRepRingEquivalence` is additive. -/
instance instAdditiveQuiverRepRingEquivalenceFunctor :
    (quiverRepRingEquivalence.{u, v, w, t} A Q).functor.Additive := by
  let e := quiverRepRingEquivalence.{u, v, w, t} A Q
  have : e.symm.functor.Additive := inferInstanceAs (ringOfModuleFunctor A Q).Additive
  exact inferInstanceAs e.symm.inverse.Additive

/-- The inverse functor of `TauCeti.quiverRepRingEquivalence` is additive. -/
instance instAdditiveQuiverRepRingEquivalenceInverse :
    (quiverRepRingEquivalence.{u, v, w, t} A Q).inverse.Additive :=
  inferInstanceAs (ringOfModuleFunctor A Q).Additive

/-- On objects in an arbitrary universe `t`, the forward direction of `quiverRepRingEquivalence` is
canonically isomorphic to `ringAsModuleShrink A Q M`. -/
noncomputable def _root_.TauCeti.quiverRepRingEquivalenceFunctorObjShrinkIso [DecidableEq Q]
    (M : QuiverRep.{u, v, w, t} A Q) :
    (quiverRepRingEquivalence.{u, v, w, t} A Q).functor.obj M ≅ ringAsModuleShrink A Q M :=
  (ringOfModuleFunctorFullyFaithful A Q).preimageIso
    ((ringOfModuleFunctor.{u, v, w, t} A Q).objObjPreimageIso M ≪≫
      (ringAsModuleShrinkIso A Q M).symm)

/-- On objects in the direct-sum universe `max v t`, the forward direction of
`quiverRepRingEquivalence` is canonically isomorphic to `ringAsModuleCat A Q M`. -/
noncomputable def _root_.TauCeti.quiverRepRingEquivalenceFunctorObjIso [DecidableEq Q]
    (M : QuiverRep.{u, v, w, max v t} A Q) :
    (quiverRepRingEquivalence.{u, v, w, max v t} A Q).functor.obj M ≅ ringAsModuleCat A Q M :=
  (ringOfModuleFunctorFullyFaithful A Q).preimageIso
    ((ringOfModuleFunctor.{u, v, w, max v t} A Q).objObjPreimageIso M ≪≫
      (ringAsModuleIso A Q M).symm)

/-- Restricting scalars along `coeffRingHom A Q`, the underlying `A`-module of
`(quiverRepRingEquivalence A Q).functor.obj M` is `A`-linearly isomorphic to the direct sum
`⨁ v : Q, M.obj v`. -/
noncomputable def _root_.TauCeti.quiverRepRingEquivalenceFunctorObjLinearEquivDirectSum
    [DecidableEq Q] (M : QuiverRep.{u, v, w, t} A Q) :
    ((ModuleCat.restrictScalars (coeffRingHom A Q)).obj
        ((quiverRepRingEquivalence.{u, v, w, t} A Q).functor.obj M)) ≃ₗ[A]
      DirectSum Q (vertexSpace A Q M) :=
  let e₁ := ((ModuleCat.restrictScalars (coeffRingHom A Q)).mapIso
    (quiverRepRingEquivalenceFunctorObjShrinkIso A Q M)).toLinearEquiv
  let e₂ : ((ModuleCat.restrictScalars (coeffRingHom A Q)).obj (ringAsModuleShrink A Q M)) ≃ₗ[A]
      DirectSum Q (vertexSpace A Q M) :=
    { toFun := fun x ↦ ringAsModuleEquiv A Q M ((ringAsModuleShrinkEquiv A Q M) x)
      invFun := fun y ↦ (ringAsModuleShrinkEquiv A Q M).symm ((ringAsModuleEquiv A Q M).symm y)
      left_inv := fun _ ↦ (ringAsModuleShrinkEquiv A Q M).symm_apply_apply _
      right_inv := fun _ ↦ (ringAsModuleShrinkEquiv A Q M).apply_symm_apply _
      map_add' := fun _ _ ↦ (ringAsModuleShrinkEquiv A Q M).map_add _ _
      map_smul' := fun r x ↦ by
        let x' : ringAsModuleShrink A Q M := x
        change ringAsModuleEquiv A Q M
            ((ringAsModuleShrinkEquiv A Q M) (coeffRingHom A Q r • x')) =
          r • ringAsModuleEquiv A Q M ((ringAsModuleShrinkEquiv A Q M) x')
        rw [(ringAsModuleShrinkEquiv A Q M).map_smul, ringAsModuleEquiv_map_smul,
          ringToEnd_coeffRingHom_apply] }
  e₁.trans e₂

/-- Restricting scalars along `coeffRingHom A Q`, the underlying `A`-module of
`(quiverRepRingEquivalence A Q).functor.obj M` is `A`-linearly isomorphic to the finite product
`∀ v : Q, M.obj v`. -/
noncomputable def _root_.TauCeti.quiverRepRingEquivalenceFunctorObjLinearEquivPi
    (M : QuiverRep.{u, v, w, t} A Q) :
    ((ModuleCat.restrictScalars (coeffRingHom A Q)).obj
        ((quiverRepRingEquivalence.{u, v, w, t} A Q).functor.obj M)) ≃ₗ[A]
      (∀ v : Q, vertexSpace A Q M v) := by
  classical
  let _ := Fintype.ofFinite Q
  exact (quiverRepRingEquivalenceFunctorObjLinearEquivDirectSum A Q M).trans
    (DirectSum.linearEquivFunOnFintype A Q (vertexSpace A Q M))

end RingEquivalence

/-! ### Regular representation and opposite endomorphism ring isomorphism -/

section RegularRepresentation

variable (A : Type u) (Q : Type v) [Ring A] [_root_.Quiver.{w} Q] [Finite Q]

/-- **The regular representation of `Q` over `A`**: the image of the regular left
`pathAlgebra A Q`-module `pathAlgebra A Q` under `ringOfModuleFunctor A Q` (corresponding to
`∐ x, A[Q(x, -)]` in `QuiverRep A Q`). -/
@[expose]
noncomputable def regularRep : QuiverRep.{u, v, w, max u v w} A Q :=
  ringOfModule A Q (ModuleCat.of (pathAlgebra A Q) (pathAlgebra A Q))

/-- Definitional formula for `regularRep A Q`. -/
theorem regularRep_def :
    regularRep A Q = ringOfModule A Q (ModuleCat.of (pathAlgebra A Q) (pathAlgebra A Q)) := (rfl)

/-- `regularRep A Q` is the image of the regular left `pathAlgebra A Q`-module under
`(quiverRepRingEquivalence A Q).inverse`. -/
theorem regularRep_eq_inverse_obj :
    regularRep A Q = (quiverRepRingEquivalence.{u, v, w, max u v w} A Q).inverse.obj
      (ModuleCat.of (pathAlgebra A Q) (pathAlgebra A Q)) := (rfl)

/-- Vertex module of `regularRep A Q` at `v`. -/
@[simp]
theorem regularRep_obj (v : Q) :
    (regularRep A Q).obj v = ModuleCat.of A
      (ringVertexComponent A Q (ModuleCat.of (pathAlgebra A Q) (pathAlgebra A Q)) v) := (rfl)

/-- **Endomorphism ring identification**: for any associative unital ring `A` and finite-vertex
quiver `Q`, the path algebra `pathAlgebra A Q` is ring-isomorphic to the opposite endomorphism ring
`(End (regularRep A Q))ᵐᵒᵖ` of the regular representation `regularRep A Q` (matching the covariant
variance of `End_R(R)ᵐᵒᵖ ≃+* R`). -/
noncomputable def _root_.TauCeti.PathAlgebra.ringEquivEndRegularRepMulOpposite :
    pathAlgebra A Q ≃+* (End (regularRep A Q))ᵐᵒᵖ where
  toFun f := MulOpposite.op (End.of
    (ringHomOfModule A Q (ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q) f))))
  invFun g := (moduleHomOfRingRepHom A Q g.unop.asHom) (1 : pathAlgebra A Q)
  left_inv f := by
    change (moduleHomOfRingRepHom A Q
      (ringHomOfModule A Q (ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q) f)))) 1 = f
    rw [moduleHomOfRingRepHom_ringHomOfModule]
    exact one_mul f
  right_inv g := by
    apply MulOpposite.unop_injective
    apply End.ext
    let φ : ringOfModule A Q (ModuleCat.of (pathAlgebra A Q) (pathAlgebra A Q)) ⟶
        ringOfModule A Q (ModuleCat.of (pathAlgebra A Q) (pathAlgebra A Q)) := g.unop.asHom
    have hmul : ModuleCat.ofHom
        (LinearMap.mulRight (pathAlgebra A Q) ((moduleHomOfRingRepHom A Q φ) 1)) =
        moduleHomOfRingRepHom A Q φ := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      change x * (moduleHomOfRingRepHom A Q φ) 1 = (moduleHomOfRingRepHom A Q φ) x
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    change ringHomOfModule A Q
      (ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q)
        ((moduleHomOfRingRepHom A Q φ) 1))) = φ
    rw [hmul, ringHomOfModule_moduleHomOfRingRepHom]
  map_mul' f g := by
    apply MulOpposite.unop_injective
    apply End.ext
    change ringHomOfModule A Q (ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q) (f * g))) =
      ringHomOfModule A Q (ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q) f)) ≫
        ringHomOfModule A Q (ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q) g))
    rw [← ringHomOfModule_comp]
    refine congrArg (ringHomOfModule A Q) (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    exact (mul_assoc x f g).symm
  map_add' f g := by
    apply MulOpposite.unop_injective
    apply End.ext
    change ringHomOfModule A Q (ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q) (f + g))) =
      ringHomOfModule A Q (ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q) f)) +
        ringHomOfModule A Q (ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q) g))
    have hadd : ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q) (f + g)) =
        ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q) f) +
          ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q) g) :=
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ mul_add x f g)
    rw [hadd]
    exact (ringOfModuleFunctor A Q).map_add

/-- Forward evaluation of `ringEquivEndRegularRepMulOpposite A Q` on `f : pathAlgebra A Q` is the
opposite of the representation endomorphism induced by right multiplication by `f`. -/
@[simp]
theorem _root_.TauCeti.PathAlgebra.ringEquivEndRegularRepMulOpposite_apply (f : pathAlgebra A Q) :
    (ringEquivEndRegularRepMulOpposite A Q f).unop.asHom =
      ringHomOfModule A Q (ModuleCat.ofHom (LinearMap.mulRight (pathAlgebra A Q) f)) := (rfl)

/-- Inverse evaluation of `ringEquivEndRegularRepMulOpposite A Q` reads off the image of `1` under
the glued `pathAlgebra A Q`-module endomorphism. -/
@[simp]
theorem _root_.TauCeti.PathAlgebra.ringEquivEndRegularRepMulOpposite_symm_apply
    (g : (End (regularRep A Q))ᵐᵒᵖ) :
    (ringEquivEndRegularRepMulOpposite A Q).symm g =
      (moduleHomOfRingRepHom A Q g.unop.asHom) 1 := (rfl)

end RegularRepresentation

/-! ### Transfer of chain conditions, Grothendieck abelian structure, and local Noetherianity -/

section ChainConditionTransfer

variable (A : Type u) (Q : Type v) [Ring A] [_root_.Quiver.{w} Q] [Finite Q]

/-- `quiverRepRingEquivalence` preserves and reflects Noetherian objects. -/
@[grind =]
theorem isNoetherianObject_ringEquiv_iff (M : QuiverRep.{u, v, w, t} A Q) :
    IsNoetherianObject ((quiverRepRingEquivalence.{u, v, w, t} A Q).functor.obj M) ↔
      IsNoetherianObject M :=
  (quiverRepRingEquivalence.{u, v, w, t} A Q).isNoetherianObject_functor_obj_iff M

/-- `quiverRepRingEquivalence` preserves and reflects Artinian objects. -/
@[grind =]
theorem isArtinianObject_ringEquiv_iff (M : QuiverRep.{u, v, w, t} A Q) :
    IsArtinianObject ((quiverRepRingEquivalence.{u, v, w, t} A Q).functor.obj M) ↔
      IsArtinianObject M :=
  (quiverRepRingEquivalence.{u, v, w, t} A Q).isArtinianObject_functor_obj_iff M

/-- `quiverRepRingEquivalence` preserves and reflects finite-length objects. -/
@[simp, grind =]
theorem isFiniteLengthObject_ringEquiv_iff (M : QuiverRep.{u, v, w, t} A Q) :
    IsFiniteLengthObject ((quiverRepRingEquivalence.{u, v, w, t} A Q).functor.obj M) ↔
      IsFiniteLengthObject M := by
  rw [CategoryTheory.isFiniteLengthObject_iff, CategoryTheory.isFiniteLengthObject_iff,
    isArtinianObject_ringEquiv_iff, isNoetherianObject_ringEquiv_iff]

/-- A representation `M : QuiverRep A Q` is a Noetherian object if and only if its corresponding
`pathAlgebra A Q`-module is left Noetherian. -/
theorem isNoetherianObject_iff_isNoetherian_ringEquiv (M : QuiverRep.{u, v, w, t} A Q) :
    IsNoetherianObject M ↔
      IsNoetherian (pathAlgebra A Q)
        ((quiverRepRingEquivalence.{u, v, w, t} A Q).functor.obj M) := by
  rw [← isNoetherianObject_ringEquiv_iff A Q M, ModuleCat.isNoetherianObject_iff]

/-- A representation `M : QuiverRep A Q` is an Artinian object if and only if its corresponding
`pathAlgebra A Q`-module is left Artinian. -/
theorem isArtinianObject_iff_isArtinian_ringEquiv (M : QuiverRep.{u, v, w, t} A Q) :
    IsArtinianObject M ↔
      IsArtinian (pathAlgebra A Q)
        ((quiverRepRingEquivalence.{u, v, w, t} A Q).functor.obj M) := by
  rw [← isArtinianObject_ringEquiv_iff A Q M, ModuleCat.isArtinianObject_iff]

/-- Over any ring `A` and finite-vertex quiver `Q`, `QuiverRep.{u, v, w, max u v w} A Q` is a
`(max u v w)`-Grothendieck abelian category (transported from `ModuleCat (pathAlgebra A Q)` via
`quiverRepRingEquivalence`). -/
instance isGrothendieckAbelian_of_finite :
    IsGrothendieckAbelian.{max u v w} (QuiverRep.{u, v, w, max u v w} A Q) :=
  IsGrothendieckAbelian.of_equivalence
    (quiverRepRingEquivalence.{u, v, w, max u v w} A Q).symm

/-- **Local Noetherianity of `QuiverRep A Q` equals left Noetherianity of `pathAlgebra A Q`**:
for any ring `A : Type u` and finite-vertex quiver `Q : Type v` with arrows in `Type w`,
`QuiverRep.{u, v, w, max u v w} A Q` is locally Noetherian if and only if `pathAlgebra A Q` is a
left Noetherian ring. -/
theorem isLocallyNoetherianCat_iff_isNoetherianRing_pathAlgebra :
    IsLocallyNoetherianCat.{max u v w} (QuiverRep.{u, v, w, max u v w} A Q) ↔
      IsNoetherianRing (pathAlgebra A Q) :=
  ((quiverRepRingEquivalence.{u, v, w, max u v w} A Q).isLocallyNoetherianCat_iff).trans
    (ModuleCat.isLocallyNoetherianCat_iff (pathAlgebra A Q))

/-- **Left Artinianity of `pathAlgebra A Q` equals Artinianity of the regular representation**:
`pathAlgebra A Q` is a left Artinian ring if and only if `regularRep A Q` is an Artinian object in
`QuiverRep A Q`. -/
theorem isArtinianRing_pathAlgebra_iff_isArtinianObject_regularRep :
    IsArtinianRing (pathAlgebra A Q) ↔ IsArtinianObject (regularRep A Q) := by
  have h1 : IsArtinianObject (regularRep A Q) ↔
      IsArtinianObject (ModuleCat.of (pathAlgebra A Q) (pathAlgebra A Q)) :=
    (quiverRepRingEquivalence.{u, v, w, max u v w} A Q).symm.isArtinianObject_functor_obj_iff
      (ModuleCat.of (pathAlgebra A Q) (pathAlgebra A Q))
  rw [h1, ModuleCat.isArtinianObject_iff, isArtinianRing_iff]

/-- **Left Noetherianity of `pathAlgebra A Q` equals Noetherianity of the regular representation**:
`pathAlgebra A Q` is a left Noetherian ring if and only if `regularRep A Q` is a Noetherian object
in `QuiverRep A Q`. -/
theorem isNoetherianRing_pathAlgebra_iff_isNoetherianObject_regularRep :
    IsNoetherianRing (pathAlgebra A Q) ↔ IsNoetherianObject (regularRep A Q) := by
  have h1 : IsNoetherianObject (regularRep A Q) ↔
      IsNoetherianObject (ModuleCat.of (pathAlgebra A Q) (pathAlgebra A Q)) :=
    (quiverRepRingEquivalence.{u, v, w, max u v w} A Q).symm.isNoetherianObject_functor_obj_iff
      (ModuleCat.of (pathAlgebra A Q) (pathAlgebra A Q))
  rw [h1, ModuleCat.isNoetherianObject_iff, isNoetherianRing_iff]

end ChainConditionTransfer

/-- Same-universe specialization: `QuiverRep.{u, u, u, u} A Q` is locally Noetherian if and only if
`pathAlgebra A Q` is a left Noetherian ring. -/
theorem isLocallyNoetherianCat_iff_isNoetherianRing_pathAlgebra_sameUniv
    (A : Type u) (Q : Type u) [Ring A] [_root_.Quiver.{u} Q] [Finite Q] :
    IsLocallyNoetherianCat.{u} (QuiverRep.{u, u, u, u} A Q) ↔
      IsNoetherianRing (pathAlgebra A Q) :=
  isLocallyNoetherianCat_iff_isNoetherianRing_pathAlgebra A Q

end QuiverRep

/-! ### `[Nontrivial]` witnesses over genuinely noncommutative rings -/

namespace PathAlgebra

section NoncommWitnesses

/-- The finite noncommutative left Noetherian ring `M₂(𝔽₂)` used for `[Nontrivial]` noncommutative
path-algebra witnesses. -/
abbrev noncommMatrixTwoRing : Type := Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- `M₂(𝔽₂)` is genuinely noncommutative: `E₀₁` and `E₁₀` do not commute. -/
theorem exists_not_comm_noncommMatrixTwoRing :
    ∃ a b : noncommMatrixTwoRing, a * b ≠ b * a := by
  refine ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0,
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0, ?_⟩
  intro h
  have h00 := congrArg (fun M : noncommMatrixTwoRing ↦ M 0 0) h
  revert h00
  decide

/-- The path algebra of the $A_2$ quiver `TauCeti.Quiver.Kronecker (Fin 1)` over the noncommutative
ring `M₂(𝔽₂)` is genuinely noncommutative. -/
theorem exists_not_comm_pathAlgebra_noncommMatrixTwo_a2 :
    ∃ x y : pathAlgebra noncommMatrixTwoRing (Quiver.Kronecker (Fin 1)), x * y ≠ y * x := by
  have : Nonempty (Quiver.Kronecker (Fin 1)) := ⟨Quiver.Kronecker.src⟩
  obtain ⟨a, b, hab⟩ := exists_not_comm_noncommMatrixTwoRing
  refine ⟨coeffRingHom noncommMatrixTwoRing (Quiver.Kronecker (Fin 1)) a,
    coeffRingHom noncommMatrixTwoRing (Quiver.Kronecker (Fin 1)) b, fun h ↦ hab ?_⟩
  have hmul : coeffRingHom noncommMatrixTwoRing (Quiver.Kronecker (Fin 1)) (a * b) =
      coeffRingHom noncommMatrixTwoRing (Quiver.Kronecker (Fin 1)) (b * a) := by
    rw [map_mul, map_mul, h]
  exact coeffRingHom_injective noncommMatrixTwoRing (Quiver.Kronecker (Fin 1)) hmul

/-- The path algebra of the $A_2$ quiver `TauCeti.Quiver.Kronecker (Fin 1)` over the noncommutative
ring `M₂(𝔽₂)` is finite and hence left Noetherian (so `QuiverRep (M₂(𝔽₂)) A₂` is locally
Noetherian). -/
theorem isNoetherianRing_pathAlgebra_noncommMatrixTwo_a2 :
    IsNoetherianRing (pathAlgebra noncommMatrixTwoRing (Quiver.Kronecker (Fin 1))) := by
  have : Finite (Quiver.TotalPath (Quiver.Kronecker (Fin 1))) :=
    finite_paths_of_isAcyclic (V := Quiver.Kronecker (Fin 1)) Quiver.Kronecker.isAcyclic
  have : Finite (pathAlgebra noncommMatrixTwoRing (Quiver.Kronecker (Fin 1))) :=
    Finite.of_equiv (Quiver.TotalPath (Quiver.Kronecker (Fin 1)) → noncommMatrixTwoRing)
      Finsupp.equivFunOnFinite.symm
  exact isNoetherian_of_finite (pathAlgebra noncommMatrixTwoRing (Quiver.Kronecker (Fin 1)))
    (pathAlgebra noncommMatrixTwoRing (Quiver.Kronecker (Fin 1)))

/-- `QuiverRep (M₂(𝔽₂)) A₂` is a locally Noetherian Grothendieck abelian category over a genuinely
noncommutative ring. -/
theorem isLocallyNoetherianCat_quiverRep_noncommMatrixTwo_a2 :
    IsLocallyNoetherianCat.{0}
      (QuiverRep.{0, 0, 0, 0} noncommMatrixTwoRing (Quiver.Kronecker (Fin 1))) :=
  (QuiverRep.isLocallyNoetherianCat_iff_isNoetherianRing_pathAlgebra_sameUniv
    noncommMatrixTwoRing (Quiver.Kronecker (Fin 1))).mpr
    isNoetherianRing_pathAlgebra_noncommMatrixTwo_a2

/-- Negative witness: over the non-Noetherian ring `ℕ → ℤ`, the path algebra of the one-loop quiver
`TauCeti.Quiver.OneLoop` is not left Noetherian (equivalently, `QuiverRep (ℕ → ℤ) OneLoop` is not
locally Noetherian). -/
theorem not_isNoetherianRing_pathAlgebra_natArrowInt_oneLoop :
    ¬ IsNoetherianRing (pathAlgebra (ℕ → ℤ) Quiver.OneLoop) := by
  intro hNoeth
  let ev0 : pathAlgebra (ℕ → ℤ) Quiver.OneLoop →+* (ℕ → ℤ) :=
    { toFun := fun f ↦ (pathAlgebraBasis (ℕ → ℤ) Quiver.OneLoop).repr f
        ⟨Quiver.OneLoop.vertex, Quiver.OneLoop.vertex, _root_.Quiver.Path.nil⟩
      map_one' := by
        have h := pathAlgebraBasis_repr_coeffRingHom_nil (A := ℕ → ℤ) (Q := Quiver.OneLoop) 1
          Quiver.OneLoop.vertex
        rwa [map_one] at h
      map_mul' := fun f g ↦ pathAlgebraBasis_repr_mul_nil Quiver.OneLoop.vertex f g
      map_zero' := by simp
      map_add' := fun f g ↦ by simp }
  have hsurj : Function.Surjective ev0 := by
    intro r
    refine ⟨coeffRingHom (ℕ → ℤ) Quiver.OneLoop r, ?_⟩
    exact pathAlgebraBasis_repr_coeffRingHom_nil r Quiver.OneLoop.vertex
  exact ModuleCat.not_isNoetherianRing_nat_arrow_int
    (isNoetherianRing_of_surjective _ _ ev0 hsurj)

/-- Negative witness in categorical form: `QuiverRep.{0, 0, 0, 0} (ℕ → ℤ) OneLoop` is not locally
Noetherian. -/
theorem not_isLocallyNoetherianCat_quiverRep_natArrowInt_oneLoop :
    ¬ IsLocallyNoetherianCat.{0} (QuiverRep.{0, 0, 0, 0} (ℕ → ℤ) Quiver.OneLoop) := by
  rw [QuiverRep.isLocallyNoetherianCat_iff_isNoetherianRing_pathAlgebra_sameUniv]
  exact not_isNoetherianRing_pathAlgebra_natArrowInt_oneLoop

end NoncommWitnesses

end PathAlgebra

end TauCeti
