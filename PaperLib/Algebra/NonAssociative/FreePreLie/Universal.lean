module

public import PaperLib.Algebra.NonAssociative.FreePreLie.Tree
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

/-!
# Universal Enveloping Action and Free Pre-Lie Algebras over Free Modules

This module develops the universal enveloping left action of any left pre-Lie algebra over an
arbitrary commutative ring `R`, extends the basis-indexed universal property of `TreeAlg R I` to
free `R`-modules, constructs the canonical free left pre-Lie `R`-algebra `FreePreLie R V` on any
free `R`-module `V` (`[Module.Free R V]`, automatically covering all vector spaces over any field),
establishes functoriality and surjectivity preservation, and exhibits nontriviality,
non-commutativity, and non-associativity witnesses on `FreePreLie R R` and
`FreePreLie R (Fin 2 → R)`.

## Main declarations

- `NonUnitalAlgHom.toLieHom`: commutator Lie algebra homomorphism underlying a `NonUnitalAlgHom`
  between Lie-admissible `R`-algebras.
- `LeftPreLieAlgebra.envActHom`, `LeftPreLieAlgebra.envAct`, `LeftPreLieAlgebra.map_envAct`,
  `LeftPreLieAlgebra.asEnvelopingModule`, `LeftPreLieAlgebra.isScalarTower_asEnvelopingModule`:
  universal enveloping algebra representation `U(A) →ₐ[R] End_R(A)` and natural left action
  `envAct u y` extending left pre-Lie multiplication.
- `TreeAlg.embed`, `TreeAlg.embed_basis`, `TreeAlg.embed_injective`,
  `TreeAlg.size_mem_support_embed`, `TreeAlg.rootDegree_mem_support_embed`,
  `TreeAlg.liftLinear`, `TreeAlg.liftLinear_embed`, `TreeAlg.hom_ext_of_basis`,
  `TreeAlg.liftLinearEquiv`: basis-indexed linear embedding and universal property of `TreeAlg R I`.
- `FreePreLie`, `FreePreLie.toTreeAlgLinearEquiv`, `FreePreLie.toTreeAlgHom`,
  `FreePreLie.ofTreeAlgHom`, `FreePreLie.ι`, `FreePreLie.ι_injective`, `FreePreLie.lift`,
  `FreePreLie.lift_ι`, `FreePreLie.nonUnitalAlgHom_ext`, `FreePreLie.liftEquiv`,
  `FreePreLie.map`, `FreePreLie.map_ι`, `FreePreLie.map_id`, `FreePreLie.map_comp`,
  `FreePreLie.map_surjective_of_surjective`: canonical free left pre-Lie `R`-algebra on any free
  `R`-module `V`.
- `FreePreLie.ι_one_ne_zero`, `FreePreLie.associator_ι_one_ne_zero`,
  `FreePreLie.ι_one_mul_sq_ne_sq_mul`, `FreePreLie.mul_not_comm_finTwo`: characteristic-free
  witnesses for nontriviality, non-associativity, and non-commutativity.
-/

@[expose] public section

universe u v w

/-! ### 1. Lie Homomorphism View of `NonUnitalAlgHom` and Enveloping Action -/

namespace NonUnitalAlgHom
section LieAdmissible
variable {R A B : Type*} [CommRing R] [LieAdmissibleRing A] [LieAdmissibleAlgebra R A]
  [LieAdmissibleRing B] [LieAdmissibleAlgebra R B]

/-- View a non-unital `R`-algebra homomorphism between Lie-admissible `R`-algebras as a Lie
algebra homomorphism for the commutator bracket `⁅x, y⁆ = x * y - y * x`. -/
def toLieHom (φ : A →ₙₐ[R] B) : A →ₗ⁅R⁆ B where
  toFun := φ
  map_add' := φ.map_add
  map_smul' := φ.map_smul
  map_lie' {x y} := by simp only [Ring.lie_def, map_sub, map_mul]

/-- The underlying function of `φ.toLieHom` is `φ`. -/
@[simp]
theorem coe_toLieHom (φ : A →ₙₐ[R] B) : ⇑φ.toLieHom = φ := rfl

/-- Pointwise evaluation of `φ.toLieHom` equals `φ x`. -/
theorem toLieHom_apply (φ : A →ₙₐ[R] B) (x : A) : φ.toLieHom x = φ x := rfl

end LieAdmissible
end NonUnitalAlgHom

namespace LeftPreLieAlgebra
section EnvelopingAct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type v} {A : Type u} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

variable (R A) in
/-- Canonical `R`-algebra homomorphism `UniversalEnvelopingAlgebra R A →ₐ[R] Module.End R A`
extending left pre-Lie multiplication `x ↦ LinearMap.mulLeft R x`. -/
noncomputable def envActHom : UniversalEnvelopingAlgebra R A →ₐ[R] Module.End R A :=
  UniversalEnvelopingAlgebra.lift R (mulLeftLieHom R A)

/-- Definitional unfolding of `LeftPreLieAlgebra.envActHom`. -/
theorem envActHom_def :
    envActHom R A = UniversalEnvelopingAlgebra.lift R (mulLeftLieHom R A) := rfl

/-- Universal enveloping left action of `u : UniversalEnvelopingAlgebra R A` on `y : A`. -/
noncomputable def envAct (u : UniversalEnvelopingAlgebra R A) (y : A) : A :=
  envActHom R A u y

/-- Definitional unfolding of `LeftPreLieAlgebra.envAct`. -/
theorem envAct_def (u : UniversalEnvelopingAlgebra R A) (y : A) :
    envAct u y = envActHom R A u y := rfl

@[simp, grind =]
theorem envAct_one (y : A) : envAct (1 : UniversalEnvelopingAlgebra R A) y = y := by
  simp [envAct_def]

@[simp, grind =]
theorem envAct_algebraMap (r : R) (y : A) :
    envAct (algebraMap R (UniversalEnvelopingAlgebra R A) r) y = r • y := by
  simp [envAct_def, Algebra.algebraMap_eq_smul_one]

/-- On canonical Lie generators `ι R x`, `envAct` acts by left pre-Lie multiplication `x * y`. -/
theorem envAct_ι (x y : A) : envAct (UniversalEnvelopingAlgebra.ι R x) y = x * y := by
  rw [envAct_def, envActHom_def, UniversalEnvelopingAlgebra.lift_ι_apply, mulLeftLieHom_apply]

/-- `simp`-normal form of `LeftPreLieAlgebra.envAct_ι`. -/
@[simp, grind =]
theorem envAct_ι' (x y : A) :
    envAct (UniversalEnvelopingAlgebra.mkAlgHom R A (TensorAlgebra.ι R x)) y = x * y := by
  simpa only [UniversalEnvelopingAlgebra.ι_apply] using envAct_ι x y

@[simp, grind =]
theorem envAct_mul (u v : UniversalEnvelopingAlgebra R A) (y : A) :
    envAct (u * v) y = envAct u (envAct v y) := by
  simp [envAct_def, map_mul]

@[simp, grind =]
theorem envAct_zero_left (y : A) : envAct (0 : UniversalEnvelopingAlgebra R A) y = 0 := by
  simp [envAct_def]

@[simp, grind =]
theorem envAct_zero_right (u : UniversalEnvelopingAlgebra R A) : envAct u (0 : A) = 0 := by
  simp [envAct_def]

@[simp, grind =]
theorem envAct_add_left (u v : UniversalEnvelopingAlgebra R A) (y : A) :
    envAct (u + v) y = envAct u y + envAct v y := by
  simp [envAct_def]

@[simp, grind =]
theorem envAct_add_right (u : UniversalEnvelopingAlgebra R A) (y z : A) :
    envAct u (y + z) = envAct u y + envAct u z := by
  simp [envAct_def]

@[simp, grind =]
theorem envAct_smul_left (r : R) (u : UniversalEnvelopingAlgebra R A) (y : A) :
    envAct (r • u) y = r • envAct u y := by
  simp [envAct_def]

@[simp, grind =]
theorem envAct_smul_right (u : UniversalEnvelopingAlgebra R A) (r : R) (y : A) :
    envAct u (r • y) = r • envAct u y := by
  simp [envAct_def]

/-- Every non-unital `R`-algebra homomorphism `φ : A →ₙₐ[R] B` between left pre-Lie `R`-algebras
intertwines the universal enveloping action `envAct`. -/
theorem map_envAct {B : Type*} [LeftPreLieRing B] [LeftPreLieAlgebra R B]
    (φ : A →ₙₐ[R] B) (u : UniversalEnvelopingAlgebra R A) (y : A) :
    φ (envAct u y) = envAct (TauCeti.UniversalEnvelopingAlgebra.map R φ.toLieHom u) (φ y) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing y with
  | ι x =>
    rw [envAct_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι, envAct_ι,
      NonUnitalAlgHom.toLieHom_apply, map_mul]
  | algebraMap r =>
    rw [envAct_algebraMap, AlgHom.commutes, envAct_algebraMap, map_smul]
  | add u v ihu ihv =>
    rw [envAct_add_left, map_add, map_add, envAct_add_left, ihu, ihv]
  | mul u v ihu ihv =>
    rw [envAct_mul, map_mul, envAct_mul, ihu, ihv]

variable (R A) in
/-- Module structure on a left pre-Lie `R`-algebra `A` over `UniversalEnvelopingAlgebra R A`
induced by `envActHom R A` (marked `@[instance_reducible]` rather than a global instance to avoid
scalar diamonds). -/
@[instance_reducible]
noncomputable def asEnvelopingModule : Module (UniversalEnvelopingAlgebra R A) A :=
  Module.compHom A (envActHom R A).toRingHom

/-- Scalar multiplication under `asEnvelopingModule R A` agrees with `envAct`. -/
theorem asEnvelopingModule_smul_def (u : UniversalEnvelopingAlgebra R A) (y : A) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (asEnvelopingModule R A).toSMul) u y = envAct u y :=
  rfl

/-- Canonical Lie generators `ι R x` act via `asEnvelopingModule R A` by left multiplication. -/
theorem asEnvelopingModule_ι_smul (x y : A) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (asEnvelopingModule R A).toSMul)
      (UniversalEnvelopingAlgebra.ι R x) y = x * y :=
  envAct_ι x y

/-- Scalar-tower compatibility between `R` and `UniversalEnvelopingAlgebra R A` acting on `A` via
`asEnvelopingModule R A`. -/
theorem isScalarTower_asEnvelopingModule :
    @IsScalarTower R (UniversalEnvelopingAlgebra R A) A _
      (asEnvelopingModule R A).toSMul _ := by
  let _ := asEnvelopingModule R A
  exact ⟨fun r u y ↦ envAct_smul_left r u y⟩

end EnvelopingAct
end LeftPreLieAlgebra

/-! ### 2. Basis-Indexed Universal Property of `TreeAlg R I` -/

namespace TreeAlg
section BasisUniversal

variable {R : Type v} {I : Type u} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Canonical `R`-linear embedding of an `R`-module `V` with basis `b : Module.Basis I R V` into
`TreeAlg R I`, sending `b i ↦ single R (DecoratedTree.leaf i) 1`. -/
noncomputable def embed (b : Module.Basis I R V) : V →ₗ[R] TreeAlg R I :=
  b.constr ℕ fun i ↦ single R (DecoratedTree.leaf i) 1

/-- Definitional unfolding of `TreeAlg.embed`. -/
theorem embed_def (b : Module.Basis I R V) :
    embed b = b.constr ℕ fun i ↦ single R (DecoratedTree.leaf i) 1 := rfl

@[simp, grind =]
theorem embed_basis (b : Module.Basis I R V) (i : I) :
    embed b (b i) = single R (DecoratedTree.leaf i) 1 :=
  b.constr_basis ℕ _ i

/-- Expansion of `TreeAlg.embed b v` in the basis representation of `v`. -/
theorem embed_apply (b : Module.Basis I R V) (v : V) :
    embed b v = (b.repr v).sum fun i r ↦ single R (DecoratedTree.leaf i) r := by
  rw [embed_def, b.constr_apply]
  refine Finsupp.sum_congr fun i _ ↦ ?_
  rw [smul_single_one]

@[simp, grind =]
theorem toFinsupp_embed_leaf (b : Module.Basis I R V) (v : V) (i : I) :
    (embed b v).toFinsupp (DecoratedTree.leaf i) = b.repr v i := by
  let L : V →ₗ[R] R :=
    { toFun := fun x ↦ (embed b x).toFinsupp (DecoratedTree.leaf i)
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  have hL : L = b.coord i := b.ext fun j ↦ by
    classical
    simp [L, embed_basis, Finsupp.single_apply, DecoratedTree.leaf_inj]
  simpa [L] using LinearMap.congr_fun hL v

/-- `TreeAlg.embed b` is injective for every basis `b`. -/
theorem embed_injective (b : Module.Basis I R V) : Function.Injective (embed b) := by
  intro v₁ v₂ h
  apply b.repr.injective
  ext i
  have h' := congrArg (fun x : TreeAlg R I ↦ x.toFinsupp (DecoratedTree.leaf i)) h
  simpa using h'

/-- Characterization of the support of `TreeAlg.embed b v`. -/
theorem mem_support_embed_iff (b : Module.Basis I R V) (v : V) {w : DecoratedTree I} :
    w ∈ (embed b v).toFinsupp.support ↔ ∃ i ∈ (b.repr v).support, w = DecoratedTree.leaf i := by
  classical
  constructor
  · intro hw
    rw [embed_apply, Finsupp.sum, toFinsupp_sum] at hw
    have hsub :
        (∑ i ∈ (b.repr v).support, (single R (DecoratedTree.leaf i) (b.repr v i)).toFinsupp).support
          ⊆ (b.repr v).support.biUnion
            fun i ↦ (single R (DecoratedTree.leaf i) (b.repr v i)).toFinsupp.support := by
      clear hw
      induction (b.repr v).support using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.biUnion_insert]
        exact Finsupp.support_add.trans (Finset.union_subset_union_right ih)
    obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp (hsub hw)
    rw [toFinsupp_single] at hwi
    exact ⟨i, hi, Finset.mem_singleton.mp (Finsupp.support_single_subset hwi)⟩
  · rintro ⟨i, hi, rfl⟩
    rw [Finsupp.mem_support_iff, toFinsupp_embed_leaf]
    exact Finsupp.mem_support_iff.mp hi

/-- Every decorated tree in the support of `TreeAlg.embed b v` has vertex count `1`. -/
theorem size_mem_support_embed (b : Module.Basis I R V) (v : V) {w : DecoratedTree I}
    (hw : w ∈ (embed b v).toFinsupp.support) : w.size = 1 := by
  obtain ⟨i, _, rfl⟩ := (mem_support_embed_iff b v).mp hw
  exact DecoratedTree.size_leaf i

/-- Every decorated tree in the support of `TreeAlg.embed b v` has root degree `0`. -/
theorem rootDegree_mem_support_embed (b : Module.Basis I R V) (v : V) {w : DecoratedTree I}
    (hw : w ∈ (embed b v).toFinsupp.support) : w.rootDegree = 0 := by
  obtain ⟨i, _, rfl⟩ := (mem_support_embed_iff b v).mp hw
  exact DecoratedTree.rootDegree_leaf i

section Universal
variable {A : Type w} [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- Lift an `R`-linear map `g : V →ₗ[R] A` along a basis `b : Module.Basis I R V` to a
non-unital `R`-algebra homomorphism `TreeAlg R I →ₙₐ[R] A`. -/
noncomputable def liftLinear (b : Module.Basis I R V) (g : V →ₗ[R] A) : TreeAlg R I →ₙₐ[R] A :=
  lift (fun i ↦ g (b i))

/-- Definitional unfolding of `TreeAlg.liftLinear`. -/
theorem liftLinear_def (b : Module.Basis I R V) (g : V →ₗ[R] A) :
    liftLinear b g = lift (fun i ↦ g (b i)) := rfl

@[simp, grind =]
theorem liftLinear_single_leaf (b : Module.Basis I R V) (g : V →ₗ[R] A) (i : I) :
    liftLinear b g (single R (DecoratedTree.leaf i) 1) = g (b i) :=
  lift_single_leaf _ i

@[simp, grind =]
theorem liftLinear_embed (b : Module.Basis I R V) (g : V →ₗ[R] A) (v : V) :
    liftLinear b g (embed b v) = g v := by
  let L : V →ₗ[R] A :=
    { toFun := fun x ↦ liftLinear b g (embed b x)
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  have hcomp : L = g := b.ext fun i ↦ by simp [L]
  exact LinearMap.congr_fun hcomp v

/-- Two non-unital `R`-algebra homomorphisms from `TreeAlg R I` into a left pre-Lie `R`-algebra
`A` agree whenever they agree on `embed b v` for all `v : V`. -/
theorem hom_ext_of_basis (b : Module.Basis I R V) {φ ψ : TreeAlg R I →ₙₐ[R] A}
    (h : ∀ v : V, φ (embed b v) = ψ (embed b v)) : φ = ψ :=
  nonUnitalAlgHom_ext fun i ↦ by simpa [embed_basis] using h (b i)

/-- Universal property of `TreeAlg R I` for a free `R`-module `V` with basis `b`:
`(V →ₗ[R] A) ≃ (TreeAlg R I →ₙₐ[R] A)`. -/
noncomputable def liftLinearEquiv (b : Module.Basis I R V) :
    (V →ₗ[R] A) ≃ (TreeAlg R I →ₙₐ[R] A) where
  toFun := liftLinear b
  invFun φ :=
    { toFun := fun v ↦ φ (embed b v)
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  left_inv g := LinearMap.ext fun v ↦ liftLinear_embed b g v
  right_inv φ := hom_ext_of_basis b fun v ↦ liftLinear_embed b _ v

@[simp]
theorem liftLinearEquiv_apply (b : Module.Basis I R V) (g : V →ₗ[R] A) :
    liftLinearEquiv (A := A) b g = liftLinear b g := rfl

@[simp, grind =]
theorem liftLinearEquiv_symm_apply (b : Module.Basis I R V) (φ : TreeAlg R I →ₙₐ[R] A) (v : V) :
    (liftLinearEquiv b).symm φ v = φ (embed b v) := rfl

/-- Lifting the embedding `embed b` recovers the identity homomorphism on `TreeAlg R I`. -/
theorem liftLinear_embed_eq_id (b : Module.Basis I R V) :
    liftLinear b (embed b) = NonUnitalAlgHom.id R (TreeAlg R I) :=
  hom_ext_of_basis b fun v ↦ liftLinear_embed b (embed b) v

end Universal
end BasisUniversal
end TreeAlg

/-! ### 3. Canonical Free Pre-Lie Algebra `FreePreLie R V` -/

/-- The canonical free left pre-Lie `R`-algebra on a free `R`-module `V`, built on the unordered
decorated-tree algebra `TreeAlg R (Module.Free.ChooseBasisIndex R V)`. -/
@[ext]
structure FreePreLie (R : Type v) (V : Type u)
    [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V] where
  /-- Construct an element of `FreePreLie R V` from its underlying `TreeAlg` representation. -/
  ofTreeAlg ::
  /-- The underlying element of `TreeAlg R (Module.Free.ChooseBasisIndex R V)`. -/
  toTreeAlg : TreeAlg R (Module.Free.ChooseBasisIndex R V)

namespace FreePreLie
noncomputable section

section AlgebraStructure
variable {R : Type v} {V : Type u} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]

@[simp] theorem toTreeAlg_ofTreeAlg (x : TreeAlg R (Module.Free.ChooseBasisIndex R V)) :
    (ofTreeAlg x).toTreeAlg = x := rfl

@[simp] theorem ofTreeAlg_toTreeAlg (x : FreePreLie R V) :
    ofTreeAlg x.toTreeAlg = x := rfl

/-- `FreePreLie.toTreeAlg` is injective. -/
theorem toTreeAlg_injective :
    Function.Injective
      (toTreeAlg : FreePreLie R V → TreeAlg R (Module.Free.ChooseBasisIndex R V)) :=
  fun _ _ h ↦ FreePreLie.ext h

/-- `FreePreLie.ofTreeAlg` is injective. -/
theorem ofTreeAlg_injective :
    Function.Injective
      (ofTreeAlg : TreeAlg R (Module.Free.ChooseBasisIndex R V) → FreePreLie R V) :=
  fun _ _ h ↦ congrArg toTreeAlg h

@[simp] theorem toTreeAlg_inj {x y : FreePreLie R V} : x.toTreeAlg = y.toTreeAlg ↔ x = y :=
  toTreeAlg_injective.eq_iff

/-- Two `FreePreLie` elements constructed by `ofTreeAlg` are equal iff their underlying
`TreeAlg` elements are equal. -/
theorem ofTreeAlg_inj {x y : TreeAlg R (Module.Free.ChooseBasisIndex R V)} :
    ofTreeAlg x = ofTreeAlg y ↔ x = y :=
  ofTreeAlg_injective.eq_iff

/-- Inhabited instance on `FreePreLie R V`. -/
instance instInhabited : Inhabited (FreePreLie R V) := ⟨⟨0⟩⟩

/-- Zero element of `FreePreLie R V`. -/
instance instZero : Zero (FreePreLie R V) := ⟨⟨0⟩⟩

/-- Addition on `FreePreLie R V`. -/
instance instAdd : Add (FreePreLie R V) := ⟨fun x y ↦ ⟨x.toTreeAlg + y.toTreeAlg⟩⟩

/-- Negation on `FreePreLie R V`. -/
instance instNeg : Neg (FreePreLie R V) := ⟨fun x ↦ ⟨-x.toTreeAlg⟩⟩

/-- Subtraction on `FreePreLie R V`. -/
instance instSub : Sub (FreePreLie R V) := ⟨fun x y ↦ ⟨x.toTreeAlg - y.toTreeAlg⟩⟩

/-- Pointwise scalar multiplication on `FreePreLie R V`. -/
instance instSMul {S : Type*} [SMulZeroClass S R] : SMul S (FreePreLie R V) :=
  ⟨fun a x ↦ ⟨a • x.toTreeAlg⟩⟩

/-- Vertex-grafting multiplication on `FreePreLie R V`. -/
instance instMul : Mul (FreePreLie R V) := ⟨fun x y ↦ ⟨x.toTreeAlg * y.toTreeAlg⟩⟩

@[simp, grind =] theorem toTreeAlg_zero : (0 : FreePreLie R V).toTreeAlg = 0 := rfl

@[simp, grind =] theorem toTreeAlg_add (x y : FreePreLie R V) :
    (x + y).toTreeAlg = x.toTreeAlg + y.toTreeAlg := rfl

@[simp, grind =] theorem toTreeAlg_neg (x : FreePreLie R V) : (-x).toTreeAlg = -x.toTreeAlg := rfl

@[simp, grind =] theorem toTreeAlg_sub (x y : FreePreLie R V) :
    (x - y).toTreeAlg = x.toTreeAlg - y.toTreeAlg := rfl

@[simp, grind =] theorem toTreeAlg_smul {S : Type*} [SMulZeroClass S R] (a : S)
    (x : FreePreLie R V) : (a • x).toTreeAlg = a • x.toTreeAlg := rfl

@[simp, grind =] theorem toTreeAlg_mul (x y : FreePreLie R V) :
    (x * y).toTreeAlg = x.toTreeAlg * y.toTreeAlg := rfl

/-- Additive commutative group structure on `FreePreLie R V`. -/
instance instAddCommGroup : AddCommGroup (FreePreLie R V) :=
  toTreeAlg_injective.addCommGroup toTreeAlg rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `FreePreLie R V`. -/
instance instModule : Module R (FreePreLie R V) :=
  toTreeAlg_injective.module R
    { toFun := toTreeAlg, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

/-- Non-unital non-associative ring structure on `FreePreLie R V`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (FreePreLie R V) where
  add := (· + ·); zero := 0; neg := (-·); sub := (· - ·); nsmul := (· • ·); zsmul := (· • ·)
  add_assoc := add_assoc; zero_add := zero_add; add_zero := add_zero; add_comm := add_comm
  nsmul_zero := zero_nsmul; nsmul_succ := fun n x ↦ succ_nsmul x n
  zsmul_zero' := instAddCommGroup.zsmul_zero'
  zsmul_succ' := instAddCommGroup.zsmul_succ'
  zsmul_neg' := instAddCommGroup.zsmul_neg'
  neg_add_cancel := neg_add_cancel; sub_eq_add_neg := sub_eq_add_neg
  zero_mul x := toTreeAlg_injective (by simp)
  mul_zero x := toTreeAlg_injective (by simp)
  left_distrib x y z := toTreeAlg_injective (by simp [mul_add])
  right_distrib x y z := toTreeAlg_injective (by simp [add_mul])

/-- Left scalar associativity on `FreePreLie R V`. -/
instance instIsScalarTower : IsScalarTower R (FreePreLie R V) (FreePreLie R V) :=
  ⟨fun r x y ↦ toTreeAlg_injective (by simp [smul_mul_assoc])⟩

/-- Right scalar commutativity on `FreePreLie R V`. -/
instance instSMulCommClass : SMulCommClass R (FreePreLie R V) (FreePreLie R V) :=
  ⟨fun r x y ↦ toTreeAlg_injective (by simp [mul_smul_comm])⟩

/-- `FreePreLie R V` is a left pre-Lie ring. -/
instance instLeftPreLieRing : LeftPreLieRing (FreePreLie R V) where
  __ := instNonUnitalNonAssocRing
  assoc_symm' x y z := toTreeAlg_injective <| by
    simpa [associator_apply] using LeftPreLieRing.assoc_symm x.toTreeAlg y.toTreeAlg z.toTreeAlg

/-- `FreePreLie R V` is a left pre-Lie `R`-algebra. -/
instance instLeftPreLieAlgebra : LeftPreLieAlgebra R (FreePreLie R V) where
  __ := instModule; __ := instIsScalarTower; __ := instSMulCommClass

/-- `FreePreLie R V` is nontrivial whenever `R` and `V` are nontrivial. -/
instance instNontrivial [Nontrivial R] [Nontrivial V] : Nontrivial (FreePreLie R V) :=
  ofTreeAlg_injective.nontrivial

variable (R V) in
/-- Canonical `R`-linear isomorphism `FreePreLie R V ≃ₗ[R] TreeAlg R (ChooseBasisIndex R V)`. -/
def toTreeAlgLinearEquiv : FreePreLie R V ≃ₗ[R] TreeAlg R (Module.Free.ChooseBasisIndex R V) where
  toFun := toTreeAlg; invFun := ofTreeAlg
  left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp]
theorem toTreeAlgLinearEquiv_apply (x : FreePreLie R V) :
    toTreeAlgLinearEquiv R V x = x.toTreeAlg := rfl

@[simp]
theorem toTreeAlgLinearEquiv_symm_apply (x : TreeAlg R (Module.Free.ChooseBasisIndex R V)) :
    (toTreeAlgLinearEquiv R V).symm x = ofTreeAlg x := rfl

variable (R V) in
/-- Canonical non-unital `R`-algebra homomorphism
`FreePreLie R V →ₙₐ[R] TreeAlg R (ChooseBasisIndex R V)`. -/
def toTreeAlgHom : FreePreLie R V →ₙₐ[R] TreeAlg R (Module.Free.ChooseBasisIndex R V) where
  toFun := toTreeAlg; map_zero' := rfl; map_add' _ _ := rfl
  map_smul' _ _ := rfl; map_mul' _ _ := rfl

variable (R V) in
/-- Canonical non-unital `R`-algebra homomorphism
`TreeAlg R (ChooseBasisIndex R V) →ₙₐ[R] FreePreLie R V`. -/
def ofTreeAlgHom : TreeAlg R (Module.Free.ChooseBasisIndex R V) →ₙₐ[R] FreePreLie R V where
  toFun := ofTreeAlg; map_zero' := rfl; map_add' _ _ := rfl
  map_smul' _ _ := rfl; map_mul' _ _ := rfl

@[simp]
theorem toTreeAlgHom_apply (x : FreePreLie R V) : toTreeAlgHom R V x = x.toTreeAlg := rfl

@[simp]
theorem ofTreeAlgHom_apply (x : TreeAlg R (Module.Free.ChooseBasisIndex R V)) :
    ofTreeAlgHom R V x = ofTreeAlg x := rfl

@[simp]
theorem toTreeAlgHom_comp_ofTreeAlgHom :
    (toTreeAlgHom R V).comp (ofTreeAlgHom R V) =
      NonUnitalAlgHom.id R (TreeAlg R (Module.Free.ChooseBasisIndex R V)) :=
  NonUnitalAlgHom.ext fun _ ↦ rfl

@[simp]
theorem ofTreeAlgHom_comp_toTreeAlgHom :
    (ofTreeAlgHom R V).comp (toTreeAlgHom R V) = NonUnitalAlgHom.id R (FreePreLie R V) :=
  NonUnitalAlgHom.ext fun _ ↦ rfl

/-- `FreePreLie.toTreeAlgHom` is bijective. -/
theorem toTreeAlgHom_bijective : Function.Bijective (toTreeAlgHom R V) :=
  ⟨toTreeAlg_injective, fun y ↦ ⟨ofTreeAlg y, rfl⟩⟩

/-- `FreePreLie.ofTreeAlgHom` is bijective. -/
theorem ofTreeAlgHom_bijective : Function.Bijective (ofTreeAlgHom R V) :=
  ⟨ofTreeAlg_injective, fun x ↦ ⟨x.toTreeAlg, rfl⟩⟩

variable (R V) in
/-- Canonical `R`-linear inclusion `V →ₗ[R] FreePreLie R V`. -/
def ι : V →ₗ[R] FreePreLie R V :=
  (toTreeAlgLinearEquiv R V).symm.toLinearMap.comp (TreeAlg.embed (Module.Free.chooseBasis R V))

/-- Definitional unfolding of `FreePreLie.ι`. -/
theorem ι_def :
    ι R V =
      (toTreeAlgLinearEquiv R V).symm.toLinearMap.comp
        (TreeAlg.embed (Module.Free.chooseBasis R V)) :=
  rfl

@[simp, grind =]
theorem toTreeAlg_ι (v : V) :
    (ι R V v).toTreeAlg = TreeAlg.embed (Module.Free.chooseBasis R V) v := rfl

/-- `FreePreLie.ι R V` is injective. -/
theorem ι_injective : Function.Injective (ι R V) :=
  ofTreeAlg_injective.comp (TreeAlg.embed_injective _)

@[simp, grind =]
theorem ι_inj {v₁ v₂ : V} : ι R V v₁ = ι R V v₂ ↔ v₁ = v₂ :=
  ι_injective.eq_iff

end AlgebraStructure

section UniversalProperty
variable {R : Type v} {V : Type u} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
variable {A : Type w} [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- Universal lift of an `R`-linear map `g : V →ₗ[R] A` to a non-unital `R`-algebra
homomorphism `FreePreLie R V →ₙₐ[R] A`. -/
def lift (g : V →ₗ[R] A) : FreePreLie R V →ₙₐ[R] A :=
  (TreeAlg.liftLinear (Module.Free.chooseBasis R V) g).comp (toTreeAlgHom R V)

/-- Definitional unfolding of `FreePreLie.lift`. -/
theorem lift_def (g : V →ₗ[R] A) :
    lift g = (TreeAlg.liftLinear (Module.Free.chooseBasis R V) g).comp (toTreeAlgHom R V) := rfl

@[simp, grind =]
theorem lift_ι (g : V →ₗ[R] A) (v : V) : lift g (ι R V v) = g v := by
  rw [lift_def, NonUnitalAlgHom.comp_apply, toTreeAlgHom_apply, toTreeAlg_ι,
    TreeAlg.liftLinear_embed]

/-- Two non-unital `R`-algebra homomorphisms from `FreePreLie R V` into a left pre-Lie `R`-algebra
`A` agree whenever they agree on `ι R V v` for all `v : V`. -/
theorem nonUnitalAlgHom_ext {φ ψ : FreePreLie R V →ₙₐ[R] A}
    (h : ∀ v : V, φ (ι R V v) = ψ (ι R V v)) : φ = ψ := by
  have htree : φ.comp (ofTreeAlgHom R V) = ψ.comp (ofTreeAlgHom R V) :=
    TreeAlg.hom_ext_of_basis (Module.Free.chooseBasis R V) fun v ↦ by
      change φ (ι R V v) = ψ (ι R V v)
      exact h v
  have hcomp := congrArg (·.comp (toTreeAlgHom R V)) htree
  simpa [NonUnitalAlgHom.ext_iff] using hcomp

/-- Universal property of `FreePreLie R V`: `(V →ₗ[R] A) ≃ (FreePreLie R V →ₙₐ[R] A)`. -/
def liftEquiv : (V →ₗ[R] A) ≃ (FreePreLie R V →ₙₐ[R] A) where
  toFun := lift
  invFun φ :=
    { toFun := fun v ↦ φ (ι R V v)
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  left_inv g := LinearMap.ext fun v ↦ lift_ι g v
  right_inv φ := nonUnitalAlgHom_ext fun v ↦ lift_ι _ v

@[simp]
theorem liftEquiv_apply (g : V →ₗ[R] A) : liftEquiv (R := R) (V := V) (A := A) g = lift g := rfl

@[simp, grind =]
theorem liftEquiv_symm_apply (φ : FreePreLie R V →ₙₐ[R] A) (v : V) :
    (liftEquiv (R := R) (V := V) (A := A)).symm φ v = φ (ι R V v) := rfl

/-- Lifting the canonical inclusion `ι R V` recovers the identity homomorphism on
`FreePreLie R V`. -/
theorem lift_ι_eq_id : lift (ι R V) = NonUnitalAlgHom.id R (FreePreLie R V) :=
  nonUnitalAlgHom_ext fun v ↦ lift_ι (ι R V) v

end UniversalProperty

section Functoriality
variable {R : Type v} {V : Type u} {W : Type w} {U : Type*}
variable [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
variable [AddCommGroup W] [Module R W] [Module.Free R W]
variable [AddCommGroup U] [Module R U] [Module.Free R U]

/-- Functorial action of `FreePreLie R` on `R`-linear maps `f : V →ₗ[R] W`. -/
def map (f : V →ₗ[R] W) : FreePreLie R V →ₙₐ[R] FreePreLie R W :=
  lift ((ι R W).comp f)

/-- Definitional unfolding of `FreePreLie.map`. -/
theorem map_def (f : V →ₗ[R] W) : map f = lift ((ι R W).comp f) := rfl

@[simp, grind =]
theorem map_ι (f : V →ₗ[R] W) (v : V) : map f (ι R V v) = ι R W (f v) := by
  rw [map_def, lift_ι, LinearMap.comp_apply]

@[simp]
theorem map_id : map (LinearMap.id : V →ₗ[R] V) = NonUnitalAlgHom.id R (FreePreLie R V) :=
  nonUnitalAlgHom_ext fun v ↦ by simp

@[simp]
theorem map_comp (g : W →ₗ[R] U) (f : V →ₗ[R] W) :
    map (g.comp f) = (map g).comp (map f) :=
  nonUnitalAlgHom_ext fun v ↦ by simp

/-- A surjective `R`-linear map `f : V →ₗ[R] W` induces a surjective homomorphism
`FreePreLie.map f : FreePreLie R V →ₙₐ[R] FreePreLie R W`. -/
theorem map_surjective_of_surjective {f : V →ₗ[R] W} (hf : Function.Surjective f) :
    Function.Surjective (map f) := by
  let b := Module.Free.chooseBasis R W
  let s : W →ₗ[R] V := b.constr ℕ fun j ↦ (hf (b j)).choose
  have hfs : f.comp s = LinearMap.id := b.ext fun j ↦ by
    simp [s, (hf (b j)).choose_spec]
  intro y
  refine ⟨map s y, ?_⟩
  have hcomp : (map f).comp (map s) = NonUnitalAlgHom.id R (FreePreLie R W) := by
    rw [← map_comp, hfs, map_id]
  exact NonUnitalAlgHom.congr_fun hcomp y

end Functoriality

/-! ### 4. Concrete Witnesses -/

section Witnesses
variable {R : Type v} [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, `ι R R 1 ≠ 0` in `FreePreLie R R`. -/
theorem ι_one_ne_zero : ι R R (1 : R) ≠ 0 := by
  simpa using ι_injective.ne (one_ne_zero : (1 : R) ≠ 0)

/-- Over any nontrivial commutative ring `R`, `FreePreLie R R` is non-associative:
`associator (ι R R 1) (ι R R 1) (ι R R 1) ≠ 0`. -/
theorem associator_ι_one_ne_zero :
    associator (ι R R (1 : R)) (ι R R (1 : R)) (ι R R (1 : R)) ≠ 0 := by
  let e₀ : TreeAlg R Unit := TreeAlg.single R (DecoratedTree.leaf ()) 1
  let f : R →ₗ[R] TreeAlg R Unit := LinearMap.toSpanSingleton R (TreeAlg R Unit) e₀
  let φ : FreePreLie R R →ₙₐ[R] TreeAlg R Unit := lift f
  intro h
  have hφ := congrArg φ h
  have he : φ (ι R R (1 : R)) = e₀ := by simp [φ, f]
  rw [map_zero, associator_apply, map_sub, map_mul, map_mul, map_mul, map_mul, he] at hφ
  have hee : e₀ * e₀ = TreeAlg.single R (DecoratedTree.node () {DecoratedTree.leaf ()}) 1 := by
    simp [e₀]
  have hL : (e₀ * e₀) * e₀ =
      TreeAlg.single R
        (DecoratedTree.node () {DecoratedTree.node () {DecoratedTree.leaf ()}}) 1 := by
    rw [hee]
    change TreeAlg.single R (DecoratedTree.node () {DecoratedTree.leaf ()}) 1 *
        TreeAlg.single R (DecoratedTree.leaf ()) 1 = _
    simp
  have hR : e₀ * (e₀ * e₀) =
      TreeAlg.single R (DecoratedTree.node () {DecoratedTree.leaf (), DecoratedTree.leaf ()}) 1 +
      TreeAlg.single R
        (DecoratedTree.node () {DecoratedTree.node () {DecoratedTree.leaf ()}}) 1 := by
    classical
    rw [hee]
    change TreeAlg.single R (DecoratedTree.leaf ()) 1 *
        TreeAlg.single R (DecoratedTree.node () {DecoratedTree.leaf ()}) 1 = _
    rw [TreeAlg.single_mul_single_node]
    simp
  rw [hL, hR] at hφ
  have hneg : -TreeAlg.single R
      (DecoratedTree.node () {DecoratedTree.leaf (), DecoratedTree.leaf ()}) (1 : R) = 0 := by
    simpa [sub_eq_add_neg, add_assoc] using hφ.symm
  have h0 := neg_eq_zero.mp hneg
  exact one_ne_zero (TreeAlg.single_eq_zero.mp h0)

/-- Over any nontrivial commutative ring `R`, `FreePreLie R R` is non-commutative:
`(ι R R 1) * ((ι R R 1) * (ι R R 1)) ≠ ((ι R R 1) * (ι R R 1)) * (ι R R 1)`. -/
theorem ι_one_mul_sq_ne_sq_mul :
    (ι R R (1 : R)) * ((ι R R (1 : R)) * (ι R R (1 : R))) ≠
      ((ι R R (1 : R)) * (ι R R (1 : R))) * (ι R R (1 : R)) := by
  intro h
  apply associator_ι_one_ne_zero (R := R)
  rw [associator_apply, h, sub_self]

/-- Over any nontrivial commutative ring `R`, multiplication on `FreePreLie R (Fin 2 → R)` is
non-commutative on the standard generators. -/
theorem mul_not_comm_finTwo :
    (ι R (Fin 2 → R) (Pi.single 0 1)) * (ι R (Fin 2 → R) (Pi.single 1 1)) ≠
      (ι R (Fin 2 → R) (Pi.single 1 1)) * (ι R (Fin 2 → R) (Pi.single 0 1)) := by
  let b : Module.Basis (Fin 2) R (Fin 2 → R) := Pi.basisFun R (Fin 2)
  let f : (Fin 2 → R) →ₗ[R] TreeAlg R (Fin 2) :=
    b.constr ℕ fun i ↦ TreeAlg.single R (DecoratedTree.leaf i) 1
  let φ : FreePreLie R (Fin 2 → R) →ₙₐ[R] TreeAlg R (Fin 2) := lift f
  intro h
  have hφ := congrArg φ h
  have h0 : φ (ι R (Fin 2 → R) (Pi.single 0 1)) = TreeAlg.single R (DecoratedTree.leaf 0) 1 := by
    rw [show (Pi.single 0 (1 : R) : Fin 2 → R) = b 0 from (Pi.basisFun_apply R (Fin 2) 0).symm]
    simp [φ, f]
  have h1 : φ (ι R (Fin 2 → R) (Pi.single 1 1)) = TreeAlg.single R (DecoratedTree.leaf 1) 1 := by
    rw [show (Pi.single 1 (1 : R) : Fin 2 → R) = b 1 from (Pi.basisFun_apply R (Fin 2) 1).symm]
    simp [φ, f]
  rw [map_mul, map_mul, h0, h1, TreeAlg.single_mul_single_one, TreeAlg.single_mul_single_one,
    TreeAlg.graftTree_leaf, TreeAlg.graftTree_leaf] at hφ
  have hcoeff := congrArg (fun x : TreeAlg R (Fin 2) ↦
    x.toFinsupp (DecoratedTree.node 1 {DecoratedTree.leaf 0})) hφ
  simp [TreeAlg.toFinsupp_single] at hcoeff

end Witnesses

end
end FreePreLie
