module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Pointed Field Functors, Cohomological Invariants, and Decomposable / Semi-Decomposable Subgroups

Develops Serre's functorial cohomological invariants on pointed field functors over a base field
`F` (evaluated on genuine field extensions `K / F` and `F`-algebra homomorphisms `σ : K →ₐ[F] L`),
the canonical normalized splitting $\mathrm{Inv}(T, H) \simeq_+ \mathrm{Inv}(T, H)_{\mathrm{norm}}
\times H(F)$, splitting-extension vanishing, biadditive cup-product pairings generating
decomposable invariants $\mathrm{Dec}(T)$ and indecomposable invariants
$\mathrm{Inv}^3(T)_{\mathrm{ind}}$, and Merkurjev–Neshitov–Zainoulline semi-decomposable
invariants $\mathrm{Sdec}(T)$ together with the canonical short exact sequence
$0 \to \mathrm{Sdec}(T)/\mathrm{Dec}(T) \to \mathrm{Inv}^3(T)_{\mathrm{ind}} \to
\mathrm{Inv}^3(T)_{\mathrm{norm}}/\mathrm{Sdec}(T) \to 0$.

## Main declarations

- **Pointed field functors, cohomology functors, and invariants**:
  `AlgebraicGeometry.PointedFieldFunctor`, `AlgebraicGeometry.CohomologyFunctor`,
  `AlgebraicGeometry.TorsorFunctorMorphism`, `AlgebraicGeometry.CohomologicalInvariant`,
  `AlgebraicGeometry.evalTrivialHom`, `AlgebraicGeometry.constInvariantHom`,
  `AlgebraicGeometry.IsNormalizedInvariant`,
  `AlgebraicGeometry.isNormalizedInvariant_iff_forall_triv`,
  `AlgebraicGeometry.normalizedInvariants`, `AlgebraicGeometry.invariantDecompAddEquiv`,
  `AlgebraicGeometry.subsingleton_normalizedInvariants_of_splitting`.
- **Cup-product pairings, decomposable, semi-decomposable, and indecomposable invariants**:
  `AlgebraicGeometry.CohomologyCupPairing`, `AlgebraicGeometry.cupConstInvariant`,
  `AlgebraicGeometry.decInvariants`, `AlgebraicGeometry.IndInv3`,
  `AlgebraicGeometry.eval_eq_zero_of_mem_decInvariants`,
  `AlgebraicGeometry.not_mem_decInvariants_of_eval_ne_zero`,
  `AlgebraicGeometry.localCupSubgroup`, `AlgebraicGeometry.sdecInvariants`,
  `AlgebraicGeometry.decInvariants_le_sdecInvariants`, `AlgebraicGeometry.SdecQuotDec`,
  `AlgebraicGeometry.sdecQuotDecToIndHom`, `AlgebraicGeometry.sdecQuotDecToIndHom_injective`,
  `AlgebraicGeometry.mem_range_sdecQuotDecToIndHom_iff`, `AlgebraicGeometry.indToQuotSdecHom`,
  `AlgebraicGeometry.indToQuotSdecHom_surjective`,
  `AlgebraicGeometry.ker_indToQuotSdecHom_eq_range`.
-/

@[expose] public section

universe u v w

namespace AlgebraicGeometry

/-! ### 1. Pointed Field Functors, Cohomology Functors, and Cohomological Invariants -/

/-- A covariant pointed functor from field extensions `K / F` to pointed sets, modeling torsor
cohomology $K \mapsto H^1(K, G)$ with distinguished trivial torsor class `triv K`. -/
structure PointedFieldFunctor (F : Type u) [Field F] : Type (max (u + 1) (v + 1)) where
  /-- Pointed set of torsor classes over a field extension `K / F`. -/
  obj : ∀ (K : Type u) [Field K] [Algebra F K], Type v
  /-- Distinguished trivial torsor class over `K`. -/
  triv : ∀ (K : Type u) [Field K] [Algebra F K], obj K
  /-- Scalar extension along an `F`-algebra homomorphism `σ : K →ₐ[F] L`. -/
  map : ∀ {K L : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L],
    (K →ₐ[F] L) → obj K → obj L
  /-- Scalar extension preserves the distinguished trivial class. -/
  map_triv : ∀ {K L : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L] (σ : K →ₐ[F] L),
    map σ (triv K) = triv L
  /-- Functoriality on identity morphisms. -/
  map_id : ∀ (K : Type u) [Field K] [Algebra F K] (z : obj K), map (AlgHom.id F K) z = z
  /-- Functoriality on composition of `F`-algebra homomorphisms. -/
  map_comp : ∀ {K L M : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L]
    [Field M] [Algebra F M] (τ : L →ₐ[F] M) (σ : K →ₐ[F] L) (z : obj K),
    map (τ.comp σ) z = map τ (map σ z)

attribute [simp, grind =] PointedFieldFunctor.map_triv PointedFieldFunctor.map_id

/-- A covariant functor from field extensions `K / F` to additive abelian groups, modeling Galois
or Milnor $K$-theory cohomology $K \mapsto H^d(K, C)$. -/
structure CohomologyFunctor (F : Type u) [Field F] : Type (max (u + 1) (w + 1)) where
  /-- Abelian cohomology group over a field extension `K / F`. -/
  obj : ∀ (K : Type u) [Field K] [Algebra F K], Type w
  /-- Additive commutative group structure on each fiber `obj K`. -/
  [addCommGroup : ∀ (K : Type u) [Field K] [Algebra F K], AddCommGroup (obj K)]
  /-- Scalar-extension group homomorphism along `σ : K →ₐ[F] L`. -/
  map : ∀ {K L : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L],
    (K →ₐ[F] L) → obj K →+ obj L
  /-- Functoriality on identity morphisms. -/
  map_id : ∀ (K : Type u) [Field K] [Algebra F K] (x : obj K), map (AlgHom.id F K) x = x
  /-- Functoriality on composition of `F`-algebra homomorphisms. -/
  map_comp : ∀ {K L M : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L]
    [Field M] [Algebra F M] (τ : L →ₐ[F] M) (σ : K →ₐ[F] L) (x : obj K),
    map (τ.comp σ) x = map τ (map σ x)

attribute [instance] CohomologyFunctor.addCommGroup
attribute [simp, grind =] CohomologyFunctor.map_id

/-- A pointed natural transformation `T₁ → T₂` between pointed field functors over `F`, modeling
torsor pushforward $H^1(-, H) \to H^1(-, G)$ induced by a homomorphism of algebraic groups. -/
@[ext]
structure TorsorFunctorMorphism {F : Type u} [Field F]
    (T₁ T₂ : PointedFieldFunctor.{u, v} F) where
  /-- Component map on `K`-torsors for each field extension `K / F`. -/
  app : ∀ (K : Type u) [Field K] [Algebra F K], T₁.obj K → T₂.obj K
  /-- Each component map sends the trivial torsor to the trivial torsor. -/
  map_triv : ∀ (K : Type u) [Field K] [Algebra F K], app K (T₁.triv K) = T₂.triv K
  /-- Naturality with respect to scalar extension `σ : K →ₐ[F] L`. -/
  naturality : ∀ {K L : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L]
    (σ : K →ₐ[F] L) (z : T₁.obj K), app L (T₁.map σ z) = T₂.map σ (app K z)

attribute [simp, grind =] TorsorFunctorMorphism.map_triv

namespace TorsorFunctorMorphism

section Basic

variable {F : Type u} [Field F] {T₁ T₂ T₃ T₄ : PointedFieldFunctor.{u, v} F}

/-- Pointwise extensionality for `TorsorFunctorMorphism`. -/
theorem ext_apply {φ ψ : TorsorFunctorMorphism T₁ T₂}
    (h : ∀ (K : Type u) [Field K] [Algebra F K] (z : T₁.obj K), φ.app K z = ψ.app K z) :
    φ = ψ := by
  ext K _ _ z
  exact h K z

/-- The identity morphism on a `PointedFieldFunctor`. -/
def id (T : PointedFieldFunctor.{u, v} F) : TorsorFunctorMorphism T T where
  app _ _ _ z := z
  map_triv _ _ _ := rfl
  naturality _ _ := rfl

/-- Definitional unfolding of the component map of `TorsorFunctorMorphism.id`. -/
theorem id_def (T : PointedFieldFunctor.{u, v} F) :
    (id T).app = fun _ _ _ z ↦ z := rfl

/-- The identity morphism acts as the identity on every fiber `T.obj K`. -/
@[simp, grind =]
theorem id_app (T : PointedFieldFunctor.{u, v} F) (K : Type u) [Field K] [Algebra F K]
    (z : T.obj K) : (id T).app K z = z := rfl

/-- Composition of morphisms of pointed field functors. -/
def comp (ψ : TorsorFunctorMorphism T₂ T₃) (φ : TorsorFunctorMorphism T₁ T₂) :
    TorsorFunctorMorphism T₁ T₃ where
  app K _ _ z := ψ.app K (φ.app K z)
  map_triv K _ _ := by rw [φ.map_triv, ψ.map_triv]
  naturality σ z := by rw [φ.naturality, ψ.naturality]

/-- Definitional unfolding of the component map of `TorsorFunctorMorphism.comp`. -/
theorem comp_def (ψ : TorsorFunctorMorphism T₂ T₃) (φ : TorsorFunctorMorphism T₁ T₂) :
    (ψ.comp φ).app = fun K [Field K] [Algebra F K] z ↦ ψ.app K (φ.app K z) := rfl

/-- Componentwise evaluation of a composite `TorsorFunctorMorphism`. -/
@[simp, grind =]
theorem comp_app (ψ : TorsorFunctorMorphism T₂ T₃) (φ : TorsorFunctorMorphism T₁ T₂)
    (K : Type u) [Field K] [Algebra F K] (z : T₁.obj K) :
    (ψ.comp φ).app K z = ψ.app K (φ.app K z) := rfl

/-- Left identity law for `TorsorFunctorMorphism.comp`. -/
@[simp]
theorem id_comp (φ : TorsorFunctorMorphism T₁ T₂) : (id T₂).comp φ = φ := rfl

/-- Right identity law for `TorsorFunctorMorphism.comp`. -/
@[simp]
theorem comp_id (φ : TorsorFunctorMorphism T₁ T₂) : φ.comp (id T₁) = φ := rfl

/-- Associativity of `TorsorFunctorMorphism.comp`. -/
theorem comp_assoc (χ : TorsorFunctorMorphism T₃ T₄) (ψ : TorsorFunctorMorphism T₂ T₃)
    (φ : TorsorFunctorMorphism T₁ T₂) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

end Basic

end TorsorFunctorMorphism

/-- A Serre cohomological invariant of a pointed field functor `T` with values in a cohomology
functor `H`: a natural transformation `T(-) → H(-)` on field extensions of `F`. -/
@[ext]
structure CohomologicalInvariant {F : Type u} [Field F]
    (T : PointedFieldFunctor.{u, v} F) (H : CohomologyFunctor.{u, w} F) where
  /-- Evaluation of the invariant on `K`-torsors for each field extension `K / F`. -/
  eval : ∀ (K : Type u) [Field K] [Algebra F K], T.obj K → H.obj K
  /-- Naturality of `eval` with respect to scalar extension `σ : K →ₐ[F] L`. -/
  map_eval : ∀ {K L : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L]
    (σ : K →ₐ[F] L) (z : T.obj K), eval L (T.map σ z) = H.map σ (eval K z)

namespace CohomologicalInvariant

section AddCommGroup

variable {F : Type u} [Field F] {T : PointedFieldFunctor.{u, v} F}
  {H : CohomologyFunctor.{u, w} F}

/-- Pointwise extensionality for `CohomologicalInvariant`. -/
theorem ext_eval {α β : CohomologicalInvariant T H}
    (h : ∀ (K : Type u) [Field K] [Algebra F K] (z : T.obj K), α.eval K z = β.eval K z) :
    α = β := by
  ext K _ _ z
  exact h K z

/-- The zero cohomological invariant, evaluating to `0` on every torsor class. -/
instance instZero : Zero (CohomologicalInvariant T H) where
  zero :=
    { eval := fun _ _ _ _ ↦ 0
      map_eval := fun _ _ ↦ by simp }

/-- Evaluation of the zero cohomological invariant. -/
@[simp, grind =]
theorem zero_eval (K : Type u) [Field K] [Algebra F K] (z : T.obj K) :
    (0 : CohomologicalInvariant T H).eval K z = 0 := rfl

/-- Pointwise addition of cohomological invariants. -/
instance instAdd : Add (CohomologicalInvariant T H) where
  add α β :=
    { eval := fun K _ _ z ↦ α.eval K z + β.eval K z
      map_eval := fun σ z ↦ by rw [map_add, α.map_eval, β.map_eval] }

/-- Evaluation of the sum of two cohomological invariants. -/
@[simp, grind =]
theorem add_eval (α β : CohomologicalInvariant T H) (K : Type u) [Field K] [Algebra F K]
    (z : T.obj K) : (α + β).eval K z = α.eval K z + β.eval K z := rfl

/-- Pointwise negation of cohomological invariants. -/
instance instNeg : Neg (CohomologicalInvariant T H) where
  neg α :=
    { eval := fun K _ _ z ↦ -α.eval K z
      map_eval := fun σ z ↦ by rw [map_neg, α.map_eval] }

/-- Evaluation of the negation of a cohomological invariant. -/
@[simp, grind =]
theorem neg_eval (α : CohomologicalInvariant T H) (K : Type u) [Field K] [Algebra F K]
    (z : T.obj K) : (-α).eval K z = -α.eval K z := rfl

/-- Pointwise subtraction of cohomological invariants. -/
instance instSub : Sub (CohomologicalInvariant T H) where
  sub α β :=
    { eval := fun K _ _ z ↦ α.eval K z - β.eval K z
      map_eval := fun σ z ↦ by rw [map_sub, α.map_eval, β.map_eval] }

/-- Evaluation of the difference of two cohomological invariants. -/
@[simp, grind =]
theorem sub_eval (α β : CohomologicalInvariant T H) (K : Type u) [Field K] [Algebra F K]
    (z : T.obj K) : (α - β).eval K z = α.eval K z - β.eval K z := rfl

/-- Pointwise additive commutative group structure on `CohomologicalInvariant T H`. -/
instance instAddCommGroup : AddCommGroup (CohomologicalInvariant T H) where
  add_assoc _ _ _ := ext_eval fun _ _ _ _ ↦ add_assoc _ _ _
  zero_add _ := ext_eval fun _ _ _ _ ↦ zero_add _
  add_zero _ := ext_eval fun _ _ _ _ ↦ add_zero _
  nsmul n α :=
    { eval := fun K _ _ z ↦ n • α.eval K z
      map_eval := fun σ z ↦ by rw [map_nsmul, α.map_eval] }
  nsmul_zero _ := ext_eval fun _ _ _ _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext_eval fun _ _ _ _ ↦ succ_nsmul _ _
  zsmul n α :=
    { eval := fun K _ _ z ↦ n • α.eval K z
      map_eval := fun σ z ↦ by rw [map_zsmul, α.map_eval] }
  zsmul_zero' _ := ext_eval fun _ _ _ _ ↦ zero_zsmul _
  zsmul_succ' n α := ext_eval fun K _ _ z ↦ by
    change (↑n.succ : ℤ) • α.eval K z = (↑n : ℤ) • α.eval K z + α.eval K z
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul]
  zsmul_neg' n α := ext_eval fun K _ _ z ↦ by
    change (Int.negSucc n) • α.eval K z = -((↑n.succ : ℤ) • α.eval K z)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel _ := ext_eval fun _ _ _ _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext_eval fun _ _ _ _ ↦ sub_eq_add_neg _ _
  add_comm _ _ := ext_eval fun _ _ _ _ ↦ add_comm _ _

/-- Evaluation of a natural scalar multiple of a cohomological invariant. -/
@[simp, grind =]
theorem nsmul_eval (n : ℕ) (α : CohomologicalInvariant T H) (K : Type u) [Field K] [Algebra F K]
    (z : T.obj K) : (n • α).eval K z = n • α.eval K z := rfl

/-- Evaluation of an integer scalar multiple of a cohomological invariant. -/
@[simp, grind =]
theorem zsmul_eval (n : ℤ) (α : CohomologicalInvariant T H) (K : Type u) [Field K] [Algebra F K]
    (z : T.obj K) : (n • α).eval K z = n • α.eval K z := rfl

end AddCommGroup

end CohomologicalInvariant

section Normalization

variable {F : Type u} [Field F]

/-- Evaluation of a cohomological invariant at the trivial torsor over the base field `F`. -/
def evalTrivialHom (T : PointedFieldFunctor.{u, v} F) (H : CohomologyFunctor.{u, w} F) :
    CohomologicalInvariant T H →+ H.obj F where
  toFun α := α.eval F (T.triv F)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `evalTrivialHom`. -/
theorem evalTrivialHom_def (T : PointedFieldFunctor.{u, v} F) (H : CohomologyFunctor.{u, w} F)
    (α : CohomologicalInvariant T H) : evalTrivialHom T H α = α.eval F (T.triv F) := rfl

/-- Applying `evalTrivialHom` evaluates an invariant at the trivial torsor over `F`. -/
@[simp, grind =]
theorem evalTrivialHom_apply (T : PointedFieldFunctor.{u, v} F) (H : CohomologyFunctor.{u, w} F)
    (α : CohomologicalInvariant T H) : evalTrivialHom T H α = α.eval F (T.triv F) := rfl

/-- Constant cohomological invariant attached to a base cohomology class `c : H.obj F`. -/
def constInvariantHom (T : PointedFieldFunctor.{u, v} F) (H : CohomologyFunctor.{u, w} F) :
    H.obj F →+ CohomologicalInvariant T H where
  toFun c :=
    { eval := fun K _ _ _ ↦ H.map (Algebra.ofId F K) c
      map_eval := fun {K L} _ _ _ _ σ _ ↦ by
        have hcomp : σ.comp (Algebra.ofId F K) = Algebra.ofId F L := by ext
        rw [← H.map_comp σ (Algebra.ofId F K) c, hcomp] }
  map_zero' := CohomologicalInvariant.ext_eval fun _ _ _ _ ↦ map_zero _
  map_add' _ _ := CohomologicalInvariant.ext_eval fun _ _ _ _ ↦ map_add _ _ _

/-- Definitional unfolding of the evaluation map of `constInvariantHom`. -/
theorem constInvariantHom_def (T : PointedFieldFunctor.{u, v} F) (H : CohomologyFunctor.{u, w} F)
    (c : H.obj F) :
    (constInvariantHom T H c).eval = fun K [Field K] [Algebra F K] _ ↦ H.map (Algebra.ofId F K) c :=
  rfl

/-- Evaluation of a constant cohomological invariant at any torsor class over `K`. -/
@[simp, grind =]
theorem constInvariantHom_apply_eval (T : PointedFieldFunctor.{u, v} F)
    (H : CohomologyFunctor.{u, w} F) (c : H.obj F) (K : Type u) [Field K] [Algebra F K]
    (z : T.obj K) : (constInvariantHom T H c).eval K z = H.map (Algebra.ofId F K) c := rfl

/-- Evaluating a constant invariant at the trivial torsor over `F` recovers the base class. -/
@[grind =]
theorem evalTrivialHom_constInvariantHom (T : PointedFieldFunctor.{u, v} F)
    (H : CohomologyFunctor.{u, w} F) (c : H.obj F) :
    evalTrivialHom T H (constInvariantHom T H c) = c := by
  change H.map (Algebra.ofId F F) c = c
  have hId : Algebra.ofId F F = AlgHom.id F F := by ext
  rw [hId, H.map_id]

/-- A cohomological invariant is *normalized* if it vanishes on the trivial torsor over `F`. -/
def IsNormalizedInvariant {T : PointedFieldFunctor.{u, v} F} {H : CohomologyFunctor.{u, w} F}
    (α : CohomologicalInvariant T H) : Prop :=
  α.eval F (T.triv F) = 0

/-- Definitional unfolding of `IsNormalizedInvariant`. -/
theorem isNormalizedInvariant_def {T : PointedFieldFunctor.{u, v} F}
    {H : CohomologyFunctor.{u, w} F} (α : CohomologicalInvariant T H) :
    IsNormalizedInvariant α ↔ α.eval F (T.triv F) = 0 := Iff.rfl

/-- Characterization of `IsNormalizedInvariant` as vanishing on `T.triv F`. -/
@[simp, grind =]
theorem isNormalizedInvariant_iff {T : PointedFieldFunctor.{u, v} F}
    {H : CohomologyFunctor.{u, w} F} (α : CohomologicalInvariant T H) :
    IsNormalizedInvariant α ↔ α.eval F (T.triv F) = 0 := Iff.rfl

/-- An invariant is normalized iff it vanishes on the trivial torsor over every field extension
`K / F`. -/
theorem isNormalizedInvariant_iff_forall_triv {T : PointedFieldFunctor.{u, v} F}
    {H : CohomologyFunctor.{u, w} F} (α : CohomologicalInvariant T H) :
    IsNormalizedInvariant α ↔
      ∀ (K : Type u) [Field K] [Algebra F K], α.eval K (T.triv K) = 0 := by
  refine ⟨fun h K _ _ ↦ ?_, fun h ↦ h F⟩
  rw [← T.map_triv (Algebra.ofId F K), α.map_eval, h, map_zero]

/-- Subgroup $\mathrm{Inv}(T, H)_{\mathrm{norm}}$ of normalized cohomological invariants. -/
def normalizedInvariants (T : PointedFieldFunctor.{u, v} F) (H : CohomologyFunctor.{u, w} F) :
    AddSubgroup (CohomologicalInvariant T H) :=
  (evalTrivialHom T H).ker

/-- Definitional unfolding of `normalizedInvariants` as the kernel of `evalTrivialHom`. -/
theorem normalizedInvariants_def (T : PointedFieldFunctor.{u, v} F)
    (H : CohomologyFunctor.{u, w} F) :
    normalizedInvariants T H = (evalTrivialHom T H).ker := rfl

/-- Membership in `normalizedInvariants T H` is equivalent to `IsNormalizedInvariant`. -/
@[simp, grind =]
theorem mem_normalizedInvariants_iff {T : PointedFieldFunctor.{u, v} F}
    {H : CohomologyFunctor.{u, w} F} (α : CohomologicalInvariant T H) :
    α ∈ normalizedInvariants T H ↔ IsNormalizedInvariant α := Iff.rfl

/-- Every normalized invariant vanishes on the trivial torsor over any field extension `K / F`. -/
@[simp, grind =]
theorem normalizedInvariants_eval_triv {T : PointedFieldFunctor.{u, v} F}
    {H : CohomologyFunctor.{u, w} F} (α : normalizedInvariants T H)
    (K : Type u) [Field K] [Algebra F K] : α.1.eval K (T.triv K) = 0 :=
  (isNormalizedInvariant_iff_forall_triv α.1).mp α.2 K

/-- Canonical direct-sum decomposition
$\mathrm{Inv}(T, H) \simeq_+ \mathrm{Inv}(T, H)_{\mathrm{norm}} \times H(F)$. -/
def invariantDecompAddEquiv (T : PointedFieldFunctor.{u, v} F) (H : CohomologyFunctor.{u, w} F) :
    CohomologicalInvariant T H ≃+ normalizedInvariants T H × H.obj F where
  toFun α :=
    (⟨α - constInvariantHom T H (evalTrivialHom T H α), by
        rw [mem_normalizedInvariants_iff, isNormalizedInvariant_iff, ← evalTrivialHom_apply,
          map_sub, evalTrivialHom_constInvariantHom, sub_self]⟩,
      evalTrivialHom T H α)
  invFun p := p.1.1 + constInvariantHom T H p.2
  left_inv α := sub_add_cancel _ _
  right_inv p := by
    have hp1 : evalTrivialHom T H p.1.1 = 0 := p.1.2
    ext
    · simp [map_add, hp1]
    · simp [map_add, hp1]
  map_add' α β := by
    ext K _ _ z
    · simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    · simp

/-- Definitional formula for the forward map of `invariantDecompAddEquiv`. -/
theorem invariantDecompAddEquiv_def (T : PointedFieldFunctor.{u, v} F)
    (H : CohomologyFunctor.{u, w} F) (α : CohomologicalInvariant T H) :
    invariantDecompAddEquiv T H α =
      (⟨α - constInvariantHom T H (evalTrivialHom T H α), by
          rw [mem_normalizedInvariants_iff, isNormalizedInvariant_iff, ← evalTrivialHom_apply,
            map_sub, evalTrivialHom_constInvariantHom, sub_self]⟩,
        evalTrivialHom T H α) := rfl

/-- Evaluation of the forward map of `invariantDecompAddEquiv`. -/
@[simp, grind =]
theorem invariantDecompAddEquiv_apply (T : PointedFieldFunctor.{u, v} F)
    (H : CohomologyFunctor.{u, w} F) (α : CohomologicalInvariant T H) :
    invariantDecompAddEquiv T H α =
      (⟨α - constInvariantHom T H (evalTrivialHom T H α), by
          rw [mem_normalizedInvariants_iff, isNormalizedInvariant_iff, ← evalTrivialHom_apply,
            map_sub, evalTrivialHom_constInvariantHom, sub_self]⟩,
        evalTrivialHom T H α) := rfl

/-- Evaluation of the inverse map of `invariantDecompAddEquiv`. -/
@[simp, grind =]
theorem invariantDecompAddEquiv_symm_apply (T : PointedFieldFunctor.{u, v} F)
    (H : CohomologyFunctor.{u, w} F) (p : normalizedInvariants T H × H.obj F) :
    (invariantDecompAddEquiv T H).symm p = p.1.1 + constInvariantHom T H p.2 := rfl

/-- **Splitting-extension vanishing**: if every torsor class `z : T.obj K` splits over some field
extension `σ : K →ₐ[F] L` for which `H.map σ` is injective, then every normalized invariant in
`normalizedInvariants T H` is zero. -/
theorem subsingleton_normalizedInvariants_of_splitting (T : PointedFieldFunctor.{u, v} F)
    (H : CohomologyFunctor.{u, w} F)
    (hSplit : ∀ (K : Type u) [Field K] [Algebra F K] (z : T.obj K),
      ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (σ : K →ₐ[F] L),
        T.map σ z = T.triv L ∧ Function.Injective (H.map σ)) :
    Subsingleton (normalizedInvariants T H) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun α ↦ Subtype.ext <|
    CohomologicalInvariant.ext_eval fun K _ _ z ↦ ?_
  obtain ⟨L, _, _, σ, htriv, hinj⟩ := hSplit K z
  apply hinj
  change H.map σ (α.1.eval K z) = H.map σ 0
  rw [map_zero, ← α.1.map_eval σ z, htriv, normalizedInvariants_eval_triv]

end Normalization

/-! ### 2. Cup-Product Pairings, Decomposable, Semi-Decomposable, and Indecomposable Invariants -/

/-- A natural biadditive cup-product pairing `H₂(-) × H₁(-) → H₃(-)` on cohomology functors over
`F`. -/
structure CohomologyCupPairing {F : Type u} [Field F]
    (H₂ H₁ H₃ : CohomologyFunctor.{u, w} F) where
  /-- Biadditive pairing at each field extension `K / F`. -/
  cup : ∀ (K : Type u) [Field K] [Algebra F K], H₂.obj K →+ H₁.obj K →+ H₃.obj K
  /-- Naturality of the cup product with respect to scalar extension `σ : K →ₐ[F] L`. -/
  map_cup : ∀ {K L : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L]
    (σ : K →ₐ[F] L) (x : H₂.obj K) (y : H₁.obj K),
    cup L (H₂.map σ x) (H₁.map σ y) = H₃.map σ (cup K x y)

section CupDecSdec

variable {F : Type u} [Field F] {H₂ H₁ H₃ : CohomologyFunctor.{u, w} F}

/-- Cup product of a normalized degree-2 invariant `β` with a constant degree-1 class
`x : H₁.obj F`. -/
def cupConstInvariant {T : PointedFieldFunctor.{u, v} F} (P : CohomologyCupPairing H₂ H₁ H₃)
    (β : normalizedInvariants T H₂) (x : H₁.obj F) : normalizedInvariants T H₃ :=
  ⟨{ eval := fun K _ _ z ↦ P.cup K (β.1.eval K z) (H₁.map (Algebra.ofId F K) x)
     map_eval := fun {K L} _ _ _ _ σ z ↦ by
       have hcomp : σ.comp (Algebra.ofId F K) = Algebra.ofId F L := by ext
       rw [β.1.map_eval, ← hcomp, H₁.map_comp, P.map_cup] },
    by
      rw [mem_normalizedInvariants_iff, isNormalizedInvariant_iff]
      change P.cup F (β.1.eval F (T.triv F)) (H₁.map (Algebra.ofId F F) x) = 0
      rw [normalizedInvariants_eval_triv, map_zero, AddMonoidHom.zero_apply]⟩

/-- Definitional formula for evaluating `cupConstInvariant`. -/
theorem cupConstInvariant_def {T : PointedFieldFunctor.{u, v} F} (P : CohomologyCupPairing H₂ H₁ H₃)
    (β : normalizedInvariants T H₂) (x : H₁.obj F) (K : Type u) [Field K] [Algebra F K]
    (z : T.obj K) :
    (cupConstInvariant P β x).1.eval K z = P.cup K (β.1.eval K z) (H₁.map (Algebra.ofId F K) x) :=
  rfl

/-- Evaluation of `cupConstInvariant P β x` at a torsor class `z` over `K`. -/
@[simp, grind =]
theorem cupConstInvariant_eval {T : PointedFieldFunctor.{u, v} F}
    (P : CohomologyCupPairing H₂ H₁ H₃) (β : normalizedInvariants T H₂) (x : H₁.obj F)
    (K : Type u) [Field K] [Algebra F K] (z : T.obj K) :
    (cupConstInvariant P β x).1.eval K z = P.cup K (β.1.eval K z) (H₁.map (Algebra.ofId F K) x) :=
  rfl

/-- Left zero law for `cupConstInvariant`. -/
@[simp]
theorem cupConstInvariant_zero_left {T : PointedFieldFunctor.{u, v} F}
    (P : CohomologyCupPairing H₂ H₁ H₃) (x : H₁.obj F) :
    cupConstInvariant (T := T) P 0 x = 0 :=
  Subtype.ext <| CohomologicalInvariant.ext_eval fun _ _ _ _ ↦ by simp

/-- Right zero law for `cupConstInvariant`. -/
@[simp]
theorem cupConstInvariant_zero_right {T : PointedFieldFunctor.{u, v} F}
    (P : CohomologyCupPairing H₂ H₁ H₃) (β : normalizedInvariants T H₂) :
    cupConstInvariant P β 0 = 0 :=
  Subtype.ext <| CohomologicalInvariant.ext_eval fun _ _ _ _ ↦ by simp

/-- Left negation law for `cupConstInvariant`. -/
@[simp]
theorem cupConstInvariant_neg_left {T : PointedFieldFunctor.{u, v} F}
    (P : CohomologyCupPairing H₂ H₁ H₃) (β : normalizedInvariants T H₂) (x : H₁.obj F) :
    cupConstInvariant P (-β) x = -cupConstInvariant P β x :=
  Subtype.ext <| CohomologicalInvariant.ext_eval fun _ _ _ _ ↦ by simp

/-- Right negation law for `cupConstInvariant`. -/
@[simp]
theorem cupConstInvariant_neg_right {T : PointedFieldFunctor.{u, v} F}
    (P : CohomologyCupPairing H₂ H₁ H₃) (β : normalizedInvariants T H₂) (x : H₁.obj F) :
    cupConstInvariant P β (-x) = -cupConstInvariant P β x :=
  Subtype.ext <| CohomologicalInvariant.ext_eval fun _ _ _ _ ↦ by simp

/-- Subgroup $\mathrm{Dec}(T)$ of decomposable normalized degree-3 invariants generated by cup
products `cupConstInvariant P β x`. -/
def decInvariants (T : PointedFieldFunctor.{u, v} F) (P : CohomologyCupPairing H₂ H₁ H₃) :
    AddSubgroup (normalizedInvariants T H₃) :=
  AddSubgroup.closure
    (Set.range fun p : normalizedInvariants T H₂ × H₁.obj F ↦ cupConstInvariant P p.1 p.2)

/-- Definitional unfolding of `decInvariants`. -/
theorem decInvariants_def (T : PointedFieldFunctor.{u, v} F) (P : CohomologyCupPairing H₂ H₁ H₃) :
    decInvariants T P = AddSubgroup.closure
      (Set.range fun p : normalizedInvariants T H₂ × H₁.obj F ↦ cupConstInvariant P p.1 p.2) :=
  rfl

/-- Every generator `cupConstInvariant P β x` belongs to `decInvariants T P`. -/
theorem cupConstInvariant_mem_decInvariants {T : PointedFieldFunctor.{u, v} F}
    (P : CohomologyCupPairing H₂ H₁ H₃) (β : normalizedInvariants T H₂) (x : H₁.obj F) :
    cupConstInvariant P β x ∈ decInvariants T P :=
  AddSubgroup.subset_closure ⟨(β, x), rfl⟩

/-- Quotient group $\mathrm{Inv}^3(T)_{\mathrm{ind}} = \mathrm{Inv}^3(T)_{\mathrm{norm}} /
\mathrm{Dec}(T)$ of indecomposable degree-3 invariants. -/
abbrev IndInv3 (T : PointedFieldFunctor.{u, v} F) (P : CohomologyCupPairing H₂ H₁ H₃) :=
  normalizedInvariants T H₃ ⧸ decInvariants T P

/-- **Killing-base-$H^1$ vanishing for decomposable invariants**: if `H₁.map (Algebra.ofId F L) = 0`
(for example over an algebraic closure `L = AlgebraicClosure F`), then every decomposable
invariant vanishes identically over `L`. -/
theorem eval_eq_zero_of_mem_decInvariants {T : PointedFieldFunctor.{u, v} F}
    {P : CohomologyCupPairing H₂ H₁ H₃} (L : Type u) [Field L] [Algebra F L]
    (hKill : H₁.map (Algebra.ofId F L) = 0) {α : normalizedInvariants T H₃}
    (hα : α ∈ decInvariants T P) (z : T.obj L) : α.1.eval L z = 0 := by
  induction hα using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨⟨β, x⟩, rfl⟩ := hy
    rw [cupConstInvariant_eval, hKill, AddMonoidHom.zero_apply, map_zero]
  | zero => rfl
  | add x y _ _ ihx ihy =>
    change x.1.eval L z + y.1.eval L z = 0
    rw [ihx, ihy, add_zero]
  | neg x _ ihx =>
    change -x.1.eval L z = 0
    rw [ihx, neg_zero]

/-- **Non-decomposability criterion**: if `H₁.map (Algebra.ofId F L) = 0` and `α` evaluates to a
non-zero class at some torsor `z : T.obj L`, then `α` is not decomposable. -/
theorem not_mem_decInvariants_of_eval_ne_zero {T : PointedFieldFunctor.{u, v} F}
    {P : CohomologyCupPairing H₂ H₁ H₃} (L : Type u) [Field L] [Algebra F L]
    (hKill : H₁.map (Algebra.ofId F L) = 0) {α : normalizedInvariants T H₃}
    {z : T.obj L} (hne : α.1.eval L z ≠ 0) : α ∉ decInvariants T P :=
  fun hmem ↦ hne (eval_eq_zero_of_mem_decInvariants L hKill hmem z)

/-- Local cup-product subgroup at `(K, z)` generated by `{P.cup K (β.1.eval K z) c}` over all
normalized degree-2 invariants `β` and classes `c : H₁.obj K`. -/
def localCupSubgroup (T : PointedFieldFunctor.{u, v} F) (P : CohomologyCupPairing H₂ H₁ H₃)
    (K : Type u) [Field K] [Algebra F K] (z : T.obj K) : AddSubgroup (H₃.obj K) :=
  AddSubgroup.closure
    {y | ∃ (β : normalizedInvariants T H₂) (c : H₁.obj K), y = P.cup K (β.1.eval K z) c}

/-- Definitional unfolding of `localCupSubgroup`. -/
theorem localCupSubgroup_def (T : PointedFieldFunctor.{u, v} F) (P : CohomologyCupPairing H₂ H₁ H₃)
    (K : Type u) [Field K] [Algebra F K] (z : T.obj K) :
    localCupSubgroup T P K z = AddSubgroup.closure
      {y | ∃ (β : normalizedInvariants T H₂) (c : H₁.obj K), y = P.cup K (β.1.eval K z) c} := rfl

/-- Subgroup $\mathrm{Sdec}(T)$ of semi-decomposable normalized degree-3 invariants: for every
field extension `K / F` and every `z : T.obj K`, `α.1.eval K z` lies in the subgroup generated by
cup products `P.cup K (β.1.eval K z) c` with `β : normalizedInvariants T H₂` and `c : H₁.obj K`. -/
def sdecInvariants (T : PointedFieldFunctor.{u, v} F) (P : CohomologyCupPairing H₂ H₁ H₃) :
    AddSubgroup (normalizedInvariants T H₃) where
  carrier := {α | ∀ (K : Type u) [Field K] [Algebra F K] (z : T.obj K),
    α.1.eval K z ∈ localCupSubgroup T P K z}
  zero_mem' _ _ _ _ := zero_mem _
  add_mem' hα hβ K _ _ z := add_mem (hα K z) (hβ K z)
  neg_mem' hα K _ _ z := neg_mem (hα K z)

/-- Definitional unfolding of the carrier set of `sdecInvariants`. -/
theorem sdecInvariants_def (T : PointedFieldFunctor.{u, v} F) (P : CohomologyCupPairing H₂ H₁ H₃) :
    (sdecInvariants T P : Set (normalizedInvariants T H₃)) =
      {α | ∀ (K : Type u) [Field K] [Algebra F K] (z : T.obj K),
        α.1.eval K z ∈ localCupSubgroup T P K z} := rfl

/-- Characterization of membership in `sdecInvariants T P` via `localCupSubgroup`. -/
@[grind =]
theorem mem_sdecInvariants_iff {T : PointedFieldFunctor.{u, v} F}
    {P : CohomologyCupPairing H₂ H₁ H₃} (α : normalizedInvariants T H₃) :
    α ∈ sdecInvariants T P ↔ ∀ (K : Type u) [Field K] [Algebra F K] (z : T.obj K),
      α.1.eval K z ∈ localCupSubgroup T P K z := Iff.rfl

/-- Every decomposable invariant is semi-decomposable: `decInvariants T P ≤ sdecInvariants T P`. -/
theorem decInvariants_le_sdecInvariants (T : PointedFieldFunctor.{u, v} F)
    (P : CohomologyCupPairing H₂ H₁ H₃) : decInvariants T P ≤ sdecInvariants T P := by
  refine (AddSubgroup.closure_le (sdecInvariants T P)).mpr ?_
  rintro _ ⟨⟨β, x⟩, rfl⟩ K _ _ z
  exact AddSubgroup.subset_closure ⟨β, H₁.map (Algebra.ofId F K) x, rfl⟩

/-- Quotient group $\mathrm{Sdec}(T) / \mathrm{Dec}(T)$ of semi-decomposable modulo decomposable
degree-3 invariants. -/
abbrev SdecQuotDec (T : PointedFieldFunctor.{u, v} F) (P : CohomologyCupPairing H₂ H₁ H₃) :=
  sdecInvariants T P ⧸ (decInvariants T P).addSubgroupOf (sdecInvariants T P)

/-- Canonical inclusion homomorphism $\mathrm{Sdec}(T)/\mathrm{Dec}(T) \to_+
\mathrm{Inv}^3(T)_{\mathrm{ind}}$. -/
def sdecQuotDecToIndHom (T : PointedFieldFunctor.{u, v} F) (P : CohomologyCupPairing H₂ H₁ H₃) :
    SdecQuotDec T P →+ IndInv3 T P :=
  QuotientAddGroup.map ((decInvariants T P).addSubgroupOf (sdecInvariants T P))
    (decInvariants T P) (sdecInvariants T P).subtype le_rfl

/-- Definitional unfolding of `sdecQuotDecToIndHom`. -/
theorem sdecQuotDecToIndHom_def (T : PointedFieldFunctor.{u, v} F)
    (P : CohomologyCupPairing H₂ H₁ H₃) :
    sdecQuotDecToIndHom T P =
      QuotientAddGroup.map ((decInvariants T P).addSubgroupOf (sdecInvariants T P))
        (decInvariants T P) (sdecInvariants T P).subtype le_rfl := rfl

/-- Action of `sdecQuotDecToIndHom` on cosets `QuotientAddGroup.mk α`. -/
@[simp, grind =]
theorem sdecQuotDecToIndHom_mk (T : PointedFieldFunctor.{u, v} F)
    (P : CohomologyCupPairing H₂ H₁ H₃) (α : sdecInvariants T P) :
    sdecQuotDecToIndHom T P (QuotientAddGroup.mk α) = QuotientAddGroup.mk α.1 := rfl

/-- The canonical map `sdecQuotDecToIndHom T P : SdecQuotDec T P →+ IndInv3 T P` is injective. -/
theorem sdecQuotDecToIndHom_injective (T : PointedFieldFunctor.{u, v} F)
    (P : CohomologyCupPairing H₂ H₁ H₃) : Function.Injective (sdecQuotDecToIndHom T P) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using QuotientAddGroup.induction_on with
  | H α =>
    rw [sdecQuotDecToIndHom_mk, QuotientAddGroup.eq_zero_iff] at hq
    exact (QuotientAddGroup.eq_zero_iff _).mpr hq

/-- A coset `QuotientAddGroup.mk x` lies in `(sdecQuotDecToIndHom T P).range` iff
`x ∈ sdecInvariants T P`. -/
theorem mem_range_sdecQuotDecToIndHom_iff (T : PointedFieldFunctor.{u, v} F)
    (P : CohomologyCupPairing H₂ H₁ H₃) (x : normalizedInvariants T H₃) :
    QuotientAddGroup.mk x ∈ (sdecQuotDecToIndHom T P).range ↔ x ∈ sdecInvariants T P := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      rw [sdecQuotDecToIndHom_mk, QuotientAddGroup.eq_iff_sub_mem] at hq
      have hsub : y.1 - x ∈ sdecInvariants T P := decInvariants_le_sdecInvariants T P hq
      have hx : y.1 - (y.1 - x) ∈ sdecInvariants T P := sub_mem y.2 hsub
      rwa [sub_sub_cancel] at hx
  · intro hx
    exact ⟨QuotientAddGroup.mk ⟨x, hx⟩, rfl⟩

/-- Canonical quotient surjection $\mathrm{Inv}^3(T)_{\mathrm{ind}} \twoheadrightarrow
\mathrm{Inv}^3(T)_{\mathrm{norm}} / \mathrm{Sdec}(T)$. -/
def indToQuotSdecHom (T : PointedFieldFunctor.{u, v} F) (P : CohomologyCupPairing H₂ H₁ H₃) :
    IndInv3 T P →+ normalizedInvariants T H₃ ⧸ sdecInvariants T P :=
  QuotientAddGroup.map (decInvariants T P) (sdecInvariants T P)
    (AddMonoidHom.id (normalizedInvariants T H₃)) (decInvariants_le_sdecInvariants T P)

/-- Definitional unfolding of `indToQuotSdecHom`. -/
theorem indToQuotSdecHom_def (T : PointedFieldFunctor.{u, v} F)
    (P : CohomologyCupPairing H₂ H₁ H₃) :
    indToQuotSdecHom T P =
      QuotientAddGroup.map (decInvariants T P) (sdecInvariants T P)
        (AddMonoidHom.id (normalizedInvariants T H₃)) (decInvariants_le_sdecInvariants T P) := rfl

/-- Action of `indToQuotSdecHom` on cosets `QuotientAddGroup.mk α`. -/
@[simp, grind =]
theorem indToQuotSdecHom_mk (T : PointedFieldFunctor.{u, v} F)
    (P : CohomologyCupPairing H₂ H₁ H₃) (α : normalizedInvariants T H₃) :
    indToQuotSdecHom T P (QuotientAddGroup.mk α) = QuotientAddGroup.mk α := rfl

/-- Surjectivity of `indToQuotSdecHom T P`. -/
theorem indToQuotSdecHom_surjective (T : PointedFieldFunctor.{u, v} F)
    (P : CohomologyCupPairing H₂ H₁ H₃) : Function.Surjective (indToQuotSdecHom T P) := by
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H α => exact ⟨QuotientAddGroup.mk α, rfl⟩

/-- Exactness of $0 \to \mathrm{Sdec}(T)/\mathrm{Dec}(T) \to \mathrm{Inv}^3(T)_{\mathrm{ind}}
\to \mathrm{Inv}^3(T)_{\mathrm{norm}}/\mathrm{Sdec}(T) \to 0$. -/
theorem ker_indToQuotSdecHom_eq_range (T : PointedFieldFunctor.{u, v} F)
    (P : CohomologyCupPairing H₂ H₁ H₃) :
    (indToQuotSdecHom T P).ker = (sdecQuotDecToIndHom T P).range := by
  ext q
  induction q using QuotientAddGroup.induction_on with
  | H α =>
    rw [AddMonoidHom.mem_ker, indToQuotSdecHom_mk, QuotientAddGroup.eq_zero_iff,
      mem_range_sdecQuotDecToIndHom_iff]

end CupDecSdec

end AlgebraicGeometry
