module

public import PaperLib.Algebra.HomLie.Representation
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Alpha-k Derivations and First Cohomology of Hom-Lie Algebras

Foundational theory of $\alpha^k$-derivations, inner $\alpha^k$-derivations, first cohomology
$H^1(H, M)$, the commutator Lie algebra of derivations, and homogeneous decomposition of graded
derivations for Hom-Lie algebras over an arbitrary commutative ring `R`:

- `HomLieDerivation M k`: an `R`-linear map `D : L →ₗ[R] V` commuting with twists
  `D (H.twist x) = M.twist (D x)` and satisfying
  `D [x, y] = M.act (H.twistPow k x) (D y) - M.act (H.twistPow k y) (D x)`.
- `HomLieDerivation.IsInner`, `HomLieDerivation.innerSubmodule`,
  `HomLieDerivation.FirstCohomology`: inner $\alpha^k$-derivations form a submodule
  $\mathrm{Inn}_{\alpha^k}(H, M) \le \mathrm{Der}_{\alpha^k}(H, M)$, and
  $H^1(H, M) = \mathrm{Der}_{\alpha^0}(H, M) / \mathrm{Inn}_{\alpha^0}(H, M)$.
- `HomLieDerivation.commutator`, `HomLieDerivation.totalLieSubalgebra`: `[D₁, D₂]` maps
  $\mathrm{Der}_{\alpha^k}(H, H) \times \mathrm{Der}_{\alpha^l}(H, H)$ into
  $\mathrm{Der}_{\alpha^{k+l}}(H, H)$ for any Hom-Lie algebra `H` (without multiplicativity), so
  $\sum_{k \ge 0} \mathrm{Der}_{\alpha^k}(H, H)$ is a Lie subalgebra of `Module.End R L`.
- `HomLieDerivation.HasDegree`, `HomLieDerivation.degreeSubmodule`,
  `HomLieDerivation.degComponent`, `HomLieDerivation.finsum_degComponent_eq`: for an abelian group
  `G`, every $\alpha^k$-derivation between `G`-graded `H` and `M` decomposes pointwise as a
  finite sum of homogeneous $\alpha^k$-derivations of degrees `g : G`.

## Main declarations

- `HomLieDerivation`, `HomLieDerivation.toLinearMapHom`, `HomLieDerivation.toEnd`
- `HomLieDerivation.IsInner`, `HomLieDerivation.innerSubmodule`,
  `HomLieDerivation.FirstCohomology`, `HomLieDerivation.firstCohomologyMap`
- `HomLieDerivation.commutator`, `HomLieDerivation.zeroLieSubalgebra`,
  `HomLieDerivation.totalLieSubalgebra`
- `HomLieDerivation.HasDegree`, `HomLieDerivation.degreeSubmodule`,
  `HomLieDerivation.degComponent`, `HomLieDerivation.degComponent_hasDegree`,
  `HomLieDerivation.degComponent_support_finite`, `HomLieDerivation.finsum_degComponent_eq`
-/

public section

open PaperLib

universe u v w w₁ uG

/-! ### 1. Alpha-k Derivations of Hom-Lie Algebras -/

/-- An *$\alpha^k$-derivation* of a Hom-Lie `R`-algebra `H = (L, [·, ·], α)` with values in a
Hom-`H`-module `M = (V, ρ, β)` is an `R`-linear map `D : L →ₗ[R] V` commuting with twists
(`D (α x) = β (D x)`) and satisfying `D [x, y] = ρ(α^k(x))(D y) - ρ(α^k(y))(D x)`. -/
structure HomLieDerivation {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {H : HomLieAlgebra R L} (M : HomLieModule H V) (k : ℕ) extends
    HomModuleHom H.toHomModule M.toHomModule where
  /-- The `α^k`-derivation Leibniz rule on brackets. -/
  map_bracket' : ∀ x y : L,
    toLinearMap (H.bracket x y) =
      M.act (H.twistPow k x) (toLinearMap y) - M.act (H.twistPow k y) (toLinearMap x)

namespace HomLieDerivation

section Basic

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
variable {H : HomLieAlgebra R L} {M : HomLieModule H V} {k : ℕ}

/-- Coercion of a `HomLieDerivation` to a function `L → V`. -/
instance instFunLike : FunLike (HomLieDerivation M k) L V where
  coe D := D.toLinearMap
  coe_injective D₁ D₂ h := by
    cases D₁; cases D₂; congr
    exact HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

/-- `LinearMapClass` instance on `HomLieDerivation M k`. -/
instance instLinearMapClass : LinearMapClass (HomLieDerivation M k) R L V where
  map_add D x y := D.toLinearMap.map_add x y
  map_smulₛₗ D r x := D.toLinearMap.map_smul r x

/-- Extensionality for `HomLieDerivation`. -/
@[ext]
theorem ext {D₁ D₂ : HomLieDerivation M k} (h : ∀ x : L, D₁ x = D₂ x) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

/-- Evaluation of `toHomModuleHom` agrees with coercion to a function. -/
@[simp, grind =]
theorem coe_toHomModuleHom (D : HomLieDerivation M k) (x : L) : D.toHomModuleHom x = D x := by rfl

/-- Evaluation of `toLinearMap` agrees with coercion to a function. -/
@[grind =]
theorem coe_toLinearMap (D : HomLieDerivation M k) (x : L) : D.toLinearMap x = D x := by rfl

/-- Every `α^k`-derivation commutes with the twisting maps. -/
@[simp, grind =]
theorem map_twist (D : HomLieDerivation M k) (x : L) : D (H.twist x) = M.twist (D x) :=
  D.map_twist' x

/-- Every `α^k`-derivation commutes with all iterates of the twisting maps. -/
@[simp, grind =]
theorem map_twistPow (D : HomLieDerivation M k) (n : ℕ) (x : L) :
    D (H.twistPow n x) = M.twistPow n (D x) :=
  D.toHomModuleHom.map_twistPow n x

/-- The `α^k`-derivation Leibniz rule on brackets. -/
@[simp, grind =]
theorem map_bracket (D : HomLieDerivation M k) (x y : L) :
    D (H.bracket x y) = M.act (H.twistPow k x) (D y) - M.act (H.twistPow k y) (D x) :=
  D.map_bracket' x y

/-- Alternate Leibniz identity for derivations into the adjoint module:
`D [x, y] = [α^k(x), D y] + [D x, α^k(y)]`. -/
theorem map_bracket_adjoint_add (D : HomLieDerivation (HomLieModule.adjoint H) k) (x y : L) :
    D (H.bracket x y) = H.bracket (H.twistPow k x) (D y) + H.bracket (D x) (H.twistPow k y) := by
  rw [D.map_bracket, HomLieModule.adjoint_act, HomLieModule.adjoint_act,
    H.bracket_skew (H.twistPow k y) (D x), sub_neg_eq_add]

instance instZero : Zero (HomLieDerivation M k) where
  zero := { toLinearMap := 0, map_twist' := fun _ ↦ by simp, map_bracket' := fun _ _ ↦ by simp }

/-- Evaluation of the zero derivation. -/
@[simp, grind =]
theorem zero_apply (x : L) : (0 : HomLieDerivation M k) x = 0 := by rfl

instance instInhabited : Inhabited (HomLieDerivation M k) := ⟨0⟩

instance instAdd : Add (HomLieDerivation M k) where
  add D₁ D₂ :=
    { toLinearMap := D₁.toLinearMap + D₂.toLinearMap
      map_twist' := fun x ↦ by simp
      map_bracket' := fun x y ↦ by
        simp only [LinearMap.add_apply, HomModuleHom.coe_toLinearMap, coe_toHomModuleHom,
          map_bracket, M.act_add_right]
        abel }

/-- Evaluation of a sum of `α^k`-derivations. -/
@[simp, grind =]
theorem add_apply (D₁ D₂ : HomLieDerivation M k) (x : L) : (D₁ + D₂) x = D₁ x + D₂ x := by rfl

instance instNeg : Neg (HomLieDerivation M k) where
  neg D :=
    { toLinearMap := -D.toLinearMap
      map_twist' := fun x ↦ by simp
      map_bracket' := fun x y ↦ by
        simp only [LinearMap.neg_apply, HomModuleHom.coe_toLinearMap, coe_toHomModuleHom,
          map_bracket, map_neg]
        abel }

/-- Evaluation of the negation of an `α^k`-derivation. -/
@[simp, grind =]
theorem neg_apply (D : HomLieDerivation M k) (x : L) : (-D) x = -D x := by rfl

instance instSub : Sub (HomLieDerivation M k) where
  sub D₁ D₂ :=
    { toLinearMap := D₁.toLinearMap - D₂.toLinearMap
      map_twist' := fun x ↦ by simp
      map_bracket' := fun x y ↦ by
        simp only [LinearMap.sub_apply, HomModuleHom.coe_toLinearMap, coe_toHomModuleHom,
          map_bracket, map_sub]
        abel }

/-- Evaluation of the difference of two `α^k`-derivations. -/
@[simp, grind =]
theorem sub_apply (D₁ D₂ : HomLieDerivation M k) (x : L) : (D₁ - D₂) x = D₁ x - D₂ x := by rfl

instance instSMul : SMul R (HomLieDerivation M k) where
  smul r D :=
    { toLinearMap := r • D.toLinearMap
      map_twist' := fun x ↦ by simp
      map_bracket' := fun x y ↦ by
        simp only [LinearMap.smul_apply, HomModuleHom.coe_toLinearMap, coe_toHomModuleHom,
          map_bracket, map_smul, smul_sub] }

/-- Evaluation of a scalar multiple of an `α^k`-derivation. -/
@[simp, grind =]
theorem smul_apply (r : R) (D : HomLieDerivation M k) (x : L) : (r • D) x = r • D x := by rfl

instance instAddCommGroup : AddCommGroup (HomLieDerivation M k) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

instance instModule : Module R (HomLieDerivation M k) where
  one_smul _ := ext fun _ ↦ one_smul _ _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul _ _

variable (M k) in
/-- Inclusion of `HomLieDerivation M k` into `L →ₗ[R] V` as an `R`-linear map. -/
def toLinearMapHom : HomLieDerivation M k →ₗ[R] (L →ₗ[R] V) where
  toFun D := D.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `toLinearMapHom` gives `D.toLinearMap`. -/
@[simp]
theorem toLinearMapHom_apply (D : HomLieDerivation M k) :
    toLinearMapHom M k D = D.toLinearMap := by rfl

/-- `toLinearMapHom` is injective. -/
theorem toLinearMapHom_injective : Function.Injective (toLinearMapHom M k) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun f : L →ₗ[R] V ↦ f x) h

variable (M k) in
/-- Inclusion of `HomLieDerivation M k` into `Module.End R L` when `V = L`. -/
def toEnd (M : HomLieModule H L) (k : ℕ) : HomLieDerivation M k →ₗ[R] Module.End R L :=
  toLinearMapHom M k

/-- Definitional unfolding of `toEnd`. -/
theorem toEnd_def (M : HomLieModule H L) (k : ℕ) : toEnd M k = toLinearMapHom M k := by rfl

/-- Evaluation of `toEnd` on a derivation gives `D.toLinearMap`. -/
@[simp, grind =]
theorem toEnd_apply (M : HomLieModule H L) (k : ℕ) (D : HomLieDerivation M k) :
    toEnd M k D = D.toLinearMap := by rfl

/-- `toEnd` is injective. -/
theorem toEnd_injective (M : HomLieModule H L) (k : ℕ) : Function.Injective (toEnd M k) :=
  toLinearMapHom_injective

/-- Post-composition of an `α^k`-derivation by a morphism of Hom-`H`-modules. -/
def compHomLieModuleHom {V₂ : Type w₁} [AddCommGroup V₂] [Module R V₂]
    {M₂ : HomLieModule H V₂} (f : HomLieModuleHom M M₂) (k : ℕ) :
    HomLieDerivation M k →ₗ[R] HomLieDerivation M₂ k where
  toFun D :=
    { toHomModuleHom := f.toHomModuleHom.comp D.toHomModuleHom
      map_bracket' := fun x y ↦ by
        change f (D (H.bracket x y)) =
          M₂.act (H.twistPow k x) (f (D y)) - M₂.act (H.twistPow k y) (f (D x))
        rw [D.map_bracket, map_sub, f.map_act, f.map_act] }
  map_add' D₁ D₂ := ext fun x ↦ map_add f (D₁ x) (D₂ x)
  map_smul' r D := ext fun x ↦ map_smul f r (D x)

/-- Evaluation of `compHomLieModuleHom`. -/
@[simp, grind =]
theorem compHomLieModuleHom_apply {V₂ : Type w₁} [AddCommGroup V₂] [Module R V₂]
    {M₂ : HomLieModule H V₂} (f : HomLieModuleHom M M₂) (k : ℕ)
    (D : HomLieDerivation M k) (x : L) :
    compHomLieModuleHom f k D x = f (D x) := by rfl

end Basic

/-! ### 2. Inner Alpha-k Derivations and First Cohomology -/

section InnerAndCohomology

variable {R : Type u} {L : Type v} {V : Type w} {V₂ : Type w₁}
variable [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
variable [AddCommGroup V₂] [Module R V₂]
variable {H : HomLieAlgebra R L} {M : HomLieModule H V} {k : ℕ}

/-- An `α^k`-derivation `D : HomLieDerivation M k` is *inner* if there exists `v : V` such that
`D x = M.act (H.twistPow k x) v` for all `x : L`. -/
def IsInner (D : HomLieDerivation M k) : Prop :=
  ∃ v : V, ∀ x : L, D x = M.act (H.twistPow k x) v

/-- Characterization of `HomLieDerivation.IsInner`. -/
@[simp]
theorem isInner_iff (D : HomLieDerivation M k) :
    D.IsInner ↔ ∃ v : V, ∀ x : L, D x = M.act (H.twistPow k x) v := by rfl

/-- The zero derivation is inner (witnessed by `0 : V`). -/
theorem zero_isInner : (0 : HomLieDerivation M k).IsInner := ⟨0, fun x ↦ by simp⟩

/-- The sum of two inner `α^k`-derivations is inner. -/
theorem IsInner.add {D₁ D₂ : HomLieDerivation M k}
    (h₁ : D₁.IsInner) (h₂ : D₂.IsInner) : (D₁ + D₂).IsInner := by
  rcases h₁ with ⟨v₁, hv₁⟩; rcases h₂ with ⟨v₂, hv₂⟩
  exact ⟨v₁ + v₂, fun x ↦ by simp [hv₁ x, hv₂ x, M.act_add_right]⟩

/-- The negation of an inner `α^k`-derivation is inner. -/
theorem IsInner.neg {D : HomLieDerivation M k} (h : D.IsInner) : (-D).IsInner := by
  rcases h with ⟨v, hv⟩; exact ⟨-v, fun x ↦ by simp [hv x]⟩

/-- The difference of two inner `α^k`-derivations is inner. -/
theorem IsInner.sub {D₁ D₂ : HomLieDerivation M k}
    (h₁ : D₁.IsInner) (h₂ : D₂.IsInner) : (D₁ - D₂).IsInner := by
  rcases h₁ with ⟨v₁, hv₁⟩; rcases h₂ with ⟨v₂, hv₂⟩
  exact ⟨v₁ - v₂, fun x ↦ by simp [hv₁ x, hv₂ x]⟩

/-- Any scalar multiple of an inner `α^k`-derivation is inner. -/
theorem IsInner.smul (r : R) {D : HomLieDerivation M k} (h : D.IsInner) : (r • D).IsInner := by
  rcases h with ⟨v, hv⟩; exact ⟨r • v, fun x ↦ by simp [hv x]⟩

/-- Post-composition by a Hom-`H`-module morphism preserves inner derivations. -/
theorem IsInner.compHomLieModuleHom {M₂ : HomLieModule H V₂}
    (f : HomLieModuleHom M M₂) {D : HomLieDerivation M k} (h : D.IsInner) :
    (compHomLieModuleHom f k D).IsInner := by
  rcases h with ⟨v, hv⟩; exact ⟨f v, fun x ↦ by simp [hv x]⟩

variable (M k) in
/-- The `R`-submodule $\mathrm{Inn}_{\alpha^k}(H, M)$ of inner `α^k`-derivations. -/
def innerSubmodule : Submodule R (HomLieDerivation M k) where
  carrier := {D | D.IsInner}
  zero_mem' := zero_isInner
  add_mem' := IsInner.add
  smul_mem' r _ h := h.smul r

/-- Membership in `innerSubmodule M k` is equivalent to `IsInner`. -/
@[simp]
theorem mem_innerSubmodule (D : HomLieDerivation M k) :
    D ∈ innerSubmodule M k ↔ D.IsInner := by rfl

private theorem twistPow_eq_self (hH : H.twist = LinearMap.id) (n : ℕ) (z : L) :
    H.twistPow n z = z := by
  induction n with
  | zero => simp
  | succ m ih => simp [hH, ih]

/-- When `H` and `M` both have identity twist maps, every `v : V` yields an inner
`α^k`-derivation `x ↦ M.act x v`. -/
def ofTwistId (M : HomLieModule H V) (k : ℕ)
    (hH : H.twist = LinearMap.id) (hM : M.twist = LinearMap.id) :
    V →ₗ[R] HomLieDerivation M k where
  toFun v :=
    { toLinearMap := M.act.flip v
      map_twist' := fun x ↦ by simp only [LinearMap.flip_apply, hH, hM, LinearMap.id_apply]
      map_bracket' := fun x y ↦ by
        have hact := M.act_bracket_twist x y v
        simp only [hH, hM, LinearMap.id_apply] at hact
        simp only [LinearMap.flip_apply, twistPow_eq_self hH]
        exact hact }
  map_add' v₁ v₂ := ext fun x ↦ M.act_add_right x v₁ v₂
  map_smul' r v := ext fun x ↦ map_smul (M.act x) r v

/-- Evaluation of `ofTwistId`. -/
@[simp, grind =]
theorem ofTwistId_apply (M : HomLieModule H V) (k : ℕ)
    (hH : H.twist = LinearMap.id) (hM : M.twist = LinearMap.id) (v : V) (x : L) :
    ofTwistId M k hH hM v x = M.act x v := by rfl

/-- Every derivation produced by `ofTwistId` is inner. -/
theorem ofTwistId_isInner (M : HomLieModule H V) (k : ℕ)
    (hH : H.twist = LinearMap.id) (hM : M.twist = LinearMap.id) (v : V) :
    (ofTwistId M k hH hM v).IsInner :=
  ⟨v, fun x ↦ by rw [ofTwistId_apply, twistPow_eq_self hH]⟩

/-- Over a trivial Hom-`H`-module, the inner `α^k`-derivation submodule is `⊥`. -/
theorem innerSubmodule_trivial_eq_bot (N : HomModule R V) (k : ℕ) :
    innerSubmodule (HomLieModule.trivial H N) k = ⊥ := by
  rw [eq_bot_iff]; rintro D hD; obtain ⟨v, hv⟩ := (mem_innerSubmodule D).mp hD
  rw [Submodule.mem_bot]; ext x; simpa using hv x

variable (M) in
/-- The *first cohomology* $H^1(H, M) = \mathrm{Der}_{\alpha^0}(H, M) /
\mathrm{Inn}_{\alpha^0}(H, M)$ of a Hom-Lie algebra `H` with coefficients in `M`. -/
abbrev FirstCohomology (M : HomLieModule H V) : Type _ :=
  HomLieDerivation M 0 ⧸ innerSubmodule M 0

variable (M) in
/-- Quotient map `Der(H, M) →ₗ[R] H^1(H, M)`. -/
def firstCohomologyMk : HomLieDerivation M 0 →ₗ[R] FirstCohomology M :=
  (innerSubmodule M 0).mkQ

/-- A derivation vanishes in `FirstCohomology M` if and only if it is inner. -/
@[simp]
theorem firstCohomologyMk_eq_zero_iff (D : HomLieDerivation M 0) :
    firstCohomologyMk M D = 0 ↔ D.IsInner := by
  rw [firstCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_innerSubmodule]

/-- Functoriality of `FirstCohomology` along a morphism of Hom-`H`-modules. -/
def firstCohomologyMap {M₁ : HomLieModule H V} {M₂ : HomLieModule H V₂}
    (f : HomLieModuleHom M₁ M₂) : FirstCohomology M₁ →ₗ[R] FirstCohomology M₂ :=
  Submodule.mapQ (innerSubmodule M₁ 0) (innerSubmodule M₂ 0) (compHomLieModuleHom f 0)
    fun _ hD ↦ (mem_innerSubmodule _).mpr
      (IsInner.compHomLieModuleHom f ((mem_innerSubmodule _).mp hD))

/-- Action of `firstCohomologyMap` on cosets. -/
@[simp]
theorem firstCohomologyMap_mk {M₁ : HomLieModule H V} {M₂ : HomLieModule H V₂}
    (f : HomLieModuleHom M₁ M₂) (D : HomLieDerivation M₁ 0) :
    firstCohomologyMap f (firstCohomologyMk M₁ D) =
      firstCohomologyMk M₂ (compHomLieModuleHom f 0 D) := by rfl

/-- Over a trivial Hom-`H`-module, `H^1(H, M)` is canonically isomorphic to `Der(H, M)`. -/
noncomputable def firstCohomologyEquivOfTrivial (N : HomModule R V) :
    FirstCohomology (HomLieModule.trivial H N) ≃ₗ[R]
      HomLieDerivation (HomLieModule.trivial H N) 0 :=
  Submodule.quotEquivOfEqBot _ (innerSubmodule_trivial_eq_bot N 0)

end InnerAndCohomology

/-! ### 3. Commutator Lie Subalgebra of Alpha-k Derivations -/

section Commutator

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
variable {H : HomLieAlgebra R L}

/-- The commutator `[D₁, D₂] = D₁ ∘ D₂ - D₂ ∘ D₁` of an `α^k`-derivation and an `α^l`-derivation
into the adjoint representation is an `α^(k+l)`-derivation, without assuming multiplicativity
of `H`. -/
def commutator {k l : ℕ}
    (D₁ : HomLieDerivation (HomLieModule.adjoint H) k)
    (D₂ : HomLieDerivation (HomLieModule.adjoint H) l) :
    HomLieDerivation (HomLieModule.adjoint H) (k + l) where
  toLinearMap := D₁.toLinearMap.comp D₂.toLinearMap - D₂.toLinearMap.comp D₁.toLinearMap
  map_twist' x := by
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      HomModuleHom.coe_toLinearMap, coe_toHomModuleHom, HomLieModule.adjoint_twist,
      D₂.map_twist, D₁.map_twist, map_sub]
  map_bracket' x y := by
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      HomModuleHom.coe_toLinearMap, coe_toHomModuleHom, HomLieModule.adjoint_act]
    have h12 : D₁ (D₂ (H.bracket x y)) =
        (H.bracket (H.twistPow (k + l) x) (D₁ (D₂ y)) -
          H.bracket (H.twistPow k (D₂ y)) (H.twistPow l (D₁ x))) -
        (H.bracket (H.twistPow (k + l) y) (D₁ (D₂ x)) -
          H.bracket (H.twistPow k (D₂ x)) (H.twistPow l (D₁ y))) := by
      rw [D₂.map_bracket, HomLieModule.adjoint_act, HomLieModule.adjoint_act, map_sub,
        D₁.map_bracket, D₁.map_bracket]
      simp only [HomLieModule.adjoint_act]
      rw [D₁.map_twistPow, D₁.map_twistPow]
      simp only [HomLieModule.adjoint_toHomModule]
      rw [← H.twistPow_add_apply k l x, ← H.twistPow_add_apply k l y]
    have h21 : D₂ (D₁ (H.bracket x y)) =
        (H.bracket (H.twistPow (k + l) x) (D₂ (D₁ y)) -
          H.bracket (H.twistPow l (D₁ y)) (H.twistPow k (D₂ x))) -
        (H.bracket (H.twistPow (k + l) y) (D₂ (D₁ x)) -
          H.bracket (H.twistPow l (D₁ x)) (H.twistPow k (D₂ y))) := by
      rw [D₁.map_bracket, HomLieModule.adjoint_act, HomLieModule.adjoint_act, map_sub,
        D₂.map_bracket, D₂.map_bracket]
      simp only [HomLieModule.adjoint_act]
      rw [D₂.map_twistPow, D₂.map_twistPow]
      simp only [HomLieModule.adjoint_toHomModule]
      rw [← H.twistPow_add_apply l k x, ← H.twistPow_add_apply l k y, add_comm l k]
    rw [h12, h21, H.bracket_skew (H.twistPow l (D₁ y)) (H.twistPow k (D₂ x)),
      H.bracket_skew (H.twistPow l (D₁ x)) (H.twistPow k (D₂ y)), map_sub, map_sub]
    abel

/-- Pointwise evaluation of `D₁.commutator D₂`. -/
@[simp, grind =]
theorem commutator_apply {k l : ℕ}
    (D₁ : HomLieDerivation (HomLieModule.adjoint H) k)
    (D₂ : HomLieDerivation (HomLieModule.adjoint H) l) (x : L) :
    (D₁.commutator D₂) x = D₁ (D₂ x) - D₂ (D₁ x) := by rfl

/-- The underlying linear map of `D₁.commutator D₂` equals the associative ring commutator
`⁅D₁.toLinearMap, D₂.toLinearMap⁆` in `Module.End R L`. -/
theorem commutator_toLinearMap {k l : ℕ}
    (D₁ : HomLieDerivation (HomLieModule.adjoint H) k)
    (D₂ : HomLieDerivation (HomLieModule.adjoint H) l) :
    (D₁.commutator D₂).toLinearMap = ⁅D₁.toLinearMap, D₂.toLinearMap⁆ := by
  ext x; rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]; rfl

/-- `toEnd` form of `commutator_toLinearMap`. -/
theorem commutator_toEnd {k l : ℕ}
    (D₁ : HomLieDerivation (HomLieModule.adjoint H) k)
    (D₂ : HomLieDerivation (HomLieModule.adjoint H) l) :
    toEnd (HomLieModule.adjoint H) (k + l) (D₁.commutator D₂) =
      ⁅toEnd (HomLieModule.adjoint H) k D₁, toEnd (HomLieModule.adjoint H) l D₂⁆ :=
  commutator_toLinearMap D₁ D₂

end Commutator

section TotalLieSubalgebra

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The space $\mathrm{Der}_{\alpha^0}(H, H)$ as an `R`-Lie subalgebra of `Module.End R L`. -/
def zeroLieSubalgebra (H : HomLieAlgebra R L) : LieSubalgebra R (Module.End R L) where
  toSubmodule := LinearMap.range (toLinearMapHom (M := HomLieModule.adjoint H) 0)
  lie_mem' := by
    rintro _ _ ⟨D₁, rfl⟩ ⟨D₂, rfl⟩
    exact ⟨D₁.commutator D₂, commutator_toLinearMap D₁ D₂⟩

/-- Underlying submodule of `zeroLieSubalgebra H`. -/
@[simp]
theorem zeroLieSubalgebra_toSubmodule (H : HomLieAlgebra R L) :
    (zeroLieSubalgebra H : Submodule R (Module.End R L)) =
      LinearMap.range (toLinearMapHom (M := HomLieModule.adjoint H) 0) := by rfl

/-- The total derivation Lie subalgebra $\sum_{k \ge 0} \mathrm{Der}_{\alpha^k}(H, H)$
in `Module.End R L`, defined as the supremum of the ranges of `toLinearMapHom k`. -/
def totalLieSubalgebra (H : HomLieAlgebra R L) : LieSubalgebra R (Module.End R L) where
  toSubmodule := ⨆ k : ℕ, LinearMap.range (toLinearMapHom (M := HomLieModule.adjoint H) k)
  lie_mem' := by
    intro f g hf hg
    let S : Submodule R (Module.End R L) :=
      ⨆ k : ℕ, LinearMap.range (toLinearMapHom (M := HomLieModule.adjoint H) k)
    change ⁅f, g⁆ ∈ S
    have hD1 : ∀ (k : ℕ) (D₁ : HomLieDerivation (HomLieModule.adjoint H) k),
        ⁅D₁.toLinearMap, g⁆ ∈ S := by
      intro k D₁
      refine Submodule.iSup_induction _ (motive := fun y ↦ ⁅D₁.toLinearMap, y⁆ ∈ S) hg ?_ ?_ ?_
      · rintro l _ ⟨D₂, rfl⟩
        rw [toLinearMapHom_apply, ← commutator_toLinearMap D₁ D₂]
        exact Submodule.mem_iSup_of_mem (k + l) ⟨D₁.commutator D₂, rfl⟩
      · rw [lie_zero]; exact S.zero_mem
      · intro g₁ g₂ h₁ h₂; rw [lie_add]; exact S.add_mem h₁ h₂
    refine Submodule.iSup_induction _ (motive := fun x ↦ ⁅x, g⁆ ∈ S) hf ?_ ?_ ?_
    · rintro k _ ⟨D₁, rfl⟩; exact hD1 k D₁
    · rw [zero_lie]; exact S.zero_mem
    · intro f₁ f₂ h₁ h₂; rw [add_lie]; exact S.add_mem h₁ h₂

/-- Underlying submodule of `totalLieSubalgebra H`. -/
@[simp]
theorem totalLieSubalgebra_toSubmodule (H : HomLieAlgebra R L) :
    (totalLieSubalgebra H : Submodule R (Module.End R L)) =
      ⨆ k : ℕ, LinearMap.range (toLinearMapHom (M := HomLieModule.adjoint H) k) := by rfl

/-- Every `α^k`-derivation `D : HomLieDerivation (HomLieModule.adjoint H) k` belongs to
`totalLieSubalgebra H`. -/
theorem mem_totalLieSubalgebra_of_derivation {H : HomLieAlgebra R L} {k : ℕ}
    (D : HomLieDerivation (HomLieModule.adjoint H) k) :
    D.toLinearMap ∈ totalLieSubalgebra H :=
  Submodule.mem_iSup_of_mem k ⟨D, rfl⟩

/-- `toEnd` form of `mem_totalLieSubalgebra_of_derivation`. -/
theorem mem_totalLieSubalgebra_toEnd {H : HomLieAlgebra R L} {k : ℕ}
    (D : HomLieDerivation (HomLieModule.adjoint H) k) :
    toEnd (HomLieModule.adjoint H) k D ∈ totalLieSubalgebra H :=
  mem_totalLieSubalgebra_of_derivation D

/-- `zeroLieSubalgebra H` is contained in `totalLieSubalgebra H`. -/
theorem zeroLieSubalgebra_le_totalLieSubalgebra (H : HomLieAlgebra R L) :
    zeroLieSubalgebra H ≤ totalLieSubalgebra H :=
  fun _ ⟨D, hD⟩ ↦ hD ▸ mem_totalLieSubalgebra_of_derivation D

end TotalLieSubalgebra

/-! ### 4. Homogeneous Decomposition of Graded Derivations -/

section Graded

variable {R : Type u} {L : Type v} {V : Type w} {G : Type uG}
variable [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
variable {H : HomLieAlgebra R L} {M : HomLieModule H V} {k : ℕ}

section DegreePredicate

variable [Add G]

/-- An `α^k`-derivation `D` has *degree `g : G`* with respect to decompositions `ℒ` of `L` and
`𝒱` of `V` if `D (ℒ h) ⊆ 𝒱 (g + h)` for all `h : G`. -/
def HasDegree (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V)
    (D : HomLieDerivation M k) (g : G) : Prop :=
  ∀ h : G, ∀ x ∈ ℒ h, D x ∈ 𝒱 (g + h)

/-- Characterization of `HomLieDerivation.HasDegree`. -/
theorem hasDegree_iff (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V)
    (D : HomLieDerivation M k) (g : G) :
    D.HasDegree ℒ 𝒱 g ↔ ∀ h : G, ∀ x ∈ ℒ h, D x ∈ 𝒱 (g + h) := by rfl

/-- The zero derivation has every degree `g : G`. -/
theorem zero_hasDegree (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V) (g : G) :
    (0 : HomLieDerivation M k).HasDegree ℒ 𝒱 g :=
  fun _ _ _ ↦ (𝒱 _).zero_mem

/-- Sum of derivations of degree `g` has degree `g`. -/
theorem HasDegree.add {ℒ : G → Submodule R L} {𝒱 : G → Submodule R V} {g : G}
    {D₁ D₂ : HomLieDerivation M k}
    (h₁ : D₁.HasDegree ℒ 𝒱 g) (h₂ : D₂.HasDegree ℒ 𝒱 g) :
    (D₁ + D₂).HasDegree ℒ 𝒱 g :=
  fun h x hx ↦ (𝒱 (g + h)).add_mem (h₁ h x hx) (h₂ h x hx)

/-- Negation preserves degree `g`. -/
theorem HasDegree.neg {ℒ : G → Submodule R L} {𝒱 : G → Submodule R V} {g : G}
    {D : HomLieDerivation M k} (h : D.HasDegree ℒ 𝒱 g) : (-D).HasDegree ℒ 𝒱 g :=
  fun p x hx ↦ (𝒱 (g + p)).neg_mem (h p x hx)

/-- Scalar multiplication preserves degree `g`. -/
theorem HasDegree.smul (r : R) {ℒ : G → Submodule R L} {𝒱 : G → Submodule R V} {g : G}
    {D : HomLieDerivation M k} (h : D.HasDegree ℒ 𝒱 g) : (r • D).HasDegree ℒ 𝒱 g :=
  fun p x hx ↦ (𝒱 (g + p)).smul_mem r (h p x hx)

variable (M k) in
/-- The `R`-submodule of `α^k`-derivations of homogeneous degree `g : G`. -/
def degreeSubmodule (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V) (g : G) :
    Submodule R (HomLieDerivation M k) where
  carrier := {D | D.HasDegree ℒ 𝒱 g}
  zero_mem' := zero_hasDegree ℒ 𝒱 g
  add_mem' := HasDegree.add
  smul_mem' r _ h := h.smul r

/-- Membership in `degreeSubmodule` is equivalent to `HasDegree`. -/
@[simp]
theorem mem_degreeSubmodule (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V) (g : G)
    (D : HomLieDerivation M k) :
    D ∈ degreeSubmodule M k ℒ 𝒱 g ↔ D.HasDegree ℒ 𝒱 g := by rfl

end DegreePredicate

/-- The commutator of homogeneous derivations of degrees `g₁` and `g₂` into the adjoint module
has degree `g₁ + g₂`. -/
theorem HasDegree.commutator [AddCommMonoid G] {ℒ : G → Submodule R L} {g₁ g₂ : G} {k l : ℕ}
    {D₁ : HomLieDerivation (HomLieModule.adjoint H) k}
    {D₂ : HomLieDerivation (HomLieModule.adjoint H) l}
    (h₁ : D₁.HasDegree ℒ ℒ g₁) (h₂ : D₂.HasDegree ℒ ℒ g₂) :
    (D₁.commutator D₂).HasDegree ℒ ℒ (g₁ + g₂) := by
  intro h x hx; rw [commutator_apply]
  refine (ℒ (g₁ + g₂ + h)).sub_mem ?_ ?_
  · rw [add_assoc]; exact h₁ (g₂ + h) (D₂ x) (h₂ h x hx)
  · rw [add_comm g₁ g₂, add_assoc]; exact h₂ (g₁ + h) (D₁ x) (h₁ h x hx)

section Decomposition

variable [AddCommGroup G] [DecidableEq G]

private theorem twistPow_mem (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    [_root_.HomLieAlgebra.IsGraded H ℒ] {h : G} {x : L} (hx : x ∈ ℒ h) (n : ℕ) :
    H.twistPow n x ∈ ℒ h := by
  induction n with
  | zero => simpa using hx
  | succ m ih => rw [H.twistPow_succ_apply]; exact _root_.HomLieAlgebra.IsGraded.twist_mem ℒ ih

private theorem decompose_twist (M : HomLieModule H V) (ℒ : G → Submodule R L)
    (𝒱 : G → Submodule R V) [DirectSum.Decomposition ℒ] [DirectSum.Decomposition 𝒱]
    [M.IsGraded ℒ 𝒱] (v : V) (p : G) :
    (DirectSum.decompose 𝒱 (M.twist v) p : V) = M.twist (DirectSum.decompose 𝒱 v p : V) := by
  induction v using DirectSum.Decomposition.inductionOn 𝒱 with
  | zero => simp
  | homogeneous w =>
    obtain ⟨w, hw⟩ := w; rename_i q
    by_cases hpq : q = p
    · subst hpq
      rw [DirectSum.decompose_of_mem_same 𝒱 hw,
        DirectSum.decompose_of_mem_same 𝒱 (HomLieModule.IsGraded.twist_mem M ℒ 𝒱 hw)]
    · rw [DirectSum.decompose_of_mem_ne 𝒱 hw hpq,
        DirectSum.decompose_of_mem_ne 𝒱 (HomLieModule.IsGraded.twist_mem M ℒ 𝒱 hw) hpq, map_zero]
  | add v₁ v₂ ih₁ ih₂ =>
    simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ih₁, ih₂]

private theorem decompose_act_of_mem (M : HomLieModule H V) (ℒ : G → Submodule R L)
    (𝒱 : G → Submodule R V) [DirectSum.Decomposition ℒ] [DirectSum.Decomposition 𝒱]
    [M.IsGraded ℒ 𝒱] {h₁ : G} {x : L} (hx : x ∈ ℒ h₁) (v : V) (g h₂ : G) :
    (DirectSum.decompose 𝒱 (M.act x v) (g + h₁ + h₂) : V) =
      M.act x (DirectSum.decompose 𝒱 v (g + h₂) : V) := by
  induction v using DirectSum.Decomposition.inductionOn 𝒱 with
  | zero => simp
  | homogeneous w =>
    obtain ⟨w, hw⟩ := w; rename_i q
    have hact : M.act x w ∈ 𝒱 (h₁ + q) := HomLieModule.IsGraded.act_mem M ℒ 𝒱 hx hw
    have hdeg_iff : h₁ + q = g + h₁ + h₂ ↔ q = g + h₂ :=
      ⟨fun heq ↦ add_left_cancel (heq.trans (by abel)), fun heq ↦ by rw [heq]; abel⟩
    by_cases hq : q = g + h₂
    · subst hq
      have hq' : h₁ + (g + h₂) = g + h₁ + h₂ := by abel
      rw [← hq', DirectSum.decompose_of_mem_same 𝒱 hact, DirectSum.decompose_of_mem_same 𝒱 hw]
    · have hq' : h₁ + q ≠ g + h₁ + h₂ := fun hc ↦ hq (hdeg_iff.mp hc)
      rw [DirectSum.decompose_of_mem_ne 𝒱 hw hq,
        DirectSum.decompose_of_mem_ne 𝒱 hact hq', M.act_zero_right]
  | add v₁ v₂ ih₁ ih₂ =>
    simp only [M.act_add_right, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add, ih₁, ih₂]

/-- The homogeneous degree-`g` component of an `α^k`-derivation `D`, sending `u ∈ ℒ h` to
the `𝒱 (g + h)` component of `D u`. -/
def degComponent (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V)
    [DirectSum.Decomposition ℒ] [_root_.HomLieAlgebra.IsGraded H ℒ]
    [DirectSum.Decomposition 𝒱] [M.IsGraded ℒ 𝒱]
    (D : HomLieDerivation M k) (g : G) : HomLieDerivation M k :=
  let φ : ∀ h : G, ℒ h →ₗ[R] V := fun h ↦
    ((𝒱 (g + h)).subtype.comp
      ((DirectSum.component R G (fun p ↦ 𝒱 p) (g + h)).comp
        (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap)).comp
      (D.toLinearMap.comp (ℒ h).subtype)
  let f : L →ₗ[R] V :=
    (DirectSum.toModule R G V φ).comp (DirectSum.decomposeLinearEquiv ℒ).toLinearMap
  have hf_mem : ∀ (h : G) (u : L) (hu : u ∈ ℒ h),
      f u = (DirectSum.decompose 𝒱 (D u) (g + h) : V) := fun h u hu ↦ by
    change (DirectSum.toModule R G V φ) (DirectSum.decomposeLinearEquiv ℒ u) = _
    rw [show (u : L) = (⟨u, hu⟩ : ℒ h) from rfl,
      DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]; rfl
  { toLinearMap := f
    map_twist' := fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn ℒ with
      | zero => simp
      | homogeneous u =>
        obtain ⟨u, hu⟩ := u; rename_i h
        rw [hf_mem h u hu, hf_mem h (H.twist u) (_root_.HomLieAlgebra.IsGraded.twist_mem ℒ hu),
          D.map_twist, decompose_twist M ℒ 𝒱]
      | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    map_bracket' := fun x y ↦ by
      induction x using DirectSum.Decomposition.inductionOn ℒ generalizing y with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply]; rw [ih₁ y, ih₂ y]; abel
      | homogeneous u =>
        obtain ⟨u, hu⟩ := u; rename_i h₁
        induction y using DirectSum.Decomposition.inductionOn ℒ with
        | zero => simp
        | add y₁ y₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply]; rw [ih₁, ih₂]; abel
        | homogeneous v =>
          obtain ⟨v, hv⟩ := v; rename_i h₂
          have huv : H.bracket u v ∈ ℒ (h₁ + h₂) :=
            _root_.HomLieAlgebra.IsGraded.bracket_mem ℒ hu hv
          rw [hf_mem (h₁ + h₂) (H.bracket u v) huv, hf_mem h₁ u hu, hf_mem h₂ v hv,
            D.map_bracket, DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub]
          have h1 : (DirectSum.decompose 𝒱 (M.act (H.twistPow k u) (D v))
              (g + (h₁ + h₂)) : V) =
              M.act (H.twistPow k u) (DirectSum.decompose 𝒱 (D v) (g + h₂) : V) := by
            rw [← add_assoc]; exact decompose_act_of_mem M ℒ 𝒱 (twistPow_mem ℒ hu k) (D v) g h₂
          have h2 : (DirectSum.decompose 𝒱 (M.act (H.twistPow k v) (D u))
              (g + (h₁ + h₂)) : V) =
              M.act (H.twistPow k v) (DirectSum.decompose 𝒱 (D u) (g + h₁) : V) := by
            rw [show g + (h₁ + h₂) = g + h₂ + h₁ by abel]
            exact decompose_act_of_mem M ℒ 𝒱 (twistPow_mem ℒ hv k) (D u) g h₁
          rw [h1, h2] }

/-- Evaluation of `D.degComponent ℒ 𝒱 g` on a homogeneous element `u ∈ ℒ h`. -/
theorem degComponent_apply_of_mem (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V)
    [DirectSum.Decomposition ℒ] [_root_.HomLieAlgebra.IsGraded H ℒ]
    [DirectSum.Decomposition 𝒱] [M.IsGraded ℒ 𝒱]
    (D : HomLieDerivation M k) (g : G) {h : G} {u : L} (hu : u ∈ ℒ h) :
    D.degComponent ℒ 𝒱 g u = (DirectSum.decompose 𝒱 (D u) (g + h) : V) := by
  change (DirectSum.toModule R G V _) (DirectSum.decomposeLinearEquiv ℒ u) = _
  rw [show (u : L) = (⟨u, hu⟩ : ℒ h) from rfl,
    DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]; rfl

/-- `D.degComponent ℒ 𝒱 g` is homogeneous of degree `g`. -/
theorem degComponent_hasDegree (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V)
    [DirectSum.Decomposition ℒ] [_root_.HomLieAlgebra.IsGraded H ℒ]
    [DirectSum.Decomposition 𝒱] [M.IsGraded ℒ 𝒱]
    (D : HomLieDerivation M k) (g : G) :
    (D.degComponent ℒ 𝒱 g).HasDegree ℒ 𝒱 g := by
  intro h x hx; rw [degComponent_apply_of_mem ℒ 𝒱 D g hx]
  exact (DirectSum.decompose 𝒱 (D x) (g + h)).2

/-- If `D` is homogeneous of degree `g₀`, then `D.degComponent ℒ 𝒱 g₀ = D`. -/
theorem degComponent_of_hasDegree_eq (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V)
    [DirectSum.Decomposition ℒ] [_root_.HomLieAlgebra.IsGraded H ℒ]
    [DirectSum.Decomposition 𝒱] [M.IsGraded ℒ 𝒱]
    {D : HomLieDerivation M k} {g₀ : G} (hD : D.HasDegree ℒ 𝒱 g₀) :
    D.degComponent ℒ 𝒱 g₀ = D := by
  ext u
  induction u using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | homogeneous x =>
    obtain ⟨x, hx⟩ := x; rename_i h
    rw [degComponent_apply_of_mem ℒ 𝒱 D g₀ hx, DirectSum.decompose_of_mem_same 𝒱 (hD h x hx)]
  | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

/-- If `D` is homogeneous of degree `g₀` and `g ≠ g₀`, then `D.degComponent ℒ 𝒱 g = 0`. -/
theorem degComponent_of_hasDegree_ne (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V)
    [DirectSum.Decomposition ℒ] [_root_.HomLieAlgebra.IsGraded H ℒ]
    [DirectSum.Decomposition 𝒱] [M.IsGraded ℒ 𝒱]
    {D : HomLieDerivation M k} {g₀ g : G} (hD : D.HasDegree ℒ 𝒱 g₀)
    (hne : g ≠ g₀) : D.degComponent ℒ 𝒱 g = 0 := by
  ext u
  induction u using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | homogeneous x =>
    obtain ⟨x, hx⟩ := x; rename_i h
    have hne' : g₀ + h ≠ g + h := fun heq ↦ hne (add_right_cancel heq).symm
    rw [degComponent_apply_of_mem ℒ 𝒱 D g hx,
      DirectSum.decompose_of_mem_ne 𝒱 (hD h x hx) hne', zero_apply]
  | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, zero_apply, add_zero]

/-- For every `u : L`, only finitely many homogeneous components `D.degComponent ℒ 𝒱 g u` are
nonzero. -/
theorem degComponent_support_finite (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V)
    [DirectSum.Decomposition ℒ] [_root_.HomLieAlgebra.IsGraded H ℒ]
    [DirectSum.Decomposition 𝒱] [M.IsGraded ℒ 𝒱]
    (D : HomLieDerivation M k) (u : L) :
    {g : G | D.degComponent ℒ 𝒱 g u ≠ 0}.Finite := by
  induction u using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | homogeneous x =>
    obtain ⟨x, hx⟩ := x; rename_i h; classical
    have hsub : {g : G | D.degComponent ℒ 𝒱 g x ≠ 0} ⊆
        (fun g : G ↦ g + h) ⁻¹' ((DirectSum.decompose 𝒱 (D x)).support : Set G) := by
      intro g hg
      simp only [Set.mem_ofPred_eq, degComponent_apply_of_mem ℒ 𝒱 D g hx] at hg
      simp only [Set.mem_preimage, Finset.mem_coe, DFinsupp.mem_support_iff]
      intro hzero; apply hg; rw [hzero]; rfl
    exact ((DirectSum.decompose 𝒱 (D x)).support.finite_toSet.preimage
      (add_left_injective h).injOn).subset hsub
  | add u₁ u₂ ih₁ ih₂ =>
    have hsub : {g : G | D.degComponent ℒ 𝒱 g (u₁ + u₂) ≠ 0} ⊆
        {g : G | D.degComponent ℒ 𝒱 g u₁ ≠ 0} ∪
          {g : G | D.degComponent ℒ 𝒱 g u₂ ≠ 0} := by
      intro g hg; simp only [Set.mem_ofPred_eq, map_add] at hg
      by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      exact hg (by rw [hnot.1, hnot.2, add_zero])
    exact (ih₁.union ih₂).subset hsub

/-- Every `α^k`-derivation decomposes pointwise as the finite sum of its homogeneous
components. -/
theorem finsum_degComponent_eq (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V)
    [DirectSum.Decomposition ℒ] [_root_.HomLieAlgebra.IsGraded H ℒ]
    [DirectSum.Decomposition 𝒱] [M.IsGraded ℒ 𝒱]
    (D : HomLieDerivation M k) (u : L) :
    ∑ᶠ g : G, D.degComponent ℒ 𝒱 g u = D u := by
  induction u using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | homogeneous x =>
    obtain ⟨x, hx⟩ := x; rename_i h; classical
    have heq : (fun g : G ↦ D.degComponent ℒ 𝒱 g x) =
        fun g : G ↦ (DirectSum.decompose 𝒱 (D x) (Equiv.addRight h g) : V) :=
      funext fun g ↦ degComponent_apply_of_mem ℒ 𝒱 D g hx
    rw [heq, finsum_comp_equiv (Equiv.addRight h)
      (f := fun p : G ↦ (DirectSum.decompose 𝒱 (D x) p : V))]
    have hsupp : Function.support (fun p : G ↦ (DirectSum.decompose 𝒱 (D x) p : V)) ⊆
        ((DirectSum.decompose 𝒱 (D x)).support : Set G) := by
      intro p hp
      simp only [Function.mem_support, Finset.mem_coe, DFinsupp.mem_support_iff] at hp ⊢
      intro hzero; apply hp; rw [hzero]; rfl
    rw [finsum_eq_sum_of_support_subset _ hsupp, DirectSum.sum_support_decompose 𝒱 (D x)]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add]
    rw [finsum_add_distrib (degComponent_support_finite ℒ 𝒱 D u₁)
      (degComponent_support_finite ℒ 𝒱 D u₂), ih₁, ih₂]

end Decomposition

end Graded

end HomLieDerivation
