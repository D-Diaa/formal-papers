module

public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import PaperLib.GroupTheory.Semigroup.InversePremorphism
public import PaperLib.GroupTheory.Semigroup.InverseQuotient
public import PaperLib.Topology.Homeomorph.OpenPartialHomeomorph.Pseudogroup

/-!
# Topological Partial Actions of Inverse Semigroups and Khrypchenko's Quotient

This module develops topological weak partial actions, partial actions, and genuine actions of
inverse semigroups on topological spaces via open partial homeomorphisms, their pointwise and
relational calculus, applicable sets and pointwise germ equivalences, orbits and invariant subsets,
and Khrypchenko's quotient construction along idempotent-pure congruences:

1. **Opposite pseudogroup `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ`**: equips
   `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ` (functional right-to-left composition) with `SupSet` and
   `Pseudogroup` instances and identifies `NaturalLE` with graph inclusion `≤`.
2. **Bundled topological partial actions**: defines `InverseSemigroup.WeakPartialAction`,
   `InverseSemigroup.PartialAction`, and `InverseSemigroup.GenuineAction`, together with
   `IsGenuine` equivalences.
3. **Pointwise, set-image, subspace-homeomorphism, and constructor API**: guarded evaluation
   `WeakPartialAction.act`, open domain/image calculus, set images, subspace homeomorphisms
   `WeakPartialAction.homeomorph`, `ext_act`, constructors from `OpenPartialHomeomorph` families,
   and `GenuineAction.ofContinuousMulAction` on `InverseSemigroup.ofGroup G`.
4. **Applicable sets, pointwise germ equivalence, orbits, and invariant sets**:
   `WeakPartialAction.applicable`, `WeakPartialAction.ApplicableRel`,
   `WeakPartialAction.ApplicableQuot`, collapse to `minGroupCon` for $E$-unitary inverse semigroups,
   `WeakPartialAction.OrbitRel`, and closure of `WeakPartialAction.IsInvariant` under boolean
   operations and topological `closure`.
5. **Khrypchenko's quotient construction**: descends any `WeakPartialAction S X` along an
   idempotent-pure congruence `c : Con S` via compatible joins in
   `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ` (`WeakPartialAction.quotientWeakAction`), proves uniqueness
   (`WeakPartialAction.existsUnique_quotientWeakAction`), upgrades under domain monotonicity
   (`WeakPartialAction.quotientPartialAction`), and constructs the unconditional maximal group
   quotient partial action `WeakPartialAction.maxGroupQuotientAction` for $E$-unitary `S`.
6. **Concrete `[Nontrivial]` witnesses**: constructs the faithful shift `GenuineAction` of
   `Semigroup.BicyclicMonoid` on `ℕ`.

## Main declarations

- `OpenPartialHomeo.instSupSetMulOpposite`, `OpenPartialHomeo.instPseudogroupMulOpposite`,
  `OpenPartialHomeo.naturalLE_mulOpposite_iff_le`.
- `InverseSemigroup.WeakPartialAction`, `InverseSemigroup.PartialAction`,
  `InverseSemigroup.GenuineAction`, `InverseSemigroup.GenuineAction.toPartialAction`,
  `InverseSemigroup.PartialAction.isGenuineEquivGenuineAction`.
- `InverseSemigroup.WeakPartialAction.dom`, `InverseSemigroup.WeakPartialAction.im`,
  `InverseSemigroup.WeakPartialAction.act`, `InverseSemigroup.WeakPartialAction.image`,
  `InverseSemigroup.WeakPartialAction.homeomorph`,
  `InverseSemigroup.WeakPartialAction.ofOpenPartialHomeomorph`,
  `InverseSemigroup.PartialAction.ofOpenPartialHomeomorph`,
  `InverseSemigroup.GenuineAction.ofOpenPartialHomeomorph`,
  `InverseSemigroup.GenuineAction.ofContinuousMulAction`.
- `InverseSemigroup.WeakPartialAction.applicable`,
  `InverseSemigroup.WeakPartialAction.ApplicableRel`,
  `InverseSemigroup.WeakPartialAction.applicableSetoid`,
  `InverseSemigroup.WeakPartialAction.ApplicableQuot`,
  `InverseSemigroup.WeakPartialAction.minGroupCon_iff_applicableRel`,
  `InverseSemigroup.WeakPartialAction.OrbitRel`, `InverseSemigroup.WeakPartialAction.orbitSetoid`,
  `InverseSemigroup.WeakPartialAction.IsInvariant`.
- `InverseSemigroup.WeakPartialAction.quotientWeakAction`,
  `InverseSemigroup.WeakPartialAction.existsUnique_quotientWeakAction`,
  `InverseSemigroup.WeakPartialAction.quotientPartialAction`,
  `InverseSemigroup.WeakPartialAction.maxGroupQuotientAction`.
- `InverseSemigroup.bicyclicGenuineAction`, `InverseSemigroup.bicyclicGenuineAction_injective`.
-/

@[expose] public section

/-! ### 1. Opposite Pseudogroup `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ` and Premorphism Compatibility -/

namespace OpenPartialHomeo

section OppositePseudogroup

open Set InverseSemigroup

variable {X : Type*} [TopologicalSpace X]

/-- In $\mathcal{I}_{\mathrm{open}}(X)$, $e e^*$ is the partial identity on $\mathrm{dom}(e)$. -/
@[simp, grind =] theorem mul_star_self (e : PaperLib.OpenPartialHomeo X) :
    e * star e = PaperLib.OpenPartialHomeo.ofOpen e.isOpenPartialHomeomorphRel.isOpen_dom :=
  PaperLib.OpenPartialHomeo.ext e.isOpenPartialHomeomorphRel.1.self_comp_inv_eq_partialId_dom
/-- In $\mathcal{I}_{\mathrm{open}}(X)$, $e^* e$ is the partial identity on $\mathrm{ran}(e)$. -/
@[simp, grind =] theorem star_mul_self (e : PaperLib.OpenPartialHomeo X) :
    star e * e = PaperLib.OpenPartialHomeo.ofOpen e.isOpenPartialHomeomorphRel.isOpen_cod :=
  PaperLib.OpenPartialHomeo.ext e.isOpenPartialHomeomorphRel.1.inv_comp_self_eq_partialId_cod
/-- On $\mathcal{I}_{\mathrm{open}}(X)$, `NaturalLE` agrees with graph inclusion `≤`. -/
@[grind =] theorem naturalLE_iff_le {e f : PaperLib.OpenPartialHomeo X} :
    NaturalLE e f ↔ e ≤ f :=
  (Pseudogroup.le_iff_eq_mul_star_self e f).symm

/-- Supremum operator on `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ` transferred from
`PaperLib.OpenPartialHomeo X`. -/
noncomputable instance instSupSetMulOpposite : SupSet (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ where
  sSup ℱ := MulOpposite.op (sSup (MulOpposite.unop '' ℱ))
lemma sSup_mulOpposite_def (ℱ : Set (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ) :
    sSup ℱ = MulOpposite.op (sSup (MulOpposite.unop '' ℱ)) := rfl
@[simp, grind =] lemma unop_sSup_mulOpposite (ℱ : Set (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ) :
    (sSup ℱ).unop = sSup (MulOpposite.unop '' ℱ) := rfl

/-- The functional-composition inverse semigroup `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ` forms a
pseudogroup. -/
noncomputable instance instPseudogroupMulOpposite :
    Pseudogroup (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ where
  le_iff_eq_mul_star_self s t := by
    rw [← MulOpposite.unop_le_unop, ← naturalLE_iff_le, naturalLE_unop_iff, naturalLE_iff]
  isLUB_sSup {ℱ} hℱ := by
    have hLUB := Pseudogroup.isLUB_sSup (isCompatibleSet_unop_image_iff.mpr hℱ)
    refine ⟨fun f hf ↦ MulOpposite.unop_le_unop.mp (hLUB.1 ⟨f, hf, rfl⟩), fun _ hg ↦ ?_⟩
    exact MulOpposite.unop_le_unop.mp (hLUB.2 fun _ ⟨f, hf, hEq⟩ ↦
      hEq ▸ MulOpposite.unop_le_unop.mpr (hg hf))
  mul_sSup_of_isCompatibleSet s {ℱ} hℱ := MulOpposite.unop_injective <| by
    have hℱ' := isCompatibleSet_unop_image_iff.mpr hℱ
    rw [MulOpposite.unop_mul, unop_sSup_mulOpposite, unop_sSup_mulOpposite,
      Pseudogroup.sSup_mul_of_isCompatibleSet hℱ' s.unop]
    refine congrArg sSup (Set.ext fun x ↦ ?_)
    simp only [mem_image, exists_exists_and_eq_and, MulOpposite.unop_mul]
  sSup_mul_of_isCompatibleSet {ℱ} hℱ s := MulOpposite.unop_injective <| by
    have hℱ' := isCompatibleSet_unop_image_iff.mpr hℱ
    rw [MulOpposite.unop_mul, unop_sSup_mulOpposite, unop_sSup_mulOpposite,
      Pseudogroup.mul_sSup_of_isCompatibleSet s.unop hℱ']
    refine congrArg sSup (Set.ext fun x ↦ ?_)
    simp only [mem_image, exists_exists_and_eq_and, MulOpposite.unop_mul]

@[simp, grind =] theorem op_mul_star_self (e : PaperLib.OpenPartialHomeo X) :
    MulOpposite.op e * star (MulOpposite.op e) =
      MulOpposite.op (PaperLib.OpenPartialHomeo.ofOpen e.isOpenPartialHomeomorphRel.isOpen_cod)
        := by
  rw [← MulOpposite.op_star, ← MulOpposite.op_mul, star_mul_self]
@[simp, grind =] theorem star_op_mul_self (e : PaperLib.OpenPartialHomeo X) :
    star (MulOpposite.op e) * MulOpposite.op e =
      MulOpposite.op (PaperLib.OpenPartialHomeo.ofOpen e.isOpenPartialHomeomorphRel.isOpen_dom)
        := by
  rw [← MulOpposite.op_star, ← MulOpposite.op_mul, mul_star_self]
/-- On `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ`, `NaturalLE` coincides with `≤`. -/
@[grind =] theorem naturalLE_mulOpposite_iff_le {e f : (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ} :
    NaturalLE e f ↔ e ≤ f :=
  (Pseudogroup.le_iff_eq_mul_star_self e f).symm
/-- On `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ`, `NaturalLE` is inclusion of underlying graphs. -/
theorem naturalLE_mulOpposite_iff_graph_subset {e f : (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ} :
    NaturalLE e f ↔ e.unop.graph ⊆ f.unop.graph :=
  naturalLE_mulOpposite_iff_le
/-- Multiplication in `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ` composes underlying graphs
right-to-left. -/
theorem graph_unop_mul (e f : (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ) :
    (e * f).unop.graph = f.unop.graph.comp e.unop.graph := rfl
/-- Graph of `sSup ℱ` in `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ` for a compatible family `ℱ`. -/
theorem graph_unop_sSup_of_isCompatibleSet {ℱ : Set (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ}
    (hℱ : IsCompatibleSet ℱ) :
    (sSup ℱ).unop.graph = ⋃ e ∈ ℱ, e.unop.graph := by
  rw [unop_sSup_mulOpposite,
    PaperLib.OpenPartialHomeo.graph_sSup_of_isCompatibleSet
      (isCompatibleSet_unop_image_iff.mpr hℱ),
    biUnion_image]

end OppositePseudogroup

end OpenPartialHomeo

namespace InverseSemigroup

section PremorphismAndCompatibilityHelpers

variable {S T : Type*} [InverseSemigroup S] [InverseSemigroup T]

/-- Every premorphism between inverse semigroups preserves compatibility of elements. -/
theorem IsPremorphism.areCompatible {τ : S → T} (hτ : IsPremorphism τ) {s t : S}
    (hst : AreCompatible s t) : AreCompatible (τ s) (τ t) :=
  ⟨isIdempotentElem_of_naturalLE (hτ.map_mem_idempotents hst.1)
      (hτ.map_star s ▸ hτ.mul_le (star s) t),
    isIdempotentElem_of_naturalLE (hτ.map_mem_idempotents hst.2)
      (hτ.map_star t ▸ hτ.mul_le s (star t))⟩
/-- Two elements bounded above by a common element under `NaturalLE` are compatible. -/
theorem areCompatible_of_naturalLE_of_naturalLE {a b u : S}
    (ha : NaturalLE a u) (hb : NaturalLE b u) : AreCompatible a b := by
  obtain ⟨e, he, rfl⟩ := (exists_mul_idempotent_iff a u).mpr ha
  obtain ⟨f, hf, rfl⟩ := (exists_mul_idempotent_iff b u).mpr hb
  refine ⟨?_, ?_⟩
  · have h1 : star (u * e) * (u * f) = e * (star u * u) * f := by
      simp only [star_mul, star_eq_self_of_mem_idempotents he, mul_assoc]
    exact h1 ▸ mul_mem_idempotents (mul_mem_idempotents he (star_mul_self_mem_idempotents u)) hf
  · have h2 : (u * e) * star (u * f) = star (star u) * (e * f) * star u := by
      simp only [star_mul, star_star, star_eq_self_of_mem_idempotents hf, mul_assoc]
    exact h2 ▸ conj_mem_idempotents (star u) (mul_mem_idempotents he hf)
/-- For compatible elements `s, t`, the meet $s (t^* t)$ lies below $s$ under `NaturalLE`. -/
theorem AreCompatible.mul_star_mul_self_naturalLE_left {s t : S} (_ : AreCompatible s t) :
    NaturalLE (s * (star t * t)) s :=
  (exists_mul_idempotent_iff _ s).mp ⟨star t * t, star_mul_self_mem_idempotents t, rfl⟩
/-- For compatible elements `s, t`, the meet $s (t^* t)$ lies below $t$ under `NaturalLE`. -/
theorem AreCompatible.mul_star_mul_self_naturalLE_right {s t : S} (h : AreCompatible s t) :
    NaturalLE (s * (star t * t)) t := by
  have hst : s * star t = t * star s := by
    simpa only [star_mul, star_star] using (star_eq_self_of_mem_idempotents h.2).symm
  exact (exists_mul_idempotent_iff _ t).mp
    ⟨star s * t, h.1, by rw [← mul_assoc, hst, mul_assoc]⟩
/-- Canonical `InverseSemigroup` instance on `MaxGroupQuotient S`. -/
instance instInverseSemigroupMaxGroupQuotient : InverseSemigroup (MaxGroupQuotient S) :=
  inferInstanceAs (InverseSemigroup (minGroupCon S).Quotient)
/-- On `MaxGroupQuotient S` for a nonempty inverse semigroup `S`, `NaturalLE` is equality. -/
@[grind =] theorem MaxGroupQuotient.naturalLE_iff_eq [Nonempty S]
    {a b : MaxGroupQuotient S} : NaturalLE a b ↔ a = b := by
  rw [naturalLE_iff]
  change a = b * a⁻¹ * a ↔ a = b
  rw [mul_assoc, inv_mul_cancel, mul_one]

end PremorphismAndCompatibilityHelpers

/-! ### 2. Bundled Topological Partial Actions -/

/-- A *weak topological partial action* of an inverse semigroup $S$ on a topological space $X$ is
a premorphism $\theta \colon S \to \mathcal{I}_{\mathrm{open}}(X)^{\mathrm{op}}$ satisfying
non-degeneracy $\bigcup_{e \in E(S)} \mathrm{im}(\theta_e) = X$. -/
@[ext] structure WeakPartialAction (S X : Type*) [InverseSemigroup S] [TopologicalSpace X] where
  /-- Underlying map into the opposite pseudogroup of open partial homeomorphisms. -/
  toMap : S → (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ
  /-- Premorphism axiom: $\theta_{s^*} = \theta_s^{-1}$ and
  $\theta_s \circ \theta_t \subseteq \theta_{s t}$. -/
  isPremorphism' : IsPremorphism toMap
  /-- Non-degeneracy axiom: $X = \bigcup_{e \in E(S)} \mathrm{im}(\theta_e)$. -/
  iUnion_im_idempotents' : (⋃ e ∈ idempotents S, ((toMap e).unop).graph.cod) = Set.univ

/-- A *topological partial action* of an inverse semigroup $S$ on a topological space $X$ is a
weak partial action that is monotone with respect to `NaturalLE` (`IsStrongPremorphism`). -/
@[ext] structure PartialAction (S X : Type*) [InverseSemigroup S] [TopologicalSpace X]
    extends WeakPartialAction S X where
  /-- Monotonicity axiom: $s \le t \implies \theta_s \subseteq \theta_t$. -/
  mono' : ∀ ⦃s t : S⦄, NaturalLE s t → NaturalLE (toMap s) (toMap t)

/-- A *genuine topological action* of an inverse semigroup $S$ on a topological space $X$ is a
non-degenerate semigroup homomorphism $S \to_{\mathrm{n}*}
\mathcal{I}_{\mathrm{open}}(X)^{\mathrm{op}}$. -/
@[ext] structure GenuineAction (S X : Type*) [InverseSemigroup S] [TopologicalSpace X] where
  /-- Underlying semigroup homomorphism into `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ`. -/
  toMulHom : S →ₙ* (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ
  /-- Non-degeneracy axiom: $X = \bigcup_{e \in E(S)} \mathrm{im}(\theta_e)$. -/
  iUnion_im_idempotents' : (⋃ e ∈ idempotents S, ((toMulHom e).unop).graph.cod) = Set.univ

section HierarchyAndIsGenuine

variable {S X : Type*} [InverseSemigroup S] [TopologicalSpace X]

/-- The underlying map of a `WeakPartialAction` is a premorphism. -/
theorem WeakPartialAction.isPremorphism (θ : WeakPartialAction S X) : IsPremorphism θ.toMap :=
  θ.isPremorphism'
/-- A weak partial action is *genuine* if $\theta_{s t} = \theta_s \circ \theta_t$ for all
$s, t \in S$. -/
def WeakPartialAction.IsGenuine (θ : WeakPartialAction S X) : Prop :=
  ∀ s t : S, θ.toMap (s * t) = θ.toMap s * θ.toMap t
lemma WeakPartialAction.isGenuine_def (θ : WeakPartialAction S X) :
    θ.IsGenuine = ∀ s t : S, θ.toMap (s * t) = θ.toMap s * θ.toMap t := rfl
@[simp, grind =] theorem WeakPartialAction.isGenuine_iff {θ : WeakPartialAction S X} :
    θ.IsGenuine ↔ ∀ s t : S, θ.toMap (s * t) = θ.toMap s * θ.toMap t := Iff.rfl

/-- Forgetting monotonicity from `PartialAction S X` to `WeakPartialAction S X` is injective. -/
theorem PartialAction.toWeakPartialAction_injective :
    Function.Injective (PartialAction.toWeakPartialAction :
      PartialAction S X → WeakPartialAction S X) :=
  fun _ _ h ↦ PartialAction.ext (congrArg WeakPartialAction.toMap h)
/-- Monotonicity of a `PartialAction` with respect to `NaturalLE`. -/
theorem PartialAction.mono (θ : PartialAction S X) {s t : S} (hst : NaturalLE s t) :
    NaturalLE (θ.toMap s) (θ.toMap t) := θ.mono' hst
/-- The underlying map of a `PartialAction` is a strong premorphism. -/
theorem PartialAction.isStrongPremorphism (θ : PartialAction S X) :
    IsStrongPremorphism θ.toMap := ⟨θ.isPremorphism', fun _ _ h ↦ θ.mono' h⟩
/-- A partial action is *genuine* if $\theta_{s t} = \theta_s \circ \theta_t$ for all
$s, t \in S$. -/
def PartialAction.IsGenuine (θ : PartialAction S X) : Prop :=
  ∀ s t : S, θ.toMap (s * t) = θ.toMap s * θ.toMap t
lemma PartialAction.isGenuine_def (θ : PartialAction S X) :
    θ.IsGenuine = ∀ s t : S, θ.toMap (s * t) = θ.toMap s * θ.toMap t := rfl
@[simp, grind =] theorem PartialAction.isGenuine_iff {θ : PartialAction S X} :
    θ.IsGenuine ↔ ∀ s t : S, θ.toMap (s * t) = θ.toMap s * θ.toMap t := Iff.rfl
theorem PartialAction.isGenuine_iff_toWeakPartialAction {θ : PartialAction S X} :
    θ.IsGenuine ↔ θ.toWeakPartialAction.IsGenuine := Iff.rfl

/-- Canonical projection of a `GenuineAction` to a `PartialAction`. -/
def GenuineAction.toPartialAction (θ : GenuineAction S X) : PartialAction S X where
  toMap := θ.toMulHom
  isPremorphism' := IsPremorphism.of_mulHom θ.toMulHom
  iUnion_im_idempotents' := θ.iUnion_im_idempotents'
  mono' _ _ h := (IsStrongPremorphism.of_mulHom θ.toMulHom).mono h
/-- Canonical projection of a `GenuineAction` to a `WeakPartialAction`. -/
def GenuineAction.toWeakPartialAction (θ : GenuineAction S X) : WeakPartialAction S X :=
  θ.toPartialAction.toWeakPartialAction
@[simp, grind =] lemma GenuineAction.toPartialAction_toMap (θ : GenuineAction S X) :
    θ.toPartialAction.toMap = θ.toMulHom := rfl
/-- The projection `GenuineAction.toPartialAction` is injective. -/
theorem GenuineAction.toPartialAction_injective :
    Function.Injective (GenuineAction.toPartialAction : GenuineAction S X → PartialAction S X) :=
  fun _ _ h ↦ GenuineAction.ext
    (MulHom.ext (congrFun (congrArg (fun φ : PartialAction S X ↦ φ.toMap) h)))
/-- The projection `GenuineAction.toWeakPartialAction` is injective. -/
theorem GenuineAction.toWeakPartialAction_injective :
    Function.Injective
      (GenuineAction.toWeakPartialAction : GenuineAction S X → WeakPartialAction S X) :=
  PartialAction.toWeakPartialAction_injective.comp GenuineAction.toPartialAction_injective
/-- Every `GenuineAction` projects to a `PartialAction` satisfying `PartialAction.IsGenuine`. -/
theorem GenuineAction.isGenuine_toPartialAction (θ : GenuineAction S X) :
    θ.toPartialAction.IsGenuine := θ.toMulHom.map_mul

/-- Canonical equivalence `{θ : PartialAction S X // θ.IsGenuine} ≃ GenuineAction S X`. -/
def PartialAction.isGenuineEquivGenuineAction :
    {θ : PartialAction S X // θ.IsGenuine} ≃ GenuineAction S X where
  toFun θ := ⟨⟨θ.1.toMap, θ.2⟩, θ.1.iUnion_im_idempotents'⟩
  invFun θ := ⟨θ.toPartialAction, θ.isGenuine_toPartialAction⟩
  left_inv _ := Subtype.ext (PartialAction.ext rfl)
  right_inv _ := GenuineAction.ext rfl
@[simp, grind =] lemma PartialAction.isGenuineEquivGenuineAction_apply_toMulHom
    (θ : {θ : PartialAction S X // θ.IsGenuine}) :
    (PartialAction.isGenuineEquivGenuineAction θ).toMulHom = ⟨θ.1.toMap, θ.2⟩ := rfl
@[simp, grind =] lemma PartialAction.isGenuineEquivGenuineAction_symm_apply
    (θ : GenuineAction S X) :
    (PartialAction.isGenuineEquivGenuineAction.symm θ).1 = θ.toPartialAction := rfl

/-- Canonical equivalence `{θ : WeakPartialAction S X // θ.IsGenuine} ≃ GenuineAction S X`. -/
def WeakPartialAction.isGenuineEquivGenuineAction :
    {θ : WeakPartialAction S X // θ.IsGenuine} ≃ GenuineAction S X where
  toFun θ := ⟨⟨θ.1.toMap, θ.2⟩, θ.1.iUnion_im_idempotents'⟩
  invFun θ := ⟨θ.toWeakPartialAction, θ.toMulHom.map_mul⟩
  left_inv _ := Subtype.ext (WeakPartialAction.ext rfl)
  right_inv _ := GenuineAction.ext rfl
@[simp, grind =] lemma WeakPartialAction.isGenuineEquivGenuineAction_apply_toMulHom
    (θ : {θ : WeakPartialAction S X // θ.IsGenuine}) :
    (WeakPartialAction.isGenuineEquivGenuineAction θ).toMulHom = ⟨θ.1.toMap, θ.2⟩ := rfl
@[simp, grind =] lemma WeakPartialAction.isGenuineEquivGenuineAction_symm_apply
    (θ : GenuineAction S X) :
    (WeakPartialAction.isGenuineEquivGenuineAction.symm θ).1 = θ.toWeakPartialAction := rfl

end HierarchyAndIsGenuine

/-! ### 3. Pointwise, Set-Image, Subspace-Homeomorphism, and Constructor API -/

namespace WeakPartialAction

section PointwiseAndRelationalAPI

open Set

variable {S X : Type*} [InverseSemigroup S] [TopologicalSpace X] (θ : WeakPartialAction S X)

/-- Underlying open partial homeomorphism $\theta_s \in \mathcal{I}_{\mathrm{open}}(X)$ of $s$. -/
def oph (s : S) : PaperLib.OpenPartialHomeo X := (θ.toMap s).unop
lemma oph_def (s : S) : θ.oph s = (θ.toMap s).unop := rfl
@[simp, grind =] theorem oph_star (s : S) : θ.oph (star s) = star (θ.oph s) := by
  rw [oph_def, θ.isPremorphism.map_star, MulOpposite.unop_star, ← oph_def]
/-- Submultiplicativity in `PaperLib.OpenPartialHomeo X`: `θ.oph t * θ.oph s ≤ θ.oph (s * t)`. -/
theorem oph_mul_le (s t : S) : θ.oph t * θ.oph s ≤ θ.oph (s * t) :=
  MulOpposite.unop_le_unop.mpr
    (OpenPartialHomeo.naturalLE_mulOpposite_iff_le.mp (θ.isPremorphism.mul_le s t))

/-- Underlying relational graph $\Gamma(\theta_s) \subseteq X \times X$ of $s$. -/
def rel (s : S) : SetRel X X := (θ.oph s).graph
lemma rel_def (s : S) : θ.rel s = (θ.oph s).graph := rfl
@[simp, grind =] theorem rel_star (s : S) : θ.rel (star s) = (θ.rel s).inv := by
  rw [rel_def, oph_star, PaperLib.OpenPartialHomeo.graph_star, ← rel_def]
/-- Graph inclusion `(θ.rel t).comp (θ.rel s) ⊆ θ.rel (s * t)`. -/
theorem rel_comp_subset (s t : S) : (θ.rel t).comp (θ.rel s) ⊆ θ.rel (s * t) :=
  PaperLib.OpenPartialHomeo.le_iff_graph_subset.mp (θ.oph_mul_le s t)
/-- For every $s \in S$, `θ.rel s` is an open partial homeomorphism relation. -/
theorem isOpenPartialHomeomorphRel (s : S) :
    PaperLib.SetRel.IsOpenPartialHomeomorphRel (θ.rel s) :=
  (θ.oph s).isOpenPartialHomeomorphRel
/-- For every $s \in S$, `θ.rel s` is a partial bijection. -/
theorem isPartialBijection_rel (s : S) : PaperLib.SetRel.IsPartialBijection (θ.rel s) :=
  (θ.isOpenPartialHomeomorphRel s).1

/-- Open domain $\mathrm{dom}(\theta_s) = X_{s^*}$ of $\theta_s$. -/
def dom (s : S) : Set X := (θ.rel s).dom
lemma dom_def (s : S) : θ.dom s = (θ.rel s).dom := rfl
/-- Open image $\mathrm{im}(\theta_s) = X_s$ of $\theta_s$. -/
def im (s : S) : Set X := (θ.rel s).cod
lemma im_def (s : S) : θ.im s = (θ.rel s).cod := rfl
/-- The domain `θ.dom s` is open in `X`. -/
theorem isOpen_dom (s : S) : IsOpen (θ.dom s) := (θ.isOpenPartialHomeomorphRel s).isOpen_dom
/-- The image `θ.im s` is open in `X`. -/
theorem isOpen_im (s : S) : IsOpen (θ.im s) := (θ.isOpenPartialHomeomorphRel s).isOpen_cod
@[simp, grind =] theorem dom_star (s : S) : θ.dom (star s) = θ.im s := by
  rw [dom_def, rel_star, im_def]; rfl
@[simp, grind =] theorem im_star (s : S) : θ.im (star s) = θ.dom s := by
  rw [im_def, rel_star, dom_def]; rfl
/-- For every $s \in S$, $\mathrm{dom}(\theta_s) = \mathrm{im}(\theta_{s^*})$. -/
theorem dom_eq_im_star (s : S) : θ.dom s = θ.im (star s) := (θ.im_star s).symm
/-- For every $s \in S$, $\mathrm{im}(\theta_s) = \mathrm{dom}(\theta_{s^*})$. -/
theorem im_eq_dom_star (s : S) : θ.im s = θ.dom (star s) := (θ.dom_star s).symm
/-- For an idempotent $e \in E(S)$, $\mathrm{dom}(\theta_e) = \mathrm{im}(\theta_e)$. -/
theorem dom_eq_im_of_mem_idempotents {e : S} (he : e ∈ idempotents S) : θ.dom e = θ.im e := by
  rw [θ.dom_eq_im_star, star_eq_self_of_mem_idempotents he]
/-- The open images of idempotents cover $X$. -/
theorem iUnion_im_idempotents : (⋃ e ∈ idempotents S, θ.im e) = Set.univ :=
  θ.iUnion_im_idempotents'
/-- Non-degeneracy in terms of domains: $\bigcup_{e \in E(S)} \mathrm{dom}(\theta_e) = X$. -/
theorem iUnion_dom_idempotents : (⋃ e ∈ idempotents S, θ.dom e) = Set.univ := by
  rw [← θ.iUnion_im_idempotents]
  exact iUnion₂_congr fun _ he ↦ θ.dom_eq_im_of_mem_idempotents he
/-- Every point $\sigma \in X$ belongs to $\mathrm{dom}(\theta_e)$ for some $e \in E(S)$. -/
theorem exists_idempotent_mem_dom (σ : X) : ∃ e ∈ idempotents S, σ ∈ θ.dom e := by
  rcases mem_iUnion₂.mp (θ.iUnion_dom_idempotents.symm ▸ mem_univ σ) with ⟨e, he, hσ⟩
  exact ⟨e, he, hσ⟩

/-- Guarded pointwise evaluation $\theta_s(\sigma)$ for $s \in S$ and
$\sigma \in \mathrm{dom}(\theta_s)$. -/
noncomputable def act (s : S) (σ : X) (_ : σ ∈ θ.dom s) : X :=
  (θ.oph s).toOpenPartialHomeomorph σ
lemma act_def (s : S) (σ : X) (hσ : σ ∈ θ.dom s) :
    θ.act s σ hσ = (θ.oph s).toOpenPartialHomeomorph σ := rfl
/-- Pointwise evaluation maps $\mathrm{dom}(\theta_s)$ into $\mathrm{im}(\theta_s)$. -/
theorem act_mem_im (s : S) {σ : X} (hσ : σ ∈ θ.dom s) : θ.act s σ hσ ∈ θ.im s := by
  have hσ' : σ ∈ (θ.oph s).toOpenPartialHomeomorph.source := by
    rwa [PaperLib.OpenPartialHomeo.toOpenPartialHomeomorph_source]
  simpa only [act_def, im_def, rel_def, ← PaperLib.OpenPartialHomeo.toOpenPartialHomeomorph_target]
    using (θ.oph s).toOpenPartialHomeomorph.map_source hσ'
/-- Pointwise evaluation maps $\mathrm{dom}(\theta_s)$ into $\mathrm{dom}(\theta_{s^*})$. -/
theorem act_mem_dom_star (s : S) {σ : X} (hσ : σ ∈ θ.dom s) : θ.act s σ hσ ∈ θ.dom (star s) := by
  rw [θ.dom_star]; exact θ.act_mem_im s hσ
/-- Relational graph characterization of `WeakPartialAction.act`. -/
theorem mem_rel_iff {s : S} {σ τ : X} :
    (σ, τ) ∈ θ.rel s ↔ ∃ hσ : σ ∈ θ.dom s, θ.act s σ hσ = τ := by
  conv_lhs => rw [rel_def, ← (θ.oph s).graph_toOpenPartialHomeomorph]
  rw [PaperLib.OpenPartialHomeomorph.mem_graph_iff,
    PaperLib.OpenPartialHomeo.toOpenPartialHomeomorph_source]
  exact ⟨fun ⟨hσ, h⟩ ↦ ⟨hσ, h⟩, fun ⟨hσ, h⟩ ↦ ⟨hσ, h⟩⟩
/-- For $\sigma \in \mathrm{dom}(\theta_s)$,
$(\sigma, \theta_s(\sigma)) \in \theta.\mathrm{rel}\,s$. -/
theorem act_mem_rel (s : S) {σ : X} (hσ : σ ∈ θ.dom s) : (σ, θ.act s σ hσ) ∈ θ.rel s :=
  θ.mem_rel_iff.mpr ⟨hσ, rfl⟩
/-- Equality characterization `θ.act s σ hσ = τ` via membership in `θ.rel s`. -/
theorem act_eq_iff_mem_rel {s : S} {σ τ : X} (hσ : σ ∈ θ.dom s) :
    θ.act s σ hσ = τ ↔ (σ, τ) ∈ θ.rel s :=
  ⟨fun h ↦ h ▸ θ.act_mem_rel s hσ, fun h ↦ let ⟨_, h'⟩ := θ.mem_rel_iff.mp h; h'⟩

/-- Inversion law $\theta_{s^*}(\theta_s(\sigma)) = \sigma$ for all
$\sigma \in \mathrm{dom}(\theta_s)$. -/
@[simp, grind =] theorem act_star_act (s : S) {σ : X} (hσ : σ ∈ θ.dom s) :
    θ.act (star s) (θ.act s σ hσ) (θ.act_mem_dom_star s hσ) = σ :=
  (θ.act_eq_iff_mem_rel (θ.act_mem_dom_star s hσ)).mpr <| by
    rw [rel_star, SetRel.mem_inv]; exact θ.act_mem_rel s hσ
/-- Pointwise action `θ.act s` is injective on `θ.dom s`. -/
theorem act_injective {s : S} {σ₁ σ₂ : X} (h₁ : σ₁ ∈ θ.dom s) (h₂ : σ₂ ∈ θ.dom s)
    (h : θ.act s σ₁ h₁ = θ.act s σ₂ h₂) : σ₁ = σ₂ :=
  (θ.isPartialBijection_rel s).2 (θ.act_mem_rel s h₁) (h ▸ θ.act_mem_rel s h₂)
/-- Domain inclusion for functional composition:
$\{\sigma \in \mathrm{dom}(\theta_t) \mid \theta_t(\sigma) \in \mathrm{dom}(\theta_s)\} \subseteq
\mathrm{dom}(\theta_{s t})$. -/
theorem dom_comp_subset (s t : S) :
    {σ : X | ∃ hσ : σ ∈ θ.dom t, θ.act t σ hσ ∈ θ.dom s} ⊆ θ.dom (s * t) :=
  fun σ ⟨hσ, htσ⟩ ↦ ⟨θ.act s (θ.act t σ hσ) htσ,
    θ.rel_comp_subset s t ⟨θ.act t σ hσ, θ.act_mem_rel t hσ, θ.act_mem_rel s htσ⟩⟩
/-- Composition law $\theta_{s t}(\sigma) = \theta_s(\theta_t(\sigma))$ whenever
$\sigma \in \mathrm{dom}(\theta_t)$ and $\theta_t(\sigma) \in \mathrm{dom}(\theta_s)$. -/
theorem act_mul (s t : S) {σ : X} (hσ : σ ∈ θ.dom t) (htσ : θ.act t σ hσ ∈ θ.dom s) :
    θ.act (s * t) σ (θ.dom_comp_subset s t ⟨hσ, htσ⟩) = θ.act s (θ.act t σ hσ) htσ :=
  (θ.act_eq_iff_mem_rel (θ.dom_comp_subset s t ⟨hσ, htσ⟩)).mpr
    (θ.rel_comp_subset s t ⟨θ.act t σ hσ, θ.act_mem_rel t hσ, θ.act_mem_rel s htσ⟩)
/-- For a genuine action, $\mathrm{dom}(\theta_{s t})$ equals the composite domain. -/
theorem IsGenuine.dom_mul {θ : WeakPartialAction S X} (hθ : θ.IsGenuine) (s t : S) :
    θ.dom (s * t) = {σ : X | ∃ hσ : σ ∈ θ.dom t, θ.act t σ hσ ∈ θ.dom s} := by
  refine Subset.antisymm (fun σ ⟨υ, hσυ⟩ ↦ ?_) (θ.dom_comp_subset s t)
  have hrel : θ.rel (s * t) = (θ.rel t).comp (θ.rel s) :=
    congrArg (PaperLib.OpenPartialHomeo.graph ∘ MulOpposite.unop) (hθ s t)
  rcases hrel ▸ hσυ with ⟨τ, hστ, hτυ⟩
  rcases θ.mem_rel_iff.mp hστ with ⟨hσ, rfl⟩
  exact ⟨hσ, υ, hτυ⟩

/-- Every idempotent $e \in E(S)$ acts as `PaperLib.OpenPartialHomeo.ofOpen (θ.isOpen_dom e)`. -/
theorem oph_idempotent {e : S} (he : e ∈ idempotents S) :
    θ.oph e = PaperLib.OpenPartialHomeo.ofOpen (θ.isOpen_dom e) :=
  PaperLib.OpenPartialHomeo.ext ((θ.isPartialBijection_rel e).eq_partialId_dom_of_comp_self
    (congrArg PaperLib.OpenPartialHomeo.graph
      (mem_idempotents_unop_iff.mpr (θ.isPremorphism.map_mem_idempotents he))))
/-- For every idempotent $e \in E(S)$, `θ.rel e` is the partial identity on `θ.dom e`. -/
theorem rel_of_mem_idempotents {e : S} (he : e ∈ idempotents S) :
    θ.rel e = PaperLib.SetRel.partialId (θ.dom e) :=
  congrArg PaperLib.OpenPartialHomeo.graph (θ.oph_idempotent he)
/-- Every idempotent $e \in E(S)$ fixes every point in its domain. -/
@[simp, grind =] theorem act_of_mem_idempotents {e : S} (he : e ∈ idempotents S) {σ : X}
    (hσ : σ ∈ θ.dom e) : θ.act e σ hσ = σ :=
  (θ.act_eq_iff_mem_rel hσ).mpr ((θ.rel_of_mem_idempotents he).symm ▸ ⟨hσ, rfl⟩)

/-- Compatible elements of $S$ agree pointwise on the intersection of their domains. -/
theorem act_eq_of_areCompatible {r s : S} (hrs : AreCompatible r s) {σ : X}
    (hr : σ ∈ θ.dom r) (hs : σ ∈ θ.dom s) : θ.act r σ hr = θ.act s σ hs :=
  (PaperLib.OpenPartialHomeo.areCompatible_iff_isPartialBijection_union.mp
    (areCompatible_op_iff.mp (θ.isPremorphism.areCompatible hrs))).1
      (Or.inl (θ.act_mem_rel r hr)) (Or.inr (θ.act_mem_rel s hs))
/-- Elements comparable under `NaturalLE` agree pointwise on the intersection of their domains,
even for a weak partial action. -/
theorem act_eq_of_naturalLE {r s : S} (hrs : NaturalLE r s) {σ : X}
    (hr : σ ∈ θ.dom r) (hs : σ ∈ θ.dom s) : θ.act r σ hr = θ.act s σ hs :=
  θ.act_eq_of_areCompatible (areCompatible_of_naturalLE hrs) hr hs
/-- For comparable elements `NaturalLE r s`, `NaturalLE (θ.toMap r) (θ.toMap s)` holds iff
`θ.dom r ⊆ θ.dom s`. -/
theorem naturalLE_toMap_iff_dom_subset {r s : S} (hrs : NaturalLE r s) :
    NaturalLE (θ.toMap r) (θ.toMap s) ↔ θ.dom r ⊆ θ.dom s := by
  rw [OpenPartialHomeo.naturalLE_mulOpposite_iff_graph_subset]
  change θ.rel r ⊆ θ.rel s ↔ θ.dom r ⊆ θ.dom s
  refine ⟨fun h σ ⟨τ, hστ⟩ ↦ ⟨τ, h hστ⟩, fun h ⟨σ, τ⟩ hστ ↦ ?_⟩
  rcases θ.mem_rel_iff.mp hστ with ⟨hr, rfl⟩
  exact θ.mem_rel_iff.mpr ⟨h hr, (θ.act_eq_of_naturalLE hrs hr (h hr)).symm⟩

end PointwiseAndRelationalAPI

section SetImageAndHomeomorph

open Set

variable {S X : Type*} [InverseSemigroup S] [TopologicalSpace X] (θ : WeakPartialAction S X)

/-- Partial set image $\theta_s(M)$ of a subset $M \subseteq X$. -/
def image (s : S) (M : Set X) : Set X := (θ.rel s).image M
lemma image_def (s : S) (M : Set X) : θ.image s M = (θ.rel s).image M := rfl
@[simp, grind =] theorem mem_image_iff {s : S} {M : Set X} {τ : X} :
    τ ∈ θ.image s M ↔ ∃ σ ∈ M, ∃ hσ : σ ∈ θ.dom s, θ.act s σ hσ = τ := by
  simp only [image_def, SetRel.mem_image, θ.mem_rel_iff]
@[simp, grind =] theorem image_univ (s : S) : θ.image s Set.univ = θ.im s :=
  (θ.rel s).image_univ_right
@[simp, grind =] theorem image_empty (s : S) : θ.image s ∅ = ∅ := (θ.rel s).image_empty_right
theorem image_subset_im (s : S) (M : Set X) : θ.image s M ⊆ θ.im s := fun _ hτ ↦ by
  rcases θ.mem_image_iff.mp hτ with ⟨_, _, hσ, rfl⟩; exact θ.act_mem_im s hσ
/-- The partial image of an open subset of $X$ is open. -/
theorem isOpen_image (s : S) {U : Set X} (hU : IsOpen U) : IsOpen (θ.image s U) :=
  (θ.isOpenPartialHomeomorphRel s).2.2 hU
/-- Inclusion $\theta_t(\mathrm{im}(\theta_s)) \subseteq \mathrm{im}(\theta_{t s})$. -/
theorem image_im_subset_im_mul (s t : S) : θ.image t (θ.im s) ⊆ θ.im (t * s) := fun _ hτ ↦ by
  rcases θ.mem_image_iff.mp hτ with ⟨υ, ⟨σ, hσυ⟩, hυ, rfl⟩
  rcases θ.mem_rel_iff.mp hσυ with ⟨hσ, rfl⟩
  exact ⟨σ, θ.act_mul t s hσ hυ ▸ θ.act_mem_rel (t * s) (θ.dom_comp_subset t s ⟨hσ, hυ⟩)⟩
/-- Inclusion $\mathrm{im}(\theta_t) \cap \theta_t(\mathrm{im}(\theta_s)) \subseteq
\mathrm{im}(\theta_{t s})$. -/
theorem im_inter_image_subset (s t : S) : θ.im t ∩ θ.image t (θ.im s) ⊆ θ.im (t * s) :=
  inter_subset_right.trans (θ.image_im_subset_im_mul s t)
/-- Domain inclusion $\mathrm{dom}(\theta_t) \subseteq \mathrm{dom}(\theta_{t^* t})$. -/
theorem dom_subset_dom_star_mul (t : S) : θ.dom t ⊆ θ.dom (star t * t) :=
  fun _ hσ ↦ θ.dom_comp_subset (star t) t ⟨hσ, θ.act_mem_dom_star t hσ⟩
/-- Image inclusion $\mathrm{im}(\theta_t) \subseteq \mathrm{im}(\theta_{t t^*})$. -/
theorem im_subset_im_mul_star (t : S) : θ.im t ⊆ θ.im (t * star t) := by
  rw [← θ.dom_star t, ← θ.dom_eq_im_of_mem_idempotents (mul_star_self_mem_idempotents t)]
  simpa only [star_star] using θ.dom_subset_dom_star_mul (star t)

lemma mem_dom_star_of_mem_im {s : S} {τ : X} (hτ : τ ∈ θ.im s) : τ ∈ θ.dom (star s) := by
  rwa [θ.dom_star]
lemma act_star_mem_dom {s : S} {τ : X} (hτ : τ ∈ θ.im s) :
    θ.act (star s) τ (θ.mem_dom_star_of_mem_im hτ) ∈ θ.dom s := by
  rw [← θ.im_star]; exact θ.act_mem_im (star s) (θ.mem_dom_star_of_mem_im hτ)

/-- Bundled subspace homeomorphism $\mathrm{dom}(\theta_s) \simeq_{\mathrm{t}}
\mathrm{im}(\theta_s)$ induced by $\theta_s$, with inverse given by $\theta_{s^*}$. -/
noncomputable def homeomorph (s : S) : θ.dom s ≃ₜ θ.im s where
  toFun x := ⟨θ.act s x.1 x.2, θ.act_mem_im s x.2⟩
  invFun y := ⟨θ.act (star s) y.1 (θ.mem_dom_star_of_mem_im y.2), θ.act_star_mem_dom y.2⟩
  left_inv x := Subtype.ext (θ.act_star_act s x.2)
  right_inv y := Subtype.ext <| by
    simpa only [star_star] using θ.act_star_act (star s) (θ.mem_dom_star_of_mem_im y.2)
  continuous_toFun := by
    have hcont : Continuous (fun x : (θ.oph s).toOpenPartialHomeomorph.source ↦
        (⟨(θ.oph s).toOpenPartialHomeomorph x.1, by
          have hx := (θ.oph s).toOpenPartialHomeomorph.map_source x.2
          rwa [PaperLib.OpenPartialHomeo.toOpenPartialHomeomorph_target] at hx⟩ : θ.im s)) :=
      (continuousOn_iff_continuous_domRestrict.mp
        (θ.oph s).toOpenPartialHomeomorph.continuousOn).subtype_mk _
    have hdom_eq : θ.dom s = (θ.oph s).toOpenPartialHomeomorph.source :=
      (PaperLib.OpenPartialHomeo.toOpenPartialHomeomorph_source (θ.oph s)).symm
    exact hcont.comp (Homeomorph.setCongr hdom_eq).continuous
  continuous_invFun := by
    have hcont : Continuous (fun z : (θ.oph (star s)).toOpenPartialHomeomorph.source ↦
        (⟨(θ.oph (star s)).toOpenPartialHomeomorph z.1, by
          have hz := (θ.oph (star s)).toOpenPartialHomeomorph.map_source z.2
          rwa [PaperLib.OpenPartialHomeo.toOpenPartialHomeomorph_target, ← rel_def, ← im_def,
            im_star] at hz⟩ : θ.dom s)) :=
      (continuousOn_iff_continuous_domRestrict.mp
        (θ.oph (star s)).toOpenPartialHomeomorph.continuousOn).subtype_mk _
    have him_eq : θ.im s = (θ.oph (star s)).toOpenPartialHomeomorph.source := by
      rw [PaperLib.OpenPartialHomeo.toOpenPartialHomeomorph_source, ← rel_def, ← dom_def,
        dom_star]
    exact hcont.comp (Homeomorph.setCongr him_eq).continuous
@[simp, grind =] lemma homeomorph_apply (s : S) (x : θ.dom s) :
    θ.homeomorph s x = ⟨θ.act s x.1 x.2, θ.act_mem_im s x.2⟩ := rfl
lemma coe_homeomorph_apply (s : S) (x : θ.dom s) :
    (θ.homeomorph s x : X) = θ.act s x.1 x.2 := rfl
@[simp, grind =] lemma homeomorph_symm_apply (s : S) (y : θ.im s) :
    (θ.homeomorph s).symm y =
      ⟨θ.act (star s) y.1 (θ.mem_dom_star_of_mem_im y.2), θ.act_star_mem_dom y.2⟩ := rfl
lemma coe_homeomorph_symm_apply (s : S) (y : θ.im s) :
    ((θ.homeomorph s).symm y : X) = θ.act (star s) y.1 (θ.mem_dom_star_of_mem_im y.2) := rfl

end SetImageAndHomeomorph

end WeakPartialAction

section PartialAndGenuineForwarding

variable {S X : Type*} [InverseSemigroup S] [TopologicalSpace X]

/-- Monotonicity of relational graphs for a `PartialAction`. -/
theorem PartialAction.rel_mono (θ : PartialAction S X) {r s : S} (hrs : NaturalLE r s) :
    θ.rel r ⊆ θ.rel s :=
  OpenPartialHomeo.naturalLE_mulOpposite_iff_graph_subset.mp (θ.mono hrs)
/-- Monotonicity of domains for a `PartialAction`. -/
theorem PartialAction.dom_mono (θ : PartialAction S X) {r s : S} (hrs : NaturalLE r s) :
    θ.dom r ⊆ θ.dom s := fun _ ⟨τ, hστ⟩ ↦ ⟨τ, θ.rel_mono hrs hστ⟩
/-- Monotonicity of images for a `PartialAction`. -/
theorem PartialAction.im_mono (θ : PartialAction S X) {r s : S} (hrs : NaturalLE r s) :
    θ.im r ⊆ θ.im s := fun _ ⟨σ, hστ⟩ ↦ ⟨σ, θ.rel_mono hrs hστ⟩
/-- Exact composite-domain equality for a `GenuineAction`. -/
theorem GenuineAction.dom_mul (θ : GenuineAction S X) (s t : S) :
    θ.toPartialAction.dom (s * t) =
      {σ : X | ∃ hσ : σ ∈ θ.toPartialAction.dom t,
        θ.toPartialAction.act t σ hσ ∈ θ.toPartialAction.dom s} :=
  WeakPartialAction.IsGenuine.dom_mul θ.isGenuine_toPartialAction s t

end PartialAndGenuineForwarding

section ExtensionalityAndConstructors

open Set

variable {S X : Type*} [InverseSemigroup S] [TopologicalSpace X]

/-- Two weak partial actions with identical domains and pointwise evaluations are equal. -/
theorem WeakPartialAction.ext_act {θ₁ θ₂ : WeakPartialAction S X}
    (hdom : ∀ s : S, θ₁.dom s = θ₂.dom s)
    (hact : ∀ (s : S) {σ : X} (h₁ : σ ∈ θ₁.dom s) (h₂ : σ ∈ θ₂.dom s),
      θ₁.act s σ h₁ = θ₂.act s σ h₂) : θ₁ = θ₂ := by
  ext s
  refine MulOpposite.unop_injective (PaperLib.OpenPartialHomeo.ext (Set.ext fun ⟨σ, τ⟩ ↦ ?_))
  change (σ, τ) ∈ θ₁.rel s ↔ (σ, τ) ∈ θ₂.rel s
  rw [θ₁.mem_rel_iff, θ₂.mem_rel_iff]
  exact ⟨fun ⟨h₁, hτ⟩ ↦ ⟨hdom s ▸ h₁, (hact s h₁ (hdom s ▸ h₁)).symm.trans hτ⟩,
    fun ⟨h₂, hτ⟩ ↦ ⟨(hdom s).symm ▸ h₂, (hact s ((hdom s).symm ▸ h₂) h₂).trans hτ⟩⟩
/-- Two partial actions with identical domains and pointwise evaluations are equal. -/
theorem PartialAction.ext_act {θ₁ θ₂ : PartialAction S X}
    (hdom : ∀ s : S, θ₁.dom s = θ₂.dom s)
    (hact : ∀ (s : S) {σ : X} (h₁ : σ ∈ θ₁.dom s) (h₂ : σ ∈ θ₂.dom s),
      θ₁.act s σ h₁ = θ₂.act s σ h₂) : θ₁ = θ₂ :=
  PartialAction.toWeakPartialAction_injective (WeakPartialAction.ext_act hdom hact)
/-- Two genuine actions with identical domains and pointwise evaluations are equal. -/
theorem GenuineAction.ext_act {θ₁ θ₂ : GenuineAction S X}
    (hdom : ∀ s : S, θ₁.toPartialAction.dom s = θ₂.toPartialAction.dom s)
    (hact : ∀ (s : S) {σ : X} (h₁ : σ ∈ θ₁.toPartialAction.dom s)
      (h₂ : σ ∈ θ₂.toPartialAction.dom s),
      θ₁.toPartialAction.act s σ h₁ = θ₂.toPartialAction.act s σ h₂) : θ₁ = θ₂ :=
  GenuineAction.toPartialAction_injective (PartialAction.ext_act hdom hact)

section WeakAndPartialConstructors

variable (φ : S → OpenPartialHomeomorph X X)
  (hstar : ∀ (s : S) ⦃σ : X⦄, σ ∈ (φ s).source →
    φ s σ ∈ (φ (star s)).source ∧ φ (star s) (φ s σ) = σ)
  (hmul : ∀ (s t : S) ⦃σ : X⦄, σ ∈ (φ t).source → φ t σ ∈ (φ s).source →
    σ ∈ (φ (s * t)).source ∧ φ (s * t) σ = φ s (φ t σ))

include hstar hmul in
/-- Pointwise inversion and composite-domain evaluation make `φ` into a premorphism. -/
theorem isPremorphism_ofOpenPartialHomeomorph :
    IsPremorphism
      (fun s ↦ MulOpposite.op (PaperLib.OpenPartialHomeo.ofOpenPartialHomeomorph (φ s))) := by
  refine ⟨fun s ↦ MulOpposite.unop_injective (PaperLib.OpenPartialHomeo.ext ?_),
    fun s t ↦ OpenPartialHomeo.naturalLE_mulOpposite_iff_graph_subset.mpr ?_⟩
  · ext ⟨τ, σ⟩
    simp only [MulOpposite.unop_op, MulOpposite.unop_star,
      PaperLib.OpenPartialHomeo.graph_ofOpenPartialHomeomorph, PaperLib.OpenPartialHomeo.graph_star,
      PaperLib.OpenPartialHomeomorph.mem_graph_iff, SetRel.mem_inv]
    refine ⟨fun ⟨hτ, hτσ⟩ ↦ ?_, fun ⟨hσ, hστ⟩ ↦ ?_⟩
    · rcases hstar (star s) hτ with ⟨h1, h2⟩
      rw [star_star] at h1 h2; exact ⟨hτσ ▸ h1, hτσ ▸ h2⟩
    · rcases hstar s hσ with ⟨h1, h2⟩; exact ⟨hστ ▸ h1, hστ ▸ h2⟩
  · rintro ⟨σ, υ⟩ ⟨τ, hστ, hτυ⟩
    simp only [MulOpposite.unop_op, PaperLib.OpenPartialHomeo.graph_ofOpenPartialHomeomorph,
      PaperLib.OpenPartialHomeomorph.mem_graph_iff] at hστ hτυ ⊢
    rcases hστ with ⟨hσ, rfl⟩; rcases hτυ with ⟨htσ, rfl⟩
    exact hmul s t hσ htσ

include hstar hmul in
/-- Constructs a `WeakPartialAction S X` from `φ : S → OpenPartialHomeomorph X X` satisfying
pointwise inversion, composite-domain evaluation, and idempotent source-covering. -/
def WeakPartialAction.ofOpenPartialHomeomorph
    (hcover : (⋃ e ∈ idempotents S, (φ e).source) = Set.univ) : WeakPartialAction S X where
  toMap s := MulOpposite.op (PaperLib.OpenPartialHomeo.ofOpenPartialHomeomorph (φ s))
  isPremorphism' := isPremorphism_ofOpenPartialHomeomorph φ hstar hmul
  iUnion_im_idempotents' := by
    have hprem := isPremorphism_ofOpenPartialHomeomorph φ hstar hmul
    have hcod : ∀ e ∈ idempotents S,
        ((MulOpposite.op
          (PaperLib.OpenPartialHomeo.ofOpenPartialHomeomorph (φ e))).unop).graph.cod =
          (φ e).source := fun e he ↦ by
      have he_idem : PaperLib.OpenPartialHomeo.ofOpenPartialHomeomorph (φ e) ∈
          idempotents (PaperLib.OpenPartialHomeo X) :=
        mem_idempotents_unop_iff.mpr (hprem.map_mem_idempotents he)
      have hgraph :=
        (PaperLib.OpenPartialHomeo.ofOpenPartialHomeomorph (φ e)).isOpenPartialHomeomorphRel.1
          |>.eq_partialId_dom_of_comp_self (congrArg PaperLib.OpenPartialHomeo.graph he_idem)
      rw [MulOpposite.unop_op, hgraph, PaperLib.SetRel.cod_partialId]
      exact PaperLib.OpenPartialHomeomorph.graph_dom (φ e)
    rw [← hcover]; exact iUnion₂_congr hcod

@[simp, grind =] theorem WeakPartialAction.dom_ofOpenPartialHomeomorph
    (hcover : (⋃ e ∈ idempotents S, (φ e).source) = Set.univ) (s : S) :
    (ofOpenPartialHomeomorph φ hstar hmul hcover).dom s = (φ s).source :=
  PaperLib.OpenPartialHomeomorph.graph_dom (φ s)
@[simp, grind =] theorem WeakPartialAction.im_ofOpenPartialHomeomorph
    (hcover : (⋃ e ∈ idempotents S, (φ e).source) = Set.univ) (s : S) :
    (ofOpenPartialHomeomorph φ hstar hmul hcover).im s = (φ s).target :=
  PaperLib.OpenPartialHomeomorph.graph_cod (φ s)
@[simp, grind =] theorem WeakPartialAction.act_ofOpenPartialHomeomorph
    (hcover : (⋃ e ∈ idempotents S, (φ e).source) = Set.univ) (s : S) {σ : X}
    (hσ : σ ∈ (ofOpenPartialHomeomorph φ hstar hmul hcover).dom s) :
    (ofOpenPartialHomeomorph φ hstar hmul hcover).act s σ hσ = φ s σ := by
  have hσ' : σ ∈ (φ s).source := by rwa [dom_ofOpenPartialHomeomorph] at hσ
  exact (PaperLib.OpenPartialHomeo.toOpenPartialHomeomorph_ofOpenPartialHomeomorph (φ s)).2 <| by
    simpa only [PaperLib.OpenPartialHomeo.toOpenPartialHomeomorph_source,
      PaperLib.OpenPartialHomeo.graph_ofOpenPartialHomeomorph,
      PaperLib.OpenPartialHomeomorph.graph_dom] using hσ'

include hstar hmul in
/-- Constructs a `PartialAction S X` from `φ : S → OpenPartialHomeomorph X X` satisfying the weak
partial action axioms and domain monotonicity `NaturalLE r s → (φ r).source ⊆ (φ s).source`. -/
def PartialAction.ofOpenPartialHomeomorph
    (hmono : ∀ ⦃r s : S⦄, NaturalLE r s → (φ r).source ⊆ (φ s).source)
    (hcover : (⋃ e ∈ idempotents S, (φ e).source) = Set.univ) : PartialAction S X where
  toWeakPartialAction := WeakPartialAction.ofOpenPartialHomeomorph φ hstar hmul hcover
  mono' _ _ hrs := by
    let θ := WeakPartialAction.ofOpenPartialHomeomorph φ hstar hmul hcover
    refine (θ.naturalLE_toMap_iff_dom_subset hrs).mpr ?_
    rw [WeakPartialAction.dom_ofOpenPartialHomeomorph,
      WeakPartialAction.dom_ofOpenPartialHomeomorph]
    exact hmono hrs

@[simp, grind =] theorem PartialAction.dom_ofOpenPartialHomeomorph
    (hmono : ∀ ⦃r s : S⦄, NaturalLE r s → (φ r).source ⊆ (φ s).source)
    (hcover : (⋃ e ∈ idempotents S, (φ e).source) = Set.univ) (s : S) :
    (ofOpenPartialHomeomorph φ hstar hmul hmono hcover).dom s = (φ s).source :=
  PaperLib.OpenPartialHomeomorph.graph_dom (φ s)
@[simp, grind =] theorem PartialAction.im_ofOpenPartialHomeomorph
    (hmono : ∀ ⦃r s : S⦄, NaturalLE r s → (φ r).source ⊆ (φ s).source)
    (hcover : (⋃ e ∈ idempotents S, (φ e).source) = Set.univ) (s : S) :
    (ofOpenPartialHomeomorph φ hstar hmul hmono hcover).im s = (φ s).target :=
  PaperLib.OpenPartialHomeomorph.graph_cod (φ s)
@[simp, grind =] theorem PartialAction.act_ofOpenPartialHomeomorph
    (hmono : ∀ ⦃r s : S⦄, NaturalLE r s → (φ r).source ⊆ (φ s).source)
    (hcover : (⋃ e ∈ idempotents S, (φ e).source) = Set.univ) (s : S) {σ : X}
    (hσ : σ ∈ (ofOpenPartialHomeomorph φ hstar hmul hmono hcover).dom s) :
    (ofOpenPartialHomeomorph φ hstar hmul hmono hcover).act s σ hσ = φ s σ :=
  WeakPartialAction.act_ofOpenPartialHomeomorph φ hstar hmul hcover s hσ

end WeakAndPartialConstructors

section GenuineConstructor

variable (φ : S → OpenPartialHomeomorph X X)
  (hmul_source : ∀ (s t : S) (σ : X),
    σ ∈ (φ (s * t)).source ↔ σ ∈ (φ t).source ∧ φ t σ ∈ (φ s).source)
  (hmul_apply : ∀ (s t : S) ⦃σ : X⦄, σ ∈ (φ t).source → φ t σ ∈ (φ s).source →
    φ (s * t) σ = φ s (φ t σ))
  (hcover : (⋃ e ∈ idempotents S, (φ e).source) = Set.univ)

include hmul_source hmul_apply in
/-- Underlying `MulHom` into `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ` for
`GenuineAction.ofOpenPartialHomeomorph`. -/
def GenuineAction.ofOpenPartialHomeomorphMulHom : S →ₙ* (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ where
  toFun s := MulOpposite.op (PaperLib.OpenPartialHomeo.ofOpenPartialHomeomorph (φ s))
  map_mul' s t := MulOpposite.unop_injective <| PaperLib.OpenPartialHomeo.ext <| by
    ext ⟨σ, υ⟩
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul, PaperLib.OpenPartialHomeo.graph_mul,
      PaperLib.OpenPartialHomeo.graph_ofOpenPartialHomeomorph, SetRel.mem_comp,
      PaperLib.OpenPartialHomeomorph.mem_graph_iff, hmul_source]
    exact ⟨fun ⟨⟨hσ, htσ⟩, hυ⟩ ↦
        ⟨φ t σ, ⟨hσ, rfl⟩, htσ, (hmul_apply s t hσ htσ).symm.trans hυ⟩,
      fun ⟨_, ⟨hσ, rfl⟩, htσ, hυ⟩ ↦ ⟨⟨hσ, htσ⟩, (hmul_apply s t hσ htσ).trans hυ⟩⟩

include hmul_source hmul_apply hcover in
/-- Constructs a `GenuineAction S X` from `φ : S → OpenPartialHomeomorph X X` satisfying exact
composite-domain and composite-evaluation identities and idempotent source-covering. -/
def GenuineAction.ofOpenPartialHomeomorph : GenuineAction S X where
  toMulHom := GenuineAction.ofOpenPartialHomeomorphMulHom φ hmul_source hmul_apply
  iUnion_im_idempotents' := by
    let hom := GenuineAction.ofOpenPartialHomeomorphMulHom φ hmul_source hmul_apply
    have hcod : ∀ e ∈ idempotents S, ((hom e).unop).graph.cod = (φ e).source := fun e he ↦ by
      have he_idem : (hom e).unop ∈ idempotents (PaperLib.OpenPartialHomeo X) :=
        mem_idempotents_unop_iff.mpr ((IsPremorphism.of_mulHom hom).map_mem_idempotents he)
      have hgraph := ((hom e).unop).isOpenPartialHomeomorphRel.1.eq_partialId_dom_of_comp_self
        (congrArg PaperLib.OpenPartialHomeo.graph he_idem)
      rw [hgraph, PaperLib.SetRel.cod_partialId]
      exact PaperLib.OpenPartialHomeomorph.graph_dom (φ e)
    rw [← hcover]; exact iUnion₂_congr hcod

@[simp, grind =] theorem GenuineAction.dom_ofOpenPartialHomeomorph (s : S) :
    (ofOpenPartialHomeomorph φ hmul_source hmul_apply hcover).toPartialAction.dom s =
      (φ s).source :=
  PaperLib.OpenPartialHomeomorph.graph_dom (φ s)
@[simp, grind =] theorem GenuineAction.im_ofOpenPartialHomeomorph (s : S) :
    (ofOpenPartialHomeomorph φ hmul_source hmul_apply hcover).toPartialAction.im s =
      (φ s).target :=
  PaperLib.OpenPartialHomeomorph.graph_cod (φ s)
@[simp, grind =] theorem GenuineAction.act_ofOpenPartialHomeomorph (s : S) {σ : X}
    (hσ : σ ∈ (ofOpenPartialHomeomorph φ hmul_source hmul_apply hcover).toPartialAction.dom s) :
    (ofOpenPartialHomeomorph φ hmul_source hmul_apply hcover).toPartialAction.act s σ hσ =
      φ s σ := by
  have hσ' : σ ∈ (φ s).source := by rwa [dom_ofOpenPartialHomeomorph] at hσ
  exact (PaperLib.OpenPartialHomeo.toOpenPartialHomeomorph_ofOpenPartialHomeomorph (φ s)).2 <| by
    simpa only [PaperLib.OpenPartialHomeo.toOpenPartialHomeomorph_source,
      PaperLib.OpenPartialHomeo.graph_ofOpenPartialHomeomorph,
      PaperLib.OpenPartialHomeomorph.graph_dom] using hσ'

end GenuineConstructor

end ExtensionalityAndConstructors

section ContinuousMulAction

attribute [local instance] InverseSemigroup.ofGroup

/-- Canonical `GenuineAction G X` on `InverseSemigroup.ofGroup G` associated with any continuous
left group action `[Group G] [MulAction G X] [ContinuousConstSMul G X]`. -/
def GenuineAction.ofContinuousMulAction (G X : Type*) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] : GenuineAction G X :=
  GenuineAction.ofOpenPartialHomeomorph
    (fun g : G ↦ (Homeomorph.smul g).toOpenPartialHomeomorph)
    (fun _ _ _ ↦ by simp only [Homeomorph.toOpenPartialHomeomorph_source, Set.mem_univ, and_self])
    (fun g h σ _ _ ↦ mul_smul g h σ)
    (Set.eq_univ_of_forall fun _ ↦
      Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨mem_idempotents_ofGroup_iff.mpr rfl, trivial⟩⟩)
@[simp, grind =] theorem GenuineAction.dom_ofContinuousMulAction {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (g : G) :
    (ofContinuousMulAction G X).toPartialAction.dom g = Set.univ :=
  GenuineAction.dom_ofOpenPartialHomeomorph _ _ _ _ g
@[simp, grind =] theorem GenuineAction.im_ofContinuousMulAction {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (g : G) :
    (ofContinuousMulAction G X).toPartialAction.im g = Set.univ :=
  GenuineAction.im_ofOpenPartialHomeomorph _ _ _ _ g
@[simp, grind =] theorem GenuineAction.act_ofContinuousMulAction {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (g : G) (σ : X)
    (hσ : σ ∈ (ofContinuousMulAction G X).toPartialAction.dom g) :
    (ofContinuousMulAction G X).toPartialAction.act g σ hσ = g • σ :=
  GenuineAction.act_ofOpenPartialHomeomorph _ _ _ _ g hσ

end ContinuousMulAction

/-! ### 4. Applicable Sets, Pointwise Germ Equivalence, Orbits, and Invariant Sets -/

namespace WeakPartialAction

section ApplicableAndGerms

open Set

variable {S X : Type*} [InverseSemigroup S] [TopologicalSpace X]

/-- Applicable set $S\{\theta, \sigma\} = \{s \in S \mid \sigma \in \mathrm{dom}(\theta_s)\}$ of
semigroup elements defined at $\sigma \in X$. -/
def applicable (θ : WeakPartialAction S X) (σ : X) : Set S := {s : S | σ ∈ θ.dom s}
lemma applicable_def (θ : WeakPartialAction S X) (σ : X) :
    θ.applicable σ = {s : S | σ ∈ θ.dom s} := rfl
@[simp, grind =] theorem mem_applicable_iff {θ : WeakPartialAction S X} {σ : X} {s : S} :
    s ∈ θ.applicable σ ↔ σ ∈ θ.dom s := Iff.rfl
/-- For every $\sigma \in X$, `θ.applicable σ` is nonempty. -/
theorem applicable_nonempty (θ : WeakPartialAction S X) (σ : X) : (θ.applicable σ).Nonempty :=
  let ⟨e, _, hσ⟩ := θ.exists_idempotent_mem_dom σ; ⟨e, hσ⟩
/-- Composable applicable elements multiply into `θ.applicable σ`. -/
theorem mul_mem_applicable (θ : WeakPartialAction S X) {s t : S} {σ : X} (ht : t ∈ θ.applicable σ)
    (hs : s ∈ θ.applicable (θ.act t σ ht)) : s * t ∈ θ.applicable σ :=
  θ.dom_comp_subset s t ⟨ht, hs⟩
/-- If $s \in S\{\theta, \sigma\}$, then $s^* \in S\{\theta, \theta_s(\sigma)\}$. -/
theorem star_mem_applicable_act (θ : WeakPartialAction S X) {s : S} {σ : X}
    (hs : s ∈ θ.applicable σ) : star s ∈ θ.applicable (θ.act s σ hs) :=
  θ.act_mem_dom_star s hs
/-- For $s, t \in S\{\theta, \sigma\}$, $s (t^* t) \in S\{\theta, \sigma\}$. -/
theorem meet_mem_applicable (θ : WeakPartialAction S X) {s t : S} {σ : X}
    (hs : s ∈ θ.applicable σ) (ht : t ∈ θ.applicable σ) : s * (star t * t) ∈ θ.applicable σ := by
  have he : star t * t ∈ θ.applicable σ := θ.dom_subset_dom_star_mul t ht
  refine θ.mul_mem_applicable he ?_
  rwa [θ.act_of_mem_idempotents (star_mul_self_mem_idempotents t) he]

/-- Pointwise germ relation $s \leftrightarrow_\sigma^\theta t$ on `θ.applicable σ`: there exists
$r \in S\{\theta, \sigma\}$ with $r \le s$ and $r \le t$ in `NaturalLE`. -/
def ApplicableRel (θ : WeakPartialAction S X) (σ : X) (s t : θ.applicable σ) : Prop :=
  ∃ r : θ.applicable σ, NaturalLE r.1 s.1 ∧ NaturalLE r.1 t.1
lemma applicableRel_def (θ : WeakPartialAction S X) (σ : X) (s t : θ.applicable σ) :
    θ.ApplicableRel σ s t = ∃ r : θ.applicable σ, NaturalLE r.1 s.1 ∧ NaturalLE r.1 t.1 := rfl
@[simp, grind =] theorem applicableRel_iff {θ : WeakPartialAction S X} {σ : X}
    {s t : θ.applicable σ} :
    θ.ApplicableRel σ s t ↔ ∃ r : θ.applicable σ, NaturalLE r.1 s.1 ∧ NaturalLE r.1 t.1 := Iff.rfl
@[refl] theorem ApplicableRel.refl {θ : WeakPartialAction S X} {σ : X} (s : θ.applicable σ) :
    θ.ApplicableRel σ s s := ⟨s, NaturalLE.refl s.1, NaturalLE.refl s.1⟩
@[symm] theorem ApplicableRel.symm {θ : WeakPartialAction S X} {σ : X} {s t : θ.applicable σ}
    (h : θ.ApplicableRel σ s t) : θ.ApplicableRel σ t s :=
  let ⟨r, hrs, hrt⟩ := h; ⟨r, hrt, hrs⟩
theorem ApplicableRel.trans {θ : WeakPartialAction S X} {σ : X} {s t u : θ.applicable σ}
    (h₁ : θ.ApplicableRel σ s t) (h₂ : θ.ApplicableRel σ t u) : θ.ApplicableRel σ s u := by
  rcases h₁ with ⟨r₁, hr₁s, hr₁t⟩; rcases h₂ with ⟨r₂, hr₂t, hr₂u⟩
  have hcompat : AreCompatible r₁.1 r₂.1 := areCompatible_of_naturalLE_of_naturalLE hr₁t hr₂t
  exact ⟨⟨r₁.1 * (star r₂.1 * r₂.1), θ.meet_mem_applicable r₁.2 r₂.2⟩,
    hcompat.mul_star_mul_self_naturalLE_left.trans hr₁s,
    hcompat.mul_star_mul_self_naturalLE_right.trans hr₂u⟩
/-- `θ.ApplicableRel σ` is an equivalence relation on `θ.applicable σ`. -/
theorem applicableRel_equivalence (θ : WeakPartialAction S X) (σ : X) :
    Equivalence (θ.ApplicableRel σ) :=
  ⟨ApplicableRel.refl, ApplicableRel.symm, ApplicableRel.trans⟩
/-- Setoid on `θ.applicable σ` induced by `θ.ApplicableRel σ`. -/
def applicableSetoid (θ : WeakPartialAction S X) (σ : X) : Setoid (θ.applicable σ) :=
  ⟨θ.ApplicableRel σ, θ.applicableRel_equivalence σ⟩
/-- Pointwise germ quotient $\mathscr{S}\{\theta, \sigma\} =
S\{\theta, \sigma\} / {\leftrightarrow_\sigma^\theta}$. -/
abbrev ApplicableQuot (θ : WeakPartialAction S X) (σ : X) : Type _ :=
  Quotient (θ.applicableSetoid σ)
/-- Canonical quotient map $\pi_\sigma^\theta \colon S\{\theta, \sigma\} \to
\mathscr{S}\{\theta, \sigma\}$. -/
def applicableQuotMk (θ : WeakPartialAction S X) (σ : X) :
    θ.applicable σ → θ.ApplicableQuot σ := Quotient.mk (θ.applicableSetoid σ)
lemma applicableQuotMk_def (θ : WeakPartialAction S X) (σ : X) (s : θ.applicable σ) :
    θ.applicableQuotMk σ s = Quotient.mk (θ.applicableSetoid σ) s := rfl
theorem applicableQuotMk_surjective (θ : WeakPartialAction S X) (σ : X) :
    Function.Surjective (θ.applicableQuotMk σ) := Quotient.mk_surjective
@[simp, grind =] theorem applicableQuotMk_eq_iff {θ : WeakPartialAction S X} {σ : X}
    {s t : θ.applicable σ} :
    θ.applicableQuotMk σ s = θ.applicableQuotMk σ t ↔ θ.ApplicableRel σ s t := Quotient.eq

/-- Applicable elements in the same pointwise germ class evaluate identically at $\sigma$. -/
theorem act_eq_of_applicableRel (θ : WeakPartialAction S X) {σ : X} {s t : θ.applicable σ}
    (h : θ.ApplicableRel σ s t) : θ.act s.1 σ s.2 = θ.act t.1 σ t.2 :=
  let ⟨r, hrs, hrt⟩ := h
  (θ.act_eq_of_naturalLE hrs r.2 s.2).symm.trans (θ.act_eq_of_naturalLE hrt r.2 t.2)
/-- Pointwise germ equivalence implies equivalence modulo `minGroupCon S`. -/
theorem applicableRel_imp_minGroupCon (θ : WeakPartialAction S X) {σ : X} {s t : θ.applicable σ}
    (h : θ.ApplicableRel σ s t) : minGroupCon S s.1 t.1 :=
  let ⟨r, hrs, hrt⟩ := h; minGroupCon_iff_exists_naturalLE.mpr ⟨r.1, hrs, hrt⟩
/-- **$E$-unitary germ-congruence collapse**: when $S$ is $E$-unitary, `minGroupCon S` restricted to
`θ.applicable σ` coincides with `θ.ApplicableRel σ`. -/
theorem minGroupCon_iff_applicableRel (θ : WeakPartialAction S X) (hE : Semigroup.IsEUnitary S)
    {σ : X} {s t : θ.applicable σ} : minGroupCon S s.1 t.1 ↔ θ.ApplicableRel σ s t := by
  refine ⟨fun h ↦ ?_, θ.applicableRel_imp_minGroupCon⟩
  have hcompat : AreCompatible s.1 t.1 :=
    isIdempotentPure_iff_le_areCompatible.mp ((isIdempotentPure_minGroupCon_iff S).mpr hE) h
  exact ⟨⟨s.1 * (star t.1 * t.1), θ.meet_mem_applicable s.2 t.2⟩,
    hcompat.mul_star_mul_self_naturalLE_left, hcompat.mul_star_mul_self_naturalLE_right⟩

end ApplicableAndGerms

section OrbitsAndInvariantSets

open Set

variable {S X : Type*} [InverseSemigroup S] [TopologicalSpace X]

/-- Orbit relation $\sigma \sim_\theta \tau$ on $X$: $\tau = \theta_s(\sigma)$ for some
$s \in S$ with $\sigma \in \mathrm{dom}(\theta_s)$. -/
def OrbitRel (θ : WeakPartialAction S X) (σ τ : X) : Prop :=
  ∃ s : S, ∃ hσ : σ ∈ θ.dom s, θ.act s σ hσ = τ
lemma orbitRel_def (θ : WeakPartialAction S X) (σ τ : X) :
    θ.OrbitRel σ τ = (∃ s : S, ∃ hσ : σ ∈ θ.dom s, θ.act s σ hσ = τ) := rfl
@[simp, grind =] theorem orbitRel_iff {θ : WeakPartialAction S X} {σ τ : X} :
    θ.OrbitRel σ τ ↔ ∃ s : S, ∃ hσ : σ ∈ θ.dom s, θ.act s σ hσ = τ := Iff.rfl
@[refl] theorem OrbitRel.refl {θ : WeakPartialAction S X} (σ : X) : θ.OrbitRel σ σ :=
  let ⟨e, he, hσ⟩ := θ.exists_idempotent_mem_dom σ
  ⟨e, hσ, θ.act_of_mem_idempotents he hσ⟩
@[symm] theorem OrbitRel.symm {θ : WeakPartialAction S X} {σ τ : X} (h : θ.OrbitRel σ τ) :
    θ.OrbitRel τ σ := by
  rcases h with ⟨s, hσ, rfl⟩
  exact ⟨star s, θ.act_mem_dom_star s hσ, θ.act_star_act s hσ⟩
theorem OrbitRel.trans {θ : WeakPartialAction S X} {σ τ υ : X}
    (h₁ : θ.OrbitRel σ τ) (h₂ : θ.OrbitRel τ υ) : θ.OrbitRel σ υ := by
  rcases h₁ with ⟨t, hσ, rfl⟩; rcases h₂ with ⟨s, htσ, rfl⟩
  exact ⟨s * t, θ.dom_comp_subset s t ⟨hσ, htσ⟩, θ.act_mul s t hσ htσ⟩
/-- `θ.OrbitRel` is an equivalence relation on $X$. -/
theorem orbitRel_equivalence (θ : WeakPartialAction S X) : Equivalence θ.OrbitRel :=
  ⟨OrbitRel.refl, OrbitRel.symm, OrbitRel.trans⟩
/-- Setoid on $X$ induced by `θ.OrbitRel`. -/
def orbitSetoid (θ : WeakPartialAction S X) : Setoid X := ⟨θ.OrbitRel, θ.orbitRel_equivalence⟩

/-- The $\theta$-orbit $\{\tau \in X \mid \sigma \sim_\theta \tau\}$ of $\sigma \in X$. -/
def orbit (θ : WeakPartialAction S X) (σ : X) : Set X := {τ : X | θ.OrbitRel σ τ}
lemma orbit_def (θ : WeakPartialAction S X) (σ : X) : θ.orbit σ = {τ : X | θ.OrbitRel σ τ} := rfl
@[simp, grind =] theorem mem_orbit_iff {θ : WeakPartialAction S X} {σ τ : X} :
    τ ∈ θ.orbit σ ↔ θ.OrbitRel σ τ := Iff.rfl
theorem self_mem_orbit (θ : WeakPartialAction S X) (σ : X) : σ ∈ θ.orbit σ := OrbitRel.refl σ

/-- A subset $M \subseteq X$ is $\theta$-*invariant* if $\theta_s(M) \subseteq M$ for all
$s \in S$. -/
def IsInvariant (θ : WeakPartialAction S X) (M : Set X) : Prop := ∀ s : S, θ.image s M ⊆ M
lemma isInvariant_def (θ : WeakPartialAction S X) (M : Set X) :
    θ.IsInvariant M = ∀ s : S, θ.image s M ⊆ M := rfl
@[simp, grind =] theorem isInvariant_iff {θ : WeakPartialAction S X} {M : Set X} :
    θ.IsInvariant M ↔ ∀ s : S, θ.image s M ⊆ M := Iff.rfl
/-- `θ.IsInvariant M` holds if and only if $M$ is saturated under `θ.OrbitRel`. -/
theorem isInvariant_iff_forall_orbitRel (θ : WeakPartialAction S X) {M : Set X} :
    θ.IsInvariant M ↔ ∀ ⦃σ τ : X⦄, σ ∈ M → θ.OrbitRel σ τ → τ ∈ M := by
  refine ⟨fun hM σ τ hσM ⟨s, hσ, hact⟩ ↦ hM s (θ.mem_image_iff.mpr ⟨σ, hσM, hσ, hact⟩),
    fun h s _ hτ ↦ ?_⟩
  rcases θ.mem_image_iff.mp hτ with ⟨σ, hσM, hσ, rfl⟩
  exact h hσM ⟨s, hσ, rfl⟩
theorem isInvariant_empty (θ : WeakPartialAction S X) : θ.IsInvariant ∅ :=
  fun s ↦ by rw [θ.image_empty]
theorem isInvariant_univ (θ : WeakPartialAction S X) : θ.IsInvariant Set.univ :=
  fun _ _ _ ↦ trivial
/-- The complement of a $\theta$-invariant subset is $\theta$-invariant. -/
theorem IsInvariant.compl {θ : WeakPartialAction S X} {M : Set X} (hM : θ.IsInvariant M) :
    θ.IsInvariant Mᶜ :=
  (θ.isInvariant_iff_forall_orbitRel).mpr fun _ _ hσ hστ hτ ↦
    hσ ((θ.isInvariant_iff_forall_orbitRel.mp hM) hτ hστ.symm)
/-- The union of two $\theta$-invariant subsets is $\theta$-invariant. -/
theorem IsInvariant.union {θ : WeakPartialAction S X} {M₁ M₂ : Set X}
    (h₁ : θ.IsInvariant M₁) (h₂ : θ.IsInvariant M₂) : θ.IsInvariant (M₁ ∪ M₂) := by
  rw [θ.isInvariant_iff_forall_orbitRel] at h₁ h₂ ⊢
  exact fun _ _ h hστ ↦ h.elim (fun hM₁ ↦ Or.inl (h₁ hM₁ hστ)) (fun hM₂ ↦ Or.inr (h₂ hM₂ hστ))
/-- The intersection of two $\theta$-invariant subsets is $\theta$-invariant. -/
theorem IsInvariant.inter {θ : WeakPartialAction S X} {M₁ M₂ : Set X}
    (h₁ : θ.IsInvariant M₁) (h₂ : θ.IsInvariant M₂) : θ.IsInvariant (M₁ ∩ M₂) := by
  rw [θ.isInvariant_iff_forall_orbitRel] at h₁ h₂ ⊢
  exact fun _ _ ⟨hM₁, hM₂⟩ hστ ↦ ⟨h₁ hM₁ hστ, h₂ hM₂ hστ⟩
/-- Arbitrary indexed unions of $\theta$-invariant subsets are $\theta$-invariant. -/
theorem isInvariant_iUnion (θ : WeakPartialAction S X) {ι : Sort*} {M : ι → Set X}
    (h : ∀ i, θ.IsInvariant (M i)) : θ.IsInvariant (⋃ i, M i) := by
  rw [θ.isInvariant_iff_forall_orbitRel]
  rintro σ τ hσ hστ
  rcases mem_iUnion.mp hσ with ⟨i, hσi⟩
  exact mem_iUnion.mpr ⟨i, (θ.isInvariant_iff_forall_orbitRel.mp (h i)) hσi hστ⟩
/-- Arbitrary indexed intersections of $\theta$-invariant subsets are $\theta$-invariant. -/
theorem isInvariant_iInter (θ : WeakPartialAction S X) {ι : Sort*} {M : ι → Set X}
    (h : ∀ i, θ.IsInvariant (M i)) : θ.IsInvariant (⋂ i, M i) := by
  rw [θ.isInvariant_iff_forall_orbitRel]
  exact fun _ _ hσ hστ ↦ mem_iInter.mpr fun i ↦
    (θ.isInvariant_iff_forall_orbitRel.mp (h i)) (mem_iInter.mp hσ i) hστ
/-- Every orbit `θ.orbit σ` is $\theta$-invariant. -/
theorem isInvariant_orbit (θ : WeakPartialAction S X) (σ : X) : θ.IsInvariant (θ.orbit σ) :=
  (θ.isInvariant_iff_forall_orbitRel).mpr fun _ _ h₁ h₂ ↦ h₁.trans h₂
/-- The topological closure of any $\theta$-invariant subset is $\theta$-invariant. -/
theorem IsInvariant.closure {θ : WeakPartialAction S X} {M : Set X} (hM : θ.IsInvariant M) :
    θ.IsInvariant (closure M) := by
  rw [θ.isInvariant_iff_forall_orbitRel]
  rintro σ _ hσcl ⟨s, hσ, rfl⟩
  rw [mem_closure_iff] at hσcl ⊢
  intro V hV hτV
  have hσU : σ ∈ θ.image (star s) V :=
    θ.mem_image_iff.mpr ⟨θ.act s σ hσ, hτV, θ.act_mem_dom_star s hσ, θ.act_star_act s hσ⟩
  rcases hσcl (θ.image (star s) V) (θ.isOpen_image (star s) hV) hσU with ⟨σ', hσ'U, hσ'M⟩
  rcases θ.mem_image_iff.mp hσ'U with ⟨τ', hτ'V, hτ'dom, rfl⟩
  exact ⟨τ', hτ'V,
    (θ.isInvariant_iff_forall_orbitRel.mp hM) hσ'M (OrbitRel.symm ⟨star s, hτ'dom, rfl⟩)⟩

end OrbitsAndInvariantSets

/-! ### 5. Khrypchenko's Quotient Construction along an Idempotent-Pure Congruence -/

section KhrypchenkoQuotient

open Set

variable {S X : Type*} [InverseSemigroup S] [TopologicalSpace X] (θ : WeakPartialAction S X)

/-- For an idempotent-pure congruence `c : Con S` and `a : c.Quotient`, the fiber of `θ.toMap` over
`a` is a compatible set in `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ`. -/
theorem isCompatibleSet_toMap_quotientFiber {c : Con S} (hc : c.IsIdempotentPure)
    (a : c.Quotient) :
    IsCompatibleSet {f : (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ |
      ∃ s : S, (s : c.Quotient) = a ∧ θ.toMap s = f} := by
  rintro _ ⟨s, rfl, rfl⟩ _ ⟨t, ht, rfl⟩
  exact θ.isPremorphism.areCompatible
    (isIdempotentPure_iff_le_areCompatible.mp hc (c.eq.mp ht.symm))
/-- For an idempotent-pure congruence `c : Con S` and `a : c.Quotient`, the fiber of `θ.oph` over
`a` is a compatible set in `PaperLib.OpenPartialHomeo X`. -/
theorem isCompatibleSet_oph_quotientFiber {c : Con S} (hc : c.IsIdempotentPure)
    (a : c.Quotient) :
    IsCompatibleSet
      {f : PaperLib.OpenPartialHomeo X | ∃ s : S, (s : c.Quotient) = a ∧ θ.oph s = f} := by
  have heq : {f : PaperLib.OpenPartialHomeo X | ∃ s : S, (s : c.Quotient) = a ∧ θ.oph s = f} =
      MulOpposite.unop ''
        {f : (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ | ∃ s : S, (s : c.Quotient) = a ∧ θ.toMap s = f} := by
    ext f; simp only [mem_ofPred_eq, mem_image, exists_exists_and_eq_and, oph_def]
  rw [heq]; exact isCompatibleSet_unop_image_iff.mpr (θ.isCompatibleSet_toMap_quotientFiber hc a)

/-- **Khrypchenko's quotient weak partial action**: for any idempotent-pure congruence `c : Con S`,
joining congruence fibers via `sSup` in `(PaperLib.OpenPartialHomeo X)ᵐᵒᵖ` descends `θ` to a
`WeakPartialAction c.Quotient X`. -/
noncomputable def quotientWeakAction (c : Con S) (hc : c.IsIdempotentPure) :
    WeakPartialAction c.Quotient X where
  toMap a := sSup {f : (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ |
    ∃ s : S, (s : c.Quotient) = a ∧ θ.toMap s = f}
  isPremorphism' := by
    refine ⟨fun a ↦ ?_, fun a b ↦ OpenPartialHomeo.naturalLE_mulOpposite_iff_le.mpr ?_⟩
    · rw [Pseudogroup.star_sSup_of_isCompatibleSet (θ.isCompatibleSet_toMap_quotientFiber hc a)]
      refine congrArg sSup (Set.ext fun f ↦ ?_)
      simp only [mem_ofPred_eq, mem_image]
      refine ⟨fun ⟨s, hs, hfs⟩ ↦ ⟨θ.toMap (star s), ⟨star s, ?_, rfl⟩, ?_⟩,
        fun ⟨_, ⟨s, hs, rfl⟩, hfs⟩ ↦ ⟨star s, ?_, ?_⟩⟩
      · rw [← Con.coe_star, hs, star_star]
      · rw [θ.isPremorphism.map_star, star_star, hfs]
      · rw [← Con.coe_star, hs]
      · rw [θ.isPremorphism.map_star, hfs]
    · have ha := θ.isCompatibleSet_toMap_quotientFiber hc a
      have hb := θ.isCompatibleSet_toMap_quotientFiber hc b
      have hab := θ.isCompatibleSet_toMap_quotientFiber hc (a * b)
      rw [Pseudogroup.sSup_mul_of_isCompatibleSet ha]
      refine Pseudogroup.sSup_le_of_isCompatibleSet (isCompatibleSet_image_mul_right ha _) ?_
      rintro _ ⟨_, ⟨s, rfl, rfl⟩, rfl⟩; dsimp only
      rw [Pseudogroup.mul_sSup_of_isCompatibleSet (θ.toMap s) hb]
      refine Pseudogroup.sSup_le_of_isCompatibleSet (isCompatibleSet_image_mul_left hb _) ?_
      rintro _ ⟨_, ⟨t, rfl, rfl⟩, rfl⟩
      exact (OpenPartialHomeo.naturalLE_mulOpposite_iff_le.mp (θ.isPremorphism.mul_le s t)).trans
        (Pseudogroup.le_sSup_of_isCompatibleSet hab ⟨s * t, Con.coe_mul s t, rfl⟩)
  iUnion_im_idempotents' := by
    refine eq_univ_of_forall fun σ ↦ ?_
    rcases mem_iUnion₂.mp (θ.iUnion_im_idempotents.symm ▸ mem_univ σ) with ⟨e, he, x, hx⟩
    refine mem_iUnion.mpr ⟨(e : c.Quotient), mem_iUnion.mpr
      ⟨(Con.mem_idempotents_quotient_iff c).mpr ⟨e, he, rfl⟩, x, ?_⟩⟩
    rw [OpenPartialHomeo.graph_unop_sSup_of_isCompatibleSet
      (θ.isCompatibleSet_toMap_quotientFiber hc (e : c.Quotient))]
    exact mem_iUnion₂.mpr ⟨θ.toMap e, ⟨e, rfl, rfl⟩, hx⟩

/-- Underlying relational graph of `θ.quotientWeakAction c hc` at `a : c.Quotient`. -/
theorem rel_quotientWeakAction (c : Con S) (hc : c.IsIdempotentPure) (a : c.Quotient) :
    (θ.quotientWeakAction c hc).rel a = ⋃ (s : S) (_ : (s : c.Quotient) = a), θ.rel s := by
  change (sSup {f : (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ |
    ∃ s : S, (s : c.Quotient) = a ∧ θ.toMap s = f}).unop.graph = _
  rw [OpenPartialHomeo.graph_unop_sSup_of_isCompatibleSet
    (θ.isCompatibleSet_toMap_quotientFiber hc a)]
  ext ⟨σ, τ⟩
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, h⟩ ↦ ⟨s, hs, h⟩, fun ⟨s, hs, h⟩ ↦ ⟨θ.toMap s, ⟨s, hs, rfl⟩, h⟩⟩
/-- Image formula for Khrypchenko's quotient action. -/
@[simp, grind =] theorem im_quotientWeakAction (c : Con S) (hc : c.IsIdempotentPure)
    (a : c.Quotient) :
    (θ.quotientWeakAction c hc).im a = ⋃ (s : S) (_ : (s : c.Quotient) = a), θ.im s := by
  ext τ
  simp only [im_def, SetRel.mem_cod, θ.rel_quotientWeakAction c hc a, mem_iUnion, exists_prop]
  exact ⟨fun ⟨σ, s, hs, h⟩ ↦ ⟨s, hs, σ, h⟩, fun ⟨s, hs, σ, h⟩ ↦ ⟨σ, s, hs, h⟩⟩
/-- Domain formula for Khrypchenko's quotient action. -/
@[simp, grind =] theorem dom_quotientWeakAction (c : Con S) (hc : c.IsIdempotentPure)
    (a : c.Quotient) :
    (θ.quotientWeakAction c hc).dom a = ⋃ (s : S) (_ : (s : c.Quotient) = a), θ.dom s := by
  ext σ
  simp only [dom_def, SetRel.mem_dom, θ.rel_quotientWeakAction c hc a, mem_iUnion, exists_prop]
  exact ⟨fun ⟨τ, s, hs, h⟩ ↦ ⟨s, hs, τ, h⟩, fun ⟨s, hs, τ, h⟩ ↦ ⟨τ, s, hs, h⟩⟩
/-- Every point $\sigma \in \mathrm{dom}(\theta_s)$ belongs to the quotient domain
`dom (s : c.Quotient)`. -/
theorem mem_dom_quotientWeakAction_of_mem_dom (c : Con S) (hc : c.IsIdempotentPure)
    {s : S} {σ : X} (hσ : σ ∈ θ.dom s) :
    σ ∈ (θ.quotientWeakAction c hc).dom (s : c.Quotient) := by
  rw [θ.dom_quotientWeakAction c hc]; exact mem_iUnion₂.mpr ⟨s, rfl, hσ⟩
/-- Pointwise evaluation of Khrypchenko's quotient action agrees with `θ.act s` on `θ.dom s`. -/
theorem act_quotientWeakAction (c : Con S) (hc : c.IsIdempotentPure) (s : S) {σ : X}
    (hσ : σ ∈ θ.dom s)
    (hσ' : σ ∈ (θ.quotientWeakAction c hc).dom (s : c.Quotient) :=
      θ.mem_dom_quotientWeakAction_of_mem_dom c hc hσ) :
    (θ.quotientWeakAction c hc).act (s : c.Quotient) σ hσ' = θ.act s σ hσ := by
  refine ((θ.quotientWeakAction c hc).act_eq_iff_mem_rel hσ').mpr ?_
  rw [θ.rel_quotientWeakAction c hc]; exact mem_iUnion₂.mpr ⟨s, rfl, θ.act_mem_rel s hσ⟩

/-- Khrypchenko's quotient weak partial action has the same orbit relation as `θ`. -/
theorem orbitRel_quotientWeakAction_iff (c : Con S) (hc : c.IsIdempotentPure) {σ τ : X} :
    (θ.quotientWeakAction c hc).OrbitRel σ τ ↔ θ.OrbitRel σ τ := by
  refine ⟨fun ⟨a, hσa, hact⟩ ↦ ?_, fun ⟨s, hσ, hact⟩ ↦
    ⟨(s : c.Quotient), θ.mem_dom_quotientWeakAction_of_mem_dom c hc hσ,
      (θ.act_quotientWeakAction c hc s hσ).trans hact⟩⟩
  rcases mem_iUnion₂.mp ((θ.dom_quotientWeakAction c hc a) ▸ hσa) with ⟨s, rfl, hσs⟩
  exact ⟨s, hσs, (θ.act_quotientWeakAction c hc s hσs hσa).symm.trans hact⟩
@[simp, grind =] theorem orbit_quotientWeakAction (c : Con S) (hc : c.IsIdempotentPure) (σ : X) :
    (θ.quotientWeakAction c hc).orbit σ = θ.orbit σ :=
  Set.ext fun _ ↦ θ.orbitRel_quotientWeakAction_iff c hc
/-- A subset `M ⊆ X` is invariant under `θ.quotientWeakAction c hc` iff it is invariant under
`θ`. -/
@[grind =] theorem isInvariant_quotientWeakAction_iff (c : Con S) (hc : c.IsIdempotentPure)
    {M : Set X} : (θ.quotientWeakAction c hc).IsInvariant M ↔ θ.IsInvariant M := by
  simp only [isInvariant_iff_forall_orbitRel, θ.orbitRel_quotientWeakAction_iff c hc]

/-- **Existence and uniqueness of Khrypchenko's quotient weak partial action**: for an
idempotent-pure congruence `c : Con S`, `θ.quotientWeakAction c hc` is the unique
`WeakPartialAction c.Quotient X` whose images are the unions over congruence classes and whose
pointwise action agrees with `θ` on every `θ.dom s`. -/
theorem existsUnique_quotientWeakAction (c : Con S) (hc : c.IsIdempotentPure) :
    ∃! ϑ : WeakPartialAction c.Quotient X,
      (∀ a : c.Quotient, ϑ.im a = ⋃ (s : S) (_ : (s : c.Quotient) = a), θ.im s) ∧
        ∀ (s : S) (σ : X) (hσ : σ ∈ θ.dom s) (hσ' : σ ∈ ϑ.dom (s : c.Quotient)),
          ϑ.act (s : c.Quotient) σ hσ' = θ.act s σ hσ := by
  refine ⟨θ.quotientWeakAction c hc,
    ⟨θ.im_quotientWeakAction c hc, fun s _ hσ hσ' ↦ θ.act_quotientWeakAction c hc s hσ hσ'⟩,
    fun ϑ ⟨him, hact⟩ ↦ ?_⟩
  have hdom : ∀ a : c.Quotient, ϑ.dom a = (θ.quotientWeakAction c hc).dom a := fun a ↦ by
    rw [ϑ.dom_eq_im_star, him (star a), θ.dom_quotientWeakAction c hc a]
    ext σ; simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨t, ht, hσ⟩ ↦ ⟨star t, ?_, by rwa [θ.dom_star]⟩,
      fun ⟨s, hs, hσ⟩ ↦ ⟨star s, ?_, by rwa [θ.im_star]⟩⟩
    · rw [← Con.coe_star, ht, star_star]
    · rw [← Con.coe_star, hs]
  refine WeakPartialAction.ext_act hdom fun a σ h₁ h₂ ↦ ?_
  rcases mem_iUnion₂.mp ((θ.dom_quotientWeakAction c hc a) ▸ h₂) with ⟨s, rfl, hσ⟩
  exact (hact s σ hσ h₁).trans (θ.act_quotientWeakAction c hc s hσ h₂).symm

/-- Upgrade of `θ.quotientWeakAction c hc` to a `PartialAction c.Quotient X` whenever quotient
domains are monotone with respect to `NaturalLE`. -/
noncomputable def quotientPartialAction (c : Con S) (hc : c.IsIdempotentPure)
    (hdom_mono : ∀ ⦃a b : c.Quotient⦄, NaturalLE a b →
      (θ.quotientWeakAction c hc).dom a ⊆ (θ.quotientWeakAction c hc).dom b) :
    PartialAction c.Quotient X where
  toWeakPartialAction := θ.quotientWeakAction c hc
  mono' _ _ hab :=
    ((θ.quotientWeakAction c hc).naturalLE_toMap_iff_dom_subset hab).mpr (hdom_mono hab)
@[simp, grind =] lemma toWeakPartialAction_quotientPartialAction (c : Con S)
    (hc : c.IsIdempotentPure)
    (hdom_mono : ∀ ⦃a b : c.Quotient⦄, NaturalLE a b →
      (θ.quotientWeakAction c hc).dom a ⊆ (θ.quotientWeakAction c hc).dom b) :
    (θ.quotientPartialAction c hc hdom_mono).toWeakPartialAction =
      θ.quotientWeakAction c hc := rfl

/-- **Unconditional maximal group quotient partial action**: when $S$ is an $E$-unitary nonempty
inverse semigroup, `θ` descends unconditionally to a `PartialAction (MaxGroupQuotient S) X`. -/
noncomputable def maxGroupQuotientAction (hE : Semigroup.IsEUnitary S) [Nonempty S] :
    PartialAction (MaxGroupQuotient S) X :=
  θ.quotientPartialAction (minGroupCon S) ((isIdempotentPure_minGroupCon_iff S).mpr hE)
    fun _ _ hab ↦ by obtain rfl := MaxGroupQuotient.naturalLE_iff_eq.mp hab; exact Subset.rfl
@[simp, grind =] theorem im_maxGroupQuotientAction (hE : Semigroup.IsEUnitary S) [Nonempty S]
    (g : MaxGroupQuotient S) :
    (θ.maxGroupQuotientAction hE).im g = ⋃ (s : S) (_ : mkMaxGroupQuotient s = g), θ.im s :=
  θ.im_quotientWeakAction (minGroupCon S) ((isIdempotentPure_minGroupCon_iff S).mpr hE) g
@[simp, grind =] theorem dom_maxGroupQuotientAction (hE : Semigroup.IsEUnitary S) [Nonempty S]
    (g : MaxGroupQuotient S) :
    (θ.maxGroupQuotientAction hE).dom g = ⋃ (s : S) (_ : mkMaxGroupQuotient s = g), θ.dom s :=
  θ.dom_quotientWeakAction (minGroupCon S) ((isIdempotentPure_minGroupCon_iff S).mpr hE) g
theorem mem_dom_maxGroupQuotientAction_of_mem_dom (hE : Semigroup.IsEUnitary S) [Nonempty S]
    {s : S} {σ : X} (hσ : σ ∈ θ.dom s) :
    σ ∈ (θ.maxGroupQuotientAction hE).dom (mkMaxGroupQuotient s) :=
  θ.mem_dom_quotientWeakAction_of_mem_dom (minGroupCon S)
    ((isIdempotentPure_minGroupCon_iff S).mpr hE) hσ
theorem act_maxGroupQuotientAction (hE : Semigroup.IsEUnitary S) [Nonempty S] (s : S) {σ : X}
    (hσ : σ ∈ θ.dom s)
    (hσ' : σ ∈ (θ.maxGroupQuotientAction hE).dom (mkMaxGroupQuotient s) :=
      θ.mem_dom_maxGroupQuotientAction_of_mem_dom hE hσ) :
    (θ.maxGroupQuotientAction hE).act (mkMaxGroupQuotient s) σ hσ' = θ.act s σ hσ :=
  θ.act_quotientWeakAction (minGroupCon S) ((isIdempotentPure_minGroupCon_iff S).mpr hE) s hσ hσ'

/-- For an $E$-unitary nonempty inverse semigroup $S$, `mkMaxGroupQuotient` induces a bijection
`θ.ApplicableQuot σ ≃ (θ.maxGroupQuotientAction hE).applicable σ`. -/
noncomputable def applicableQuotEquivMaxGroupApplicable (hE : Semigroup.IsEUnitary S) [Nonempty S]
    (σ : X) : θ.ApplicableQuot σ ≃ (θ.maxGroupQuotientAction hE).applicable σ :=
  Equiv.ofBijective
    (Quotient.lift
      (fun s : θ.applicable σ ↦
        ⟨mkMaxGroupQuotient s.1, θ.mem_dom_maxGroupQuotientAction_of_mem_dom hE s.2⟩)
      fun s t hst ↦ Subtype.ext <|
        (mkMaxGroupQuotient_eq_iff (x := s.1) (y := t.1)).mpr (θ.applicableRel_imp_minGroupCon hst))
    ⟨Quotient.ind₂ fun s t h ↦ Quotient.sound <|
        (θ.minGroupCon_iff_applicableRel hE).mp
          ((mkMaxGroupQuotient_eq_iff (x := s.1) (y := t.1)).mp (congrArg Subtype.val h)),
      fun ⟨g, hg⟩ ↦ by
        have hg' : σ ∈ ⋃ (s : S) (_ : mkMaxGroupQuotient s = g), θ.dom s := by
          rwa [← θ.dom_maxGroupQuotientAction hE g]
        rcases mem_iUnion₂.mp hg' with ⟨s, hs, hσs⟩
        exact ⟨θ.applicableQuotMk σ ⟨s, hσs⟩, Subtype.ext hs⟩⟩
@[simp, grind =] lemma applicableQuotEquivMaxGroupApplicable_mk (hE : Semigroup.IsEUnitary S)
    [Nonempty S] (σ : X) (s : θ.applicable σ) :
    θ.applicableQuotEquivMaxGroupApplicable hE σ (θ.applicableQuotMk σ s) =
      ⟨mkMaxGroupQuotient s.1, θ.mem_dom_maxGroupQuotientAction_of_mem_dom hE s.2⟩ := rfl

end KhrypchenkoQuotient

end WeakPartialAction

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

open Set

/-- Trivial genuine action of a nonempty inverse semigroup $S$ on $X$, sending every $s \in S$ to
the global identity `1 : (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ`. -/
def GenuineAction.trivial (S X : Type*) [InverseSemigroup S] [Nonempty S] [TopologicalSpace X] :
    GenuineAction S X :=
  GenuineAction.ofOpenPartialHomeomorph (fun _ : S ↦ OpenPartialHomeomorph.refl X)
    (fun _ _ _ ↦ by simp only [OpenPartialHomeomorph.refl_source, mem_univ, and_self])
    (fun _ _ ⦃_⦄ _ _ ↦ rfl)
    (eq_univ_of_forall fun y ↦
      let s₀ : S := Classical.arbitrary S
      mem_iUnion.mpr ⟨star s₀ * s₀,
        mem_iUnion.mpr ⟨star_mul_self_mem_idempotents s₀, mem_univ y⟩⟩)
@[simp, grind =] theorem GenuineAction.dom_trivial {S X : Type*} [InverseSemigroup S] [Nonempty S]
    [TopologicalSpace X] (s : S) :
    (GenuineAction.trivial S X).toPartialAction.dom s = Set.univ :=
  GenuineAction.dom_ofOpenPartialHomeomorph _ _ _ _ s

/-- Open partial homeomorphism on discrete `ℕ` associated with `(m, n) : Semigroup.BicyclicMonoid`,
mapping `{x : ℕ | n ≤ x}` onto `{y : ℕ | m ≤ y}` via `x ↦ x - n + m` (guarded by `n ≤ x`). -/
def bicyclicShift (s : Semigroup.BicyclicMonoid) : OpenPartialHomeomorph ℕ ℕ where
  toFun x := if s.right ≤ x then x - s.right + s.left else 0
  invFun y := if s.left ≤ y then y - s.left + s.right else 0
  source := {x : ℕ | s.right ≤ x}
  target := {y : ℕ | s.left ≤ y}
  map_source' x hx := by
    simp only [mem_ofPred_eq] at hx ⊢; simp only [hx, ↓reduceIte]; omega
  map_target' y hy := by
    simp only [mem_ofPred_eq] at hy ⊢; simp only [hy, ↓reduceIte]; omega
  left_inv' x hx := by
    simp only [mem_ofPred_eq] at hx
    have hy : s.left ≤ x - s.right + s.left := by omega
    simp only [hx, hy, ↓reduceIte]; omega
  right_inv' y hy := by
    simp only [mem_ofPred_eq] at hy
    have hx : s.right ≤ y - s.left + s.right := by omega
    simp only [hy, hx, ↓reduceIte]; omega
  open_source := isOpen_discrete _
  open_target := isOpen_discrete _
  continuousOn_toFun := continuous_of_discreteTopology.continuousOn
  continuousOn_invFun := continuous_of_discreteTopology.continuousOn
@[simp] lemma bicyclicShift_source (s : Semigroup.BicyclicMonoid) :
    (bicyclicShift s).source = {x : ℕ | s.right ≤ x} := rfl
@[simp] lemma bicyclicShift_target (s : Semigroup.BicyclicMonoid) :
    (bicyclicShift s).target = {y : ℕ | s.left ≤ y} := rfl
@[simp] lemma bicyclicShift_apply (s : Semigroup.BicyclicMonoid) (x : ℕ) :
    bicyclicShift s x = if s.right ≤ x then x - s.right + s.left else 0 := rfl

lemma bicyclicShift_mul_source (s t : Semigroup.BicyclicMonoid) (x : ℕ) :
    x ∈ (bicyclicShift (s * t)).source ↔
      x ∈ (bicyclicShift t).source ∧ bicyclicShift t x ∈ (bicyclicShift s).source := by
  rcases s with ⟨a, b⟩; rcases t with ⟨c, d⟩
  simp only [bicyclicShift_source, mem_ofPred_eq, bicyclicShift_apply,
    Semigroup.BicyclicMonoid.mul_mk_eq_max]
  rcases le_total b c with hbc | hcb
  · rw [max_eq_right hbc, Nat.add_sub_cancel]
    refine ⟨fun hd ↦ ⟨hd, ?_⟩, fun ⟨hd, _⟩ ↦ hd⟩
    simp only [hd, ↓reduceIte]; omega
  · rw [max_eq_left hcb]
    by_cases hd : d ≤ x
    · simp only [hd, ↓reduceIte, true_and]; omega
    · simp only [hd, false_and, iff_false]; omega

lemma bicyclicShift_mul_apply (s t : Semigroup.BicyclicMonoid) ⦃x : ℕ⦄
    (hx : x ∈ (bicyclicShift t).source) (htx : bicyclicShift t x ∈ (bicyclicShift s).source) :
    bicyclicShift (s * t) x = bicyclicShift s (bicyclicShift t x) := by
  have hst : x ∈ (bicyclicShift (s * t)).source := (bicyclicShift_mul_source s t x).mpr ⟨hx, htx⟩
  rcases s with ⟨a, b⟩; rcases t with ⟨c, d⟩
  simp only [bicyclicShift_source, mem_ofPred_eq, bicyclicShift_apply] at hx htx hst ⊢
  simp only [hx, hst, ↓reduceIte] at htx ⊢
  simp only [htx, ↓reduceIte, Semigroup.BicyclicMonoid.mul_mk_eq_max]
  rcases le_total b c with hbc | hcb
  · rw [max_eq_right hbc]; omega
  · rw [max_eq_left hcb]; omega

/-- Canonical faithful `GenuineAction` of `Semigroup.BicyclicMonoid` on `ℕ`, where `(m, n)` maps
`{x : ℕ | n ≤ x}` to `{y : ℕ | m ≤ y}` via `x ↦ x - n + m`. -/
def bicyclicGenuineAction : GenuineAction Semigroup.BicyclicMonoid ℕ :=
  GenuineAction.ofOpenPartialHomeomorph bicyclicShift
    bicyclicShift_mul_source bicyclicShift_mul_apply
    (eq_univ_of_forall fun x ↦
      mem_iUnion.mpr ⟨Semigroup.BicyclicMonoid.idem 0,
        mem_iUnion.mpr ⟨Semigroup.BicyclicMonoid.idem_mem_idempotents 0, Nat.zero_le x⟩⟩)

@[simp, grind =] theorem dom_bicyclicGenuineAction (s : Semigroup.BicyclicMonoid) :
    bicyclicGenuineAction.toPartialAction.dom s = {x : ℕ | s.right ≤ x} :=
  GenuineAction.dom_ofOpenPartialHomeomorph _ _ _ _ s
@[simp, grind =] theorem im_bicyclicGenuineAction (s : Semigroup.BicyclicMonoid) :
    bicyclicGenuineAction.toPartialAction.im s = {y : ℕ | s.left ≤ y} :=
  GenuineAction.im_ofOpenPartialHomeomorph _ _ _ _ s
/-- Guarded pointwise evaluation of `bicyclicGenuineAction` on `x ∈ {z : ℕ | s.right ≤ z}`. -/
@[simp, grind =] theorem act_bicyclicGenuineAction (s : Semigroup.BicyclicMonoid) {x : ℕ}
    (hx : x ∈ bicyclicGenuineAction.toPartialAction.dom s) :
    bicyclicGenuineAction.toPartialAction.act s x hx = x - s.right + s.left := by
  have hx' : s.right ≤ x := by rwa [dom_bicyclicGenuineAction, mem_ofPred_eq] at hx
  refine (GenuineAction.act_ofOpenPartialHomeomorph bicyclicShift _ _ _ s hx).trans ?_
  simp only [bicyclicShift_apply, hx', ↓reduceIte]

/-- The canonical shift action `bicyclicGenuineAction` of `Semigroup.BicyclicMonoid` on `ℕ` is
faithful (`Function.Injective bicyclicGenuineAction.toMulHom`). -/
theorem bicyclicGenuineAction_injective : Function.Injective bicyclicGenuineAction.toMulHom := by
  rw [Semigroup.bicyclic_mulHom_injective_iff]
  intro h
  have hdom : bicyclicGenuineAction.toPartialAction.dom ⟨1, 1⟩ =
      bicyclicGenuineAction.toPartialAction.dom ⟨0, 0⟩ :=
    congrArg (fun f : (PaperLib.OpenPartialHomeo ℕ)ᵐᵒᵖ ↦ f.unop.graph.dom) h
  have h0 : (0 : ℕ) ∈ bicyclicGenuineAction.toPartialAction.dom ⟨0, 0⟩ := by
    rw [dom_bicyclicGenuineAction, mem_ofPred_eq]
  rw [← hdom, dom_bicyclicGenuineAction, mem_ofPred_eq] at h0
  exact Nat.not_succ_le_zero 0 h0

/-- `bicyclicGenuineAction` is distinct from `GenuineAction.trivial`. -/
theorem bicyclicGenuineAction_ne_trivial :
    bicyclicGenuineAction ≠ GenuineAction.trivial Semigroup.BicyclicMonoid ℕ := by
  intro h
  have hdom : bicyclicGenuineAction.toPartialAction.dom Semigroup.BicyclicMonoid.p =
      (GenuineAction.trivial Semigroup.BicyclicMonoid ℕ).toPartialAction.dom
        Semigroup.BicyclicMonoid.p :=
    congrArg (fun θ ↦ θ.toPartialAction.dom Semigroup.BicyclicMonoid.p) h
  have h0 : (0 : ℕ) ∈ (GenuineAction.trivial Semigroup.BicyclicMonoid ℕ).toPartialAction.dom
      Semigroup.BicyclicMonoid.p := by
    rw [GenuineAction.dom_trivial]; exact mem_univ 0
  rw [← hdom, dom_bicyclicGenuineAction, mem_ofPred_eq, Semigroup.BicyclicMonoid.p_right] at h0
  exact Nat.not_succ_le_zero 0 h0

/-- `GenuineAction Semigroup.BicyclicMonoid ℕ` is nontrivial. -/
instance instNontrivialGenuineActionBicyclicNat :
    Nontrivial (GenuineAction Semigroup.BicyclicMonoid ℕ) :=
  ⟨⟨bicyclicGenuineAction, GenuineAction.trivial _ _, bicyclicGenuineAction_ne_trivial⟩⟩
/-- `PartialAction Semigroup.BicyclicMonoid ℕ` is nontrivial. -/
instance instNontrivialPartialActionBicyclicNat :
    Nontrivial (PartialAction Semigroup.BicyclicMonoid ℕ) :=
  ⟨⟨bicyclicGenuineAction.toPartialAction, (GenuineAction.trivial _ _).toPartialAction,
    fun h ↦ bicyclicGenuineAction_ne_trivial (GenuineAction.toPartialAction_injective h)⟩⟩
/-- `WeakPartialAction Semigroup.BicyclicMonoid ℕ` is nontrivial. -/
instance instNontrivialWeakPartialActionBicyclicNat :
    Nontrivial (WeakPartialAction Semigroup.BicyclicMonoid ℕ) :=
  ⟨⟨bicyclicGenuineAction.toWeakPartialAction, (GenuineAction.trivial _ _).toWeakPartialAction,
    fun h ↦ bicyclicGenuineAction_ne_trivial (GenuineAction.toWeakPartialAction_injective h)⟩⟩

end NontrivialWitnesses

end InverseSemigroup
