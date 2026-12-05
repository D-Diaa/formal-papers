module

public import PaperLib.Topology.EtaleGroupoid.Bisection
public import PaperLib.Topology.EtaleGroupoid.PartialAction

/-!
# Bisection Genuine Actions and the Étale Groupoid of Germs

This module bridges continuous actions of étale topological groupoids with topological inverse
semigroup actions in both directions:

1. **Bundled bisection `GenuineAction` (`CategoryTheory.TopologicalGroupoidAction`)**: for any
   continuous action $\kappa$ of an étale topological groupoid `X` on `S`, `κ.bisectionMulHom`
   packages into `TopologicalGroupoidAction.bisectionGenuineAction` whose domains, images,
   pointwise evaluations, orbit relation, orbits, and invariant subsets match those of $\kappa$.
2. **Action domain and algebraic germ calculus (`InverseSemigroup.WeakPartialAction`)**: for any
   weak topological partial action $\theta$ of an inverse semigroup `S` on `X`, we define
   `ActionDom` ($\mathcal{S} \mathbin{\square} X$), `actionAnchor` ($\Theta$), `GermRel`, and
   `GermSpace`, prove $E$-unitary independence (`germRel_iff_minGroupCon`) and group triviality
   (`germRel_ofGroup_iff`), and establish `germSource`, `germTarget`, `germAnchor`, `germUnit`,
   `germInv`, and `germComp` with full groupoid laws.
3. **Étale topological groupoid of germs (`InverseSemigroup.GermGroupoid`)**: for
   `θ : PartialAction S X`, basic germ neighborhoods `basicGermSet s U` form a
   `TopologicalSpace.IsTopologicalBasis` on `θ.GermSpace`, equipping `GermGroupoid θ` with
   `TauCeti.IsTopologicalGroupoid` and `CategoryTheory.IsEtaleCategory` instances whose unit-space
   action recovers `θ.OrbitRel` and `θ.IsInvariant`, illustrated on `bicyclicGenuineAction`.

## Main declarations

- `TopologicalGroupoidAction.bisectionGenuineAction`, `bisectionGenuineAction_dom`,
  `bisectionGenuineAction_im`, `bisectionGenuineAction_act`, `bisectionGenuineAction_orbit`,
  `bisectionGenuineAction_isInvariant_iff`.
- `WeakPartialAction.ActionDom`, `WeakPartialAction.actionAnchor`, `WeakPartialAction.GermRel`,
  `WeakPartialAction.GermSpace`, `WeakPartialAction.germMk`,
  `WeakPartialAction.germRel_iff_minGroupCon`, `WeakPartialAction.germRel_ofGroup_iff`,
  `WeakPartialAction.germSource`, `WeakPartialAction.germTarget`, `WeakPartialAction.germAnchor`,
  `WeakPartialAction.germUnit`, `WeakPartialAction.germInv`, `WeakPartialAction.germComp`.
- `InverseSemigroup.GermGroupoid`, `GermGroupoid.totalEquiv`, `GermGroupoid.totalHomeomorph`,
  `PartialAction.isTopologicalBasis_germBasis`,
  `InverseSemigroup.instIsTopologicalGroupoidGermGroupoid`,
  `InverseSemigroup.instIsEtaleCategoryGermGroupoid`, `GermGroupoid.unitSpaceAction_orbitRel_iff`,
  `GermGroupoid.unitSpaceAction_isInvariant_preimage_iff`.
-/

@[expose] public section

open CategoryTheory Set Topology

namespace CategoryTheory.TopologicalGroupoidAction

section BisectionGenuineAction
variable {X S : Type*} [Category X] [IsGroupoid X] [TopologicalSpace X]
  [TopologicalSpace (Quiver.Total X)] [TauCeti.IsTopologicalGroupoid X] [IsEtaleCategory X]
  [TopologicalSpace S]

/-- Genuine inverse-semigroup action of `Bisection X` on `S` induced by a continuous étale groupoid
action `κ`, wrapping `κ.bisectionMulHom`. -/
noncomputable def bisectionGenuineAction (κ : TopologicalGroupoidAction X S) :
    InverseSemigroup.GenuineAction (Bisection X) S where
  toMulHom := κ.bisectionMulHom.toMulHom
  iUnion_im_idempotents' := eq_univ_of_forall fun σ ↦
    mem_iUnion.mpr ⟨1, mem_iUnion.mpr
      ⟨by rw [InverseSemigroup.mem_idempotents_iff, mul_one], by
        change σ ∈ ((κ.bisectionMulHom 1).unop).graph.cod
        rw [κ.bisectionMulHom_apply, κ.bisectionOph_one, MulOpposite.unop_one,
          PaperLib.OpenPartialHomeo.graph_one]
        exact ⟨σ, rfl⟩⟩⟩

@[simp, grind =] theorem bisectionGenuineAction_toMulHom (κ : TopologicalGroupoidAction X S) :
    κ.bisectionGenuineAction.toMulHom = κ.bisectionMulHom.toMulHom := rfl

@[simp, grind =] theorem bisectionGenuineAction_dom (κ : TopologicalGroupoidAction X S)
    (A : Bisection X) :
    (κ.bisectionGenuineAction.toWeakPartialAction).dom A = κ.anchor ⁻¹' A.sourceDom :=
  PaperLib.OpenPartialHomeomorph.graph_dom (κ.bisectionPartialHomeomorph A)

@[simp, grind =] theorem bisectionGenuineAction_im (κ : TopologicalGroupoidAction X S)
    (A : Bisection X) :
    (κ.bisectionGenuineAction.toWeakPartialAction).im A = κ.anchor ⁻¹' A.targetDom :=
  PaperLib.OpenPartialHomeomorph.graph_cod (κ.bisectionPartialHomeomorph A)

@[simp, grind =] theorem bisectionGenuineAction_act (κ : TopologicalGroupoidAction X S)
    (A : Bisection X) (σ : S)
    (hσ : σ ∈ (κ.bisectionGenuineAction.toWeakPartialAction).dom A) :
    (κ.bisectionGenuineAction.toWeakPartialAction).act A σ hσ =
      κ.smul (A.arrowAt (κ.anchor σ)
        ((Set.ext_iff.mp (κ.bisectionGenuineAction_dom A) σ).mp hσ)) σ (A.arrowAt_left _) := by
  have hσ' : κ.anchor σ ∈ A.sourceDom :=
    (Set.ext_iff.mp (κ.bisectionGenuineAction_dom A) σ).mp hσ
  refine ((κ.bisectionGenuineAction.toWeakPartialAction).act_eq_iff_mem_rel hσ).mpr ?_
  change (σ, _) ∈ PaperLib.OpenPartialHomeomorph.graph (κ.bisectionPartialHomeomorph A)
  exact ⟨hσ', κ.bisectionPartialHomeomorph_apply A hσ'⟩

/-- Orbit equivalence of `κ.bisectionGenuineAction` coincides with `κ.OrbitRel`. -/
@[grind =] theorem bisectionGenuineAction_orbitRel_iff (κ : TopologicalGroupoidAction X S)
    {σ τ : S} :
    (κ.bisectionGenuineAction.toWeakPartialAction).OrbitRel σ τ ↔ κ.OrbitRel σ τ := by
  rw [InverseSemigroup.WeakPartialAction.orbitRel_iff,
    κ.orbitRel_iff_exists_bisectionPartialHomeomorph]
  refine ⟨fun ⟨A, hσ, hact⟩ ↦ ?_, fun ⟨A, hσ, hact⟩ ↦ ?_⟩
  · have hσ' : κ.anchor σ ∈ A.sourceDom :=
      (Set.ext_iff.mp (κ.bisectionGenuineAction_dom A) σ).mp hσ
    exact ⟨A, hσ', (κ.bisectionPartialHomeomorph_apply A hσ').trans
      ((κ.bisectionGenuineAction_act A σ hσ).symm.trans hact)⟩
  · have hσ' : σ ∈ (κ.bisectionGenuineAction.toWeakPartialAction).dom A :=
      (Set.ext_iff.mp (κ.bisectionGenuineAction_dom A) σ).mpr hσ
    exact ⟨A, hσ', (κ.bisectionGenuineAction_act A σ hσ').trans
      ((κ.bisectionPartialHomeomorph_apply A hσ).symm.trans hact)⟩

@[simp, grind =] theorem bisectionGenuineAction_orbit (κ : TopologicalGroupoidAction X S)
    (σ : S) : (κ.bisectionGenuineAction.toWeakPartialAction).orbit σ = κ.orbit σ :=
  Set.ext fun _ ↦ κ.bisectionGenuineAction_orbitRel_iff

/-- Subset invariance under `κ.bisectionGenuineAction` coincides with `κ.IsInvariant`. -/
@[grind =] theorem bisectionGenuineAction_isInvariant_iff (κ : TopologicalGroupoidAction X S)
    {M : Set S} :
    (κ.bisectionGenuineAction.toWeakPartialAction).IsInvariant M ↔ κ.IsInvariant M := by
  rw [InverseSemigroup.WeakPartialAction.isInvariant_iff_forall_orbitRel,
    κ.isInvariant_iff_orbitRel]
  simp only [κ.bisectionGenuineAction_orbitRel_iff]
end BisectionGenuineAction

end CategoryTheory.TopologicalGroupoidAction

namespace InverseSemigroup

namespace WeakPartialAction

section AlgebraicGerms
variable {S X : Type*} [InverseSemigroup S] [TopologicalSpace X]

/-- Action domain $\mathcal{S} \mathbin{\square} X = \{(s, \sigma) \in S \times X \mid
\sigma \in \mathrm{dom}(\theta_s)\}$ of a weak partial action. -/
def ActionDom (θ : WeakPartialAction S X) : Type _ := {p : S × X // p.2 ∈ θ.dom p.1}

/-- Semigroup coordinate $s \in S$ of $p \in \mathcal{S} \mathbin{\square} X$. -/
def ActionDom.fst {θ : WeakPartialAction S X} (p : θ.ActionDom) : S := p.1.1

/-- Space coordinate $\sigma \in X$ of $p \in \mathcal{S} \mathbin{\square} X$. -/
def ActionDom.snd {θ : WeakPartialAction S X} (p : θ.ActionDom) : X := p.1.2

/-- Proof that `p.snd ∈ θ.dom p.fst` for `p : θ.ActionDom`. -/
theorem ActionDom.snd_mem_dom {θ : WeakPartialAction S X} (p : θ.ActionDom) :
    p.snd ∈ θ.dom p.fst := p.2

/-- Underlying pair in $S \times X$ of $p \in \mathcal{S} \mathbin{\square} X$. -/
def ActionDom.toProd {θ : WeakPartialAction S X} (p : θ.ActionDom) : S × X := p.1

@[simp, grind =] theorem ActionDom.fst_mk {θ : WeakPartialAction S X} (s : S) (σ : X)
    (h : σ ∈ θ.dom s) : ActionDom.fst (θ := θ) ⟨(s, σ), h⟩ = s := rfl

@[simp, grind =] theorem ActionDom.snd_mk {θ : WeakPartialAction S X} (s : S) (σ : X)
    (h : σ ∈ θ.dom s) : ActionDom.snd (θ := θ) ⟨(s, σ), h⟩ = σ := rfl

@[simp, grind =] theorem ActionDom.toProd_mk {θ : WeakPartialAction S X} (s : S) (σ : X)
    (h : σ ∈ θ.dom s) : ActionDom.toProd (θ := θ) ⟨(s, σ), h⟩ = (s, σ) := rfl

/-- Action anchor map $\Theta(s, \sigma) = (\theta_s(\sigma), \sigma)$ on
$\mathcal{S} \mathbin{\square} X$. -/
noncomputable def actionAnchor (θ : WeakPartialAction S X) (p : θ.ActionDom) : X × X :=
  (θ.act p.1.1 p.1.2 p.2, p.1.2)

theorem actionAnchor_def (θ : WeakPartialAction S X) (p : θ.ActionDom) :
    θ.actionAnchor p = (θ.act p.1.1 p.1.2 p.2, p.1.2) := rfl

@[simp, grind =] theorem actionAnchor_mk (θ : WeakPartialAction S X) (s : S) (σ : X)
    (h : σ ∈ θ.dom s) : θ.actionAnchor ⟨(s, σ), h⟩ = (θ.act s σ h, σ) := rfl

/-- Germ equivalence relation $(s, \sigma) \rightleftharpoons_\theta (t, \tau)$ on `θ.ActionDom`:
$\sigma = \tau$ and there exists $r \in S\{\theta, \sigma\}$ with $r \le s, t$. -/
def GermRel (θ : WeakPartialAction S X) (p q : θ.ActionDom) : Prop :=
  p.1.2 = q.1.2 ∧ ∃ r : S, p.1.2 ∈ θ.dom r ∧ NaturalLE r p.1.1 ∧ NaturalLE r q.1.1

theorem germRel_def (θ : WeakPartialAction S X) (p q : θ.ActionDom) :
    θ.GermRel p q =
      (p.1.2 = q.1.2 ∧ ∃ r : S, p.1.2 ∈ θ.dom r ∧ NaturalLE r p.1.1 ∧ NaturalLE r q.1.1) := rfl

@[simp, grind =] theorem germRel_iff {θ : WeakPartialAction S X} {p q : θ.ActionDom} :
    θ.GermRel p q ↔
      p.1.2 = q.1.2 ∧ ∃ r : S, p.1.2 ∈ θ.dom r ∧ NaturalLE r p.1.1 ∧ NaturalLE r q.1.1 := Iff.rfl

/-- Equivalence between `θ.GermRel` on `θ.ActionDom` and fiberwise `θ.ApplicableRel`. -/
theorem germRel_iff_applicableRel (θ : WeakPartialAction S X) {p q : θ.ActionDom} :
    θ.GermRel p q ↔
      ∃ h : p.1.2 = q.1.2, θ.ApplicableRel p.1.2 ⟨p.1.1, p.2⟩ ⟨q.1.1, h.symm ▸ q.2⟩ :=
  ⟨fun ⟨h, r, hr, hrp, hrq⟩ ↦ ⟨h, ⟨r, hr⟩, hrp, hrq⟩,
    fun ⟨h, ⟨r, hr⟩, hrp, hrq⟩ ↦ ⟨h, r, hr, hrp, hrq⟩⟩

/-- Reflexivity of `GermRel`. -/
@[refl] theorem GermRel.refl {θ : WeakPartialAction S X} (p : θ.ActionDom) : θ.GermRel p p :=
  ⟨rfl, p.1.1, p.2, NaturalLE.refl p.1.1, NaturalLE.refl p.1.1⟩

/-- Symmetry of `GermRel`. -/
@[symm] theorem GermRel.symm {θ : WeakPartialAction S X} {p q : θ.ActionDom}
    (h : θ.GermRel p q) : θ.GermRel q p :=
  let ⟨hpq, r, hr, hrp, hrq⟩ := h; ⟨hpq.symm, r, hpq ▸ hr, hrq, hrp⟩

/-- Transitivity of `GermRel` via `ApplicableRel.trans`. -/
theorem GermRel.trans {θ : WeakPartialAction S X} {p q u : θ.ActionDom}
    (h₁ : θ.GermRel p q) (h₂ : θ.GermRel q u) : θ.GermRel p u := by
  rcases (θ.germRel_iff_applicableRel).mp h₁ with ⟨h₁eq, hap₁⟩
  rcases (θ.germRel_iff_applicableRel).mp h₂ with ⟨h₂eq, hap₂⟩
  rcases p with ⟨⟨s, σ⟩, hs⟩; rcases q with ⟨⟨t, τ⟩, ht⟩; rcases u with ⟨⟨w, υ⟩, hw⟩
  dsimp only at h₁eq h₂eq hap₁ hap₂; subst h₁eq h₂eq
  exact (θ.germRel_iff_applicableRel).mpr ⟨rfl, hap₁.trans hap₂⟩

/-- `θ.GermRel` is an equivalence relation on `θ.ActionDom`. -/
theorem germRel_equivalence (θ : WeakPartialAction S X) : _root_.Equivalence θ.GermRel :=
  ⟨GermRel.refl, GermRel.symm, GermRel.trans⟩

/-- Germ setoid on `θ.ActionDom`. -/
def germSetoid (θ : WeakPartialAction S X) : Setoid θ.ActionDom :=
  ⟨θ.GermRel, θ.germRel_equivalence⟩

/-- Total germ space $S \triangleright_\theta X = (\mathcal{S} \mathbin{\square} X) /
{\rightleftharpoons_\theta}$. -/
abbrev GermSpace (θ : WeakPartialAction S X) : Type _ := Quotient θ.germSetoid

/-- Germ class $\langle s, \sigma \rangle \in S \triangleright_\theta X$ of $(s, \sigma) \in
\mathcal{S} \mathbin{\square} X$. -/
def germMk (θ : WeakPartialAction S X) (s : S) (σ : X) (hσ : σ ∈ θ.dom s) : θ.GermSpace :=
  Quotient.mk θ.germSetoid ⟨(s, σ), hσ⟩

theorem germMk_def (θ : WeakPartialAction S X) (s : S) (σ : X) (hσ : σ ∈ θ.dom s) :
    θ.germMk s σ hσ = Quotient.mk θ.germSetoid ⟨(s, σ), hσ⟩ := rfl

/-- Every germ in `θ.GermSpace` is represented by some `(s, σ, hσ)`. -/
theorem germMk_surjective (θ : WeakPartialAction S X) (g : θ.GermSpace) :
    ∃ (s : S) (σ : X) (hσ : σ ∈ θ.dom s), θ.germMk s σ hσ = g :=
  let ⟨⟨⟨s, σ⟩, hσ⟩, hg⟩ := Quotient.exists_rep g; ⟨s, σ, hσ, hg⟩

@[simp, grind =] theorem germMk_eq_germMk_iff {θ : WeakPartialAction S X} {s t : S} {σ τ : X}
    {hs : σ ∈ θ.dom s} {ht : τ ∈ θ.dom t} :
    θ.germMk s σ hs = θ.germMk t τ ht ↔
      σ = τ ∧ ∃ r : S, σ ∈ θ.dom r ∧ NaturalLE r s ∧ NaturalLE r t := Quotient.eq

/-- Comparable elements with a common domain point define the same germ. -/
theorem germMk_eq_of_naturalLE (θ : WeakPartialAction S X) {r s : S} (hrs : NaturalLE r s)
    {σ : X} (hr : σ ∈ θ.dom r) (hs : σ ∈ θ.dom s) : θ.germMk r σ hr = θ.germMk s σ hs :=
  germMk_eq_germMk_iff.mpr ⟨rfl, r, hr, NaturalLE.refl r, hrs⟩

/-- **$E$-unitary independence of `GermRel`**: when $S$ is $E$-unitary, `θ.GermRel p q` depends on
$S$ solely through `minGroupCon S`. -/
theorem germRel_iff_minGroupCon (θ : WeakPartialAction S X) (hE : Semigroup.IsEUnitary S)
    {p q : θ.ActionDom} :
    θ.GermRel p q ↔ p.1.2 = q.1.2 ∧ minGroupCon S p.1.1 q.1.1 := by
  refine ⟨fun ⟨h, r, _, hrp, hrq⟩ ↦ ⟨h, minGroupCon_iff_exists_naturalLE.mpr ⟨r, hrp, hrq⟩⟩,
    fun ⟨h, hmin⟩ ↦ ?_⟩
  rcases p with ⟨⟨s, σ⟩, hs⟩; rcases q with ⟨⟨t, τ⟩, ht⟩; dsimp only at h hmin; subst h
  exact (θ.germRel_iff_applicableRel).mpr
    ⟨rfl, (θ.minGroupCon_iff_applicableRel hE (s := ⟨s, hs⟩) (t := ⟨t, ht⟩)).mp hmin⟩

attribute [local instance] InverseSemigroup.ofGroup in
/-- **Group germ triviality**: for any group $G$ equipped with `InverseSemigroup.ofGroup G`,
`θ.GermRel` is equality on `θ.ActionDom`. -/
theorem germRel_ofGroup_iff {G Y : Type*} [Group G] [TopologicalSpace Y]
    (θ : WeakPartialAction G Y) {p q : θ.ActionDom} :
    θ.GermRel p q ↔ p = q := by
  rw [germRel_iff]; simp only [naturalLE_ofGroup_iff]
  exact ⟨fun ⟨h2, r, _, hrp, hrq⟩ ↦ Subtype.ext (Prod.ext (hrp.symm.trans hrq) h2),
    fun h ↦ h ▸ ⟨rfl, p.1.1, p.2, rfl, rfl⟩⟩

/-- Germ source map $\mathfrak{d}(\langle s, \sigma \rangle) = \sigma$. -/
def germSource (θ : WeakPartialAction S X) : θ.GermSpace → X :=
  Quotient.lift (fun p : θ.ActionDom ↦ p.1.2) fun _ _ h ↦ h.1

@[simp, grind =] theorem germSource_mk (θ : WeakPartialAction S X) (s : S) (σ : X)
    (hσ : σ ∈ θ.dom s) : θ.germSource (θ.germMk s σ hσ) = σ := rfl

/-- Germ target map $\mathfrak{r}(\langle s, \sigma \rangle) = \theta_s(\sigma)$. -/
noncomputable def germTarget (θ : WeakPartialAction S X) : θ.GermSpace → X :=
  Quotient.lift (fun p : θ.ActionDom ↦ θ.act p.1.1 p.1.2 p.2) fun p q ⟨h, r, hr, hrp, hrq⟩ ↦ by
    rcases p with ⟨⟨s, σ⟩, hs⟩; rcases q with ⟨⟨t, τ⟩, ht⟩; dsimp only at h hr hrp hrq ⊢; subst h
    exact (θ.act_eq_of_naturalLE hrp hr hs).symm.trans (θ.act_eq_of_naturalLE hrq hr ht)

@[simp, grind =] theorem germTarget_mk (θ : WeakPartialAction S X) (s : S) (σ : X)
    (hσ : σ ∈ θ.dom s) : θ.germTarget (θ.germMk s σ hσ) = θ.act s σ hσ := rfl

/-- Germ anchor map $\widehat{\Theta}(\langle s, \sigma \rangle) = (\theta_s(\sigma), \sigma)$. -/
noncomputable def germAnchor (θ : WeakPartialAction S X) (g : θ.GermSpace) : X × X :=
  (θ.germTarget g, θ.germSource g)

theorem germAnchor_def (θ : WeakPartialAction S X) (g : θ.GermSpace) :
    θ.germAnchor g = (θ.germTarget g, θ.germSource g) := rfl

@[simp, grind =] theorem germAnchor_mk (θ : WeakPartialAction S X) (s : S) (σ : X)
    (hσ : σ ∈ θ.dom s) : θ.germAnchor (θ.germMk s σ hσ) = (θ.act s σ hσ, σ) := rfl

@[simp, grind =] theorem germAnchor_quotientMk (θ : WeakPartialAction S X) (p : θ.ActionDom) :
    θ.germAnchor (Quotient.mk θ.germSetoid p) = θ.actionAnchor p := rfl

/-- Unit germ $\langle e, \sigma \rangle \in S \triangleright_\theta X$ at $\sigma \in X$,
independent of the choice of $e \in E(S)$ with $\sigma \in \mathrm{dom}(\theta_e)$. -/
noncomputable def germUnit (θ : WeakPartialAction S X) (σ : X) : θ.GermSpace :=
  θ.germMk (θ.exists_idempotent_mem_dom σ).choose σ (θ.exists_idempotent_mem_dom σ).choose_spec.2

/-- Any idempotent $e \in E(S)$ defined at $\sigma$ represents `θ.germUnit σ`. -/
theorem germUnit_eq_germMk_of_mem_idempotents (θ : WeakPartialAction S X) {e : S}
    (he : e ∈ idempotents S) {σ : X} (hσ : σ ∈ θ.dom e) :
    θ.germUnit σ = θ.germMk e σ hσ := by
  set e₀ := (θ.exists_idempotent_mem_dom σ).choose
  have he₀ : e₀ ∈ idempotents S := (θ.exists_idempotent_mem_dom σ).choose_spec.1
  have hσ₀ : σ ∈ θ.dom e₀ := (θ.exists_idempotent_mem_dom σ).choose_spec.2
  have hprod : σ ∈ θ.dom (e₀ * e) :=
    θ.dom_comp_subset e₀ e ⟨hσ, by rw [θ.act_of_mem_idempotents he hσ]; exact hσ₀⟩
  exact germMk_eq_germMk_iff.mpr ⟨rfl, e₀ * e, hprod,
    (exists_mul_idempotent_iff _ e₀).mp ⟨e, he, rfl⟩,
    (exists_idempotent_mul_iff _ e).mp ⟨e₀, he₀, rfl⟩⟩

@[simp, grind =] theorem germSource_unit (θ : WeakPartialAction S X) (σ : X) :
    θ.germSource (θ.germUnit σ) = σ := rfl

@[simp, grind =] theorem germTarget_unit (θ : WeakPartialAction S X) (σ : X) :
    θ.germTarget (θ.germUnit σ) = σ :=
  θ.act_of_mem_idempotents (θ.exists_idempotent_mem_dom σ).choose_spec.1
    (θ.exists_idempotent_mem_dom σ).choose_spec.2

/-- Germ inversion $\langle s, \sigma \rangle^\star = \langle s^*, \theta_s(\sigma) \rangle$. -/
noncomputable def germInv (θ : WeakPartialAction S X) : θ.GermSpace → θ.GermSpace :=
  Quotient.lift (fun p : θ.ActionDom ↦ θ.germMk (star p.1.1) (θ.act p.1.1 p.1.2 p.2)
      (θ.act_mem_dom_star p.1.1 p.2))
    fun p q ⟨h, r, hr, hrp, hrq⟩ ↦ by
      rcases p with ⟨⟨s, σ⟩, hs⟩; rcases q with ⟨⟨t, τ⟩, ht⟩
      dsimp only at h hr hrp hrq ⊢; subst h
      have hsr : θ.act s σ hs = θ.act r σ hr := (θ.act_eq_of_naturalLE hrp hr hs).symm
      have htr : θ.act t σ ht = θ.act r σ hr := (θ.act_eq_of_naturalLE hrq hr ht).symm
      exact germMk_eq_germMk_iff.mpr ⟨hsr.trans htr.symm, star r,
        hsr ▸ θ.act_mem_dom_star r hr, hrp.star_mono, hrq.star_mono⟩

@[simp, grind =] theorem germInv_mk (θ : WeakPartialAction S X) (s : S) (σ : X)
    (hσ : σ ∈ θ.dom s) :
    θ.germInv (θ.germMk s σ hσ) = θ.germMk (star s) (θ.act s σ hσ) (θ.act_mem_dom_star s hσ) := rfl

@[simp, grind =] theorem germSource_inv (θ : WeakPartialAction S X) (g : θ.GermSpace) :
    θ.germSource (θ.germInv g) = θ.germTarget g := by
  rcases θ.germMk_surjective g with ⟨s, σ, hs, rfl⟩; rfl

@[simp, grind =] theorem germTarget_inv (θ : WeakPartialAction S X) (g : θ.GermSpace) :
    θ.germTarget (θ.germInv g) = θ.germSource g := by
  rcases θ.germMk_surjective g with ⟨s, σ, hs, rfl⟩; exact θ.act_star_act s hs

@[simp, grind =] theorem germInv_inv (θ : WeakPartialAction S X) (g : θ.GermSpace) :
    θ.germInv (θ.germInv g) = g := by
  rcases θ.germMk_surjective g with ⟨s, σ, hs, rfl⟩
  rw [germInv_mk, germInv_mk]
  exact germMk_eq_germMk_iff.mpr ⟨θ.act_star_act s hs, s, by rw [θ.act_star_act]; exact hs,
    by rw [star_star], NaturalLE.refl s⟩

/-- Totalized binary germ product agreeing with geometric multiplication on composable pairs. -/
noncomputable def germCompTotal (θ : WeakPartialAction S X) :
    θ.GermSpace → θ.GermSpace → θ.GermSpace :=
  Quotient.lift₂
    (fun p q : θ.ActionDom ↦ by
      classical
      exact if hpq : p.1.2 = θ.act q.1.1 q.1.2 q.2 then
        θ.germMk (p.1.1 * q.1.1) q.1.2 (θ.dom_comp_subset p.1.1 q.1.1 ⟨q.2, hpq ▸ p.2⟩)
      else θ.germUnit q.1.2)
    fun p₁ q₁ p₂ q₂ hp hq ↦ by
      classical
      have hact : θ.act q₁.1.1 q₁.1.2 q₁.2 = θ.act q₂.1.1 q₂.1.2 q₂.2 :=
        congrArg θ.germTarget (Quotient.sound hq)
      rcases p₁ with ⟨⟨t₁, τ₁⟩, ht₁⟩; rcases p₂ with ⟨⟨t₂, τ₂⟩, ht₂⟩
      rcases q₁ with ⟨⟨s₁, σ₁⟩, hs₁⟩; rcases q₂ with ⟨⟨s₂, σ₂⟩, hs₂⟩
      rcases hp with ⟨hτ, u, hu, hut₁, hut₂⟩; rcases hq with ⟨hσ, v, hv, hvs₁, hvs₂⟩
      dsimp only at hτ hσ hact hu hv hut₁ hut₂ hvs₁ hvs₂ ⊢; subst hτ hσ
      split_ifs with hpq hpq₂ hpq₂
      · have hv_act : θ.act v σ₁ hv = τ₁ :=
          (θ.act_eq_of_naturalLE hvs₁ hv hs₁).trans hpq.symm
        exact germMk_eq_germMk_iff.mpr ⟨rfl, u * v,
          θ.dom_comp_subset u v ⟨hv, hv_act.symm ▸ hu⟩,
          hut₁.mul_mono hvs₁, hut₂.mul_mono hvs₂⟩
      · exact absurd (hpq.trans hact) hpq₂
      · exact absurd (hpq₂.trans hact.symm) hpq
      · rfl

/-- Geometric germ product $\langle t, \tau \rangle \langle s, \sigma \rangle =
\langle t s, \sigma \rangle$ when $\tau = \theta_s(\sigma)$. -/
noncomputable def germComp (θ : WeakPartialAction S X) {g h : θ.GermSpace}
    (_ : θ.germSource g = θ.germTarget h) : θ.GermSpace := θ.germCompTotal g h

/-- Evaluation of `θ.germComp` on representative germs `germMk t τ ht` and `germMk s σ hs`. -/
theorem germComp_mk (θ : WeakPartialAction S X) {t s : S} {τ σ : X} (ht : τ ∈ θ.dom t)
    (hs : σ ∈ θ.dom s) (hτσ : τ = θ.act s σ hs) :
    θ.germComp (g := θ.germMk t τ ht) (h := θ.germMk s σ hs) hτσ =
      θ.germMk (t * s) σ (θ.dom_comp_subset t s ⟨hs, hτσ ▸ ht⟩) := by
  classical
  change (if hpq : τ = θ.act s σ hs then
      θ.germMk (t * s) σ (θ.dom_comp_subset t s ⟨hs, hpq ▸ ht⟩) else θ.germUnit σ) = _
  simp only [hτσ, ↓reduceDIte]

/-- `θ.germComp` depends only on the two germs, not on the proof of composability. -/
theorem germComp_congr (θ : WeakPartialAction S X) {g g' h h' : θ.GermSpace}
    (hg : g = g') (hh : h = h') (hgh : θ.germSource g = θ.germTarget h)
    (hgh' : θ.germSource g' = θ.germTarget h') : θ.germComp hgh = θ.germComp hgh' := by
  subst hg hh; rfl

@[simp, grind =] theorem germSource_comp (θ : WeakPartialAction S X) {g h : θ.GermSpace}
    (hgh : θ.germSource g = θ.germTarget h) :
    θ.germSource (θ.germComp hgh) = θ.germSource h := by
  rcases θ.germMk_surjective g with ⟨t, τ, ht, rfl⟩
  rcases θ.germMk_surjective h with ⟨s, σ, hs, rfl⟩
  rw [θ.germComp_mk ht hs hgh, germSource_mk, germSource_mk]

@[simp, grind =] theorem germTarget_comp (θ : WeakPartialAction S X) {g h : θ.GermSpace}
    (hgh : θ.germSource g = θ.germTarget h) :
    θ.germTarget (θ.germComp hgh) = θ.germTarget g := by
  rcases θ.germMk_surjective g with ⟨t, τ, ht, rfl⟩
  rcases θ.germMk_surjective h with ⟨s, σ, hs, rfl⟩
  have hτσ : τ = θ.act s σ hs := hgh; subst hτσ
  rw [θ.germComp_mk ht hs rfl, germTarget_mk, germTarget_mk, θ.act_mul]

/-- Associativity $(f g) h = f (g h)$ of geometric germ multiplication. -/
theorem germComp_assoc (θ : WeakPartialAction S X) {f g h : θ.GermSpace}
    (hfg : θ.germSource f = θ.germTarget g) (hgh : θ.germSource g = θ.germTarget h) :
    θ.germComp (g := θ.germComp hfg) (h := h) ((θ.germSource_comp hfg).trans hgh) =
      θ.germComp (g := f) (h := θ.germComp hgh) (hfg.trans (θ.germTarget_comp hgh).symm) := by
  rcases θ.germMk_surjective f with ⟨u, υ, hu, rfl⟩
  rcases θ.germMk_surjective g with ⟨t, τ, ht, rfl⟩
  rcases θ.germMk_surjective h with ⟨s, σ, hs, rfl⟩
  have hgh' : τ = θ.act s σ hs := hgh; have hfg' : υ = θ.act t τ ht := hfg; subst hgh' hfg'
  have lhs_eq : θ.germComp (g := θ.germComp hfg) (h := θ.germMk s σ hs)
      ((θ.germSource_comp hfg).trans hgh) =
      θ.germMk (u * t * s) σ (θ.dom_comp_subset (u * t) s ⟨hs, θ.dom_comp_subset u t ⟨ht, hu⟩⟩) :=
    (θ.germComp_congr (θ.germComp_mk hu ht rfl) rfl _ rfl).trans (θ.germComp_mk _ hs rfl)
  have rhs_eq : θ.germComp (g := θ.germMk u (θ.act t (θ.act s σ hs) ht) hu)
      (h := θ.germComp hgh) (hfg.trans (θ.germTarget_comp hgh).symm) =
      θ.germMk (u * (t * s)) σ (θ.dom_comp_subset u (t * s)
        ⟨θ.dom_comp_subset t s ⟨hs, ht⟩, (θ.act_mul t s hs ht).symm ▸ hu⟩) :=
    (θ.germComp_congr (g := θ.germMk u (θ.act t (θ.act s σ hs) ht) hu)
      (g' := θ.germMk u (θ.act t (θ.act s σ hs) ht) hu) rfl (θ.germComp_mk ht hs rfl) _
      (θ.act_mul t s hs ht).symm).trans (θ.germComp_mk hu _ (θ.act_mul t s hs ht).symm)
  rw [lhs_eq, rhs_eq]
  exact germMk_eq_germMk_iff.mpr ⟨rfl, u * t * s,
    θ.dom_comp_subset (u * t) s ⟨hs, θ.dom_comp_subset u t ⟨ht, hu⟩⟩, NaturalLE.refl _,
    by rw [mul_assoc]⟩

@[simp, grind =] theorem germComp_unit_right (θ : WeakPartialAction S X) (g : θ.GermSpace) :
    θ.germComp (g := g) (h := θ.germUnit (θ.germSource g))
      (θ.germTarget_unit (θ.germSource g)).symm = g := by
  rcases θ.germMk_surjective g with ⟨s, σ, hs, rfl⟩
  have he : σ ∈ θ.dom (star s * s) := θ.dom_subset_dom_star_mul s hs
  have hu : θ.germUnit σ = θ.germMk (star s * s) σ he :=
    θ.germUnit_eq_germMk_of_mem_idempotents (star_mul_self_mem_idempotents s) he
  refine (θ.germComp_congr (g := θ.germMk s σ hs) (g' := θ.germMk s σ hs) (h := θ.germUnit σ)
    (h' := θ.germMk (star s * s) σ he) rfl hu _
    (θ.act_of_mem_idempotents (star_mul_self_mem_idempotents s) he).symm).trans ?_
  rw [θ.germComp_mk hs he]
  exact germMk_eq_germMk_iff.mpr ⟨rfl, s, hs,
    by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self], NaturalLE.refl s⟩

@[simp, grind =] theorem unit_germComp_left (θ : WeakPartialAction S X) (g : θ.GermSpace) :
    θ.germComp (g := θ.germUnit (θ.germTarget g)) (h := g)
      (θ.germSource_unit (θ.germTarget g)) = g := by
  rcases θ.germMk_surjective g with ⟨s, σ, hs, rfl⟩
  have he : θ.act s σ hs ∈ θ.dom (s * star s) := by
    rw [θ.dom_eq_im_of_mem_idempotents (mul_star_self_mem_idempotents s)]
    exact θ.im_subset_im_mul_star s (θ.act_mem_im s hs)
  have hu : θ.germUnit (θ.act s σ hs) = θ.germMk (s * star s) (θ.act s σ hs) he :=
    θ.germUnit_eq_germMk_of_mem_idempotents (mul_star_self_mem_idempotents s) he
  refine (θ.germComp_congr (g := θ.germUnit (θ.act s σ hs))
    (g' := θ.germMk (s * star s) (θ.act s σ hs) he) (h := θ.germMk s σ hs) (h' := θ.germMk s σ hs)
    hu rfl _ rfl).trans ?_
  rw [θ.germComp_mk he hs rfl]
  exact germMk_eq_germMk_iff.mpr ⟨rfl, s, hs,
    by rw [InverseSemigroup.mul_star_mul_self], NaturalLE.refl s⟩

@[simp, grind =] theorem germInv_comp_self (θ : WeakPartialAction S X) (g : θ.GermSpace) :
    θ.germComp (g := θ.germInv g) (h := g) (θ.germSource_inv g) = θ.germUnit (θ.germSource g) := by
  rcases θ.germMk_surjective g with ⟨s, σ, hs, rfl⟩
  refine (θ.germComp_congr (g := θ.germInv (θ.germMk s σ hs))
    (g' := θ.germMk (star s) (θ.act s σ hs) (θ.act_mem_dom_star s hs))
    (h := θ.germMk s σ hs) (h' := θ.germMk s σ hs)
    (θ.germInv_mk s σ hs) rfl _ rfl).trans ?_
  rw [θ.germComp_mk (θ.act_mem_dom_star s hs) hs rfl]
  exact (θ.germUnit_eq_germMk_of_mem_idempotents (star_mul_self_mem_idempotents s) _).symm

@[simp, grind =] theorem self_comp_germInv (θ : WeakPartialAction S X) (g : θ.GermSpace) :
    θ.germComp (g := g) (h := θ.germInv g) (θ.germTarget_inv g).symm =
      θ.germUnit (θ.germTarget g) := by
  simpa only [germInv_inv, germSource_inv] using θ.germInv_comp_self (θ.germInv g)

/-- Basic germ subset $\langle s, U \rangle = \{\langle s, \sigma \rangle \mid \sigma \in U\}$. -/
def basicGermSet (θ : WeakPartialAction S X) (s : S) (U : Set X) : Set θ.GermSpace :=
  {g | ∃ σ ∈ U, ∃ hσ : σ ∈ θ.dom s, θ.germMk s σ hσ = g}

theorem basicGermSet_def (θ : WeakPartialAction S X) (s : S) (U : Set X) :
    θ.basicGermSet s U = {g | ∃ σ ∈ U, ∃ hσ : σ ∈ θ.dom s, θ.germMk s σ hσ = g} := rfl

@[simp, grind =] theorem mem_basicGermSet_iff {θ : WeakPartialAction S X} {s : S} {U : Set X}
    {g : θ.GermSpace} :
    g ∈ θ.basicGermSet s U ↔ ∃ σ ∈ U, ∃ hσ : σ ∈ θ.dom s, θ.germMk s σ hσ = g := Iff.rfl

/-- Topology on `θ.GermSpace` generated by basic germ sets `θ.basicGermSet s U` for open
`U ⊆ θ.dom s`. -/
instance instTopologicalSpaceGermSpace (θ : WeakPartialAction S X) :
    TopologicalSpace θ.GermSpace :=
  TopologicalSpace.generateFrom
    {B | ∃ (s : S) (U : Set X), IsOpen U ∧ U ⊆ θ.dom s ∧ B = θ.basicGermSet s U}
end AlgebraicGerms

end WeakPartialAction

section GermGroupoid
variable {S X : Type*} [InverseSemigroup S] [TopologicalSpace X]

/-- Basis family of open germ slices $\{\langle s, U \rangle \mid U \subseteq \mathrm{dom}(\theta_s)
\text{ open}\}$ for `θ : PartialAction S X`. -/
def PartialAction.germBasis (θ : PartialAction S X) : Set (Set θ.GermSpace) :=
  {B | ∃ (s : S) (U : Set X), IsOpen U ∧ U ⊆ θ.dom s ∧ B = θ.basicGermSet s U}

/-- On a `PartialAction`, `basicGermSet r U = basicGermSet s U` whenever `NaturalLE r s` and
`U ⊆ θ.dom r`. -/
theorem PartialAction.basicGermSet_eq_of_naturalLE (θ : PartialAction S X) {r s : S}
    (hrs : NaturalLE r s) {U : Set X} (hU : U ⊆ θ.dom r) :
    θ.basicGermSet r U = θ.basicGermSet s U := by
  ext g; simp only [WeakPartialAction.mem_basicGermSet_iff]
  exact ⟨fun ⟨σ, hσU, hr, hEq⟩ ↦ ⟨σ, hσU, θ.dom_mono hrs hr,
      (θ.germMk_eq_of_naturalLE hrs hr (θ.dom_mono hrs hr)).symm.trans hEq⟩,
    fun ⟨σ, hσU, hs, hEq⟩ ↦ ⟨σ, hσU, hU hσU,
      (θ.germMk_eq_of_naturalLE hrs (hU hσU) hs).trans hEq⟩⟩

/-- For a topological partial action `θ : PartialAction S X`, `θ.germBasis` forms a topological
basis on `θ.GermSpace`. -/
theorem PartialAction.isTopologicalBasis_germBasis (θ : PartialAction S X) :
    TopologicalSpace.IsTopologicalBasis θ.germBasis where
  exists_subset_inter := by
    rintro _ ⟨s, U, hU, _, rfl⟩ _ ⟨t, V, hV, _, rfl⟩ g ⟨⟨σ, hσU, hs, rfl⟩, ⟨τ, hτV, _, hEq⟩⟩
    have hτσ : τ = σ := congrArg θ.germSource hEq; subst τ
    rcases (WeakPartialAction.germMk_eq_germMk_iff.mp hEq.symm).2 with ⟨r, hr, hrs, hrt⟩
    let W := U ∩ V ∩ θ.dom r
    have hWr : W ⊆ θ.dom r := inter_subset_right
    refine ⟨θ.basicGermSet r W, ⟨r, W, (hU.inter hV).inter (θ.isOpen_dom r), hWr, rfl⟩,
      ⟨σ, ⟨⟨hσU, hτV⟩, hr⟩, hr, θ.germMk_eq_of_naturalLE hrs hr hs⟩, fun g' hg' ↦ ⟨?_, ?_⟩⟩
    · rw [θ.basicGermSet_eq_of_naturalLE hrs hWr] at hg'
      rcases hg' with ⟨x, hxW, hxs, rfl⟩; exact ⟨x, hxW.1.1, hxs, rfl⟩
    · rw [θ.basicGermSet_eq_of_naturalLE hrt hWr] at hg'
      rcases hg' with ⟨x, hxW, hxt, rfl⟩; exact ⟨x, hxW.1.2, hxt, rfl⟩
  sUnion_eq := eq_univ_of_forall fun g ↦ by
    rcases θ.germMk_surjective g with ⟨s, σ, hs, rfl⟩
    exact mem_sUnion.mpr ⟨θ.basicGermSet s (θ.dom s),
      ⟨s, θ.dom s, θ.isOpen_dom s, Subset.rfl, rfl⟩, σ, hs, hs, rfl⟩
  eq_generateFrom := rfl

/-- Continuity of `θ.germSource : θ.GermSpace → X` for a topological partial action `θ`. -/
theorem PartialAction.continuous_germSource (θ : PartialAction S X) : Continuous θ.germSource := by
  refine continuous_def.mpr fun W hW ↦ θ.isTopologicalBasis_germBasis.isOpen_iff.mpr fun g hg ↦ ?_
  rcases θ.germMk_surjective g with ⟨s, σ, hs, rfl⟩
  exact ⟨θ.basicGermSet s (θ.dom s ∩ W),
    ⟨s, θ.dom s ∩ W, (θ.isOpen_dom s).inter hW, inter_subset_left, rfl⟩,
    ⟨σ, ⟨hs, hg⟩, hs, rfl⟩, fun _ ⟨x, hx, _, hEq⟩ ↦ hEq ▸ hx.2⟩

/-- Openness of `θ.germSource : θ.GermSpace → X` for a topological partial action `θ`. -/
theorem PartialAction.isOpenMap_germSource (θ : PartialAction S X) : IsOpenMap θ.germSource := by
  intro O hO
  obtain ⟨S₁, hS₁, rfl⟩ := θ.isTopologicalBasis_germBasis.open_eq_sUnion hO
  rw [image_sUnion, sUnion_image]
  refine isOpen_biUnion fun B hB ↦ ?_
  rcases hS₁ hB with ⟨s, U, hU, hUs, rfl⟩
  have himg : θ.germSource '' θ.basicGermSet s U = U := Set.ext fun σ ↦
    ⟨fun ⟨_, ⟨x, hxU, _, rfl⟩, hEq⟩ ↦ hEq ▸ hxU,
      fun hσU ↦ ⟨θ.germMk s σ (hUs hσU), ⟨σ, hσU, hUs hσU, rfl⟩, rfl⟩⟩
  rw [himg]; exact hU

/-- The source map `θ.germSource : θ.GermSpace → X` is a local homeomorphism. -/
theorem PartialAction.isLocalHomeomorph_germSource (θ : PartialAction S X) :
    IsLocalHomeomorph θ.germSource := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun g ↦ ?_
  rcases θ.germMk_surjective g with ⟨s, σ, hs, rfl⟩
  let B := θ.basicGermSet s (θ.dom s)
  have hBopen : IsOpen B :=
    θ.isTopologicalBasis_germBasis.isOpen ⟨s, θ.dom s, θ.isOpen_dom s, Subset.rfl, rfl⟩
  refine ⟨B, hBopen.mem_nhds ⟨σ, hs, hs, rfl⟩,
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (θ.continuous_germSource.comp continuous_subtype_val) ?_ fun V hV ↦ ?_⟩
  · rintro ⟨_, ⟨x, _, hx, rfl⟩⟩ ⟨_, ⟨y, _, hy, rfl⟩⟩ (hxy : x = y); subst hxy; rfl
  · have heq : B.domRestrict θ.germSource '' V = θ.germSource '' (Subtype.val '' V) := by
      ext x; simp only [mem_image, Set.domRestrict_apply, exists_exists_and_eq_and]
    exact heq ▸ θ.isOpenMap_germSource _ (hBopen.isOpenMap_subtype_val V hV)

/-- Continuity of `θ.germInv : θ.GermSpace → θ.GermSpace` for a topological partial action `θ`. -/
theorem PartialAction.continuous_germInv (θ : PartialAction S X) : Continuous θ.germInv := by
  refine θ.isTopologicalBasis_germBasis.continuous_iff.mpr ?_
  rintro _ ⟨s, U, hU, _, rfl⟩
  have hpre : θ.germInv ⁻¹' θ.basicGermSet s U = θ.basicGermSet (star s) (θ.image s U) := by
    ext g; simp only [mem_preimage, WeakPartialAction.mem_basicGermSet_iff, θ.mem_image_iff]
    refine ⟨fun ⟨σ, hσU, hs, hEq⟩ ↦
        ⟨θ.act s σ hs, ⟨σ, hσU, hs, rfl⟩, θ.act_mem_dom_star s hs, ?_⟩,
      fun ⟨_, ⟨σ, hσU, hs, rfl⟩, _, hEq⟩ ↦ ⟨σ, hσU, hs, ?_⟩⟩
    · simpa only [θ.germInv_inv, θ.germInv_mk] using congrArg θ.germInv hEq
    · have hEq' : θ.germInv (θ.germMk s σ hs) = g := hEq
      simpa only [θ.germInv_inv] using congrArg θ.germInv hEq'
  rw [hpre]
  exact θ.isTopologicalBasis_germBasis.isOpen ⟨star s, θ.image s U, θ.isOpen_image s hU,
    (θ.image_subset_im s U).trans (θ.dom_star s).symm.subset, rfl⟩

/-- Continuity of `θ.germTarget : θ.GermSpace → X` for a topological partial action `θ`. -/
theorem PartialAction.continuous_germTarget (θ : PartialAction S X) : Continuous θ.germTarget :=
  (θ.continuous_germSource.comp θ.continuous_germInv).congr fun g ↦ θ.germSource_inv g

/-- Continuity of `θ.germUnit : X → θ.GermSpace` for a topological partial action `θ`. -/
theorem PartialAction.continuous_germUnit (θ : PartialAction S X) : Continuous θ.germUnit := by
  refine θ.isTopologicalBasis_germBasis.continuous_iff.mpr ?_
  rintro _ ⟨s, U, hU, hUs, rfl⟩
  refine isOpen_iff_forall_mem_open.mpr fun σ ⟨τ, hτU, hτs, hEq⟩ ↦ ?_
  have hτσ : τ = σ := (congrArg θ.germSource hEq).trans (θ.germSource_unit σ); subst hτσ
  rcases θ.exists_idempotent_mem_dom τ with ⟨e, he, hσe⟩
  have hEq' : θ.germMk s τ hτs = θ.germMk e τ hσe :=
    hEq.trans (θ.germUnit_eq_germMk_of_mem_idempotents he hσe)
  rcases (WeakPartialAction.germMk_eq_germMk_iff.mp hEq').2 with ⟨r, hσr, hrs, hre⟩
  have hr_idem : r ∈ idempotents S := isIdempotentElem_of_naturalLE he hre
  refine ⟨U ∩ θ.dom r, fun x ⟨hxU, hxr⟩ ↦ ⟨x, hxU, hUs hxU, ?_⟩,
    hU.inter (θ.isOpen_dom r), hτU, hσr⟩
  exact ((θ.germUnit_eq_germMk_of_mem_idempotents hr_idem hxr).trans
    (θ.germMk_eq_of_naturalLE hrs hxr (hUs hxU))).symm

/-- Continuity of categorical germ composition on composable pairs for `θ : PartialAction S X`. -/
theorem PartialAction.continuous_germComp (θ : PartialAction S X) :
    Continuous (fun p : {p : θ.GermSpace × θ.GermSpace // θ.germTarget p.1 = θ.germSource p.2} ↦
      θ.germComp (g := p.1.2) (h := p.1.1) p.2.symm) := by
  refine θ.isTopologicalBasis_germBasis.continuous_iff.mpr ?_
  rintro _ ⟨w, U, hU, hUw, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨h, g⟩, hhg⟩ ⟨x₀, hx₀U, hx₀w, hEq⟩
  rcases θ.germMk_surjective h with ⟨s, σ, hs, rfl⟩
  rcases θ.germMk_surjective g with ⟨t, τ, ht, rfl⟩
  have hτσ : τ = θ.act s σ hs := hhg.symm; subst hτσ
  have hEq' : θ.germMk w x₀ hx₀w = θ.germMk (t * s) σ (θ.dom_comp_subset t s ⟨hs, ht⟩) :=
    hEq.trans (θ.germComp_mk ht hs rfl)
  have hx₀σ : x₀ = σ := congrArg θ.germSource hEq'; subst hx₀σ
  rcases (WeakPartialAction.germMk_eq_germMk_iff.mp hEq').2 with ⟨r, hσr, hrw, hr_ts⟩
  let V := U ∩ θ.dom r ∩ (θ.rel s).preimage (θ.dom t)
  have hVopen : IsOpen V :=
    (hU.inter (θ.isOpen_dom r)).inter ((θ.isOpenPartialHomeomorphRel s).2.1 (θ.isOpen_dom t))
  have hVs : V ⊆ θ.dom s := fun _ hx ↦ let ⟨y, _, hxy⟩ := hx.2; ⟨y, hxy⟩
  have hOh : IsOpen (θ.basicGermSet s V) :=
    θ.isTopologicalBasis_germBasis.isOpen ⟨s, V, hVopen, hVs, rfl⟩
  have hOg : IsOpen (θ.basicGermSet t (θ.dom t)) :=
    θ.isTopologicalBasis_germBasis.isOpen ⟨t, θ.dom t, θ.isOpen_dom t, Subset.rfl, rfl⟩
  let P := {p : θ.GermSpace × θ.GermSpace // θ.germTarget p.1 = θ.germSource p.2}
  have hOpenProd : IsOpen ((Subtype.val : P → θ.GermSpace × θ.GermSpace) ⁻¹'
      (θ.basicGermSet s V ×ˢ θ.basicGermSet t (θ.dom t))) :=
    (hOh.prod hOg).preimage continuous_subtype_val
  refine Filter.mem_of_superset (hOpenProd.mem_nhds
    ⟨⟨x₀, ⟨⟨hx₀U, hσr⟩, θ.act s x₀ hs, ht, θ.act_mem_rel s hs⟩, hs, rfl⟩,
      ⟨θ.act s x₀ hs, ht, ht, rfl⟩⟩) ?_
  rintro ⟨⟨h', g'⟩, hhg'⟩ ⟨⟨x, ⟨⟨hxU, hxr⟩, y, hyt, hxy⟩, hxs, rfl⟩, ⟨z, _, hzt, rfl⟩⟩
  have hyx : y = θ.act s x hxs := ((θ.act_eq_iff_mem_rel hxs).mpr hxy).symm
  have hzx : z = θ.act s x hxs := hhg'.symm; subst hzx
  refine ⟨x, hxU, hUw hxU, ?_⟩
  dsimp only
  rw [θ.germComp_mk hzt hxs rfl]
  exact (θ.germMk_eq_of_naturalLE hrw hxr (hUw hxU)).symm.trans
    (θ.germMk_eq_of_naturalLE hr_ts hxr (θ.dom_comp_subset t s ⟨hxs, hyx ▸ hyt⟩))

/-- Object carrier of the groupoid of germs $S \triangleright_\theta X$ associated with a
topological partial action `θ : PartialAction S X`. -/
@[ext]
structure GermGroupoid (θ : PartialAction S X) : Type _ where
  /-- Wraps a point of `X` as an object of `GermGroupoid θ`. -/
  ofObj ::
  /-- Underlying point in `X`. -/
  toObj : X

namespace GermGroupoid

/-- Equivalence between objects of `GermGroupoid θ` and points of `X`. -/
def objEquiv (θ : PartialAction S X) : GermGroupoid θ ≃ X where
  toFun := toObj
  invFun := ofObj
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem objEquiv_apply (θ : PartialAction S X) (x : GermGroupoid θ) :
    objEquiv θ x = x.toObj := rfl

@[simp, grind =] theorem objEquiv_symm_apply (θ : PartialAction S X) (σ : X) :
    (objEquiv θ).symm σ = ⟨σ⟩ := rfl

/-- Topology on `GermGroupoid θ` induced from `X`. -/
instance instTopologicalSpace (θ : PartialAction S X) : TopologicalSpace (GermGroupoid θ) :=
  TopologicalSpace.induced toObj inferInstance

/-- Homeomorphism between `GermGroupoid θ` and `X`. -/
def objHomeomorph (θ : PartialAction S X) : GermGroupoid θ ≃ₜ X :=
  (objEquiv θ).toHomeomorphOfIsInducing ⟨rfl⟩

@[simp, grind =] theorem objHomeomorph_apply (θ : PartialAction S X) (x : GermGroupoid θ) :
    objHomeomorph θ x = x.toObj := rfl

@[simp, grind =] theorem objHomeomorph_symm_apply (θ : PartialAction S X) (σ : X) :
    (objHomeomorph θ).symm σ = ⟨σ⟩ := rfl

/-- Categorical groupoid structure on `GermGroupoid θ`, with morphisms `x ⟶ y` given by germs from
`x.toObj` to `y.toObj` and categorical composition `f ≫ g` given by geometric product `g · f`. -/
noncomputable instance instGroupoid (θ : PartialAction S X) :
    CategoryTheory.Groupoid (GermGroupoid θ) where
  Hom x y := {g : θ.GermSpace // θ.germSource g = x.toObj ∧ θ.germTarget g = y.toObj}
  id x := ⟨θ.germUnit x.toObj, θ.germSource_unit x.toObj, θ.germTarget_unit x.toObj⟩
  comp f g := ⟨θ.germComp (g := g.1) (h := f.1) (g.2.1.trans f.2.2.symm),
    (θ.germSource_comp _).trans f.2.1, (θ.germTarget_comp _).trans g.2.2⟩
  id_comp {x _} f := Subtype.ext <|
    (θ.germComp_congr rfl (congrArg θ.germUnit f.2.1.symm)
      (f.2.1.trans (θ.germTarget_unit x.toObj).symm)
      (θ.germTarget_unit (θ.germSource f.1)).symm).trans (θ.germComp_unit_right f.1)
  comp_id {_ y} f := Subtype.ext <|
    (θ.germComp_congr (congrArg θ.germUnit f.2.2.symm) rfl
      ((θ.germSource_unit y.toObj).trans f.2.2.symm)
      (θ.germSource_unit (θ.germTarget f.1))).trans (θ.unit_germComp_left f.1)
  assoc f g h := Subtype.ext <|
    (θ.germComp_assoc (f := h.1) (g := g.1) (h := f.1)
      (h.2.1.trans g.2.2.symm) (g.2.1.trans f.2.2.symm)).symm
  inv f := ⟨θ.germInv f.1, (θ.germSource_inv f.1).trans f.2.2, (θ.germTarget_inv f.1).trans f.2.1⟩
  inv_comp f := Subtype.ext <| (θ.self_comp_germInv f.1).trans (congrArg θ.germUnit f.2.2)
  comp_inv f := Subtype.ext <| (θ.germInv_comp_self f.1).trans (congrArg θ.germUnit f.2.1)

/-- Canonical bijection between `Quiver.Total (GermGroupoid θ)` and `θ.GermSpace`. -/
noncomputable def totalEquiv (θ : PartialAction S X) :
    Quiver.Total (GermGroupoid θ) ≃ θ.GermSpace where
  toFun a := a.hom.1
  invFun g := ⟨⟨θ.germSource g⟩, ⟨θ.germTarget g⟩, ⟨g, rfl, rfl⟩⟩
  left_inv := by rintro ⟨⟨x⟩, ⟨y⟩, ⟨g, hx, hy⟩⟩; dsimp only at hx hy; subst hx hy; rfl
  right_inv _ := rfl

@[simp, grind =] theorem germSource_totalEquiv (θ : PartialAction S X)
    (a : Quiver.Total (GermGroupoid θ)) : θ.germSource (totalEquiv θ a) = a.left.toObj :=
  a.hom.2.1

@[simp, grind =] theorem germTarget_totalEquiv (θ : PartialAction S X)
    (a : Quiver.Total (GermGroupoid θ)) : θ.germTarget (totalEquiv θ a) = a.right.toObj :=
  a.hom.2.2

@[simp, grind =] theorem totalEquiv_symm_left (θ : PartialAction S X) (g : θ.GermSpace) :
    ((totalEquiv θ).symm g).left = ⟨θ.germSource g⟩ := rfl

@[simp, grind =] theorem totalEquiv_symm_right (θ : PartialAction S X) (g : θ.GermSpace) :
    ((totalEquiv θ).symm g).right = ⟨θ.germTarget g⟩ := rfl

@[simp, grind =] theorem totalEquiv_unit (θ : PartialAction S X) (x : GermGroupoid θ) :
    totalEquiv θ (Quiver.Total.unit x) = θ.germUnit x.toObj := rfl

@[simp, grind =] theorem totalEquiv_geomInv (θ : PartialAction S X)
    (a : Quiver.Total (GermGroupoid θ)) :
    totalEquiv θ a.geomInv = θ.germInv (totalEquiv θ a) := by
  rcases a with ⟨x, y, f⟩; rw [Quiver.Total.geomInv_def, ← Groupoid.inv_eq_inv]; rfl

@[simp, grind =] theorem totalEquiv_comp (θ : PartialAction S X)
    (a b : Quiver.Total (GermGroupoid θ)) (h : a.right = b.left) :
    totalEquiv θ (a.comp b h) =
      θ.germComp (g := totalEquiv θ b) (h := totalEquiv θ a)
        ((germSource_totalEquiv θ b).trans
          ((congrArg toObj h.symm).trans (germTarget_totalEquiv θ a).symm)) := by
  rcases a with ⟨x, y, f⟩; rcases b with ⟨y', z, g⟩; dsimp only at h; subst h
  simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl

@[simp, grind =] theorem totalEquiv_geomComp (θ : PartialAction S X)
    {ξ η : Quiver.Total (GermGroupoid θ)} (h : ξ.left = η.right) :
    totalEquiv θ (Quiver.Total.geomComp h) =
      θ.germComp (g := totalEquiv θ ξ) (h := totalEquiv θ η)
        ((germSource_totalEquiv θ ξ).trans
          ((congrArg toObj h).trans (germTarget_totalEquiv θ η).symm)) :=
  totalEquiv_comp θ η ξ h.symm

/-- Topology on `Quiver.Total (GermGroupoid θ)` induced from `θ.GermSpace` via `totalEquiv θ`. -/
noncomputable instance instTopologicalSpaceTotal (θ : PartialAction S X) :
    TopologicalSpace (Quiver.Total (GermGroupoid θ)) :=
  TopologicalSpace.induced (totalEquiv θ) inferInstance

/-- Homeomorphism between `Quiver.Total (GermGroupoid θ)` and `θ.GermSpace`. -/
noncomputable def totalHomeomorph (θ : PartialAction S X) :
    Quiver.Total (GermGroupoid θ) ≃ₜ θ.GermSpace :=
  (totalEquiv θ).toHomeomorphOfIsInducing ⟨rfl⟩

@[simp, grind =] theorem coe_totalHomeomorph (θ : PartialAction S X) :
    ⇑(totalHomeomorph θ) = totalEquiv θ := rfl

@[simp, grind =] theorem coe_totalHomeomorph_symm (θ : PartialAction S X) :
    ⇑(totalHomeomorph θ).symm = ⇑(totalEquiv θ).symm := rfl
end GermGroupoid

/-- The groupoid of germs `GermGroupoid θ` of a topological partial action `θ : PartialAction S X`
is a topological groupoid (`TauCeti.IsTopologicalGroupoid`). -/
noncomputable instance instIsTopologicalGroupoidGermGroupoid (θ : PartialAction S X) :
    TauCeti.IsTopologicalGroupoid (GermGroupoid θ) where
  continuous_source := (GermGroupoid.objHomeomorph θ).isInducing.continuous_iff.mpr <|
    (θ.continuous_germSource.comp (GermGroupoid.totalHomeomorph θ).continuous).congr fun a ↦
      GermGroupoid.germSource_totalEquiv θ a
  continuous_target := (GermGroupoid.objHomeomorph θ).isInducing.continuous_iff.mpr <|
    (θ.continuous_germTarget.comp (GermGroupoid.totalHomeomorph θ).continuous).congr fun a ↦
      GermGroupoid.germTarget_totalEquiv θ a
  continuous_unit := (GermGroupoid.totalHomeomorph θ).isInducing.continuous_iff.mpr <|
    (θ.continuous_germUnit.comp (GermGroupoid.objHomeomorph θ).continuous).congr fun _ ↦ rfl
  continuous_inverse := (GermGroupoid.totalHomeomorph θ).isInducing.continuous_iff.mpr <|
    (θ.continuous_germInv.comp (GermGroupoid.totalHomeomorph θ).continuous).congr fun a ↦
      (GermGroupoid.totalEquiv_geomInv θ a).symm
  continuous_comp := by
    apply (GermGroupoid.totalHomeomorph θ).isInducing.continuous_iff.mpr
    let φ : {p : Quiver.Total (GermGroupoid θ) × Quiver.Total (GermGroupoid θ) //
        p.1.right = p.2.left} →
        {q : θ.GermSpace × θ.GermSpace // θ.germTarget q.1 = θ.germSource q.2} :=
      fun p ↦ ⟨(GermGroupoid.totalHomeomorph θ p.1.1, GermGroupoid.totalHomeomorph θ p.1.2),
        (GermGroupoid.germTarget_totalEquiv θ p.1.1).trans
          ((congrArg GermGroupoid.toObj p.2).trans
            (GermGroupoid.germSource_totalEquiv θ p.1.2).symm)⟩
    have hφ : Continuous φ :=
      (((GermGroupoid.totalHomeomorph θ).continuous.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        ((GermGroupoid.totalHomeomorph θ).continuous.comp
          (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    exact (θ.continuous_germComp.comp hφ).congr fun p ↦
      (GermGroupoid.totalEquiv_comp θ p.1.1 p.1.2 p.2).symm

/-- The groupoid of germs `GermGroupoid θ` of a topological partial action `θ : PartialAction S X`
is an étale topological groupoid (`CategoryTheory.IsEtaleCategory`). -/
instance instIsEtaleCategoryGermGroupoid (θ : PartialAction S X) :
    CategoryTheory.IsEtaleCategory (GermGroupoid θ) := by
  rw [CategoryTheory.isEtaleCategory_iff_isLocalHomeomorph_source]
  have heq : (Quiver.Total.left : Quiver.Total (GermGroupoid θ) → GermGroupoid θ) =
      ⇑(GermGroupoid.objHomeomorph θ).symm ∘ θ.germSource ∘ ⇑(GermGroupoid.totalHomeomorph θ) :=
    funext fun a ↦ GermGroupoid.ext (GermGroupoid.germSource_totalEquiv θ a).symm
  rw [heq]
  exact (GermGroupoid.objHomeomorph θ).symm.isLocalHomeomorph.comp
    (θ.isLocalHomeomorph_germSource.comp (GermGroupoid.totalHomeomorph θ).isLocalHomeomorph)

/-- Orbit equivalence of the canonical unit-space action of `GermGroupoid θ` coincides with
`θ.OrbitRel`. -/
theorem GermGroupoid.unitSpaceAction_orbitRel_iff (θ : PartialAction S X) {σ τ : X} :
    (CategoryTheory.TopologicalGroupoidAction.unitSpaceAction (GermGroupoid θ)).OrbitRel
      ⟨σ⟩ ⟨τ⟩ ↔ θ.OrbitRel σ τ := by
  rw [CategoryTheory.TopologicalGroupoidAction.orbitRel_iff, WeakPartialAction.orbitRel_iff]
  constructor
  · rintro ⟨ξ, hξ, hact⟩
    rcases θ.germMk_surjective (GermGroupoid.totalEquiv θ ξ) with ⟨s, x, hx, hg⟩
    have hxσ : x = σ := (congrArg θ.germSource hg).trans
      ((GermGroupoid.germSource_totalEquiv θ ξ).trans (congrArg GermGroupoid.toObj hξ))
    subst hxσ
    exact ⟨s, hx, (congrArg θ.germTarget hg).trans
      ((GermGroupoid.germTarget_totalEquiv θ ξ).trans (congrArg GermGroupoid.toObj hact))⟩
  · rintro ⟨s, hσ, rfl⟩
    exact ⟨(GermGroupoid.totalEquiv θ).symm (θ.germMk s σ hσ), rfl, rfl⟩

/-- Subset invariance under the canonical unit-space action of `GermGroupoid θ` corresponds 1-to-1
to `θ.IsInvariant` under `GermGroupoid.toObj`. -/
theorem GermGroupoid.unitSpaceAction_isInvariant_preimage_iff (θ : PartialAction S X) {M : Set X} :
    (CategoryTheory.TopologicalGroupoidAction.unitSpaceAction (GermGroupoid θ)).IsInvariant
      (GermGroupoid.toObj ⁻¹' M) ↔ θ.IsInvariant M := by
  rw [CategoryTheory.TopologicalGroupoidAction.isInvariant_iff_orbitRel,
    WeakPartialAction.isInvariant_iff_forall_orbitRel]
  exact ⟨fun h σ τ hσ hrel ↦ h hσ ((GermGroupoid.unitSpaceAction_orbitRel_iff θ).mpr hrel),
    fun h ⟨σ⟩ ⟨τ⟩ hσ hrel ↦ h hσ ((GermGroupoid.unitSpaceAction_orbitRel_iff θ).mp hrel)⟩
end GermGroupoid

section Witnesses

/-- Whenever `X` is nontrivial, `GermGroupoid θ` is nontrivial. -/
instance GermGroupoid.instNontrivial {S X : Type*} [InverseSemigroup S] [TopologicalSpace X]
    [Nontrivial X] (θ : PartialAction S X) : Nontrivial (GermGroupoid θ) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne X
  ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg GermGroupoid.toObj h)⟩⟩

/-- Concrete non-vacuity witness on `bicyclicGenuineAction.toPartialAction` over `ℕ`: the shift
germ $\langle q, 0 \rangle$ has source $0$ and target $1$, hence is distinct from `germUnit 0`. -/
theorem bicyclicGerm_ne_unit :
    let θ := bicyclicGenuineAction.toPartialAction
    have h0 : (0 : ℕ) ∈ θ.dom Semigroup.BicyclicMonoid.q := by
      rw [dom_bicyclicGenuineAction, Set.mem_ofPred_eq, Semigroup.BicyclicMonoid.q_right]
    θ.germSource (θ.germMk Semigroup.BicyclicMonoid.q 0 h0) = 0 ∧
      θ.germTarget (θ.germMk Semigroup.BicyclicMonoid.q 0 h0) = 1 ∧
      θ.germMk Semigroup.BicyclicMonoid.q 0 h0 ≠ θ.germUnit 0 := by
  intro θ h0
  have htar : θ.germTarget (θ.germMk Semigroup.BicyclicMonoid.q 0 h0) = 1 := by
    rw [WeakPartialAction.germTarget_mk, act_bicyclicGenuineAction]
    simp [Semigroup.BicyclicMonoid.q_left, Semigroup.BicyclicMonoid.q_right]
  refine ⟨rfl, htar, fun h ↦ ?_⟩
  have h10 : (1 : ℕ) = 0 := by
    simpa only [htar, WeakPartialAction.germTarget_unit] using congrArg θ.germTarget h
  exact Nat.one_ne_zero h10

end Witnesses

end InverseSemigroup
