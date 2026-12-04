module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Tactic.Group

/-!
# Twisted Conjugacy, Frobenius Norms, and Kottwitz Conjugacy Descent

Let $G$ be a group equipped with a multiplicative automorphism $\sigma : G \simeq^* G$. Twisted
$\sigma$-conjugation acts on $G$ on the left via $g \cdot_\sigma \delta = g \, \delta \,
\sigma(g)^{-1}$. In arithmetic geometry, when $G = \mathbf{G}(L)$ is the group of points of a
reductive group over an unramified degree-$r$ extension $L / \mathbb{Q}_p$ with Frobenius
automorphism $\sigma$, the quotient $B(G, \sigma)$ parameterizes Frobenius-isogeny classes, the
stabilizer $I_\delta(\sigma) = \{g \in G \mid g \delta \sigma(g)^{-1} = \delta\}$ is the group of
points of the twisted centralizer, and the $r$-fold Frobenius norm
$N_r(\delta) = \delta \, \sigma(\delta) \cdots \sigma^{r - 1}(\delta)$ satisfies the telescoping
coboundary identity $N_r(g \delta \sigma(g)^{-1}) = g \, N_r(\delta) \, \sigma^r(g)^{-1}$. Whenever
$\sigma^r = 1$, twisted $\sigma$-conjugacy descends along $N_r$ to ordinary conjugacy in $G$,
yielding a canonical map `twistedNormConjClass` to `ConjClasses G`, while every twisted centralizer
embeds into the ordinary centralizer of $N_r(\delta)$.

Reference: R. E. Kottwitz (1992), *Points on some Shimura varieties over finite fields*,
J. Amer. Math. Soc. 5, 373–444, Sections 2–3.

## Main declarations

- `KottwitzSigmaConj.sigmaConj`, `KottwitzSigmaConj.IsSigmaConj`,
  `KottwitzSigmaConj.sigmaConjSetoid`, `KottwitzSigmaConj.SigmaConjClass`,
  `KottwitzSigmaConj.sigmaConjClassInnerTwistEquiv`: twisted $\sigma$-conjugation, its equivalence
  relation, setoid, quotient of $\sigma$-conjugacy classes, and inner-twist bijection.
- `KottwitzSigmaConj.sigmaCentralizer`, `KottwitzSigmaConj.sigmaCentralizerEquiv`: twisted
  $\sigma$-centralizer subgroup and explicit conjugation group isomorphism across a
  $\sigma$-conjugacy witness.
- `KottwitzSigmaConj.sigmaConjOrbit`, `KottwitzSigmaConj.quotientSigmaCentralizerEquivOrbit`,
  `KottwitzSigmaConj.card_sigmaConjOrbit_mul_card_sigmaCentralizer`,
  `KottwitzSigmaConj.sum_card_sigmaConjClassFinset`: finite $\sigma$-conjugacy orbits, left-coset
  bijection, Lagrange orbit-stabilizer identity, and class-fiber partition of `Fintype.card G`.
- `KottwitzSigmaConj.twistedNorm`, `KottwitzSigmaConj.twistedNorm_sigmaConj`,
  `KottwitzSigmaConj.IsSigmaConj.isConj_twistedNorm`, `KottwitzSigmaConj.twistedNormConjClass`,
  `KottwitzSigmaConj.sigmaCentralizer_le_centralizer_twistedNorm`: iterated Frobenius twisted norm,
  left and right recursions, telescoping coboundary identity, Kottwitz norm conjugacy descent, and
  twisted centralizer inclusion.
- `KottwitzSigmaConj.permSwapConjAut`, `KottwitzSigmaConj.commInvAut`,
  `KottwitzSigmaConj.zmodInvAut`, `KottwitzSigmaConj.zmod6InvAut`,
  `KottwitzSigmaConj.glTransposeInvAut`,
  `KottwitzSigmaConj.not_injective_twistedNormConjClass_zmod6`,
  `KottwitzSigmaConj.not_injective_twistedNormConjClass_gl2ZMod2`,
  `KottwitzSigmaConj.not_isConj_twistedNorm_zmod5_two`,
  `KottwitzSigmaConj.not_isConj_twistedNorm_permCycle_two`: concrete finite-group producers and
  periodicity sharpness counterexamples.
-/

@[expose] public section

namespace KottwitzSigmaConj

/-! ### Part I: Twisted $\sigma$-conjugation and $\sigma$-conjugacy classes -/

section SigmaConjAction

variable {G H : Type*} [Group G] [Group H]

/-- Twisted $\sigma$-conjugation `g * δ * (σ g)⁻¹` of `δ : G` by `g : G` under `σ : G ≃* G`. -/
def sigmaConj (σ : G ≃* G) (g δ : G) : G :=
  g * δ * (σ g)⁻¹

/-- Definitional unfolding of `sigmaConj`. -/
theorem sigmaConj_def (σ : G ≃* G) (g δ : G) : sigmaConj σ g δ = g * δ * (σ g)⁻¹ :=
  rfl

/-- Twisted $\sigma$-conjugation by `1` acts trivially. -/
@[scoped simp]
theorem sigmaConj_one (σ : G ≃* G) (δ : G) : sigmaConj σ 1 δ = δ := by
  simp [sigmaConj]

/-- Left group action law `sigmaConj σ (g₁ * g₂) δ = sigmaConj σ g₁ (sigmaConj σ g₂ δ)`. -/
theorem sigmaConj_mul (σ : G ≃* G) (g₁ g₂ δ : G) :
    sigmaConj σ (g₁ * g₂) δ = sigmaConj σ g₁ (sigmaConj σ g₂ δ) := by
  simp only [sigmaConj, map_mul, mul_inv_rev]
  group

/-- Twisted $\sigma$-conjugation by `g⁻¹` equals `g⁻¹ * δ * σ g`. -/
theorem sigmaConj_inv (σ : G ≃* G) (g δ : G) : sigmaConj σ g⁻¹ δ = g⁻¹ * δ * σ g := by
  simp [sigmaConj]

/-- Left cancellation of `sigmaConj σ g⁻¹` against `sigmaConj σ g`. -/
@[scoped simp]
theorem sigmaConj_inv_sigmaConj (σ : G ≃* G) (g δ : G) :
    sigmaConj σ g⁻¹ (sigmaConj σ g δ) = δ := by
  rw [← sigmaConj_mul, inv_mul_cancel, sigmaConj_one]

/-- Left cancellation of `sigmaConj σ g` against `sigmaConj σ g⁻¹`. -/
@[scoped simp]
theorem sigmaConj_sigmaConj_inv (σ : G ≃* G) (g δ : G) :
    sigmaConj σ g (sigmaConj σ g⁻¹ δ) = δ := by
  rw [← sigmaConj_mul, mul_inv_cancel, sigmaConj_one]

/-- For `σ = MulEquiv.refl G`, `sigmaConj` recovers ordinary conjugation `g * δ * g⁻¹`. -/
theorem sigmaConj_refl (g δ : G) : sigmaConj (MulEquiv.refl G) g δ = g * δ * g⁻¹ :=
  rfl

/-- For `σ = (1 : G ≃* G)`, `sigmaConj` recovers ordinary conjugation `g * δ * g⁻¹`. -/
theorem sigmaConj_one_aut (g δ : G) : sigmaConj (1 : G ≃* G) g δ = g * δ * g⁻¹ :=
  rfl

/-- Applying `sigmaConj σ g` to `1` yields the $\sigma$-coboundary `g * (σ g)⁻¹`. -/
theorem sigmaConj_one_right (σ : G ≃* G) (g : G) : sigmaConj σ g 1 = g * (σ g)⁻¹ := by
  simp [sigmaConj]

/-- Injectivity of `sigmaConj σ g` for each `g : G`. -/
theorem sigmaConj_injective (σ : G ≃* G) (g : G) : Function.Injective (sigmaConj σ g) := by
  intro δ₁ δ₂ h
  simpa only [sigmaConj_inv_sigmaConj] using congrArg (sigmaConj σ g⁻¹) h

/-- Surjectivity of `sigmaConj σ g` for each `g : G`. -/
theorem sigmaConj_surjective (σ : G ≃* G) (g : G) : Function.Surjective (sigmaConj σ g) :=
  fun δ ↦ ⟨sigmaConj σ g⁻¹ δ, sigmaConj_sigmaConj_inv σ g δ⟩

/-- Permutation of `G` induced by twisted $\sigma$-conjugation by `g : G`. -/
def sigmaConjPerm (σ : G ≃* G) (g : G) : Equiv.Perm G where
  toFun := sigmaConj σ g
  invFun := sigmaConj σ g⁻¹
  left_inv := sigmaConj_inv_sigmaConj σ g
  right_inv := sigmaConj_sigmaConj_inv σ g

/-- Evaluation of `sigmaConjPerm`. -/
@[scoped simp]
theorem sigmaConjPerm_apply (σ : G ≃* G) (g δ : G) :
    sigmaConjPerm σ g δ = sigmaConj σ g δ :=
  rfl

/-- Group homomorphism `G →* Equiv.Perm G` realizing the left $\sigma$-conjugation action. -/
def sigmaConjActionHom (σ : G ≃* G) : G →* Equiv.Perm G where
  toFun := sigmaConjPerm σ
  map_one' := by
    ext δ
    exact sigmaConj_one σ δ
  map_mul' g₁ g₂ := by
    ext δ
    exact sigmaConj_mul σ g₁ g₂ δ

/-- Evaluation of `sigmaConjActionHom`. -/
@[scoped simp]
theorem sigmaConjActionHom_apply (σ : G ≃* G) (g δ : G) :
    sigmaConjActionHom σ g δ = sigmaConj σ g δ :=
  rfl

/-- Compatibility of `sigmaConj` with an equivariant homomorphism `f : G →* H`. -/
theorem map_sigmaConj {σ : G ≃* G} {τ : H ≃* H} (f : G →* H)
    (hf : ∀ g : G, f (σ g) = τ (f g)) (g δ : G) :
    f (sigmaConj σ g δ) = sigmaConj τ (f g) (f δ) := by
  simp only [sigmaConj, map_mul, map_inv, hf]

/-- Twisting `σ` on the left by `MulAut.conj x` shifts `sigmaConj` by right multiplication
by `x`. -/
theorem sigmaConj_innerTwist_mul_right (σ : G ≃* G) (x g δ : G) :
    sigmaConj (MulAut.conj x * σ) g δ * x = sigmaConj σ g (δ * x) := by
  simp only [sigmaConj, MulAut.mul_apply, MulAut.conj_apply]
  group

/-- Twisted $\sigma$-conjugacy relation `∃ g : G, sigmaConj σ g δ₁ = δ₂`. -/
def IsSigmaConj (σ : G ≃* G) (δ₁ δ₂ : G) : Prop :=
  ∃ g : G, sigmaConj σ g δ₁ = δ₂

/-- Unfolded existential characterization of `IsSigmaConj`. -/
theorem isSigmaConj_iff (σ : G ≃* G) (δ₁ δ₂ : G) :
    IsSigmaConj σ δ₁ δ₂ ↔ ∃ g : G, g * δ₁ * (σ g)⁻¹ = δ₂ :=
  Iff.rfl

/-- Reflexivity of `IsSigmaConj`. -/
theorem IsSigmaConj.refl (σ : G ≃* G) (δ : G) : IsSigmaConj σ δ δ :=
  ⟨1, sigmaConj_one σ δ⟩

/-- Symmetry of `IsSigmaConj`. -/
theorem IsSigmaConj.symm {σ : G ≃* G} {δ₁ δ₂ : G} (h : IsSigmaConj σ δ₁ δ₂) :
    IsSigmaConj σ δ₂ δ₁ := by
  rcases h with ⟨g, rfl⟩
  exact ⟨g⁻¹, sigmaConj_inv_sigmaConj σ g δ₁⟩

/-- Transitivity of `IsSigmaConj`. -/
theorem IsSigmaConj.trans {σ : G ≃* G} {δ₁ δ₂ δ₃ : G}
    (h₁₂ : IsSigmaConj σ δ₁ δ₂) (h₂₃ : IsSigmaConj σ δ₂ δ₃) :
    IsSigmaConj σ δ₁ δ₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩
  rcases h₂₃ with ⟨g₂, rfl⟩
  refine ⟨g₂ * g₁, ?_⟩
  rw [sigmaConj_mul]

/-- Symmetry equivalence for `IsSigmaConj`. -/
theorem isSigmaConj_comm {σ : G ≃* G} {δ₁ δ₂ : G} :
    IsSigmaConj σ δ₁ δ₂ ↔ IsSigmaConj σ δ₂ δ₁ :=
  ⟨IsSigmaConj.symm, IsSigmaConj.symm⟩

/-- For `MulEquiv.refl G`, `IsSigmaConj` agrees with ordinary conjugacy `IsConj`. -/
theorem isSigmaConj_refl_iff_isConj {δ₁ δ₂ : G} :
    IsSigmaConj (MulEquiv.refl G) δ₁ δ₂ ↔ IsConj δ₁ δ₂ :=
  isConj_iff.symm

/-- Equivariant group homomorphisms preserve `IsSigmaConj`. -/
theorem IsSigmaConj.map {σ : G ≃* G} {τ : H ≃* H} (f : G →* H)
    (hf : ∀ g : G, f (σ g) = τ (f g)) {δ₁ δ₂ : G} (h : IsSigmaConj σ δ₁ δ₂) :
    IsSigmaConj τ (f δ₁) (f δ₂) := by
  rcases h with ⟨g, rfl⟩
  exact ⟨f g, (map_sigmaConj f hf g δ₁).symm⟩

/-- The `Setoid` on `G` associated to `IsSigmaConj σ`. -/
def sigmaConjSetoid (σ : G ≃* G) : Setoid G where
  r := IsSigmaConj σ
  iseqv := ⟨IsSigmaConj.refl σ, IsSigmaConj.symm, IsSigmaConj.trans⟩

/-- The quotient set $B(G, \sigma)$ of twisted $\sigma$-conjugacy classes in `G`. -/
def SigmaConjClass (σ : G ≃* G) : Type _ :=
  Quotient (sigmaConjSetoid σ)

/-- Canonical quotient map `G → SigmaConjClass σ`. -/
def SigmaConjClass.mk (σ : G ≃* G) (δ : G) : SigmaConjClass σ :=
  Quotient.mk (sigmaConjSetoid σ) δ

/-- Distinguished identity class `1 = [1]_σ` in `SigmaConjClass σ`. -/
scoped instance instOneSigmaConjClass (σ : G ≃* G) : One (SigmaConjClass σ) where
  one := SigmaConjClass.mk σ 1

/-- `SigmaConjClass σ` is inhabited by `1`. -/
scoped instance instInhabitedSigmaConjClass (σ : G ≃* G) : Inhabited (SigmaConjClass σ) where
  default := 1

/-- Quotient equality in `SigmaConjClass σ` characterizes `IsSigmaConj σ`. -/
@[scoped simp]
theorem SigmaConjClass.mk_eq_mk_iff {σ : G ≃* G} {δ₁ δ₂ : G} :
    SigmaConjClass.mk σ δ₁ = SigmaConjClass.mk σ δ₂ ↔ IsSigmaConj σ δ₁ δ₂ :=
  Quotient.eq (r := sigmaConjSetoid σ)

/-- Quotient invariance `[sigmaConj σ g δ]_σ = [δ]_σ`. -/
@[scoped simp]
theorem SigmaConjClass.mk_sigmaConj (σ : G ≃* G) (g δ : G) :
    SigmaConjClass.mk σ (sigmaConj σ g δ) = SigmaConjClass.mk σ δ :=
  SigmaConjClass.mk_eq_mk_iff.mpr ⟨g⁻¹, sigmaConj_inv_sigmaConj σ g δ⟩

/-- Surjectivity of `SigmaConjClass.mk σ`. -/
theorem SigmaConjClass.mk_surjective (σ : G ≃* G) :
    Function.Surjective (SigmaConjClass.mk σ) :=
  Quot.exists_rep

/-- Functorial map `SigmaConjClass σ → SigmaConjClass τ` along an equivariant `f : G →* H`. -/
def SigmaConjClass.map {σ : G ≃* G} {τ : H ≃* H} (f : G →* H)
    (hf : ∀ g : G, f (σ g) = τ (f g)) : SigmaConjClass σ → SigmaConjClass τ :=
  Quotient.lift (fun δ ↦ SigmaConjClass.mk τ (f δ))
    (fun _ _ h ↦ SigmaConjClass.mk_eq_mk_iff.mpr (h.map f hf))

/-- Computation of `SigmaConjClass.map` on `SigmaConjClass.mk σ δ`. -/
@[scoped simp]
theorem SigmaConjClass.map_mk {σ : G ≃* G} {τ : H ≃* H} (f : G →* H)
    (hf : ∀ g : G, f (σ g) = τ (f g)) (δ : G) :
    SigmaConjClass.map f hf (SigmaConjClass.mk σ δ) = SigmaConjClass.mk τ (f δ) :=
  rfl

variable (G) in
/-- Canonical equivalence `SigmaConjClass (MulEquiv.refl G) ≃ ConjClasses G`. -/
def sigmaConjClassReflEquiv :
    SigmaConjClass (MulEquiv.refl G) ≃ ConjClasses G where
  toFun := Quotient.lift ConjClasses.mk (fun _ _ h ↦
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isSigmaConj_refl_iff_isConj.mp h))
  invFun := Quotient.lift (SigmaConjClass.mk (MulEquiv.refl G)) (fun _ _ h ↦
    SigmaConjClass.mk_eq_mk_iff.mpr (isSigmaConj_refl_iff_isConj.mpr h))
  left_inv c := by
    obtain ⟨δ, rfl⟩ := SigmaConjClass.mk_surjective (MulEquiv.refl G) c
    rfl
  right_inv c := by
    obtain ⟨δ, rfl⟩ := ConjClasses.mk_surjective c
    rfl

/-- Inner-twist bijection `SigmaConjClass (MulAut.conj x * σ) ≃ SigmaConjClass σ` via
`δ ↦ δ * x`. -/
def sigmaConjClassInnerTwistEquiv (σ : G ≃* G) (x : G) :
    SigmaConjClass (MulAut.conj x * σ) ≃ SigmaConjClass σ where
  toFun := Quotient.lift (fun δ ↦ SigmaConjClass.mk σ (δ * x)) (fun δ₁ _ h ↦ by
    rcases h with ⟨g, rfl⟩
    rw [SigmaConjClass.mk_eq_mk_iff]
    exact ⟨g, (sigmaConj_innerTwist_mul_right σ x g δ₁).symm⟩)
  invFun := Quotient.lift (fun η ↦ SigmaConjClass.mk (MulAut.conj x * σ) (η * x⁻¹))
    (fun _ _ h ↦ by
      rcases h with ⟨g, rfl⟩
      rw [SigmaConjClass.mk_eq_mk_iff]
      refine ⟨g, ?_⟩
      apply mul_right_cancel (b := x)
      rw [sigmaConj_innerTwist_mul_right, inv_mul_cancel_right, inv_mul_cancel_right])
  left_inv c := by
    obtain ⟨δ, rfl⟩ := SigmaConjClass.mk_surjective (MulAut.conj x * σ) c
    change SigmaConjClass.mk (MulAut.conj x * σ) (δ * x * x⁻¹) = _
    rw [mul_inv_cancel_right]
  right_inv c := by
    obtain ⟨η, rfl⟩ := SigmaConjClass.mk_surjective σ c
    change SigmaConjClass.mk σ (η * x⁻¹ * x) = _
    rw [inv_mul_cancel_right]

/-! ### Part II: Twisted $\sigma$-centralizers and conjugation isomorphisms -/

/-- Twisted $\sigma$-centralizer subgroup $\{g \in G \mid g \delta \sigma(g)^{-1} = \delta\}$. -/
def sigmaCentralizer (σ : G ≃* G) (δ : G) : Subgroup G where
  carrier := {g : G | sigmaConj σ g δ = δ}
  one_mem' := sigmaConj_one σ δ
  mul_mem' {a b} ha hb := by
    change sigmaConj σ (a * b) δ = δ
    rw [sigmaConj_mul, hb, ha]
  inv_mem' {a} ha := by
    change sigmaConj σ a⁻¹ δ = δ
    have hprev : sigmaConj σ a δ = δ := ha
    calc
      sigmaConj σ a⁻¹ δ = sigmaConj σ a⁻¹ (sigmaConj σ a δ) := by rw [hprev]
      _ = δ := sigmaConj_inv_sigmaConj σ a δ

/-- Membership characterization for `sigmaCentralizer σ δ`. -/
@[scoped simp]
theorem mem_sigmaCentralizer_iff {σ : G ≃* G} {δ g : G} :
    g ∈ sigmaCentralizer σ δ ↔ sigmaConj σ g δ = δ :=
  Iff.rfl

/-- Commutation characterization `g ∈ sigmaCentralizer σ δ ↔ g * δ = δ * σ g`. -/
theorem mem_sigmaCentralizer_iff_mul_eq {σ : G ≃* G} {δ g : G} :
    g ∈ sigmaCentralizer σ δ ↔ g * δ = δ * σ g := by
  rw [mem_sigmaCentralizer_iff, sigmaConj_def, mul_inv_eq_iff_eq_mul]

/-- The twisted $\sigma$-centralizer of `1` is the fixed-point subgroup $\{g \in G \mid
\sigma(g) = g\}$. -/
theorem mem_sigmaCentralizer_one_iff {σ : G ≃* G} {g : G} :
    g ∈ sigmaCentralizer σ 1 ↔ σ g = g := by
  rw [mem_sigmaCentralizer_iff_mul_eq, mul_one, one_mul, eq_comm]

/-- For `MulEquiv.refl G`, `sigmaCentralizer` coincides with `Subgroup.centralizer {δ}`. -/
theorem sigmaCentralizer_refl (δ : G) :
    sigmaCentralizer (MulEquiv.refl G) δ = Subgroup.centralizer {δ} := by
  ext g
  rw [mem_sigmaCentralizer_iff_mul_eq, Subgroup.mem_centralizer_singleton_iff]
  rfl

/-- Decidable membership in `sigmaCentralizer σ δ` when `[DecidableEq G]`. -/
scoped instance instDecidableMemSigmaCentralizer [DecidableEq G] (σ : G ≃* G) (δ g : G) :
    Decidable (g ∈ sigmaCentralizer σ δ) :=
  decidable_of_iff' (sigmaConj σ g δ = δ) mem_sigmaCentralizer_iff

/-- Conjugation by `g` maps `sigmaCentralizer σ δ₁` into `sigmaCentralizer σ δ₂` when
`sigmaConj σ g δ₁ = δ₂`. -/
theorem conj_mem_sigmaCentralizer {σ : G ≃* G} {g δ₁ δ₂ : G}
    (h : sigmaConj σ g δ₁ = δ₂) {x : G} (hx : x ∈ sigmaCentralizer σ δ₁) :
    g * x * g⁻¹ ∈ sigmaCentralizer σ δ₂ := by
  rw [mem_sigmaCentralizer_iff] at hx ⊢
  rw [← h, sigmaConj_mul, sigmaConj_mul, sigmaConj_inv_sigmaConj, hx]

/-- Group isomorphism `sigmaCentralizer σ δ₁ ≃* sigmaCentralizer σ δ₂` via conjugation by `g`
across `h : sigmaConj σ g δ₁ = δ₂`. -/
def sigmaCentralizerEquiv {σ : G ≃* G} {g δ₁ δ₂ : G} (h : sigmaConj σ g δ₁ = δ₂) :
    sigmaCentralizer σ δ₁ ≃* sigmaCentralizer σ δ₂ where
  toFun x := ⟨g * (x : G) * g⁻¹, conj_mem_sigmaCentralizer h x.2⟩
  invFun y := ⟨g⁻¹ * (y : G) * g, by
    have hsymm : sigmaConj σ g⁻¹ δ₂ = δ₁ := by
      rw [← h, sigmaConj_inv_sigmaConj]
    simpa only [inv_inv] using conj_mem_sigmaCentralizer hsymm y.2⟩
  left_inv x := by
    ext
    group
  right_inv y := by
    ext
    group
  map_mul' x₁ x₂ := by
    ext
    simp only [Subgroup.coe_mul]
    group

/-- Underlying element of `sigmaCentralizerEquiv h x`. -/
@[scoped simp]
theorem coe_sigmaCentralizerEquiv_apply {σ : G ≃* G} {g δ₁ δ₂ : G}
    (h : sigmaConj σ g δ₁ = δ₂) (x : sigmaCentralizer σ δ₁) :
    ((sigmaCentralizerEquiv h x : sigmaCentralizer σ δ₂) : G) = g * (x : G) * g⁻¹ :=
  rfl

/-- Underlying element of `(sigmaCentralizerEquiv h).symm y`. -/
@[scoped simp]
theorem coe_sigmaCentralizerEquiv_symm_apply {σ : G ≃* G} {g δ₁ δ₂ : G}
    (h : sigmaConj σ g δ₁ = δ₂) (y : sigmaCentralizer σ δ₂) :
    (((sigmaCentralizerEquiv h).symm y : sigmaCentralizer σ δ₁) : G) = g⁻¹ * (y : G) * g :=
  rfl

/-- Twisted $\sigma$-conjugate elements have equal `Nat.card` of their twisted centralizers. -/
theorem natCard_sigmaCentralizer_eq_of_isSigmaConj {σ : G ≃* G} {δ₁ δ₂ : G}
    (h : IsSigmaConj σ δ₁ δ₂) :
    Nat.card (sigmaCentralizer σ δ₁) = Nat.card (sigmaCentralizer σ δ₂) := by
  rcases h with ⟨g, hg⟩
  exact Nat.card_congr (sigmaCentralizerEquiv hg).toEquiv

end SigmaConjAction

/-! ### Finite $\sigma$-conjugacy orbits, coset bijection, and class equation -/

section FiniteOrbitStabilizer

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Finite $\sigma$-conjugacy orbit `{sigmaConj σ g δ | g ∈ G}` as a `Finset G`. -/
def sigmaConjOrbit (σ : G ≃* G) (δ : G) : Finset G :=
  Finset.univ.image (fun g : G ↦ sigmaConj σ g δ)

/-- Membership in `sigmaConjOrbit σ δ` characterizes `IsSigmaConj σ δ x`. -/
@[scoped simp]
theorem mem_sigmaConjOrbit_iff (σ : G ≃* G) (δ x : G) :
    x ∈ sigmaConjOrbit σ δ ↔ IsSigmaConj σ δ x := by
  simp [sigmaConjOrbit, IsSigmaConj]

/-- Every element belongs to its own $\sigma$-conjugacy orbit. -/
theorem mem_sigmaConjOrbit_self (σ : G ≃* G) (δ : G) : δ ∈ sigmaConjOrbit σ δ :=
  (mem_sigmaConjOrbit_iff σ δ δ).mpr (IsSigmaConj.refl σ δ)

/-- Every `sigmaConj σ g δ` belongs to `sigmaConjOrbit σ δ`. -/
theorem sigmaConj_mem_sigmaConjOrbit (σ : G ≃* G) (g δ : G) :
    sigmaConj σ g δ ∈ sigmaConjOrbit σ δ :=
  (mem_sigmaConjOrbit_iff σ δ (sigmaConj σ g δ)).mpr ⟨g, rfl⟩

/-- Twisted $\sigma$-conjugate elements share the same orbit finset. -/
theorem sigmaConjOrbit_eq_of_isSigmaConj {σ : G ≃* G} {δ₁ δ₂ : G}
    (h : IsSigmaConj σ δ₁ δ₂) : sigmaConjOrbit σ δ₁ = sigmaConjOrbit σ δ₂ := by
  ext x
  rw [mem_sigmaConjOrbit_iff, mem_sigmaConjOrbit_iff]
  exact ⟨fun h₁ ↦ h.symm.trans h₁, fun h₂ ↦ h.trans h₂⟩

/-- Decidable equality on `SigmaConjClass σ` for finite `G` with `[DecidableEq G]`. -/
scoped instance instDecidableEqSigmaConjClass (σ : G ≃* G) : DecidableEq (SigmaConjClass σ) :=
  fun c₁ c₂ ↦ Quotient.recOnSubsingleton₂ c₁ c₂ (fun δ₁ δ₂ ↦
    decidable_of_iff (∃ g : G, sigmaConj σ g δ₁ = δ₂) SigmaConjClass.mk_eq_mk_iff.symm)

/-- Finiteness instance `Fintype (SigmaConjClass σ)` for finite `G` with `[DecidableEq G]`. -/
scoped instance instFintypeSigmaConjClass (σ : G ≃* G) : Fintype (SigmaConjClass σ) :=
  Fintype.ofSurjective (SigmaConjClass.mk σ) (SigmaConjClass.mk_surjective σ)

/-- Explicit bijection `G ⧸ sigmaCentralizer σ δ ≃ sigmaConjOrbit σ δ`. -/
noncomputable def quotientSigmaCentralizerEquivOrbit (σ : G ≃* G) (δ : G) :
    G ⧸ sigmaCentralizer σ δ ≃ sigmaConjOrbit σ δ :=
  Equiv.ofBijective
    (Quotient.lift
      (fun g : G ↦ (⟨sigmaConj σ g δ, sigmaConj_mem_sigmaConjOrbit σ g δ⟩ : sigmaConjOrbit σ δ))
      (fun g₁ g₂ (hrel : QuotientGroup.leftRel (sigmaCentralizer σ δ) g₁ g₂) ↦ by
        apply Subtype.ext
        have hmem : g₁⁻¹ * g₂ ∈ sigmaCentralizer σ δ := QuotientGroup.leftRel_apply.mp hrel
        rw [mem_sigmaCentralizer_iff] at hmem
        calc
          sigmaConj σ g₁ δ = sigmaConj σ g₁ (sigmaConj σ (g₁⁻¹ * g₂) δ) := by rw [hmem]
          _ = sigmaConj σ (g₁ * (g₁⁻¹ * g₂)) δ := (sigmaConj_mul σ g₁ (g₁⁻¹ * g₂) δ).symm
          _ = sigmaConj σ g₂ δ := by rw [mul_inv_cancel_left]))
    ⟨by
      intro q₁ q₂ hq
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      have heq : sigmaConj σ g₁ δ = sigmaConj σ g₂ δ := congrArg Subtype.val hq
      rw [QuotientGroup.eq, mem_sigmaCentralizer_iff, sigmaConj_mul, ← heq,
        sigmaConj_inv_sigmaConj],
      by
      rintro ⟨x, hx⟩
      obtain ⟨g, rfl⟩ := (mem_sigmaConjOrbit_iff σ δ x).mp hx
      exact ⟨QuotientGroup.mk g, rfl⟩⟩

/-- Evaluation of `quotientSigmaCentralizerEquivOrbit` on a left coset `QuotientGroup.mk g`. -/
@[scoped simp]
theorem quotientSigmaCentralizerEquivOrbit_mk (σ : G ≃* G) (δ g : G) :
    ((quotientSigmaCentralizerEquivOrbit σ δ (QuotientGroup.mk g) : sigmaConjOrbit σ δ) : G) =
      sigmaConj σ g δ :=
  rfl

/-- **Lagrange Orbit-Stabilizer Theorem for $\sigma$-Conjugacy**:
`(sigmaConjOrbit σ δ).card * Fintype.card (sigmaCentralizer σ δ) = Fintype.card G`. -/
theorem card_sigmaConjOrbit_mul_card_sigmaCentralizer (σ : G ≃* G) (δ : G) :
    (sigmaConjOrbit σ δ).card * Fintype.card (sigmaCentralizer σ δ) = Fintype.card G := by
  have hcoset : Fintype.card (G ⧸ sigmaCentralizer σ δ) = (sigmaConjOrbit σ δ).card := by
    calc
      Fintype.card (G ⧸ sigmaCentralizer σ δ) = Fintype.card (sigmaConjOrbit σ δ) :=
        Fintype.card_congr (quotientSigmaCentralizerEquivOrbit σ δ)
      _ = (sigmaConjOrbit σ δ).card := Fintype.card_coe (sigmaConjOrbit σ δ)
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (sigmaCentralizer σ δ)
  simp only [Nat.card_eq_fintype_card] at hlag
  rw [← hcoset, hlag]

/-- Twisted $\sigma$-conjugate elements in a finite group have equal `Fintype.card` of their
twisted centralizers. -/
theorem card_sigmaCentralizer_eq_of_isSigmaConj {σ : G ≃* G} {δ₁ δ₂ : G}
    (h : IsSigmaConj σ δ₁ δ₂) :
    Fintype.card (sigmaCentralizer σ δ₁) = Fintype.card (sigmaCentralizer σ δ₂) := by
  simpa only [Nat.card_eq_fintype_card] using natCard_sigmaCentralizer_eq_of_isSigmaConj h

/-- Finite fiber `{δ ∈ G | SigmaConjClass.mk σ δ = c}` of `c : SigmaConjClass σ`. -/
def sigmaConjClassFinset (σ : G ≃* G) (c : SigmaConjClass σ) : Finset G :=
  Finset.univ.filter (fun δ : G ↦ SigmaConjClass.mk σ δ = c)

/-- Membership in `sigmaConjClassFinset σ c`. -/
@[scoped simp]
theorem mem_sigmaConjClassFinset_iff (σ : G ≃* G) (c : SigmaConjClass σ) (δ : G) :
    δ ∈ sigmaConjClassFinset σ c ↔ SigmaConjClass.mk σ δ = c := by
  simp [sigmaConjClassFinset]

/-- The class fiber of `SigmaConjClass.mk σ δ` coincides with `sigmaConjOrbit σ δ`. -/
theorem sigmaConjClassFinset_mk (σ : G ≃* G) (δ : G) :
    sigmaConjClassFinset σ (SigmaConjClass.mk σ δ) = sigmaConjOrbit σ δ := by
  ext x
  rw [mem_sigmaConjClassFinset_iff, SigmaConjClass.mk_eq_mk_iff, mem_sigmaConjOrbit_iff,
    isSigmaConj_comm]

/-- **Class Partition Formula**: the cardinalities of `sigmaConjClassFinset σ c` sum to
`Fintype.card G`. -/
theorem sum_card_sigmaConjClassFinset (σ : G ≃* G) :
    ∑ c : SigmaConjClass σ, (sigmaConjClassFinset σ c).card = Fintype.card G := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := SigmaConjClass.mk σ) (s := (Finset.univ : Finset G))
    (t := (Finset.univ : Finset (SigmaConjClass σ)))
    (fun δ _ ↦ Finset.mem_univ (SigmaConjClass.mk σ δ))
  simpa only [Finset.card_univ, sigmaConjClassFinset] using hpart.symm

/-- Orbit-stabilizer identity for the class fiber of `δ`. -/
theorem card_sigmaConjClassFinset_mk_mul_card_sigmaCentralizer (σ : G ≃* G) (δ : G) :
    (sigmaConjClassFinset σ (SigmaConjClass.mk σ δ)).card *
      Fintype.card (sigmaCentralizer σ δ) = Fintype.card G := by
  rw [sigmaConjClassFinset_mk]
  exact card_sigmaConjOrbit_mul_card_sigmaCentralizer σ δ

end FiniteOrbitStabilizer

/-! ### Part III: Iterated Frobenius twisted norm and Kottwitz conjugacy descent -/

section TwistedNormGeneral

variable {G H : Type*} [Group G] [Group H]

/-- The $r$-fold Frobenius iterated twisted norm
$N_r(\delta) = \delta \cdot \sigma(\delta) \cdots \sigma^{r - 1}(\delta)$. -/
def twistedNorm (σ : G ≃* G) : ℕ → G → G
  | 0, _ => 1
  | r + 1, δ => twistedNorm σ r δ * (σ ^ r) δ

/-- Zero-fold twisted norm equals `1`. -/
@[scoped simp]
theorem twistedNorm_zero (σ : G ≃* G) (δ : G) : twistedNorm σ 0 δ = 1 :=
  rfl

/-- Right recursion formula `N_{r+1}(δ) = N_r(δ) * (σ ^ r) δ`. -/
theorem twistedNorm_succ_right (σ : G ≃* G) (r : ℕ) (δ : G) :
    twistedNorm σ (r + 1) δ = twistedNorm σ r δ * (σ ^ r) δ :=
  rfl

/-- Left recursion formula `N_{r+1}(δ) = δ * σ (N_r(δ))`. -/
theorem twistedNorm_succ_left (σ : G ≃* G) (r : ℕ) (δ : G) :
    twistedNorm σ (r + 1) δ = δ * σ (twistedNorm σ r δ) := by
  induction r with
  | zero => simp [twistedNorm]
  | succ r ih =>
    calc
      twistedNorm σ (r + 1 + 1) δ = twistedNorm σ (r + 1) δ * (σ ^ (r + 1)) δ := rfl
      _ = (δ * σ (twistedNorm σ r δ)) * (σ * σ ^ r) δ := by rw [ih, pow_succ']
      _ = δ * (σ (twistedNorm σ r δ) * σ ((σ ^ r) δ)) := by rw [MulAut.mul_apply, mul_assoc]
      _ = δ * σ (twistedNorm σ (r + 1) δ) := by rw [← map_mul, twistedNorm_succ_right]

/-- One-fold twisted norm `twistedNorm σ 1 δ = δ`. -/
@[scoped simp]
theorem twistedNorm_one_step (σ : G ≃* G) (δ : G) : twistedNorm σ 1 δ = δ := by
  simp [twistedNorm]

/-- Two-fold twisted norm `twistedNorm σ 2 δ = δ * σ δ`. -/
theorem twistedNorm_two (σ : G ≃* G) (δ : G) : twistedNorm σ 2 δ = δ * σ δ := by
  rw [twistedNorm_succ_left, twistedNorm_one_step]

/-- Twisted norm of `1` equals `1` for every `r : ℕ`. -/
@[scoped simp]
theorem twistedNorm_one_elem (σ : G ≃* G) (r : ℕ) : twistedNorm σ r 1 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [twistedNorm_succ_right, ih]

/-- Cocycle addition law
`twistedNorm σ (r + s) δ = twistedNorm σ r δ * (σ ^ r) (twistedNorm σ s δ)`. -/
theorem twistedNorm_add (σ : G ≃* G) (r s : ℕ) (δ : G) :
    twistedNorm σ (r + s) δ = twistedNorm σ r δ * (σ ^ r) (twistedNorm σ s δ) := by
  induction s with
  | zero => simp [twistedNorm]
  | succ s ih =>
    calc
      twistedNorm σ (r + (s + 1)) δ = twistedNorm σ (r + s) δ * (σ ^ (r + s)) δ := rfl
      _ = (twistedNorm σ r δ * (σ ^ r) (twistedNorm σ s δ)) * (σ ^ r * σ ^ s) δ := by
        rw [ih, pow_add]
      _ = twistedNorm σ r δ * ((σ ^ r) (twistedNorm σ s δ) * (σ ^ r) ((σ ^ s) δ)) := by
        rw [MulAut.mul_apply, mul_assoc]
      _ = twistedNorm σ r δ * (σ ^ r) (twistedNorm σ (s + 1) δ) := by
        rw [← map_mul, twistedNorm_succ_right]

/-- For `MulEquiv.refl G`, `twistedNorm` recovers the ordinary power `δ ^ r`. -/
@[scoped simp]
theorem twistedNorm_refl (r : ℕ) (δ : G) : twistedNorm (MulEquiv.refl G) r δ = δ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      twistedNorm (MulEquiv.refl G) (r + 1) δ
          = twistedNorm (MulEquiv.refl G) r δ * ((1 : G ≃* G) ^ r) δ := rfl
      _ = δ ^ r * δ := by rw [ih, one_pow, MulAut.one_apply]
      _ = δ ^ (r + 1) := (pow_succ δ r).symm

/-- Whenever `(σ ^ r) δ = δ`, `σ (twistedNorm σ r δ) = δ⁻¹ * twistedNorm σ r δ * δ`. -/
theorem sigma_twistedNorm_eq_conj_of_pow_apply_eq {σ : G ≃* G} {r : ℕ} {δ : G}
    (hδ : (σ ^ r) δ = δ) :
    σ (twistedNorm σ r δ) = δ⁻¹ * twistedNorm σ r δ * δ := by
  have hlr : δ * σ (twistedNorm σ r δ) = twistedNorm σ r δ * δ := by
    calc
      δ * σ (twistedNorm σ r δ) = twistedNorm σ (r + 1) δ := (twistedNorm_succ_left σ r δ).symm
      _ = twistedNorm σ r δ * (σ ^ r) δ := rfl
      _ = twistedNorm σ r δ * δ := by rw [hδ]
  calc
    σ (twistedNorm σ r δ) = δ⁻¹ * (δ * σ (twistedNorm σ r δ)) := by rw [inv_mul_cancel_left]
    _ = δ⁻¹ * twistedNorm σ r δ * δ := by rw [hlr, mul_assoc]

/-- When `σ ^ r = 1`, `twistedNorm σ (k * r) δ = (twistedNorm σ r δ) ^ k`. -/
theorem twistedNorm_mul_of_pow_eq_one {σ : G ≃* G} {r : ℕ} (hσ : σ ^ r = 1)
    (k : ℕ) (δ : G) :
    twistedNorm σ (k * r) δ = (twistedNorm σ r δ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, twistedNorm_add, ih, mul_comm k r, pow_mul, hσ, one_pow, MulAut.one_apply,
      pow_succ]

/-- Iterates of intertwined automorphisms remain intertwined by `f : G →* H`. -/
theorem map_pow_aut {σ : G ≃* G} {τ : H ≃* H} (f : G →* H)
    (hf : ∀ g : G, f (σ g) = τ (f g)) (r : ℕ) (g : G) :
    f ((σ ^ r) g) = (τ ^ r) (f g) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, hf, ih]

/-- Equivariant group homomorphisms commute with `twistedNorm`. -/
theorem map_twistedNorm {σ : G ≃* G} {τ : H ≃* H} (f : G →* H)
    (hf : ∀ g : G, f (σ g) = τ (f g)) (r : ℕ) (δ : G) :
    f (twistedNorm σ r δ) = twistedNorm τ r (f δ) := by
  induction r with
  | zero => simp
  | succ r ih => rw [twistedNorm_succ_right, twistedNorm_succ_right, map_mul, ih, map_pow_aut f hf]

/-- **Fundamental Telescoping Coboundary Identity**:
`twistedNorm σ r (sigmaConj σ g δ) = g * twistedNorm σ r δ * ((σ ^ r) g)⁻¹`. -/
theorem twistedNorm_sigmaConj (σ : G ≃* G) (r : ℕ) (g δ : G) :
    twistedNorm σ r (sigmaConj σ g δ) = g * twistedNorm σ r δ * ((σ ^ r) g)⁻¹ := by
  induction r with
  | zero => simp [twistedNorm]
  | succ r ih =>
    have hpow : (σ ^ r) (σ g) = (σ ^ (r + 1)) g := by rw [pow_succ, MulAut.mul_apply]
    calc
      twistedNorm σ (r + 1) (sigmaConj σ g δ)
          = twistedNorm σ r (sigmaConj σ g δ) * (σ ^ r) (sigmaConj σ g δ) := rfl
      _ = (g * twistedNorm σ r δ * ((σ ^ r) g)⁻¹) *
            ((σ ^ r) g * (σ ^ r) δ * ((σ ^ r) (σ g))⁻¹) := by
        rw [ih, sigmaConj_def, map_mul, map_mul, map_inv]
      _ = g * (twistedNorm σ r δ * (σ ^ r) δ) * ((σ ^ (r + 1)) g)⁻¹ := by
        rw [hpow]
        group
      _ = g * twistedNorm σ (r + 1) δ * ((σ ^ (r + 1)) g)⁻¹ := rfl

/-- Telescoping product of a $\sigma$-coboundary `g * (σ g)⁻¹` equals `g * ((σ ^ r) g)⁻¹`. -/
theorem twistedNorm_coboundary (σ : G ≃* G) (r : ℕ) (g : G) :
    twistedNorm σ r (g * (σ g)⁻¹) = g * ((σ ^ r) g)⁻¹ := by
  simpa only [sigmaConj_one_right, twistedNorm_one_elem, mul_one] using
    twistedNorm_sigmaConj σ r g 1

/-- **Pointwise Kottwitz Norm Conjugacy Descent**: if `sigmaConj σ g δ₁ = δ₂` and `(σ ^ r) g = g`,
then `IsConj (twistedNorm σ r δ₁) (twistedNorm σ r δ₂)`. -/
theorem isConj_twistedNorm_of_sigmaConj_of_pow_apply_eq {σ : G ≃* G} {r : ℕ} {g δ₁ δ₂ : G}
    (hconj : sigmaConj σ g δ₁ = δ₂) (hg : (σ ^ r) g = g) :
    IsConj (twistedNorm σ r δ₁) (twistedNorm σ r δ₂) := by
  rw [isConj_iff]
  refine ⟨g, ?_⟩
  have hnorm := twistedNorm_sigmaConj σ r g δ₁
  rw [hconj, hg] at hnorm
  exact hnorm.symm

/-- **Kottwitz Norm Conjugacy Descent**: whenever `σ ^ r = 1`, `IsSigmaConj σ δ₁ δ₂` implies
`IsConj (twistedNorm σ r δ₁) (twistedNorm σ r δ₂)`. -/
theorem IsSigmaConj.isConj_twistedNorm {σ : G ≃* G} {r : ℕ} (hσ : σ ^ r = 1)
    {δ₁ δ₂ : G} (h : IsSigmaConj σ δ₁ δ₂) :
    IsConj (twistedNorm σ r δ₁) (twistedNorm σ r δ₂) := by
  rcases h with ⟨g, hg⟩
  refine isConj_twistedNorm_of_sigmaConj_of_pow_apply_eq hg ?_
  rw [hσ, MulAut.one_apply]

/-- Well-defined Kottwitz norm map `SigmaConjClass σ → ConjClasses G` when `σ ^ r = 1`. -/
def twistedNormConjClass {σ : G ≃* G} {r : ℕ} (hσ : σ ^ r = 1) :
    SigmaConjClass σ → ConjClasses G :=
  Quotient.lift (fun δ ↦ ConjClasses.mk (twistedNorm σ r δ))
    (fun _ _ h ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (h.isConj_twistedNorm hσ))

/-- Evaluation of `twistedNormConjClass` on `[δ]_σ`. -/
@[scoped simp]
theorem twistedNormConjClass_mk {σ : G ≃* G} {r : ℕ} (hσ : σ ^ r = 1) (δ : G) :
    twistedNormConjClass hσ (SigmaConjClass.mk σ δ) = ConjClasses.mk (twistedNorm σ r δ) :=
  rfl

/-- `twistedNormConjClass` preserves the distinguished identity class `1`. -/
@[scoped simp]
theorem twistedNormConjClass_one {σ : G ≃* G} {r : ℕ} (hσ : σ ^ r = 1) :
    twistedNormConjClass hσ (1 : SigmaConjClass σ) = 1 := by
  change ConjClasses.mk (twistedNorm σ r 1) = 1
  rw [twistedNorm_one_elem, ConjClasses.one_eq_mk_one]

/-- Every `x ∈ sigmaCentralizer σ δ` fixed by `σ ^ r` commutes with `twistedNorm σ r δ`. -/
theorem mem_centralizer_twistedNorm_of_mem_sigmaCentralizer {σ : G ≃* G} {r : ℕ} {δ x : G}
    (hx : x ∈ sigmaCentralizer σ δ) (hfix : (σ ^ r) x = x) :
    x ∈ Subgroup.centralizer {twistedNorm σ r δ} := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  have hnorm := twistedNorm_sigmaConj σ r x δ
  rw [mem_sigmaCentralizer_iff.mp hx, hfix] at hnorm
  exact mul_inv_eq_iff_eq_mul.mp hnorm.symm

/-- **Twisted Centralizer Inclusion**: whenever `σ ^ r = 1`,
`sigmaCentralizer σ δ ≤ Subgroup.centralizer {twistedNorm σ r δ}`. -/
theorem sigmaCentralizer_le_centralizer_twistedNorm {σ : G ≃* G} {r : ℕ}
    (hσ : σ ^ r = 1) (δ : G) :
    sigmaCentralizer σ δ ≤ Subgroup.centralizer {twistedNorm σ r δ} := by
  intro x hx
  refine mem_centralizer_twistedNorm_of_mem_sigmaCentralizer hx ?_
  rw [hσ, MulAut.one_apply]

end TwistedNormGeneral

section CommGroupNorm

variable {A : Type*} [CommGroup A]

/-- On a commutative group `A`, `twistedNorm σ r` is multiplicative. -/
theorem twistedNorm_mul (σ : A ≃* A) (r : ℕ) (δ₁ δ₂ : A) :
    twistedNorm σ r (δ₁ * δ₂) = twistedNorm σ r δ₁ * twistedNorm σ r δ₂ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [twistedNorm_succ_right, twistedNorm_succ_right, twistedNorm_succ_right, ih, map_mul]
    exact mul_mul_mul_comm (twistedNorm σ r δ₁) (twistedNorm σ r δ₂) ((σ ^ r) δ₁) ((σ ^ r) δ₂)

/-- On a commutative group `A`, `twistedNorm σ r` commutes with inversion. -/
theorem twistedNorm_inv (σ : A ≃* A) (r : ℕ) (δ : A) :
    twistedNorm σ r δ⁻¹ = (twistedNorm σ r δ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← twistedNorm_mul, inv_mul_cancel, twistedNorm_one_elem]

/-- Bundled group homomorphism `A →* A` given by `twistedNorm σ r` on a commutative group `A`. -/
def twistedNormMonoidHom (σ : A ≃* A) (r : ℕ) : A →* A where
  toFun := twistedNorm σ r
  map_one' := twistedNorm_one_elem σ r
  map_mul' := twistedNorm_mul σ r

/-- Evaluation of `twistedNormMonoidHom`. -/
@[scoped simp]
theorem twistedNormMonoidHom_apply (σ : A ≃* A) (r : ℕ) (δ : A) :
    twistedNormMonoidHom σ r δ = twistedNorm σ r δ :=
  rfl

end CommGroupNorm

/-! ### Part IV: Ground producers and sharpness counterexamples -/

/-! #### Producer 1: `Equiv.Perm (Fin 3)` under transposition conjugation -/

section ProducerPermFin3

/-- The transposition `(0 1)` in `Equiv.Perm (Fin 3)`. -/
def permSwap01 : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1

/-- The transposition `(1 2)` in `Equiv.Perm (Fin 3)`. -/
def permSwap12 : Equiv.Perm (Fin 3) :=
  Equiv.swap 1 2

/-- The $3$-cycle `(0 1 2) = (0 1) * (1 2)` in `Equiv.Perm (Fin 3)`. -/
def permCycle012 : Equiv.Perm (Fin 3) :=
  permSwap01 * permSwap12

/-- Automorphism of `Equiv.Perm (Fin 3)` given by conjugation by `permSwap01 = (0 1)`. -/
def permSwapConjAut : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) :=
  MulAut.conj permSwap01

/-- Conjugation by `(0 1)` has period `2`: `permSwapConjAut ^ 2 = 1`. -/
theorem permSwapConjAut_sq : permSwapConjAut ^ 2 = 1 := by
  ext g i
  revert i g
  decide

/-- `permSwapConjAut` is nontrivial on `Equiv.Perm (Fin 3)`. -/
theorem permSwapConjAut_ne_one : permSwapConjAut ≠ 1 := by
  intro h
  have h12 : permSwapConjAut permSwap12 0 = (1 : MulAut (Equiv.Perm (Fin 3))) permSwap12 0 :=
    congrArg (fun φ : MulAut (Equiv.Perm (Fin 3)) ↦ φ permSwap12 0) h
  revert h12
  decide

/-- The $\sigma$-conjugacy orbit of `(0 1)` under `permSwapConjAut` has cardinality `1`. -/
theorem card_sigmaConjOrbit_permSwap01 :
    (sigmaConjOrbit permSwapConjAut permSwap01).card = 1 := by
  decide

/-- The twisted centralizer of `(0 1)` under `permSwapConjAut` has order `6`. -/
theorem card_sigmaCentralizer_permSwap01 :
    Fintype.card (sigmaCentralizer permSwapConjAut permSwap01) = 6 := by
  decide

/-- The $\sigma$-conjugacy orbit of `1` under `permSwapConjAut` has cardinality `3` ($A_3$). -/
theorem card_sigmaConjOrbit_permOne :
    (sigmaConjOrbit permSwapConjAut 1).card = 3 := by
  decide

/-- The twisted centralizer of `1` under `permSwapConjAut` has order `2` (`{1, (0 1)}`). -/
theorem card_sigmaCentralizer_permOne :
    Fintype.card (sigmaCentralizer permSwapConjAut 1) = 2 := by
  decide

/-- The $\sigma$-conjugacy orbit of `(1 2)` under `permSwapConjAut` has cardinality `2`. -/
theorem card_sigmaConjOrbit_permSwap12 :
    (sigmaConjOrbit permSwapConjAut permSwap12).card = 2 := by
  decide

/-- The twisted centralizer of `(1 2)` under `permSwapConjAut` has order `3`. -/
theorem card_sigmaCentralizer_permSwap12 :
    Fintype.card (sigmaCentralizer permSwapConjAut permSwap12) = 3 := by
  decide

/-- The $2$-fold twisted norm of `(0 1)` under `permSwapConjAut` equals `1`. -/
theorem twistedNorm_permSwap01 :
    twistedNorm permSwapConjAut 2 permSwap01 = 1 := by
  decide

/-- The $2$-fold twisted norm of `(1 2)` under `permSwapConjAut` equals `permCycle012`. -/
theorem twistedNorm_permSwap12 :
    twistedNorm permSwapConjAut 2 permSwap12 = permCycle012 := by
  decide

/-- `Equiv.Perm (Fin 3)` splits into `3` $\sigma$-conjugacy classes under `permSwapConjAut`. -/
theorem card_sigmaConjClass_permSwapConjAut :
    Fintype.card (SigmaConjClass permSwapConjAut) = 3 := by
  decide

end ProducerPermFin3

/-! #### Producer 2: Inversion on commutative groups, `ZMod n`, and `Multiplicative (ZMod 6)` -/

section ProducerCommInv

/-- Inversion automorphism `x ↦ x⁻¹` on any commutative group `A`. -/
def commInvAut (A : Type*) [CommGroup A] : A ≃* A where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by rw [mul_inv_rev, mul_comm]

/-- Evaluation of `commInvAut`. -/
@[scoped simp]
theorem commInvAut_apply {A : Type*} [CommGroup A] (x : A) : commInvAut A x = x⁻¹ :=
  rfl

/-- Period-`2` identity `(commInvAut A) ^ 2 = 1`. -/
theorem commInvAut_sq (A : Type*) [CommGroup A] : commInvAut A ^ 2 = 1 := by
  ext x
  simp [sq]

/-- Under `commInvAut A`, twisted conjugation acts as `sigmaConj (commInvAut A) g δ = g ^ 2 * δ`. -/
theorem sigmaConj_commInvAut {A : Type*} [CommGroup A] (g δ : A) :
    sigmaConj (commInvAut A) g δ = g ^ 2 * δ := by
  rw [sigmaConj_def, commInvAut_apply, inv_inv, sq]
  exact mul_right_comm g δ g

/-- Every element of a commutative group has trivial $2$-fold twisted norm under `commInvAut`. -/
@[scoped simp]
theorem twistedNorm_commInvAut_two {A : Type*} [CommGroup A] (δ : A) :
    twistedNorm (commInvAut A) 2 δ = 1 := by
  rw [twistedNorm_two, commInvAut_apply, mul_inv_cancel]

/-- Inversion automorphism on `Multiplicative (ZMod n)` for arbitrary `n : ℕ`. -/
abbrev zmodInvAut (n : ℕ) : Multiplicative (ZMod n) ≃* Multiplicative (ZMod n) :=
  commInvAut (Multiplicative (ZMod n))

/-- Every `δ : Multiplicative (ZMod n)` has `twistedNorm (zmodInvAut n) 2 δ = 1`. -/
theorem twistedNorm_zmodInvAut_two (n : ℕ) (δ : Multiplicative (ZMod n)) :
    twistedNorm (zmodInvAut n) 2 δ = 1 :=
  twistedNorm_commInvAut_two δ

/-- Inversion automorphism on `Multiplicative (ZMod 6)`. -/
abbrev zmod6InvAut : Multiplicative (ZMod 6) ≃* Multiplicative (ZMod 6) :=
  zmodInvAut 6

/-- Period-`2` identity `zmod6InvAut ^ 2 = 1`. -/
theorem zmod6InvAut_sq : zmod6InvAut ^ 2 = 1 :=
  commInvAut_sq (Multiplicative (ZMod 6))

/-- Generator `Multiplicative.ofAdd 1` of `Multiplicative (ZMod 6)`. -/
def zmod6Gen : Multiplicative (ZMod 6) :=
  Multiplicative.ofAdd 1

/-- In `Multiplicative (ZMod 6)`, `1` and `zmod6Gen` are NOT $\sigma$-conjugate under
`zmod6InvAut`. -/
theorem not_isSigmaConj_zmod6_one_gen : ¬ IsSigmaConj zmod6InvAut 1 zmod6Gen := by
  rw [← mem_sigmaConjOrbit_iff]
  decide

/-- The $\sigma$-conjugacy orbit of `1` in `Multiplicative (ZMod 6)` has cardinality `3`. -/
theorem card_sigmaConjOrbit_zmod6_one : (sigmaConjOrbit zmod6InvAut 1).card = 3 := by
  decide

/-- The twisted centralizer of `1` in `Multiplicative (ZMod 6)` has order `2`. -/
theorem card_sigmaCentralizer_zmod6_one : Fintype.card (sigmaCentralizer zmod6InvAut 1) = 2 := by
  decide

/-- `SigmaConjClass zmod6InvAut` has exactly `2` classes. -/
theorem card_sigmaConjClass_zmod6InvAut : Fintype.card (SigmaConjClass zmod6InvAut) = 2 := by
  decide

/-- **Non-Injectivity of Kottwitz Norm Descent (Abelian Torus Phenomenon)**: on
`Multiplicative (ZMod 6)`, `twistedNormConjClass zmod6InvAut_sq` fails to be injective. -/
theorem not_injective_twistedNormConjClass_zmod6 :
    ¬ Function.Injective (twistedNormConjClass zmod6InvAut_sq) := by
  intro hinj
  have heq :
      twistedNormConjClass zmod6InvAut_sq (SigmaConjClass.mk zmod6InvAut 1) =
        twistedNormConjClass zmod6InvAut_sq (SigmaConjClass.mk zmod6InvAut zmod6Gen) := by
    simp only [twistedNormConjClass_mk, twistedNorm_commInvAut_two]
  exact not_isSigmaConj_zmod6_one_gen (SigmaConjClass.mk_eq_mk_iff.mp (hinj heq))

end ProducerCommInv

/-! #### Producer 3: Contragredient transpose-inverse on `GL (Fin 2) (ZMod 2)` -/

section ProducerGL2ZMod2

open scoped Matrix

/-- Contragredient transpose-inverse automorphism `A ↦ (Aᵀ)⁻¹` on
`Matrix.GeneralLinearGroup n R`. -/
def glTransposeInvAut (n : Type*) (R : Type*) [DecidableEq n] [Fintype n] [CommRing R] :
    Matrix.GeneralLinearGroup n R ≃* Matrix.GeneralLinearGroup n R where
  toFun A :=
    { val := (↑A⁻¹ : Matrix n n R)ᵀ
      inv := (↑A : Matrix n n R)ᵀ
      val_inv := by rw [← Matrix.transpose_mul, A.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, A.inv_mul, Matrix.transpose_one] }
  invFun A :=
    { val := (↑A⁻¹ : Matrix n n R)ᵀ
      inv := (↑A : Matrix n n R)ᵀ
      val_inv := by rw [← Matrix.transpose_mul, A.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, A.inv_mul, Matrix.transpose_one] }
  left_inv A := by
    ext i j
    rfl
  right_inv A := by
    ext i j
    rfl
  map_mul' A B := by
    ext i j
    change ((↑(B⁻¹ * A⁻¹) : Matrix n n R)ᵀ) i j =
      ((↑A⁻¹ : Matrix n n R)ᵀ * (↑B⁻¹ : Matrix n n R)ᵀ) i j
    rw [Units.val_mul, Matrix.transpose_mul]

/-- Matrix value of `glTransposeInvAut n R A` is `(A⁻¹).valᵀ`. -/
@[scoped simp]
theorem coe_glTransposeInvAut_apply {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    (A : Matrix.GeneralLinearGroup n R) :
    (glTransposeInvAut n R A).val = (A⁻¹).valᵀ :=
  rfl

/-- `glTransposeInvAut n R` is an involution: `(glTransposeInvAut n R) ^ 2 = 1`. -/
theorem glTransposeInvAut_sq (n : Type*) (R : Type*) [DecidableEq n] [Fintype n] [CommRing R] :
    glTransposeInvAut n R ^ 2 = 1 := by
  ext A i j
  change ((glTransposeInvAut n R).symm (glTransposeInvAut n R A)).val i j = A.val i j
  rw [MulEquiv.symm_apply_apply]

/-- Matrix value of `sigmaConj (glTransposeInvAut n R) g δ` is congruence `g * δ * gᵀ`. -/
theorem coe_sigmaConj_glTransposeInvAut {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    (g δ : Matrix.GeneralLinearGroup n R) :
    (sigmaConj (glTransposeInvAut n R) g δ).val = g.val * δ.val * g.valᵀ :=
  rfl

/-- Contragredient transpose-inverse automorphism on `GL (Fin 2) (ZMod 2)`. -/
abbrev gl2ZMod2Aut :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) :=
  glTransposeInvAut (Fin 2) (ZMod 2)

/-- Involution identity `gl2ZMod2Aut ^ 2 = 1`. -/
theorem gl2ZMod2Aut_sq : gl2ZMod2Aut ^ 2 = 1 :=
  glTransposeInvAut_sq (Fin 2) (ZMod 2)

/-- Underlying $2 \times 2$ coordinate-swap matrix over `ZMod 2`. -/
def gl2SwapMatrix : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1

/-- Underlying $2 \times 2$ upper-triangular transvection matrix over `ZMod 2`. -/
def gl2TransvectionMatrix : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 0 else 1

/-- Standard symplectic / swap element `[[0, 1], [1, 0]]` in `GL (Fin 2) (ZMod 2)`. -/
def gl2Swap : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) where
  val := gl2SwapMatrix
  inv := gl2SwapMatrix
  val_inv := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, gl2SwapMatrix,
      Matrix.of_apply, Matrix.one_apply]
    decide
  inv_val := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, gl2SwapMatrix,
      Matrix.of_apply, Matrix.one_apply]
    decide

/-- Upper-triangular transvection `[[1, 1], [0, 1]]` in `GL (Fin 2) (ZMod 2)`. -/
def gl2Transvection : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) where
  val := gl2TransvectionMatrix
  inv := gl2TransvectionMatrix
  val_inv := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, gl2TransvectionMatrix,
      Matrix.of_apply, Matrix.one_apply]
    decide
  inv_val := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, gl2TransvectionMatrix,
      Matrix.of_apply, Matrix.one_apply]
    decide

/-- `gl2ZMod2Aut` is nontrivial because `gl2Transvection` is asymmetric. -/
theorem gl2ZMod2Aut_ne_one : gl2ZMod2Aut ≠ 1 := by
  intro h
  have hentry : (gl2ZMod2Aut gl2Transvection).val 1 0 =
      ((1 : MulAut (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))) gl2Transvection).val 1 0 :=
    congrArg (fun φ : MulAut (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) ↦
      (φ gl2Transvection).val 1 0) h
  revert hentry
  decide

/-- `GL (Fin 2) (ZMod 2)` has cardinality `6`. -/
theorem card_gl2ZMod2 : Fintype.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) = 6 := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field (𝔽 := ZMod 2) 2]
  simp [Fin.prod_univ_two, ZMod.card]

/-- Over `ZMod 2`, every `g ∈ GL (Fin 2) (ZMod 2)` fixes `gl2Swap` under congruence. -/
theorem sigmaConj_gl2Swap (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) :
    sigmaConj gl2ZMod2Aut g gl2Swap = gl2Swap := by
  have hdet : g.val.det = 1 := by
    have hne : g.val.det ≠ 0 := g.det_ne_zero
    revert hne
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) g.val.det with h0 | h1
    · intro hne
      exact absurd h0 hne
    · intro _
      exact h1
  rw [Matrix.det_fin_two] at hdet
  apply Units.ext
  rw [coe_sigmaConj_glTransposeInvAut, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    gl2Swap, gl2SwapMatrix, Matrix.of_apply]
  revert hdet
  generalize g.val 0 0 = a, g.val 0 1 = b, g.val 1 0 = c, g.val 1 1 = d
  revert a b c d
  decide

/-- The twisted centralizer of `gl2Swap` in `GL (Fin 2) (ZMod 2)` is `⊤`. -/
theorem sigmaCentralizer_gl2Swap_eq_top :
    sigmaCentralizer gl2ZMod2Aut gl2Swap = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  rw [mem_sigmaCentralizer_iff]
  exact sigmaConj_gl2Swap g

/-- `Fintype.card` of the twisted centralizer of `gl2Swap` equals `6`. -/
theorem card_sigmaCentralizer_gl2Swap :
    Fintype.card (sigmaCentralizer gl2ZMod2Aut gl2Swap) = 6 := by
  rw [← Nat.card_eq_fintype_card, sigmaCentralizer_gl2Swap_eq_top, Subgroup.card_top,
    Nat.card_eq_fintype_card, card_gl2ZMod2]

/-- The $\sigma$-conjugacy orbit of `gl2Swap` has cardinality `1`. -/
theorem card_sigmaConjOrbit_gl2Swap :
    (sigmaConjOrbit gl2ZMod2Aut gl2Swap).card = 1 := by
  have hlag := card_sigmaConjOrbit_mul_card_sigmaCentralizer gl2ZMod2Aut gl2Swap
  rw [card_sigmaCentralizer_gl2Swap, card_gl2ZMod2] at hlag
  omega

/-- `1` and `gl2Swap` are NOT $\sigma$-conjugate in `GL (Fin 2) (ZMod 2)` under `gl2ZMod2Aut`. -/
theorem not_isSigmaConj_gl2_one_swap : ¬ IsSigmaConj gl2ZMod2Aut 1 gl2Swap := by
  intro h
  rcases h.symm with ⟨g, hg⟩
  rw [sigmaConj_gl2Swap] at hg
  have h00 : gl2Swap.val 0 0 = (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)).val 0 0 :=
    congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) ↦ M.val 0 0) hg
  revert h00
  decide

/-- The $2$-fold twisted norm of `gl2Swap` under `gl2ZMod2Aut` equals `1`. -/
theorem twistedNorm_gl2Swap : twistedNorm gl2ZMod2Aut 2 gl2Swap = 1 := by
  rw [twistedNorm_two]
  apply Units.ext
  rw [Units.val_mul, coe_glTransposeInvAut_apply, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Units.val_one, Matrix.one_apply, gl2Swap, gl2SwapMatrix, Units.inv_mk, Matrix.of_apply]
  decide

/-- **Non-Injectivity of Kottwitz Norm Descent on $\mathrm{GL}_2(\mathbb{F}_2)$**: `[1]_σ` and
`[gl2Swap]_σ` are distinct $\sigma$-conjugacy classes with identical norm class `[1]`. -/
theorem not_injective_twistedNormConjClass_gl2ZMod2 :
    ¬ Function.Injective (twistedNormConjClass gl2ZMod2Aut_sq) := by
  intro hinj
  have heq :
      twistedNormConjClass gl2ZMod2Aut_sq (SigmaConjClass.mk gl2ZMod2Aut 1) =
        twistedNormConjClass gl2ZMod2Aut_sq (SigmaConjClass.mk gl2ZMod2Aut gl2Swap) := by
    rw [twistedNormConjClass_mk, twistedNormConjClass_mk, twistedNorm_one_elem,
      twistedNorm_gl2Swap]
  exact not_isSigmaConj_gl2_one_swap (SigmaConjClass.mk_eq_mk_iff.mp (hinj heq))

/-- `1` and `gl2Transvection` are NOT $\sigma$-conjugate under `gl2ZMod2Aut`. -/
theorem not_isSigmaConj_gl2_one_transvection :
    ¬ IsSigmaConj gl2ZMod2Aut 1 gl2Transvection := by
  rintro ⟨g, hg⟩
  have hsymm : (sigmaConj gl2ZMod2Aut g 1).valᵀ = (sigmaConj gl2ZMod2Aut g 1).val := by
    rw [coe_sigmaConj_glTransposeInvAut, Units.val_one, mul_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [hg] at hsymm
  have hentry : gl2Transvection.valᵀ 0 1 = gl2Transvection.val 0 1 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 1) hsymm
  revert hentry
  decide

/-- The $2$-fold twisted norm of `gl2Transvection` under `gl2ZMod2Aut` is nontrivial (`≠ 1`). -/
theorem twistedNorm_gl2Transvection_ne_one :
    twistedNorm gl2ZMod2Aut 2 gl2Transvection ≠ 1 := by
  intro h
  have hentry : (twistedNorm gl2ZMod2Aut 2 gl2Transvection).val 1 0 =
      (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)).val 1 0 :=
    congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) ↦ M.val 1 0) h
  revert hentry
  decide

end ProducerGL2ZMod2

/-! #### Sharpness of $\sigma^r = 1$ in Kottwitz norm conjugacy descent -/

section SharpnessCounterexamples

/-- Doubling automorphism `ofAdd x ↦ ofAdd (2 * x)` on `Multiplicative (ZMod 5)`. -/
def zmod5DoubleAut : Multiplicative (ZMod 5) ≃* Multiplicative (ZMod 5) where
  toFun x := Multiplicative.ofAdd (2 * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (3 * Multiplicative.toAdd x)
  left_inv x := by
    revert x
    decide
  right_inv x := by
    revert x
    decide
  map_mul' x y := by
    revert x y
    decide

/-- `zmod5DoubleAut` has order `4`, so `zmod5DoubleAut ^ 2 ≠ 1` at `r = 2`. -/
theorem zmod5DoubleAut_sq_ne_one : zmod5DoubleAut ^ 2 ≠ 1 := by
  intro h
  have h1 : (zmod5DoubleAut ^ 2) (Multiplicative.ofAdd 1) =
      (1 : MulAut (Multiplicative (ZMod 5))) (Multiplicative.ofAdd 1) :=
    congrArg (fun φ : MulAut (Multiplicative (ZMod 5)) ↦ φ (Multiplicative.ofAdd 1)) h
  revert h1
  decide

/-- Coboundary element `sigmaConj zmod5DoubleAut (ofAdd 1) 1 = ofAdd 4` in
`Multiplicative (ZMod 5)`. -/
def zmod5SharpElem : Multiplicative (ZMod 5) :=
  sigmaConj zmod5DoubleAut (Multiplicative.ofAdd 1) 1

/-- `1` and `zmod5SharpElem` are $\sigma$-conjugate under `zmod5DoubleAut`. -/
theorem isSigmaConj_zmod5_one_sharpElem : IsSigmaConj zmod5DoubleAut 1 zmod5SharpElem :=
  ⟨Multiplicative.ofAdd 1, rfl⟩

/-- **Abelian Sharpness Counterexample (`σ ^ 2 ≠ 1`)**: `IsSigmaConj zmod5DoubleAut 1
zmod5SharpElem` holds, yet their $2$-fold twisted norms are NOT conjugate in
`Multiplicative (ZMod 5)`. -/
theorem not_isConj_twistedNorm_zmod5_two :
    ¬ IsConj (twistedNorm zmod5DoubleAut 2 1)
        (twistedNorm zmod5DoubleAut 2 zmod5SharpElem) := by
  rw [isConj_iff_eq]
  decide

/-- Automorphism of `Equiv.Perm (Fin 3)` given by conjugation by the $3$-cycle `permCycle012`. -/
def permCycleConjAut : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) :=
  MulAut.conj permCycle012

/-- At `r = 2`, `permCycleConjAut ^ 2 ≠ 1`. -/
theorem permCycleConjAut_sq_ne_one : permCycleConjAut ^ 2 ≠ 1 := by
  intro h
  have h01 : (permCycleConjAut ^ 2) permSwap01 0 =
      (1 : MulAut (Equiv.Perm (Fin 3))) permSwap01 0 :=
    congrArg (fun φ : MulAut (Equiv.Perm (Fin 3)) ↦ φ permSwap01 0) h
  revert h01
  decide

/-- At `r = 3`, `permCycleConjAut ^ 3 = 1`. -/
theorem permCycleConjAut_cube : permCycleConjAut ^ 3 = 1 := by
  ext g i
  revert i g
  decide

/-- Under `permCycleConjAut`, `1` and `permCycle012` are $\sigma$-conjugate via `permSwap01`. -/
theorem isSigmaConj_permCycle_one_cycle : IsSigmaConj permCycleConjAut 1 permCycle012 := by
  refine ⟨permSwap01, ?_⟩
  decide

/-- **Non-Abelian Sharpness Counterexample (`σ ^ 2 ≠ 1` on $S_3$)**: `1` and `permCycle012` are
$\sigma$-conjugate under `permCycleConjAut`, yet their $2$-fold twisted norms are NOT conjugate in
`Equiv.Perm (Fin 3)`. -/
theorem not_isConj_twistedNorm_permCycle_two :
    ¬ IsConj (twistedNorm permCycleConjAut 2 1)
        (twistedNorm permCycleConjAut 2 permCycle012) := by
  rw [twistedNorm_one_elem, isConj_one_right]
  decide

end SharpnessCounterexamples

end KottwitzSigmaConj
