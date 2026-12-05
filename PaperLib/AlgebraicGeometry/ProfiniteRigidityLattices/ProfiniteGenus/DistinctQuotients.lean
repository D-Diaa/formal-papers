module

public import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.ProfiniteGenus.Basic
public import PaperLib.GroupTheory.Quotient.Hopfian
public import TauCeti.GroupTheory.Finiteness

import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.GrothendieckPair
import TauCeti.Topology.Algebra.Group.Profinite.Completion

/-!
# Epimorphism Orbits, Distinct Finite Quotients, and Bounded-Order Abelianization Detection

Two surjective homomorphisms `f₁, f₂ : G →* Q` have the same kernel in `G` iff they differ by
post-composition with `σ : MulAut Q`. This module develops `Group.Epimorphisms G Q`, the free
(`IsCancelSMul`) post-composition action of `MulAut Q`, and its orbit quotient
`Group.DistinctQuotients G Q`: normal-subgroup correspondence
(`Group.distinctQuotientsEquivNormalSubgroup`), `MulAut Q`-equivariant transport across profinite
completion isomorphisms (`Group.epiFiniteEquivOfCompletionEquiv`,
`Group.distinctQuotientsEquivOfCompletionEquiv`), the orbit-stabilizer counting formula
`Nat.card (Epimorphisms G Q) = Nat.card (DistinctQuotients G Q) * Nat.card (MulAut Q)`,
bounded-order finite abelianization detection, and non-FG sharpness
counterexamples (`Multiplicative ℚ` vs `PUnit`, `Multiplicative ℤ` vs `Multiplicative ℤ ×
Multiplicative ℚ`).

## Main declarations

- `Group.Epimorphisms`, `Group.DistinctQuotients`, `Group.Epimorphisms.instMulActionMulAut`,
  `Group.Epimorphisms.instIsCancelSMulMulAut`, `Group.distinctQuotientsEquivNormalSubgroup`,
  `Group.epimorphismsEquivDistinctQuotientsProdMulAut`.
- `Group.epiFiniteEquivOfCompletionEquiv`, `Group.epiFiniteEquivOfCompletionEquiv_smul`,
  `Group.distinctQuotientsEquivOfCompletionEquiv`,
  `Group.ProfinitelyIsomorphic.natCard_epimorphisms_eq`,
  `Group.ProfinitelyIsomorphic.natCard_distinctQuotients_eq`,
  `Group.natCard_epimorphisms_eq_natCard_distinctQuotients_mul`.
- `Group.nonempty_abelianization_mulEquiv_of_surjective`,
  `Group.nonempty_abelianization_mulEquiv_of_natCard_distinctQuotients_eq`,
  `Group.nonempty_abelianization_mulEquiv_of_commGroup_distinctQuotients_eq`,
  `Group.nonempty_abelianization_mulEquiv_of_forall_natCard_distinctQuotients_eq`.
- `Group.profinitelyIsomorphic_multiplicative_rat_punit`,
  `Group.not_nonempty_abelianization_mulEquiv_of_profinitelyIsomorphic_without_fg`,
  `Group.exists_nontrivial_profinitelyIsomorphic_not_abelianization_mulEquiv`,
  `Group.natCard_distinctQuotients_zmod_two_ne_zmod_three`,
  `Group.natCard_distinctQuotients_perm_fin_three_self`,
  `Group.natCard_epimorphisms_perm_fin_three_self`.
-/

public section

open CategoryTheory

namespace Group

universe u v w

section EpimorphismsAndDistinctQuotients

/-- **Surjective group homomorphisms (epimorphisms).** `Group.Epimorphisms G Q` is the type of
surjective group homomorphisms `f : G →* Q`. -/
@[expose]
def Epimorphisms (G : Type u) (Q : Type v) [Group G] [Group Q] : Type (max u v) :=
  { f : G →* Q // Function.Surjective f }

/-- Definitional unfolding of `Group.Epimorphisms`. -/
lemma epimorphisms_def (G : Type u) (Q : Type v) [Group G] [Group Q] :
    Epimorphisms G Q = { f : G →* Q // Function.Surjective f } := by rfl

namespace Epimorphisms

section Basic

variable {G : Type u} {Q : Type v} {R : Type w} [Group G] [Group Q] [Group R]

/-- Bundles `f : G →* Q` and a proof of its surjectivity in `Group.Epimorphisms G Q`. -/
@[expose] def mk (f : G →* Q) (hf : Function.Surjective f) : Epimorphisms G Q := ⟨f, hf⟩

/-- Underlying group homomorphism `G →* Q` of an epimorphism. -/
@[expose] def hom (f : Epimorphisms G Q) : G →* Q := f.1

/-- Every `f : Group.Epimorphisms G Q` is surjective as a group homomorphism. -/
theorem surjective (f : Epimorphisms G Q) : Function.Surjective f.hom := f.2

/-- Function-like coercion evaluating `f : Group.Epimorphisms G Q` on elements of `G`. -/
instance instFunLike : FunLike (Epimorphisms G Q) G Q where
  coe f := f.hom
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- Multiplicative homomorphism class instance for `Group.Epimorphisms G Q`. -/
instance instMonoidHomClass : MonoidHomClass (Epimorphisms G Q) G Q where
  map_mul f := f.hom.map_mul'
  map_one f := f.hom.map_one'

@[simp, grind =]
theorem hom_mk (f : G →* Q) (hf : Function.Surjective f) : (mk f hf).hom = f := by rfl

@[simp, grind =]
theorem mk_apply (f : G →* Q) (hf : Function.Surjective f) (g : G) : mk f hf g = f g := by rfl

@[simp, grind =] theorem hom_apply (f : Epimorphisms G Q) (g : G) : f.hom g = f g := by rfl

@[simp] theorem mk_hom (f : Epimorphisms G Q) : mk f.hom f.surjective = f := by rfl

/-- The forgetful projection `Epimorphisms.hom : Epimorphisms G Q → (G →* Q)` is injective. -/
theorem hom_injective : Function.Injective (hom : Epimorphisms G Q → (G →* Q)) :=
  Subtype.val_injective

/-- Extensionality of epimorphisms by pointwise evaluation on `G`. -/
@[ext] theorem ext {f₁ f₂ : Epimorphisms G Q} (h : ∀ g : G, f₁ g = f₂ g) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Extensionality of epimorphisms via their underlying `MonoidHom`s. -/
theorem ext_hom {f₁ f₂ : Epimorphisms G Q} (h : f₁.hom = f₂.hom) : f₁ = f₂ := Subtype.ext h

variable (G) in
/-- The identity group homomorphism viewed as an epimorphism `G →* G`. -/
def id : Epimorphisms G G := mk (MonoidHom.id G) Function.surjective_id

@[simp] theorem hom_id : (id G).hom = MonoidHom.id G := by rfl

@[simp] theorem id_apply (g : G) : id G g = g := by rfl

/-- A multiplicative group isomorphism `G ≃* Q` viewed as an epimorphism. -/
def ofMulEquiv (e : G ≃* Q) : Epimorphisms G Q := mk e.toMonoidHom e.surjective

@[simp] theorem hom_ofMulEquiv (e : G ≃* Q) : (ofMulEquiv e).hom = e.toMonoidHom := by rfl

@[simp] theorem ofMulEquiv_apply (e : G ≃* Q) (g : G) : ofMulEquiv e g = e g := by rfl

/-- Composition of epimorphisms `G →* Q` and `Q →* R`. -/
def comp (g : Epimorphisms Q R) (f : Epimorphisms G Q) : Epimorphisms G R :=
  mk (g.hom.comp f.hom) (g.surjective.comp f.surjective)

@[simp] theorem hom_comp (g : Epimorphisms Q R) (f : Epimorphisms G Q) :
    (g.comp f).hom = g.hom.comp f.hom := by rfl

@[simp] theorem comp_apply (g : Epimorphisms Q R) (f : Epimorphisms G Q) (x : G) :
    g.comp f x = g (f x) := by rfl

end Basic

section MulAutAction

variable {G : Type u} {Q : Type v} [Group G] [Group Q]

/-- `MulAut Q` acts on `Group.Epimorphisms G Q` by post-composition `(σ • f) g = σ (f g)`. -/
instance instMulActionMulAut : MulAction (MulAut Q) (Epimorphisms G Q) where
  smul σ f := mk (σ.toMonoidHom.comp f.hom) (σ.surjective.comp f.surjective)
  one_smul _ := Subtype.ext (MonoidHom.ext fun _ ↦ rfl)
  mul_smul _ _ _ := Subtype.ext (MonoidHom.ext fun _ ↦ rfl)

@[simp, grind =] theorem hom_smul (σ : MulAut Q) (f : Epimorphisms G Q) :
    (σ • f).hom = σ.toMonoidHom.comp f.hom := by rfl

@[simp, grind =]
theorem smul_apply (σ : MulAut Q) (f : Epimorphisms G Q) (g : G) : (σ • f) g = σ (f g) := by rfl

/-- **Freeness of the `MulAut Q` post-composition action.** Because epimorphisms are surjective,
`MulAut Q` acts freely (`IsCancelSMul`) on `Group.Epimorphisms G Q`. -/
instance instIsCancelSMulMulAut : IsCancelSMul (MulAut Q) (Epimorphisms G Q) where
  right_cancel' σ τ f h := MulEquiv.ext fun q ↦ by
    obtain ⟨g, rfl⟩ := f.surjective q
    simpa only [smul_apply, hom_apply] using DFunLike.congr_fun h g

/-- Any `σ : MulAut Q` fixing an epimorphism `f` under post-composition is the identity. -/
theorem eq_one_of_smul_eq {σ : MulAut Q} {f : Epimorphisms G Q} (h : σ • f = f) : σ = 1 :=
  IsCancelSMul.eq_one_of_smul h

@[simp] theorem smul_eq_self_iff {σ : MulAut Q} {f : Epimorphisms G Q} : σ • f = f ↔ σ = 1 :=
  ⟨eq_one_of_smul_eq, fun h ↦ h ▸ one_smul _ f⟩

/-- Every epimorphism `f : Epimorphisms G Q` has trivial stabilizer in `MulAut Q`. -/
theorem stabilizer_mulAut_eq_bot (f : Epimorphisms G Q) :
    MulAction.stabilizer (MulAut Q) f = ⊥ := IsCancelSMul.stabilizer_eq_bot f

/-- **First isomorphism orbit criterion.** Two epimorphisms `f₁, f₂ : Epimorphisms G Q` lie in the
same `MulAut Q`-orbit if and only if they have the same kernel in `G`. -/
theorem orbitRel_iff_ker_eq {f₁ f₂ : Epimorphisms G Q} :
    MulAction.orbitRel (MulAut Q) (Epimorphisms G Q) f₁ f₂ ↔ f₁.hom.ker = f₂.hom.ker := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun hker ↦ ?_⟩
  · subst hσ; ext g; simp [MonoidHom.mem_ker]
  · let e₁ := QuotientGroup.quotientKerEquivOfSurjective f₁.hom f₁.surjective
    let e₂ := QuotientGroup.quotientKerEquivOfSurjective f₂.hom f₂.surjective
    refine ⟨e₂.symm.trans ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans e₁), ext fun g ↦ ?_⟩
    have hg : e₂.symm (f₂ g) = (QuotientGroup.mk g : G ⧸ f₂.hom.ker) :=
      e₂.symm_apply_eq.mpr (by simp [e₂, QuotientGroup.quotientKerEquivOfSurjective])
    simp [smul_apply, hg, e₁, QuotientGroup.quotientKerEquivOfSurjective]

end MulAutAction

end Epimorphisms

@[simp, grind =]
theorem nonempty_epimorphisms_iff {G : Type u} {Q : Type v} [Group G] [Group Q] :
    Nonempty (Epimorphisms G Q) ↔ ∃ f : G →* Q, Function.Surjective f :=
  ⟨fun ⟨f⟩ ↦ ⟨f.hom, f.surjective⟩, fun ⟨f, hf⟩ ↦ ⟨Epimorphisms.mk f hf⟩⟩

/-- **Distinct quotients isomorphic to `Q`.** `Group.DistinctQuotients G Q` is the orbit quotient
of `Group.Epimorphisms G Q` under post-composition by `MulAut Q`. -/
@[expose]
def DistinctQuotients (G : Type u) (Q : Type v) [Group G] [Group Q] : Type (max u v) :=
  MulAction.orbitRel.Quotient (MulAut Q) (Epimorphisms G Q)

/-- Definitional unfolding of `Group.DistinctQuotients`. -/
lemma distinctQuotients_def (G : Type u) (Q : Type v) [Group G] [Group Q] :
    DistinctQuotients G Q = MulAction.orbitRel.Quotient (MulAut Q) (Epimorphisms G Q) := by rfl

namespace DistinctQuotients

variable {G : Type u} {Q : Type v} [Group G] [Group Q]

/-- Quotient class in `Group.DistinctQuotients G Q` represented by an epimorphism `f`. -/
@[expose] def mk (f : Epimorphisms G Q) : DistinctQuotients G Q := ⟦f⟧

/-- The orbit projection `Epimorphisms G Q → DistinctQuotients G Q` is surjective. -/
theorem mk_surjective : Function.Surjective (mk : Epimorphisms G Q → DistinctQuotients G Q) :=
  Quotient.mk_surjective

@[simp] theorem mk_smul (σ : MulAut Q) (f : Epimorphisms G Q) : mk (σ • f) = mk f :=
  MulAction.orbitRel.Quotient.quotient_smul_eq

/-- Orbit-equivalence characterization of equality in `DistinctQuotients G Q`. -/
@[grind =] theorem mk_eq_mk_iff {f₁ f₂ : Epimorphisms G Q} :
    mk f₁ = mk f₂ ↔ ∃ σ : MulAut Q, σ • f₂ = f₁ := Quotient.eq

/-- Two epimorphisms define the same class in `DistinctQuotients G Q` iff their kernels coincide. -/
theorem mk_eq_mk_iff_ker_eq {f₁ f₂ : Epimorphisms G Q} :
    mk f₁ = mk f₂ ↔ f₁.hom.ker = f₂.hom.ker :=
  Quotient.eq.trans Epimorphisms.orbitRel_iff_ker_eq

end DistinctQuotients

@[simp, grind =]
theorem nonempty_distinctQuotients_iff {G : Type u} {Q : Type v} [Group G] [Group Q] :
    Nonempty (DistinctQuotients G Q) ↔ ∃ f : G →* Q, Function.Surjective f :=
  ⟨fun ⟨q⟩ ↦ let ⟨f, _⟩ := DistinctQuotients.mk_surjective q; ⟨f.hom, f.surjective⟩,
   fun ⟨f, hf⟩ ↦ ⟨DistinctQuotients.mk (Epimorphisms.mk f hf)⟩⟩

/-- **Canonical bijection between `DistinctQuotients G Q` and normal subgroups `N ◁ G` with
`G ⧸ N ≃* Q`.** Sending `[f]` to `ker f` descends along `MulAut Q`-orbits and has inverse sending
`N` to `G →* G ⧸ N` composed with a chosen isomorphism `G ⧸ N ≃* Q`. -/
noncomputable def distinctQuotientsEquivNormalSubgroup (G : Type u) (Q : Type v)
    [Group G] [Group Q] : DistinctQuotients G Q ≃
      { N : Subgroup G // N.Normal ∧ ∀ [N.Normal], Nonempty (G ⧸ N ≃* Q) } where
  toFun := Quotient.lift
    (fun f : Epimorphisms G Q ↦ ⟨f.hom.ker, f.hom.normal_ker,
      fun [_] ↦ ⟨QuotientGroup.quotientKerEquivOfSurjective f.hom f.surjective⟩⟩)
    (fun _ _ h ↦ Subtype.ext (Epimorphisms.orbitRel_iff_ker_eq.mp h))
  invFun N :=
    have : N.1.Normal := N.2.1
    let e : G ⧸ N.1 ≃* Q := Classical.choice N.2.2
    DistinctQuotients.mk (Epimorphisms.mk (e.toMonoidHom.comp (QuotientGroup.mk' N.1))
      (e.surjective.comp (QuotientGroup.mk'_surjective N.1)))
  left_inv q := by
    obtain ⟨f, rfl⟩ := DistinctQuotients.mk_surjective q
    refine DistinctQuotients.mk_eq_mk_iff_ker_eq.mpr ?_
    ext g
    change g ∈ ((Classical.choice _ : G ⧸ f.hom.ker ≃* Q).toMonoidHom.comp
      (QuotientGroup.mk' f.hom.ker)).ker ↔ g ∈ f.hom.ker
    simp [MonoidHom.mem_ker]
  right_inv := fun ⟨N, hN, hiso⟩ ↦ by
    have : N.Normal := hN
    apply Subtype.ext; ext g
    change g ∈ ((Classical.choice hiso : G ⧸ N ≃* Q).toMonoidHom.comp
      (QuotientGroup.mk' N)).ker ↔ g ∈ N
    simp

@[simp] theorem coe_distinctQuotientsEquivNormalSubgroup_mk {G : Type u} {Q : Type v}
    [Group G] [Group Q] (f : Epimorphisms G Q) :
    ((distinctQuotientsEquivNormalSubgroup G Q (DistinctQuotients.mk f)) : Subgroup G) =
      f.hom.ker := by rfl

/-- **Free orbit-product decomposition.** Because `MulAut Q` acts freely on `Epimorphisms G Q`,
`Epimorphisms G Q` is noncomputably equivalent to `DistinctQuotients G Q × MulAut Q`. -/
noncomputable def epimorphismsEquivDistinctQuotientsProdMulAut (G : Type u) (Q : Type v)
    [Group G] [Group Q] : Epimorphisms G Q ≃ DistinctQuotients G Q × MulAut Q :=
  MulAction.selfEquivOrbitsQuotientProd Epimorphisms.stabilizer_mulAut_eq_bot

end EpimorphismsAndDistinctQuotients

section CompletionEquivariance

private abbrev CompletionOf (G : Type u) [Group G] : Type u :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)

variable {G : Type u} {H : Type v} {K : Type*} [Group G] [Group H] [Group K]

private noncomputable def homFiniteEquivAux (e : CompletionOf G ≃ₜ* CompletionOf H)
    (Q : Type w) [Group Q] [Finite Q] : (G →* Q) ≃ (H →* Q) :=
  let : TopologicalSpace Q := ⊥; have : DiscreteTopology Q := ⟨rfl⟩
  let eComp : (CompletionOf G →ₜ* Q) ≃ (CompletionOf H →ₜ* Q) :=
    { toFun := fun F ↦ F.comp (e.symm : _ →ₜ* _)
      invFun := fun F' ↦ F'.comp (e : _ →ₜ* _)
      left_inv := fun F ↦ by ext x; simp
      right_inv := fun F' ↦ by ext y; simp }
  (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q).symm.trans
    (eComp.trans (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H Q))

private lemma homFiniteEquivAux_comp {Q : Type w} {Q' : Type*} [Group Q] [Finite Q]
    [Group Q'] [Finite Q'] (e : CompletionOf G ≃ₜ* CompletionOf H) (φ : Q →* Q') (f : G →* Q) :
    homFiniteEquivAux e Q' (φ.comp f) = φ.comp (homFiniteEquivAux e Q f) := by
  let : TopologicalSpace Q := ⊥; have : DiscreteTopology Q := ⟨rfl⟩
  let : TopologicalSpace Q' := ⊥; have : DiscreteTopology Q' := ⟨rfl⟩
  let φc : Q →ₜ* Q' := ⟨φ, continuous_of_discreteTopology⟩
  have hlift : (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q').symm (φ.comp f) =
      φc.comp ((TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q).symm f) := by
    apply (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q').injective
    rw [Equiv.apply_symm_apply]; ext g
    rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply]
    change φ (f g) = φ (((TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q).symm f)
      (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g))
    rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]
  ext h
  simp only [homFiniteEquivAux, Equiv.trans_apply, Equiv.coe_fn_mk, hlift, MonoidHom.comp_apply]
  rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply,
    TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply]; rfl

private lemma surjective_homFiniteEquivAux {Q : Type w} [Group Q] [Finite Q]
    (e : CompletionOf G ≃ₜ* CompletionOf H) (f : G →* Q) (hf : Function.Surjective f) :
    Function.Surjective (homFiniteEquivAux e Q f) := by
  intro q; let : TopologicalSpace Q := ⊥; have : DiscreteTopology Q := ⟨rfl⟩
  let F := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q).symm f
  obtain ⟨a, rfl⟩ := hf q
  have hFa : F (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) a) = f a :=
    TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn G Q f a
  have hopen : IsOpen ((fun y ↦ F (e.symm y)) ⁻¹' {f a}) :=
    (isOpen_discrete ({f a} : Set Q)).preimage (F.continuous.comp e.symm.continuous)
  obtain ⟨_, hy, b, rfl⟩ :=
    (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of H)).inter_open_nonempty _ hopen
      ⟨e (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) a), by simp [hFa]⟩
  refine ⟨b, ?_⟩
  simp only [homFiniteEquivAux, Equiv.trans_apply, Equiv.coe_fn_mk]
  rwa [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply]

/-- **Equivalence on epimorphisms into a finite group.** A topological group isomorphism between
the profinite completions of `G` and `H` induces `Epimorphisms G Q ≃ Epimorphisms H Q`. -/
noncomputable def epiFiniteEquivOfCompletionEquiv
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (Q : Type w) [Group Q] [Finite Q] : Epimorphisms G Q ≃ Epimorphisms H Q where
  toFun f := Epimorphisms.mk (homFiniteEquivAux e Q f.hom)
    (surjective_homFiniteEquivAux e f.hom f.surjective)
  invFun g := Epimorphisms.mk (homFiniteEquivAux e.symm Q g.hom)
    (surjective_homFiniteEquivAux e.symm g.hom g.surjective)
  left_inv f := Epimorphisms.ext_hom ((homFiniteEquivAux e Q).symm_apply_apply f.hom)
  right_inv g := Epimorphisms.ext_hom ((homFiniteEquivAux e Q).apply_symm_apply g.hom)

@[simp] theorem epiFiniteEquivOfCompletionEquiv_refl (Q : Type w) [Group Q] [Finite Q] :
    epiFiniteEquivOfCompletionEquiv
      (ContinuousMulEquiv.refl (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) Q =
      Equiv.refl (Epimorphisms G Q) := by
  let : TopologicalSpace Q := ⊥; have : DiscreteTopology Q := ⟨rfl⟩; ext f g
  simp only [epiFiniteEquivOfCompletionEquiv, homFiniteEquivAux, Equiv.coe_fn_mk,
    Epimorphisms.mk_apply, Equiv.trans_apply, Equiv.refl_apply]
  rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply]
  exact TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn G Q f.hom g

@[simp] theorem epiFiniteEquivOfCompletionEquiv_symm
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (Q : Type w) [Group Q] [Finite Q] :
    (epiFiniteEquivOfCompletionEquiv e Q).symm = epiFiniteEquivOfCompletionEquiv e.symm Q := by rfl

@[simp] theorem epiFiniteEquivOfCompletionEquiv_trans
    (e₁ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (e₂ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of K))
    (Q : Type w) [Group Q] [Finite Q] :
    epiFiniteEquivOfCompletionEquiv (e₁.trans e₂) Q =
      (epiFiniteEquivOfCompletionEquiv e₁ Q).trans (epiFiniteEquivOfCompletionEquiv e₂ Q) := by
  let : TopologicalSpace Q := ⊥; have : DiscreteTopology Q := ⟨rfl⟩; ext f k
  simp only [epiFiniteEquivOfCompletionEquiv, homFiniteEquivAux, Equiv.trans_apply,
    Equiv.coe_fn_mk, Epimorphisms.mk_apply, Epimorphisms.hom_mk, Equiv.symm_apply_apply]; congr 2

/-- Post-composing with an epimorphism `φ : Epimorphisms Q Q'` between finite groups commutes with
`Group.epiFiniteEquivOfCompletionEquiv`. -/
theorem epiFiniteEquivOfCompletionEquiv_comp {Q : Type w} {Q' : Type*}
    [Group Q] [Finite Q] [Group Q'] [Finite Q']
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (φ : Epimorphisms Q Q') (f : Epimorphisms G Q) :
    epiFiniteEquivOfCompletionEquiv e Q' (φ.comp f) =
      φ.comp (epiFiniteEquivOfCompletionEquiv e Q f) :=
  Epimorphisms.ext_hom (homFiniteEquivAux_comp e φ.hom f.hom)

/-- **`MulAut Q`-equivariance of `Group.epiFiniteEquivOfCompletionEquiv`.** Post-composing an
epimorphism with `σ : MulAut Q` commutes with transport along any completion isomorphism. -/
@[simp] theorem epiFiniteEquivOfCompletionEquiv_smul
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (Q : Type w) [Group Q] [Finite Q] (σ : MulAut Q) (f : Epimorphisms G Q) :
    epiFiniteEquivOfCompletionEquiv e Q (σ • f) = σ • epiFiniteEquivOfCompletionEquiv e Q f :=
  Epimorphisms.ext_hom (homFiniteEquivAux_comp e σ.toMonoidHom f.hom)

/-- **Bijection on distinct `Q`-quotients induced by a completion isomorphism.** Because
`Group.epiFiniteEquivOfCompletionEquiv` is `MulAut Q`-equivariant, it descends to an equivalence
`DistinctQuotients G Q ≃ DistinctQuotients H Q`. -/
noncomputable def distinctQuotientsEquivOfCompletionEquiv
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (Q : Type w) [Group Q] [Finite Q] : DistinctQuotients G Q ≃ DistinctQuotients H Q where
  toFun := Quotient.lift (fun f ↦ DistinctQuotients.mk (epiFiniteEquivOfCompletionEquiv e Q f))
    (fun _ _ ⟨σ, hσ⟩ ↦ hσ ▸ by rw [epiFiniteEquivOfCompletionEquiv_smul, DistinctQuotients.mk_smul])
  invFun := Quotient.lift
    (fun g ↦ DistinctQuotients.mk (epiFiniteEquivOfCompletionEquiv e.symm Q g))
    (fun _ _ ⟨σ, hσ⟩ ↦ hσ ▸ by rw [epiFiniteEquivOfCompletionEquiv_smul, DistinctQuotients.mk_smul])
  left_inv q := by
    obtain ⟨f, rfl⟩ := DistinctQuotients.mk_surjective q
    exact congrArg DistinctQuotients.mk ((epiFiniteEquivOfCompletionEquiv e Q).symm_apply_apply f)
  right_inv q := by
    obtain ⟨g, rfl⟩ := DistinctQuotients.mk_surjective q
    exact congrArg DistinctQuotients.mk ((epiFiniteEquivOfCompletionEquiv e Q).apply_symm_apply g)

@[simp] theorem distinctQuotientsEquivOfCompletionEquiv_mk
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (Q : Type w) [Group Q] [Finite Q] (f : Epimorphisms G Q) :
    distinctQuotientsEquivOfCompletionEquiv e Q (DistinctQuotients.mk f) =
      DistinctQuotients.mk (epiFiniteEquivOfCompletionEquiv e Q f) := by rfl

@[simp] theorem distinctQuotientsEquivOfCompletionEquiv_refl (Q : Type w) [Group Q] [Finite Q] :
    distinctQuotientsEquivOfCompletionEquiv
      (ContinuousMulEquiv.refl (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) Q =
      Equiv.refl (DistinctQuotients G Q) := by
  ext q; obtain ⟨f, rfl⟩ := DistinctQuotients.mk_surjective q; simp

@[simp] theorem distinctQuotientsEquivOfCompletionEquiv_symm
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (Q : Type w) [Group Q] [Finite Q] :
    (distinctQuotientsEquivOfCompletionEquiv e Q).symm =
      distinctQuotientsEquivOfCompletionEquiv e.symm Q := by rfl

@[simp] theorem distinctQuotientsEquivOfCompletionEquiv_trans
    (e₁ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (e₂ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of K))
    (Q : Type w) [Group Q] [Finite Q] :
    distinctQuotientsEquivOfCompletionEquiv (e₁.trans e₂) Q =
      (distinctQuotientsEquivOfCompletionEquiv e₁ Q).trans
        (distinctQuotientsEquivOfCompletionEquiv e₂ Q) := by
  ext q; obtain ⟨f, rfl⟩ := DistinctQuotients.mk_surjective q; simp

end CompletionEquivariance

section CardinalityAndCounting

/-- **Profinite invariance of epimorphism counts.** Profinitely isomorphic groups have the same
natural cardinality of surjective homomorphisms onto every finite group `Q`. -/
theorem ProfinitelyIsomorphic.natCard_epimorphisms_eq {G : Type u} {H : Type v}
    [Group G] [Group H] (h : ProfinitelyIsomorphic G H) (Q : Type w) [Group Q] [Finite Q] :
    Nat.card (Epimorphisms G Q) = Nat.card (Epimorphisms H Q) :=
  let ⟨e⟩ := profinitelyIsomorphic_iff.mp h; Nat.card_congr (epiFiniteEquivOfCompletionEquiv e Q)

/-- **Profinite invariance of distinct finite quotient counts.** Profinitely isomorphic groups have
the same natural cardinality of distinct normal quotients isomorphic to `Q` for every finite `Q`. -/
theorem ProfinitelyIsomorphic.natCard_distinctQuotients_eq {G : Type u} {H : Type v}
    [Group G] [Group H] (h : ProfinitelyIsomorphic G H) (Q : Type w) [Group Q] [Finite Q] :
    Nat.card (DistinctQuotients G Q) = Nat.card (DistinctQuotients H Q) :=
  let ⟨e⟩ := profinitelyIsomorphic_iff.mp h
  Nat.card_congr (distinctQuotientsEquivOfCompletionEquiv e Q)

/-- Groups in the same profinite genus have equal epimorphism counts onto every finite group `Q`. -/
theorem InProfiniteGenus.natCard_epimorphisms_eq {G H : Type u} [Group G] [Group H]
    (h : InProfiniteGenus G H) (Q : Type v) [Group Q] [Finite Q] :
    Nat.card (Epimorphisms G Q) = Nat.card (Epimorphisms H Q) :=
  h.profinitelyIsomorphic.natCard_epimorphisms_eq Q

/-- Groups in the same profinite genus have equal distinct quotient counts for every finite `Q`. -/
theorem InProfiniteGenus.natCard_distinctQuotients_eq {G H : Type u} [Group G] [Group H]
    (h : InProfiniteGenus G H) (Q : Type v) [Group Q] [Finite Q] :
    Nat.card (DistinctQuotients G Q) = Nat.card (DistinctQuotients H Q) :=
  h.profinitelyIsomorphic.natCard_distinctQuotients_eq Q

/-- The natural cardinality of `DistinctQuotients G Q` equals the natural cardinality of normal
subgroups `N ◁ G` with `G ⧸ N ≃* Q`. -/
theorem natCard_distinctQuotients_eq_natCard_normalSubgroup (G : Type u) (Q : Type v)
    [Group G] [Group Q] : Nat.card (DistinctQuotients G Q) =
      Nat.card { N : Subgroup G // N.Normal ∧ ∀ [N.Normal], Nonempty (G ⧸ N ≃* Q) } :=
  Nat.card_congr (distinctQuotientsEquivNormalSubgroup G Q)

/-- **Orbit-stabilizer counting formula for epimorphisms.** For any groups `G` and `Q`,
`Nat.card (Epimorphisms G Q) = Nat.card (DistinctQuotients G Q) * Nat.card (MulAut Q)`. -/
theorem natCard_epimorphisms_eq_natCard_distinctQuotients_mul (G : Type u) (Q : Type v)
    [Group G] [Group Q] :
    Nat.card (Epimorphisms G Q) = Nat.card (DistinctQuotients G Q) * Nat.card (MulAut Q) := by
  rw [Nat.card_congr (epimorphismsEquivDistinctQuotientsProdMulAut G Q), Nat.card_prod]

/-- **Division formula for distinct finite quotients.** For any group `G` and finite group `Q`,
`Nat.card (MulAut Q) > 0` and
`Nat.card (DistinctQuotients G Q) = Nat.card (Epimorphisms G Q) / Nat.card (MulAut Q)`. -/
theorem natCard_distinctQuotients_eq_div (G : Type u) (Q : Type v) [Group G] [Group Q] [Finite Q] :
    Nat.card (DistinctQuotients G Q) = Nat.card (Epimorphisms G Q) / Nat.card (MulAut Q) := by
  have : Finite (MulAut Q) :=
    Finite.of_injective (fun σ : MulAut Q ↦ (σ : Q → Q)) DFunLike.coe_injective
  rw [natCard_epimorphisms_eq_natCard_distinctQuotients_mul G Q,
    Nat.mul_div_cancel _ Nat.card_pos]

section FinitelyGenerated
variable {G : Type u} {Q : Type v} [Group G] [Group.FG G] [Group Q] [Finite Q]

/-- When `G` is finitely generated and `Q` is finite, `Group.Epimorphisms G Q` is finite. -/
instance Epimorphisms.instFinite : Finite (Epimorphisms G Q) :=
  Finite.of_injective Epimorphisms.hom Epimorphisms.hom_injective

/-- When `G` is finitely generated and `Q` is finite, `Group.DistinctQuotients G Q` is finite. -/
instance DistinctQuotients.instFinite : Finite (DistinctQuotients G Q) :=
  Finite.of_surjective DistinctQuotients.mk DistinctQuotients.mk_surjective

variable (G Q) in
/-- When `G` is finitely generated and `Q` is finite, `G` has only finitely many normal subgroups
`N ◁ G` with `G ⧸ N ≃* Q`. -/
theorem finite_normalSubgroup_quotient_mulEquiv :
    Finite { N : Subgroup G // N.Normal ∧ ∀ [N.Normal], Nonempty (G ⧸ N ≃* Q) } :=
  Finite.of_equiv (DistinctQuotients G Q) (distinctQuotientsEquivNormalSubgroup G Q)

theorem pos_natCard_distinctQuotients_iff :
    0 < Nat.card (DistinctQuotients G Q) ↔ ∃ f : G →* Q, Function.Surjective f := by
  rw [Nat.card_pos_iff, nonempty_distinctQuotients_iff]; exact and_iff_left inferInstance

theorem natCard_distinctQuotients_eq_zero_iff :
    Nat.card (DistinctQuotients G Q) = 0 ↔ ¬ ∃ f : G →* Q, Function.Surjective f := by
  classical
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, pos_natCard_distinctQuotients_iff, not_not]
end FinitelyGenerated

section HopfianSelf
variable (G : Type u) [Group G] [IsHopfian G]

/-- For any Hopfian group `G`, every surjective endomorphism of `G` is an automorphism, yielding a
canonical bijection `Epimorphisms G G ≃ MulAut G`. -/
noncomputable def epimorphismsSelfEquivMulAut : Epimorphisms G G ≃ MulAut G where
  toFun f := IsHopfian.mulAutOfSurjective f.hom f.surjective
  invFun σ := Epimorphisms.ofMulEquiv σ
  left_inv f := Epimorphisms.ext fun g ↦ by simp
  right_inv σ := MulEquiv.ext fun g ↦ by simp

/-- For any Hopfian group `G`, `DistinctQuotients G G` has a unique element (`[id]`). -/
noncomputable instance instUniqueDistinctQuotientsSelf : Unique (DistinctQuotients G G) where
  default := DistinctQuotients.mk (Epimorphisms.id G)
  uniq q := by
    obtain ⟨f, rfl⟩ := DistinctQuotients.mk_surjective q
    refine DistinctQuotients.mk_eq_mk_iff.mpr ⟨epimorphismsSelfEquivMulAut G f, ?_⟩
    ext g; simp [epimorphismsSelfEquivMulAut]

/-- Every Hopfian group `G` has `Nat.card (DistinctQuotients G G) = 1`. -/
theorem natCard_distinctQuotients_self : Nat.card (DistinctQuotients G G) = 1 :=
  Nat.card_unique

/-- For any Hopfian group `G`, `Nat.card (Epimorphisms G G) = Nat.card (MulAut G)`. -/
theorem natCard_epimorphisms_self : Nat.card (Epimorphisms G G) = Nat.card (MulAut G) :=
  Nat.card_congr (epimorphismsSelfEquivMulAut G)
end HopfianSelf

end CardinalityAndCounting

section BoundedAbelianizationDetection

private lemma finite_distinctQuotients_of_finite_abelianization {G : Type u} {A : Type v}
    [Group G] [Finite (Group.Abelianization G)] [CommGroup A] [Finite A] :
    Finite (DistinctQuotients G A) := by
  have : Finite (G →* A) :=
    Finite.of_equiv (Group.Abelianization G →* A) Group.Abelianization.lift.symm
  have : Finite (Epimorphisms G A) :=
    Finite.of_injective Epimorphisms.hom Epimorphisms.hom_injective
  exact Finite.of_surjective DistinctQuotients.mk DistinctQuotients.mk_surjective

/-- **Mutual finite abelianization surjection criterion.** If `G` and `H` have finite
abelianizations, `H` surjects onto `Abelianization G`, and `G` surjects onto `Abelianization H`,
then `Abelianization G` and `Abelianization H` are isomorphic. -/
theorem nonempty_abelianization_mulEquiv_of_surjective {G : Type u} {H : Type v}
    [Group G] [Group H] [Finite (Group.Abelianization G)] [Finite (Group.Abelianization H)]
    (hHG : ∃ f : H →* Group.Abelianization G, Function.Surjective f)
    (hGH : ∃ g : G →* Group.Abelianization H, Function.Surjective g) :
    Nonempty (Group.Abelianization G ≃* Group.Abelianization H) := by
  obtain ⟨f, hf⟩ := hHG; obtain ⟨g, hg⟩ := hGH
  have hf_surj : Function.Surjective (Group.Abelianization.lift f) := fun x ↦
    let ⟨h, hh⟩ := hf x; ⟨Group.Abelianization.of h,
      (Group.Abelianization.lift_apply_of f h).trans hh⟩
  have hg_surj : Function.Surjective (Group.Abelianization.lift g) := fun y ↦
    let ⟨x, hx⟩ := hg y; ⟨Group.Abelianization.of x,
      (Group.Abelianization.lift_apply_of g x).trans hx⟩
  let := Fintype.ofFinite (Group.Abelianization G); let := Fintype.ofFinite (Group.Abelianization H)
  have hfc_eq : Fintype.card (Group.Abelianization G) = Fintype.card (Group.Abelianization H) :=
    le_antisymm
      (Fintype.card_le_of_injective (Function.surjInv hf_surj) (Function.injective_surjInv hf_surj))
      (Fintype.card_le_of_injective (Function.surjInv hg_surj) (Function.injective_surjInv hg_surj))
  exact ⟨MulEquiv.ofBijective (Group.Abelianization.lift g)
    ((Fintype.bijective_iff_surjective_and_card (Group.Abelianization.lift g)).mpr ⟨hg_surj,
      hfc_eq⟩)⟩

/-- **Two-point `DistinctQuotients` detection of finite abelianizations.** If `G` and `H` have
finite abelianizations and agree on `Nat.card (DistinctQuotients _ Q)` at `Q = Abelianization G`
and `Q = Abelianization H`, then `Abelianization G` and `Abelianization H` are isomorphic. -/
theorem nonempty_abelianization_mulEquiv_of_natCard_distinctQuotients_eq
    {G : Type u} {H : Type v} [Group G] [Group H]
    [Finite (Group.Abelianization G)] [Finite (Group.Abelianization H)]
    (hG : Nat.card (DistinctQuotients G (Group.Abelianization G)) =
      Nat.card (DistinctQuotients H (Group.Abelianization G)))
    (hH : Nat.card (DistinctQuotients G (Group.Abelianization H)) =
      Nat.card (DistinctQuotients H (Group.Abelianization H))) :
    Nonempty (Group.Abelianization G ≃* Group.Abelianization H) := by
  have := finite_distinctQuotients_of_finite_abelianization (G := G) (A := Group.Abelianization G)
  have := finite_distinctQuotients_of_finite_abelianization (G := H) (A := Group.Abelianization G)
  have := finite_distinctQuotients_of_finite_abelianization (G := G) (A := Group.Abelianization H)
  have := finite_distinctQuotients_of_finite_abelianization (G := H) (A := Group.Abelianization H)
  have hposG : 0 < Nat.card (DistinctQuotients G (Group.Abelianization G)) := Nat.card_pos_iff.mpr
    ⟨⟨DistinctQuotients.mk (.mk Group.Abelianization.of QuotientGroup.mk_surjective)⟩,
      inferInstance⟩
  have hposH : 0 < Nat.card (DistinctQuotients H (Group.Abelianization H)) := Nat.card_pos_iff.mpr
    ⟨⟨DistinctQuotients.mk (.mk Group.Abelianization.of QuotientGroup.mk_surjective)⟩,
      inferInstance⟩
  exact nonempty_abelianization_mulEquiv_of_surjective
    (nonempty_distinctQuotients_iff.mp (Nat.card_pos_iff.mp (hG ▸ hposG)).1)
    (nonempty_distinctQuotients_iff.mp (Nat.card_pos_iff.mp (hH.symm ▸ hposH)).1)

/-- **Bounded-order finite abelian quotient detection.** Finite abelianizations of order `≤ N` are
isomorphic when `Nat.card (DistinctQuotients _ A)` agrees on commutative `A` of order `≤ N`. -/
theorem nonempty_abelianization_mulEquiv_of_commGroup_distinctQuotients_eq
    {G H : Type u} [Group G] [Group H]
    [Finite (Group.Abelianization G)] [Finite (Group.Abelianization H)] {N : ℕ}
    (hG_le : Nat.card (Group.Abelianization G) ≤ N) (hH_le : Nat.card (Group.Abelianization H) ≤ N)
    (hcard : ∀ (A : Type u) [CommGroup A] [Finite A],
      Nat.card A ≤ N → Nat.card (DistinctQuotients G A) = Nat.card (DistinctQuotients H A)) :
    Nonempty (Group.Abelianization G ≃* Group.Abelianization H) :=
  nonempty_abelianization_mulEquiv_of_natCard_distinctQuotients_eq
    (hcard (Group.Abelianization G) hG_le) (hcard (Group.Abelianization H) hH_le)

/-- **Bounded-order finite quotient detection.** Finite abelianizations of order `≤ N` are
isomorphic when `Nat.card (DistinctQuotients _ Q)` agrees on all finite `Q` of order `≤ N`. -/
theorem nonempty_abelianization_mulEquiv_of_forall_natCard_distinctQuotients_eq
    {G H : Type u} [Group G] [Group H]
    [Finite (Group.Abelianization G)] [Finite (Group.Abelianization H)] {N : ℕ}
    (hG_le : Nat.card (Group.Abelianization G) ≤ N) (hH_le : Nat.card (Group.Abelianization H) ≤ N)
    (hcard : ∀ (Q : Type u) [Group Q] [Finite Q],
      Nat.card Q ≤ N → Nat.card (DistinctQuotients G Q) = Nat.card (DistinctQuotients H Q)) :
    Nonempty (Group.Abelianization G ≃* Group.Abelianization H) :=
  nonempty_abelianization_mulEquiv_of_commGroup_distinctQuotients_eq hG_le hH_le
    fun A _ _ hA ↦ hcard A hA

end BoundedAbelianizationDetection

section NonFGSharpnessAndWitnesses

/-- The profinite completion of `Multiplicative ℚ` is a subsingleton. -/
theorem subsingleton_completion_multiplicative_rat :
    Subsingleton (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℚ))) := by
  refine ⟨fun x y ↦ ProfiniteGrp.limit_ext _ x y fun N ↦ ?_⟩
  have : Finite (Multiplicative ℚ ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  have hmk_one : QuotientGroup.mk' N.toSubgroup = 1 :=
    MonoidHom.eq_one_of_multiplicative_rat (QuotientGroup.mk' N.toSubgroup)
  have hsub : Subsingleton (Multiplicative ℚ ⧸ N.toSubgroup) := ⟨fun a b ↦ by
    obtain ⟨qa, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup a
    obtain ⟨qb, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup b; simp [hmk_one]⟩
  exact @Subsingleton.elim (Multiplicative ℚ ⧸ N.toSubgroup) hsub (x.val N) (y.val N)

/-- `Multiplicative ℚ` and `PUnit` are profinitely isomorphic via trivial completions. -/
theorem profinitelyIsomorphic_multiplicative_rat_punit :
    ProfinitelyIsomorphic (Multiplicative ℚ) PUnit.{u + 1} := by
  have := subsingleton_completion_multiplicative_rat
  have : Subsingleton (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of PUnit.{u + 1})) :=
    (TauCeti.ProfiniteCompletion.etaFn_bijective_of_finite PUnit.{u + 1}).2.subsingleton
  exact profinitelyIsomorphic_iff.mpr ⟨{
    toFun := fun _ ↦ 1, invFun := fun _ ↦ 1
    left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _
    map_mul' := fun _ _ ↦ (mul_one 1).symm
    continuous_toFun := continuous_const, continuous_invFun := continuous_const }⟩

/-- The abelianizations of `Multiplicative ℚ` and `PUnit` are not isomorphic. -/
theorem not_nonempty_abelianization_mulEquiv_multiplicative_rat_punit :
    ¬ Nonempty (Group.Abelianization (Multiplicative ℚ) ≃* Group.Abelianization PUnit.{u + 1}) := by
  rintro ⟨e⟩
  have hleft : Function.LeftInverse (Group.Abelianization.lift (MonoidHom.id (Multiplicative ℚ)))
      Group.Abelianization.of :=
        Group.Abelianization.lift_apply_of (MonoidHom.id (Multiplicative ℚ))
  obtain ⟨a, b, hab⟩ := hleft.injective.nontrivial
  exact hab (e.injective (QuotientGroup.mk_surjective.subsingleton.elim (e a) (e b)))

/-- Without finite generation, profinitely isomorphic groups need not have isomorphic
abelianizations (`Multiplicative ℚ` vs `PUnit`). -/
theorem not_nonempty_abelianization_mulEquiv_of_profinitelyIsomorphic_without_fg :
    ¬ (∀ (G H : Type) [Group G] [Group H],
        ProfinitelyIsomorphic G H → Nonempty (Group.Abelianization G ≃* Group.Abelianization H)) :=
  fun h ↦ not_nonempty_abelianization_mulEquiv_multiplicative_rat_punit
    (h (Multiplicative ℚ) PUnit profinitelyIsomorphic_multiplicative_rat_punit)

/-- There exist `[Nontrivial]` infinite groups (`Multiplicative ℤ` and `Multiplicative ℤ ×
Multiplicative ℚ`), one finitely generated and residually finite, that are profinitely isomorphic
with non-isomorphic abelianizations. -/
theorem exists_nontrivial_profinitelyIsomorphic_not_abelianization_mulEquiv :
    ∃ (G H : Type) (instG : Group G) (instH : Group H),
      Nontrivial G ∧ Nontrivial H ∧ Infinite G ∧ Infinite H ∧
        @Group.FG G instG ∧ @Group.ResiduallyFinite G instG ∧
        @ProfinitelyIsomorphic G H instG instH ∧
        ¬ Nonempty (@Group.Abelianization G instG ≃* @Group.Abelianization H instH) := by
  refine ⟨Multiplicative ℤ, Multiplicative ℤ × Multiplicative ℚ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    profinitelyIsomorphic_iff.mpr
      ⟨(isProfiniteEquivalence_inl_multiplicative_rat (Multiplicative ℤ)).continuousMulEquiv⟩, ?_⟩
  rintro ⟨e⟩
  have hfgZ : Group.FG (Group.Abelianization (Multiplicative ℤ)) := QuotientGroup.fg _
  have : Group.FG (Group.Abelianization (Multiplicative ℤ × Multiplicative ℚ)) :=
    (isMulFG_congr e).mp hfgZ
  have hπ : Function.Surjective
      (Group.Abelianization.lift (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℚ))) := fun q ↦
    ⟨Group.Abelianization.of (1, q), Group.Abelianization.lift_apply_of _ (1, q)⟩
  exact not_fg_multiplicative_rat (Group.fg_of_surjective hπ)

/-- `Multiplicative (ZMod 3)` has `0` distinct quotients isomorphic to `Multiplicative (ZMod 2)`. -/
theorem natCard_distinctQuotients_multiplicative_zmod_three_two :
    Nat.card (DistinctQuotients (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2))) = 0 := by
  refine natCard_distinctQuotients_eq_zero_iff.mpr fun ⟨f, hf⟩ ↦ ?_
  obtain ⟨x, hx⟩ := hf (Multiplicative.ofAdd (1 : ZMod 2))
  have hx3 : x ^ 3 = 1 := by
    have hp := pow_card_eq_one' (x := x); have hc : Nat.card (Multiplicative (ZMod 3)) = 3 := by
      simp
    rwa [hc] at hp
  have hfx2 : (f x) ^ 2 = 1 := by
    have hp := pow_card_eq_one' (x := f x); have hc : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      simp
    rwa [hc] at hp
  have hfx1 : f x = 1 := by
    calc f x = (f x) ^ 3 * ((f x) ^ 2)⁻¹ := by group
      _ = f (x ^ 3) * 1⁻¹ := by rw [← map_pow, hfx2]
      _ = 1 := by rw [hx3, map_one, inv_one, mul_one]
  exact (by decide : (0 : ZMod 2) ≠ 1) (Multiplicative.ofAdd.injective (hfx1 ▸ hx))

/-- `[Nontrivial]` separation witness on `Multiplicative (ZMod 2)` vs `Multiplicative (ZMod 3)`. -/
theorem natCard_distinctQuotients_zmod_two_ne_zmod_three :
    Nat.card (DistinctQuotients (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) ≠
      Nat.card (DistinctQuotients (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2))) := by
  rw [natCard_distinctQuotients_self, natCard_distinctQuotients_multiplicative_zmod_three_two]
  exact one_ne_zero

/-- `Multiplicative (ZMod 2)` and `Multiplicative (ZMod 3)` are not profinitely isomorphic. -/
theorem not_profinitelyIsomorphic_multiplicative_zmod_two_three :
    ¬ ProfinitelyIsomorphic (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
  fun h ↦ natCard_distinctQuotients_zmod_two_ne_zmod_three
    (h.natCard_distinctQuotients_eq (Multiplicative (ZMod 2)))

/-- `[Nontrivial]` non-abelian witness: `Equiv.Perm (Fin 3)` has `1` distinct self-quotient. -/
theorem natCard_distinctQuotients_perm_fin_three_self :
    Nat.card (DistinctQuotients (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))) = 1 :=
  natCard_distinctQuotients_self (Equiv.Perm (Fin 3))

private lemma perm_fin_three_eq_of_apply_transpositions {σ τ : MulAut (Equiv.Perm (Fin 3))}
    (h01 : σ (Equiv.swap 0 1) = τ (Equiv.swap 0 1))
    (h12 : σ (Equiv.swap 1 2) = τ (Equiv.swap 1 2)) : σ = τ := by
  have hgen : ∀ g : Equiv.Perm (Fin 3),
      g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 1 2 ∨
        g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ g = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        g = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  ext g i; rcases hgen g with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [map_mul, h01, h12]

/-- `[Nontrivial]` non-abelian orbit witness: `Equiv.Perm (Fin 3)` has `6` self-epimorphisms. -/
theorem natCard_epimorphisms_perm_fin_three_self :
    Nat.card (Epimorphisms (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))) = 6 := by
  rw [natCard_epimorphisms_self]
  have hconj_inj : Function.Injective (MulAut.conj : Equiv.Perm (Fin 3) →* _) := by
    rw [injective_iff_map_eq_one]; intro g hg
    have hcomm : ∀ x : Equiv.Perm (Fin 3), g * x * g⁻¹ = x := fun x ↦ DFunLike.congr_fun hg x
    revert g hcomm; decide
  have hge : 6 ≤ Nat.card (MulAut (Equiv.Perm (Fin 3))) := by
    have hc : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
    exact hc ▸ Nat.card_le_card_of_injective MulAut.conj hconj_inj
  let P := { p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) //
    p.1 ≠ 1 ∧ p.1 * p.1 = 1 ∧ p.2 ≠ 1 ∧ p.2 * p.2 = 1 ∧ p.1 ≠ p.2 }
  let evalPair : MulAut (Equiv.Perm (Fin 3)) → P := fun σ ↦
    ⟨(σ (Equiv.swap 0 1), σ (Equiv.swap 1 2)),
      fun h ↦ (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) (σ.injective (h.trans (map_one σ).symm)),
      by rw [← map_mul, Equiv.swap_mul_self, map_one],
      fun h ↦ (by decide : Equiv.swap (1 : Fin 3) 2 ≠ 1) (σ.injective (h.trans (map_one σ).symm)),
      by rw [← map_mul, Equiv.swap_mul_self, map_one],
      fun h ↦ (by decide : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2) (σ.injective h)⟩
  have heval_inj : Function.Injective evalPair := fun σ τ h ↦
    let hp := Prod.ext_iff.mp (Subtype.ext_iff.mp h)
    perm_fin_three_eq_of_apply_transpositions hp.1 hp.2
  have hcardP : Nat.card P = 6 := by rw [Nat.card_eq_fintype_card]; decide
  exact le_antisymm (hcardP ▸ Nat.card_le_card_of_injective evalPair heval_inj) hge

end NonFGSharpnessAndWitnesses
end Group
end
