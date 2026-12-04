module

public import PaperLib.CategoryTheory.Functor.BalancedCoend
public import PaperLib.CategoryTheory.Functor.DiscreteProfinite
public import Mathlib.CategoryTheory.Action.Concrete

/-!
# Profinite Balanced Coends and Bounded-Rank Induction

Over a finite field $\mathbb{F}$, this module equips the balanced coend
$A.V \times_{\mathrm{End}(\mathbb{F}^d)} \mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$ of a profinite
right $\mathrm{End}(\mathbb{F}^d)$-set $A$ and a finite-dimensional $\mathbb{F}$-vector space $V$
with the quotient topology, proves that this quotient is compact, Hausdorff, and totally
disconnected by separating distinct balanced coend classes via clopen-indicator equivariant maps
into finite discrete balanced coends, assembles the functor
`CategoryTheory.profiniteBalancedCoendPresheaf`, and defines the balanced coend induction functor
$i_d : \mathcal{G}\langle d\rangle^{\mathrm{op}}(\mathbb{F}) \to
\mathcal{G}^{\mathrm{op}}(\mathbb{F})$ (`CategoryTheory.boundedRankInduction`).

## Main declarations

- `CategoryTheory.instMulActionProfiniteActionV`,
  `CategoryTheory.profiniteBalancedCoendPair`,
  `CategoryTheory.profiniteBalancedCoendSetoid`:
  underlying `MulAction` on `A.V` for `Action Profinite G` and the topological product carrier and
  setoid underlying the profinite balanced coend.
- `CategoryTheory.instCompactSpaceProfiniteBalancedCoendQuotient`,
  `CategoryTheory.instT2SpaceProfiniteBalancedCoendQuotient`,
  `CategoryTheory.instTotallyDisconnectedProfiniteBalancedCoendQuotient`,
  `CategoryTheory.profiniteBalancedCoendObj`,
  `CategoryTheory.profiniteBalancedCoendMk`,
  `CategoryTheory.instNontrivialProfiniteBalancedCoendObjFgModuleFin`:
  compact Hausdorff totally disconnected topology on the balanced coend quotient, the bundled
  `Profinite` object, quotient constructor, and `[Nontrivial]` transfer at $V = \mathbb{F}^d$.
- `CategoryTheory.profiniteBalancedCoendMapV`,
  `CategoryTheory.profiniteBalancedCoendMapA`,
  `CategoryTheory.profiniteBalancedCoendPresheafObj`,
  `CategoryTheory.profiniteBalancedCoendPresheafMap`,
  `CategoryTheory.profiniteBalancedCoendPresheaf`:
  contravariant morphisms in $V$, covariant morphisms in $A$, and the functor from profinite right
  $\mathrm{End}(\mathbb{F}^d)$-sets to profinite presheaves on `FGModuleCat 𝔽`.
- `CategoryTheory.boundedRankInduction`,
  `CategoryTheory.boundedRankFromActionInductionIso`:
  balanced coend induction functor $i_d$ on bounded-rank profinite presheaves and its compatibility
  isomorphism across `CategoryTheory.boundedRankProfiniteActionEquivalence`.
-/

@[expose] public section

namespace CategoryTheory

section ProfiniteBalancedCoendSetoid

open CompHausLike Opposite

/- Universe `w` parameterizes auxiliary profinite spaces so `Profinite.{max w u}` accommodates both
`Profinite.{u}` (at `w = u`) and higher-universe profinite presheaves. -/
universe w u

/- Specializes `Action.instMulAction` from `ToType A` to `A.V` on `Action Profinite G` (no
competing `MulAction G A.V` instance exists). -/
/-- Underlying `MulAction` of a monoid $G$ on the carrier `A.V` of an `Action Profinite G`. -/
instance instMulActionProfiniteActionV {G : Type*} [Monoid G] (A : Action Profinite.{w} G) :
    MulAction G A.V :=
  Action.instMulAction A

/-- Scalar multiplication on `A.V` for `A : Action Profinite G` evaluates `(A.ρ g).asHom`. -/
@[simp, grind =]
lemma profiniteAction_smul_eq {G : Type*} [Monoid G] (A : Action Profinite.{w} G)
    (g : G) (x : A.V) : g • x = (A.ρ g).asHom x := rfl

variable (𝔽 : Type u) [Field 𝔽] [Finite 𝔽]

/-- Product type $A.V \times \mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)_{\mathrm{disc}}$ carrying
the product topology before passing to the balanced coend quotient. -/
abbrev profiniteBalancedCoendPair (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (V : FGModuleCat.{u} 𝔽) :
    Type (max w u) :=
  A.V × ↥((fgModuleRepresentableProfinitePresheaf 𝔽 (fgModuleFin 𝔽 d)).obj (op V))

/-- Balanced coend `Setoid` on `profiniteBalancedCoendPair`. -/
@[instance_reducible]
def profiniteBalancedCoendSetoid (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (V : FGModuleCat.{u} 𝔽) :
    Setoid (profiniteBalancedCoendPair.{w, u} 𝔽 d A V) :=
  (balancedCoendSetoid 𝔽 d A.V V).comap fun p ↦ (p.1, (p.2 : V ⟶ fgModuleFin 𝔽 d))

/-- Definitional unfolding of `profiniteBalancedCoendSetoid`. -/
lemma profiniteBalancedCoendSetoid_def (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (V : FGModuleCat.{u} 𝔽) :
    profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V =
      (balancedCoendSetoid 𝔽 d A.V V).comap fun p ↦ (p.1, (p.2 : V ⟶ fgModuleFin 𝔽 d)) := rfl

/-- The relation of `profiniteBalancedCoendSetoid` is the pullback of `balancedCoendSetoid`. -/
@[grind =]
lemma profiniteBalancedCoendSetoid_rel_iff (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (V : FGModuleCat.{u} 𝔽)
    (p₁ p₂ : profiniteBalancedCoendPair.{w, u} 𝔽 d A V) :
    (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V).r p₁ p₂ ↔
      (balancedCoendSetoid 𝔽 d A.V V).r
        (p₁.1, (p₁.2 : V ⟶ fgModuleFin 𝔽 d))
        (p₂.1, (p₂.2 : V ⟶ fgModuleFin 𝔽 d)) := Iff.rfl

/-- Any function on `profiniteBalancedCoendPair` invariant under elementary balanced-action steps
respects `profiniteBalancedCoendSetoid`. -/
lemma profiniteBalancedCoendSetoid_eq_of_step {d : ℕ}
    {A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ}
    {V : FGModuleCat.{u} 𝔽} {β : Type*}
    (g : profiniteBalancedCoendPair.{w, u} 𝔽 d A V → β)
    (hstep : ∀ (x : A.V) (u : V ⟶ fgModuleFin 𝔽 d) (α : End (fgModuleFin 𝔽 d)),
      g (MulOpposite.op α • x,
          (u : ↥((fgModuleRepresentableProfinitePresheaf 𝔽 (fgModuleFin 𝔽 d)).obj (op V)))) =
        g (x, (u ≫ α.asHom :
          ↥((fgModuleRepresentableProfinitePresheaf 𝔽 (fgModuleFin 𝔽 d)).obj (op V)))))
    {p₁ p₂ : profiniteBalancedCoendPair.{w, u} 𝔽 d A V}
    (h : (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V).r p₁ p₂) : g p₁ = g p₂ := by
  rw [profiniteBalancedCoendSetoid_rel_iff, balancedCoendSetoid_rel_iff] at h
  let Q : A.V × (V ⟶ fgModuleFin 𝔽 d) → A.V × (V ⟶ fgModuleFin 𝔽 d) → Prop :=
    fun q₁ q₂ ↦
      g (q₁.1,
          (q₁.2 : ↥((fgModuleRepresentableProfinitePresheaf 𝔽 (fgModuleFin 𝔽 d)).obj (op V)))) =
        g (q₂.1,
          (q₂.2 : ↥((fgModuleRepresentableProfinitePresheaf 𝔽 (fgModuleFin 𝔽 d)).obj (op V))))
  have hQ : ∀ {q₁ q₂ : A.V × (V ⟶ fgModuleFin 𝔽 d)},
      Relation.EqvGen (BalancedCoendStep 𝔽 d A.V V) q₁ q₂ → Q q₁ q₂ := by
    intro q₁ q₂ hrel
    induction hrel with
    | rel _ _ hs =>
      rw [balancedCoendStep_iff] at hs
      rcases hs with ⟨x, u, α, rfl, rfl⟩
      exact hstep x u α
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hQ h

/-- Compactness of the topological quotient `Quotient (profiniteBalancedCoendSetoid 𝔽 d A V)`. -/
instance instCompactSpaceProfiniteBalancedCoendQuotient (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (V : FGModuleCat.{u} 𝔽) :
    CompactSpace (Quotient (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V)) :=
  inferInstance

@[instance_reducible]
private def finBoolEndRightMulAction (d : ℕ) :
    MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ
      ((fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d) → discreteFiniteProfinite Bool) where
  smul g σ μ := σ (μ ≫ (MulOpposite.unop g).asHom)
  one_smul σ := funext fun μ ↦ congrArg σ (Category.comp_id μ)
  mul_smul _ _ σ := funext fun μ ↦ congrArg σ (Category.assoc μ _ _).symm

private lemma continuous_clopenBool {Z : Type*} [TopologicalSpace Z] {U : Set Z}
    (hU : IsClopen U) :
    Continuous (fun z : Z ↦
      (@decide (z ∈ U) (Classical.propDecidable (z ∈ U)) : discreteFiniteProfinite Bool)) := by
  rw [continuous_discrete_rng]
  rintro (_ | _)
  · have hpre : (fun z : Z ↦ @decide (z ∈ U) (Classical.propDecidable (z ∈ U))) ⁻¹' {false} =
        Uᶜ := by ext z; simp
    rw [hpre]
    exact hU.compl.isOpen
  · have hpre : (fun z : Z ↦ @decide (z ∈ U) (Classical.propDecidable (z ∈ U))) ⁻¹' {true} =
        U := by ext z; simp
    rw [hpre]
    exact hU.isOpen

/-- Continuity criterion for maps out of `profiniteBalancedCoendPair` using discreteness of the
second factor. -/
lemma continuous_profiniteBalancedCoend_lift {d : ℕ}
    {A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ}
    {V : FGModuleCat.{u} 𝔽} {Y : Type*} [TopologicalSpace Y]
    (g : A.V → (V ⟶ fgModuleFin 𝔽 d) → Y)
    (hg : ∀ u : V ⟶ fgModuleFin 𝔽 d, Continuous fun x : A.V ↦ g x u) :
    Continuous (fun p : profiniteBalancedCoendPair.{w, u} 𝔽 d A V ↦
      g p.1 (p.2 : V ⟶ fgModuleFin 𝔽 d)) :=
  continuous_prod_of_discrete_right.mpr fun u ↦ hg (u : V ⟶ fgModuleFin 𝔽 d)

end ProfiniteBalancedCoendSetoid

section ProfiniteBalancedCoendSpace

open CompHausLike Opposite

universe w u

variable (𝔽 : Type u) [Field 𝔽] [Finite 𝔽]

private lemma exists_continuous_discrete_ne_of_ne (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (V : FGModuleCat.{u} 𝔽)
    {q₁ q₂ : Quotient (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V)} (hne : q₁ ≠ q₂) :
    ∃ (ZP : Profinite.{u}) (_ : DiscreteTopology ZP)
      (f : C(Quotient (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V), ZP)),
      f q₁ ≠ f q₂ := by
  rcases Quotient.exists_rep q₁ with ⟨p₁, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨p₂, rfl⟩
  let x₁ : A.V := p₁.1
  let x₂ : A.V := p₂.1
  let u₁ : V ⟶ fgModuleFin 𝔽 d := p₁.2
  let u₂ : V ⟶ fgModuleFin 𝔽 d := p₂.2
  obtain ⟨s₁, s₂, πD, hu₁, hu₁₂, hu₂, hu₂π⟩ := exists_coend_kernel_complement_sections 𝔽 u₁ u₂
  let α₁ : End (fgModuleFin 𝔽 d) := End.of (s₁ ≫ u₁)
  let α₂ : End (fgModuleFin 𝔽 d) := End.of (s₁ ≫ u₂)
  let γ₂ : End (fgModuleFin 𝔽 d) := End.of (s₂ ≫ u₂)
  let δ₂ : End (fgModuleFin 𝔽 d) := End.of (s₂ ≫ πD ≫ u₂)
  have hnot : ¬ (MulOpposite.op α₁ • x₁ = MulOpposite.op α₂ • x₂ ∧
      MulOpposite.op γ₂ • x₂ = MulOpposite.op δ₂ • x₂) := by
    intro ⟨h₁, h₂⟩
    apply hne
    apply Quotient.sound
    exact (balancedCoendMk_eq_iff 𝔽 x₁ x₂ u₁ u₂).mp
      ((balancedCoendMk_eq_of_smul_eq 𝔽 hu₁ hu₁₂ h₁).trans
        (balancedCoendMk_eq_of_smul_eq 𝔽 hu₂ hu₂π h₂).symm)
  have hex_ab : ∃ a b : A.V, a ≠ b ∧
      ((a = MulOpposite.op α₁ • x₁ ∧ b = MulOpposite.op α₂ • x₂) ∨
       (a = MulOpposite.op γ₂ • x₂ ∧ b = MulOpposite.op δ₂ • x₂)) := by
    by_cases h₁ : MulOpposite.op α₁ • x₁ = MulOpposite.op α₂ • x₂
    · exact ⟨_, _, fun h₂ ↦ hnot ⟨h₁, h₂⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, h₁, Or.inl ⟨rfl, rfl⟩⟩
  rcases hex_ab with ⟨a, b, hab, hcases⟩
  obtain ⟨U, hU, haU, hUb⟩ := exists_isClopen_mem_of_isOpen isOpen_compl_singleton hab
  have hbU : b ∉ U := fun hb ↦ hUb hb rfl
  classical
  let F := (fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d) → discreteFiniteProfinite Bool
  let : MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ F := finBoolEndRightMulAction 𝔽 d
  let uHat : A.V → F := fun x μ ↦
    (@decide (((MulOpposite.op (End.of μ) : (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) • x) ∈ U)
      (Classical.propDecidable _) : discreteFiniteProfinite Bool)
  have huHat_cont : Continuous uHat :=
    continuous_pi fun μ ↦
      (continuous_clopenBool hU).comp
        (A.ρ (MulOpposite.op (End.of μ))).asHom.hom.hom.continuous
  have huHat_equiv : ∀ (β : End (fgModuleFin 𝔽 d)) (x : A.V),
      uHat (MulOpposite.op β • x) = MulOpposite.op β • uHat x := fun β x ↦ by
    ext μ
    change (@decide (((MulOpposite.op (End.of μ) : (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) •
        (MulOpposite.op β • x)) ∈ U) (Classical.propDecidable _) : Bool) =
      (@decide (((MulOpposite.op (End.of (μ ≫ β.asHom)) : (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) • x) ∈ U)
        (Classical.propDecidable _) : Bool)
    rw [← mul_smul]
    rfl
  have : Finite (fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d) := Module.finite_of_finite 𝔽
  have : Finite (V ⟶ fgModuleFin 𝔽 d) := Module.finite_of_finite 𝔽
  have : Finite F := Pi.finite
  have : Finite (balancedCoendQuotient 𝔽 d F V) :=
    Finite.of_surjective (Quotient.mk (balancedCoendSetoid 𝔽 d F V)) Quotient.mk_surjective
  let ZP : Profinite.{u} := discreteFiniteProfinite (balancedCoendQuotient 𝔽 d F V)
  let toZP : balancedCoendQuotient 𝔽 d F V → ZP := id
  let rawMap : profiniteBalancedCoendPair.{w, u} 𝔽 d A V → ZP :=
    fun p ↦ toZP (balancedCoendMk 𝔽 (uHat p.1) (p.2 : V ⟶ fgModuleFin 𝔽 d))
  have hraw_cont : Continuous rawMap :=
    continuous_profiniteBalancedCoend_lift 𝔽
      (fun x u ↦ toZP (balancedCoendMk 𝔽 (uHat x) u))
      fun u ↦ by
        have hmk : Continuous (fun σ : F ↦ toZP (balancedCoendMk 𝔽 σ u)) :=
          continuous_of_discreteTopology
        exact hmk.comp huHat_cont
  have hraw_rel : ∀ p q : profiniteBalancedCoendPair.{w, u} 𝔽 d A V,
      (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V).r p q → rawMap p = rawMap q :=
    fun _ _ hpq ↦ profiniteBalancedCoendSetoid_eq_of_step 𝔽 rawMap
      (fun x u β ↦ by
        change balancedCoendMk 𝔽 (uHat (MulOpposite.op β • x)) u =
          balancedCoendMk 𝔽 (uHat x) (u ≫ β.asHom)
        rw [huHat_equiv]
        exact balancedCoendMk_smul_eq 𝔽 (uHat x) u β)
      hpq
  refine ⟨ZP, inferInstance,
    ⟨Quotient.lift rawMap hraw_rel, Continuous.quotient_lift hraw_cont hraw_rel⟩,
    fun hfeq ↦ ?_⟩
  have hmk_eq : balancedCoendMk 𝔽 (uHat x₁) u₁ = balancedCoendMk 𝔽 (uHat x₂) u₂ := hfeq
  have huHat_ne : uHat a ≠ uHat b := by
    intro heq
    have hev : (uHat a (𝟙 (fgModuleFin 𝔽 d)) : Bool) = (uHat b (𝟙 (fgModuleFin 𝔽 d)) : Bool) :=
      congrArg (fun σ : F ↦ (σ (𝟙 (fgModuleFin 𝔽 d)) : Bool)) heq
    have ha1 : ((MulOpposite.op (End.of (𝟙 (fgModuleFin 𝔽 d))) :
        (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) • a) = a :=
      one_smul (End (fgModuleFin 𝔽 d))ᵐᵒᵖ a
    have hb1 : ((MulOpposite.op (End.of (𝟙 (fgModuleFin 𝔽 d))) :
        (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) • b) = b :=
      one_smul (End (fgModuleFin 𝔽 d))ᵐᵒᵖ b
    change (@decide (((MulOpposite.op (End.of (𝟙 (fgModuleFin 𝔽 d))) :
        (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) • a) ∈ U) (Classical.propDecidable _) : Bool) =
      (@decide (((MulOpposite.op (End.of (𝟙 (fgModuleFin 𝔽 d))) :
        (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) • b) ∈ U) (Classical.propDecidable _) : Bool) at hev
    rw [ha1, hb1, @decide_eq_true _ (Classical.propDecidable _) haU,
      @decide_eq_false _ (Classical.propDecidable _) hbU] at hev
    exact Bool.noConfusion hev
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply huHat_ne
    rw [huHat_equiv, huHat_equiv]
    have hev := congrArg (fun q ↦ balancedCoendEval 𝔽 d F (balancedCoendMap 𝔽 s₁ q)) hmk_eq
    simpa only [balancedCoendMap_mk, balancedCoendEval_mk] using hev
  · apply huHat_ne
    rw [huHat_equiv, huHat_equiv]
    have h₁F : MulOpposite.op α₁ • uHat x₁ = MulOpposite.op α₂ • uHat x₂ := by
      have hev := congrArg (fun q ↦ balancedCoendEval 𝔽 d F (balancedCoendMap 𝔽 s₁ q)) hmk_eq
      simpa only [balancedCoendMap_mk, balancedCoendEval_mk] using hev
    have hprojF : balancedCoendMk 𝔽 (uHat x₂) u₂ = balancedCoendMk 𝔽 (uHat x₂) (πD ≫ u₂) :=
      hmk_eq.symm.trans (balancedCoendMk_eq_of_smul_eq 𝔽 hu₁ hu₁₂ h₁F)
    have hev := congrArg (fun q ↦ balancedCoendEval 𝔽 d F (balancedCoendMap 𝔽 s₂ q)) hprojF
    simpa only [balancedCoendMap_mk, balancedCoendEval_mk, Category.assoc] using hev

/-- Hausdorffness of `Quotient (profiniteBalancedCoendSetoid 𝔽 d A V)` over a finite field. -/
instance instT2SpaceProfiniteBalancedCoendQuotient (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (V : FGModuleCat.{u} 𝔽) :
    T2Space (Quotient (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V)) := by
  refine T2Space.mk fun q₁ q₂ hne ↦ ?_
  obtain ⟨_, _, f, hfne⟩ := exists_continuous_discrete_ne_of_ne.{w, u} 𝔽 d A V hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hq₁, hq₂, hdisj⟩ := t2_separation hfne
  exact ⟨f ⁻¹' U₁, f ⁻¹' U₂, hU₁.preimage f.continuous, hU₂.preimage f.continuous,
    hq₁, hq₂, hdisj.preimage f⟩

/-- Total disconnectedness of `Quotient (profiniteBalancedCoendSetoid 𝔽 d A V)` over a finite
field. -/
instance instTotallyDisconnectedProfiniteBalancedCoendQuotient (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (V : FGModuleCat.{u} 𝔽) :
    TotallyDisconnectedSpace (Quotient (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V)) := by
  refine TotallyDisconnectedSpace.mk fun s _ hs q₁ hq₁ q₂ hq₂ ↦ ?_
  by_contra hne
  obtain ⟨_, _, f, hfne⟩ := exists_continuous_discrete_ne_of_ne.{w, u} 𝔽 d A V hne
  exact hfne ((hs.image f f.continuous.continuousOn).subsingleton ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩)

/-- Profinite balanced coend space $A.V \times_{\mathrm{End}(\mathbb{F}^d)}
\mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$ as an object of `Profinite`. -/
def profiniteBalancedCoendObj (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (V : FGModuleCat.{u} 𝔽) :
    Profinite.{max w u} :=
  Profinite.of (Quotient (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V))

/-- Definitional unfolding of `profiniteBalancedCoendObj`. -/
lemma profiniteBalancedCoendObj_def (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (V : FGModuleCat.{u} 𝔽) :
    profiniteBalancedCoendObj.{w, u} 𝔽 d A V =
      Profinite.of (Quotient (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V)) := rfl

/-- Quotient constructor $[x, u]$ in `profiniteBalancedCoendObj 𝔽 d A V`. -/
def profiniteBalancedCoendMk {d : ℕ}
    {A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ}
    {V : FGModuleCat.{u} 𝔽} (x : A.V) (u : V ⟶ fgModuleFin 𝔽 d) :
    profiniteBalancedCoendObj.{w, u} 𝔽 d A V :=
  Quotient.mk (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V)
    (x, (u : ↥((fgModuleRepresentableProfinitePresheaf 𝔽 (fgModuleFin 𝔽 d)).obj (op V))))

/-- Definitional unfolding of `profiniteBalancedCoendMk`. -/
lemma profiniteBalancedCoendMk_def {d : ℕ}
    {A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ}
    {V : FGModuleCat.{u} 𝔽} (x : A.V) (u : V ⟶ fgModuleFin 𝔽 d) :
    profiniteBalancedCoendMk.{w, u} 𝔽 x u =
      Quotient.mk (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V)
        (x, (u : ↥((fgModuleRepresentableProfinitePresheaf 𝔽 (fgModuleFin 𝔽 d)).obj (op V)))) :=
  rfl

/-- Equality of classes in `profiniteBalancedCoendObj` agrees with equality in the algebraic
`balancedCoendQuotient`. -/
lemma profiniteBalancedCoendMk_eq_iff {d : ℕ}
    {A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ}
    {V : FGModuleCat.{u} 𝔽} (x₁ x₂ : A.V) (u₁ u₂ : V ⟶ fgModuleFin 𝔽 d) :
    profiniteBalancedCoendMk.{w, u} 𝔽 (A := A) x₁ u₁ = profiniteBalancedCoendMk 𝔽 x₂ u₂ ↔
      balancedCoendMk 𝔽 x₁ u₁ = balancedCoendMk 𝔽 x₂ u₂ :=
  (Quotient.eq (r := profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V)).trans
    (balancedCoendMk_eq_iff 𝔽 x₁ x₂ u₁ u₂).symm

/-- Balancing identity `[op α • x, u] = [x, u ≫ α.asHom]` in `profiniteBalancedCoendObj`. -/
lemma profiniteBalancedCoendMk_smul_eq {d : ℕ}
    {A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ}
    {V : FGModuleCat.{u} 𝔽} (x : A.V) (u : V ⟶ fgModuleFin 𝔽 d)
    (α : End (fgModuleFin 𝔽 d)) :
    profiniteBalancedCoendMk.{w, u} 𝔽 (A := A) (MulOpposite.op α • x) u =
      profiniteBalancedCoendMk 𝔽 x (u ≫ α.asHom) :=
  (profiniteBalancedCoendMk_eq_iff 𝔽 _ _ _ _).mpr (balancedCoendMk_smul_eq 𝔽 x u α)

/-- For fixed `u : V ⟶ fgModuleFin 𝔽 d`, `x ↦ profiniteBalancedCoendMk 𝔽 x u` is continuous. -/
lemma continuous_profiniteBalancedCoendMk_left {d : ℕ}
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {V : FGModuleCat.{u} 𝔽} (u : V ⟶ fgModuleFin 𝔽 d) :
    Continuous (fun x : A.V ↦ profiniteBalancedCoendMk.{w, u} 𝔽 (A := A) x u) := by
  let uDisc : ↥((fgModuleRepresentableProfinitePresheaf 𝔽 (fgModuleFin 𝔽 d)).obj (op V)) := u
  exact continuous_coinduced_rng.comp (Continuous.prodMk_left uDisc)

/-- `[Nontrivial]` transfers from `A.V` to `profiniteBalancedCoendObj 𝔽 d A (fgModuleFin 𝔽 d)`. -/
scoped instance instNontrivialProfiniteBalancedCoendObjFgModuleFin (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) [Nontrivial A.V] :
    Nontrivial (profiniteBalancedCoendObj.{w, u} 𝔽 d A (fgModuleFin 𝔽 d)) := by
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne A.V
  refine ⟨⟨profiniteBalancedCoendMk 𝔽 x₁ (𝟙 (fgModuleFin 𝔽 d)),
    profiniteBalancedCoendMk 𝔽 x₂ (𝟙 (fgModuleFin 𝔽 d)), fun h ↦ hne ?_⟩⟩
  have hmk := (profiniteBalancedCoendMk_eq_iff 𝔽 x₁ x₂ _ _).mp h
  have hev := congrArg (balancedCoendEval 𝔽 d A.V) hmk
  rwa [balancedCoendEval_mk_id, balancedCoendEval_mk_id] at hev

end ProfiniteBalancedCoendSpace

section ProfiniteBalancedCoendMaps

open CompHausLike Opposite

universe w u

variable (𝔽 : Type u) [Field 𝔽] [Finite 𝔽]

/-- Precomposition with `f : V' ⟶ V` respects `profiniteBalancedCoendSetoid`. -/
lemma profiniteBalancedCoendMapV_rel {d : ℕ}
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {V' V : FGModuleCat.{u} 𝔽} (f : V' ⟶ V)
    (p₁ p₂ : profiniteBalancedCoendPair.{w, u} 𝔽 d A V)
    (h : (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V).r p₁ p₂) :
    profiniteBalancedCoendMk.{w, u} 𝔽 (A := A) p₁.1 (f ≫ (p₁.2 : V ⟶ fgModuleFin 𝔽 d)) =
      profiniteBalancedCoendMk 𝔽 p₂.1 (f ≫ (p₂.2 : V ⟶ fgModuleFin 𝔽 d)) :=
  (profiniteBalancedCoendMk_eq_iff 𝔽 _ _ _ _).mpr
    (balancedCoendMap_rel 𝔽 f _ _ ((profiniteBalancedCoendSetoid_rel_iff 𝔽 d A V p₁ p₂).mp h))

/-- Contravariant `Profinite` morphism $[x, u] \mapsto [x, f \gg u]$ along $f : V' \to V$. -/
def profiniteBalancedCoendMapV {d : ℕ}
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {V' V : FGModuleCat.{u} 𝔽} (f : V' ⟶ V) :
    profiniteBalancedCoendObj.{w, u} 𝔽 d A V ⟶ profiniteBalancedCoendObj.{w, u} 𝔽 d A V' :=
  CompHausLike.ofHom _
    { toFun := Quotient.lift (s := profiniteBalancedCoendSetoid.{w, u} 𝔽 d A V)
        (fun p : profiniteBalancedCoendPair.{w, u} 𝔽 d A V ↦
          profiniteBalancedCoendMk.{w, u} 𝔽 (A := A) p.1 (f ≫ (p.2 : V ⟶ fgModuleFin 𝔽 d)))
        (profiniteBalancedCoendMapV_rel 𝔽 A f)
      continuous_toFun := Continuous.quotient_lift
        (continuous_profiniteBalancedCoend_lift 𝔽
          (fun x u ↦ profiniteBalancedCoendMk.{w, u} 𝔽 (A := A) x (f ≫ u))
          fun u ↦ continuous_profiniteBalancedCoendMk_left 𝔽 A (f ≫ u))
        (profiniteBalancedCoendMapV_rel 𝔽 A f) }

/-- Definitional unfolding of `profiniteBalancedCoendMapV`. -/
lemma profiniteBalancedCoendMapV_def {d : ℕ}
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {V' V : FGModuleCat.{u} 𝔽} (f : V' ⟶ V) :
    profiniteBalancedCoendMapV.{w, u} 𝔽 A f =
      CompHausLike.ofHom _
        { toFun := (profiniteBalancedCoendMapV.{w, u} 𝔽 A f).hom.hom
          continuous_toFun := (profiniteBalancedCoendMapV.{w, u} 𝔽 A f).hom.hom.continuous } :=
  rfl

/-- Evaluating `profiniteBalancedCoendMapV 𝔽 A f` on `[x, u]` yields `[x, f ≫ u]`. -/
@[simp, grind =]
lemma profiniteBalancedCoendMapV_mk {d : ℕ}
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {V' V : FGModuleCat.{u} 𝔽} (f : V' ⟶ V) (x : A.V) (u : V ⟶ fgModuleFin 𝔽 d) :
    profiniteBalancedCoendMapV.{w, u} 𝔽 A f (profiniteBalancedCoendMk 𝔽 x u) =
      profiniteBalancedCoendMk 𝔽 x (f ≫ u) := rfl

/-- Applying an equivariant map `ψ : A₁ ⟶ A₂` respects `profiniteBalancedCoendSetoid`. -/
lemma profiniteBalancedCoendMapA_rel {d : ℕ}
    {A₁ A₂ : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂)
    (V : FGModuleCat.{u} 𝔽)
    (p₁ p₂ : profiniteBalancedCoendPair.{w, u} 𝔽 d A₁ V)
    (h : (profiniteBalancedCoendSetoid.{w, u} 𝔽 d A₁ V).r p₁ p₂) :
    profiniteBalancedCoendMk.{w, u} 𝔽 (A := A₂) (ψ.hom p₁.1) (p₁.2 : V ⟶ fgModuleFin 𝔽 d) =
      profiniteBalancedCoendMk 𝔽 (ψ.hom p₂.1) (p₂.2 : V ⟶ fgModuleFin 𝔽 d) :=
  profiniteBalancedCoendSetoid_eq_of_step 𝔽
    (fun p ↦ profiniteBalancedCoendMk.{w, u} 𝔽 (A := A₂) (ψ.hom p.1) (p.2 : V ⟶ fgModuleFin 𝔽 d))
    (fun x u α ↦ by
      have hcomm : ψ.hom (MulOpposite.op α • x) = MulOpposite.op α • ψ.hom x :=
        ConcreteCategory.congr_hom (ψ.comm (MulOpposite.op α)) x
      change profiniteBalancedCoendMk 𝔽 (ψ.hom (MulOpposite.op α • x)) u =
        profiniteBalancedCoendMk 𝔽 (ψ.hom x) (u ≫ α.asHom)
      rw [hcomm]
      exact profiniteBalancedCoendMk_smul_eq 𝔽 (ψ.hom x) u α)
    h

/-- Covariant `Profinite` morphism $[x, u] \mapsto [\psi(x), u]$ along an equivariant map
$\psi : A_1 \to A_2$. -/
def profiniteBalancedCoendMapA {d : ℕ}
    {A₁ A₂ : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂)
    (V : FGModuleCat.{u} 𝔽) :
    profiniteBalancedCoendObj.{w, u} 𝔽 d A₁ V ⟶ profiniteBalancedCoendObj.{w, u} 𝔽 d A₂ V :=
  CompHausLike.ofHom _
    { toFun := Quotient.lift (s := profiniteBalancedCoendSetoid.{w, u} 𝔽 d A₁ V)
        (fun p : profiniteBalancedCoendPair.{w, u} 𝔽 d A₁ V ↦
          profiniteBalancedCoendMk.{w, u} 𝔽 (A := A₂) (ψ.hom p.1) (p.2 : V ⟶ fgModuleFin 𝔽 d))
        (profiniteBalancedCoendMapA_rel 𝔽 ψ V)
      continuous_toFun := Continuous.quotient_lift
        (continuous_profiniteBalancedCoend_lift 𝔽
          (fun x u ↦ profiniteBalancedCoendMk.{w, u} 𝔽 (A := A₂) (ψ.hom x) u)
          fun u ↦ (continuous_profiniteBalancedCoendMk_left 𝔽 A₂ u).comp
            ψ.hom.hom.hom.continuous)
        (profiniteBalancedCoendMapA_rel 𝔽 ψ V) }

/-- Definitional unfolding of `profiniteBalancedCoendMapA`. -/
lemma profiniteBalancedCoendMapA_def {d : ℕ}
    {A₁ A₂ : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂)
    (V : FGModuleCat.{u} 𝔽) :
    profiniteBalancedCoendMapA.{w, u} 𝔽 ψ V =
      CompHausLike.ofHom _
        { toFun := (profiniteBalancedCoendMapA.{w, u} 𝔽 ψ V).hom.hom
          continuous_toFun := (profiniteBalancedCoendMapA.{w, u} 𝔽 ψ V).hom.hom.continuous } :=
  rfl

/-- Evaluating `profiniteBalancedCoendMapA 𝔽 ψ V` on `[x, u]` yields `[ψ.hom x, u]`. -/
@[simp, grind =]
lemma profiniteBalancedCoendMapA_mk {d : ℕ}
    {A₁ A₂ : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂)
    (V : FGModuleCat.{u} 𝔽) (x : A₁.V) (u : V ⟶ fgModuleFin 𝔽 d) :
    profiniteBalancedCoendMapA.{w, u} 𝔽 ψ V (profiniteBalancedCoendMk 𝔽 x u) =
      profiniteBalancedCoendMk 𝔽 (ψ.hom x) u := rfl

/-- Underlying profinite presheaf $V \mapsto A.V \times_{\mathrm{End}(\mathbb{F}^d)}
\mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$ associated to $A$. -/
def profiniteBalancedCoendPresheafObj (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u} where
  obj V := profiniteBalancedCoendObj.{w, u} 𝔽 d A (unop V)
  map f := profiniteBalancedCoendMapV.{w, u} 𝔽 A f.unop
  map_id _ := by
    ext q
    refine Quotient.inductionOn q fun p ↦ ?_
    exact congrArg (profiniteBalancedCoendMk 𝔽 p.1) (Category.id_comp _)
  map_comp f g := by
    ext q
    refine Quotient.inductionOn q fun p ↦ ?_
    exact congrArg (profiniteBalancedCoendMk 𝔽 p.1) (Category.assoc g.unop f.unop _).symm

/-- Definitional unfolding of `profiniteBalancedCoendPresheafObj`. -/
lemma profiniteBalancedCoendPresheafObj_def (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    profiniteBalancedCoendPresheafObj.{w, u} 𝔽 d A =
      { obj := fun V ↦ profiniteBalancedCoendObj.{w, u} 𝔽 d A (unop V)
        map := fun f ↦ profiniteBalancedCoendMapV.{w, u} 𝔽 A f.unop
        map_id := (profiniteBalancedCoendPresheafObj.{w, u} 𝔽 d A).map_id
        map_comp := (profiniteBalancedCoendPresheafObj.{w, u} 𝔽 d A).map_comp } := rfl

/-- Object evaluation of `profiniteBalancedCoendPresheafObj 𝔽 d A` at `op V`. -/
@[simp, grind =]
lemma profiniteBalancedCoendPresheafObj_obj (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (V : FGModuleCat.{u} 𝔽) :
    (profiniteBalancedCoendPresheafObj.{w, u} 𝔽 d A).obj (op V) =
      profiniteBalancedCoendObj.{w, u} 𝔽 d A V := rfl

/-- Morphism evaluation of `profiniteBalancedCoendPresheafObj 𝔽 d A` along `f.op`. -/
@[simp, grind =]
lemma profiniteBalancedCoendPresheafObj_map (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {V' V : FGModuleCat.{u} 𝔽} (f : V' ⟶ V) :
    (profiniteBalancedCoendPresheafObj.{w, u} 𝔽 d A).map f.op =
      profiniteBalancedCoendMapV.{w, u} 𝔽 A f := rfl

/-- Induced morphism of profinite balanced coend presheaves along $\psi : A_1 \to A_2$. -/
def profiniteBalancedCoendPresheafMap (d : ℕ)
    {A₁ A₂ : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂) :
    profiniteBalancedCoendPresheafObj.{w, u} 𝔽 d A₁ ⟶
      profiniteBalancedCoendPresheafObj.{w, u} 𝔽 d A₂ where
  app V := profiniteBalancedCoendMapA.{w, u} 𝔽 ψ (unop V)
  naturality _ _ _ := by
    ext q
    exact Quotient.inductionOn q fun _ ↦ rfl

/-- Definitional unfolding of `profiniteBalancedCoendPresheafMap`. -/
lemma profiniteBalancedCoendPresheafMap_def (d : ℕ)
    {A₁ A₂ : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂) :
    profiniteBalancedCoendPresheafMap.{w, u} 𝔽 d ψ =
      { app := fun V ↦ profiniteBalancedCoendMapA.{w, u} 𝔽 ψ (unop V)
        naturality := (profiniteBalancedCoendPresheafMap.{w, u} 𝔽 d ψ).naturality } := rfl

/-- Component at `op V` of `profiniteBalancedCoendPresheafMap 𝔽 d ψ`. -/
@[simp, grind =]
lemma profiniteBalancedCoendPresheafMap_app (d : ℕ)
    {A₁ A₂ : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂)
    (V : FGModuleCat.{u} 𝔽) :
    (profiniteBalancedCoendPresheafMap.{w, u} 𝔽 d ψ).app (op V) =
      profiniteBalancedCoendMapA.{w, u} 𝔽 ψ V := rfl

end ProfiniteBalancedCoendMaps

section BoundedRankInductionFunctor

open Opposite

universe w u

variable (𝔽 : Type u) [Field 𝔽] [Finite 𝔽]

/-- Balanced coend functor sending a profinite right $\mathrm{End}(\mathbb{F}^d)$-set $A$ to the
profinite presheaf $V \mapsto A.V \times_{\mathrm{End}(\mathbb{F}^d)}
\mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$. -/
def profiniteBalancedCoendPresheaf (d : ℕ) :
    Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ ⥤
      ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) where
  obj A := profiniteBalancedCoendPresheafObj.{w, u} 𝔽 d A
  map ψ := profiniteBalancedCoendPresheafMap.{w, u} 𝔽 d ψ
  map_id _ := by
    ext _ q
    exact Quotient.inductionOn q fun _ ↦ rfl
  map_comp _ _ := by
    ext _ q
    exact Quotient.inductionOn q fun _ ↦ rfl

/-- Definitional unfolding of `profiniteBalancedCoendPresheaf`. -/
lemma profiniteBalancedCoendPresheaf_def (d : ℕ) :
    profiniteBalancedCoendPresheaf.{w, u} 𝔽 d =
      { obj := fun A ↦ profiniteBalancedCoendPresheafObj.{w, u} 𝔽 d A
        map := fun ψ ↦ profiniteBalancedCoendPresheafMap.{w, u} 𝔽 d ψ
        map_id := (profiniteBalancedCoendPresheaf.{w, u} 𝔽 d).map_id
        map_comp := (profiniteBalancedCoendPresheaf.{w, u} 𝔽 d).map_comp } := rfl

/-- Object evaluation of `(profiniteBalancedCoendPresheaf 𝔽 d).obj A` at `op V`. -/
@[simp, grind =]
lemma profiniteBalancedCoendPresheaf_obj_obj (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (V : FGModuleCat.{u} 𝔽) :
    ((profiniteBalancedCoendPresheaf.{w, u} 𝔽 d).obj A).obj (op V) =
      profiniteBalancedCoendObj.{w, u} 𝔽 d A V := rfl

/-- Morphism evaluation of `(profiniteBalancedCoendPresheaf 𝔽 d).obj A` along `f.op`. -/
@[simp, grind =]
lemma profiniteBalancedCoendPresheaf_obj_map (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {V' V : FGModuleCat.{u} 𝔽} (f : V' ⟶ V) :
    ((profiniteBalancedCoendPresheaf.{w, u} 𝔽 d).obj A).map f.op =
      profiniteBalancedCoendMapV.{w, u} 𝔽 A f := rfl

/-- Component at `op V` of `(profiniteBalancedCoendPresheaf 𝔽 d).map ψ`. -/
@[simp, grind =]
lemma profiniteBalancedCoendPresheaf_map_app (d : ℕ)
    {A₁ A₂ : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂)
    (V : FGModuleCat.{u} 𝔽) :
    ((profiniteBalancedCoendPresheaf.{w, u} 𝔽 d).map ψ).app (op V) =
      profiniteBalancedCoendMapA.{w, u} 𝔽 ψ V := rfl

/-- Balanced coend induction functor $i_d : \mathcal{G}\langle d\rangle^{\mathrm{op}}(\mathbb{F})
\to \mathcal{G}^{\mathrm{op}}(\mathbb{F})$, sending $S$ to
$V \mapsto S(\mathbb{F}^d) \times_{\mathrm{End}(\mathbb{F}^d)}
\mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$. -/
def boundedRankInduction (d : ℕ) :
    (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) ⥤
      ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) :=
  boundedRankEvalAction 𝔽 d ⋙ profiniteBalancedCoendPresheaf.{w, u} 𝔽 d

/-- Definitional unfolding of `boundedRankInduction`. -/
lemma boundedRankInduction_def (d : ℕ) :
    boundedRankInduction.{w, u} 𝔽 d =
      boundedRankEvalAction 𝔽 d ⋙ profiniteBalancedCoendPresheaf.{w, u} 𝔽 d := rfl

/-- Object evaluation of `(boundedRankInduction 𝔽 d).obj S` at `op V`. -/
@[simp, grind =]
lemma boundedRankInduction_obj_obj (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (V : FGModuleCat.{u} 𝔽) :
    ((boundedRankInduction.{w, u} 𝔽 d).obj S).obj (op V) =
      profiniteBalancedCoendObj.{w, u} 𝔽 d ((boundedRankEvalAction 𝔽 d).obj S) V := rfl

/-- Morphism evaluation of `(boundedRankInduction 𝔽 d).obj S` along `f.op`. -/
@[simp, grind =]
lemma boundedRankInduction_obj_map (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    {V' V : FGModuleCat.{u} 𝔽} (f : V' ⟶ V) :
    ((boundedRankInduction.{w, u} 𝔽 d).obj S).map f.op =
      profiniteBalancedCoendMapV.{w, u} 𝔽 ((boundedRankEvalAction 𝔽 d).obj S) f := rfl

/-- Component at `op V` of `(boundedRankInduction 𝔽 d).map η`. -/
@[simp, grind =]
lemma boundedRankInduction_map_app (d : ℕ)
    {S₁ S₂ : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}} (η : S₁ ⟶ S₂)
    (V : FGModuleCat.{u} 𝔽) :
    ((boundedRankInduction.{w, u} 𝔽 d).map η).app (op V) =
      profiniteBalancedCoendMapA.{w, u} 𝔽 ((boundedRankEvalAction 𝔽 d).map η) V := rfl

/-- Compatibility isomorphism identifying `boundedRankFromAction 𝔽 d ⋙ boundedRankInduction 𝔽 d`
with `profiniteBalancedCoendPresheaf 𝔽 d` across `boundedRankProfiniteActionEquivalence`. -/
noncomputable def boundedRankFromActionInductionIso (d : ℕ) :
    boundedRankFromAction 𝔽 d ⋙ boundedRankInduction.{w, u} 𝔽 d ≅
      profiniteBalancedCoendPresheaf.{w, u} 𝔽 d :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (boundedRankProfiniteActionEquivalence 𝔽 d).counitIso
      (profiniteBalancedCoendPresheaf.{w, u} 𝔽 d) ≪≫
    Functor.leftUnitor _

/-- Definitional unfolding of `boundedRankFromActionInductionIso`. -/
lemma boundedRankFromActionInductionIso_def (d : ℕ) :
    boundedRankFromActionInductionIso.{w, u} 𝔽 d =
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (boundedRankProfiniteActionEquivalence 𝔽 d).counitIso
          (profiniteBalancedCoendPresheaf.{w, u} 𝔽 d) ≪≫
        Functor.leftUnitor _) := rfl

/-- Component at `A` of `(boundedRankFromActionInductionIso 𝔽 d).hom`. -/
@[simp, grind =]
lemma boundedRankFromActionInductionIso_hom_app (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    (boundedRankFromActionInductionIso.{w, u} 𝔽 d).hom.app A =
      (profiniteBalancedCoendPresheaf.{w, u} 𝔽 d).map
        ((boundedRankProfiniteActionEquivalence 𝔽 d).counitIso.hom.app A) := by
  change 𝟙 _ ≫ (profiniteBalancedCoendPresheaf.{w, u} 𝔽 d).map _ ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- Component at `A` of `(boundedRankFromActionInductionIso 𝔽 d).inv`. -/
@[simp, grind =]
lemma boundedRankFromActionInductionIso_inv_app (d : ℕ)
    (A : Action Profinite.{max w u} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    (boundedRankFromActionInductionIso.{w, u} 𝔽 d).inv.app A =
      (profiniteBalancedCoendPresheaf.{w, u} 𝔽 d).map
        ((boundedRankProfiniteActionEquivalence 𝔽 d).counitIso.inv.app A) := by
  change 𝟙 _ ≫ (profiniteBalancedCoendPresheaf.{w, u} 𝔽 d).map _ ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

end BoundedRankInductionFunctor

end CategoryTheory
