module

public import PaperLib.CategoryTheory.Functor.BoundedRankAction

/-!
# Algebraic Balanced Coends and the Four-Endomorphism Criterion

Over an arbitrary field $\mathbb{F}$, this module formalizes the algebraic balanced coend
$X \times_{\mathrm{End}(\mathbb{F}^d)} \mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$ associated to a
right $\mathrm{End}(\mathbb{F}^d)$-set $X$ and a finite-dimensional $\mathbb{F}$-vector space $V$
in `FGModuleCat 𝔽`, its contravariant functoriality in $V$, its action evaluation map at
$V = \mathbb{F}^d$, and the closed-form four-endomorphism kernel-complement criterion characterizing
when two pairs $(x_1, u_1)$ and $(x_2, u_2)$ represent the same balanced coend class.

## Main declarations

- `CategoryTheory.BalancedCoendStep`, `CategoryTheory.balancedCoendSetoid`,
  `CategoryTheory.balancedCoendQuotient`, `CategoryTheory.balancedCoendMk`:
  elementary generating step $(\mathrm{op}\,\alpha \bullet x, u) \sim (x, u \gg \alpha)$, generated
  equivalence relation, and algebraic balanced coend quotient
  $X \times_{\mathrm{End}(\mathbb{F}^d)} \mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$.
- `CategoryTheory.exists_nontrivial_balancedCoendStep`,
  `CategoryTheory.exists_nontrivial_not_balancedCoendStep`,
  `CategoryTheory.instNontrivialBalancedCoendQuotientFgModuleFin`:
  `[Nontrivial]` positive and negative witnesses on distinct pairs and nontriviality of the
  $\mathbb{F}^d$-component balanced coend quotient.
- `CategoryTheory.balancedCoendMap`, `CategoryTheory.balancedCoendEval`:
  contravariant functoriality $[x, u] \mapsto [x, f \gg u]$ in $V$ and action evaluation
  $[x, \mu] \mapsto \mathrm{op}\,\mu \bullet x$ at $V = \mathbb{F}^d$.
- `CategoryTheory.exists_coend_kernel_complement_sections`,
  `CategoryTheory.balancedCoendMk_eq_of_smul_eq`,
  `CategoryTheory.exists_endomorphisms_balancedCoendSetoid_iff`,
  `CategoryTheory.exists_endomorphisms_balancedCoendMk_eq_iff`:
  linear kernel-complement sections and the closed-form four-endomorphism criterion over any field
  $\mathbb{F}$ with endomorphisms depending only on $(u_1, u_2)$.
-/

@[expose] public section

namespace CategoryTheory

section BalancedCoendQuotient

/- Universe `w` parameterizes the right `End(𝔽^d)`-action carrier `X : Type w` independently of the
ground field universe `u`. -/
universe w u

variable (𝔽 : Type u) [Field 𝔽]

/-- Elementary generating step `(op α • x, u) ~ (x, u ≫ α.asHom)` of the balanced coend relation on
$X \times \mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$ for a right $\mathrm{End}(\mathbb{F}^d)$-set
$X$. -/
def BalancedCoendStep (d : ℕ) (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    (V : FGModuleCat.{u} 𝔽) (p₁ p₂ : X × (V ⟶ fgModuleFin 𝔽 d)) : Prop :=
  ∃ (x : X) (u : V ⟶ fgModuleFin 𝔽 d) (α : End (fgModuleFin 𝔽 d)),
    p₁ = (MulOpposite.op α • x, u) ∧ p₂ = (x, u ≫ α.asHom)

/-- Definitional unfolding of `BalancedCoendStep`. -/
lemma balancedCoendStep_def (d : ℕ) (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    (V : FGModuleCat.{u} 𝔽) :
    BalancedCoendStep 𝔽 d X V = fun p₁ p₂ ↦
      ∃ (x : X) (u : V ⟶ fgModuleFin 𝔽 d) (α : End (fgModuleFin 𝔽 d)),
        p₁ = (MulOpposite.op α • x, u) ∧ p₂ = (x, u ≫ α.asHom) := rfl

/-- Equivalence unfolding `BalancedCoendStep` into an existential over a point, linear map, and
endomorphism of $\mathbb{F}^d$. -/
@[grind =]
lemma balancedCoendStep_iff (d : ℕ) (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    (V : FGModuleCat.{u} 𝔽) (p₁ p₂ : X × (V ⟶ fgModuleFin 𝔽 d)) :
    BalancedCoendStep 𝔽 d X V p₁ p₂ ↔
      ∃ (x : X) (u : V ⟶ fgModuleFin 𝔽 d) (α : End (fgModuleFin 𝔽 d)),
        p₁ = (MulOpposite.op α • x, u) ∧ p₂ = (x, u ≫ α.asHom) := Iff.rfl

@[instance_reducible]
private def dualEndRightMulAction (d : ℕ) :
    MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ ((Fin d → 𝔽) → 𝔽) where
  smul g φ v := φ ((MulOpposite.unop g).asHom.hom.hom v)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Positive `[Nontrivial]` witness for `CategoryTheory.BalancedCoendStep` on distinct pairs. -/
theorem exists_nontrivial_balancedCoendStep :
    ∃ (X : Type u) (inst : MulAction (End (fgModuleFin 𝔽 1))ᵐᵒᵖ X)
      (p₁ p₂ : X × (fgModuleFin 𝔽 1 ⟶ fgModuleFin 𝔽 1)),
      Nontrivial X ∧ p₁ ≠ p₂ ∧ @BalancedCoendStep 𝔽 _ 1 X inst (fgModuleFin 𝔽 1) p₁ p₂ := by
  let : MulAction (End (fgModuleFin 𝔽 1))ᵐᵒᵖ ((Fin 1 → 𝔽) → 𝔽) := dualEndRightMulAction 𝔽 1
  let φ₁ : (Fin 1 → 𝔽) → 𝔽 := fun v ↦ v 0
  have hnt : Nontrivial ((Fin 1 → 𝔽) → 𝔽) :=
    ⟨⟨0, φ₁, fun h ↦ one_ne_zero (congrFun h (fun _ ↦ 1)).symm⟩⟩
  refine ⟨(Fin 1 → 𝔽) → 𝔽, inferInstance, (0, 𝟙 (fgModuleFin 𝔽 1)), (φ₁, 0), hnt, ?_, ?_⟩
  · intro heq
    have hx : (0 : (Fin 1 → 𝔽) → 𝔽) = φ₁ := congrArg _root_.Prod.fst heq
    exact one_ne_zero (congrFun hx (fun _ ↦ 1)).symm
  · refine ⟨φ₁, 𝟙 (fgModuleFin 𝔽 1), End.of 0, ?_, ?_⟩
    · refine Prod.ext ?_ rfl
      ext v
      exact (rfl : (0 : 𝔽) = φ₁ 0)
    · exact Prod.ext rfl (Category.id_comp _).symm

/-- Negative `[Nontrivial]` non-tautology witness for `CategoryTheory.BalancedCoendStep` on
distinct pairs. -/
theorem exists_nontrivial_not_balancedCoendStep :
    ∃ (X : Type u) (inst : MulAction (End (fgModuleFin 𝔽 1))ᵐᵒᵖ X)
      (p₁ p₂ : X × (fgModuleFin 𝔽 1 ⟶ fgModuleFin 𝔽 1)),
      Nontrivial X ∧ p₁ ≠ p₂ ∧ ¬ @BalancedCoendStep 𝔽 _ 1 X inst (fgModuleFin 𝔽 1) p₁ p₂ := by
  let : MulAction (End (fgModuleFin 𝔽 1))ᵐᵒᵖ ((Fin 1 → 𝔽) → 𝔽) := dualEndRightMulAction 𝔽 1
  let φ₁ : (Fin 1 → 𝔽) → 𝔽 := fun v ↦ v 0
  have hnt : Nontrivial ((Fin 1 → 𝔽) → 𝔽) :=
    ⟨⟨0, φ₁, fun h ↦ one_ne_zero (congrFun h (fun _ ↦ 1)).symm⟩⟩
  refine ⟨(Fin 1 → 𝔽) → 𝔽, inferInstance, (φ₁, 𝟙 (fgModuleFin 𝔽 1)), (0, 0), hnt, ?_, ?_⟩
  · intro heq
    have hx : φ₁ = (0 : (Fin 1 → 𝔽) → 𝔽) := congrArg _root_.Prod.fst heq
    exact one_ne_zero (congrFun hx (fun _ ↦ 1))
  · rintro ⟨x, _, α, hp₁, hp₂⟩
    have hx0 : φ₁ = MulOpposite.op α • x := congrArg _root_.Prod.fst hp₁
    have hx_zero : x = 0 := (congrArg _root_.Prod.fst hp₂).symm
    rw [hx_zero] at hx0
    exact one_ne_zero (congrFun hx0 (fun _ ↦ 1))

/-- Equivalence relation on $X \times \mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$ generated by
`CategoryTheory.BalancedCoendStep`. -/
@[instance_reducible]
def balancedCoendSetoid (d : ℕ) (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    (V : FGModuleCat.{u} 𝔽) : Setoid (X × (V ⟶ fgModuleFin 𝔽 d)) :=
  Relation.EqvGen.setoid (BalancedCoendStep 𝔽 d X V)

/-- Definitional unfolding of `balancedCoendSetoid`. -/
lemma balancedCoendSetoid_def (d : ℕ) (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    (V : FGModuleCat.{u} 𝔽) :
    balancedCoendSetoid 𝔽 d X V = Relation.EqvGen.setoid (BalancedCoendStep 𝔽 d X V) := rfl

/-- The relation of `balancedCoendSetoid` is `Relation.EqvGen (BalancedCoendStep 𝔽 d X V)`. -/
@[grind =]
lemma balancedCoendSetoid_rel_iff (d : ℕ) (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    (V : FGModuleCat.{u} 𝔽) (p₁ p₂ : X × (V ⟶ fgModuleFin 𝔽 d)) :
    (balancedCoendSetoid 𝔽 d X V).r p₁ p₂ ↔
      Relation.EqvGen (BalancedCoendStep 𝔽 d X V) p₁ p₂ := Iff.rfl

/-- Elementary balanced-action relation `(op α • x, u) ~ (x, u ≫ α.asHom)` in
`balancedCoendSetoid`. -/
lemma balancedCoendSetoid_step {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    {V : FGModuleCat.{u} 𝔽} (x : X) (u : V ⟶ fgModuleFin 𝔽 d) (α : End (fgModuleFin 𝔽 d)) :
    (balancedCoendSetoid 𝔽 d X V).r (MulOpposite.op α • x, u) (x, u ≫ α.asHom) :=
  Relation.EqvGen.rel _ _ ⟨x, u, α, rfl, rfl⟩

/-- Algebraic balanced coend quotient $X \times_{\mathrm{End}(\mathbb{F}^d)}
\mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$. -/
def balancedCoendQuotient (d : ℕ) (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    (V : FGModuleCat.{u} 𝔽) : Type (max w u) :=
  Quotient (balancedCoendSetoid 𝔽 d X V)

/-- Definitional unfolding of `balancedCoendQuotient`. -/
lemma balancedCoendQuotient_def (d : ℕ) (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    (V : FGModuleCat.{u} 𝔽) :
    balancedCoendQuotient 𝔽 d X V = Quotient (balancedCoendSetoid 𝔽 d X V) := rfl

/-- Canonical quotient constructor $[x, u] \in X \times_{\mathrm{End}(\mathbb{F}^d)}
\mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$. -/
def balancedCoendMk {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    {V : FGModuleCat.{u} 𝔽} (x : X) (u : V ⟶ fgModuleFin 𝔽 d) :
    balancedCoendQuotient 𝔽 d X V :=
  Quotient.mk (balancedCoendSetoid 𝔽 d X V) (x, u)

/-- Definitional unfolding of `balancedCoendMk`. -/
lemma balancedCoendMk_def {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    {V : FGModuleCat.{u} 𝔽} (x : X) (u : V ⟶ fgModuleFin 𝔽 d) :
    balancedCoendMk 𝔽 x u = Quotient.mk (balancedCoendSetoid 𝔽 d X V) (x, u) := rfl

/-- Balancing identity `[op α • x, u] = [x, u ≫ α.asHom]` in `balancedCoendQuotient`. -/
lemma balancedCoendMk_smul_eq {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    {V : FGModuleCat.{u} 𝔽} (x : X) (u : V ⟶ fgModuleFin 𝔽 d) (α : End (fgModuleFin 𝔽 d)) :
    balancedCoendMk 𝔽 (MulOpposite.op α • x) u = balancedCoendMk 𝔽 x (u ≫ α.asHom) :=
  Quotient.sound (balancedCoendSetoid_step 𝔽 x u α)

/-- Equality of classes in `balancedCoendQuotient` is equivalence under `balancedCoendSetoid`. -/
lemma balancedCoendMk_eq_iff {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    {V : FGModuleCat.{u} 𝔽} (x₁ x₂ : X) (u₁ u₂ : V ⟶ fgModuleFin 𝔽 d) :
    balancedCoendMk 𝔽 x₁ u₁ = balancedCoendMk 𝔽 x₂ u₂ ↔
      (balancedCoendSetoid 𝔽 d X V).r (x₁, u₁) (x₂, u₂) :=
  Quotient.eq (r := balancedCoendSetoid 𝔽 d X V)

/-- Precomposition with `f : V' ⟶ V` respects `balancedCoendSetoid`. -/
lemma balancedCoendMap_rel {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    {V' V : FGModuleCat.{u} 𝔽} (f : V' ⟶ V) (p₁ p₂ : X × (V ⟶ fgModuleFin 𝔽 d))
    (h : (balancedCoendSetoid 𝔽 d X V).r p₁ p₂) :
    balancedCoendMk 𝔽 p₁.1 (f ≫ p₁.2) = balancedCoendMk 𝔽 p₂.1 (f ≫ p₂.2) := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with ⟨x, u, α, rfl, rfl⟩
    exact (balancedCoendMk_smul_eq 𝔽 x (f ≫ u) α).trans
      (congrArg (balancedCoendMk 𝔽 x) (Category.assoc f u α.asHom))
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Contravariant functorial action $[x, u] \mapsto [x, f \gg u]$ on `balancedCoendQuotient` along
$f : V' \to V$. -/
def balancedCoendMap {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    {V' V : FGModuleCat.{u} 𝔽} (f : V' ⟶ V) :
    balancedCoendQuotient 𝔽 d X V → balancedCoendQuotient 𝔽 d X V' :=
  Quotient.lift (s := balancedCoendSetoid 𝔽 d X V)
    (fun p : X × (V ⟶ fgModuleFin 𝔽 d) ↦ balancedCoendMk 𝔽 p.1 (f ≫ p.2))
    (balancedCoendMap_rel 𝔽 f)

/-- Definitional unfolding of `balancedCoendMap`. -/
lemma balancedCoendMap_def {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    {V' V : FGModuleCat.{u} 𝔽} (f : V' ⟶ V) :
    balancedCoendMap 𝔽 (X := X) f =
      Quotient.lift (s := balancedCoendSetoid 𝔽 d X V)
        (fun p : X × (V ⟶ fgModuleFin 𝔽 d) ↦ balancedCoendMk 𝔽 p.1 (f ≫ p.2))
        (balancedCoendMap_rel 𝔽 f) := rfl

/-- Evaluating `balancedCoendMap 𝔽 f` on a representative `[x, u]` yields `[x, f ≫ u]`. -/
@[simp, grind =]
lemma balancedCoendMap_mk {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    {V' V : FGModuleCat.{u} 𝔽} (f : V' ⟶ V) (x : X) (u : V ⟶ fgModuleFin 𝔽 d) :
    balancedCoendMap 𝔽 f (balancedCoendMk 𝔽 x u) = balancedCoendMk 𝔽 x (f ≫ u) := rfl

/-- `balancedCoendMap` sends the identity morphism `𝟙 V` to the identity map. -/
@[simp, grind =]
lemma balancedCoendMap_id {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    {V : FGModuleCat.{u} 𝔽} (q : balancedCoendQuotient 𝔽 d X V) :
    balancedCoendMap 𝔽 (𝟙 V) q = q :=
  Quotient.inductionOn q fun p ↦ congrArg (balancedCoendMk 𝔽 p.1) (Category.id_comp p.2)

/-- Contravariant functoriality of `balancedCoendMap` on compositions `g ≫ f`. -/
@[simp, grind =]
lemma balancedCoendMap_comp {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    {V'' V' V : FGModuleCat.{u} 𝔽} (g : V'' ⟶ V') (f : V' ⟶ V)
    (q : balancedCoendQuotient 𝔽 d X V) :
    balancedCoendMap 𝔽 (g ≫ f) q = balancedCoendMap 𝔽 g (balancedCoendMap 𝔽 f q) :=
  Quotient.inductionOn q fun p ↦ congrArg (balancedCoendMk 𝔽 p.1) (Category.assoc g f p.2).symm

/-- Action evaluation at `fgModuleFin 𝔽 d` respects `balancedCoendSetoid`. -/
lemma balancedCoendEval_rel (d : ℕ) (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    (p₁ p₂ : X × (fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d))
    (h : (balancedCoendSetoid 𝔽 d X (fgModuleFin 𝔽 d)).r p₁ p₂) :
    (MulOpposite.op (End.of p₁.2) : (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) • p₁.1 =
      (MulOpposite.op (End.of p₂.2) : (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) • p₂.1 := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with ⟨x, μ, α, rfl, rfl⟩
    exact (mul_smul (MulOpposite.op (End.of μ) : (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
      (MulOpposite.op α) x).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Action evaluation $[x, \mu] \mapsto \mathrm{op}\,(\mathrm{End.of}\,\mu) \bullet x$ at
$V = \mathbb{F}^d$. -/
def balancedCoendEval (d : ℕ) (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X] :
    balancedCoendQuotient 𝔽 d X (fgModuleFin 𝔽 d) → X :=
  Quotient.lift (s := balancedCoendSetoid 𝔽 d X (fgModuleFin 𝔽 d))
    (fun p : X × (fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d) ↦
      (MulOpposite.op (End.of p.2) : (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) • p.1)
    (balancedCoendEval_rel 𝔽 d X)

/-- Definitional unfolding of `balancedCoendEval`. -/
lemma balancedCoendEval_def (d : ℕ) (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X] :
    balancedCoendEval 𝔽 d X =
      Quotient.lift (s := balancedCoendSetoid 𝔽 d X (fgModuleFin 𝔽 d))
        (fun p : X × (fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d) ↦
          (MulOpposite.op (End.of p.2) : (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) • p.1)
        (balancedCoendEval_rel 𝔽 d X) := rfl

/-- Evaluating `balancedCoendEval 𝔽 d X` on `[x, μ]` applies `MulOpposite.op (End.of μ) • x`. -/
@[simp, grind =]
lemma balancedCoendEval_mk {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    (x : X) (μ : fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d) :
    balancedCoendEval 𝔽 d X (balancedCoendMk 𝔽 x μ) =
      (MulOpposite.op (End.of μ) : (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) • x := rfl

/-- Evaluating `balancedCoendEval 𝔽 d X` on `[x, 𝟙 (fgModuleFin 𝔽 d)]` recovers `x`. -/
lemma balancedCoendEval_mk_id {d : ℕ} {X : Type w} [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X]
    (x : X) :
    balancedCoendEval 𝔽 d X (balancedCoendMk 𝔽 x (𝟙 (fgModuleFin 𝔽 d))) = x :=
  one_smul (End (fgModuleFin 𝔽 d))ᵐᵒᵖ x

/-- Surjectivity of `balancedCoendEval 𝔽 d X`, witnessed by $x \mapsto [x, \mathrm{id}]$. -/
theorem surjective_balancedCoendEval (d : ℕ) (X : Type w)
    [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X] :
    Function.Surjective (balancedCoendEval 𝔽 d X) :=
  fun x ↦ ⟨balancedCoendMk 𝔽 x (𝟙 (fgModuleFin 𝔽 d)), balancedCoendEval_mk_id 𝔽 x⟩

/-- `[Nontrivial]` transfers from $X$ to `balancedCoendQuotient 𝔽 d X (fgModuleFin 𝔽 d)`. -/
scoped instance instNontrivialBalancedCoendQuotientFgModuleFin (d : ℕ) (X : Type w)
    [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X] [Nontrivial X] :
    Nontrivial (balancedCoendQuotient 𝔽 d X (fgModuleFin 𝔽 d)) :=
  (surjective_balancedCoendEval 𝔽 d X).nontrivial

end BalancedCoendQuotient

section BalancedCoendEndomorphismCriterion

universe w u

variable (𝔽 : Type u) [Field 𝔽]

private lemma exists_submodule_compl_of_le {M : Type*} [AddCommGroup M] [Module 𝔽 M]
    {p q : Submodule 𝔽 M} (hpq : p ≤ q) :
    ∃ r : Submodule 𝔽 M, r ≤ q ∧ p ⊔ r = q ∧ Disjoint p r := by
  obtain ⟨r', hr'⟩ := Submodule.exists_isCompl (p.comap q.subtype)
  refine ⟨r'.map q.subtype, Submodule.map_subtype_le q r', ?_, ?_⟩
  · refine le_antisymm (sup_le hpq (Submodule.map_subtype_le q r')) fun x hx ↦ ?_
    have hmem : (⟨x, hx⟩ : q) ∈ p.comap q.subtype ⊔ r' := by
      rw [hr'.sup_eq_top]
      exact Submodule.mem_top
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨a, ha, b, hb, hab⟩
    have hx_eq : (a : M) + (b : M) = x := congrArg Subtype.val hab
    rw [← hx_eq]
    exact Submodule.add_mem_sup ha (Submodule.mem_map_of_mem hb)
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hxp, hxr⟩
    rcases hxr with ⟨b, hb, rfl⟩
    have hb0 : b ∈ p.comap q.subtype ⊓ r' := ⟨hxp, hb⟩
    rw [hr'.inf_eq_bot, Submodule.mem_bot] at hb0
    simp [hb0]

private lemma disjoint_ker_sup_compl {M : Type*} [AddCommGroup M] [Module 𝔽 M]
    {K L R D : Submodule 𝔽 M} (hRL : R ≤ L) (hdisjR : Disjoint (K ⊓ L) R)
    (hD : IsCompl (K ⊔ L) D) : Disjoint K (R ⊔ D) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  rintro x ⟨hxK, hxRD⟩
  change x ∈ R ⊔ D at hxRD
  rw [Submodule.mem_sup] at hxRD
  rcases hxRD with ⟨r, hrR, d0, hdD, rfl⟩
  have hd_mem : d0 ∈ (K ⊔ L) ⊓ D := by
    refine ⟨?_, hdD⟩
    have hsub : (r + d0) - r ∈ K ⊔ L :=
      Submodule.sub_mem _ (Submodule.mem_sup_left hxK) (Submodule.mem_sup_right (hRL hrR))
    simpa using hsub
  rw [hD.inf_eq_bot, Submodule.mem_bot] at hd_mem
  subst hd_mem
  rw [add_zero] at hxK ⊢
  have hr_inf : r ∈ (K ⊓ L) ⊓ R := ⟨⟨hxK, hRL hrR⟩, hrR⟩
  rw [hdisjR.eq_bot, Submodule.mem_bot] at hr_inf
  exact hr_inf

private lemma exists_section_on_sup_compl {d : ℕ} {V : FGModuleCat.{u} 𝔽}
    (u : V ⟶ fgModuleFin 𝔽 d) (W : Submodule 𝔽 V.obj)
    (hdisj : Disjoint (LinearMap.ker u.hom.hom) W) :
    ∃ s : fgModuleFin 𝔽 d ⟶ V, ∀ w ∈ W, s.hom.hom (u.hom.hom w) = w := by
  have hker : LinearMap.ker (u.hom.hom.domRestrict W) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨w, hw⟩ hmem
    have hkw : w ∈ LinearMap.ker u.hom.hom ⊓ W := ⟨hmem, hw⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at hkw
    exact Subtype.ext hkw
  obtain ⟨s', hs'⟩ := LinearMap.exists_leftInverse_of_injective (u.hom.hom.domRestrict W) hker
  exact ⟨FGModuleCat.ofHom (W.subtype.comp s'), fun w hw ↦
    congrArg Subtype.val (LinearMap.congr_fun hs' ⟨w, hw⟩)⟩

private lemma section_decomp_of_sup_eq {d : ℕ} {V : FGModuleCat.{u} 𝔽}
    {u : V ⟶ fgModuleFin 𝔽 d} {s : fgModuleFin 𝔽 d ⟶ V} {R D : Submodule 𝔽 V.obj}
    {πD : V.obj →ₗ[𝔽] V.obj}
    (hs : ∀ w ∈ R ⊔ D, s.hom.hom (u.hom.hom w) = w)
    (hπD_mem : ∀ v : V.obj, πD v ∈ D)
    (hsub : ∀ v : V.obj, v - πD v ∈ LinearMap.ker u.hom.hom ⊔ R) (v : V.obj) :
    ∃ r ∈ R, s.hom.hom (u.hom.hom v) = r + πD v ∧ u.hom.hom (r + πD v) = u.hom.hom v := by
  have hm := hsub v
  rw [Submodule.mem_sup] at hm
  rcases hm with ⟨k, hk, r, hrR, hkr⟩
  have hv_eq : v = k + (r + πD v) := by
    calc v = (v - πD v) + πD v := (sub_add_cancel v _).symm
      _ = k + (r + πD v) := by rw [← hkr, add_assoc]
  have hu_eq : u.hom.hom v = u.hom.hom (r + πD v) := by
    conv_lhs => rw [hv_eq]
    rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  refine ⟨r, hrR, ?_, hu_eq.symm⟩
  rw [hu_eq]
  exact hs (r + πD v) (Submodule.add_mem_sup hrR (hπD_mem v))

/-- Kernel-complement linear sections and common-complement projection associated to a pair of
linear maps $u_1, u_2 : V \to \mathbb{F}^d$. -/
theorem exists_coend_kernel_complement_sections {d : ℕ} {V : FGModuleCat.{u} 𝔽}
    (u₁ u₂ : V ⟶ fgModuleFin 𝔽 d) :
    ∃ (s₁ s₂ : fgModuleFin 𝔽 d ⟶ V) (πD : V ⟶ V),
      u₁ ≫ s₁ ≫ u₁ = u₁ ∧
      u₁ ≫ s₁ ≫ u₂ = πD ≫ u₂ ∧
      u₂ ≫ s₂ ≫ u₂ = u₂ ∧
      u₂ ≫ s₂ ≫ πD ≫ u₂ = πD ≫ u₂ := by
  let K₁ : Submodule 𝔽 V.obj := LinearMap.ker u₁.hom.hom
  let K₂ : Submodule 𝔽 V.obj := LinearMap.ker u₂.hom.hom
  obtain ⟨B, hBK₁, hAB, hAB_disj⟩ := exists_submodule_compl_of_le 𝔽 (inf_le_left : K₁ ⊓ K₂ ≤ K₁)
  obtain ⟨C, hCK₂, hAC, hAC_disj⟩ := exists_submodule_compl_of_le 𝔽 (inf_le_right : K₁ ⊓ K₂ ≤ K₂)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (K₁ ⊔ K₂)
  let πD_lin : V.obj →ₗ[𝔽] V.obj := D.projection (K₁ ⊔ K₂) hD.symm
  let πD : V ⟶ V := FGModuleCat.ofHom πD_lin
  have hπD_sub_mem : ∀ v : V.obj, v - πD_lin v ∈ K₁ ⊔ K₂ := fun v ↦ by
    rw [← Submodule.projection_apply_eq_zero_iff hD.symm, map_sub,
      Submodule.projection_apply_of_mem_left hD.symm (Submodule.projection_apply_mem hD.symm v),
      sub_self]
  have hdisj₁ : Disjoint K₁ (C ⊔ D) := disjoint_ker_sup_compl 𝔽 hCK₂ hAC_disj hD
  have hdisj₂ : Disjoint K₂ (B ⊔ D) := by
    refine disjoint_ker_sup_compl 𝔽 hBK₁ ?_ ?_
    · rwa [inf_comm]
    · rwa [sup_comm]
  obtain ⟨s₁, hs₁⟩ := exists_section_on_sup_compl 𝔽 u₁ (C ⊔ D) hdisj₁
  obtain ⟨s₂, hs₂⟩ := exists_section_on_sup_compl 𝔽 u₂ (B ⊔ D) hdisj₂
  have hsup₁ : K₁ ⊔ K₂ = K₁ ⊔ C := by
    rw [← hAC, ← sup_assoc, sup_eq_left.mpr (inf_le_left : K₁ ⊓ K₂ ≤ K₁)]
  have hsup₂ : K₁ ⊔ K₂ = K₂ ⊔ B := by
    rw [sup_comm, ← hAB, ← sup_assoc, sup_eq_left.mpr (inf_le_right : K₁ ⊓ K₂ ≤ K₂)]
  have hs₁_decomp := section_decomp_of_sup_eq 𝔽 hs₁
    (Submodule.projection_apply_mem hD.symm) (fun v ↦ hsup₁ ▸ hπD_sub_mem v)
  have hs₂_decomp := section_decomp_of_sup_eq 𝔽 hs₂
    (Submodule.projection_apply_mem hD.symm) (fun v ↦ hsup₂ ▸ hπD_sub_mem v)
  refine ⟨s₁, s₂, πD, ?_, ?_, ?_, ?_⟩
  · ext v
    obtain ⟨c, _, hsv, huv⟩ := hs₁_decomp v
    change u₁.hom.hom (s₁.hom.hom (u₁.hom.hom v)) = u₁.hom.hom v
    rw [hsv, huv]
  · ext v
    obtain ⟨c, hcC, hsv, _⟩ := hs₁_decomp v
    change u₂.hom.hom (s₁.hom.hom (u₁.hom.hom v)) = u₂.hom.hom (πD_lin v)
    rw [hsv, map_add, LinearMap.mem_ker.mp (hCK₂ hcC), zero_add]
  · ext v
    obtain ⟨b, _, hsv, huv⟩ := hs₂_decomp v
    change u₂.hom.hom (s₂.hom.hom (u₂.hom.hom v)) = u₂.hom.hom v
    rw [hsv, huv]
  · ext v
    obtain ⟨b, hbB, hsv, _⟩ := hs₂_decomp v
    change u₂.hom.hom (πD_lin (s₂.hom.hom (u₂.hom.hom v))) = u₂.hom.hom (πD_lin v)
    rw [hsv, map_add,
      Submodule.projection_apply_of_mem_right hD.symm (Submodule.mem_sup_left (hBK₁ hbB)),
      Submodule.projection_apply_of_mem_left hD.symm (Submodule.projection_apply_mem hD.symm v),
      zero_add]

/-- Two balanced coend classes $[x_1, u]$ and $[x_2, w]$ coincide whenever endomorphisms
$\alpha_1, \alpha_2 \in \mathrm{End}(\mathbb{F}^d)$ satisfy $u \gg \alpha_1 = u$,
$u \gg \alpha_2 = w$, and
$\mathrm{op}\,\alpha_1 \bullet x_1 = \mathrm{op}\,\alpha_2 \bullet x_2$. -/
theorem balancedCoendMk_eq_of_smul_eq {d : ℕ} {X : Type w}
    [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X] {V : FGModuleCat.{u} 𝔽}
    {u w : V ⟶ fgModuleFin 𝔽 d} {α₁ α₂ : End (fgModuleFin 𝔽 d)}
    (hu₁ : u ≫ α₁.asHom = u) (hu₂ : u ≫ α₂.asHom = w)
    {x₁ x₂ : X}
    (h : MulOpposite.op α₁ • x₁ = MulOpposite.op α₂ • x₂) :
    balancedCoendMk 𝔽 x₁ u = balancedCoendMk 𝔽 x₂ w := by
  calc balancedCoendMk 𝔽 x₁ u
      = balancedCoendMk 𝔽 x₁ (u ≫ α₁.asHom) := by rw [hu₁]
    _ = balancedCoendMk 𝔽 (MulOpposite.op α₁ • x₁) u :=
        (balancedCoendMk_smul_eq 𝔽 x₁ u α₁).symm
    _ = balancedCoendMk 𝔽 (MulOpposite.op α₂ • x₂) u := by rw [h]
    _ = balancedCoendMk 𝔽 x₂ (u ≫ α₂.asHom) := balancedCoendMk_smul_eq 𝔽 x₂ u α₂
    _ = balancedCoendMk 𝔽 x₂ w := by rw [hu₂]

/-- Closed-form criterion for the balanced coend equivalence relation: for every pair of linear
maps $u_1, u_2 : V \to \mathbb{F}^d$, there exist four endomorphisms
$\alpha_1, \alpha_2, \gamma_2, \delta_2 \in \mathrm{End}(\mathbb{F}^d)$ depending only on
$u_1, u_2$ such that $(x_1, u_1) \sim (x_2, u_2)$ in $X \times_{\mathrm{End}(\mathbb{F}^d)}
\mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$ for any right $\mathrm{End}(\mathbb{F}^d)$-set $X$ and
$x_1, x_2 \in X$ if and only if $\mathrm{op}\,\alpha_1 \bullet x_1 = \mathrm{op}\,\alpha_2 \bullet
x_2$ and $\mathrm{op}\,\gamma_2 \bullet x_2 = \mathrm{op}\,\delta_2 \bullet x_2$. -/
theorem exists_endomorphisms_balancedCoendSetoid_iff (d : ℕ) {V : FGModuleCat.{u} 𝔽}
    (u₁ u₂ : V ⟶ fgModuleFin 𝔽 d) :
    ∃ α₁ α₂ γ₂ δ₂ : End (fgModuleFin 𝔽 d),
      ∀ (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X] (x₁ x₂ : X),
        (balancedCoendSetoid 𝔽 d X V).r (x₁, u₁) (x₂, u₂) ↔
          MulOpposite.op α₁ • x₁ = MulOpposite.op α₂ • x₂ ∧
            MulOpposite.op γ₂ • x₂ = MulOpposite.op δ₂ • x₂ := by
  obtain ⟨s₁, s₂, πD, hu₁, hu₁₂, hu₂, hu₂π⟩ := exists_coend_kernel_complement_sections 𝔽 u₁ u₂
  let α₁ : End (fgModuleFin 𝔽 d) := End.of (s₁ ≫ u₁)
  let α₂ : End (fgModuleFin 𝔽 d) := End.of (s₁ ≫ u₂)
  let γ₂ : End (fgModuleFin 𝔽 d) := End.of (s₂ ≫ u₂)
  let δ₂ : End (fgModuleFin 𝔽 d) := End.of (s₂ ≫ πD ≫ u₂)
  refine ⟨α₁, α₂, γ₂, δ₂, fun X _ x₁ x₂ ↦ ?_⟩
  rw [← balancedCoendMk_eq_iff]
  refine ⟨fun hmk ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have h₁ : MulOpposite.op α₁ • x₁ = MulOpposite.op α₂ • x₂ := by
      have hev := congrArg (fun q ↦ balancedCoendEval 𝔽 d X (balancedCoendMap 𝔽 s₁ q)) hmk
      simpa only [balancedCoendMap_mk, balancedCoendEval_mk] using hev
    have hproj : balancedCoendMk 𝔽 x₂ u₂ = balancedCoendMk 𝔽 x₂ (πD ≫ u₂) :=
      hmk.symm.trans (balancedCoendMk_eq_of_smul_eq 𝔽 hu₁ hu₁₂ h₁)
    have h₂ : MulOpposite.op γ₂ • x₂ = MulOpposite.op δ₂ • x₂ := by
      have hev := congrArg (fun q ↦ balancedCoendEval 𝔽 d X (balancedCoendMap 𝔽 s₂ q)) hproj
      simpa only [balancedCoendMap_mk, balancedCoendEval_mk, Category.assoc] using hev
    exact ⟨h₁, h₂⟩
  · have hproj₁ := balancedCoendMk_eq_of_smul_eq 𝔽 hu₁ hu₁₂ h₁
    have hproj₂ := balancedCoendMk_eq_of_smul_eq 𝔽 hu₂ hu₂π h₂
    exact hproj₁.trans hproj₂.symm

/-- For every pair of linear maps $u_1, u_2 : V \to \mathbb{F}^d$, there exist four endomorphisms
$\alpha_1, \alpha_2, \gamma_2, \delta_2 \in \mathrm{End}(\mathbb{F}^d)$ depending only on
$u_1, u_2$ such that $[x_1, u_1] = [x_2, u_2]$ in $X \times_{\mathrm{End}(\mathbb{F}^d)}
\mathrm{Hom}_{\mathbb{F}}(V, \mathbb{F}^d)$ for any right $\mathrm{End}(\mathbb{F}^d)$-set $X$ and
$x_1, x_2 \in X$ if and only if $\mathrm{op}\,\alpha_1 \bullet x_1 = \mathrm{op}\,\alpha_2 \bullet
x_2$ and $\mathrm{op}\,\gamma_2 \bullet x_2 = \mathrm{op}\,\delta_2 \bullet x_2$. -/
theorem exists_endomorphisms_balancedCoendMk_eq_iff (d : ℕ) {V : FGModuleCat.{u} 𝔽}
    (u₁ u₂ : V ⟶ fgModuleFin 𝔽 d) :
    ∃ α₁ α₂ γ₂ δ₂ : End (fgModuleFin 𝔽 d),
      ∀ (X : Type w) [MulAction (End (fgModuleFin 𝔽 d))ᵐᵒᵖ X] (x₁ x₂ : X),
        balancedCoendMk 𝔽 x₁ u₁ = balancedCoendMk 𝔽 x₂ u₂ ↔
          MulOpposite.op α₁ • x₁ = MulOpposite.op α₂ • x₂ ∧
            MulOpposite.op γ₂ • x₂ = MulOpposite.op δ₂ • x₂ := by
  obtain ⟨α₁, α₂, γ₂, δ₂, h⟩ := exists_endomorphisms_balancedCoendSetoid_iff.{w, u} 𝔽 d u₁ u₂
  exact ⟨α₁, α₂, γ₂, δ₂, fun X _ x₁ x₂ ↦ (balancedCoendMk_eq_iff 𝔽 x₁ x₂ u₁ u₂).trans (h X x₁ x₂)⟩

end BalancedCoendEndomorphismCriterion

end CategoryTheory
