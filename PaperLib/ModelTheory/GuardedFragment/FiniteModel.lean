module

public import PaperLib.ModelTheory.GuardedFragment.Defs
import Mathlib.Data.Fintype.Option

/-!
# The Finite Model Property for $\mathrm{LFD}$ and $\mathrm{GF}$

This module develops finite-model satisfaction predicates on canonical finite carriers `Fin n`
(`n ≥ 1`) for the Logic of Functional Dependence ($\mathrm{LFD}$) and the Guarded Fragment
($\mathrm{GF}$), proves the conditional transfer of the Finite Model Property from $\mathrm{LFD}$
to $\mathrm{GF}$ via the compositional translation $\tau_\rho$ and extracted structure
$G(\mathbb{M}^d)$, provides a constructive $(|V| + 1)$-bounded finite model synthesis for the
$\mathbb{E}$-free fragment of $\mathrm{LFD}$, and proves hypothesis-sharpness of guarding via an
unguarded strict partial order sentence without maximal elements.

## Main declarations

- `FirstOrder.Language.Structure.ofEquiv`, `FirstOrder.Language.DepModel.mapEquiv`,
  `FirstOrder.Language.LFDFormula.realize_mapEquiv`,
  `FirstOrder.Language.GFFormula.realize_ofEquiv`: transport of first-order structures, dependence
  models, and $\mathrm{LFD}$ / $\mathrm{GF}$ satisfaction across type equivalences $M \simeq N$.
- `FirstOrder.Language.LFDFormula.HasFiniteModel`,
  `FirstOrder.Language.LFDFormula.HasFiniteModel.isSatisfiable`,
  `FirstOrder.Language.GFFormula.HasFiniteModel`,
  `FirstOrder.Language.GFFormula.HasFiniteModel.isSatisfiable`: finite-model satisfaction predicates
  on canonical finite carriers `Fin n` (`[NeZero n]`) and their soundness for general
  satisfiability.
- `FirstOrder.Language.LFDFormula.HasFiniteModelProperty`,
  `FirstOrder.Language.LFDFormula.HasFiniteModelProperty.exists_finite_distinguished_model`,
  `FirstOrder.Language.GFFormula.exists_finite_model_of_lfd_fmp`,
  `FirstOrder.Language.GFFormula.hasFiniteModel_of_realize_of_lfd_fmp`: the Finite Model Property
  predicate for $\mathrm{LFD}$ and the transfer of the Finite Model Property to $\mathrm{GF}$ via
  $\tau_\rho$ and $G(\mathbb{M}^d)$.
- `FirstOrder.Language.DepModel.qfCollapseModel`,
  `FirstOrder.Language.LFDFormula.realize_qfCollapseModel_iff`,
  `FirstOrder.Language.LFDFormula.exists_bounded_finite_model_of_isQuantifierFree`,
  `FirstOrder.Language.LFDFormula.exists_finite_model_of_isQuantifierFree`: constructive,
  axiom-free proof of the unconditional Finite Model Property for the $\mathbb{E}$-free fragment of
  $\mathrm{LFD}$ with explicit carrier bound $|M_{\mathrm{fin}}| \le |V| + 1$.
- `FirstOrder.Language.IsStrictOrderWithoutMax`,
  `FirstOrder.Language.strictOrderWithoutMaxSentence`,
  `FirstOrder.Language.realize_strictOrderWithoutMaxSentence_iff`,
  `FirstOrder.Language.not_isStrictOrderWithoutMax_of_finite`,
  `FirstOrder.Language.exists_unguarded_fo_infinite_models_only`: hypothesis-sharpness of guarding
  for the Finite Model Property via the unguarded first-order sentence axiomatizing a strict partial
  order without maximal elements.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w w' z z'

/-! ### Transport of Structures and Dependence Models Across Type Equivalences -/

section EquivTransport

variable {L : Language.{u, v}} {V : Type w} {Var : Type w'} {M : Type z} {N : Type z'}

variable (L) in
/-- The first-order $L$-structure on $N$ induced by an $L$-structure on $M$ across a type
equivalence $e : M \simeq N$. -/
@[instance_reducible]
def Structure.ofEquiv [L.Structure M] (e : M ≃ N) : L.Structure N where
  funMap f d := e (Structure.funMap f (e.symm ∘ d))
  RelMap R d := Structure.RelMap R (e.symm ∘ d)

theorem Structure.ofEquiv_funMap [L.Structure M] (e : M ≃ N) {n : ℕ} (f : L.Functions n)
    (d : Fin n → N) :
    @Structure.funMap L N (Structure.ofEquiv L e) n f d =
      e (Structure.funMap f (e.symm ∘ d)) := rfl

theorem Structure.ofEquiv_relMap [L.Structure M] (e : M ≃ N) {n : ℕ} (R : L.Relations n)
    (d : Fin n → N) :
    @Structure.RelMap L N (Structure.ofEquiv L e) n R d ↔
      Structure.RelMap R (e.symm ∘ d) := Iff.rfl

/-- Satisfaction of an atomic $\mathrm{GF}$ guard is preserved under `Structure.ofEquiv`. -/
@[simp, grind =]
theorem GFGuard.realize_ofEquiv [L.Structure M] (e : M ≃ N) (g : Var → M) (G : GFGuard L Var) :
    @GFGuard.Realize L Var N (Structure.ofEquiv L e) (e ∘ g) G ↔ G.Realize g := by
  let _ : L.Structure N := Structure.ofEquiv L e
  rw [GFGuard.realize_def, GFGuard.realize_def, Structure.ofEquiv_relMap]
  have hcomp : e.symm ∘ (e ∘ g) ∘ G.ts = g ∘ G.ts := funext fun i ↦ e.symm_apply_apply (g (G.ts i))
  rw [hcomp]

/-- Standard first-order satisfaction of a $\mathrm{GF}$ formula is invariant under transporting the
structure across a type equivalence $e : M \simeq N$. -/
@[simp, grind =]
theorem GFFormula.realize_ofEquiv [L.Structure M] (e : M ≃ N) (g : Var → M) (φ : GFFormula L Var) :
    @GFFormula.Realize L Var N (Structure.ofEquiv L e) (e ∘ g) φ ↔ φ.Realize g := by
  let _ : L.Structure N := Structure.ofEquiv L e
  induction φ generalizing g with
  | top => rfl
  | rel R ts =>
    rw [GFFormula.realize_rel, GFFormula.realize_rel, Structure.ofEquiv_relMap]
    have hcomp : e.symm ∘ (e ∘ g) ∘ ts = g ∘ ts := funext fun i ↦ e.symm_apply_apply (g (ts i))
    rw [hcomp]
  | not φ ih => exact not_congr (ih g)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ g) (ihψ g)
  | existsGuarded Y G φ ih =>
    simp only [GFFormula.realize_existsGuarded]
    constructor
    · rintro ⟨g', hg', hG, hφ⟩
      have hEq : e ∘ (e.symm ∘ g') = g' := funext fun z ↦ e.apply_symm_apply (g' z)
      exact ⟨e.symm ∘ g', fun z hz ↦ by simp [hg' z hz],
        (G.realize_ofEquiv e (e.symm ∘ g')).mp (hEq.symm ▸ hG),
        (ih (e.symm ∘ g')).mp (hEq.symm ▸ hφ)⟩
    · rintro ⟨g', hg', hG, hφ⟩
      exact ⟨e ∘ g', fun z hz ↦ by simp [hg' z hz],
        (G.realize_ofEquiv e g').mpr hG, (ih g').mpr hφ⟩

/-- Transport of a dependence model $\mathbb{M} = (M, A)$ across a type equivalence $e : M \simeq N$
to a dependence model on $N$ equipped with `Structure.ofEquiv L e`. -/
def DepModel.mapEquiv [L.Structure M] (𝕄 : DepModel L V M) (e : M ≃ N) :
    @DepModel L V N (Structure.ofEquiv L e) :=
  @DepSpace.mk L V N (Structure.ofEquiv L e)
    ((fun s : V → M ↦ e ∘ s) '' 𝕄.admissible) (𝕄.admissible_nonempty.image (fun s ↦ e ∘ s))

@[simp, grind =]
theorem DepModel.admissible_mapEquiv [L.Structure M] (𝕄 : DepModel L V M) (e : M ≃ N) :
    @DepSpace.admissible L V N (Structure.ofEquiv L e) (𝕄.mapEquiv e) =
      (fun s : V → M ↦ e ∘ s) '' 𝕄.admissible := rfl

theorem DepModel.mem_admissible_mapEquiv [L.Structure M] (𝕄 : DepModel L V M) (e : M ≃ N)
    {t : V → N} :
    t ∈ @DepSpace.admissible L V N (Structure.ofEquiv L e) (𝕄.mapEquiv e) ↔
      e.symm ∘ t ∈ 𝕄.admissible := by
  refine ⟨?_, fun ht ↦ ⟨e.symm ∘ t, ht, funext fun v ↦ e.apply_symm_apply (t v)⟩⟩
  rintro ⟨s, hs, rfl⟩
  have hEq : e.symm ∘ (e ∘ s) = s := funext fun v ↦ e.symm_apply_apply (s v)
  rwa [hEq]

theorem DepModel.comp_mem_admissible_mapEquiv [L.Structure M] (𝕄 : DepModel L V M) (e : M ≃ N)
    {s : V → M} :
    e ∘ s ∈ @DepSpace.admissible L V N (Structure.ofEquiv L e) (𝕄.mapEquiv e) ↔
      s ∈ 𝕄.admissible := by
  rw [DepModel.mem_admissible_mapEquiv]
  have hEq : e.symm ∘ (e ∘ s) = s := funext fun v ↦ e.symm_apply_apply (s v)
  rw [hEq]

/-- Transport across an equivalence $e : M \simeq N$ preserves distinguishedness of dependence
models. -/
@[simp, grind =]
theorem DepModel.isDistinguished_mapEquiv [L.Structure M] (𝕄 : DepModel L V M) (e : M ≃ N) :
    @DepModel.IsDistinguished L V N (Structure.ofEquiv L e) (𝕄.mapEquiv e) ↔
      𝕄.IsDistinguished := by
  refine ⟨fun hDist s hs s' hs' u v huv ↦
    hDist (e ∘ s) ((𝕄.comp_mem_admissible_mapEquiv e).mpr hs)
      (e ∘ s') ((𝕄.comp_mem_admissible_mapEquiv e).mpr hs') u v (congrArg e huv), ?_⟩
  rintro hDist _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ u v huv
  exact hDist s hs s' hs' u v (e.injective huv)

/-- Satisfaction of an $\mathrm{LFD}$ formula is invariant under transporting a dependence model
across a type equivalence $e : M \simeq N$. -/
@[simp, grind =]
theorem LFDFormula.realize_mapEquiv [L.Structure M] (𝕄 : DepModel L V M) (e : M ≃ N)
    (s : V → M) (ψ : LFDFormula L V) :
    @LFDFormula.Realize L V N (Structure.ofEquiv L e) (𝕄.mapEquiv e) (e ∘ s) ψ ↔
      ψ.Realize 𝕄 s := by
  let _ : L.Structure N := Structure.ofEquiv L e
  induction ψ generalizing s with
  | top => rfl
  | rel R ts =>
    rw [LFDFormula.realize_rel, LFDFormula.realize_rel, Structure.ofEquiv_relMap]
    have hcomp : e.symm ∘ (e ∘ s) ∘ ts = s ∘ ts := funext fun i ↦ e.symm_apply_apply (s (ts i))
    rw [hcomp]
  | dep X y =>
    simp only [LFDFormula.realize_dep]
    constructor
    · intro h s' hs' hAgree
      exact e.injective (h (e ∘ s') ⟨s', hs', rfl⟩ fun v hv ↦ congrArg e (hAgree v hv))
    · rintro h _ ⟨s', hs', rfl⟩ hAgree
      exact congrArg e (h s' hs' fun v hv ↦ e.injective (hAgree v hv))
  | not φ ih => exact not_congr (ih s)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ s) (ihψ s)
  | existsDep X φ ih =>
    simp only [LFDFormula.realize_existsDep]
    constructor
    · rintro ⟨_, ⟨s', hs', rfl⟩, hAgree, hReal⟩
      exact ⟨s', hs', fun v hv ↦ e.injective (hAgree v hv), (ih s').mp hReal⟩
    · rintro ⟨s', hs', hAgree, hReal⟩
      exact ⟨e ∘ s', ⟨s', hs', rfl⟩, fun v hv ↦ congrArg e (hAgree v hv), (ih s').mpr hReal⟩

end EquivTransport

/-! ### Finite-Model Satisfaction Predicates (`LFDFormula.HasFiniteModel`,
`GFFormula.HasFiniteModel`) -/

/-- An $\mathrm{LFD}$ formula $\psi$ over $L$ and $V$ has a finite model if it is satisfied at an
admissible assignment in a dependence model over `Fin n` for some positive natural number $n$. -/
def LFDFormula.HasFiniteModel {L : Language.{u, v}} {V : Type w} (ψ : LFDFormula L V) : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (inst : L.Structure (Fin n))
    (𝕄 : @DepModel L V (Fin n) inst) (s : V → Fin n),
    s ∈ 𝕄.admissible ∧ @LFDFormula.Realize L V (Fin n) inst 𝕄 s ψ

theorem LFDFormula.hasFiniteModel_def {L : Language.{u, v}} {V : Type w} (ψ : LFDFormula L V) :
    ψ.HasFiniteModel ↔
      ∃ (n : ℕ) (_ : NeZero n) (inst : L.Structure (Fin n))
        (𝕄 : @DepModel L V (Fin n) inst) (s : V → Fin n),
        s ∈ 𝕄.admissible ∧ @LFDFormula.Realize L V (Fin n) inst 𝕄 s ψ := Iff.rfl

@[simp, grind =]
theorem LFDFormula.hasFiniteModel_iff {L : Language.{u, v}} {V : Type w} (ψ : LFDFormula L V) :
    ψ.HasFiniteModel ↔
      ∃ (n : ℕ) (_ : NeZero n) (inst : L.Structure (Fin n))
        (𝕄 : @DepModel L V (Fin n) inst) (s : V → Fin n),
        s ∈ 𝕄.admissible ∧ @LFDFormula.Realize L V (Fin n) inst 𝕄 s ψ := Iff.rfl

/-- Every $\mathrm{LFD}$ formula with a finite model is satisfiable. -/
theorem LFDFormula.HasFiniteModel.isSatisfiable {L : Language.{u, v}} {V : Type w}
    {ψ : LFDFormula L V} (h : ψ.HasFiniteModel) : ψ.IsSatisfiable := by
  rcases h with ⟨n, _, inst, 𝕄, s, hs, hReal⟩
  let _ : L.Structure (Fin n) := inst
  let e : Fin n ≃ ULift.{w} (Fin n) := Equiv.ulift.symm
  exact ⟨ULift.{w} (Fin n), Structure.ofEquiv L e, 𝕄.mapEquiv e, e ∘ s,
    (𝕄.comp_mem_admissible_mapEquiv e).mpr hs, (ψ.realize_mapEquiv 𝕄 e s).mpr hReal⟩

/-- Any dependence model over a `Fintype` carrier $M$ satisfying an $\mathrm{LFD}$ formula
$\psi$ transports across `Fintype.equivFin M` to a finite model on `Fin (Fintype.card M)`. -/
theorem LFDFormula.exists_card_finite_model_of_fintype {L : Language.{u, v}} {V : Type w}
    {M : Type z} [L.Structure M] [Fintype M]
    (𝕄 : DepModel L V M) {s : V → M} (hs : s ∈ 𝕄.admissible)
    {ψ : LFDFormula L V} (hReal : ψ.Realize 𝕄 s) :
    ∃ (inst : L.Structure (Fin (Fintype.card M)))
      (𝕄' : @DepModel L V (Fin (Fintype.card M)) inst) (s' : V → Fin (Fintype.card M)),
      s' ∈ 𝕄'.admissible ∧
        @LFDFormula.Realize L V (Fin (Fintype.card M)) inst 𝕄' s' ψ := by
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  exact ⟨Structure.ofEquiv L e, 𝕄.mapEquiv e, e ∘ s,
    (𝕄.comp_mem_admissible_mapEquiv e).mpr hs, (ψ.realize_mapEquiv 𝕄 e s).mpr hReal⟩

/-- Any dependence model over a nonempty finite carrier $M$ satisfying an $\mathrm{LFD}$ formula
$\psi$ witnesses `ψ.HasFiniteModel`. -/
theorem LFDFormula.hasFiniteModel_of_finite {L : Language.{u, v}} {V : Type w}
    {M : Type z} [L.Structure M] [Finite M] [Nonempty M]
    (𝕄 : DepModel L V M) {s : V → M} (hs : s ∈ 𝕄.admissible)
    {ψ : LFDFormula L V} (hReal : ψ.Realize 𝕄 s) :
    ψ.HasFiniteModel := by
  cases nonempty_fintype M
  obtain ⟨inst, 𝕄', s', hs', hReal'⟩ := LFDFormula.exists_card_finite_model_of_fintype 𝕄 hs hReal
  exact ⟨Fintype.card M, ⟨Fintype.card_ne_zero⟩, inst, 𝕄', s', hs', hReal'⟩

/-- A $\mathrm{GF}$ formula $\varphi$ over $L$ and `Var` has a finite model if it is satisfied in a
standard first-order $L$-structure over `Fin n` for some positive natural number $n$. -/
def GFFormula.HasFiniteModel {L : Language.{u, v}} {Var : Type w'} (φ : GFFormula L Var) : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (inst : L.Structure (Fin n)) (g : Var → Fin n),
    @GFFormula.Realize L Var (Fin n) inst g φ

theorem GFFormula.hasFiniteModel_def {L : Language.{u, v}} {Var : Type w'}
    (φ : GFFormula L Var) :
    φ.HasFiniteModel ↔
      ∃ (n : ℕ) (_ : NeZero n) (inst : L.Structure (Fin n)) (g : Var → Fin n),
        @GFFormula.Realize L Var (Fin n) inst g φ := Iff.rfl

@[simp, grind =]
theorem GFFormula.hasFiniteModel_iff {L : Language.{u, v}} {Var : Type w'}
    (φ : GFFormula L Var) :
    φ.HasFiniteModel ↔
      ∃ (n : ℕ) (_ : NeZero n) (inst : L.Structure (Fin n)) (g : Var → Fin n),
        @GFFormula.Realize L Var (Fin n) inst g φ := Iff.rfl

/-- Every $\mathrm{GF}$ formula with a finite model is satisfiable on standard models. -/
theorem GFFormula.HasFiniteModel.isSatisfiable {L : Language.{u, v}} {Var : Type w'}
    {φ : GFFormula L Var} (h : φ.HasFiniteModel) : φ.IsSatisfiable := by
  rcases h with ⟨n, _, inst, g, hReal⟩
  let _ : L.Structure (Fin n) := inst
  let e : Fin n ≃ ULift.{w'} (Fin n) := Equiv.ulift.symm
  exact ⟨ULift.{w'} (Fin n), Structure.ofEquiv L e, ⟨e 0⟩, e ∘ g,
    (φ.realize_ofEquiv e g).mpr hReal⟩

/-- Any standard first-order $L$-structure on a `Fintype` carrier $M$ satisfying a
$\mathrm{GF}$ formula $\varphi$ transports across `Fintype.equivFin M` to a finite model on
`Fin (Fintype.card M)`. -/
theorem GFFormula.exists_card_finite_model_of_fintype {L : Language.{u, v}} {Var : Type w'}
    {M : Type z} [L.Structure M] [Fintype M]
    {g : Var → M} {φ : GFFormula L Var} (hReal : φ.Realize g) :
    ∃ (inst : L.Structure (Fin (Fintype.card M))) (g' : Var → Fin (Fintype.card M)),
      @GFFormula.Realize L Var (Fin (Fintype.card M)) inst g' φ := by
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  exact ⟨Structure.ofEquiv L e, e ∘ g, (φ.realize_ofEquiv e g).mpr hReal⟩

/-- Any standard first-order $L$-structure on a nonempty finite carrier $M$ satisfying a
$\mathrm{GF}$ formula $\varphi$ witnesses `φ.HasFiniteModel`. -/
theorem GFFormula.hasFiniteModel_of_finite {L : Language.{u, v}} {Var : Type w'}
    {M : Type z} [L.Structure M] [Finite M] [Nonempty M]
    {g : Var → M} {φ : GFFormula L Var} (hReal : φ.Realize g) :
    φ.HasFiniteModel := by
  cases nonempty_fintype M
  obtain ⟨inst, g', hReal'⟩ := GFFormula.exists_card_finite_model_of_fintype hReal
  exact ⟨Fintype.card M, ⟨Fintype.card_ne_zero⟩, inst, g', hReal'⟩

/-! ### Finite-Model Property Transfer from $\mathrm{LFD}$ to $\mathrm{GF}$ -/

/-- A language $L$ and variable type $V$ satisfy the **Finite Model Property for $\mathrm{LFD}$**
if every satisfiable $\mathrm{LFD}$ formula over $L$ and $V$ admits a finite dependence model. -/
def LFDFormula.HasFiniteModelProperty (L : Language.{u, v}) (V : Type w) : Prop :=
  ∀ ψ : LFDFormula L V, ψ.IsSatisfiable → ψ.HasFiniteModel

theorem LFDFormula.hasFiniteModelProperty_def (L : Language.{u, v}) (V : Type w) :
    LFDFormula.HasFiniteModelProperty L V ↔
      ∀ ψ : LFDFormula L V, ψ.IsSatisfiable → ψ.HasFiniteModel := Iff.rfl

@[simp, grind =]
theorem LFDFormula.hasFiniteModelProperty_iff (L : Language.{u, v}) (V : Type w) :
    LFDFormula.HasFiniteModelProperty L V ↔
      ∀ ψ : LFDFormula L V, ψ.IsSatisfiable → ψ.HasFiniteModel := Iff.rfl

/-- Under `LFDFormula.HasFiniteModelProperty L V` on a nonempty finite variable type $V$, every
satisfiable $\mathrm{LFD}$ formula over $(L, V)$ is satisfiable in a finite *distinguished*
dependence model over `Fin n` for some positive $n \in \mathbb{N}$. -/
theorem LFDFormula.HasFiniteModelProperty.exists_finite_distinguished_model
    {L : Language.{u, v}} {V : Type w} [Finite V] [Nonempty V]
    (hFMP : LFDFormula.HasFiniteModelProperty L V)
    (ψ : LFDFormula L V) (hSat : ψ.IsSatisfiable) :
    ∃ (n : ℕ) (_ : NeZero n) (inst : L.Structure (Fin n))
      (𝕄 : @DepModel L V (Fin n) inst) (s : V → Fin n),
      @DepModel.IsDistinguished L V (Fin n) inst 𝕄 ∧
        s ∈ 𝕄.admissible ∧ @LFDFormula.Realize L V (Fin n) inst 𝕄 s ψ := by
  classical
  cases nonempty_fintype V
  obtain ⟨m, _, inst, 𝕄, s, hs, hReal⟩ := hFMP ψ hSat
  let _ : L.Structure (Fin m) := inst
  let _ : L.Structure (Fin m × V) := DepModel.liftDistinguishedStructure L V (Fin m)
  let e : Fin m × V ≃ Fin (Fintype.card (Fin m × V)) := Fintype.equivFin (Fin m × V)
  refine ⟨Fintype.card (Fin m × V), ⟨Fintype.card_ne_zero⟩, Structure.ofEquiv L e,
    𝕄.toDistinguished.mapEquiv e, e ∘ DepModel.tagAssignment s,
    (𝕄.toDistinguished.isDistinguished_mapEquiv e).mpr 𝕄.isDistinguished_toDistinguished,
    (𝕄.toDistinguished.comp_mem_admissible_mapEquiv e).mpr (Set.mem_image_of_mem _ hs), ?_⟩
  rw [ψ.realize_mapEquiv 𝕄.toDistinguished e (DepModel.tagAssignment s),
    𝕄.realize_toDistinguished_iff s ψ]
  exact hReal

/-- **Transfer of the Finite Model Property from $\mathrm{LFD}$ to $\mathrm{GF}$** (van Benthem,
ten Cate, and Koudijs 2022, Section 5.1): if $\mathrm{LFD}$ has the finite model property over
`ULift.{w} (Fin (max φ.maxGuardCard φ.freeVars.card + 1))`, then every satisfiable well-guarded
$\mathrm{GF}$ formula $\varphi$ has a finite standard model. -/
theorem GFFormula.exists_finite_model_of_lfd_fmp
    {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    {φ : GFFormula L Var} (hWG : φ.WellGuarded)
    (hFMP : LFDFormula.HasFiniteModelProperty L
      (ULift.{w} (Fin (max φ.maxGuardCard φ.freeVars.card + 1))))
    (hSat : φ.IsSatisfiable) :
    φ.HasFiniteModel := by
  let k : ℕ := max φ.maxGuardCard φ.freeVars.card + 1
  have _ : NeZero k := ⟨Nat.succ_ne_zero _⟩
  let V : Type w := ULift.{w} (Fin k)
  have hCardV : Fintype.card V = k := by simp [V]
  have hFreeCard : φ.freeVars.card ≤ Fintype.card V := by rw [hCardV]; dsimp [k]; omega
  have hGuardCard : φ.maxGuardCard ≤ Fintype.card V := by rw [hCardV]; dsimp [k]; omega
  obtain ⟨ρ, hSatLFD⟩ :=
    (GFFormula.isSatisfiable_iff_exists_toLFD_isSatisfiable (V := V) hWG hFreeCard hGuardCard).mp
      hSat
  obtain ⟨n, _, inst, 𝕄, s, hs, hRealLFD⟩ := hFMP (φ.toLFD ρ) hSatLFD
  let _ : L.Structure (Fin n) := inst
  let _ : L.Structure (Fin n × V) := DepModel.liftDistinguishedStructure L V (Fin n)
  have hReal_d : (φ.toLFD ρ).Realize 𝕄.toDistinguished (DepModel.tagAssignment s) :=
    (𝕄.realize_toDistinguished_iff s (φ.toLFD ρ)).mpr hRealLFD
  have hReal_G :
      @GFFormula.Realize L Var (Fin n × V) 𝕄.toDistinguished.toStructure
        (DepModel.tagAssignment s ∘ ρ) φ :=
    (𝕄.toDistinguished.realize_toLFD_iff_toStructure_realize
      𝕄.isDistinguished_toDistinguished (Set.mem_image_of_mem _ hs) hWG ρ).mp hReal_d
  exact @GFFormula.hasFiniteModel_of_finite L Var (Fin n × V)
    𝕄.toDistinguished.toStructure _ _ (DepModel.tagAssignment s ∘ ρ) φ hReal_G

/-- Any well-guarded $\mathrm{GF}$ formula realized in a nonempty $L$-structure $M$ in any universe
$z$ has a finite model whenever $\mathrm{LFD}$ has the finite model property over
`ULift.{z} (Fin (max φ.maxGuardCard φ.freeVars.card + 1))`. -/
theorem GFFormula.hasFiniteModel_of_realize_of_lfd_fmp
    {L : Language.{u, v}} {Var : Type w'} [DecidableEq Var]
    {M : Type z} [L.Structure M] [Nonempty M]
    {φ : GFFormula L Var} (hWG : φ.WellGuarded)
    (hFMP : LFDFormula.HasFiniteModelProperty L
      (ULift.{z} (Fin (max φ.maxGuardCard φ.freeVars.card + 1))))
    {g : Var → M} (hReal : φ.Realize g) :
    φ.HasFiniteModel := by
  let k : ℕ := max φ.maxGuardCard φ.freeVars.card + 1
  have _ : NeZero k := ⟨Nat.succ_ne_zero _⟩
  let V : Type z := ULift.{z} (Fin k)
  have hCardV : Fintype.card V = k := by simp [V]
  have hFreeCard : φ.freeVars.card ≤ Fintype.card V := by rw [hCardV]; dsimp [k]; omega
  have hGuardCard : φ.maxGuardCard ≤ Fintype.card V := by rw [hCardV]; dsimp [k]; omega
  obtain ⟨ρ, t, ht, hIff⟩ :=
    GFFormula.exists_distinguished_realize_toLFD_iff (M := M) (V := V) hWG hFreeCard hGuardCard g
  have hSatLFD : (φ.toLFD ρ).IsSatisfiable :=
    ⟨M × V, DepModel.distinguishedStructure L V M,
      DepModel.distinguishedOfStructure L V M, t, ht, hIff.mpr hReal⟩
  obtain ⟨n, _, inst, 𝕄, s, hs, hRealLFD⟩ := hFMP (φ.toLFD ρ) hSatLFD
  let _ : L.Structure (Fin n) := inst
  let _ : L.Structure (Fin n × V) := DepModel.liftDistinguishedStructure L V (Fin n)
  have hReal_d : (φ.toLFD ρ).Realize 𝕄.toDistinguished (DepModel.tagAssignment s) :=
    (𝕄.realize_toDistinguished_iff s (φ.toLFD ρ)).mpr hRealLFD
  have hReal_G :
      @GFFormula.Realize L Var (Fin n × V) 𝕄.toDistinguished.toStructure
        (DepModel.tagAssignment s ∘ ρ) φ :=
    (𝕄.toDistinguished.realize_toLFD_iff_toStructure_realize
      𝕄.isDistinguished_toDistinguished (Set.mem_image_of_mem _ hs) hWG ρ).mp hReal_d
  exact @GFFormula.hasFiniteModel_of_finite L Var (Fin n × V)
    𝕄.toDistinguished.toStructure _ _ (DepModel.tagAssignment s ∘ ρ) φ hReal_G

/-! ### Constructive Finite Model Property for the $\mathbb{E}$-Free Fragment of $\mathrm{LFD}$ -/

namespace LFDFormula

variable {L : Language.{u, v}} {V : Type w}

@[simp] theorem isQuantifierFree_bot : (bot : LFDFormula L V).IsQuantifierFree := trivial

@[simp, grind =] theorem isQuantifierFree_or (φ ψ : LFDFormula L V) :
    (φ.or ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl

@[simp, grind =] theorem isQuantifierFree_imp (φ ψ : LFDFormula L V) :
    (φ.imp ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl

@[simp, grind =] theorem isQuantifierFree_iff (φ ψ : LFDFormula L V) :
    (φ.iff ψ).IsQuantifierFree ↔
      (φ.IsQuantifierFree ∧ ψ.IsQuantifierFree) ∧ (ψ.IsQuantifierFree ∧ φ.IsQuantifierFree) :=
  Iff.rfl

@[simp, grind =] theorem isQuantifierFree_bigAnd (l : List (LFDFormula L V)) :
    (bigAnd l).IsQuantifierFree ↔ ∀ φ ∈ l, φ.IsQuantifierFree := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] theorem isQuantifierFree_bigOr (l : List (LFDFormula L V)) :
    (bigOr l).IsQuantifierFree ↔ ∀ φ ∈ l, φ.IsQuantifierFree := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] theorem isQuantifierFree_finsetAnd {ι : Type*} (S : Finset ι)
    (f : ι → LFDFormula L V) :
    (finsetAnd S f).IsQuantifierFree ↔ ∀ i ∈ S, (f i).IsQuantifierFree := by
  rw [finsetAnd_def]; simp

@[simp, grind =] theorem isQuantifierFree_finsetOr {ι : Type*} (S : Finset ι)
    (f : ι → LFDFormula L V) :
    (finsetOr S f).IsQuantifierFree ↔ ∀ i ∈ S, (f i).IsQuantifierFree := by
  rw [finsetOr_def]; simp

@[simp] theorem isQuantifierFree_depClique (X Y : Finset V) :
    (depClique (L := L) X Y).IsQuantifierFree := by rw [depClique_def]; simp

@[simp] theorem isQuantifierFree_mutualDep (X : Finset V) :
    (mutualDep (L := L) X).IsQuantifierFree := by rw [mutualDep_def]; simp

end LFDFormula

namespace DepModel

variable {L : Language.{u, v}} {V : Type w} {M : Type z}

/-- The finite value range $M_0 = s_0[V] \subseteq M$ of a base assignment $s_0 : V \to M$ over a
finite variable type $V$. -/
def qfWitnessRange [Fintype V] [DecidableEq M] (s₀ : V → M) : Finset M := Finset.univ.image s₀

theorem qfWitnessRange_def [Fintype V] [DecidableEq M] (s₀ : V → M) :
    qfWitnessRange s₀ = Finset.univ.image s₀ := rfl

@[simp, grind =]
theorem mem_qfWitnessRange [Fintype V] [DecidableEq M] {s₀ : V → M} {m : M} :
    m ∈ qfWitnessRange s₀ ↔ ∃ v : V, s₀ v = m := by simp [qfWitnessRange]

theorem apply_mem_qfWitnessRange [Fintype V] [DecidableEq M] (s₀ : V → M) (v : V) :
    s₀ v ∈ qfWitnessRange s₀ := Finset.mem_image_of_mem s₀ (Finset.mem_univ v)

theorem card_qfWitnessRange_le [Fintype V] [DecidableEq M] (s₀ : V → M) :
    (qfWitnessRange s₀).card ≤ Fintype.card V := Finset.card_image_le

/-- The collapsed finite carrier $M_{\mathrm{fin}} = M_0 \cup \{\star\}$ represented as
`Option ↥(qfWitnessRange s₀)`, where `some x` represents $x \in M_0 = s_0[V]$ and `none`
represents a fresh element $\star \notin M_0$. -/
abbrev qfWitnessCarrier [Fintype V] [DecidableEq M] (s₀ : V → M) : Type z :=
  Option ↥(qfWitnessRange s₀)

/-- The collapsed finite carrier $M_{\mathrm{fin}} = \mathrm{Option}\ ↥(s_0[V])$ has cardinality at
most $|V| + 1$. -/
theorem card_qfWitnessCarrier_le [Fintype V] [DecidableEq M] (s₀ : V → M) :
    Fintype.card (qfWitnessCarrier s₀) ≤ Fintype.card V + 1 := by
  rw [Fintype.card_option, Fintype.card_coe]
  exact Nat.add_le_add_right (card_qfWitnessRange_le s₀) 1

/-- The base assignment $\widehat{s_0} : V \to M_{\mathrm{fin}}$ mapping each $v \in V$ to
`some ⟨s₀ v, _⟩`. -/
def qfCollapseBase [Fintype V] [DecidableEq M] (s₀ : V → M) : V → qfWitnessCarrier s₀ :=
  fun v ↦ some ⟨s₀ v, apply_mem_qfWitnessRange s₀ v⟩

@[simp, grind =]
theorem qfCollapseBase_apply [Fintype V] [DecidableEq M] (s₀ : V → M) (v : V) :
    qfCollapseBase s₀ v = some ⟨s₀ v, apply_mem_qfWitnessRange s₀ v⟩ := rfl

/-- The collapsed assignment $\widehat{t} : V \to M_{\mathrm{fin}}$ relative to $s_0$, defined by
$\widehat{t}(v) = \widehat{s_0}(v)$ if $t(v) = s_0(v)$ and $\widehat{t}(v) = \mathrm{none}$
($\star$) if $t(v) \ne s_0(v)$. -/
def qfCollapseAssignment [Fintype V] [DecidableEq M] (s₀ t : V → M) : V → qfWitnessCarrier s₀ :=
  fun v ↦ if t v = s₀ v then qfCollapseBase s₀ v else none

theorem qfCollapseAssignment_apply [Fintype V] [DecidableEq M] (s₀ t : V → M) (v : V) :
    qfCollapseAssignment s₀ t v = if t v = s₀ v then qfCollapseBase s₀ v else none := rfl

@[simp, grind =]
theorem qfCollapseAssignment_self [Fintype V] [DecidableEq M] (s₀ : V → M) :
    qfCollapseAssignment s₀ s₀ = qfCollapseBase s₀ := by ext v; simp [qfCollapseAssignment]

/-- Because $\star = \mathrm{none} \notin M_0$, the collapsed assignment $\widehat{t}$ agrees with
$\widehat{s_0}$ at a variable $v \in V$ if and only if $t$ agrees with $s_0$ at $v$. -/
theorem qfCollapseBase_eq_qfCollapseAssignment_iff [Fintype V] [DecidableEq M]
    (s₀ t : V → M) (v : V) :
    qfCollapseBase s₀ v = qfCollapseAssignment s₀ t v ↔ s₀ v = t v := by
  by_cases h : t v = s₀ v <;> simp [qfCollapseAssignment, h, Ne.symm]

/-- Agreement with the base assignment on any finite variable subset $X \subseteq V$ is preserved
and reflected by `qfCollapseAssignment s₀`. -/
@[simp, grind =]
theorem agreeOn_qfCollapseBase_iff [Fintype V] [DecidableEq M]
    (X : Finset V) (s₀ t : V → M) :
    AgreeOn X (qfCollapseBase s₀) (qfCollapseAssignment s₀ t) ↔ AgreeOn X s₀ t := by
  rw [agreeOn_def, agreeOn_def]; simp only [qfCollapseBase_eq_qfCollapseAssignment_iff]

variable (L) in
/-- The restricted $L$-structure on $M_{\mathrm{fin}} = \mathrm{Option}\ ↥(s_0[V])$ with relation
interpretations $P^{M_{\mathrm{fin}}} = P^M \cap M_0^{\mathrm{ar}(P)}$. -/
@[instance_reducible]
def qfCollapseStructure [L.Structure M] [Fintype V] [DecidableEq M] (s₀ : V → M) :
    L.Structure (qfWitnessCarrier s₀) where
  funMap _ _ := none
  RelMap R d := ∃ d' : Fin _ → ↥(qfWitnessRange s₀),
    (∀ i, d i = some (d' i)) ∧ Structure.RelMap R (fun i ↦ (d' i).1)

attribute [local instance] qfCollapseStructure

@[simp, grind =]
theorem qfCollapseStructure_relMap_qfCollapseBase [L.Structure M] [Fintype V] [DecidableEq M]
    (s₀ : V → M) {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    @Structure.RelMap L (qfWitnessCarrier s₀) (qfCollapseStructure L s₀) n R
      (qfCollapseBase s₀ ∘ ts) ↔
      Structure.RelMap R (s₀ ∘ ts) := by
  refine ⟨?_, fun hRel ↦ ⟨fun i ↦ ⟨s₀ (ts i), apply_mem_qfWitnessRange s₀ (ts i)⟩, fun _ ↦ rfl,
    hRel⟩⟩
  rintro ⟨d', hd', hRel⟩
  have hEq : (fun i ↦ (d' i).1) = s₀ ∘ ts := funext fun i ↦ by
    have hi := hd' i
    simp only [Function.comp_apply, qfCollapseBase_apply, Option.some.injEq,
      Subtype.ext_iff] at hi
    exact hi.symm
  rwa [← hEq]

/-- The finite collapsed dependence model $\mathbb{M}_{\mathrm{fin}} = (M_{\mathrm{fin}},
A_{\mathrm{fin}})$ associated to a dependence model $\mathbb{M} = (M, A)$ and base assignment
$s_0 : V \to M$, where $A_{\mathrm{fin}} = \{\widehat{t} \mid t \in A\}$. -/
def qfCollapseModel [L.Structure M] [Fintype V] [DecidableEq M]
    (𝕄 : DepModel L V M) (s₀ : V → M) :
    DepModel L V (qfWitnessCarrier s₀) where
  admissible := qfCollapseAssignment s₀ '' 𝕄.admissible
  admissible_nonempty := 𝕄.admissible_nonempty.image (qfCollapseAssignment s₀)

@[simp, grind =]
theorem admissible_qfCollapseModel [L.Structure M] [Fintype V] [DecidableEq M]
    (𝕄 : DepModel L V M) (s₀ : V → M) :
    (𝕄.qfCollapseModel s₀).admissible = qfCollapseAssignment s₀ '' 𝕄.admissible := rfl

theorem qfCollapseBase_mem_admissible [L.Structure M] [Fintype V] [DecidableEq M]
    (𝕄 : DepModel L V M) {s₀ : V → M} (hs₀ : s₀ ∈ 𝕄.admissible) :
    qfCollapseBase s₀ ∈ (𝕄.qfCollapseModel s₀).admissible := by
  rw [← qfCollapseAssignment_self s₀]
  exact Set.mem_image_of_mem (qfCollapseAssignment s₀) hs₀

end DepModel

attribute [local instance] DepModel.qfCollapseStructure in
/-- **Quantifier-Free Collapse Invariance for $\mathrm{LFD}$**: for any dependence model
$\mathbb{M} = (M, A)$, assignment $s_0 : V \to M$, and $\mathbb{E}$-free $\mathrm{LFD}$ formula
$\psi$ (`ψ.IsQuantifierFree`), $\mathbb{M}_{\mathrm{fin}}, \widehat{s_0} \models \psi \iff
\mathbb{M}, s_0 \models \psi$. -/
theorem LFDFormula.realize_qfCollapseModel_iff
    {L : Language.{u, v}} {V : Type w} {M : Type z} [L.Structure M] [Fintype V] [DecidableEq M]
    (𝕄 : DepModel L V M) (s₀ : V → M) {ψ : LFDFormula L V} (hQF : ψ.IsQuantifierFree) :
    ψ.Realize (𝕄.qfCollapseModel s₀) (DepModel.qfCollapseBase s₀) ↔ ψ.Realize 𝕄 s₀ := by
  induction ψ with
  | top => rfl
  | rel R ts => exact DepModel.qfCollapseStructure_relMap_qfCollapseBase s₀ R ts
  | dep X y =>
    simp only [LFDFormula.realize_dep, DepModel.admissible_qfCollapseModel, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      DepModel.agreeOn_qfCollapseBase_iff, DepModel.qfCollapseBase_eq_qfCollapseAssignment_iff]
  | not φ ih => exact not_congr (ih hQF)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ hQF.1) (ihψ hQF.2)
  | existsDep _ _ => exact False.elim hQF

/-- **Unconditional Finite Model Property with $(|V| + 1)$ Bound for the $\mathbb{E}$-Free Fragment
of $\mathrm{LFD}$**: every satisfiable $\mathbb{E}$-free $\mathrm{LFD}$ formula $\psi$ over a finite
variable type $V$ is satisfiable in a finite dependence model over `Fin n` with
$1 \le n \le |V| + 1$. -/
theorem LFDFormula.exists_bounded_finite_model_of_isQuantifierFree
    {L : Language.{u, v}} {V : Type w} [Fintype V]
    {ψ : LFDFormula L V} (hQF : ψ.IsQuantifierFree) (hSat : ψ.IsSatisfiable) :
    ∃ (n : ℕ) (_ : NeZero n) (inst : L.Structure (Fin n))
      (𝕄 : @DepModel L V (Fin n) inst) (s : V → Fin n),
      n ≤ Fintype.card V + 1 ∧
        s ∈ 𝕄.admissible ∧ @LFDFormula.Realize L V (Fin n) inst 𝕄 s ψ := by
  classical
  rcases hSat with ⟨M, _, 𝕄, s₀, hs₀, hReal⟩
  let _ : L.Structure (DepModel.qfWitnessCarrier s₀) := DepModel.qfCollapseStructure L s₀
  have hReal' : ψ.Realize (𝕄.qfCollapseModel s₀) (DepModel.qfCollapseBase s₀) :=
    (LFDFormula.realize_qfCollapseModel_iff 𝕄 s₀ hQF).mpr hReal
  obtain ⟨inst, 𝕄', s', hs', hRealFin⟩ :=
    LFDFormula.exists_card_finite_model_of_fintype (𝕄.qfCollapseModel s₀)
      (𝕄.qfCollapseBase_mem_admissible hs₀) hReal'
  exact ⟨Fintype.card (DepModel.qfWitnessCarrier s₀), ⟨Fintype.card_ne_zero⟩, inst, 𝕄', s',
    DepModel.card_qfWitnessCarrier_le s₀, hs', hRealFin⟩

/-- **Unconditional Finite Model Property for the $\mathbb{E}$-Free Fragment of $\mathrm{LFD}$**:
every satisfiable quantifier-free $\mathrm{LFD}$ formula over a finite variable type $V$ has a
finite dependence model (proved constructively under standard Lean axioms). -/
theorem LFDFormula.exists_finite_model_of_isQuantifierFree
    {L : Language.{u, v}} {V : Type w} [Finite V]
    {ψ : LFDFormula L V} (hQF : ψ.IsQuantifierFree) (hSat : ψ.IsSatisfiable) :
    ψ.HasFiniteModel := by
  cases nonempty_fintype V
  obtain ⟨n, hn, inst, 𝕄, s, _, hs, hReal⟩ :=
    LFDFormula.exists_bounded_finite_model_of_isQuantifierFree hQF hSat
  exact ⟨n, hn, inst, 𝕄, s, hs, hReal⟩

/-- An $\mathbb{E}$-free $\mathrm{LFD}$ formula over a finite variable type $V$ is satisfiable if
and only if it has a finite dependence model. -/
theorem LFDFormula.isSatisfiable_iff_hasFiniteModel_of_isQuantifierFree
    {L : Language.{u, v}} {V : Type w} [Finite V]
    {ψ : LFDFormula L V} (hQF : ψ.IsQuantifierFree) :
    ψ.IsSatisfiable ↔ ψ.HasFiniteModel :=
  ⟨LFDFormula.exists_finite_model_of_isQuantifierFree hQF,
    LFDFormula.HasFiniteModel.isSatisfiable⟩

/-! ### Sharpness of Guarding for the Finite Model Property (`\label{thm:fo-fmp-sharpness}`) -/

/-- Every nonempty finite set $S$ in a type $M$ equipped with an irreflexive and transitive binary
relation `lt` contains an `lt`-maximal element $m \in S$. -/
theorem exists_maximal_of_finset_nonempty {M : Type z} {lt : M → M → Prop}
    (hIrrefl : ∀ x : M, ¬ lt x x) (hTrans : ∀ x y z : M, lt x y → lt y z → lt x z)
    {S : Finset M} (hS : S.Nonempty) : ∃ m ∈ S, ∀ y ∈ S, ¬ lt m y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert a S _ ih =>
    by_cases hS_ne : S.Nonempty
    · obtain ⟨m, hmS, hMax⟩ := ih hS_ne
      by_cases hma : lt m a
      · refine ⟨a, Finset.mem_insert_self a S, fun y hy hlt ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact hIrrefl y hlt
        · exact hMax y hyS (hTrans m a y hma hlt)
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact hma
        · exact hMax y hyS
    · refine ⟨a, Finset.mem_insert_self a S, fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact hIrrefl y
      · exact False.elim (hS_ne ⟨y, hyS⟩)

/-- No finite nonempty type $M$ admits a binary relation `lt` that is simultaneously irreflexive,
transitive, and serial ($\forall x, \exists y, \mathrm{lt}\ x\ y$). -/
theorem not_strict_order_without_max_of_finite {M : Type z} [Finite M] [Nonempty M]
    (lt : M → M → Prop) (hIrrefl : ∀ x : M, ¬ lt x x)
    (hTrans : ∀ x y z : M, lt x y → lt y z → lt x z)
    (hSerial : ∀ x : M, ∃ y : M, lt x y) : False := by
  cases nonempty_fintype M
  obtain ⟨m, _, hMax⟩ :=
    exists_maximal_of_finset_nonempty hIrrefl hTrans (Finset.univ_nonempty (α := M))
  obtain ⟨y, hmy⟩ := hSerial m
  exact hMax y (Finset.mem_univ y) hmy

/-- Two-element tuple $(x, y) : \mathrm{Fin}\ 2 \to \alpha$ mapping $0 \mapsto x$ and
$1 \mapsto y$. -/
def pairTuple {α : Type*} (x y : α) : Fin 2 → α := fun i ↦ if i = 0 then x else y

@[simp, grind =] theorem pairTuple_zero {α : Type*} (x y : α) : pairTuple x y 0 = x := rfl

@[simp, grind =] theorem pairTuple_one {α : Type*} (x y : α) : pairTuple x y 1 = y := rfl

@[simp, grind =]
theorem comp_pairTuple {α β : Type*} (f : α → β) (x y : α) :
    f ∘ pairTuple x y = pairTuple (f x) (f y) := by
  ext i; by_cases hi : i = 0 <;> simp [pairTuple, hi]

/-- A first-order $L$-structure $M$ satisfies the unguarded strict-order-without-maximal-elements
condition for a binary relation symbol $R \in L.\mathrm{Relations}\ 2$ if $R^M$ is irreflexive,
transitive, and serial ($\forall x \in M,\ \exists y \in M,\ R^M(x, y)$). -/
def IsStrictOrderWithoutMax {L : Language.{u, v}} (R : L.Relations 2)
    (M : Type z) [L.Structure M] : Prop :=
  (∀ x : M, ¬ Structure.RelMap R (pairTuple x x)) ∧
    (∀ x y z : M,
      Structure.RelMap R (pairTuple x y) →
        Structure.RelMap R (pairTuple y z) →
          Structure.RelMap R (pairTuple x z)) ∧
    (∀ x : M, ∃ y : M, Structure.RelMap R (pairTuple x y))

theorem isStrictOrderWithoutMax_def {L : Language.{u, v}} (R : L.Relations 2)
    (M : Type z) [L.Structure M] :
    IsStrictOrderWithoutMax R M ↔
      (∀ x : M, ¬ Structure.RelMap R (pairTuple x x)) ∧
        (∀ x y z : M,
          Structure.RelMap R (pairTuple x y) →
            Structure.RelMap R (pairTuple y z) →
              Structure.RelMap R (pairTuple x z)) ∧
        (∀ x : M, ∃ y : M, Structure.RelMap R (pairTuple x y)) := Iff.rfl

/-- The unguarded first-order sentence
$\Phi_{\mathrm{inf}} = \forall x\,\neg R(x,x) \land \forall x\,\forall y\,\forall z\,((R(x,y) \land
R(y,z)) \to R(x,z)) \land \forall x\,\exists y\,R(x,y)$ over a first-order language $L$ with a
binary relation symbol $R \in L.\mathrm{Relations}\ 2$. -/
def strictOrderWithoutMaxSentence {L : Language.{u, v}} (R : L.Relations 2) : L.Sentence :=
  (BoundedFormula.all (.not (.rel R (pairTuple (&0) (&0))))) ⊓
    ((BoundedFormula.all (.all (.all
      ((.rel R (pairTuple (&0) (&1)) ⊓ .rel R (pairTuple (&1) (&2))) ⟹
        .rel R (pairTuple (&0) (&2)))))) ⊓
      (BoundedFormula.all (.ex (.rel R (pairTuple (&0) (&1))))))

theorem strictOrderWithoutMaxSentence_def {L : Language.{u, v}} (R : L.Relations 2) :
    strictOrderWithoutMaxSentence R =
      (BoundedFormula.all (.not (.rel R (pairTuple (&0) (&0))))) ⊓
        ((BoundedFormula.all (.all (.all
          ((.rel R (pairTuple (&0) (&1)) ⊓ .rel R (pairTuple (&1) (&2))) ⟹
            .rel R (pairTuple (&0) (&2)))))) ⊓
          (BoundedFormula.all (.ex (.rel R (pairTuple (&0) (&1)))))) := rfl

private theorem realize_rel_pairTuple {L : Language.{u, v}} {M : Type z} [L.Structure M]
    (R : L.Relations 2) {k : ℕ} (v : Empty → M) (xs : Fin k → M) (i j : Fin k) :
    (BoundedFormula.rel R (pairTuple (Term.var (Sum.inr i)) (Term.var (Sum.inr j)))).Realize
      v xs ↔
      Structure.RelMap R (pairTuple (xs i) (xs j)) := by
  change Structure.RelMap R _ ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap R) (funext fun m ↦ ?_))
  by_cases hm : m = 0 <;> simp [pairTuple, hm]

/-- An $L$-structure $M$ realizes `strictOrderWithoutMaxSentence R` if and only if it satisfies
`IsStrictOrderWithoutMax R M`. -/
@[simp, grind =]
theorem realize_strictOrderWithoutMaxSentence_iff {L : Language.{u, v}} (R : L.Relations 2)
    (M : Type z) [L.Structure M] :
    M ⊨ strictOrderWithoutMaxSentence R ↔ IsStrictOrderWithoutMax R M := by
  simp only [strictOrderWithoutMaxSentence, IsStrictOrderWithoutMax, Sentence.Realize,
    Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    Function.comp_apply, realize_rel_pairTuple, and_imp]
  rfl

/-- The standard $L$-structure on $\mathbb{N}$ interpreting every binary relation symbol in
$L.\mathrm{Relations}\ 2$ as the strict order `<` (`d 0 < d 1`). -/
@[instance_reducible]
def natStrictOrderStructure (L : Language.{u, v}) : L.Structure ℕ where
  funMap _ _ := 0
  RelMap {n} _ d := match n with | 2 => d 0 < d 1 | _ => False

attribute [local instance] natStrictOrderStructure in
/-- The standard structure $(\mathbb{N}, <)$ satisfies `IsStrictOrderWithoutMax R ℕ`. -/
theorem isStrictOrderWithoutMax_nat {L : Language.{u, v}} (R : L.Relations 2) :
    @IsStrictOrderWithoutMax L R ℕ (natStrictOrderStructure L) :=
  ⟨fun x ↦ Nat.lt_irrefl x, fun _ _ _ hxy hyz ↦ Nat.lt_trans hxy hyz,
    fun x ↦ ⟨x + 1, Nat.lt_succ_self x⟩⟩

attribute [local instance] natStrictOrderStructure in
/-- The standard structure $(\mathbb{N}, <)$ realizes the unguarded sentence
`strictOrderWithoutMaxSentence R`. -/
theorem realize_strictOrderWithoutMaxSentence_nat {L : Language.{u, v}} (R : L.Relations 2) :
    @Sentence.Realize L ℕ (natStrictOrderStructure L) (strictOrderWithoutMaxSentence R) :=
  (realize_strictOrderWithoutMaxSentence_iff R ℕ).mpr (isStrictOrderWithoutMax_nat R)

/-- No finite nonempty $L$-structure $M$ satisfies `IsStrictOrderWithoutMax R M`. -/
theorem not_isStrictOrderWithoutMax_of_finite {L : Language.{u, v}} (R : L.Relations 2)
    (M : Type z) [L.Structure M] [Finite M] [Nonempty M] :
    ¬ IsStrictOrderWithoutMax R M := fun ⟨hIrrefl, hTrans, hSerial⟩ ↦
  not_strict_order_without_max_of_finite
    (fun x y : M ↦ Structure.RelMap R (pairTuple x y)) hIrrefl hTrans hSerial

/-- No finite nonempty $L$-structure $M$ realizes `strictOrderWithoutMaxSentence R`. -/
theorem not_realize_strictOrderWithoutMaxSentence_of_finite {L : Language.{u, v}}
    (R : L.Relations 2) (M : Type z) [L.Structure M] [Finite M] [Nonempty M] :
    ¬ (M ⊨ strictOrderWithoutMaxSentence R) := by
  rw [realize_strictOrderWithoutMaxSentence_iff]
  exact not_isStrictOrderWithoutMax_of_finite R M

/-- **Hypothesis-Sharpness of Guarding for the Finite Model Property**: over any first-order
language $L$ containing a binary relation symbol $R \in L.\mathrm{Relations}\ 2$, the unguarded
first-order sentence `strictOrderWithoutMaxSentence R` is satisfiable in an infinite structure
(specifically $(\mathbb{N}, <)$), yet admits no finite nonempty model. -/
theorem exists_unguarded_fo_infinite_models_only {L : Language.{u, v}} (R : L.Relations 2) :
    ∃ Φ : L.Sentence,
      (∃ inst : L.Structure ℕ, @Sentence.Realize L ℕ inst Φ) ∧
        ∀ (M : Type z) [L.Structure M] [Finite M] [Nonempty M], ¬ (M ⊨ Φ) :=
  ⟨strictOrderWithoutMaxSentence R,
    ⟨natStrictOrderStructure L, realize_strictOrderWithoutMaxSentence_nat R⟩,
    fun M _ _ _ ↦ not_realize_strictOrderWithoutMaxSentence_of_finite R M⟩

end FirstOrder.Language
