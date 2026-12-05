module

public import PaperLib.Computability.LambdaCalculus.NodeReplication.AlphaSubst
public import PaperLib.Computability.LambdaCalculus.IntersectionType

/-!
# Quantitative Intersection Type System for the Node Replication Calculus

This module develops the quantitative (non-idempotent) intersection type system for the node
replication calculus (`NodeReplication.Term`), working universe-polymorphically over an arbitrary
ground type `B : Type u`:

1. **Typing derivations** (`TypingDeriv`, `MultiTypingDeriv`): proof-relevant inductive trees
   for `Γ ⊢ t : σ` (`ax`, `abs`, `app`, `ans`, `cut`) and `Γ ⊢ t : M` (`nil`, `cons`), with
   index transports, `single`/`append`, and zero-multiset inversion.
2. **Typability predicates** (`IsTypableWith`, `IsMultiTypableWith`, `IsTypable`).
3. **Derivation size** (`TypingDeriv.size`, `MultiTypingDeriv.size`): counts `abs`, `app`, `ans`.
4. **Weighted derivation measure** (`measureAux`, `measure`): triple measure `M(Φ, m)` with
   base measure `D(Φ) = M(Φ, 1)` and first-component identity `(d.measureAux m).1 = d.size`.
5. **Variable renaming** (`rename`, `swapVar`): equivariant permutation and swapping actions
   preserving derivation size and weighted measure.
6. **Non-vacuity witnesses**: explicit derivations for variables, `λ0. 0`, `0 [0 / 1 2]` and its
   reduced form, plus untypability witnesses including `(λ0. 0 0) (λ0. 0 0)`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

universe u

namespace NodeReplication

open IntersectionType

/-! ### Typing derivations -/

mutual
  /-- Typing derivations for single-type judgments `Γ ⊢ t : σ` in the quantitative
  intersection type system for the node replication calculus. -/
  inductive TypingDeriv (B : Type u) :
      TypeEnv ℕ B → Term → IType B → Type u
    | ax (x : ℕ) (σ : IType B) :
        TypingDeriv B (Finsupp.single x ({σ} : MultiType B)) (.var x) σ
    | abs {Γ : TypeEnv ℕ B} {x : ℕ} {M : MultiType B} {t : Term} {σ : IType B}
        (hx : x ∉ Γ.dom)
        (d : TypingDeriv B (Γ + Finsupp.single x M) t σ) :
        TypingDeriv B Γ (.lam x t) (.arrow M σ)
    | app {Γ Δ : TypeEnv ℕ B} {t u : Term} {M : MultiType B} {σ : IType B}
        (dt : TypingDeriv B Γ t (.arrow M σ))
        (du : MultiTypingDeriv B Δ u M) :
        TypingDeriv B (Γ + Δ) (.app t u) σ
    | ans (x : ℕ) (t : Term) :
        TypingDeriv B 0 (.lam x t) .ans
    | cut {k : CutKind} {Γ Δ : TypeEnv ℕ B} {t u : Term} {x : ℕ}
        {M : MultiType B} {σ : IType B}
        (hx : x ∉ Γ.dom)
        (dt : TypingDeriv B (Γ + Finsupp.single x M) t σ)
        (du : MultiTypingDeriv B Δ u M) :
        TypingDeriv B (Γ + Δ) (.cut k t x u) σ

  /-- Multi-type derivations for judgments `Γ ⊢ t : M` corresponding to the `(many)` rule,
  represented inductively by empty and single-premise extension steps. -/
  inductive MultiTypingDeriv (B : Type u) :
      TypeEnv ℕ B → Term → MultiType B → Type u
    | nil (t : Term) : MultiTypingDeriv B 0 t 0
    | cons {Γ Δ : TypeEnv ℕ B} {t : Term} {σ : IType B} {M : MultiType B}
        (d : TypingDeriv B Γ t σ)
        (ds : MultiTypingDeriv B Δ t M) :
        MultiTypingDeriv B (Γ + Δ) t (σ ::ₘ M)
end

/-! ### Index transport and multi-derivation combinators -/

namespace TypingDeriv

variable {B : Type u} {Γ Γ' : TypeEnv ℕ B} {t t' : Term} {σ σ' : IType B}

/-- Transport a single-type derivation along an equality of typing environments. -/
def castEnv (h : Γ = Γ') (d : TypingDeriv B Γ t σ) : TypingDeriv B Γ' t σ := h ▸ d

/-- Definitional unfolding of `TypingDeriv.castEnv`. -/
theorem castEnv_def (h : Γ = Γ') (d : TypingDeriv B Γ t σ) : d.castEnv h = h ▸ d := by rfl

/-- Transporting a derivation along `rfl` on the environment is the identity. -/
@[simp] theorem castEnv_rfl (d : TypingDeriv B Γ t σ) : d.castEnv rfl = d := by rfl

/-- Transport a single-type derivation along an equality of terms. -/
def castTerm (h : t = t') (d : TypingDeriv B Γ t σ) : TypingDeriv B Γ t' σ := h ▸ d

/-- Definitional unfolding of `TypingDeriv.castTerm`. -/
theorem castTerm_def (h : t = t') (d : TypingDeriv B Γ t σ) : d.castTerm h = h ▸ d := by rfl

/-- Transporting a derivation along `rfl` on the term is the identity. -/
@[simp] theorem castTerm_rfl (d : TypingDeriv B Γ t σ) : d.castTerm rfl = d := by rfl

/-- Transport a single-type derivation along an equality of types. -/
def castType (h : σ = σ') (d : TypingDeriv B Γ t σ) : TypingDeriv B Γ t σ' := h ▸ d

/-- Definitional unfolding of `TypingDeriv.castType`. -/
theorem castType_def (h : σ = σ') (d : TypingDeriv B Γ t σ) : d.castType h = h ▸ d := by rfl

/-- Transporting a derivation along `rfl` on the type is the identity. -/
@[simp] theorem castType_rfl (d : TypingDeriv B Γ t σ) : d.castType rfl = d := by rfl

end TypingDeriv

namespace MultiTypingDeriv

variable {B : Type u} {Γ Γ' Δ Γ₁ Γ₂ : TypeEnv ℕ B} {t t' : Term}
variable {σ : IType B} {M M' M₁ M₂ : MultiType B}

/-- Transport a multi-type derivation along an equality of typing environments. -/
def castEnv (h : Γ = Γ') (ds : MultiTypingDeriv B Γ t M) : MultiTypingDeriv B Γ' t M := h ▸ ds

/-- Definitional unfolding of `MultiTypingDeriv.castEnv`. -/
theorem castEnv_def (h : Γ = Γ') (ds : MultiTypingDeriv B Γ t M) : ds.castEnv h = h ▸ ds := by rfl

/-- Transporting a multi-derivation along `rfl` on the environment is the identity. -/
@[simp] theorem castEnv_rfl (ds : MultiTypingDeriv B Γ t M) : ds.castEnv rfl = ds := by rfl

/-- Transport a multi-type derivation along an equality of terms. -/
def castTerm (h : t = t') (ds : MultiTypingDeriv B Γ t M) : MultiTypingDeriv B Γ t' M := h ▸ ds

/-- Definitional unfolding of `MultiTypingDeriv.castTerm`. -/
theorem castTerm_def (h : t = t') (ds : MultiTypingDeriv B Γ t M) : ds.castTerm h = h ▸ ds := by
  rfl

/-- Transporting a multi-derivation along `rfl` on the term is the identity. -/
@[simp] theorem castTerm_rfl (ds : MultiTypingDeriv B Γ t M) : ds.castTerm rfl = ds := by rfl

/-- Transport a multi-type derivation along an equality of multi-types. -/
def castMultiType (h : M = M') (ds : MultiTypingDeriv B Γ t M) : MultiTypingDeriv B Γ t M' := h ▸ ds

/-- Definitional unfolding of `MultiTypingDeriv.castMultiType`. -/
theorem castMultiType_def (h : M = M') (ds : MultiTypingDeriv B Γ t M) :
    ds.castMultiType h = h ▸ ds := by rfl

/-- Transporting a multi-derivation along `rfl` on the multi-type is the identity. -/
@[simp] theorem castMultiType_rfl (ds : MultiTypingDeriv B Γ t M) :
    ds.castMultiType rfl = ds := by rfl

/-- Lift a single-type derivation `Γ ⊢ t : σ` to a singleton multi-type derivation
`Γ ⊢ t : {σ}`. -/
def single (d : TypingDeriv B Γ t σ) : MultiTypingDeriv B Γ t ({σ} : MultiType B) :=
  (MultiTypingDeriv.cons d (MultiTypingDeriv.nil t)).castEnv (add_zero Γ)

/-- Definitional unfolding of `MultiTypingDeriv.single`. -/
theorem single_def (d : TypingDeriv B Γ t σ) :
    MultiTypingDeriv.single d =
      (MultiTypingDeriv.cons d (MultiTypingDeriv.nil t)).castEnv (add_zero Γ) := by rfl

/-- Concatenate two multi-type derivations for the same term, adding their environments and
multi-types. -/
def append :
    ∀ {Γ₁ Γ₂ : TypeEnv ℕ B} {M₁ M₂ : MultiType B},
      MultiTypingDeriv B Γ₁ t M₁ → MultiTypingDeriv B Γ₂ t M₂ →
        MultiTypingDeriv B (Γ₁ + Γ₂) t (M₁ + M₂)
  | _, _, _, _, .nil _, d₂ => (d₂.castEnv (zero_add _).symm).castMultiType (zero_add _).symm
  | _, _, _, _, .cons d ds, d₂ =>
      ((MultiTypingDeriv.cons d (ds.append d₂)).castEnv (add_assoc _ _ _).symm).castMultiType
        (Multiset.cons_add _ _ _).symm

/-- Left-nil unfolding equation for `MultiTypingDeriv.append`. -/
@[simp] theorem append_nil_left (d₂ : MultiTypingDeriv B Γ₂ t M₂) :
    (MultiTypingDeriv.nil t).append d₂ =
      (d₂.castEnv (zero_add Γ₂).symm).castMultiType (zero_add M₂).symm := by rfl

/-- Left-cons unfolding equation for `MultiTypingDeriv.append`. -/
@[simp] theorem append_cons_left (d : TypingDeriv B Γ t σ) (ds : MultiTypingDeriv B Δ t M)
    (d₂ : MultiTypingDeriv B Γ₂ t M₂) :
    (MultiTypingDeriv.cons d ds).append d₂ =
      ((MultiTypingDeriv.cons d (ds.append d₂)).castEnv (add_assoc _ _ _).symm).castMultiType
        (Multiset.cons_add _ _ _).symm := by rfl

/-- Every multi-type derivation of the empty multi-type has empty typing environment. -/
theorem env_eq_zero_of_zero (ds : MultiTypingDeriv B Γ t 0) : Γ = 0 := by
  generalize hM : (0 : MultiType B) = M at ds
  cases ds with
  | nil => rfl
  | cons _ _ => exact absurd hM Multiset.zero_ne_cons

end MultiTypingDeriv

/-! ### Typability predicates -/

/-- Propositional derivability of a single-type judgment `Γ ⊢ t : σ`. -/
def IsTypableWith (B : Type u) (Γ : TypeEnv ℕ B) (t : Term) (σ : IType B) : Prop :=
  Nonempty (TypingDeriv B Γ t σ)

/-- Definitional unfolding of `IsTypableWith`. -/
theorem isTypableWith_def (B : Type u) (Γ : TypeEnv ℕ B) (t : Term) (σ : IType B) :
    IsTypableWith B Γ t σ = Nonempty (TypingDeriv B Γ t σ) := by rfl

/-- Characterization of `IsTypableWith` via existence of a typing derivation. -/
@[simp, grind =] theorem isTypableWith_iff {B : Type u} {Γ : TypeEnv ℕ B} {t : Term}
    {σ : IType B} : IsTypableWith B Γ t σ ↔ Nonempty (TypingDeriv B Γ t σ) := by rfl

/-- Propositional derivability of a multi-type judgment `Γ ⊢ t : M`. -/
def IsMultiTypableWith (B : Type u) (Γ : TypeEnv ℕ B) (t : Term) (M : MultiType B) : Prop :=
  Nonempty (MultiTypingDeriv B Γ t M)

/-- Definitional unfolding of `IsMultiTypableWith`. -/
theorem isMultiTypableWith_def (B : Type u) (Γ : TypeEnv ℕ B) (t : Term) (M : MultiType B) :
    IsMultiTypableWith B Γ t M = Nonempty (MultiTypingDeriv B Γ t M) := by rfl

/-- Characterization of `IsMultiTypableWith` via existence of a multi-type derivation. -/
@[simp, grind =] theorem isMultiTypableWith_iff {B : Type u} {Γ : TypeEnv ℕ B} {t : Term}
    {M : MultiType B} : IsMultiTypableWith B Γ t M ↔ Nonempty (MultiTypingDeriv B Γ t M) := by rfl

/-- A term `t` is typable over ground types `B` if it admits a typing derivation for some
environment and type. -/
def IsTypable (B : Type u) (t : Term) : Prop :=
  ∃ (Γ : TypeEnv ℕ B) (σ : IType B), Nonempty (TypingDeriv B Γ t σ)

/-- Definitional unfolding of `IsTypable`. -/
theorem isTypable_def (B : Type u) (t : Term) :
    IsTypable B t = ∃ (Γ : TypeEnv ℕ B) (σ : IType B), Nonempty (TypingDeriv B Γ t σ) := by rfl

/-- Characterization of `IsTypable` via existence of an environment, type, and derivation. -/
@[simp, grind =] theorem isTypable_iff {B : Type u} {t : Term} :
    IsTypable B t ↔ ∃ (Γ : TypeEnv ℕ B) (σ : IType B), Nonempty (TypingDeriv B Γ t σ) := by rfl

/-- A term derivable in a specific environment and type is typable. -/
theorem IsTypableWith.isTypable {B : Type u} {Γ : TypeEnv ℕ B} {t : Term} {σ : IType B}
    (h : IsTypableWith B Γ t σ) : IsTypable B t := ⟨Γ, σ, h⟩

/-! ### Derivation size -/

mutual
  /-- Size of a single-type derivation, counting the number of `abs`, `app`, and `ans` rules. -/
  def TypingDeriv.size {B : Type u} :
      ∀ {Γ : TypeEnv ℕ B} {t : Term} {σ : IType B}, TypingDeriv B Γ t σ → ℕ
    | _, _, _, .ax _ _ => 0
    | _, _, _, .abs _ d => d.size + 1
    | _, _, _, .app dt du => dt.size + du.size + 1
    | _, _, _, .ans _ _ => 1
    | _, _, _, .cut _ dt du => dt.size + du.size

  /-- Size of a multi-type derivation, summing the sizes of its constituent derivations. -/
  def MultiTypingDeriv.size {B : Type u} :
      ∀ {Γ : TypeEnv ℕ B} {t : Term} {M : MultiType B}, MultiTypingDeriv B Γ t M → ℕ
    | _, _, _, .nil _ => 0
    | _, _, _, .cons d ds => d.size + ds.size
end

namespace TypingDeriv

variable {B : Type u} {Γ Γ' Δ : TypeEnv ℕ B} {t t' u : Term} {σ σ' : IType B} {M : MultiType B}

/-- Size of an axiom derivation is `0`. -/
@[simp, grind =] theorem size_ax (x : ℕ) (σ : IType B) : (TypingDeriv.ax x σ).size = 0 := by rfl

/-- Size of an abstraction derivation increments the subderivation size by `1`. -/
@[simp, grind =] theorem size_abs {x : ℕ} (hx : x ∉ Γ.dom)
    (d : TypingDeriv B (Γ + Finsupp.single x M) t σ) :
    (TypingDeriv.abs hx d).size = d.size + 1 := by rfl

/-- Size of an application derivation is the sum of subderivation sizes plus `1`. -/
@[simp, grind =] theorem size_app (dt : TypingDeriv B Γ t (.arrow M σ))
    (du : MultiTypingDeriv B Δ u M) : (TypingDeriv.app dt du).size = dt.size + du.size + 1 := by rfl

/-- Size of an answer derivation is `1`. -/
@[simp, grind =] theorem size_ans (x : ℕ) (t : Term) :
    (TypingDeriv.ans (B := B) x t).size = 1 := by rfl

/-- Size of a cut derivation is the sum of its two subderivation sizes. -/
@[simp, grind =] theorem size_cut {k : CutKind} {x : ℕ} (hx : x ∉ Γ.dom)
    (dt : TypingDeriv B (Γ + Finsupp.single x M) t σ) (du : MultiTypingDeriv B Δ u M) :
    (TypingDeriv.cut (k := k) hx dt du).size = dt.size + du.size := by rfl

/-- Environment transport preserves derivation size. -/
@[simp, grind =] theorem size_castEnv (h : Γ = Γ') (d : TypingDeriv B Γ t σ) :
    (d.castEnv h).size = d.size := by subst h; rfl

/-- Term transport preserves derivation size. -/
@[simp, grind =] theorem size_castTerm (h : t = t') (d : TypingDeriv B Γ t σ) :
    (d.castTerm h).size = d.size := by subst h; rfl

/-- Type transport preserves derivation size. -/
@[simp, grind =] theorem size_castType (h : σ = σ') (d : TypingDeriv B Γ t σ) :
    (d.castType h).size = d.size := by subst h; rfl

end TypingDeriv

namespace MultiTypingDeriv

variable {B : Type u} {Γ Γ' Δ : TypeEnv ℕ B} {t t' : Term} {σ : IType B} {M M' : MultiType B}

/-- Size of the empty multi-type derivation is `0`. -/
@[simp, grind =] theorem size_nil (t : Term) : (MultiTypingDeriv.nil (B := B) t).size = 0 := by rfl

/-- Size of a `cons` multi-type derivation is the sum of head and tail sizes. -/
@[simp, grind =] theorem size_cons (d : TypingDeriv B Γ t σ) (ds : MultiTypingDeriv B Δ t M) :
    (MultiTypingDeriv.cons d ds).size = d.size + ds.size := by rfl

/-- Environment transport preserves multi-derivation size. -/
@[simp, grind =] theorem size_castEnv (h : Γ = Γ') (ds : MultiTypingDeriv B Γ t M) :
    (ds.castEnv h).size = ds.size := by subst h; rfl

/-- Term transport preserves multi-derivation size. -/
@[simp, grind =] theorem size_castTerm (h : t = t') (ds : MultiTypingDeriv B Γ t M) :
    (ds.castTerm h).size = ds.size := by subst h; rfl

/-- Multi-type transport preserves multi-derivation size. -/
@[simp, grind =] theorem size_castMultiType (h : M = M') (ds : MultiTypingDeriv B Γ t M) :
    (ds.castMultiType h).size = ds.size := by subst h; rfl

/-- Lifting a derivation to a singleton multi-derivation preserves its size. -/
@[simp, grind =] theorem size_single (d : TypingDeriv B Γ t σ) :
    (MultiTypingDeriv.single d).size = d.size := by rw [single_def]; simp

/-- Concatenation of multi-type derivations adds their sizes. -/
@[simp, grind =] theorem size_append :
    ∀ {Γ₁ Γ₂ : TypeEnv ℕ B} {t : Term} {M₁ M₂ : MultiType B}
      (d₁ : MultiTypingDeriv B Γ₁ t M₁) (d₂ : MultiTypingDeriv B Γ₂ t M₂),
      (d₁.append d₂).size = d₁.size + d₂.size
  | _, _, _, _, _, .nil _, _ => by simp
  | _, _, _, _, _, .cons d ds, d₂ => by simp [size_append ds d₂, Nat.add_assoc]

/-- Every multi-type derivation of the empty multi-type has size `0`. -/
theorem size_eq_zero_of_zero (ds : MultiTypingDeriv B Γ t 0) : ds.size = 0 := by
  generalize hM : (0 : MultiType B) = M at ds
  cases ds with
  | nil => rfl
  | cons _ _ => exact absurd hM Multiset.zero_ne_cons

end MultiTypingDeriv

/-! ### Weighted derivation measure -/

mutual
  /-- Weighted derivation measure `M(Φ, m) ∈ ℕ × ℕ × ℕ` for a single-type derivation `Φ` at
  weight `m`, recording `(size, weighted constructor count, axiom count)`. -/
  def TypingDeriv.measureAux {B : Type u} :
      ∀ {Γ : TypeEnv ℕ B} {t : Term} {σ : IType B},
        TypingDeriv B Γ t σ → ℕ → ℕ × ℕ × ℕ
    | _, _, _, .ax _ _, _ => (0, 0, 1)
    | _, _, _, .abs _ d, m => d.measureAux m + (1, m, 0)
    | _, _, _, .app dt du, m => dt.measureAux m + du.measureAux m + (1, m, 0)
    | _, _, _, .ans _ _, m => (1, m, 0)
    | _, _, _, .cut (k := k) (t := t) (x := x) _ dt du, m =>
        dt.measureAux m + du.measureAux (m + t.level x + k.isES)

  /-- Weighted derivation measure `M(Φ, m) ∈ ℕ × ℕ × ℕ` for a multi-type derivation `Φ` at
  weight `m`, summing pointwise over its constituent derivations. -/
  def MultiTypingDeriv.measureAux {B : Type u} :
      ∀ {Γ : TypeEnv ℕ B} {t : Term} {M : MultiType B},
        MultiTypingDeriv B Γ t M → ℕ → ℕ × ℕ × ℕ
    | _, _, _, .nil _, _ => (0, 0, 0)
    | _, _, _, .cons d ds, m => d.measureAux m + ds.measureAux m
end

/-- Base weighted derivation measure `D(Φ) = M(Φ, 1)` for a single-type derivation. -/
def TypingDeriv.measure {B : Type u} {Γ : TypeEnv ℕ B} {t : Term} {σ : IType B}
    (d : TypingDeriv B Γ t σ) : ℕ × ℕ × ℕ :=
  d.measureAux 1

/-- Base weighted derivation measure `D(Φ) = M(Φ, 1)` for a multi-type derivation. -/
def MultiTypingDeriv.measure {B : Type u} {Γ : TypeEnv ℕ B} {t : Term} {M : MultiType B}
    (ds : MultiTypingDeriv B Γ t M) : ℕ × ℕ × ℕ :=
  ds.measureAux 1

namespace TypingDeriv

variable {B : Type u} {Γ Γ' Δ : TypeEnv ℕ B} {t t' u : Term} {σ σ' : IType B} {M : MultiType B}

/-- Definitional unfolding of `TypingDeriv.measure`. -/
@[simp, grind =] theorem measure_def (d : TypingDeriv B Γ t σ) :
    d.measure = d.measureAux 1 := by rfl

/-- Weighted measure of an axiom derivation is `(0, 0, 1)`. -/
@[simp, grind =] theorem measureAux_ax (x : ℕ) (σ : IType B) (m : ℕ) :
    (TypingDeriv.ax x σ).measureAux m = (0, 0, 1) := by rfl

/-- Weighted measure of an abstraction derivation adds `(1, m, 0)`. -/
@[simp, grind =] theorem measureAux_abs {x : ℕ} (hx : x ∉ Γ.dom)
    (d : TypingDeriv B (Γ + Finsupp.single x M) t σ) (m : ℕ) :
    (TypingDeriv.abs hx d).measureAux m = d.measureAux m + (1, m, 0) := by rfl

/-- Weighted measure of an application derivation sums both subderivations and `(1, m, 0)`. -/
@[simp, grind =] theorem measureAux_app (dt : TypingDeriv B Γ t (.arrow M σ))
    (du : MultiTypingDeriv B Δ u M) (m : ℕ) :
    (TypingDeriv.app dt du).measureAux m = dt.measureAux m + du.measureAux m + (1, m, 0) := by rfl

/-- Weighted measure of an answer derivation at weight `m` is `(1, m, 0)`. -/
@[simp, grind =] theorem measureAux_ans (x : ℕ) (t : Term) (m : ℕ) :
    (TypingDeriv.ans (B := B) x t).measureAux m = (1, m, 0) := by rfl

/-- Weighted measure of a cut derivation shifts the right subderivation weight by
`t.level x + k.isES`. -/
@[simp, grind =] theorem measureAux_cut {k : CutKind} {x : ℕ} (hx : x ∉ Γ.dom)
    (dt : TypingDeriv B (Γ + Finsupp.single x M) t σ) (du : MultiTypingDeriv B Δ u M) (m : ℕ) :
    (TypingDeriv.cut (k := k) hx dt du).measureAux m =
      dt.measureAux m + du.measureAux (m + t.level x + k.isES) := by rfl

/-- Environment transport preserves `measureAux`. -/
@[simp, grind =] theorem measureAux_castEnv (h : Γ = Γ') (d : TypingDeriv B Γ t σ) (m : ℕ) :
    (d.castEnv h).measureAux m = d.measureAux m := by subst h; rfl

/-- Term transport preserves `measureAux`. -/
@[simp, grind =] theorem measureAux_castTerm (h : t = t') (d : TypingDeriv B Γ t σ) (m : ℕ) :
    (d.castTerm h).measureAux m = d.measureAux m := by subst h; rfl

/-- Type transport preserves `measureAux`. -/
@[simp, grind =] theorem measureAux_castType (h : σ = σ') (d : TypingDeriv B Γ t σ) (m : ℕ) :
    (d.castType h).measureAux m = d.measureAux m := by subst h; rfl

end TypingDeriv

namespace MultiTypingDeriv

variable {B : Type u} {Γ Γ' Δ : TypeEnv ℕ B} {t t' : Term} {σ : IType B} {M M' : MultiType B}

/-- Definitional unfolding of `MultiTypingDeriv.measure`. -/
@[simp, grind =] theorem measure_def (ds : MultiTypingDeriv B Γ t M) :
    ds.measure = ds.measureAux 1 := by rfl

/-- Weighted measure of the empty multi-type derivation is `(0, 0, 0)`. -/
@[simp, grind =] theorem measureAux_nil (t : Term) (m : ℕ) :
    (MultiTypingDeriv.nil (B := B) t).measureAux m = (0, 0, 0) := by rfl

/-- Weighted measure of a `cons` multi-type derivation adds head and tail measures pointwise. -/
@[simp, grind =] theorem measureAux_cons (d : TypingDeriv B Γ t σ)
    (ds : MultiTypingDeriv B Δ t M) (m : ℕ) :
    (MultiTypingDeriv.cons d ds).measureAux m = d.measureAux m + ds.measureAux m := by rfl

/-- Environment transport preserves multi-derivation `measureAux`. -/
@[simp, grind =] theorem measureAux_castEnv (h : Γ = Γ') (ds : MultiTypingDeriv B Γ t M) (m : ℕ) :
    (ds.castEnv h).measureAux m = ds.measureAux m := by subst h; rfl

/-- Term transport preserves multi-derivation `measureAux`. -/
@[simp, grind =] theorem measureAux_castTerm (h : t = t') (ds : MultiTypingDeriv B Γ t M) (m : ℕ) :
    (ds.castTerm h).measureAux m = ds.measureAux m := by subst h; rfl

/-- Multi-type transport preserves multi-derivation `measureAux`. -/
@[simp, grind =] theorem measureAux_castMultiType (h : M = M') (ds : MultiTypingDeriv B Γ t M)
    (m : ℕ) : (ds.castMultiType h).measureAux m = ds.measureAux m := by subst h; rfl

/-- Lifting a derivation to a singleton multi-derivation preserves `measureAux`. -/
@[simp, grind =] theorem measureAux_single (d : TypingDeriv B Γ t σ) (m : ℕ) :
    (MultiTypingDeriv.single d).measureAux m = d.measureAux m := by
  rw [single_def]; simp [Prod.ext_iff]

/-- Concatenation of multi-type derivations adds their weighted measures pointwise. -/
@[simp, grind =] theorem measureAux_append :
    ∀ {Γ₁ Γ₂ : TypeEnv ℕ B} {t : Term} {M₁ M₂ : MultiType B}
      (d₁ : MultiTypingDeriv B Γ₁ t M₁) (d₂ : MultiTypingDeriv B Γ₂ t M₂) (m : ℕ),
      (d₁.append d₂).measureAux m = d₁.measureAux m + d₂.measureAux m
  | _, _, _, _, _, .nil _, _, _ => by simp [Prod.ext_iff]
  | _, _, _, _, _, .cons d ds, d₂, m => by simp [measureAux_append ds d₂ m, add_assoc]

/-- Every multi-type derivation of the empty multi-type has zero weighted measure. -/
theorem measureAux_eq_zero_of_zero (ds : MultiTypingDeriv B Γ t 0) (m : ℕ) :
    ds.measureAux m = (0, 0, 0) := by
  generalize hM : (0 : MultiType B) = M at ds
  cases ds with
  | nil => rfl
  | cons _ _ => exact absurd hM Multiset.zero_ne_cons

end MultiTypingDeriv

mutual
  /-- The first component of the weighted measure of a single-type derivation equals its size. -/
  @[simp, grind =] theorem TypingDeriv.measureAux_fst {B : Type u} :
      ∀ {Γ : TypeEnv ℕ B} {t : Term} {σ : IType B}
        (d : TypingDeriv B Γ t σ) (m : ℕ), (d.measureAux m).1 = d.size
    | _, _, _, .ax _ _, _ => rfl
    | _, _, _, .abs _ d, m => by simp [TypingDeriv.measureAux_fst d m]
    | _, _, _, .app dt du, m => by
        simp [TypingDeriv.measureAux_fst dt m, MultiTypingDeriv.measureAux_fst du m]
    | _, _, _, .ans _ _, _ => rfl
    | _, _, _, .cut _ dt du, m => by
        simp [TypingDeriv.measureAux_fst dt m, MultiTypingDeriv.measureAux_fst du _]

  /-- The first component of the weighted measure of a multi-type derivation equals its size. -/
  @[simp, grind =] theorem MultiTypingDeriv.measureAux_fst {B : Type u} :
      ∀ {Γ : TypeEnv ℕ B} {t : Term} {M : MultiType B}
        (ds : MultiTypingDeriv B Γ t M) (m : ℕ), (ds.measureAux m).1 = ds.size
    | _, _, _, .nil _, _ => rfl
    | _, _, _, .cons d ds, m => by
        simp [TypingDeriv.measureAux_fst d m, MultiTypingDeriv.measureAux_fst ds m]
end

/-! ### Variable renaming on derivations -/

private theorem notMem_dom_rename_apply {B : Type u} {π : Equiv.Perm ℕ}
    {Γ : TypeEnv ℕ B} {x : ℕ} (hx : x ∉ Γ.dom) : π x ∉ (TypeEnv.rename π Γ).dom := by
  rw [TypeEnv.mem_dom_rename_iff, Equiv.symm_apply_apply]; exact hx

private theorem rename_add_single {B : Type u} (π : Equiv.Perm ℕ)
    (Γ : TypeEnv ℕ B) (x : ℕ) (M : MultiType B) :
    TypeEnv.rename π (Γ + Finsupp.single x M) =
      TypeEnv.rename π Γ + Finsupp.single (π x) M := by
  rw [TypeEnv.rename_add, TypeEnv.rename_single]

mutual
  /-- Action of a variable permutation `π` on a single-type derivation. -/
  def TypingDeriv.rename {B : Type u} (π : Equiv.Perm ℕ) :
      ∀ {Γ : TypeEnv ℕ B} {t : Term} {σ : IType B},
        TypingDeriv B Γ t σ → TypingDeriv B (TypeEnv.rename π Γ) (t.perm π) σ
    | _, _, _, .ax x σ =>
        ((TypingDeriv.ax (π x) σ).castEnv
          (TypeEnv.rename_single π x ({σ} : MultiType B)).symm).castTerm (Term.perm_var π x).symm
    | _, _, _, .abs (Γ := Γ) (x := x) (M := M) (t := t) hx d =>
        (TypingDeriv.abs (notMem_dom_rename_apply hx)
          ((d.rename π).castEnv (rename_add_single π Γ x M))).castTerm (Term.perm_lam π x t).symm
    | _, _, _, .app (Γ := Γ) (Δ := Δ) (t := t) (u := u) dt du =>
        ((TypingDeriv.app (dt.rename π) (du.rename π)).castEnv
          (TypeEnv.rename_add π Γ Δ).symm).castTerm (Term.perm_app π t u).symm
    | _, _, _, .ans x t =>
        ((TypingDeriv.ans (B := B) (π x) (t.perm π)).castEnv
          (TypeEnv.rename_zero π).symm).castTerm (Term.perm_lam π x t).symm
    | _, _, _, .cut (k := k) (Γ := Γ) (Δ := Δ) (t := t) (u := u) (x := x) (M := M) hx dt du =>
        ((TypingDeriv.cut (k := k) (notMem_dom_rename_apply hx)
          ((dt.rename π).castEnv (rename_add_single π Γ x M)) (du.rename π)).castEnv
          (TypeEnv.rename_add π Γ Δ).symm).castTerm (Term.perm_cut π k t x u).symm

  /-- Action of a variable permutation `π` on a multi-type derivation. -/
  def MultiTypingDeriv.rename {B : Type u} (π : Equiv.Perm ℕ) :
      ∀ {Γ : TypeEnv ℕ B} {t : Term} {M : MultiType B},
        MultiTypingDeriv B Γ t M → MultiTypingDeriv B (TypeEnv.rename π Γ) (t.perm π) M
    | _, _, _, .nil t =>
        (MultiTypingDeriv.nil (B := B) (t.perm π)).castEnv (TypeEnv.rename_zero π).symm
    | _, _, _, .cons (Γ := Γ) (Δ := Δ) d ds =>
        (MultiTypingDeriv.cons (d.rename π) (ds.rename π)).castEnv
          (TypeEnv.rename_add π Γ Δ).symm
end

/-- Unfolding of `TypingDeriv.rename` on the `(ax)` constructor. -/
@[simp] theorem TypingDeriv.rename_ax {B : Type u} (π : Equiv.Perm ℕ) (x : ℕ) (σ : IType B) :
    (TypingDeriv.ax x σ).rename π =
      ((TypingDeriv.ax (π x) σ).castEnv
        (TypeEnv.rename_single π x ({σ} : MultiType B)).symm).castTerm
        (Term.perm_var π x).symm := by
  rfl

/-- Unfolding of `TypingDeriv.rename` on the `(abs)` constructor. -/
@[simp] theorem TypingDeriv.rename_abs {B : Type u} (π : Equiv.Perm ℕ)
    {Γ : TypeEnv ℕ B} {x : ℕ} {M : MultiType B} {t : Term} {σ : IType B}
    (hx : x ∉ Γ.dom) (d : TypingDeriv B (Γ + Finsupp.single x M) t σ) :
    (TypingDeriv.abs hx d).rename π =
      (TypingDeriv.abs (by simpa [TypeEnv.mem_dom_rename_iff] using hx)
        ((d.rename π).castEnv (by rw [TypeEnv.rename_add, TypeEnv.rename_single]))).castTerm
        (Term.perm_lam π x t).symm := by
  rfl

/-- Unfolding of `TypingDeriv.rename` on the `(app)` constructor. -/
@[simp] theorem TypingDeriv.rename_app {B : Type u} (π : Equiv.Perm ℕ)
    {Γ Δ : TypeEnv ℕ B} {t u : Term} {M : MultiType B} {σ : IType B}
    (dt : TypingDeriv B Γ t (.arrow M σ)) (du : MultiTypingDeriv B Δ u M) :
    (TypingDeriv.app dt du).rename π =
      ((TypingDeriv.app (dt.rename π) (du.rename π)).castEnv
        (TypeEnv.rename_add π Γ Δ).symm).castTerm (Term.perm_app π t u).symm := by
  rfl

/-- Unfolding of `TypingDeriv.rename` on the `(ans)` constructor. -/
@[simp] theorem TypingDeriv.rename_ans {B : Type u} (π : Equiv.Perm ℕ) (x : ℕ) (t : Term) :
    (TypingDeriv.ans (B := B) x t).rename π =
      ((TypingDeriv.ans (B := B) (π x) (t.perm π)).castEnv
        (TypeEnv.rename_zero π).symm).castTerm (Term.perm_lam π x t).symm := by
  rfl

/-- Unfolding of `TypingDeriv.rename` on the `(cut)` constructor. -/
@[simp] theorem TypingDeriv.rename_cut {B : Type u} (π : Equiv.Perm ℕ)
    {k : CutKind} {Γ Δ : TypeEnv ℕ B} {t u : Term} {x : ℕ} {M : MultiType B} {σ : IType B}
    (hx : x ∉ Γ.dom) (dt : TypingDeriv B (Γ + Finsupp.single x M) t σ)
    (du : MultiTypingDeriv B Δ u M) :
    (TypingDeriv.cut (k := k) hx dt du).rename π =
      ((TypingDeriv.cut (k := k) (by simpa [TypeEnv.mem_dom_rename_iff] using hx)
        ((dt.rename π).castEnv (by rw [TypeEnv.rename_add, TypeEnv.rename_single]))
        (du.rename π)).castEnv
        (TypeEnv.rename_add π Γ Δ).symm).castTerm (Term.perm_cut π k t x u).symm := by
  rfl

/-- Unfolding of `MultiTypingDeriv.rename` on the empty derivation `nil`. -/
@[simp] theorem MultiTypingDeriv.rename_nil {B : Type u} (π : Equiv.Perm ℕ) (t : Term) :
    (MultiTypingDeriv.nil (B := B) t).rename π =
      (MultiTypingDeriv.nil (B := B) (t.perm π)).castEnv (TypeEnv.rename_zero π).symm := by
  rfl

/-- Unfolding of `MultiTypingDeriv.rename` on the `cons` constructor. -/
@[simp] theorem MultiTypingDeriv.rename_cons {B : Type u} (π : Equiv.Perm ℕ)
    {Γ Δ : TypeEnv ℕ B} {t : Term} {σ : IType B} {M : MultiType B}
    (d : TypingDeriv B Γ t σ) (ds : MultiTypingDeriv B Δ t M) :
    (MultiTypingDeriv.cons d ds).rename π =
      (MultiTypingDeriv.cons (d.rename π) (ds.rename π)).castEnv
        (TypeEnv.rename_add π Γ Δ).symm := by
  rfl

mutual
  /-- Variable permutation renaming preserves the size of a single-type derivation. -/
  @[simp, grind =] theorem TypingDeriv.size_rename {B : Type u} (π : Equiv.Perm ℕ) :
      ∀ {Γ : TypeEnv ℕ B} {t : Term} {σ : IType B} (d : TypingDeriv B Γ t σ),
        (d.rename π).size = d.size
    | _, _, _, .ax _ _ => by simp [TypingDeriv.rename]
    | _, _, _, .abs _ d => by simp [TypingDeriv.rename, TypingDeriv.size_rename π d]
    | _, _, _, .app dt du => by
        simp [TypingDeriv.rename, TypingDeriv.size_rename π dt, MultiTypingDeriv.size_rename π du]
    | _, _, _, .ans _ _ => by simp [TypingDeriv.rename]
    | _, _, _, .cut _ dt du => by
        simp [TypingDeriv.rename, TypingDeriv.size_rename π dt, MultiTypingDeriv.size_rename π du]

  /-- Variable permutation renaming preserves the size of a multi-type derivation. -/
  @[simp, grind =] theorem MultiTypingDeriv.size_rename {B : Type u} (π : Equiv.Perm ℕ) :
      ∀ {Γ : TypeEnv ℕ B} {t : Term} {M : MultiType B} (ds : MultiTypingDeriv B Γ t M),
        (ds.rename π).size = ds.size
    | _, _, _, .nil _ => by simp [MultiTypingDeriv.rename]
    | _, _, _, .cons d ds => by
        simp [MultiTypingDeriv.rename, TypingDeriv.size_rename π d,
          MultiTypingDeriv.size_rename π ds]
end

mutual
  /-- Variable permutation renaming preserves the weighted measure of a single-type derivation. -/
  @[simp, grind =] theorem TypingDeriv.measureAux_rename {B : Type u} (π : Equiv.Perm ℕ) :
      ∀ {Γ : TypeEnv ℕ B} {t : Term} {σ : IType B} (d : TypingDeriv B Γ t σ) (m : ℕ),
        (d.rename π).measureAux m = d.measureAux m
    | _, _, _, .ax _ _, _ => by simp [TypingDeriv.rename]
    | _, _, _, .abs _ d, m => by simp [TypingDeriv.rename, TypingDeriv.measureAux_rename π d m]
    | _, _, _, .app dt du, m => by
        simp [TypingDeriv.rename, TypingDeriv.measureAux_rename π dt m,
          MultiTypingDeriv.measureAux_rename π du m]
    | _, _, _, .ans _ _, _ => by simp [TypingDeriv.rename]
    | _, _, _, .cut (t := t) (x := x) _ dt du, m => by
        simp [TypingDeriv.rename, Term.level_perm π x t,
          TypingDeriv.measureAux_rename π dt m, MultiTypingDeriv.measureAux_rename π du _]

  /-- Variable permutation renaming preserves the weighted measure of a multi-type derivation. -/
  @[simp, grind =] theorem MultiTypingDeriv.measureAux_rename {B : Type u} (π : Equiv.Perm ℕ) :
      ∀ {Γ : TypeEnv ℕ B} {t : Term} {M : MultiType B} (ds : MultiTypingDeriv B Γ t M) (m : ℕ),
        (ds.rename π).measureAux m = ds.measureAux m
    | _, _, _, .nil _, _ => by simp [MultiTypingDeriv.rename]
    | _, _, _, .cons d ds, m => by
        simp [MultiTypingDeriv.rename, TypingDeriv.measureAux_rename π d m,
          MultiTypingDeriv.measureAux_rename π ds m]
end

/-- Swapping two variable names throughout a single-type derivation. -/
def TypingDeriv.swapVar {B : Type u} (x y : ℕ) {Γ : TypeEnv ℕ B} {t : Term} {σ : IType B}
    (d : TypingDeriv B Γ t σ) :
    TypingDeriv B (TypeEnv.rename (Equiv.swap x y) Γ) (t.swapVar x y) σ :=
  (d.rename (Equiv.swap x y)).castTerm (Term.swapVar_def x y t).symm

/-- Definitional unfolding of `TypingDeriv.swapVar`. -/
theorem TypingDeriv.swapVar_def {B : Type u} (x y : ℕ) {Γ : TypeEnv ℕ B} {t : Term} {σ : IType B}
    (d : TypingDeriv B Γ t σ) :
    d.swapVar x y = (d.rename (Equiv.swap x y)).castTerm (Term.swapVar_def x y t).symm := by rfl

/-- Swapping two variable names throughout a multi-type derivation. -/
def MultiTypingDeriv.swapVar {B : Type u} (x y : ℕ) {Γ : TypeEnv ℕ B} {t : Term} {M : MultiType B}
    (ds : MultiTypingDeriv B Γ t M) :
    MultiTypingDeriv B (TypeEnv.rename (Equiv.swap x y) Γ) (t.swapVar x y) M :=
  (ds.rename (Equiv.swap x y)).castTerm (Term.swapVar_def x y t).symm

/-- Definitional unfolding of `MultiTypingDeriv.swapVar`. -/
theorem MultiTypingDeriv.swapVar_def {B : Type u} (x y : ℕ) {Γ : TypeEnv ℕ B} {t : Term}
    {M : MultiType B} (ds : MultiTypingDeriv B Γ t M) :
    ds.swapVar x y = (ds.rename (Equiv.swap x y)).castTerm (Term.swapVar_def x y t).symm := by rfl

/-- Variable swapping preserves the size of a single-type derivation. -/
@[simp, grind =] theorem TypingDeriv.size_swapVar {B : Type u} (x y : ℕ) {Γ : TypeEnv ℕ B}
    {t : Term} {σ : IType B} (d : TypingDeriv B Γ t σ) :
    (d.swapVar x y).size = d.size := by rw [swapVar_def]; simp

/-- Variable swapping preserves the size of a multi-type derivation. -/
@[simp, grind =] theorem MultiTypingDeriv.size_swapVar {B : Type u} (x y : ℕ) {Γ : TypeEnv ℕ B}
    {t : Term} {M : MultiType B} (ds : MultiTypingDeriv B Γ t M) :
    (ds.swapVar x y).size = ds.size := by rw [swapVar_def]; simp

/-- Variable swapping preserves the weighted measure of a single-type derivation. -/
@[simp, grind =] theorem TypingDeriv.measureAux_swapVar {B : Type u} (x y : ℕ) {Γ : TypeEnv ℕ B}
    {t : Term} {σ : IType B} (d : TypingDeriv B Γ t σ) (m : ℕ) :
    (d.swapVar x y).measureAux m = d.measureAux m := by rw [swapVar_def]; simp

/-- Variable swapping preserves the weighted measure of a multi-type derivation. -/
@[simp, grind =] theorem MultiTypingDeriv.measureAux_swapVar {B : Type u} (x y : ℕ)
    {Γ : TypeEnv ℕ B} {t : Term} {M : MultiType B} (ds : MultiTypingDeriv B Γ t M) (m : ℕ) :
    (ds.swapVar x y).measureAux m = ds.measureAux m := by rw [swapVar_def]; simp

/-- Variable permutation preserves single-type judgment derivability. -/
theorem IsTypableWith.rename {B : Type u} (π : Equiv.Perm ℕ) {Γ : TypeEnv ℕ B} {t : Term}
    {σ : IType B} (h : IsTypableWith B Γ t σ) :
    IsTypableWith B (TypeEnv.rename π Γ) (t.perm π) σ := h.elim fun d ↦ ⟨d.rename π⟩

/-- Variable permutation preserves multi-type judgment derivability. -/
theorem IsMultiTypableWith.rename {B : Type u} (π : Equiv.Perm ℕ) {Γ : TypeEnv ℕ B} {t : Term}
    {M : MultiType B} (h : IsMultiTypableWith B Γ t M) :
    IsMultiTypableWith B (TypeEnv.rename π Γ) (t.perm π) M := h.elim fun ds ↦ ⟨ds.rename π⟩

/-- Variable permutation preserves term typability. -/
theorem IsTypable.rename {B : Type u} (π : Equiv.Perm ℕ) {t : Term} (h : IsTypable B t) :
    IsTypable B (t.perm π) := by
  rcases h with ⟨Γ, σ, ⟨d⟩⟩; exact ⟨TypeEnv.rename π Γ, σ, ⟨d.rename π⟩⟩

/-- A permuted term is typable if and only if the original term is typable. -/
theorem isTypable_perm_iff {B : Type u} (π : Equiv.Perm ℕ) (t : Term) :
    IsTypable B (t.perm π) ↔ IsTypable B t := by
  constructor
  · intro h
    have h' := h.rename π⁻¹
    rwa [Term.perm_comp, inv_mul_cancel, Term.perm_id] at h'
  · exact IsTypable.rename π

/-! ### Non-vacuity and concrete derivation witnesses -/

/-- Every variable admits a typing derivation of size `0` and measure `(0, 0, 1)`. -/
theorem exists_typingDeriv_var (B : Type u) (x : ℕ) (σ : IType B) :
    ∃ d : TypingDeriv B (Finsupp.single x ({σ} : MultiType B)) (.var x) σ,
      d.size = 0 ∧ d.measure = (0, 0, 1) :=
  ⟨TypingDeriv.ax x σ, rfl, rfl⟩

/-- The identity abstraction `λ0. 0` admits an answer-type derivation of size `1` and measure
`(1, 1, 0)`. -/
theorem exists_typingDeriv_id_ans (B : Type u) :
    ∃ d : TypingDeriv B 0 Term.idTerm .ans, d.size = 1 ∧ d.measure = (1, 1, 0) :=
  ⟨(TypingDeriv.ans 0 (.var 0)).castTerm Term.idTerm_def.symm, by simp, by simp⟩

/-- For every intersection type `σ`, the identity abstraction `λ0. 0` admits an arrow-type
derivation `0 ⊢ λ0. 0 : {σ} → σ` of size `1` and measure `(1, 1, 1)`. -/
theorem exists_typingDeriv_id_arrow (B : Type u) (σ : IType B) :
    ∃ d : TypingDeriv B 0 Term.idTerm (.arrow ({σ} : MultiType B) σ),
      d.size = 1 ∧ d.measure = (1, 1, 1) := by
  have hx : (0 : ℕ) ∉ TypeEnv.dom (0 : TypeEnv ℕ B) := by simp
  let d0 := (TypingDeriv.ax 0 σ).castEnv (zero_add (Finsupp.single 0 ({σ} : MultiType B))).symm
  exact ⟨(TypingDeriv.abs hx d0).castTerm Term.idTerm_def.symm, by simp [d0], by simp [d0]⟩

/-- Concrete derivation witness for the explicit-substitution term `0 [0 / 1 2]` under any
type `σ`, having size `1` and weighted measure `(1, 2, 3)`. -/
theorem exists_typingDeriv_esub_app (B : Type u) (σ : IType B) :
    ∃ d : TypingDeriv B
        (Finsupp.single 1 ({IType.arrow ({σ} : MultiType B) σ} : MultiType B) +
          Finsupp.single 2 ({σ} : MultiType B))
        (Term.esub (.var 0) 0 (.app (.var 1) (.var 2))) σ,
      d.size = 1 ∧ d.measure = (1, 2, 3) := by
  have hx : (0 : ℕ) ∉ TypeEnv.dom (0 : TypeEnv ℕ B) := by simp
  let dt := (TypingDeriv.ax 0 σ).castEnv (zero_add (Finsupp.single 0 ({σ} : MultiType B))).symm
  let duApp := TypingDeriv.app (TypingDeriv.ax 1 (.arrow ({σ} : MultiType B) σ))
    (MultiTypingDeriv.single (TypingDeriv.ax 2 σ))
  let d := (TypingDeriv.cut (k := .esub) hx dt (MultiTypingDeriv.single duApp)).castEnv (zero_add _)
  exact ⟨d, by simp [d, dt, duApp], by simp [d, dt, duApp]⟩

/-- Concrete derivation witness for the reduced explicit-substitution term
`((3 4) [3 / 1]) [4 / 2]` under any type `σ`, having size `1` and weighted measure `(1, 1, 4)`. -/
theorem exists_typingDeriv_esub_app_reduced (B : Type u) (σ : IType B) :
    ∃ d : TypingDeriv B
        (Finsupp.single 1 ({IType.arrow ({σ} : MultiType B) σ} : MultiType B) +
          Finsupp.single 2 ({σ} : MultiType B))
        (Term.esub (Term.esub (.app (.var 3) (.var 4)) 3 (.var 1)) 4 (.var 2)) σ,
      d.size = 1 ∧ d.measure = (1, 1, 4) := by
  have h3not4 : (3 : ℕ) ∉ TypeEnv.dom (Finsupp.single 4 ({σ} : MultiType B)) := fun h ↦ by
    have := Finset.mem_singleton.mp (TypeEnv.dom_single_subset 4 ({σ} : MultiType B) h); omega
  have h4not1 :
      (4 : ℕ) ∉ TypeEnv.dom
        (Finsupp.single 1 ({IType.arrow ({σ} : MultiType B) σ} : MultiType B)) := fun h ↦ by
    have := Finset.mem_singleton.mp
      (TypeEnv.dom_single_subset 1 ({IType.arrow ({σ} : MultiType B) σ} : MultiType B) h); omega
  let dApp := (TypingDeriv.app (TypingDeriv.ax 3 (.arrow ({σ} : MultiType B) σ))
    (MultiTypingDeriv.single (TypingDeriv.ax 4 σ))).castEnv (add_comm _ _)
  let dInner := (TypingDeriv.cut (k := .esub) h3not4 dApp
    (MultiTypingDeriv.single (TypingDeriv.ax 1 (.arrow ({σ} : MultiType B) σ)))).castEnv
    (add_comm _ _)
  let dOuter := TypingDeriv.cut (k := .esub) h4not1 dInner
    (MultiTypingDeriv.single (TypingDeriv.ax 2 σ))
  exact ⟨dOuter, by simp [dOuter, dInner, dApp], by simp [dOuter, dInner, dApp]⟩

/-- No variable is typable in the empty typing environment. -/
theorem not_isTypableWith_var_zero_env (B : Type u) (x : ℕ) (σ : IType B) :
    ¬ IsTypableWith B 0 (.var x) σ := by
  rintro ⟨d⟩
  generalize hΓ : (0 : TypeEnv ℕ B) = Γ at d
  generalize ht : Term.var x = t at d
  cases d with
  | ax y =>
    have hx : (Finsupp.single y ({σ} : MultiType B) : TypeEnv ℕ B) y = 0 := by
      rw [← hΓ]; rfl
    simp at hx
  | _ => cases ht

private theorem multiTypingDeriv_var_env {B : Type u} :
    ∀ {Γ : TypeEnv ℕ B} {t : Term} {M : MultiType B},
      MultiTypingDeriv B Γ t M → ∀ {x : ℕ}, t = .var x → Γ = Finsupp.single x M
  | _, _, _, .nil _, _, _ => by simp
  | _, _, _, .cons d ds, x, ht => by
    have hΓ₂ := multiTypingDeriv_var_env ds ht
    subst ht
    generalize ht' : Term.var x = t' at d
    cases d with
    | ax y => cases ht'; rw [hΓ₂, ← Finsupp.single_add]; rfl
    | _ => cases ht'

private theorem multiTypingDeriv_cons_split {B : Type u} :
    ∀ {Γ : TypeEnv ℕ B} {t : Term} {M : MultiType B}
      (_ds : MultiTypingDeriv B Γ t M) {τ : IType B} {N : MultiType B},
      M = τ ::ₘ N →
      ∃ (Γ₁ Γ₂ : TypeEnv ℕ B),
        Nonempty (TypingDeriv B Γ₁ t τ) ∧ Nonempty (MultiTypingDeriv B Γ₂ t N)
  | _, _, _, .nil _, _, _, h => absurd h Multiset.zero_ne_cons
  | _, _, _, .cons (Γ := Γ₁) (Δ := Γ₂) (σ := σ') (M := M') d ds', τ, N, h => by
    classical
    by_cases hστ : σ' = τ
    · subst hστ; have hMN := (Multiset.cons_inj_right _).mp h; subst hMN
      exact ⟨Γ₁, Γ₂, ⟨d⟩, ⟨ds'⟩⟩
    · have hτmem : τ ∈ σ' ::ₘ M' := by rw [h]; exact Multiset.mem_cons_self τ N
      have hτM' := (Multiset.mem_cons.mp hτmem).resolve_left (Ne.symm hστ)
      rcases Multiset.exists_cons_of_mem hτM' with ⟨M'', hM'⟩
      have hN : N = σ' ::ₘ M'' := by
        have h' : τ ::ₘ N = τ ::ₘ (σ' ::ₘ M'') := by rw [← h, hM', Multiset.cons_swap]
        exact (Multiset.cons_inj_right τ).mp h'
      rcases multiTypingDeriv_cons_split ds' hM' with ⟨Δ₁, Δ₂, ⟨dτ⟩, ⟨ds''⟩⟩
      exact ⟨Δ₁, Γ₁ + Δ₂, ⟨dτ⟩, ⟨(MultiTypingDeriv.cons d ds'').castMultiType hN.symm⟩⟩

private theorem selfApp_abs_inv {B : Type u} {Γ : TypeEnv ℕ B} {M : MultiType B} {σ : IType B}
    (d : TypingDeriv B Γ (.lam 0 (.app (.var 0) (.var 0))) (.arrow M σ)) :
    ∃ N : MultiType B, M = (IType.arrow N σ) ::ₘ N := by
  generalize ht : Term.lam 0 (.app (.var 0) (.var 0)) = t at d
  generalize hT : IType.arrow M σ = τ at d
  cases d with
  | ans _ _ => exact absurd hT IType.arrow_ne_ans
  | abs hx dApp =>
    cases ht
    rcases IType.arrow_inj.mp hT with ⟨rfl, rfl⟩
    generalize hEnv : Γ + Finsupp.single 0 M = Γ₀ at dApp
    generalize hApp : Term.app (.var 0) (.var 0) = tApp at dApp
    cases dApp with
    | @app Γ₁ Γ₂ _ _ N _ dt du =>
      cases hApp
      have hΓ₂ : Γ₂ = Finsupp.single 0 N := multiTypingDeriv_var_env du rfl
      generalize hv : Term.var 0 = tv at dt
      generalize hT' : IType.arrow N σ = τ' at dt
      cases dt with
      | ax y =>
        cases hv; subst hT'
        have h0 := congrArg (fun E : TypeEnv ℕ B ↦ E 0) hEnv
        have hΓ0 : Γ 0 = 0 := by
          by_contra hne; exact hx (TypeEnv.mem_dom_iff.mpr hne)
        rw [hΓ₂, Finsupp.add_apply, Finsupp.add_apply, hΓ0, zero_add,
          Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_same] at h0
        exact ⟨N, h0⟩
      | _ => cases hv
    | _ => cases hApp
  | _ => cases ht

private theorem not_selfApp_pair {B : Type u} :
    ∀ (n : ℕ) {Γ Δ : TypeEnv ℕ B} {M : MultiType B} {σ : IType B},
      (M.map IType.size).sum < n →
      TypingDeriv B Γ (.lam 0 (.app (.var 0) (.var 0))) (.arrow M σ) →
      MultiTypingDeriv B Δ (.lam 0 (.app (.var 0) (.var 0))) M →
      False
  | 0, _, _, _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | n + 1, _, _, _, σ, hlt, dt, du => by
    rcases selfApp_abs_inv dt with ⟨N, hM⟩
    rcases multiTypingDeriv_cons_split du hM with ⟨Δ₁, Δ₂, ⟨dt'⟩, ⟨du'⟩⟩
    have hpos : 0 < (IType.arrow N σ).size := IType.size_pos _
    have hlt' : (N.map IType.size).sum < n := by
      rw [hM, Multiset.map_cons, Multiset.sum_cons] at hlt; omega
    exact not_selfApp_pair n hlt' dt' du'

/-- The diverging self-application term `(λ0. 0 0) (λ0. 0 0)` is untypable for every ground
type `B`. -/
theorem not_isTypable_omega (B : Type u) :
    ¬ IsTypable B (.app (.lam 0 (.app (.var 0) (.var 0)))
      (.lam 0 (.app (.var 0) (.var 0)))) := by
  rintro ⟨Γ, σ, ⟨d⟩⟩
  generalize ht : Term.app (.lam 0 (.app (.var 0) (.var 0)))
      (.lam 0 (.app (.var 0) (.var 0))) = t at d
  cases d with
  | @app _ _ _ _ M _ dt du =>
    cases ht
    exact not_selfApp_pair ((M.map IType.size).sum + 1) (Nat.lt_succ_self _) dt du
  | _ => cases ht

end NodeReplication
