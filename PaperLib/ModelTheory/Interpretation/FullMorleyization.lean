module

public import PaperLib.ModelTheory.Stability.Categoricity.Spectrum

/-!
# Full First-Order Morleyization and Exact Model Reconstruction

This module develops the full first-order Morleyization $L^*$ (`FirstOrder.Language.fullMorleyize`)
of an arbitrary first-order language $L$, the canonical $L^*$-expansion $M^*$
(`FirstOrder.Language.foMorleyStructure`) of any $L$-structure $M$, the syntactic back-translation
(`FirstOrder.Language.BoundedFormula.foMorleyUnfold`) of bounded $L^*$-formulas to bounded
$L$-formulas, the canonical Morleyized theory $T^*$ (`FirstOrder.Language.Theory.foMorleyTheory`),
exact reconstruction of $L$-models of $T$ from nonempty $L^*$-models of $T^*$
(`FirstOrder.Language.Theory.foMorleyReconstruct`), and preservation of the cardinal isomorphism
spectrum $I(T^*, \kappa) = I(T, \kappa)$ across all cardinals $\kappa$.

## Main declarations

- `FirstOrder.Language.fullMorleyize`, `FirstOrder.Language.instIsRelationalFullMorleyize`,
  `FirstOrder.Language.instCountableSymbolsFullMorleyize`: the purely relational language $L^*$ with
  no function symbols and one $n$-ary relation symbol for every parameter-free bounded $L$-formula
  of arity $n$, preserving symbol countability.
- `FirstOrder.Language.foMorleyStructure`, `FirstOrder.Language.Equiv.foMorleyEquiv`,
  `FirstOrder.Language.Equiv.ofFoMorleyEquiv`: canonical $L^*$-expansion of any $L$-structure and
  mutually inverse bijections between $L$-isomorphisms and $L^*$-isomorphisms of canonical
  Morleyizations.
- `FirstOrder.Language.foMorleyTermVar`, `FirstOrder.Language.foMorleyTermToL`,
  `FirstOrder.Language.BoundedFormula.relabelEmpty`,
  `FirstOrder.Language.BoundedFormula.foMorleyUnfold`,
  `FirstOrder.Language.BoundedFormula.realize_foMorleyUnfold`,
  `FirstOrder.Language.Sentence.realize_foMorleyUnfold`: variable extraction on $L^*$-terms and
  syntactic back-translation from $L^*$ to $L$ with exact realization equivalence in $M^*$.
- `FirstOrder.Language.Theory.foMorleyTheory`,
  `FirstOrder.Language.Theory.existsUnique_funGraph_of_model_foMorleyTheory`,
  `FirstOrder.Language.Theory.foMorleyReconstruct`,
  `FirstOrder.Language.Theory.foMorleyStructure_foMorleyReconstruct`,
  `FirstOrder.Language.Theory.model_foMorleyReconstruct`: the canonical Morleyized theory $T^*$ and
  exact reconstruction of an $L$-model of $T$ whose canonical Morleyization equals any given
  nonempty model of $T^*$.
- `FirstOrder.Language.Theory.carrierModelEquivFoMorley`,
  `FirstOrder.Language.Theory.carrierModelClassesEquivFoMorley`,
  `FirstOrder.Language.Theory.isomorphismSpectrum_foMorleyTheory`: fixed-carrier model and
  isomorphism-class bijections between $T$ and $T^*$, and cardinal isomorphism-spectrum invariance
  $I(T^*, \kappa) = I(T, \kappa)$.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language.Theory
  (CarrierModel CarrierModelClasses carrierModelIsoSetoid isomorphismSpectrum
    isomorphismSpectrum_def isomorphismSpectrum_empty_propFlagLanguage_aleph0 propFlagLanguage)

universe u v w w'

namespace FirstOrder.Language

/-! ### Full First-Order Morleyization and Canonical Expansion -/

section FullMorleyize

variable {L : Language.{u, v}}

/-- The **full first-order Morleyization** $L^*$ of a language $L$: a purely relational language
with no function symbols and with one $n$-ary relation symbol $R_\varphi$ for each parameter-free
first-order bounded $L$-formula $\varphi$ of arity $n$. -/
def fullMorleyize (L : Language.{u, v}) : Language.{0, max u v} where
  Functions _ := Empty
  Relations n := L.BoundedFormula Empty n

@[simp, grind =]
theorem fullMorleyize_functions (L : Language.{u, v}) (n : ℕ) :
    (fullMorleyize L).Functions n = Empty := rfl

@[simp, grind =]
theorem fullMorleyize_relations (L : Language.{u, v}) (n : ℕ) :
    (fullMorleyize L).Relations n = L.BoundedFormula Empty n := rfl

/-- The full first-order Morleyization `fullMorleyize L` is purely relational. -/
instance instIsRelationalFullMorleyize (L : Language.{u, v}) : (fullMorleyize L).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- When `L` has countably many symbols, the full first-order Morleyization `fullMorleyize L` also
has countably many symbols. -/
instance instCountableSymbolsFullMorleyize (L : Language.{u, v}) [Countable L.Symbols] :
    Countable (fullMorleyize L).Symbols := by
  change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n : ℕ, L.BoundedFormula Empty n))
  infer_instance

/-- Canonical $L^*$-structure on an $L$-structure $M$, interpreting each $n$-ary relation symbol
$\varphi : L.\mathrm{BoundedFormula}\;\mathrm{Empty}\;n$ as the $n$-ary relation defined by
$\varphi$ in $M$. -/
@[instance_reducible]
def foMorleyStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (fullMorleyize L).Structure M where
  funMap f _ := Empty.elim f
  RelMap φ xs := φ.Realize Empty.elim xs

@[simp, grind =]
theorem foMorleyStructure_relMap {M : Type w} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty n) (xs : Fin n → M) :
    @Structure.RelMap (fullMorleyize L) M (foMorleyStructure L M) n φ xs ↔
      φ.Realize Empty.elim xs := Iff.rfl

/-- Lift an $L$-isomorphism $e : M \simeq[L] N$ to an $L^*$-isomorphism between the canonical
Morleyizations `foMorleyStructure L M` and `foMorleyStructure L N`. -/
def Equiv.foMorleyEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) :
    @Language.Equiv (fullMorleyize L) M N (foMorleyStructure L M) (foMorleyStructure L N) :=
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  let _ : (fullMorleyize L).Structure N := foMorleyStructure L N
  { toEquiv := e.toEquiv
    map_fun' := fun f _ ↦ Empty.elim f
    map_rel' := fun {_} φ xs ↦ by
      change φ.Realize Empty.elim (e ∘ xs) ↔ φ.Realize Empty.elim xs
      have hcomp : (e ∘ Empty.elim : Empty → N) = Empty.elim := funext fun x ↦ Empty.elim x
      simpa only [hcomp] using
        StrongHomClass.realize_boundedFormula e φ (v := Empty.elim) (xs := xs) }

/-- Underlying bijection of `Equiv.foMorleyEquiv e`. -/
theorem Equiv.foMorleyEquiv_toEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) :
    @Language.Equiv.toEquiv (fullMorleyize L) M N (foMorleyStructure L M) (foMorleyStructure L N)
      e.foMorleyEquiv = e.toEquiv := rfl

/-- Atomic function-graph formula $f(x_0, \dots, x_{n-1}) = x_n$ as a bounded $L$-formula in
`n + 1` bound variables. -/
def funGraphBoundedFormula {n : ℕ} (f : L.Functions n) : L.BoundedFormula Empty (n + 1) :=
  BoundedFormula.equal
    (Term.func f (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc)))
    (Term.var (Sum.inr (Fin.last n)))

theorem funGraphBoundedFormula_def {n : ℕ} (f : L.Functions n) :
    funGraphBoundedFormula f =
      BoundedFormula.equal
        (Term.func f (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc)))
        (Term.var (Sum.inr (Fin.last n))) := rfl

@[simp, grind =]
theorem realize_funGraphBoundedFormula {M : Type w} [L.Structure M] {n : ℕ}
    (f : L.Functions n) (xs : Fin n → M) (y : M) :
    (funGraphBoundedFormula f).Realize Empty.elim (Fin.snoc xs y) ↔
      Structure.funMap f xs = y := by
  simp only [funGraphBoundedFormula, BoundedFormula.Realize, Term.realize_func, Term.realize_var,
    Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]

/-- Atomic relation formula $R(x_0, \dots, x_{n-1})$ as a bounded $L$-formula in `n` bound
variables. -/
def relAtomicBoundedFormula {n : ℕ} (R : L.Relations n) : L.BoundedFormula Empty n :=
  BoundedFormula.rel R (fun i : Fin n ↦ Term.var (Sum.inr i))

theorem relAtomicBoundedFormula_def {n : ℕ} (R : L.Relations n) :
    relAtomicBoundedFormula R =
      BoundedFormula.rel R (fun i : Fin n ↦ Term.var (Sum.inr i)) := rfl

@[simp, grind =]
theorem realize_relAtomicBoundedFormula {M : Type w} [L.Structure M] {n : ℕ}
    (R : L.Relations n) (xs : Fin n → M) :
    (relAtomicBoundedFormula R).Realize Empty.elim xs ↔ Structure.RelMap R xs := by
  simp only [relAtomicBoundedFormula, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]

/-- Recover an $L$-isomorphism $M \simeq[L] N$ from an $L^*$-isomorphism between the canonical
Morleyizations `foMorleyStructure L M` and `foMorleyStructure L N`. -/
def Equiv.ofFoMorleyEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : @Language.Equiv (fullMorleyize L) M N (foMorleyStructure L M) (foMorleyStructure L N)) :
    M ≃[L] N :=
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  let _ : (fullMorleyize L).Structure N := foMorleyStructure L N
  { toEquiv := e.toEquiv
    map_fun' := fun {_} f xs ↦ by
      have hrel := e.map_rel' (funGraphBoundedFormula f) (Fin.snoc xs (Structure.funMap f xs))
      have hcomp : (e.toEquiv ∘ Fin.snoc xs (Structure.funMap f xs)) =
          Fin.snoc (e.toEquiv ∘ xs) (e.toEquiv (Structure.funMap f xs)) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      rw [foMorleyStructure_relMap, foMorleyStructure_relMap] at hrel
      change (funGraphBoundedFormula f).Realize Empty.elim
          (e.toEquiv ∘ Fin.snoc xs (Structure.funMap f xs)) ↔ _ at hrel
      rw [hcomp] at hrel
      exact ((realize_funGraphBoundedFormula f _ _).mp
        (hrel.mpr ((realize_funGraphBoundedFormula f xs _).mpr rfl))).symm
    map_rel' := fun {_} R xs ↦ by
      have hrel := e.map_rel' (relAtomicBoundedFormula R) xs
      simpa only [foMorleyStructure_relMap, realize_relAtomicBoundedFormula] using hrel }

/-- Underlying bijection of `Equiv.ofFoMorleyEquiv e`. -/
@[simp, grind =]
theorem Equiv.ofFoMorleyEquiv_toEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : @Language.Equiv (fullMorleyize L) M N (foMorleyStructure L M) (foMorleyStructure L N)) :
    (Equiv.ofFoMorleyEquiv e).toEquiv =
      @Language.Equiv.toEquiv (fullMorleyize L) M N (foMorleyStructure L M) (foMorleyStructure L N)
        e := rfl

/-- Pointwise evaluation of `Equiv.ofFoMorleyEquiv e`. -/
@[simp, grind =]
theorem Equiv.ofFoMorleyEquiv_apply {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : @Language.Equiv (fullMorleyize L) M N (foMorleyStructure L M) (foMorleyStructure L N))
    (x : M) :
    Equiv.ofFoMorleyEquiv e x =
      @Language.Equiv.toEquiv (fullMorleyize L) M N (foMorleyStructure L M) (foMorleyStructure L N)
        e x := rfl

/-- Recovering an $L$-isomorphism after lifting to $L^*$ is the identity. -/
@[simp]
theorem Equiv.ofFoMorleyEquiv_foMorleyEquiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    Equiv.ofFoMorleyEquiv e.foMorleyEquiv = e := by
  ext x
  rfl

/-- Lifting to $L^*$ after recovering an $L$-isomorphism is the identity on canonical
Morleyizations. -/
@[simp]
theorem Equiv.foMorleyEquiv_ofFoMorleyEquiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N]
    (e : @Language.Equiv (fullMorleyize L) M N (foMorleyStructure L M) (foMorleyStructure L N)) :
    (Equiv.ofFoMorleyEquiv e).foMorleyEquiv = e := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  let _ : (fullMorleyize L).Structure N := foMorleyStructure L N
  exact Language.Equiv.ext fun _ ↦ rfl

/-! ### Syntactic Back-Translation `foMorleyUnfold` and `foMorleyTheory` -/

/-- Every term of the purely relational language `fullMorleyize L` is a variable; extract its
underlying variable index. -/
def foMorleyTermVar {α : Type*} : (fullMorleyize L).Term α → α
  | .var a => a
  | .func f _ => Empty.elim f

@[simp, grind =]
theorem foMorleyTermVar_var {α : Type*} (a : α) :
    foMorleyTermVar (L := L) (.var a) = a := rfl

@[simp, grind =]
theorem realize_foMorleyTerm_eq {M : Type w} [(fullMorleyize L).Structure M] {α : Type*}
    (v : α → M) (t : (fullMorleyize L).Term α) :
    t.realize v = v (foMorleyTermVar t) := by
  cases t with
  | var a => rfl
  | func f _ => exact Empty.elim f

/-- Convert a `(fullMorleyize L)`-term into the corresponding variable term in `L`. -/
def foMorleyTermToL {α : Type*} (t : (fullMorleyize L).Term α) : L.Term α :=
  Term.var (foMorleyTermVar t)

theorem foMorleyTermToL_def {α : Type*} (t : (fullMorleyize L).Term α) :
    foMorleyTermToL t = Term.var (foMorleyTermVar t) := rfl

@[simp, grind =]
theorem realize_foMorleyTermToL {M : Type w} [L.Structure M] {α : Type*}
    (v : α → M) (t : (fullMorleyize L).Term α) :
    (foMorleyTermToL t).realize v = v (foMorleyTermVar t) := rfl

/-- Substitute bound variables of a parameter-free `L`-formula `φ : L.BoundedFormula Empty l` with
free or bound variables `f : Fin l → α ⊕ Fin n`, producing an `L.BoundedFormula α n`. -/
def BoundedFormula.relabelEmpty {α : Type*} {l n : ℕ}
    (f : Fin l → α ⊕ Fin n) (φ : L.BoundedFormula Empty l) : L.BoundedFormula α n :=
  (BoundedFormula.relabel (Sum.elim Empty.elim f) φ.toFormula).castLE (by omega)

/-- Semantic characterization of `BoundedFormula.relabelEmpty`: it evaluates `φ` at the tuple
determined by `f`. -/
@[simp, grind =]
theorem BoundedFormula.realize_relabelEmpty {M : Type w} [L.Structure M] {α : Type*} {l n : ℕ}
    (f : Fin l → α ⊕ Fin n) (φ : L.BoundedFormula Empty l) (v : α → M) (xs : Fin n → M) :
    (BoundedFormula.relabelEmpty f φ).Realize v xs ↔
      φ.Realize Empty.elim (fun i ↦ Sum.elim v xs (f i)) := by
  unfold BoundedFormula.relabelEmpty
  rw [BoundedFormula.realize_castLE_of_eq (n := n) (m := n + 0) (by omega),
    BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize,
    BoundedFormula.realize_toFormula]
  rw [iff_iff_eq]
  refine congrArg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _) (funext fun i ↦ ?_)
  simp only [Function.comp_apply, Sum.elim_inr]
  cases f i with
  | inl _ => rfl
  | inr _ => simp only [Sum.elim_inr, Function.comp_apply]; congr 1

/-- Syntactic back-translation of `(fullMorleyize L)`-formulas into `L`-formulas, replacing each
Morleyization atom $R_\varphi(t_0, \dots, t_{l-1})$ by $\varphi$ evaluated at the variables of
$t_0, \dots, t_{l-1}$. -/
def BoundedFormula.foMorleyUnfold {α : Type*} :
    ∀ {n : ℕ}, (fullMorleyize L).BoundedFormula α n → L.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (foMorleyTermToL t₁) (foMorleyTermToL t₂)
  | _, .rel φ ts => BoundedFormula.relabelEmpty (fun i ↦ foMorleyTermVar (ts i)) φ
  | _, .imp ψ₁ ψ₂ => (foMorleyUnfold ψ₁).imp (foMorleyUnfold ψ₂)
  | _, .all ψ => (foMorleyUnfold ψ).all

@[simp, grind =]
theorem BoundedFormula.foMorleyUnfold_falsum {α : Type*} {n : ℕ} :
    BoundedFormula.foMorleyUnfold (.falsum : (fullMorleyize L).BoundedFormula α n) = .falsum := rfl

@[simp, grind =]
theorem BoundedFormula.foMorleyUnfold_equal {α : Type*} {n : ℕ}
    (t₁ t₂ : (fullMorleyize L).Term (α ⊕ Fin n)) :
    BoundedFormula.foMorleyUnfold (.equal t₁ t₂) =
      .equal (foMorleyTermToL t₁) (foMorleyTermToL t₂) := rfl

@[simp, grind =]
theorem BoundedFormula.foMorleyUnfold_rel {α : Type*} {n l : ℕ}
    (φ : L.BoundedFormula Empty l) (ts : Fin l → (fullMorleyize L).Term (α ⊕ Fin n)) :
    BoundedFormula.foMorleyUnfold (L := L) (.rel φ ts) =
      BoundedFormula.relabelEmpty (fun i ↦ foMorleyTermVar (ts i)) φ := rfl

@[simp, grind =]
theorem BoundedFormula.foMorleyUnfold_imp {α : Type*} {n : ℕ}
    (ψ₁ ψ₂ : (fullMorleyize L).BoundedFormula α n) :
    BoundedFormula.foMorleyUnfold (ψ₁.imp ψ₂) =
      (BoundedFormula.foMorleyUnfold ψ₁).imp (BoundedFormula.foMorleyUnfold ψ₂) := rfl

@[simp, grind =]
theorem BoundedFormula.foMorleyUnfold_all {α : Type*} {n : ℕ}
    (ψ : (fullMorleyize L).BoundedFormula α (n + 1)) :
    BoundedFormula.foMorleyUnfold ψ.all = (BoundedFormula.foMorleyUnfold ψ).all := rfl

/-- In the canonical Morleyization `foMorleyStructure L M`, every $L^*$-formula is equivalent to
its syntactic back-translation `foMorleyUnfold`. -/
@[simp, grind =]
theorem BoundedFormula.realize_foMorleyUnfold {M : Type w} [L.Structure M] {α : Type*} {n : ℕ}
    (ψ : (fullMorleyize L).BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    @BoundedFormula.Realize (fullMorleyize L) M (foMorleyStructure L M) α n ψ v xs ↔
      (BoundedFormula.foMorleyUnfold ψ).Realize v xs := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  induction ψ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize, foMorleyUnfold_equal, realize_foMorleyTerm_eq,
      realize_foMorleyTermToL]
  | rel φ ts =>
    let φ' : L.BoundedFormula Empty _ := φ
    change φ'.Realize Empty.elim (fun i ↦ (ts i).realize (Sum.elim v xs)) ↔
      (BoundedFormula.relabelEmpty (fun i ↦ foMorleyTermVar (ts i)) φ').Realize v xs
    rw [BoundedFormula.realize_relabelEmpty]
    simp only [realize_foMorleyTerm_eq]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_imp, foMorleyUnfold_imp, ih₁, ih₂]
  | all ψ ih =>
    simp only [BoundedFormula.realize_all, foMorleyUnfold_all, ih]

/-- Sentence-level back-translation semantic equivalence in `foMorleyStructure L M`. -/
@[simp, grind =]
theorem Sentence.realize_foMorleyUnfold {M : Type w} [L.Structure M]
    (σ : (fullMorleyize L).Sentence) :
    @Sentence.Realize (fullMorleyize L) M (foMorleyStructure L M) σ ↔
      M ⊨ BoundedFormula.foMorleyUnfold σ :=
  BoundedFormula.realize_foMorleyUnfold σ default default

/-- The canonical Morleyized theory $T^*$ of an $L$-theory $T$: the set of all $L^*$-sentences
whose back-translation is a semantic consequence of $T$. -/
def Theory.foMorleyTheory (T : L.Theory) : (fullMorleyize L).Theory :=
  { σ | T ⊨ᵇ BoundedFormula.foMorleyUnfold σ }

theorem Theory.foMorleyTheory_def (T : L.Theory) :
    T.foMorleyTheory = { σ | T ⊨ᵇ BoundedFormula.foMorleyUnfold σ } := rfl

@[simp, grind =]
theorem Theory.mem_foMorleyTheory {T : L.Theory} {σ : (fullMorleyize L).Sentence} :
    σ ∈ T.foMorleyTheory ↔ T ⊨ᵇ BoundedFormula.foMorleyUnfold σ := Iff.rfl

/-- Every nonempty model $M \models T$ expands canonically to a model of `T.foMorleyTheory`. -/
theorem Theory.model_foMorleyTheory {T : L.Theory} (M : Type w) [L.Structure M] [Nonempty M]
    [M ⊨ T] :
    @Theory.Model (fullMorleyize L) M (foMorleyStructure L M) T.foMorleyTheory := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  refine ⟨fun σ hσ ↦ ?_⟩
  rw [Sentence.realize_foMorleyUnfold]
  exact hσ.realize_sentence M

/-! #### Reconstruction of an $L$-structure from a model of `T.foMorleyTheory` -/

/-- In any model $N$ of `T.foMorleyTheory`, every atomic function-graph relation
`funGraphBoundedFormula f` is functional and total. -/
theorem Theory.existsUnique_funGraph_of_model_foMorleyTheory {T : L.Theory} {N : Type w}
    [(fullMorleyize L).Structure N] (hN : N ⊨ T.foMorleyTheory)
    {n : ℕ} (f : L.Functions n) (xs : Fin n → N) :
    ∃! y : N,
      Structure.RelMap (L := fullMorleyize L) (funGraphBoundedFormula f) (Fin.snoc xs y) := by
  let atomY : (fullMorleyize L).BoundedFormula Empty (n + 1) :=
    BoundedFormula.rel (funGraphBoundedFormula f) (fun i ↦ Term.var (Sum.inr i))
  let atomZ : (fullMorleyize L).BoundedFormula Empty (n + 2) :=
    BoundedFormula.rel (funGraphBoundedFormula f)
      (Fin.snoc (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc))
        (Term.var (Sum.inr (Fin.last (n + 1)))))
  let eqZY : (fullMorleyize L).BoundedFormula Empty (n + 2) :=
    BoundedFormula.equal
      (Term.var (Sum.inr (Fin.last (n + 1))))
      (Term.var (Sum.inr (Fin.last n).castSucc))
  let body : (fullMorleyize L).BoundedFormula Empty (n + 1) :=
    atomY ⊓ (atomZ.imp eqZY).all
  let σ : (fullMorleyize L).Sentence := body.ex.alls
  have hmem : σ ∈ T.foMorleyTheory := by
    rw [Theory.mem_foMorleyTheory, Theory.models_sentence_iff]
    intro M
    let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
    rw [← Sentence.realize_foMorleyUnfold, Sentence.Realize, BoundedFormula.realize_alls]
    intro a
    rw [BoundedFormula.realize_ex]
    refine ⟨Structure.funMap f a, ?_⟩
    rw [BoundedFormula.realize_inf]
    refine ⟨?_, ?_⟩
    · simp only [atomY, BoundedFormula.Realize, foMorleyStructure_relMap, Term.realize_var,
        Sum.elim_inr]
      exact (realize_funGraphBoundedFormula f a _).mpr rfl
    · rw [BoundedFormula.realize_all]
      intro z
      rw [BoundedFormula.realize_imp]
      intro hz
      simp only [atomZ, BoundedFormula.Realize, foMorleyStructure_relMap] at hz
      have hsnoc : (fun i : Fin (n + 1) ↦
          Term.realize (Sum.elim default (Fin.snoc (Fin.snoc a (Structure.funMap f a)) z))
            (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + 2)))
              (fun j : Fin n ↦ Term.var (Sum.inr j.castSucc.castSucc))
              (Term.var (Sum.inr (Fin.last (n + 1)))) i)) =
          Fin.snoc a z := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      rw [hsnoc, realize_funGraphBoundedFormula] at hz
      simpa only [eqZY, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
        Fin.snoc_last, Fin.snoc_castSucc] using hz.symm
  have hreal := hN.realize_of_mem σ hmem
  have ha := (BoundedFormula.realize_alls.mp hreal) xs
  rw [BoundedFormula.realize_ex] at ha
  obtain ⟨y, hy⟩ := ha
  rw [BoundedFormula.realize_inf] at hy
  refine ⟨y, ?_, fun z hz ↦ ?_⟩
  · simpa only [atomY, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] using hy.1
  · have huniq := BoundedFormula.realize_imp.mp ((BoundedFormula.realize_all.mp hy.2) z)
    have hsnoc : (fun i : Fin (n + 1) ↦
        Term.realize (Sum.elim default (Fin.snoc (Fin.snoc xs y) z))
          (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + 2)))
            (fun j : Fin n ↦ Term.var (Sum.inr j.castSucc.castSucc))
            (Term.var (Sum.inr (Fin.last (n + 1)))) i)) = Fin.snoc xs z := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    have hz' := huniq (by simpa only [atomZ, BoundedFormula.Realize, hsnoc] using hz)
    simpa only [eqZY, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc] using hz'

/-- Reconstruct the canonical `L`-structure on a model $N$ of `T.foMorleyTheory`. -/
@[instance_reducible]
noncomputable def Theory.foMorleyReconstruct {T : L.Theory} {N : Type w}
    [(fullMorleyize L).Structure N] (hN : N ⊨ T.foMorleyTheory) : L.Structure N where
  funMap f xs := (Theory.existsUnique_funGraph_of_model_foMorleyTheory hN f xs).choose
  RelMap R xs := Structure.RelMap (L := fullMorleyize L) (relAtomicBoundedFormula R) xs

/-- Characterization of `RelMap` in `T.foMorleyReconstruct hN` via `relAtomicBoundedFormula`. -/
theorem Theory.foMorleyReconstruct_relMap {T : L.Theory} {N : Type w}
    [(fullMorleyize L).Structure N] (hN : N ⊨ T.foMorleyTheory)
    {n : ℕ} (R : L.Relations n) (xs : Fin n → N) :
    @Structure.RelMap L N (T.foMorleyReconstruct hN) n R xs ↔
      Structure.RelMap (L := fullMorleyize L) (relAtomicBoundedFormula R) xs := Iff.rfl

/-- Characterizes `funMap` in `T.foMorleyReconstruct hN` via the atomic function-graph relation in
$N$. -/
theorem Theory.foMorleyReconstruct_funMap_spec {T : L.Theory} {N : Type w}
    [(fullMorleyize L).Structure N] (hN : N ⊨ T.foMorleyTheory)
    {n : ℕ} (f : L.Functions n) (xs : Fin n → N) :
    Structure.RelMap (L := fullMorleyize L) (funGraphBoundedFormula f)
      (Fin.snoc xs (@Structure.funMap L N (T.foMorleyReconstruct hN) n f xs)) :=
  (Theory.existsUnique_funGraph_of_model_foMorleyTheory hN f xs).choose_spec.1

private lemma foMorley_realize_iff_of_entails {T : L.Theory} {N : Type w}
    [(fullMorleyize L).Structure N] (hN : N ⊨ T.foMorleyTheory)
    {n : ℕ} (ψ₁ ψ₂ : (fullMorleyize L).BoundedFormula Empty n)
    (hiff : ∀ (M : Theory.ModelType.{u, v, max u v} T) (xs : Fin n → M),
      @BoundedFormula.Realize (fullMorleyize L) M (foMorleyStructure L M) Empty n ψ₁ default xs ↔
      @BoundedFormula.Realize (fullMorleyize L) M (foMorleyStructure L M) Empty n ψ₂ default xs)
    (xs : Fin n → N) :
    ψ₁.Realize default xs ↔ ψ₂.Realize default xs := by
  let σ : (fullMorleyize L).Sentence := (ψ₁.iff ψ₂).alls
  have hmem : σ ∈ T.foMorleyTheory := by
    rw [Theory.mem_foMorleyTheory, Theory.models_sentence_iff]
    intro M
    let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
    rw [← Sentence.realize_foMorleyUnfold, Sentence.Realize, BoundedFormula.realize_alls]
    intro a
    exact BoundedFormula.realize_iff.mpr (hiff M a)
  have hreal := hN.realize_of_mem σ hmem
  exact BoundedFormula.realize_iff.mp ((BoundedFormula.realize_alls.mp hreal) xs)

private lemma foMorleyReconstruct_term {T : L.Theory} {N : Type w}
    [(fullMorleyize L).Structure N] (hN : N ⊨ T.foMorleyTheory)
    {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (xs : Fin n → N) :
    Structure.RelMap (L := fullMorleyize L)
      (BoundedFormula.equal (t.relabel (Sum.map id Fin.castSucc))
        (Term.var (Sum.inr (Fin.last n))))
      (Fin.snoc xs
        (@Term.realize L N (T.foMorleyReconstruct hN) _ (Sum.elim Empty.elim xs) t)) := by
  induction t with
  | var a =>
    rcases a with e | i
    · exact Empty.elim e
    · have h := foMorley_realize_iff_of_entails hN
        (BoundedFormula.rel
          (BoundedFormula.equal (Term.var (Sum.inr i.castSucc)) (Term.var (Sum.inr (Fin.last n))))
          (fun j ↦ Term.var (Sum.inr j)))
        (BoundedFormula.equal (Term.var (Sum.inr i.castSucc)) (Term.var (Sum.inr (Fin.last n))))
        (fun M a ↦ by
          let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
          simp only [BoundedFormula.Realize, foMorleyStructure_relMap, Term.realize_var,
            Sum.elim_inr])
        (Fin.snoc xs (xs i))
      have hrhs : (BoundedFormula.equal
          (Term.var (Sum.inr i.castSucc) : (fullMorleyize L).Term (Empty ⊕ Fin (n + 1)))
          (Term.var (Sum.inr (Fin.last n)))).Realize default (Fin.snoc xs (xs i)) := by
        simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
          Fin.snoc_last]
      have hlhs := h.mpr hrhs
      simpa only [BoundedFormula.Realize, Term.relabel, Sum.map_inr, Term.realize_var,
        Sum.elim_inr] using hlhs
  | func f ts ih =>
    let ys : Fin _ → N := fun j ↦
      @Term.realize L N (T.foMorleyReconstruct hN) _ (Sum.elim Empty.elim xs) (ts j)
    let y : N := (Theory.existsUnique_funGraph_of_model_foMorleyTheory hN f ys).choose
    have hy : Structure.RelMap (L := fullMorleyize L) (funGraphBoundedFormula f) (Fin.snoc ys y) :=
      (Theory.existsUnique_funGraph_of_model_foMorleyTheory hN f ys).choose_spec.1
    have hval : @Term.realize L N (T.foMorleyReconstruct hN) _ (Sum.elim Empty.elim xs)
        (Term.func f ts) = y := rfl
    rw [hval]
    rename_i k
    let φ_arg (j : Fin k) : (fullMorleyize L).BoundedFormula Empty (n + k + 1) :=
      BoundedFormula.rel
        (BoundedFormula.equal ((ts j).relabel (Sum.map id Fin.castSucc))
          (Term.var (Sum.inr (Fin.last n))))
        (Fin.snoc (fun i : Fin n ↦ Term.var (Sum.inr ((i.castAdd k).castSucc)))
          (Term.var (Sum.inr ((Fin.natAdd n j).castSucc))))
    let φ_fun : (fullMorleyize L).BoundedFormula Empty (n + k + 1) :=
      BoundedFormula.rel (funGraphBoundedFormula f)
        (Fin.snoc (fun j : Fin k ↦ Term.var (Sum.inr ((Fin.natAdd n j).castSucc)))
          (Term.var (Sum.inr (Fin.last (n + k)))))
    let φ_concl : (fullMorleyize L).BoundedFormula Empty (n + k + 1) :=
      BoundedFormula.rel
        (BoundedFormula.equal ((Term.func f ts).relabel (Sum.map id Fin.castSucc))
          (Term.var (Sum.inr (Fin.last n))))
        (Fin.snoc (fun i : Fin n ↦ Term.var (Sum.inr ((i.castAdd k).castSucc)))
          (Term.var (Sum.inr (Fin.last (n + k)))))
    let prem : (fullMorleyize L).BoundedFormula Empty (n + k + 1) :=
      (BoundedFormula.iInf φ_arg) ⊓ φ_fun
    let σ : (fullMorleyize L).Sentence := (prem.imp φ_concl).alls
    have hmem : σ ∈ T.foMorleyTheory := by
      rw [Theory.mem_foMorleyTheory, Theory.models_sentence_iff]
      intro M
      let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
      rw [← Sentence.realize_foMorleyUnfold, Sentence.Realize, BoundedFormula.realize_alls]
      intro a
      rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_iInf]
      intro ⟨hargs, hfun⟩
      have hterm : ∀ j : Fin k,
          (ts j).realize (Sum.elim Empty.elim (fun i : Fin n ↦ a ((i.castAdd k).castSucc))) =
            a ((Fin.natAdd n j).castSucc) := by
        intro j
        have hj := hargs j
        simp only [φ_arg, BoundedFormula.Realize, foMorleyStructure_relMap,
          Term.realize_relabel, Term.realize_var, Sum.elim_inr] at hj
        have hcomp : (Sum.elim Empty.elim
            (fun i ↦ Term.realize (Sum.elim default a)
              (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + k + 1)))
                (fun i : Fin n ↦ Term.var (Sum.inr (i.castAdd k).castSucc))
                (Term.var (Sum.inr (Fin.natAdd n j).castSucc)) i)) ∘
              Sum.map id Fin.castSucc) =
            Sum.elim Empty.elim (fun i : Fin n ↦ a (i.castAdd k).castSucc) := by
          funext x; rcases x with e | i
          · exact Empty.elim e
          · simp
        have hlast : Term.realize (Sum.elim default a)
            (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + k + 1)))
              (fun i : Fin n ↦ Term.var (Sum.inr (i.castAdd k).castSucc))
              (Term.var (Sum.inr (Fin.natAdd n j).castSucc)) (Fin.last n)) =
            a (Fin.natAdd n j).castSucc := by simp
        simpa only [hcomp, hlast] using hj
      have hfun' : Structure.funMap f (fun j : Fin k ↦ a (Fin.natAdd n j).castSucc) =
          a (Fin.last (n + k)) := by
        simp only [φ_fun, BoundedFormula.Realize, foMorleyStructure_relMap] at hfun
        have hsnoc : (fun i : Fin (k + 1) ↦ Term.realize (Sum.elim default a)
            (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + k + 1)))
              (fun j : Fin k ↦ Term.var (Sum.inr (Fin.natAdd n j).castSucc))
              (Term.var (Sum.inr (Fin.last (n + k)))) i)) =
            Fin.snoc (fun j : Fin k ↦ a (Fin.natAdd n j).castSucc) (a (Fin.last (n + k))) := by
          funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        rwa [hsnoc, realize_funGraphBoundedFormula] at hfun
      simp only [φ_concl, BoundedFormula.Realize, foMorleyStructure_relMap,
        Term.realize_relabel, Term.realize_var, Sum.elim_inr]
      have hcomp : (Sum.elim Empty.elim
          (fun i ↦ Term.realize (Sum.elim default a)
            (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + k + 1)))
              (fun i : Fin n ↦ Term.var (Sum.inr (i.castAdd k).castSucc))
              (Term.var (Sum.inr (Fin.last (n + k)))) i)) ∘
            Sum.map id Fin.castSucc) =
          Sum.elim Empty.elim (fun i : Fin n ↦ a (i.castAdd k).castSucc) := by
        funext x; rcases x with e | i
        · exact Empty.elim e
        · simp
      have hlast : Term.realize (Sum.elim default a)
          (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + k + 1)))
            (fun i : Fin n ↦ Term.var (Sum.inr (i.castAdd k).castSucc))
            (Term.var (Sum.inr (Fin.last (n + k)))) (Fin.last n)) =
          a (Fin.last (n + k)) := by simp
      rw [hcomp, hlast]
      simp only [Term.realize_func, hterm, hfun']
    have hreal := BoundedFormula.realize_imp.mp
      ((BoundedFormula.realize_alls.mp (hN.realize_of_mem σ hmem))
        (Fin.snoc (Fin.append xs ys) y))
    have hprem : prem.Realize default (Fin.snoc (Fin.append xs ys) y) := by
      rw [BoundedFormula.realize_inf]
      refine ⟨BoundedFormula.realize_iInf.mpr fun j ↦ ?_, ?_⟩
      · have hsnoc : (fun i : Fin (n + 1) ↦
            Term.realize (Sum.elim default (Fin.snoc (Fin.append xs ys) y))
              (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + k + 1)))
                (fun i : Fin n ↦ Term.var (Sum.inr (i.castAdd k).castSucc))
                (Term.var (Sum.inr (Fin.natAdd n j).castSucc)) i)) =
            Fin.snoc xs (ys j) := by
          funext i
          refine Fin.lastCases ?_ (fun r ↦ ?_) i
          · simp only [Fin.snoc_last, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
              Fin.append_right]
          · simp only [Fin.snoc_castSucc, Term.realize_var, Sum.elim_inr, Fin.append_left]
        simpa only [φ_arg, BoundedFormula.Realize, hsnoc] using ih j
      · have hsnoc : (fun i : Fin (k + 1) ↦
            Term.realize (Sum.elim default (Fin.snoc (Fin.append xs ys) y))
              (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + k + 1)))
                (fun j : Fin k ↦ Term.var (Sum.inr (Fin.natAdd n j).castSucc))
                (Term.var (Sum.inr (Fin.last (n + k)))) i)) =
            Fin.snoc ys y := by
          funext i
          refine Fin.lastCases ?_ (fun r ↦ ?_) i
          · simp only [Fin.snoc_last, Term.realize_var, Sum.elim_inr]
          · simp only [Fin.snoc_castSucc, Term.realize_var, Sum.elim_inr, Fin.append_right]
        simpa only [φ_fun, BoundedFormula.Realize, hsnoc] using hy
    have hconcl := hreal hprem
    have hsnoc : (fun i : Fin (n + 1) ↦
        Term.realize (Sum.elim default (Fin.snoc (Fin.append xs ys) y))
          (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + k + 1)))
            (fun i : Fin n ↦ Term.var (Sum.inr (i.castAdd k).castSucc))
            (Term.var (Sum.inr (Fin.last (n + k)))) i)) =
        Fin.snoc xs y := by
      funext i
      refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp [Fin.append_left]
    simpa only [φ_concl, BoundedFormula.Realize, hsnoc] using hconcl

private lemma foMorleyReconstruct_equal {T : L.Theory} {N : Type w}
    [S : (fullMorleyize L).Structure N] (hN : N ⊨ T.foMorleyTheory)
    {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) (xs : Fin n → N) :
    @BoundedFormula.Realize L N (T.foMorleyReconstruct hN) Empty n (.equal t₁ t₂) Empty.elim xs ↔
      S.RelMap (.equal t₁ t₂) xs := by
  let y₁ := @Term.realize L N (T.foMorleyReconstruct hN) _ (Sum.elim Empty.elim xs) t₁
  let y₂ := @Term.realize L N (T.foMorleyReconstruct hN) _ (Sum.elim Empty.elim xs) t₂
  have ht₁ := foMorleyReconstruct_term hN t₁ xs
  have ht₂ := foMorleyReconstruct_term hN t₂ xs
  let φ₁ : (fullMorleyize L).BoundedFormula Empty (n + 2) :=
    BoundedFormula.rel
      (BoundedFormula.equal (t₁.relabel (Sum.map id Fin.castSucc))
        (Term.var (Sum.inr (Fin.last n))))
      (Fin.snoc (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc))
        (Term.var (Sum.inr (Fin.last n).castSucc)))
  let φ₂ : (fullMorleyize L).BoundedFormula Empty (n + 2) :=
    BoundedFormula.rel
      (BoundedFormula.equal (t₂.relabel (Sum.map id Fin.castSucc))
        (Term.var (Sum.inr (Fin.last n))))
      (Fin.snoc (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc))
        (Term.var (Sum.inr (Fin.last (n + 1)))))
  let φ_eq : (fullMorleyize L).BoundedFormula Empty (n + 2) :=
    BoundedFormula.rel (BoundedFormula.equal t₁ t₂)
      (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc))
  let eq_yy : (fullMorleyize L).BoundedFormula Empty (n + 2) :=
    BoundedFormula.equal
      (Term.var (Sum.inr (Fin.last n).castSucc))
      (Term.var (Sum.inr (Fin.last (n + 1))))
  let σ : (fullMorleyize L).Sentence := ((φ₁ ⊓ φ₂).imp (eq_yy.iff φ_eq)).alls
  have hmem : σ ∈ T.foMorleyTheory := by
    rw [Theory.mem_foMorleyTheory, Theory.models_sentence_iff]
    intro M
    let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
    rw [← Sentence.realize_foMorleyUnfold, Sentence.Realize, BoundedFormula.realize_alls]
    intro a
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_iff]
    intro ⟨h1, h2⟩
    simp only [φ₁, φ₂, BoundedFormula.Realize, foMorleyStructure_relMap,
      Term.realize_relabel, Term.realize_var, Sum.elim_inr] at h1 h2
    have hcomp1 : (Sum.elim Empty.elim
        (fun i ↦
          Term.realize (Sum.elim default a)
            (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + 2)))
              (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc))
              (Term.var (Sum.inr (Fin.last n).castSucc)) i)) ∘
          Sum.map id Fin.castSucc) =
        Sum.elim Empty.elim (fun i : Fin n ↦ a i.castSucc.castSucc) := by
      funext x; rcases x with e | i
      · exact Empty.elim e
      · simp
    have hlast1 : Term.realize (Sum.elim default a)
        (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + 2)))
          (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc))
          (Term.var (Sum.inr (Fin.last n).castSucc)) (Fin.last n)) =
        a (Fin.last n).castSucc := by simp
    have hcomp2 : (Sum.elim Empty.elim
        (fun i ↦
          Term.realize (Sum.elim default a)
            (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + 2)))
              (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc))
              (Term.var (Sum.inr (Fin.last (n + 1)))) i)) ∘
          Sum.map id Fin.castSucc) =
        Sum.elim Empty.elim (fun i : Fin n ↦ a i.castSucc.castSucc) := by
      funext x; rcases x with e | i
      · exact Empty.elim e
      · simp
    have hlast2 : Term.realize (Sum.elim default a)
        (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + 2)))
          (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc))
          (Term.var (Sum.inr (Fin.last (n + 1)))) (Fin.last n)) =
        a (Fin.last (n + 1)) := by simp
    rw [hcomp1, hlast1] at h1
    rw [hcomp2, hlast2] at h2
    simp only [eq_yy, φ_eq, BoundedFormula.Realize, foMorleyStructure_relMap, Term.realize_var,
      Sum.elim_inr, h1, h2]
  have hreal := BoundedFormula.realize_imp.mp
    ((BoundedFormula.realize_alls.mp (hN.realize_of_mem σ hmem))
      (Fin.snoc (Fin.snoc xs y₁) y₂))
  have hsnoc1 : (fun i : Fin (n + 1) ↦
      Term.realize (Sum.elim default (Fin.snoc (Fin.snoc xs y₁) y₂))
        (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + 2)))
          (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc))
          (Term.var (Sum.inr (Fin.last n).castSucc)) i)) = Fin.snoc xs y₁ := by
    funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  have hsnoc2 : (fun i : Fin (n + 1) ↦
      Term.realize (Sum.elim default (Fin.snoc (Fin.snoc xs y₁) y₂))
        (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + 2)))
          (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc))
          (Term.var (Sum.inr (Fin.last (n + 1)))) i)) = Fin.snoc xs y₂ := by
    funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  have hprem : (φ₁ ⊓ φ₂).Realize default (Fin.snoc (Fin.snoc xs y₁) y₂) := by
    rw [BoundedFormula.realize_inf]
    exact ⟨by simpa only [φ₁, BoundedFormula.Realize, hsnoc1] using ht₁,
      by simpa only [φ₂, BoundedFormula.Realize, hsnoc2] using ht₂⟩
  have hiff := BoundedFormula.realize_iff.mp (hreal hprem)
  simpa only [eq_yy, φ_eq, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
    Fin.snoc_castSucc, Fin.snoc_last] using hiff

private lemma foMorleyReconstruct_rel {T : L.Theory} {N : Type w}
    [S : (fullMorleyize L).Structure N] (hN : N ⊨ T.foMorleyTheory)
    {n k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (Empty ⊕ Fin n)) (xs : Fin n → N) :
    @BoundedFormula.Realize L N (T.foMorleyReconstruct hN) Empty n (.rel R ts) Empty.elim xs ↔
      S.RelMap (.rel R ts) xs := by
  let ys : Fin k → N := fun j ↦
    @Term.realize L N (T.foMorleyReconstruct hN) _ (Sum.elim Empty.elim xs) (ts j)
  have hts : ∀ j : Fin k, Structure.RelMap (L := fullMorleyize L)
      (BoundedFormula.equal ((ts j).relabel (Sum.map id Fin.castSucc))
        (Term.var (Sum.inr (Fin.last n))))
      (Fin.snoc xs (ys j)) := fun j ↦ foMorleyReconstruct_term hN (ts j) xs
  let φ_arg (j : Fin k) : (fullMorleyize L).BoundedFormula Empty (n + k) :=
    BoundedFormula.rel
      (BoundedFormula.equal ((ts j).relabel (Sum.map id Fin.castSucc))
        (Term.var (Sum.inr (Fin.last n))))
      (Fin.snoc (fun i : Fin n ↦ Term.var (Sum.inr (i.castAdd k)))
        (Term.var (Sum.inr (Fin.natAdd n j))))
  let φ_R : (fullMorleyize L).BoundedFormula Empty (n + k) :=
    BoundedFormula.rel (relAtomicBoundedFormula R)
      (fun j : Fin k ↦ Term.var (Sum.inr (Fin.natAdd n j)))
  let φ_rel : (fullMorleyize L).BoundedFormula Empty (n + k) :=
    BoundedFormula.rel (BoundedFormula.rel R ts)
      (fun i : Fin n ↦ Term.var (Sum.inr (i.castAdd k)))
  let σ : (fullMorleyize L).Sentence := ((BoundedFormula.iInf φ_arg).imp (φ_R.iff φ_rel)).alls
  have hmem : σ ∈ T.foMorleyTheory := by
    rw [Theory.mem_foMorleyTheory, Theory.models_sentence_iff]
    intro M
    let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
    rw [← Sentence.realize_foMorleyUnfold, Sentence.Realize, BoundedFormula.realize_alls]
    intro a
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_iInf, BoundedFormula.realize_iff]
    intro hargs
    have hterm : ∀ j : Fin k,
        (ts j).realize (Sum.elim Empty.elim (fun i : Fin n ↦ a (i.castAdd k))) =
          a (Fin.natAdd n j) := by
      intro j
      have hj := hargs j
      simp only [φ_arg, BoundedFormula.Realize, foMorleyStructure_relMap,
        Term.realize_relabel, Term.realize_var, Sum.elim_inr] at hj
      have hcomp : (Sum.elim Empty.elim
          (fun i ↦
            Term.realize (Sum.elim default a)
              (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + k)))
                (fun i : Fin n ↦ Term.var (Sum.inr (i.castAdd k)))
                (Term.var (Sum.inr (Fin.natAdd n j))) i)) ∘
            Sum.map id Fin.castSucc) =
          Sum.elim Empty.elim (fun i : Fin n ↦ a (i.castAdd k)) := by
        funext x
        rcases x with e | i
        · exact Empty.elim e
        · simp
      have hlast : Term.realize (Sum.elim default a)
          (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + k)))
            (fun i : Fin n ↦ Term.var (Sum.inr (i.castAdd k)))
            (Term.var (Sum.inr (Fin.natAdd n j))) (Fin.last n)) =
          a (Fin.natAdd n j) := by simp
      simpa only [hcomp, hlast] using hj
    simp only [φ_R, φ_rel, BoundedFormula.Realize, foMorleyStructure_relMap,
      realize_relAtomicBoundedFormula, Term.realize_var, Sum.elim_inr]
    simp only [hterm]
  have hreal := BoundedFormula.realize_imp.mp
    ((BoundedFormula.realize_alls.mp (hN.realize_of_mem σ hmem)) (Fin.append xs ys))
  have hprem : (BoundedFormula.iInf φ_arg).Realize default (Fin.append xs ys) := by
    refine BoundedFormula.realize_iInf.mpr fun j ↦ ?_
    have hsnoc : (fun i : Fin (n + 1) ↦
        Term.realize (Sum.elim default (Fin.append xs ys))
          (Fin.snoc (α := fun _ ↦ (fullMorleyize L).Term (Empty ⊕ Fin (n + k)))
            (fun i : Fin n ↦ Term.var (Sum.inr (i.castAdd k)))
            (Term.var (Sum.inr (Fin.natAdd n j))) i)) = Fin.snoc xs (ys j) := by
      funext i; refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp [Fin.append_left, Fin.append_right]
    simpa only [φ_arg, BoundedFormula.Realize, hsnoc] using hts j
  have hiff := BoundedFormula.realize_iff.mp (hreal hprem)
  change @Structure.RelMap L N (T.foMorleyReconstruct hN) k R ys ↔ S.RelMap (.rel R ts) xs
  rw [Theory.foMorleyReconstruct_relMap]
  simpa only [φ_R, φ_rel, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
    Fin.append_left, Fin.append_right] using hiff

/-- Every model $N$ of `T.foMorleyTheory` is literally the canonical Morleyization
`foMorleyStructure L N` of the reconstructed $L$-structure `T.foMorleyReconstruct hN`. -/
theorem Theory.foMorleyStructure_foMorleyReconstruct {T : L.Theory} {N : Type w}
    [S : (fullMorleyize L).Structure N] (hN : N ⊨ T.foMorleyTheory) :
    @foMorleyStructure L N (T.foMorleyReconstruct hN) = S := by
  refine Structure.ext (funext fun _ ↦ funext fun f ↦ Empty.elim f)
    (funext fun n ↦ funext fun φ ↦ funext fun xs ↦ propext ?_)
  change @BoundedFormula.Realize L N (T.foMorleyReconstruct hN) Empty n φ Empty.elim xs ↔
    S.RelMap φ xs
  induction φ with
  | falsum =>
    have h := foMorley_realize_iff_of_entails hN
      (BoundedFormula.rel (.falsum : L.BoundedFormula Empty _) (fun i ↦ Term.var (Sum.inr i)))
      .falsum
      (fun M a ↦ by
        let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
        simp only [BoundedFormula.Realize, foMorleyStructure_relMap])
      xs
    simpa only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] using h.symm
  | equal t₁ t₂ => exact foMorleyReconstruct_equal hN t₁ t₂ xs
  | rel R ts => exact foMorleyReconstruct_rel hN R ts xs
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have h := foMorley_realize_iff_of_entails hN
      (BoundedFormula.rel (φ₁.imp φ₂) (fun i ↦ Term.var (Sum.inr i)))
      ((BoundedFormula.rel φ₁ (fun i ↦ Term.var (Sum.inr i))).imp
        (BoundedFormula.rel φ₂ (fun i ↦ Term.var (Sum.inr i))))
      (fun M a ↦ by
        let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
        simp only [BoundedFormula.Realize, foMorleyStructure_relMap, Term.realize_var,
          Sum.elim_inr])
      xs
    change (@BoundedFormula.Realize L N (T.foMorleyReconstruct hN) _ _ φ₁ Empty.elim xs →
      @BoundedFormula.Realize L N (T.foMorleyReconstruct hN) _ _ φ₂ Empty.elim xs) ↔ _
    rw [ih₁ xs, ih₂ xs]
    simpa only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] using h.symm
  | all φ ih =>
    have h := foMorley_realize_iff_of_entails hN
      (BoundedFormula.rel φ.all (fun i ↦ Term.var (Sum.inr i)))
      (BoundedFormula.rel φ (fun i ↦ Term.var (Sum.inr i))).all
      (fun M a ↦ by
        let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
        simp only [BoundedFormula.Realize, foMorleyStructure_relMap, Term.realize_var,
          Sum.elim_inr])
      xs
    change (∀ x : N, @BoundedFormula.Realize L N (T.foMorleyReconstruct hN) _ _ φ Empty.elim
      (Fin.snoc xs x)) ↔ _
    simp_rw [ih]
    simpa only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] using h.symm

/-- The reconstructed $L$-structure `T.foMorleyReconstruct hN` of any model
$N \models T^*$ models the original theory $T$. -/
theorem Theory.model_foMorleyReconstruct {T : L.Theory} {N : Type w}
    [S : (fullMorleyize L).Structure N] (hN : N ⊨ T.foMorleyTheory) :
    @Theory.Model L N (T.foMorleyReconstruct hN) T := by
  let _ : L.Structure N := T.foMorleyReconstruct hN
  refine ⟨fun φ hφ ↦ ?_⟩
  let ts0 : Fin 0 → (fullMorleyize L).Term (Empty ⊕ Fin 0) := finZeroElim
  let σ : (fullMorleyize L).Sentence := BoundedFormula.rel φ ts0
  have hmem : σ ∈ T.foMorleyTheory := by
    rw [Theory.mem_foMorleyTheory, Theory.models_sentence_iff]
    intro M
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.foMorleyUnfold_rel,
      BoundedFormula.realize_relabelEmpty]
    exact (congrArg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)).mpr (Theory.realize_sentence_of_mem T hφ)
  have hreal := hN.realize_of_mem σ hmem
  rw [Sentence.Realize, Formula.Realize] at hreal
  change S.RelMap φ (fun i ↦ Term.realize (Sum.elim default default) (ts0 i)) at hreal
  rw [← T.foMorleyStructure_foMorleyReconstruct hN, foMorleyStructure_relMap] at hreal
  exact (congrArg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)).mp hreal

/-- On any carrier `V`, `foMorleyStructure` induces a bijection between fixed-carrier models of
`T` and fixed-carrier models of `T.foMorleyTheory`. -/
noncomputable def Theory.carrierModelEquivFoMorley (T : L.Theory) (V : Type w) :
    CarrierModel T V ≃ CarrierModel T.foMorleyTheory V where
  toFun S :=
    ⟨@foMorleyStructure L V S.1, S.nonempty,
      @Theory.model_foMorleyTheory L T V S.1 S.nonempty S.is_model⟩
  invFun S :=
    ⟨@Theory.foMorleyReconstruct L T V S.1 S.is_model, S.nonempty,
      @Theory.model_foMorleyReconstruct L T V S.1 S.is_model⟩
  left_inv S := by
    apply CarrierModel.ext
    dsimp only
    let _ : L.Structure V := S.1
    let _ : Nonempty V := S.nonempty
    let _ : V ⊨ T := S.is_model
    let _ : (fullMorleyize L).Structure V := foMorleyStructure L V
    have hM : V ⊨ T.foMorleyTheory := Theory.model_foMorleyTheory V
    refine Structure.ext (funext fun n ↦ funext fun f ↦ funext fun xs ↦ ?_)
      (funext fun n ↦ funext fun R ↦ funext fun xs ↦ propext ?_)
    · exact ((realize_funGraphBoundedFormula f xs _).mp
        ((Theory.existsUnique_funGraph_of_model_foMorleyTheory hM f xs).choose_spec.1)).symm
    · exact realize_relAtomicBoundedFormula R xs
  right_inv S := by
    apply CarrierModel.ext
    exact @Theory.foMorleyStructure_foMorleyReconstruct L T V S.1 S.is_model

@[simp, grind =]
theorem Theory.carrierModelEquivFoMorley_apply_fst (T : L.Theory) (V : Type w)
    (S : CarrierModel T V) :
    (T.carrierModelEquivFoMorley V S).1 = @foMorleyStructure L V S.1 := rfl

@[simp, grind =]
theorem Theory.carrierModelEquivFoMorley_symm_apply_fst (T : L.Theory) (V : Type w)
    (S : CarrierModel T.foMorleyTheory V) :
    ((T.carrierModelEquivFoMorley V).symm S).1 =
      @Theory.foMorleyReconstruct L T V S.1 S.is_model := rfl

/-- The bijection `carrierModelEquivFoMorley` preserves and reflects first-order isomorphism. -/
theorem Theory.carrierModelIsoSetoid_foMorley_iff (T : L.Theory) (V : Type w)
    (S₁ S₂ : CarrierModel T V) :
    (carrierModelIsoSetoid T.foMorleyTheory V).r
        (T.carrierModelEquivFoMorley V S₁) (T.carrierModelEquivFoMorley V S₂) ↔
      (carrierModelIsoSetoid T V).r S₁ S₂ := by
  let _ : L.Structure V := S₁.1
  let hS₂ : L.Structure V := S₂.1
  refine ⟨fun ⟨e⟩ ↦ ⟨@Equiv.ofFoMorleyEquiv L V V S₁.1 hS₂ e⟩,
    fun ⟨e⟩ ↦ ⟨@Equiv.foMorleyEquiv L V V S₁.1 hS₂ e⟩⟩

/-- Bijection between fixed-carrier isomorphism classes of `T` and `T.foMorleyTheory`. -/
noncomputable def Theory.carrierModelClassesEquivFoMorley (T : L.Theory) (V : Type w) :
    CarrierModelClasses T V ≃ CarrierModelClasses T.foMorleyTheory V :=
  @Quotient.congr (CarrierModel T V) (CarrierModel T.foMorleyTheory V)
    (carrierModelIsoSetoid T V) (carrierModelIsoSetoid T.foMorleyTheory V)
    (T.carrierModelEquivFoMorley V)
    (fun S₁ S₂ ↦ (T.carrierModelIsoSetoid_foMorley_iff V S₁ S₂).symm)

@[simp, grind =]
theorem Theory.carrierModelClassesEquivFoMorley_mk (T : L.Theory) (V : Type w)
    (S : CarrierModel T V) :
    T.carrierModelClassesEquivFoMorley V (.mk S) =
      .mk (T.carrierModelEquivFoMorley V S) := rfl

/-- Full first-order Morleyization preserves the isomorphism spectrum $I(T, \kappa)$ at every
cardinal $\kappa$: `isomorphismSpectrum T.foMorleyTheory κ = isomorphismSpectrum T κ`. -/
@[simp, grind =]
theorem Theory.isomorphismSpectrum_foMorleyTheory (T : L.Theory) (κ : Cardinal.{w}) :
    isomorphismSpectrum T.foMorleyTheory κ = isomorphismSpectrum T κ := by
  rw [isomorphismSpectrum_def, isomorphismSpectrum_def]
  exact (Cardinal.mk_congr (T.carrierModelClassesEquivFoMorley κ.out)).symm

/-- Non-vacuity evaluation: over `propFlagLanguage`, the Morleyized empty theory has exact
countable isomorphism spectrum $I(\emptyset^*, \aleph_0) = 2$. -/
theorem Theory.isomorphismSpectrum_foMorleyTheory_propFlagLanguage_aleph0 :
    isomorphismSpectrum (∅ : propFlagLanguage.Theory).foMorleyTheory (ℵ₀ : Cardinal.{w}) = 2 := by
  rw [Theory.isomorphismSpectrum_foMorleyTheory,
    isomorphismSpectrum_empty_propFlagLanguage_aleph0]

end FullMorleyize

end FirstOrder.Language
