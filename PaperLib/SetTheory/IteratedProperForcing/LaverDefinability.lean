module

public import PaperLib.SetTheory.IteratedProperForcing.SupercompactUltrapower

/-!
# First-Order Definability and Absoluteness for Laver's Construction

Uniform $\mathcal{L}_{\in}$-definability over transitive classes (`LaverDef.IsTransDef`) and
$V_\delta$-absoluteness for all predicates entering Laver's recursive construction and reflection
argument:

1. **Uniform definability combinators**: `LaverDef.IsTransDef` packages first-order definability
   over all transitive classes `M : ZFClass.{u}` with closure under equality, membership, boolean
   connectives, relabeling, unbounded quantifiers over `M`, bounded quantifiers, and transfer along
   elementary embeddings `ZFClass.IsElementaryEmbedding Set.univ M j`.
2. **Set-theoretic predicates**: $\Delta_0$ predicates (`IsFunc`, `IsZFInj`, `IsZFBij`, `IsRestr`,
   `IsInterEq`, `PairMemAt`, `PairEqAt`) and `M`-relativized predicates (`IsCardIn`,
   `IsUncountableCardIn`, `HasSmallTCIn`, `IsSmallSubsetsSetIn`, `IsSetFineNormalUFIn`,
   `IsMinTransClosureIn`, `IsCollapseWitnessIn`, `GuessedByFineNormalIn`, `IsCounterexIn`,
   `LaverSpecIn`), each proved `IsTransDef`.
3. **Rank bounds and $V_\delta$-absoluteness**: whenever `M` is a transitive class containing
   `ZFSet.vonNeumann δ` for a limit ordinal `δ` with `lam₀.ord < δ`, all predicates above are
   absolute between `M` and `Set.univ` for parameters bounded by `lam₀` and `δ`.

## Main declarations

- `LaverDef.IsTransDef`, `LaverDef.IsTransDef.transfer`.
- `LaverDef.IsFunc`, `LaverDef.IsZFInj`, `LaverDef.IsZFBij`, `LaverDef.IsRestr`,
  `LaverDef.IsCardIn`, `LaverDef.IsUncountableCardIn`, `LaverDef.HasSmallTCIn`,
  `LaverDef.IsSmallSubsetsSetIn`, `LaverDef.IsSetFineNormalUFIn`, `LaverDef.IsMinTransClosureIn`,
  `LaverDef.IsCollapseWitnessIn`, `LaverDef.GuessedByFineNormalIn`, `LaverDef.IsCounterexIn`,
  `LaverDef.LaverSpecIn`.
- `LaverDef.isTransDef_laverSpecIn`, `LaverDef.isCardIn_iff_univ`, `LaverDef.hasSmallTCIn_iff_univ`,
  `LaverDef.guessedByFineNormalIn_iff_univ`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal FirstOrder FirstOrder.Language Ordinal

namespace LaverDef

/-! ### 1. Uniform First-Order Definability over Transitive Classes -/

section TransDef

/-- A family of $n$-ary relations on `ZFClass.{u}` is uniformly first-order definable over
transitive classes if some $\mathcal{L}_{\in}$-formula `φ : Language.set.Formula (Fin n)` realizes
it on every transitive class `M : ZFClass.{u}`. -/
def IsTransDef (n : ℕ) (P : ZFClass.{u} → (Fin n → ZFSet.{u}) → Prop) : Prop :=
  ∃ φ : Language.set.Formula (Fin n),
    ∀ (M : ZFClass.{u}), M.IsTransitiveClass →
      ∀ xs : Fin n → M, φ.Realize xs ↔ P M (fun i ↦ (xs i).1)

theorem IsTransDef.congr {n : ℕ} {P Q : ZFClass.{u} → (Fin n → ZFSet.{u}) → Prop}
    (hP : IsTransDef n P)
    (heq : ∀ (M : ZFClass.{u}), M.IsTransitiveClass →
      ∀ xs : Fin n → M, P M (fun i ↦ (xs i).1) ↔ Q M (fun i ↦ (xs i).1)) :
    IsTransDef n Q := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨φ, fun M hM xs ↦ (hφ M hM xs).trans (heq M hM xs)⟩

theorem IsTransDef.of_eq {n : ℕ} (i j : Fin n) :
    IsTransDef.{u} n fun _ xs ↦ xs i = xs j :=
  ⟨Term.equal (Term.var i) (Term.var j), fun _ _ xs ↦ by
    simp only [Formula.realize_equal, Term.realize_var, Subtype.ext_iff]⟩

theorem IsTransDef.of_mem {n : ℕ} (i j : Fin n) :
    IsTransDef.{u} n fun _ xs ↦ xs i ∈ xs j :=
  ⟨Relations.formula₂ Language.memSymb (Term.var i) (Term.var j), fun _ _ xs ↦ by
    simp only [Relations.formula₂, Relations.formula, Formula.Realize, BoundedFormula.realize_rel,
      Term.realize_relabel, Function.comp_apply, Sum.elim_inl, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, ZFClass.relMap_memSymb]⟩

theorem IsTransDef.not {n : ℕ} {P : ZFClass.{u} → (Fin n → ZFSet.{u}) → Prop}
    (hP : IsTransDef n P) : IsTransDef n fun M xs ↦ ¬ P M xs := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨∼φ, fun M hM xs ↦ by
    simpa only [Formula.Realize, BoundedFormula.realize_not] using (hφ M hM xs).not⟩

theorem IsTransDef.and {n : ℕ} {P Q : ZFClass.{u} → (Fin n → ZFSet.{u}) → Prop}
    (hP : IsTransDef n P) (hQ : IsTransDef n Q) :
    IsTransDef n fun M xs ↦ P M xs ∧ Q M xs := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ ⊓ ψ, fun M hM xs ↦ by
    simpa only [Formula.Realize, BoundedFormula.realize_inf] using
      and_congr (hφ M hM xs) (hψ M hM xs)⟩

theorem IsTransDef.or {n : ℕ} {P Q : ZFClass.{u} → (Fin n → ZFSet.{u}) → Prop}
    (hP : IsTransDef n P) (hQ : IsTransDef n Q) :
    IsTransDef n fun M xs ↦ P M xs ∨ Q M xs := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ ⊔ ψ, fun M hM xs ↦ by
    simpa only [Formula.Realize, BoundedFormula.realize_sup] using
      or_congr (hφ M hM xs) (hψ M hM xs)⟩

theorem IsTransDef.imp {n : ℕ} {P Q : ZFClass.{u} → (Fin n → ZFSet.{u}) → Prop}
    (hP : IsTransDef n P) (hQ : IsTransDef n Q) :
    IsTransDef n fun M xs ↦ P M xs → Q M xs := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ ⟹ ψ, fun M hM xs ↦ by
    simpa only [Formula.Realize, BoundedFormula.realize_imp] using
      imp_congr (hφ M hM xs) (hψ M hM xs)⟩

theorem IsTransDef.iff {n : ℕ} {P Q : ZFClass.{u} → (Fin n → ZFSet.{u}) → Prop}
    (hP : IsTransDef n P) (hQ : IsTransDef n Q) :
    IsTransDef n fun M xs ↦ P M xs ↔ Q M xs :=
  (hP.imp hQ).and (hQ.imp hP) |>.congr fun _ _ _ ↦ iff_iff_implies_and_implies.symm

theorem IsTransDef.relabel {m n : ℕ} {P : ZFClass.{u} → (Fin m → ZFSet.{u}) → Prop}
    (hP : IsTransDef m P) (f : Fin m → Fin n) :
    IsTransDef n fun M xs ↦ P M (xs ∘ f) := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨φ.relabel f, fun M hM xs ↦ by
    rw [Formula.realize_relabel]
    exact hφ M hM (xs ∘ f)⟩

private lemma sumElim_snoc_relabel {n : ℕ} {α : Type*} (xs : Fin n → α) (a : α) :
    Sum.elim xs (Fin.snoc (α := fun _ ↦ α) (default : Fin 0 → α) a ∘ Fin.castAdd 0) ∘
      (Fin.lastCases (Sum.inr (0 : Fin 1)) Sum.inl : Fin (n + 1) → Fin n ⊕ Fin 1) =
    Fin.snoc (α := fun _ ↦ α) xs a := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc]
  · simp [Fin.snoc]

theorem IsTransDef.ex {n : ℕ} {P : ZFClass.{u} → (Fin (n + 1) → ZFSet.{u}) → Prop}
    (hP : IsTransDef (n + 1) P) :
    IsTransDef n fun M xs ↦ ∃ a ∈ M, P M (Fin.snoc xs a) := by
  obtain ⟨φ, hφ⟩ := hP
  let g : Fin (n + 1) → Fin n ⊕ Fin 1 := Fin.lastCases (Sum.inr 0) Sum.inl
  refine ⟨(BoundedFormula.relabel g φ).ex, fun M hM xs ↦ ?_⟩
  rw [Formula.Realize, BoundedFormula.realize_ex]
  constructor
  · rintro ⟨a, ha⟩
    rw [BoundedFormula.realize_relabel, sumElim_snoc_relabel] at ha
    have hfin : (Fin.snoc (α := fun _ ↦ M) (default : Fin 0 → M) a ∘ Fin.natAdd 1) = default :=
      funext finZeroElim
    rw [hfin] at ha
    have h1 := (hφ M hM (Fin.snoc (α := fun _ ↦ M) xs a)).mp ha
    have hsnoc : (fun i : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ M) xs a i).1) =
        Fin.snoc (fun i : Fin n ↦ (xs i).1) a.1 := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    rw [hsnoc] at h1
    exact ⟨a.1, a.2, h1⟩
  · rintro ⟨a, haM, hPa⟩
    let a' : M := ⟨a, haM⟩
    refine ⟨a', ?_⟩
    rw [BoundedFormula.realize_relabel, sumElim_snoc_relabel]
    have hfin : (Fin.snoc (α := fun _ ↦ M) (default : Fin 0 → M) a' ∘ Fin.natAdd 1) = default :=
      funext finZeroElim
    rw [hfin]
    have hsnoc : (fun i : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ M) xs a' i).1) =
        Fin.snoc (fun i : Fin n ↦ (xs i).1) a := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [a']
    exact (hφ M hM (Fin.snoc (α := fun _ ↦ M) xs a')).mpr (hsnoc ▸ hPa)

theorem IsTransDef.all {n : ℕ} {P : ZFClass.{u} → (Fin (n + 1) → ZFSet.{u}) → Prop}
    (hP : IsTransDef (n + 1) P) :
    IsTransDef n fun M xs ↦ ∀ a ∈ M, P M (Fin.snoc xs a) :=
  hP.not.ex.not.congr fun _ _ _ ↦ by push Not; rfl

theorem IsTransDef.exMem {n : ℕ} (k : Fin n)
    {P : ZFClass.{u} → (Fin (n + 1) → ZFSet.{u}) → Prop}
    (hP : IsTransDef (n + 1) P) :
    IsTransDef n fun M xs ↦ ∃ a ∈ xs k, P M (Fin.snoc xs a) := by
  have h := ((IsTransDef.of_mem (Fin.last n) k.castSucc).and hP).ex
  refine h.congr fun M hM xs ↦ ?_
  constructor
  · rintro ⟨a, _, ham, hPa⟩
    rw [Fin.snoc_last, Fin.snoc_castSucc] at ham
    exact ⟨a, ham, hPa⟩
  · rintro ⟨a, ham, hPa⟩
    refine ⟨a, hM.mem_of_mem (xs k).2 ham, ?_, hPa⟩
    rw [Fin.snoc_last, Fin.snoc_castSucc]
    exact ham

theorem IsTransDef.allMem {n : ℕ} (k : Fin n)
    {P : ZFClass.{u} → (Fin (n + 1) → ZFSet.{u}) → Prop}
    (hP : IsTransDef (n + 1) P) :
    IsTransDef n fun M xs ↦ ∀ a ∈ xs k, P M (Fin.snoc xs a) := by
  have h := ((IsTransDef.of_mem (Fin.last n) k.castSucc).imp hP).all
  refine h.congr fun M hM xs ↦ ?_
  constructor
  · intro hall a ham
    have h1 := hall a (hM.mem_of_mem (xs k).2 ham)
    rw [Fin.snoc_last, Fin.snoc_castSucc] at h1
    exact h1 ham
  · intro hall a _ ham
    rw [Fin.snoc_last, Fin.snoc_castSucc] at ham
    exact hall a ham

/-- Transfer of any uniformly definable relation along an elementary embedding `j : V → M` into a
transitive class `M`. -/
theorem IsTransDef.transfer {n : ℕ} {P : ZFClass.{u} → (Fin n → ZFSet.{u}) → Prop}
    (hP : IsTransDef n P) {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {j : ZFSet.{u} → ZFSet.{u}} (hj : ZFClass.IsElementaryEmbedding Set.univ M j)
    (xs : Fin n → ZFSet.{u}) :
    P Set.univ xs ↔ P M (j ∘ xs) := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨hjM, helem⟩ := hj
  let uxs : Fin n → (Set.univ : ZFClass.{u}) := fun i ↦ ⟨xs i, trivial⟩
  have h1 := hφ Set.univ ZFClass.isTransitiveClass_univ uxs
  have h2 := helem (BoundedFormula.relabel Sum.inr φ) uxs
  have h3 := Formula.realize_relabel_sumInr (M := (Set.univ : ZFClass.{u})) (v := Empty.elim) φ
    (x := uxs)
  have h4 := Formula.realize_relabel_sumInr (M := M) (v := Empty.elim) φ
    (x := fun i ↦ ⟨j (xs i), hjM _ trivial⟩)
  have h5 := hφ M hM (fun i ↦ ⟨j (xs i), hjM _ trivial⟩)
  exact h1.symm.trans (h3.symm.trans (h2.trans (h4.trans h5)))

end TransDef

/-! ### 2. Set-Theoretic Predicates and Uniform Definability -/

section Predicates

/-- `f` is a set-theoretic function `D → R`. -/
def IsFunc (D R f : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ a ∈ D, ∃ b ∈ R, p = ZFSet.pair a b) ∧
  (∀ a ∈ D, ∃ b ∈ R, ZFSet.pair a b ∈ f ∧ ∀ b' ∈ R, ZFSet.pair a b' ∈ f → b' = b)

/-- `f` is an injective set-theoretic function `D → R`. -/
def IsZFInj (D R f : ZFSet.{u}) : Prop :=
  IsFunc D R f ∧
  ∀ a₁ ∈ D, ∀ a₂ ∈ D, ∀ b ∈ R, ZFSet.pair a₁ b ∈ f → ZFSet.pair a₂ b ∈ f → a₁ = a₂

/-- `f` is a bijective set-theoretic function `D → R`. -/
def IsZFBij (D R f : ZFSet.{u}) : Prop :=
  IsZFInj D R f ∧ ∀ b ∈ R, ∃ a ∈ D, ZFSet.pair a b ∈ f

/-- `G` is the restriction of the relation `F` to pairs with first coordinate in `α`. -/
def IsRestr (F α G : ZFSet.{u}) : Prop :=
  (∀ p ∈ G, p ∈ F ∧ ∃ β ∈ α, ∃ u ∈ p, ∃ y ∈ u, p = ZFSet.pair β y) ∧
  (∀ p ∈ F, (∃ β ∈ α, ∃ u ∈ p, ∃ y ∈ u, p = ZFSet.pair β y) → p ∈ G)

/-- `t = s ∩ α`. -/
def IsInterEq (s α t : ZFSet.{u}) : Prop :=
  (∀ u ∈ t, u ∈ s ∧ u ∈ α) ∧ (∀ u ∈ s, u ∈ α → u ∈ t)

/-- Pointwise membership witness `g₁(s) ∈ g₂(s)` with values in `R`. -/
def PairMemAt (R g₁ g₂ s : ZFSet.{u}) : Prop :=
  ∃ u ∈ R, ∃ v ∈ R, ZFSet.pair s u ∈ g₁ ∧ ZFSet.pair s v ∈ g₂ ∧ u ∈ v

/-- Pointwise equality witness `g₁(s) = g₂(s)` with values in `R`. -/
def PairEqAt (R g₁ g₂ s : ZFSet.{u}) : Prop :=
  ∃ u ∈ R, ZFSet.pair s u ∈ g₁ ∧ ZFSet.pair s u ∈ g₂

/-- `c` is a cardinal inside `M`. -/
def IsCardIn (M : ZFClass.{u}) (c : ZFSet.{u}) : Prop :=
  c.IsOrdinal ∧ ∀ β ∈ c, ¬ ∃ f ∈ M, IsZFBij β c f

/-- `c` is an uncountable cardinal inside `M`. -/
def IsUncountableCardIn (M : ZFClass.{u}) (c : ZFSet.{u}) : Prop :=
  IsCardIn M c ∧
  ∃ w ∈ c, w.IsOrdinal ∧ (∃ z ∈ w, z = ∅) ∧ (∀ α ∈ w, ∃ β ∈ w, α ∈ β)

/-- `x` has transitive closure injecting into `lam` inside `M`. -/
def HasSmallTCIn (M : ZFClass.{u}) (lam x : ZFSet.{u}) : Prop :=
  ∃ T ∈ M, T.IsTransitive ∧ x ∈ T ∧ ∃ f ∈ M, IsZFInj T lam f

/-- `pSet` equals `P_α(lam)` inside `M`. -/
def IsSmallSubsetsSetIn (M : ZFClass.{u}) (α lam pSet : ZFSet.{u}) : Prop :=
  ∀ s ∈ M, s ∈ pSet ↔ s ⊆ lam ∧ ∃ β ∈ α, ∃ b ∈ M, IsZFBij β s b

/-- `uSet` is a fine normal `α`-complete ultrafilter on `pSet = P_α(lam)` inside `M`. -/
def IsSetFineNormalUFIn (M : ZFClass.{u}) (α lam pSet uSet : ZFSet.{u}) : Prop :=
  (∀ A ∈ uSet, A ⊆ pSet) ∧
  (¬ ∃ e ∈ uSet, e = ∅) ∧
  pSet ∈ uSet ∧
  (∀ A ∈ uSet, ∀ B ∈ uSet, ∃ C ∈ uSet, C ⊆ A ∧ C ⊆ B) ∧
  (∀ A ∈ uSet, ∀ B ∈ M, B ⊆ pSet → A ⊆ B → B ∈ uSet) ∧
  (∀ A ∈ M, A ⊆ pSet → A ∈ uSet ∨ ∃ B ∈ uSet, ∀ s ∈ A, s ∉ B) ∧
  (∀ γ ∈ α, ∀ f ∈ M, IsFunc pSet γ f → ∃ β ∈ γ, ∃ A ∈ uSet, ∀ s ∈ A, ZFSet.pair s β ∈ f) ∧
  (∀ a ∈ lam, ∃ A ∈ uSet, ∀ s ∈ A, a ∈ s) ∧
  (∀ f ∈ M, IsFunc pSet lam f →
    (∃ A ∈ uSet, ∀ s ∈ A, ∃ a ∈ s, ZFSet.pair s a ∈ f) →
    ∃ a ∈ lam, ∃ B ∈ uSet, ∀ s ∈ B, ZFSet.pair s a ∈ f)

/-- `R` is the minimal transitive superset of `F` containing `∅` inside `M`. -/
def IsMinTransClosureIn (M : ZFClass.{u}) (F R : ZFSet.{u}) : Prop :=
  R.IsTransitive ∧ (∃ e ∈ R, e = ∅) ∧ F ⊆ R ∧
  ∀ R' ∈ M, R' ⊆ R → R'.IsTransitive → (∃ e ∈ R', e = ∅) → F ⊆ R' → R' = R

/-- `(T, Ψ)` witnesses that `x` is represented in the `uSet`-ultrapower by `g_x` with
`⟨s ∩ α, g_x(s)⟩ ∈ F` for `uSet`-a.e. `s`. -/
def IsCollapseWitnessIn (M : ZFClass.{u}) (α F R pSet uSet x T Ψ : ZFSet.{u}) : Prop :=
  (x ∈ T ∧ T.IsTransitive) ∧
  (∀ z ∈ T, ∃ g ∈ M, ZFSet.pair z g ∈ Ψ ∧ IsFunc pSet R g ∧
    ∀ g' ∈ M, ZFSet.pair z g' ∈ Ψ → g' = g) ∧
  (∀ g ∈ M, ZFSet.pair x g ∈ Ψ →
    ∃ A ∈ uSet, ∀ s ∈ A, ∃ w ∈ R, ∃ t ∈ M,
      ZFSet.pair s w ∈ g ∧ IsInterEq s α t ∧ ZFSet.pair t w ∈ F) ∧
  (∀ y ∈ T, ∀ z ∈ T, y ∈ z →
    ∀ g₁ ∈ M, ∀ g₂ ∈ M, ZFSet.pair y g₁ ∈ Ψ → ZFSet.pair z g₂ ∈ Ψ →
      ∃ A ∈ uSet, ∀ s ∈ A, PairMemAt R g₁ g₂ s) ∧
  (∀ z ∈ T, ∀ g₂ ∈ M, ZFSet.pair z g₂ ∈ Ψ →
    ∀ g₁ ∈ M, IsFunc pSet R g₁ →
      (∃ A ∈ uSet, ∀ s ∈ A, PairMemAt R g₁ g₂ s) →
      ∃ y ∈ z, ∀ g₀ ∈ M, ZFSet.pair y g₀ ∈ Ψ → ∃ B ∈ uSet, ∀ s ∈ B, PairEqAt R g₁ g₀ s)

/-- Inside `M`, there is a fine normal ultrafilter on `P_α(lam)` whose ultrapower guesses
`⟨α, x⟩ ∈ j(F)`. -/
def GuessedByFineNormalIn (M : ZFClass.{u}) (α lam F x : ZFSet.{u}) : Prop :=
  ∃ pSet ∈ M, ∃ uSet ∈ M, ∃ R ∈ M, ∃ T ∈ M, ∃ Ψ ∈ M,
    IsSmallSubsetsSetIn M α lam pSet ∧
    IsSetFineNormalUFIn M α lam pSet uSet ∧
    IsMinTransClosureIn M F R ∧
    IsCollapseWitnessIn M α F R pSet uSet x T Ψ

/-- `(lam, x)` is a counterexample below `δ` to `G` being a Laver function at `α` inside `M`. -/
def IsCounterexIn (M : ZFClass.{u}) (δ α G lam x : ZFSet.{u}) : Prop :=
  IsUncountableCardIn M α ∧
  lam ∈ δ ∧
  IsCardIn M lam ∧
  α ⊆ lam ∧
  HasSmallTCIn M lam x ∧
  ¬ GuessedByFineNormalIn M α lam G x

/-- Laver's first-order recursive specification of a universal guessing function `F` on `δ`. -/
def LaverSpecIn (M : ZFClass.{u}) (δ F : ZFSet.{u}) : Prop :=
  (∀ p ∈ F, ∃ α ∈ δ, ∃ u ∈ p, ∃ y ∈ u, p = ZFSet.pair α y) ∧
  (∀ α ∈ δ, ∃ y ∈ M, ZFSet.pair α y ∈ F ∧ ∀ y' ∈ M, ZFSet.pair α y' ∈ F → y' = y) ∧
  (∀ α ∈ δ, ∀ G ∈ M, IsRestr F α G →
    (∃ lam ∈ M, ∃ x ∈ M, IsCounterexIn M δ α G lam x) →
    ∃ lam₀ ∈ M,
      (∀ lam' ∈ lam₀, ¬ ∃ x' ∈ M, IsCounterexIn M δ α G lam' x') ∧
      ∀ y ∈ M, ZFSet.pair α y ∈ F → IsCounterexIn M δ α G lam₀ y)

@[simp]
theorem isRestr_iff {F α G : ZFSet.{u}} :
    IsRestr F α G ↔ ∀ p, p ∈ G ↔ p ∈ F ∧ ∃ β ∈ α, ∃ y, p = ZFSet.pair β y := by
  have hpair : ∀ p : ZFSet.{u},
      (∃ β ∈ α, ∃ u ∈ p, ∃ y ∈ u, p = ZFSet.pair β y) ↔
      ∃ β ∈ α, ∃ y, p = ZFSet.pair β y := fun p ↦ by
    constructor
    · rintro ⟨β, hβ, _, _, y, _, rfl⟩
      exact ⟨β, hβ, y, rfl⟩
    · rintro ⟨β, hβ, y, rfl⟩
      refine ⟨β, hβ, ({β, y} : ZFSet.{u}), ?_, y, ?_, rfl⟩
      · exact ZFSet.mem_pair.mpr (.inr rfl)
      · exact ZFSet.mem_pair.mpr (.inr rfl)
  simp only [IsRestr, hpair]
  exact ⟨fun ⟨h1, h2⟩ p ↦ ⟨h1 p, fun ⟨hF, hex⟩ ↦ h2 p hF hex⟩,
    fun h ↦ ⟨fun p hp ↦ (h p).mp hp, fun p hF hex ↦ (h p).mpr ⟨hF, hex⟩⟩⟩

@[simp]
theorem isInterEq_iff {s α t : ZFSet.{u}} :
    IsInterEq s α t ↔ ∀ u, u ∈ t ↔ u ∈ s ∧ u ∈ α :=
  ⟨fun ⟨h1, h2⟩ u ↦ ⟨h1 u, fun ⟨hs, hα⟩ ↦ h2 u hs hα⟩,
    fun h ↦ ⟨fun u hu ↦ (h u).mp hu, fun u hs hα ↦ (h u).mpr ⟨hs, hα⟩⟩⟩

/-! #### Uniform definability proofs -/

theorem isTransDef_subset : IsTransDef.{u} 2 fun _ xs ↦ xs 0 ⊆ xs 1 := by
  have h := (IsTransDef.of_mem (n := 3) 2 1).allMem 0
  exact h.congr fun _ _ _ ↦ Iff.rfl

theorem isTransDef_empty : IsTransDef.{u} 1 fun _ xs ↦ xs 0 = ∅ := by
  have h := (IsTransDef.of_eq (n := 2) 1 1).not.allMem 0
  refine h.congr fun _ _ xs ↦ ?_
  change (∀ y ∈ (xs 0).1, y ≠ y) ↔ (xs 0).1 = ∅
  rw [ZFSet.eq_empty]
  exact ⟨fun h1 y hy ↦ h1 y hy rfl, fun h1 y hy _ ↦ h1 y hy⟩

theorem isTransDef_isUpair :
    IsTransDef.{u} 3 fun _ xs ↦ xs 2 = ({xs 0, xs 1} : ZFSet.{u}) := by
  have h3 := ((IsTransDef.of_eq (n := 4) 3 0).or (IsTransDef.of_eq 3 1)).allMem 2
  have h := ((IsTransDef.of_mem (n := 3) 0 2).and (IsTransDef.of_mem 1 2)).and h3
  refine h.congr fun _ _ xs ↦ ?_
  change (((xs 0).1 ∈ (xs 2).1 ∧ (xs 1).1 ∈ (xs 2).1) ∧
      ∀ u ∈ (xs 2).1, u = (xs 0).1 ∨ u = (xs 1).1) ↔ (xs 2).1 = {(xs 0).1, (xs 1).1}
  constructor
  · rintro ⟨⟨h0, h1⟩, hall⟩
    ext u
    rw [ZFSet.mem_pair]
    exact ⟨hall u, by rintro (rfl | rfl) <;> assumption⟩
  · intro hEq
    rw [hEq]
    exact ⟨⟨ZFSet.mem_pair.mpr (.inl rfl), ZFSet.mem_pair.mpr (.inr rfl)⟩,
      fun u hu ↦ ZFSet.mem_pair.mp hu⟩

theorem isTransDef_isPair :
    IsTransDef.{u} 3 fun _ xs ↦ xs 2 = ZFSet.pair (xs 0) (xs 1) := by
  have hbody := (isTransDef_isUpair.relabel (n := 5) ![0, 0, 3]).and
    ((isTransDef_isUpair.relabel (n := 5) ![0, 1, 4]).and
      (isTransDef_isUpair.relabel (n := 5) ![3, 4, 2]))
  have h := (hbody.exMem 2).exMem 2
  refine h.congr fun _ _ xs ↦ ?_
  change (∃ a ∈ (xs 2).1, ∃ b ∈ (xs 2).1,
      a = ({(xs 0).1, (xs 0).1} : ZFSet.{u}) ∧
      b = ({(xs 0).1, (xs 1).1} : ZFSet.{u}) ∧
      (xs 2).1 = ({a, b} : ZFSet.{u})) ↔ (xs 2).1 = ZFSet.pair (xs 0).1 (xs 1).1
  constructor
  · rintro ⟨a, _, b, _, ha, hb, hz⟩
    have ha' : a = ({(xs 0).1} : ZFSet.{u}) := by
      ext u; rw [ha, ZFSet.mem_pair, ZFSet.mem_singleton, or_self]
    rw [hz, ha', hb]
    rfl
  · intro hz
    refine ⟨{(xs 0).1}, ?_, {(xs 0).1, (xs 1).1}, ?_, ?_, rfl, hz⟩
    · rw [hz]; exact ZFSet.mem_pair.mpr (.inl rfl)
    · rw [hz]; exact ZFSet.mem_pair.mpr (.inr rfl)
    · ext u; rw [ZFSet.mem_singleton, ZFSet.mem_pair, or_self]

theorem isTransDef_pairMem :
    IsTransDef.{u} 3 fun _ xs ↦ ZFSet.pair (xs 0) (xs 1) ∈ xs 2 := by
  have h := (isTransDef_isPair.relabel (n := 4) ![0, 1, 3]).exMem 2
  refine h.congr fun _ _ xs ↦ ?_
  change (∃ p ∈ (xs 2).1, p = ZFSet.pair (xs 0).1 (xs 1).1) ↔
    ZFSet.pair (xs 0).1 (xs 1).1 ∈ (xs 2).1
  exact ⟨fun ⟨_, hp, hEq⟩ ↦ hEq ▸ hp, fun hmem ↦ ⟨_, hmem, rfl⟩⟩

theorem isTransDef_isTransitive : IsTransDef.{u} 1 fun _ xs ↦ (xs 0).IsTransitive := by
  have h := (isTransDef_subset.relabel (n := 2) ![1, 0]).allMem 0
  refine h.congr fun _ _ xs ↦ ?_
  change (∀ y ∈ (xs 0).1, y ⊆ (xs 0).1) ↔ (xs 0).1.IsTransitive
  exact ⟨fun h1 y hy z hz ↦ h1 y hy hz, fun h1 y hy z hz ↦ h1.mem_trans hz hy⟩

theorem isTransDef_isOrdinal : IsTransDef.{u} 1 fun _ xs ↦ (xs 0).IsOrdinal := by
  have htri := ((IsTransDef.of_mem (n := 3) 1 2).or
    ((IsTransDef.of_eq 1 2).or (IsTransDef.of_mem 2 1))).allMem 0 |>.allMem 0
  have h := isTransDef_isTransitive.and htri
  refine h.congr fun _ _ xs ↦ ?_
  change ((xs 0).1.IsTransitive ∧
      ∀ a ∈ (xs 0).1, ∀ b ∈ (xs 0).1, a ∈ b ∨ a = b ∨ b ∈ a) ↔ (xs 0).1.IsOrdinal
  rw [ZFSet.isOrdinal_iff_trichotomous]
  refine and_congr Iff.rfl ⟨fun h1 ↦ ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab hba ↦ Subtype.ext ?_⟩,
    fun h1 a ha b hb ↦ ?_⟩
  · rcases h1 a ha b hb with hlt | hEq | hgt
    · exact (hab hlt).elim
    · exact hEq
    · exact (hba hgt).elim
  · rcases trichotomous_of (Subrel (· ∈ ·) (· ∈ (xs 0).1)) ⟨a, ha⟩ ⟨b, hb⟩ with hlt | hEq | hgt
    · exact .inl hlt
    · exact .inr (.inl (congrArg Subtype.val hEq))
    · exact .inr (.inr hgt)

theorem isTransDef_isFunc : IsTransDef.{u} 3 fun _ xs ↦ IsFunc (xs 0) (xs 1) (xs 2) := by
  have h1 := ((isTransDef_isPair.relabel (n := 6) ![4, 5, 3]).exMem 1 |>.exMem 0).allMem 2
  have huniq := ((isTransDef_pairMem.relabel (n := 6) ![3, 5, 2]).imp
    (IsTransDef.of_eq 5 4)).allMem 1
  have h2 := (((isTransDef_pairMem.relabel (n := 5) ![3, 4, 2]).and huniq).exMem 1).allMem 0
  exact (h1.and h2).congr fun _ _ _ ↦ Iff.rfl

theorem isTransDef_isZFInj : IsTransDef.{u} 3 fun _ xs ↦ IsZFInj (xs 0) (xs 1) (xs 2) := by
  have hinj := ((isTransDef_pairMem.relabel (n := 6) ![3, 5, 2]).imp
    ((isTransDef_pairMem.relabel (n := 6) ![4, 5, 2]).imp
      (IsTransDef.of_eq 3 4))).allMem 1 |>.allMem 0 |>.allMem 0
  exact (isTransDef_isFunc.and hinj).congr fun _ _ _ ↦ Iff.rfl

theorem isTransDef_isZFBij : IsTransDef.{u} 3 fun _ xs ↦ IsZFBij (xs 0) (xs 1) (xs 2) := by
  have hsurj := ((isTransDef_pairMem.relabel (n := 5) ![4, 3, 2]).exMem 0).allMem 1
  exact (isTransDef_isZFInj.and hsurj).congr fun _ _ _ ↦ Iff.rfl

theorem isTransDef_isRestr : IsTransDef.{u} 3 fun _ xs ↦ IsRestr (xs 0) (xs 1) (xs 2) := by
  have hex : IsTransDef.{u} 4 fun _ xs ↦
      ∃ β ∈ xs 1, ∃ u ∈ xs 3, ∃ y ∈ u, xs 3 = ZFSet.pair β y :=
    (((isTransDef_isPair.relabel (n := 7) ![4, 6, 3]).exMem 5 |>.exMem 3).exMem 1).congr
      fun _ _ _ ↦ Iff.rfl
  have h1 := ((IsTransDef.of_mem (n := 4) 3 0).and hex).allMem 2
  have h2 := (hex.imp (IsTransDef.of_mem (n := 4) 3 2)).allMem 0
  exact (h1.and h2).congr fun _ _ _ ↦ Iff.rfl

theorem isTransDef_isInterEq : IsTransDef.{u} 3 fun _ xs ↦ IsInterEq (xs 0) (xs 1) (xs 2) := by
  have h1 := ((IsTransDef.of_mem (n := 4) 3 0).and (IsTransDef.of_mem 3 1)).allMem 2
  have h2 := ((IsTransDef.of_mem (n := 4) 3 1).imp (IsTransDef.of_mem 3 2)).allMem 0
  exact (h1.and h2).congr fun _ _ _ ↦ Iff.rfl

theorem isTransDef_pairMemAt :
    IsTransDef.{u} 4 fun _ xs ↦ PairMemAt (xs 0) (xs 1) (xs 2) (xs 3) := by
  have h := (((isTransDef_pairMem.relabel (n := 6) ![3, 4, 1]).and
    ((isTransDef_pairMem.relabel (n := 6) ![3, 5, 2]).and
      (IsTransDef.of_mem 4 5))).exMem 0).exMem 0
  exact h.congr fun _ _ _ ↦ Iff.rfl

theorem isTransDef_pairEqAt :
    IsTransDef.{u} 4 fun _ xs ↦ PairEqAt (xs 0) (xs 1) (xs 2) (xs 3) := by
  have h := ((isTransDef_pairMem.relabel (n := 5) ![3, 4, 1]).and
    (isTransDef_pairMem.relabel (n := 5) ![3, 4, 2])).exMem 0
  exact h.congr fun _ _ _ ↦ Iff.rfl

/-- `IsCardIn` is uniformly first-order definable over transitive classes. -/
theorem isTransDef_isCardIn : IsTransDef.{u} 1 fun M xs ↦ IsCardIn M (xs 0) := by
  have hnb := ((isTransDef_isZFBij.relabel (n := 3) ![1, 0, 2]).ex.not).allMem 0
  exact (isTransDef_isOrdinal.and hnb).congr fun _ _ _ ↦ Iff.rfl

/-- `IsUncountableCardIn` is uniformly first-order definable over transitive classes. -/
theorem isTransDef_isUncountableCardIn :
    IsTransDef.{u} 1 fun M xs ↦ IsUncountableCardIn M (xs 0) := by
  have hz := (isTransDef_empty.relabel (n := 3) ![2]).exMem 1
  have hlim := ((IsTransDef.of_mem (n := 4) 2 3).exMem 1).allMem 1
  have hw := ((isTransDef_isOrdinal.relabel (n := 2) ![1]).and (hz.and hlim)).exMem 0
  exact (isTransDef_isCardIn.and hw).congr fun _ _ _ ↦ Iff.rfl

/-- `HasSmallTCIn` is uniformly first-order definable over transitive classes. -/
theorem isTransDef_hasSmallTCIn :
    IsTransDef.{u} 2 fun M xs ↦ HasSmallTCIn M (xs 0) (xs 1) := by
  have h := (((isTransDef_isTransitive.relabel (n := 3) ![2]).and
    ((IsTransDef.of_mem 1 2).and
      ((isTransDef_isZFInj.relabel (n := 4) ![2, 0, 3]).ex))).ex)
  exact h.congr fun _ _ _ ↦ Iff.rfl

/-- `IsSmallSubsetsSetIn` is uniformly first-order definable over transitive classes. -/
theorem isTransDef_isSmallSubsetsSetIn :
    IsTransDef.{u} 3 fun M xs ↦ IsSmallSubsetsSetIn M (xs 0) (xs 1) (xs 2) := by
  have hrhs := (isTransDef_subset.relabel (n := 4) ![3, 1]).and
    (((isTransDef_isZFBij.relabel (n := 6) ![4, 3, 5]).ex).exMem 0)
  have h := ((IsTransDef.of_mem (n := 4) 3 2).iff hrhs).all
  exact h.congr fun _ _ _ ↦ Iff.rfl

/-- `IsSetFineNormalUFIn` is uniformly first-order definable over transitive classes. -/
theorem isTransDef_isSetFineNormalUFIn :
    IsTransDef.{u} 4 fun M xs ↦ IsSetFineNormalUFIn M (xs 0) (xs 1) (xs 2) (xs 3) := by
  have hc1 := (isTransDef_subset.relabel (n := 5) ![4, 2]).allMem 3
  have hc2 := ((isTransDef_empty.relabel (n := 5) ![4]).exMem 3).not
  have hc3 := IsTransDef.of_mem (n := 4) 2 3
  have hc4 := (((isTransDef_subset.relabel (n := 7) ![6, 4]).and
    (isTransDef_subset.relabel (n := 7) ![6, 5])).exMem 3).allMem 3 |>.allMem 3
  have hc5 := ((isTransDef_subset.relabel (n := 6) ![5, 2]).imp
    ((isTransDef_subset.relabel (n := 6) ![4, 5]).imp
      (IsTransDef.of_mem 5 3))).all |>.allMem 3
  have hc6 := ((isTransDef_subset.relabel (n := 5) ![4, 2]).imp
    ((IsTransDef.of_mem 4 3).or
      (((IsTransDef.of_mem (n := 7) 6 5).not.allMem 4).exMem 3))).all
  have hc7 := ((isTransDef_isFunc.relabel (n := 6) ![2, 4, 5]).imp
    ((((isTransDef_pairMem.relabel (n := 9) ![8, 6, 5]).allMem 7).exMem 3).exMem 4)).all
    |>.allMem 0
  have hc8 := (((IsTransDef.of_mem (n := 7) 4 6).allMem 5).exMem 3).allMem 1
  have hc9_prem := (((isTransDef_pairMem.relabel (n := 8) ![6, 7, 4]).exMem 6).allMem 5).exMem 3
  have hc9_conc := (((isTransDef_pairMem.relabel (n := 8) ![7, 5, 4]).allMem 6).exMem 3).exMem 1
  have hc9 := ((isTransDef_isFunc.relabel (n := 5) ![2, 1, 4]).imp
    (hc9_prem.imp hc9_conc)).all
  exact (hc1.and (hc2.and (hc3.and (hc4.and (hc5.and (hc6.and (hc7.and (hc8.and hc9)))))))).congr
    fun _ _ _ ↦ Iff.rfl

/-- `IsMinTransClosureIn` is uniformly first-order definable over transitive classes. -/
theorem isTransDef_isMinTransClosureIn :
    IsTransDef.{u} 2 fun M xs ↦ IsMinTransClosureIn M (xs 0) (xs 1) := by
  have he1 := (isTransDef_empty.relabel (n := 3) ![2]).exMem 1
  have he2 := (isTransDef_empty.relabel (n := 4) ![3]).exMem 2
  have hmin := ((isTransDef_subset.relabel (n := 3) ![2, 1]).imp
    ((isTransDef_isTransitive.relabel (n := 3) ![2]).imp
      (he2.imp ((isTransDef_subset.relabel (n := 3) ![0, 2]).imp
        (IsTransDef.of_eq 2 1))))).all
  exact ((isTransDef_isTransitive.relabel (n := 2) ![1]).and
    (he1.and ((isTransDef_subset.relabel (n := 2) ![0, 1]).and hmin))).congr fun _ _ _ ↦ Iff.rfl

/-- `IsCollapseWitnessIn` is uniformly first-order definable over transitive classes. -/
theorem isTransDef_isCollapseWitnessIn :
    IsTransDef.{u} 8 fun M xs ↦
      IsCollapseWitnessIn M (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7) := by
  have hc1 := (IsTransDef.of_mem (n := 8) 5 6).and (isTransDef_isTransitive.relabel (n := 8) ![6])
  have hc2_uniq := ((isTransDef_pairMem.relabel (n := 11) ![8, 10, 7]).imp
    (IsTransDef.of_eq 10 9)).all
  have hc2 := (((isTransDef_pairMem.relabel (n := 10) ![8, 9, 7]).and
    ((isTransDef_isFunc.relabel (n := 10) ![3, 2, 9]).and hc2_uniq)).ex).allMem 6
  have hc3_in := (((isTransDef_pairMem.relabel (n := 13) ![10, 11, 8]).and
    ((isTransDef_isInterEq.relabel (n := 13) ![10, 0, 12]).and
      (isTransDef_pairMem.relabel (n := 13) ![12, 11, 1]))).ex).exMem 2
  have hc3 := ((isTransDef_pairMem.relabel (n := 9) ![5, 8, 7]).imp
    ((hc3_in.allMem 9).exMem 4)).all
  have hc4_in := ((isTransDef_pairMemAt.relabel (n := 14) ![2, 10, 11, 13]).allMem 12).exMem 4
  have hc4 := (((IsTransDef.of_mem (n := 10) 8 9).imp
    (((isTransDef_pairMem.relabel (n := 12) ![8, 10, 7]).imp
      ((isTransDef_pairMem.relabel (n := 12) ![9, 11, 7]).imp hc4_in)).all).all).allMem 6).allMem 6
  have hc5_prem := ((isTransDef_pairMemAt.relabel (n := 13) ![2, 10, 9, 12]).allMem 11).exMem 4
  have hc5_eq := ((isTransDef_pairEqAt.relabel (n := 15) ![2, 10, 12, 14]).allMem 13).exMem 4
  have hc5_conc := (((isTransDef_pairMem.relabel (n := 13) ![11, 12, 7]).imp hc5_eq).all).exMem 8
  have hc5 := (((isTransDef_pairMem.relabel (n := 10) ![8, 9, 7]).imp
    (((isTransDef_isFunc.relabel (n := 11) ![3, 2, 10]).imp
      (hc5_prem.imp hc5_conc)).all)).all).allMem 6
  exact (hc1.and (hc2.and (hc3.and (hc4.and hc5)))).congr fun _ _ _ ↦ Iff.rfl

/-- `GuessedByFineNormalIn` is uniformly first-order definable over transitive classes. -/
theorem isTransDef_guessedByFineNormalIn :
    IsTransDef.{u} 4 fun M xs ↦ GuessedByFineNormalIn M (xs 0) (xs 1) (xs 2) (xs 3) := by
  have hbody := (isTransDef_isSmallSubsetsSetIn.relabel (n := 9) ![0, 1, 4]).and
    ((isTransDef_isSetFineNormalUFIn.relabel (n := 9) ![0, 1, 4, 5]).and
      ((isTransDef_isMinTransClosureIn.relabel (n := 9) ![2, 6]).and
        (isTransDef_isCollapseWitnessIn.relabel (n := 9) ![0, 2, 6, 4, 5, 3, 7, 8])))
  exact hbody.ex.ex.ex.ex.ex.congr fun _ _ _ ↦ Iff.rfl

/-- `IsCounterexIn` is uniformly first-order definable over transitive classes. -/
theorem isTransDef_isCounterexIn :
    IsTransDef.{u} 5 fun M xs ↦ IsCounterexIn M (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) := by
  have h := (isTransDef_isUncountableCardIn.relabel (n := 5) ![1]).and
    ((IsTransDef.of_mem 3 0).and
      ((isTransDef_isCardIn.relabel (n := 5) ![3]).and
        ((isTransDef_subset.relabel (n := 5) ![1, 3]).and
          ((isTransDef_hasSmallTCIn.relabel (n := 5) ![3, 4]).and
            (isTransDef_guessedByFineNormalIn.relabel (n := 5) ![1, 3, 2, 4]).not))))
  exact h.congr fun _ _ _ ↦ Iff.rfl

/-- Laver's first-order guessing specification `LaverSpecIn` is uniformly first-order definable
over transitive classes. -/
theorem isTransDef_laverSpecIn :
    IsTransDef.{u} 2 fun M xs ↦ LaverSpecIn M (xs 0) (xs 1) := by
  have hc1 := ((((isTransDef_isPair.relabel (n := 6) ![3, 5, 2]).exMem 4).exMem 2).exMem 0).allMem 1
  have hc2_u := ((isTransDef_pairMem.relabel (n := 5) ![2, 4, 1]).imp
    (IsTransDef.of_eq 4 3)).all
  have hc2 := (((isTransDef_pairMem.relabel (n := 4) ![2, 3, 1]).and hc2_u).ex).allMem 0
  have hc3_ex := ((isTransDef_isCounterexIn.relabel (n := 6) ![0, 2, 3, 4, 5]).ex).ex
  have hc3_min := (((isTransDef_isCounterexIn.relabel (n := 7) ![0, 2, 3, 5, 6]).ex).not).allMem 4
  have hc3_val := ((isTransDef_pairMem.relabel (n := 6) ![2, 5, 1]).imp
    (isTransDef_isCounterexIn.relabel (n := 6) ![0, 2, 3, 4, 5])).all
  have hc3 := (((isTransDef_isRestr.relabel (n := 4) ![1, 2, 3]).imp
    (hc3_ex.imp ((hc3_min.and hc3_val).ex))).all).allMem 0
  exact (hc1.and (hc2.and hc3)).congr fun _ _ _ ↦ Iff.rfl

end Predicates

/-! ### 3. Rank Bounds and $V_\delta$-Absoluteness -/

section Absoluteness

/-- Ordered pair rank bound below any limit ordinal. -/
theorem rank_orderedPair_lt {a b : ZFSet.{u}} {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    (ha : a.rank < δ) (hb : b.rank < δ) : (ZFSet.pair a b).rank < δ := by
  have hs1 : ({a} : ZFSet.{u}).rank < δ := by
    rw [ZFSet.rank_singleton]; exact hδ.succ_lt ha
  have hs2 : ({a, b} : ZFSet.{u}).rank < δ := by
    rw [ZFSet.rank_pair]; exact max_lt (hδ.succ_lt ha) (hδ.succ_lt hb)
  change ({{a}, {a, b}} : ZFSet.{u}).rank < δ
  rw [ZFSet.rank_pair]
  exact max_lt (hδ.succ_lt hs1) (hδ.succ_lt hs2)

/-- Any set of ordered pairs drawn from `A × B` has rank below a limit ordinal `δ` whenever
`A.rank < δ` and `B.rank < δ`. -/
theorem rank_lt_of_subset_prod {A B f : ZFSet.{u}} {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    (hA : A.rank < δ) (hB : B.rank < δ)
    (hf : ∀ p ∈ f, ∃ a ∈ A, ∃ b ∈ B, p = ZFSet.pair a b) : f.rank < δ := by
  let m : Ordinal.{u} := max A.rank B.rank
  have hm : m < δ := max_lt hA hB
  have hle : f.rank ≤ Order.succ (Order.succ (Order.succ m)) := by
    refine ZFSet.rank_le_iff.mpr fun p hp ↦ ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := hf p hp
    have ha_le : Order.succ a.rank ≤ m :=
      (Order.succ_le_of_lt (ZFSet.rank_lt_of_mem ha)).trans (le_max_left _ _)
    have hb_le : Order.succ b.rank ≤ m :=
      (Order.succ_le_of_lt (ZFSet.rank_lt_of_mem hb)).trans (le_max_right _ _)
    have hp_le : (ZFSet.pair a b).rank ≤ Order.succ (Order.succ m) := by
      change ({{a}, {a, b}} : ZFSet.{u}).rank ≤ _
      rw [ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
      refine max_le ?_ ?_
      · exact (Order.succ_le_succ ha_le).trans (Order.le_succ _)
      · exact (Order.succ_le_succ (max_le ha_le hb_le)).trans (Order.le_succ _)
    exact hp_le.trans_lt (Order.lt_succ _)
  exact hle.trans_lt (hδ.succ_lt (hδ.succ_lt (hδ.succ_lt hm)))

/-- `insert x x.transitiveClosure` is a transitive set. -/
theorem isTransitive_insert_transitiveClosure (x : ZFSet.{u}) :
    (insert x x.transitiveClosure).IsTransitive := by
  intro y hy z hz
  rcases ZFSet.mem_insert_iff.mp hy with rfl | htc
  · exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_transitiveClosure_of_mem hz))
  · exact ZFSet.mem_insert_iff.mpr
      (.inr ((ZFSet.isTransitive_transitiveClosure x).mem_trans hz htc))

/-- `insert x x.transitiveClosure` has rank below any limit ordinal `δ` above `x.rank`. -/
theorem rank_insert_transitiveClosure_lt {x : ZFSet.{u}} {δ : Ordinal.{u}}
    (hδ : Order.IsSuccLimit δ) (hx : x.rank < δ) :
    (insert x x.transitiveClosure).rank < δ := by
  rw [ZFSet.rank_insert, ZFSet.rank_transitiveClosure]
  exact max_lt (hδ.succ_lt hx) hx

/-- If `lam ≥ ℵ₀` and `x.transitiveClosure.card ≤ lam`, then `x.rank < (Order.succ lam).ord`. -/
theorem rank_lt_ord_succ_of_card_tc_le {lam : Cardinal.{u}} {x : ZFSet.{u}}
    (hlam : ℵ₀ ≤ lam) (hx : x.transitiveClosure.card ≤ lam) :
    x.rank < (Order.succ lam).ord := by
  have hreg : (Order.succ lam).IsRegular := Cardinal.isRegular_succ hlam
  have hlt : x.transitiveClosure.card < Order.succ lam := hx.trans_lt (Order.lt_succ lam)
  exact ((ZFSet.isHereditarilyLT_iff_card_transitiveClosure_lt hreg).mpr hlt).rank_lt_ord hreg

/-- Absoluteness of `IsCardIn` for ordinals below `δ` when `V_δ ⊆ M`. -/
theorem isCardIn_iff_univ {M : ZFClass.{u}} {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    (hV : ∀ z ∈ ZFSet.vonNeumann δ, z ∈ M) {c : ZFSet.{u}} (hc : c.rank < δ) :
    IsCardIn M c ↔ IsCardIn Set.univ c := by
  refine and_congr Iff.rfl (forall_congr' fun β ↦ imp_congr_right fun hβ ↦ not_congr ?_)
  constructor
  · rintro ⟨f, _, hf⟩
    exact ⟨f, trivial, hf⟩
  · rintro ⟨f, _, hf⟩
    refine ⟨f, hV f (ZFSet.mem_vonNeumann.mpr ?_), hf⟩
    exact rank_lt_of_subset_prod hδ ((ZFSet.rank_lt_of_mem hβ).trans hc) hc hf.1.1.1

/-- Absoluteness of `IsUncountableCardIn` for ordinals below `δ` when `V_δ ⊆ M`. -/
theorem isUncountableCardIn_iff_univ {M : ZFClass.{u}} {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    (hV : ∀ z ∈ ZFSet.vonNeumann δ, z ∈ M) {c : ZFSet.{u}} (hc : c.rank < δ) :
    IsUncountableCardIn M c ↔ IsUncountableCardIn Set.univ c := by
  simp only [IsUncountableCardIn]
  exact and_congr (isCardIn_iff_univ hδ hV hc) Iff.rfl

/-- Upward (`M → V`) absoluteness of `HasSmallTCIn` holds in every class `M`. -/
theorem hasSmallTCIn_univ_of_mem {M : ZFClass.{u}} {lam x : ZFSet.{u}}
    (h : HasSmallTCIn M lam x) : HasSmallTCIn Set.univ lam x := by
  obtain ⟨T, _, hT, hxT, f, _, hf⟩ := h
  exact ⟨T, trivial, hT, hxT, f, trivial, hf⟩

/-- Absoluteness of `HasSmallTCIn` when `lam` is below `δ` and `x` has rank below `δ`. -/
theorem hasSmallTCIn_iff_univ {M : ZFClass.{u}} {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    (hV : ∀ z ∈ ZFSet.vonNeumann δ, z ∈ M) {lam x : ZFSet.{u}}
    (hlam : lam.rank < δ) (hx : x.rank < δ) :
    HasSmallTCIn M lam x ↔ HasSmallTCIn Set.univ lam x := by
  refine ⟨hasSmallTCIn_univ_of_mem, fun ⟨T, _, hT, hxT, f, _, hf⟩ ↦ ?_⟩
  let T₀ : ZFSet.{u} := insert x x.transitiveClosure
  have hT₀_sub : T₀ ⊆ T := by
    intro y hy
    rcases ZFSet.mem_insert_iff.mp hy with rfl | htc
    · exact hxT
    · exact ZFSet.transitiveClosure_subset hT (fun z hz ↦ hT.mem_trans hz hxT) htc
  have hT₀_rank : T₀.rank < δ := rank_insert_transitiveClosure_lt hδ hx
  let f₀ : ZFSet.{u} := f.sep fun p ↦ ∃ a ∈ T₀, ∃ b ∈ lam, p = ZFSet.pair a b
  have hf₀_mem : ∀ {a b : ZFSet.{u}}, ZFSet.pair a b ∈ f₀ ↔ a ∈ T₀ ∧ b ∈ lam ∧ ZFSet.pair a b ∈ f :=
    fun {a b} ↦ by
      simp only [f₀, ZFSet.mem_sep]
      constructor
      · rintro ⟨hmem, a', ha', b', hb', hEq⟩
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        exact ⟨ha', hb', hmem⟩
      · rintro ⟨ha, hb, hmem⟩
        exact ⟨hmem, a, ha, b, hb, rfl⟩
  have hf₀_inj : IsZFInj T₀ lam f₀ := by
    refine ⟨⟨fun p hp ↦ (ZFSet.mem_sep.mp hp).2, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b hb h1 h2 ↦ ?_⟩
    · obtain ⟨b, hb, hmem, huniq⟩ := hf.1.2 a (hT₀_sub ha)
      exact ⟨b, hb, hf₀_mem.mpr ⟨ha, hb, hmem⟩,
        fun b' hb' hmem' ↦ huniq b' hb' (hf₀_mem.mp hmem').2.2⟩
    · exact hf.2 a₁ (hT₀_sub ha₁) a₂ (hT₀_sub ha₂) b hb (hf₀_mem.mp h1).2.2 (hf₀_mem.mp h2).2.2
  refine ⟨T₀, hV T₀ (ZFSet.mem_vonNeumann.mpr hT₀_rank),
    isTransitive_insert_transitiveClosure x, ZFSet.mem_insert_iff.mpr (.inl rfl),
    f₀, hV f₀ (ZFSet.mem_vonNeumann.mpr ?_), hf₀_inj⟩
  exact rank_lt_of_subset_prod hδ hT₀_rank hlam hf₀_inj.1.1

/-- Absoluteness of `IsSmallSubsetsSetIn` when `α.rank < δ`, `lam.rank < δ`, `pSet ∈ M`. -/
theorem isSmallSubsetsSetIn_iff_univ {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (hV : ∀ z ∈ ZFSet.vonNeumann δ, z ∈ M)
    {α lam pSet : ZFSet.{u}} (hα : α.rank < δ) (hlam : lam.rank < δ) (hpM : pSet ∈ M) :
    IsSmallSubsetsSetIn M α lam pSet ↔ IsSmallSubsetsSetIn Set.univ α lam pSet := by
  have hbijM : ∀ {β s b : ZFSet.{u}}, β ∈ α → s ⊆ lam → IsZFBij β s b → b ∈ M :=
    fun {β s b} hβ hs hb ↦
      hV b (ZFSet.mem_vonNeumann.mpr
        (rank_lt_of_subset_prod hδ ((ZFSet.rank_lt_of_mem hβ).trans hα)
          ((ZFSet.rank_mono hs).trans_lt hlam) hb.1.1.1))
  constructor
  · intro h s _
    constructor
    · intro hs
      obtain ⟨hsub, β, hβ, b, _, hb⟩ := (h s (hM.mem_of_mem hpM hs)).mp hs
      exact ⟨hsub, β, hβ, b, trivial, hb⟩
    · rintro ⟨hsub, β, hβ, b, _, hb⟩
      have hsM : s ∈ M := hV s (ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_mono hsub).trans_lt hlam))
      exact (h s hsM).mpr ⟨hsub, β, hβ, b, hbijM hβ hsub hb, hb⟩
  · intro h s _
    constructor
    · intro hs
      obtain ⟨hsub, β, hβ, b, _, hb⟩ := (h s trivial).mp hs
      exact ⟨hsub, β, hβ, b, hbijM hβ hsub hb, hb⟩
    · rintro ⟨hsub, β, hβ, b, _, hb⟩
      exact (h s trivial).mpr ⟨hsub, β, hβ, b, trivial, hb⟩

/-- Rank of `pSet` when it satisfies `IsSmallSubsetsSetIn Set.univ α lam pSet`. -/
theorem rank_lt_of_isSmallSubsetsSetIn {α lam pSet : ZFSet.{u}} {δ : Ordinal.{u}}
    (hδ : Order.IsSuccLimit δ) (hlam : lam.rank < δ)
    (hp : IsSmallSubsetsSetIn Set.univ α lam pSet) : pSet.rank < δ := by
  have hle : pSet.rank ≤ Order.succ lam.rank :=
    ZFSet.rank_le_iff.mpr fun s hs ↦
      (ZFSet.rank_mono ((hp s trivial).mp hs).1).trans_lt (Order.lt_succ lam.rank)
  exact hle.trans_lt (hδ.succ_lt hlam)

/-- Absoluteness of `IsSetFineNormalUFIn` when `α, lam, pSet` have rank `< δ`. -/
theorem isSetFineNormalUFIn_iff_univ {M : ZFClass.{u}} {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    (hV : ∀ z ∈ ZFSet.vonNeumann δ, z ∈ M) {α lam pSet uSet : ZFSet.{u}}
    (hα : α.rank < δ) (hlam : lam.rank < δ) (hp : pSet.rank < δ) :
    IsSetFineNormalUFIn M α lam pSet uSet ↔ IsSetFineNormalUFIn Set.univ α lam pSet uSet := by
  have hsubM : ∀ {B : ZFSet.{u}}, B ⊆ pSet → B ∈ M := fun hB ↦
    hV _ (ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_mono hB).trans_lt hp))
  have hfuncM : ∀ {R f : ZFSet.{u}}, R.rank < δ → IsFunc pSet R f → f ∈ M := fun hR hf ↦
    hV _ (ZFSet.mem_vonNeumann.mpr (rank_lt_of_subset_prod hδ hp hR hf.1))
  simp only [IsSetFineNormalUFIn]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr Iff.rfl ?_)))
  · exact ⟨fun h A hA B _ hBp hAB ↦ h A hA B (hsubM hBp) hBp hAB,
      fun h A hA B _ hBp hAB ↦ h A hA B trivial hBp hAB⟩
  · exact ⟨fun h A _ hAp ↦ h A (hsubM hAp) hAp,
      fun h A _ hAp ↦ h A trivial hAp⟩
  · exact ⟨fun h γ hγ f _ hf ↦
        h γ hγ f (hfuncM ((ZFSet.rank_lt_of_mem hγ).trans hα) hf) hf,
      fun h γ hγ f _ hf ↦ h γ hγ f trivial hf⟩
  · exact ⟨fun h f _ hf hreg ↦ h f (hfuncM hlam hf) hf hreg,
      fun h f _ hf hreg ↦ h f trivial hf hreg⟩

/-- Minimal transitive closure in `Set.univ` uniquely equals `insert ∅ F.transitiveClosure`. -/
@[simp]
theorem isMinTransClosureIn_univ_iff {F R : ZFSet.{u}} :
    IsMinTransClosureIn Set.univ F R ↔ R = insert ∅ F.transitiveClosure := by
  let R₀ : ZFSet.{u} := insert ∅ F.transitiveClosure
  have hR₀_tr : R₀.IsTransitive := by
    intro y hy z hz
    rcases ZFSet.mem_insert_iff.mp hy with rfl | htc
    · exact (ZFSet.notMem_empty z hz).elim
    · exact ZFSet.mem_insert_iff.mpr
        (.inr ((ZFSet.isTransitive_transitiveClosure F).mem_trans hz htc))
  have hR₀_emp : ∃ e ∈ R₀, e = ∅ := ⟨∅, ZFSet.mem_insert_iff.mpr (.inl rfl), rfl⟩
  have hR₀_sub : F ⊆ R₀ := fun x hx ↦
    ZFSet.mem_insert_iff.mpr (.inr (ZFSet.subset_transitiveClosure F hx))
  have hR₀_le : ∀ R' : ZFSet.{u}, R'.IsTransitive → (∃ e ∈ R', e = ∅) → F ⊆ R' → R₀ ⊆ R' := by
    rintro R' htr ⟨e, he, rfl⟩ hF z hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl | htc
    · exact he
    · exact ZFSet.transitiveClosure_subset htr hF htc
  constructor
  · intro ⟨hR_tr, hR_emp, hFR, hmin⟩
    exact (hmin R₀ trivial (hR₀_le R hR_tr hR_emp hFR) hR₀_tr hR₀_emp hR₀_sub).symm
  · rintro rfl
    refine ⟨hR₀_tr, hR₀_emp, hR₀_sub, fun R' _ hsub htr hemp hF ↦ ?_⟩
    exact ZFSet.ext fun z ↦ ⟨fun hz ↦ hsub hz, fun hz ↦ hR₀_le R' htr hemp hF hz⟩

/-- Absoluteness of `IsMinTransClosureIn` when `F.rank < δ`. -/
theorem isMinTransClosureIn_iff_univ {M : ZFClass.{u}} {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    (hV : ∀ z ∈ ZFSet.vonNeumann δ, z ∈ M) {F R : ZFSet.{u}} (hF : F.rank < δ) :
    IsMinTransClosureIn M F R ↔ IsMinTransClosureIn Set.univ F R := by
  let R₀ : ZFSet.{u} := insert ∅ F.transitiveClosure
  have hR₀_rank : R₀.rank < δ := by
    rw [ZFSet.rank_insert, ZFSet.rank_empty, ZFSet.rank_transitiveClosure]
    exact max_lt (hδ.succ_lt (zero_le.trans_lt hF)) hF
  have hR₀M : R₀ ∈ M := hV R₀ (ZFSet.mem_vonNeumann.mpr hR₀_rank)
  have hR₀_spec : IsMinTransClosureIn Set.univ F R₀ := isMinTransClosureIn_univ_iff.mpr rfl
  constructor
  · intro ⟨hR_tr, hR_emp, hFR, hmin⟩
    have hR₀_sub : R₀ ⊆ R := by
      intro z hz
      rcases ZFSet.mem_insert_iff.mp hz with rfl | htc
      · obtain ⟨e, he, rfl⟩ := hR_emp; exact he
      · exact ZFSet.transitiveClosure_subset hR_tr hFR htc
    have hEq : R₀ = R := hmin R₀ hR₀M hR₀_sub hR₀_spec.1 hR₀_spec.2.1 hR₀_spec.2.2.1
    exact hEq ▸ hR₀_spec
  · intro ⟨hR_tr, hR_emp, hFR, hmin⟩
    exact ⟨hR_tr, hR_emp, hFR, fun R' _ hsub htr hemp hF' ↦ hmin R' trivial hsub htr hemp hF'⟩

/-- Absoluteness of `IsCollapseWitnessIn` when `pSet, R` have rank `< δ` and `Ψ ∈ M`. -/
theorem isCollapseWitnessIn_iff_univ {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (hV : ∀ z ∈ ZFSet.vonNeumann δ, z ∈ M)
    {α F R pSet uSet x T Ψ : ZFSet.{u}}
    (hR : R.rank < δ) (hp : pSet.rank < δ) (hΨM : Ψ ∈ M)
    (huSet_sub : ∀ A ∈ uSet, A ⊆ pSet) :
    IsCollapseWitnessIn M α F R pSet uSet x T Ψ ↔
      IsCollapseWitnessIn Set.univ α F R pSet uSet x T Ψ := by
  have hpair_sndM : ∀ {z g : ZFSet.{u}}, ZFSet.pair z g ∈ Ψ → g ∈ M := fun hmem ↦
    hM.mem_of_mem
      (hM.mem_of_mem (hM.mem_of_mem hΨM hmem) (ZFSet.mem_pair.mpr (.inr rfl)))
      (ZFSet.mem_pair.mpr (.inr rfl))
  have hfuncM : ∀ {g : ZFSet.{u}}, IsFunc pSet R g → g ∈ M := fun {g} hg ↦
    hV g (ZFSet.mem_vonNeumann.mpr (rank_lt_of_subset_prod hδ hp hR hg.1))
  have hsubM : ∀ {s t : ZFSet.{u}}, s ∈ pSet → IsInterEq s α t → t ∈ M := fun {s t} hs ht ↦
    hV t (ZFSet.mem_vonNeumann.mpr
      ((ZFSet.rank_mono fun u hu ↦ (ht.1 u hu).1).trans_lt ((ZFSet.rank_lt_of_mem hs).trans hp)))
  simp only [IsCollapseWitnessIn]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · refine forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
    exact ⟨fun ⟨g, _, hmem, hfn, hu⟩ ↦
        ⟨g, trivial, hmem, hfn, fun g' _ hm' ↦ hu g' (hpair_sndM hm') hm'⟩,
      fun ⟨g, _, hmem, hfn, hu⟩ ↦
        ⟨g, hpair_sndM hmem, hmem, hfn, fun g' _ hm' ↦ hu g' trivial hm'⟩⟩
  · refine ⟨fun h g _ hmem ↦ ?_, fun h g _ hmem ↦ ?_⟩
    · obtain ⟨A, hA, hall⟩ := h g (hpair_sndM hmem) hmem
      refine ⟨A, hA, fun s hs ↦ ?_⟩
      obtain ⟨w, hw, t, _, h1, h2, h3⟩ := hall s hs
      exact ⟨w, hw, t, trivial, h1, h2, h3⟩
    · obtain ⟨A, hA, hall⟩ := h g trivial hmem
      refine ⟨A, hA, fun s hs ↦ ?_⟩
      obtain ⟨w, hw, t, _, h1, h2, h3⟩ := hall s hs
      exact ⟨w, hw, t, hsubM (huSet_sub A hA hs) h2, h1, h2, h3⟩
  · refine forall_congr' fun y ↦ imp_congr_right fun _ ↦
      forall_congr' fun z ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    exact ⟨fun h g₁ _ g₂ _ h1 h2 ↦ h g₁ (hpair_sndM h1) g₂ (hpair_sndM h2) h1 h2,
      fun h g₁ _ g₂ _ h1 h2 ↦ h g₁ trivial g₂ trivial h1 h2⟩
  · refine forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
    constructor
    · intro h g₂ _ h2 g₁ _ hfn hprem
      obtain ⟨y, hy, hall⟩ := h g₂ (hpair_sndM h2) h2 g₁ (hfuncM hfn) hfn hprem
      exact ⟨y, hy, fun g₀ _ h0 ↦ hall g₀ (hpair_sndM h0) h0⟩
    · intro h g₂ _ h2 g₁ _ hfn hprem
      obtain ⟨y, hy, hall⟩ := h g₂ trivial h2 g₁ trivial hfn hprem
      exact ⟨y, hy, fun g₀ _ h0 ↦ hall g₀ trivial h0⟩

/-- Full $V_\delta$-absoluteness of `GuessedByFineNormalIn` when `α, lam, F, x` have rank `< δ`. -/
theorem guessedByFineNormalIn_iff_univ {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (hV : ∀ z ∈ ZFSet.vonNeumann δ, z ∈ M)
    {α lam F x : ZFSet.{u}} (hα : α.rank < δ) (hlam : lam.rank < δ)
    (hF : F.rank < δ) (hx : x.rank < δ) :
    GuessedByFineNormalIn M α lam F x ↔ GuessedByFineNormalIn Set.univ α lam F x := by
  constructor
  · rintro ⟨pSet, hpM, uSet, huM, R, hRM, T, _, Ψ, hΨM, hp, hu, hR, hw⟩
    have hpU : IsSmallSubsetsSetIn Set.univ α lam pSet :=
      (isSmallSubsetsSetIn_iff_univ hM hδ hV hα hlam hpM).mp hp
    have hp_rank : pSet.rank < δ := rank_lt_of_isSmallSubsetsSetIn hδ hlam hpU
    have huU : IsSetFineNormalUFIn Set.univ α lam pSet uSet :=
      (isSetFineNormalUFIn_iff_univ hδ hV hα hlam hp_rank).mp hu
    have hRU : IsMinTransClosureIn Set.univ F R :=
      (isMinTransClosureIn_iff_univ hδ hV hF).mp hR
    have hR_rank : R.rank < δ := by
      rw [isMinTransClosureIn_univ_iff.mp hRU, ZFSet.rank_insert, ZFSet.rank_empty,
        ZFSet.rank_transitiveClosure]
      exact max_lt (hδ.succ_lt (zero_le.trans_lt hF)) hF
    have hwU : IsCollapseWitnessIn Set.univ α F R pSet uSet x T Ψ :=
      (isCollapseWitnessIn_iff_univ hM hδ hV hR_rank hp_rank hΨM huU.1).mp hw
    exact ⟨pSet, trivial, uSet, trivial, R, trivial, T, trivial, Ψ, trivial, hpU, huU, hRU, hwU⟩
  · rintro ⟨pSet, _, uSet, _, R, _, T, _, Ψ, _, hp, hu, hR, hw⟩
    have hp_rank : pSet.rank < δ := rank_lt_of_isSmallSubsetsSetIn hδ hlam hp
    have hpM : pSet ∈ M := hV pSet (ZFSet.mem_vonNeumann.mpr hp_rank)
    have hu_rank : uSet.rank < δ := by
      have hle : uSet.rank ≤ Order.succ pSet.rank :=
        ZFSet.rank_le_iff.mpr fun A hA ↦
          (ZFSet.rank_mono (hu.1 A hA)).trans_lt (Order.lt_succ pSet.rank)
      exact hle.trans_lt (hδ.succ_lt hp_rank)
    have huM : uSet ∈ M := hV uSet (ZFSet.mem_vonNeumann.mpr hu_rank)
    have hR_rank : R.rank < δ := by
      rw [isMinTransClosureIn_univ_iff.mp hR, ZFSet.rank_insert, ZFSet.rank_empty,
        ZFSet.rank_transitiveClosure]
      exact max_lt (hδ.succ_lt (zero_le.trans_lt hF)) hF
    have hRM : R ∈ M := hV R (ZFSet.mem_vonNeumann.mpr hR_rank)
    -- Shrink `(T, Ψ)` to `T₀ = insert x x.transitiveClosure` and `Ψ₀ = Ψ ↾ T₀` inside `V_δ`.
    let T₀ : ZFSet.{u} := insert x x.transitiveClosure
    have hT₀_sub : T₀ ⊆ T := fun y hy ↦ by
      rcases ZFSet.mem_insert_iff.mp hy with rfl | htc
      · exact hw.1.1
      · exact ZFSet.transitiveClosure_subset hw.1.2 (fun z hz ↦ hw.1.2.mem_trans hz hw.1.1) htc
    have hT₀_tr : T₀.IsTransitive := isTransitive_insert_transitiveClosure x
    have hT₀_rank : T₀.rank < δ := rank_insert_transitiveClosure_lt hδ hx
    have hT₀M : T₀ ∈ M := hV T₀ (ZFSet.mem_vonNeumann.mpr hT₀_rank)
    let Ψ₀ : ZFSet.{u} := Ψ.sep fun p ↦ ∃ z ∈ T₀, ∃ g, IsFunc pSet R g ∧ p = ZFSet.pair z g
    have hΨ₀_mem : ∀ {z g : ZFSet.{u}},
        ZFSet.pair z g ∈ Ψ₀ ↔ z ∈ T₀ ∧ IsFunc pSet R g ∧ ZFSet.pair z g ∈ Ψ := fun {z g} ↦ by
      simp only [Ψ₀, ZFSet.mem_sep]
      constructor
      · rintro ⟨hmem, z', hz', g', hg', hEq⟩
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        exact ⟨hz', hg', hmem⟩
      · rintro ⟨hz, hg, hmem⟩
        exact ⟨hmem, z, hz, g, hg, rfl⟩
    have hP_rank : (pSet.prod R).rank < δ :=
      rank_lt_of_subset_prod hδ hp_rank hR_rank fun p hp ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hp
        exact ⟨a, ha, b, hb, rfl⟩
    have hΨ₀_rank : Ψ₀.rank < δ := by
      have hPP_rank : (pSet.prod R).powerset.rank < δ := by
        rw [ZFSet.rank_powerset]; exact hδ.succ_lt hP_rank
      refine rank_lt_of_subset_prod hδ hT₀_rank hPP_rank fun p hp ↦ ?_
      obtain ⟨_, z, hz, g, hg, rfl⟩ := ZFSet.mem_sep.mp hp
      refine ⟨z, hz, g, ZFSet.mem_powerset.mpr fun q hq ↦ ?_, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := hg.1 q hq
      exact ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩
    have hΨ₀M : Ψ₀ ∈ M := hV Ψ₀ (ZFSet.mem_vonNeumann.mpr hΨ₀_rank)
    have hw₀ : IsCollapseWitnessIn Set.univ α F R pSet uSet x T₀ Ψ₀ := by
      refine ⟨⟨ZFSet.mem_insert_iff.mpr (.inl rfl), hT₀_tr⟩, ?_, ?_, ?_, ?_⟩
      · intro z hz
        obtain ⟨g, _, hmem, hfn, huniq⟩ := hw.2.1 z (hT₀_sub hz)
        exact ⟨g, trivial, hΨ₀_mem.mpr ⟨hz, hfn, hmem⟩, hfn,
          fun g' _ hmem' ↦ huniq g' trivial (hΨ₀_mem.mp hmem').2.2⟩
      · intro g _ hmem
        exact hw.2.2.1 g trivial (hΨ₀_mem.mp hmem).2.2
      · intro y hy z hz hyz g₁ _ g₂ _ h1 h2
        exact hw.2.2.2.1 y (hT₀_sub hy) z (hT₀_sub hz) hyz g₁ trivial g₂ trivial
          (hΨ₀_mem.mp h1).2.2 (hΨ₀_mem.mp h2).2.2
      · intro z hz g₂ _ h2 g₁ _ hfn hprem
        obtain ⟨y, hy, hall⟩ :=
          hw.2.2.2.2 z (hT₀_sub hz) g₂ trivial (hΨ₀_mem.mp h2).2.2 g₁ trivial hfn hprem
        exact ⟨y, hy, fun g₀ _ h0 ↦ hall g₀ trivial (hΨ₀_mem.mp h0).2.2⟩
    refine ⟨pSet, hpM, uSet, huM, R, hRM, T₀, hT₀M, Ψ₀, hΨ₀M,
      (isSmallSubsetsSetIn_iff_univ hM hδ hV hα hlam hpM).mpr hp,
      (isSetFineNormalUFIn_iff_univ hδ hV hα hlam hp_rank).mpr hu,
      (isMinTransClosureIn_iff_univ hδ hV hF).mpr hR,
      (isCollapseWitnessIn_iff_univ hM hδ hV hR_rank hp_rank hΨ₀M hu.1).mpr hw₀⟩

end Absoluteness

end LaverDef
