module

public import Mathlib.ModelTheory.Order

/-!
# The Order Property, Binary Formula Trees, and Local Stability

This file develops Shelah's local stability theory for partitioned first-order formulas
`φ : L.Formula (α ⊕ β)` over arbitrary variable index types `α` and `β`, including the finite and
infinite order properties, constant-expansion compactness, variable-swap and negation symmetries,
local `2`-rank, binary `φ`-trees, the Ramsey monochromatic subtree dichotomy, the Hodges–Shelah
finite order extraction theorem, and nontrivial separation witnesses.

## Main declarations

* `FirstOrder.Language.Formula.HasOrderPropertyAt`: the `k`-order property of `φ` in `M`.
* `FirstOrder.Language.Formula.HasOrderPropertyIn`: the infinite order property of `φ` in `M`.
* `FirstOrder.Language.Formula.IsStableIn`: local stability of `φ` in `M`.
* `FirstOrder.Language.Theory.HasOrderProperty`: `T` admits a nonempty model giving `φ` the order
  property.
* `FirstOrder.Language.Theory.hasOrderProperty_iff_forall_nat`: compactness characterization via
  finite `k`-order configurations.
* `FirstOrder.Language.Theory.IsStableFormula` / `FirstOrder.Language.Theory.IsStable`: formula and
  theory stability.
* `FirstOrder.Language.Formula.HasLocalTwoRankAtLeast`: recursive finite local `2`-rank predicate.
* `FirstOrder.Language.Formula.HasBinaryPhiTreeIn` / `FirstOrder.Language.Formula.HasBinaryPhiTree`:
  existence of a binary `φ`-tree of height `h`.
* `FirstOrder.Language.hodgesShelahHeight`: explicit Ramsey tree height bound.
* `FirstOrder.Language.Formula.HasBinaryPhiTree.exists_lt_or_le_pattern`: Hodges–Shelah finite
  order extraction from binary `φ`-trees.
* `FirstOrder.Language.Theory.hasOrderProperty_of_forall_hasBinaryPhiTree`: Shelah's unstable
  formula tree criterion.
* `FirstOrder.Language.eqFormula` / `FirstOrder.Language.leFormula`: canonical stable and unstable
  formulas on nontrivial structures.
-/

@[expose] public section

universe u v u₁ u₂ w

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. The Order Property and Formula Stability -/

namespace Formula

section Structure

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
variable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]

/-- A partitioned formula `φ(x; y)` has the `k`-order property in an `L`-structure `M` if there
exist `k` object tuples `a₀, …, a_{k-1}` and `k` parameter tuples `b₀, …, b_{k-1}` in `M` such
that `M ⊨ φ(aᵢ; bⱼ)` holds if and only if `i < j`. -/
def HasOrderPropertyAt (k : ℕ) : Prop :=
  ∃ (a : Fin k → α → M) (b : Fin k → β → M),
    ∀ i j : Fin k, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

/-- Definitional equality for `Formula.HasOrderPropertyAt`. -/
theorem hasOrderPropertyAt_def (k : ℕ) : φ.HasOrderPropertyAt M k =
    ∃ (a : Fin k → α → M) (b : Fin k → β → M),
      ∀ i j : Fin k, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j := rfl

/-- Unfolding equivalence for `Formula.HasOrderPropertyAt`. -/
@[simp, grind =] theorem hasOrderPropertyAt_iff {k : ℕ} : φ.HasOrderPropertyAt M k ↔
    ∃ (a : Fin k → α → M) (b : Fin k → β → M),
      ∀ i j : Fin k, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j := Iff.rfl

/-- Every partitioned formula vacuously has the `0`-order property in `M`. -/
theorem hasOrderPropertyAt_zero : φ.HasOrderPropertyAt M 0 :=
  ⟨finZeroElim, finZeroElim, fun i ↦ i.elim0⟩

/-- The `1`-order property in `M` is equivalent to the existence of a single pair `(a, b)` at
which `φ(a; b)` fails. -/
theorem hasOrderPropertyAt_one :
    φ.HasOrderPropertyAt M 1 ↔ ∃ (a : α → M) (b : β → M), ¬ φ.Realize (Sum.elim a b) := by
  refine ⟨fun ⟨a, b, hab⟩ ↦ ⟨a 0, b 0, by simpa using hab 0 0⟩, fun ⟨a, b, hab⟩ ↦ ?_⟩
  refine ⟨fun _ ↦ a, fun _ ↦ b, fun i j ↦ ?_⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [hab]

/-- A partitioned formula `φ(x; y)` has the infinite order property in `M` if there exist infinite
sequences `(aᵢ)_{i ∈ ℕ}` and `(bⱼ)_{j ∈ ℕ}` in `M` such that `M ⊨ φ(aᵢ; bⱼ)` iff `i < j`. -/
def HasOrderPropertyIn : Prop :=
  ∃ (a : ℕ → α → M) (b : ℕ → β → M), ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

/-- Definitional equality for `Formula.HasOrderPropertyIn`. -/
theorem hasOrderPropertyIn_def : φ.HasOrderPropertyIn M =
    ∃ (a : ℕ → α → M) (b : ℕ → β → M), ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j := rfl

/-- Unfolding equivalence for `Formula.HasOrderPropertyIn`. -/
@[simp, grind =] theorem hasOrderPropertyIn_iff : φ.HasOrderPropertyIn M ↔
    ∃ (a : ℕ → α → M) (b : ℕ → β → M), ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j :=
  Iff.rfl

/-- A partitioned formula `φ(x; y)` is stable in `M` if it does not have the infinite order
property in `M`. -/
def IsStableIn : Prop := ¬ φ.HasOrderPropertyIn M

/-- Definitional equality for `Formula.IsStableIn`. -/
theorem isStableIn_def : φ.IsStableIn M = ¬ φ.HasOrderPropertyIn M := rfl

/-- Unfolding equivalence for `Formula.IsStableIn`. -/
@[simp, grind =] theorem isStableIn_iff : φ.IsStableIn M ↔ ¬ φ.HasOrderPropertyIn M := Iff.rfl

variable {φ M}

/-- Monotonicity of the finite order property downward in length. -/
theorem HasOrderPropertyAt.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : φ.HasOrderPropertyAt M k₂) :
    φ.HasOrderPropertyAt M k₁ := by
  rcases h with ⟨a, b, hab⟩
  exact ⟨fun i ↦ a (Fin.castLE hk i), fun j ↦ b (Fin.castLE hk j),
    fun i j ↦ by simpa using hab (Fin.castLE hk i) (Fin.castLE hk j)⟩

/-- The infinite order property in `M` implies the `k`-order property in `M` for every `k : ℕ`. -/
theorem HasOrderPropertyIn.hasOrderPropertyAt (h : φ.HasOrderPropertyIn M) (k : ℕ) :
    φ.HasOrderPropertyAt M k := by
  rcases h with ⟨a, b, hab⟩
  exact ⟨fun i ↦ a i.val, fun j ↦ b j.val, fun i j ↦ hab i.val j.val⟩

/-- If `φ` fails the `k`-order property in `M` for some `k : ℕ`, then `φ` is stable in `M`. -/
theorem isStableIn_of_not_hasOrderPropertyAt {k : ℕ} (h : ¬ φ.HasOrderPropertyAt M k) :
    φ.IsStableIn M := fun hIn ↦ h (hIn.hasOrderPropertyAt k)

end Structure

end Formula

/-! ### Constant-Expansion Machinery for Compactness and Universe Transfer -/

section OrdTheory

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

private abbrev OrdConst (α : Type u₁) (β : Type u₂) : Type (max u₁ u₂) := (ℕ × α) ⊕ (ℕ × β)

private abbrev ordInl (α : Type u₁) (β : Type u₂) (i : ℕ) (x : α) : OrdConst α β := Sum.inl (i, x)

private abbrev ordInr (α : Type u₁) (β : Type u₂) (j : ℕ) (y : β) : OrdConst α β := Sum.inr (j, y)

private def ordAtom (φ : L.Formula (α ⊕ β)) (i j : ℕ) : L[[OrdConst α β]].Sentence :=
  ((L.lhomWithConstants (OrdConst α β)).onFormula φ).subst
    (Sum.elim (fun x ↦ (L.con (ordInl α β i x)).term) (fun y ↦ (L.con (ordInr α β j y)).term))

private def ordSignedSentence (φ : L.Formula (α ⊕ β)) (i j : ℕ) : L[[OrdConst α β]].Sentence :=
  if i < j then ordAtom φ i j else ∼(ordAtom φ i j)

private def ordTheory (T : L.Theory) (φ : L.Formula (α ⊕ β)) : L[[OrdConst α β]].Theory :=
  (L.lhomWithConstants (OrdConst α β)).onTheory T ∪
    Set.range (Function.uncurry (ordSignedSentence φ))

private lemma realize_ordAtom {M : Type w} [L.Structure M] [L[[OrdConst α β]].Structure M]
    [(L.lhomWithConstants (OrdConst α β)).IsExpansionOn M] (φ : L.Formula (α ⊕ β)) (i j : ℕ) :
    M ⊨ ordAtom φ i j ↔
      φ.Realize (Sum.elim (fun x ↦ (L.con (ordInl α β i x) : M))
        (fun y ↦ (L.con (ordInr α β j y) : M))) := by
  simp only [ordAtom, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
    LHom.onFormula, LHom.realize_onBoundedFormula]
  refine iff_of_eq (congrArg (fun v ↦ BoundedFormula.Realize φ v default) ?_)
  funext z; cases z <;> simp

private lemma realize_ordSignedSentence {M : Type w} [L.Structure M]
    [L[[OrdConst α β]].Structure M] [(L.lhomWithConstants (OrdConst α β)).IsExpansionOn M]
    (φ : L.Formula (α ⊕ β)) (i j : ℕ) :
    M ⊨ ordSignedSentence φ i j ↔
      (φ.Realize (Sum.elim (fun x ↦ (L.con (ordInl α β i x) : M))
        (fun y ↦ (L.con (ordInr α β j y) : M))) ↔ i < j) := by
  dsimp only [ordSignedSentence]; split_ifs with hij <;> simp [realize_ordAtom, hij]

private lemma exists_model_of_ordTheory_isSatisfiable {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    (hsat : (ordTheory T φ).IsSatisfiable) :
    ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
      φ.HasOrderPropertyIn M := by
  obtain ⟨N⟩ := hsat
  let _ : L.Structure N := (L.lhomWithConstants (OrdConst α β)).reduct N
  have hT : (N : Type (max u v u₁ u₂)) ⊨ T :=
    (LHom.onTheory_model _ T).mp (N.is_model.mono Set.subset_union_left)
  have _ : (N : Type (max u v u₁ u₂)) ⊨ Set.range (Function.uncurry (ordSignedSentence φ)) :=
    N.is_model.mono Set.subset_union_right
  refine ⟨N, inferInstance, inferInstance, hT,
    fun i x ↦ (L.con (ordInl α β i x) : N), fun j y ↦ (L.con (ordInr α β j y) : N), fun i j ↦ ?_⟩
  exact (realize_ordSignedSentence φ i j).mp
    (Theory.realize_sentence_of_mem (Set.range (Function.uncurry (ordSignedSentence φ)))
      ⟨(i, j), rfl⟩)

end OrdTheory

namespace Theory

section OrderProperty

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- A theory `T` gives a partitioned formula `φ(x; y)` the order property if `T` admits a nonempty
model in which `φ` has the infinite order property (recorded in the canonical Löwenheim–Skolem
universe `max u v u₁ u₂`, and equivalent to existence in any universe by `of_model`). -/
def HasOrderProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasOrderPropertyIn M

/-- Definitional equality for `Theory.HasOrderProperty`. -/
theorem hasOrderProperty_def (T : L.Theory) (φ : L.Formula (α ⊕ β)) : T.HasOrderProperty φ =
    ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
      φ.HasOrderPropertyIn M := rfl

/-- Unfolding equivalence for `Theory.HasOrderProperty`. -/
@[simp, grind =] theorem hasOrderProperty_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    T.HasOrderProperty φ ↔
      ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
        φ.HasOrderPropertyIn M := Iff.rfl

/-- Universe-polymorphic introduction rule: if `φ` has the infinite order property in any nonempty
model `M : Type w` of `T`, then `T.HasOrderProperty φ` holds. -/
theorem HasOrderProperty.of_model {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] (h : φ.HasOrderPropertyIn M) :
    T.HasOrderProperty φ := by
  rcases h with ⟨a, b, hab⟩
  let _ : (constantsOn (OrdConst α β)).Structure M :=
    constantsOn.structure (Sum.elim (Function.uncurry a) (Function.uncurry b))
  have _ : M ⊨ ordTheory T φ := by
    refine ((LHom.onTheory_model _ T).mpr inferInstance).union ?_
    rw [Theory.model_iff]
    rintro ψ ⟨⟨i, j⟩, rfl⟩
    exact (realize_ordSignedSentence φ i j).mpr (hab i j)
  exact exists_model_of_ordTheory_isSatisfiable (Theory.Model.isSatisfiable M)

/-- **Compactness for the order property**: `T` gives `φ(x; y)` the order property if and only if
for every `k : ℕ` there exists a nonempty model of `T` in which `φ` has the `k`-order property. -/
theorem hasOrderProperty_iff_forall_nat {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    T.HasOrderProperty φ ↔
      ∀ k : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
        φ.HasOrderPropertyAt M k := by
  refine ⟨fun ⟨M, hS, hN, hM, hIn⟩ k ↦ ⟨M, hS, hN, hM, hIn.hasOrderPropertyAt k⟩, fun hk ↦ ?_⟩
  classical
  apply exists_model_of_ordTheory_isSatisfiable
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro Δ hΔ
  have hbound : ∃ K : ℕ, 1 ≤ K ∧ ∀ ψ ∈ Δ, ψ ∈ (L.lhomWithConstants (OrdConst α β)).onTheory T ∨
      ∃ i < K, ∃ j < K, ordSignedSentence φ i j = ψ := by
    induction Δ using Finset.induction_on with
    | empty => exact ⟨1, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | insert ψ₀ s _ ih =>
      rcases ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hΔ) with
        ⟨K, hK1, hKs⟩
      rcases hΔ (Finset.mem_insert_self _ _) with hT | ⟨⟨i₀, j₀⟩, rfl⟩
      · exact ⟨K, hK1, fun ψ hψ ↦
          (Finset.mem_insert.mp hψ).elim (fun h ↦ h ▸ Or.inl hT) (hKs ψ)⟩
      · refine ⟨max K (max (i₀ + 1) (j₀ + 1)), le_trans hK1 (le_max_left _ _), fun ψ hψ ↦ ?_⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψs
        · exact Or.inr ⟨i₀, by omega, j₀, by omega, rfl⟩
        · exact (hKs ψ hψs).imp id fun ⟨i, hi, j, hj, hEq⟩ ↦
            ⟨i, hi.trans_le (le_max_left _ _), j, hj.trans_le (le_max_left _ _), hEq⟩
  rcases hbound with ⟨K, hK1, hKΔ⟩
  obtain ⟨M, hStr, hNe, hMod, aK, bK, habK⟩ := hk K
  let _ : L.Structure M := hStr
  have _ : Nonempty M := hNe
  have _ : M ⊨ T := hMod
  let a : ℕ → α → M := fun i ↦ if hi : i < K then aK ⟨i, hi⟩ else aK ⟨0, by omega⟩
  let b : ℕ → β → M := fun j ↦ if hj : j < K then bK ⟨j, hj⟩ else bK ⟨0, by omega⟩
  let _ : (constantsOn (OrdConst α β)).Structure M :=
    constantsOn.structure (Sum.elim (Function.uncurry a) (Function.uncurry b))
  have _ : M ⊨ (L.lhomWithConstants (OrdConst α β)).onTheory T :=
    (LHom.onTheory_model _ T).mpr inferInstance
  have _ : M ⊨ (Δ : L[[OrdConst α β]].Theory) := by
    rw [Theory.model_iff]
    intro ψ hψ
    rcases hKΔ ψ hψ with hT | ⟨i, hi, j, hj, rfl⟩
    · exact Theory.realize_sentence_of_mem ((L.lhomWithConstants (OrdConst α β)).onTheory T) hT
    · rw [realize_ordSignedSentence]
      change φ.Realize (Sum.elim (a i) (b j)) ↔ i < j
      simp only [a, b, hi, hj, ↓reduceDIte]
      exact habK ⟨i, hi⟩ ⟨j, hj⟩
  exact Theory.Model.isSatisfiable M

/-- A partitioned formula `φ(x; y)` is stable over a theory `T` if `T` does not give `φ` the order
property. -/
def IsStableFormula (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop := ¬ T.HasOrderProperty φ

/-- Definitional equality for `Theory.IsStableFormula`. -/
theorem isStableFormula_def (T : L.Theory) (φ : L.Formula (α ⊕ β)) :
    T.IsStableFormula φ = ¬ T.HasOrderProperty φ := rfl

/-- Unfolding equivalence for `Theory.IsStableFormula`. -/
@[simp, grind =] theorem isStableFormula_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    T.IsStableFormula φ ↔ ¬ T.HasOrderProperty φ := Iff.rfl

/-- A first-order theory `T` is stable if every partitioned formula `φ(x; y)` in finitely many free
variables is stable over `T`. -/
def IsStable (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsStableFormula φ

/-- Definitional equality for `Theory.IsStable`. -/
theorem isStable_def (T : L.Theory) :
    T.IsStable = ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsStableFormula φ := rfl

/-- Unfolding equivalence for `Theory.IsStable`. -/
@[simp, grind =] theorem isStable_iff {T : L.Theory} :
    T.IsStable ↔ ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsStableFormula φ := Iff.rfl

end OrderProperty

end Theory

/-! ### 2. Duality, Negation Shift, and Symmetries -/

section Symmetries

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

private lemma sumElim_comp_swap {γ : Type*} (x : β → γ) (y : α → γ) :
    Sum.elim x y ∘ Sum.swap = Sum.elim y x := by
  funext z; cases z <;> rfl

private lemma hasOrderPropertyAt_relabel_swap {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] {k : ℕ} (h : φ.HasOrderPropertyAt M k) :
    (φ.relabel Sum.swap).HasOrderPropertyAt M k := by
  rcases h with ⟨a, b, hab⟩
  refine ⟨fun i ↦ b i.rev, fun j ↦ a j.rev, fun i j ↦ ?_⟩
  rw [Formula.realize_relabel, sumElim_comp_swap, hab j.rev i.rev, Fin.rev_lt_rev]

/-- Reversing the roles of object and parameter variables preserves the `k`-order property in every
structure `M`. -/
theorem Formula.hasOrderPropertyAt_relabel_swap_iff {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] {k : ℕ} :
    (φ.relabel Sum.swap).HasOrderPropertyAt M k ↔ φ.HasOrderPropertyAt M k := by
  refine ⟨fun h ↦ ?_, hasOrderPropertyAt_relabel_swap⟩
  rcases hasOrderPropertyAt_relabel_swap h with ⟨a, b, hab⟩
  exact ⟨a, b, fun i j ↦ by simpa [Formula.realize_relabel, sumElim_comp_swap] using hab i j⟩

/-- If `φ(x; y)` has the `(k + 1)`-order property in `M`, then its negation `∼φ(x; y)` has the
`k`-order property in `M`. -/
theorem Formula.HasOrderPropertyAt.not_of_succ {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] {k : ℕ} (h : φ.HasOrderPropertyAt M (k + 1)) :
    Formula.HasOrderPropertyAt (∼φ) M k := by
  rcases h with ⟨a, b, hab⟩
  refine ⟨fun i ↦ a ⟨k - 1 - i.val, by omega⟩, fun j ↦ b ⟨k - j.val, by omega⟩, fun i j ↦ ?_⟩
  rw [Formula.realize_not, hab]
  change ¬ (k - 1 - i.val < k - j.val) ↔ i.val < j.val; omega

private lemma hasOrderProperty_relabel_swap {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    (hψ : T.HasOrderProperty φ) : T.HasOrderProperty (φ.relabel Sum.swap) := by
  rw [Theory.hasOrderProperty_iff_forall_nat] at hψ ⊢
  intro k
  obtain ⟨M, hStr, hNe, hMod, hk⟩ := hψ k
  let _ : L.Structure M := hStr
  have _ : Nonempty M := hNe
  have _ : M ⊨ T := hMod
  let M' : Theory.ModelType.{u, v, max u v u₂ u₁} T :=
    (Theory.ModelType.of T M).equivInduced
      (_root_.Equiv.ulift.{max u v u₂ u₁}.symm.trans _root_.Equiv.ulift.{max u v u₁ u₂})
  refine ⟨M', inferInstance, inferInstance, inferInstance, ?_⟩
  rw [Formula.hasOrderPropertyAt_relabel_swap_iff]
  let e : M ≃[L] M' :=
    (_root_.Equiv.ulift.{max u v u₂ u₁}.symm.trans
      _root_.Equiv.ulift.{max u v u₁ u₂}).inducedStructureEquiv
  rcases hk with ⟨a, b, hab⟩
  refine ⟨fun i x ↦ e (a i x), fun j y ↦ e (b j y), fun i j ↦ ?_⟩
  have hsum : Sum.elim (fun x ↦ e (a i x)) (fun y ↦ e (b j y)) = e ∘ Sum.elim (a i) (b j) :=
    funext fun z ↦ by cases z <;> rfl
  rw [hsum, StrongHomClass.realize_formula e, hab]

/-- Variable-partition swap symmetry of `Theory.HasOrderProperty`. -/
theorem Theory.hasOrderProperty_relabel_swap_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    T.HasOrderProperty (φ.relabel Sum.swap) ↔ T.HasOrderProperty φ := by
  refine ⟨fun h ↦ ?_, hasOrderProperty_relabel_swap⟩
  rw [Theory.hasOrderProperty_iff_forall_nat]
  intro k
  obtain ⟨M, hStr, hNe, hMod, a, b, hab⟩ :=
    (Theory.hasOrderProperty_iff_forall_nat.mp (hasOrderProperty_relabel_swap h)) k
  let _ : L.Structure M := hStr
  exact ⟨M, hStr, hNe, hMod, a, b,
    fun i j ↦ by simpa [Formula.realize_relabel, sumElim_comp_swap] using hab i j⟩

/-- Variable-partition swap symmetry of `Theory.IsStableFormula`. -/
theorem Theory.isStableFormula_relabel_swap_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    T.IsStableFormula (φ.relabel Sum.swap) ↔ T.IsStableFormula φ :=
  not_congr Theory.hasOrderProperty_relabel_swap_iff

/-- Negation invariance of `Theory.HasOrderProperty`. -/
theorem Theory.hasOrderProperty_not_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    T.HasOrderProperty (∼φ) ↔ T.HasOrderProperty φ := by
  have hnot (ψ : L.Formula (α ⊕ β)) (hψ : T.HasOrderProperty ψ) : T.HasOrderProperty (∼ψ) := by
    rw [Theory.hasOrderProperty_iff_forall_nat] at hψ ⊢
    intro k
    obtain ⟨M, hStr, hNe, hMod, hk⟩ := hψ (k + 1)
    let _ : L.Structure M := hStr
    exact ⟨M, hStr, hNe, hMod, hk.not_of_succ⟩
  refine ⟨fun h ↦ ?_, hnot φ⟩
  have hnn := hnot (∼φ) h
  rw [Theory.hasOrderProperty_iff_forall_nat] at hnn ⊢
  intro k
  obtain ⟨M, hStr, hNe, hMod, a, b, hab⟩ := hnn k
  let _ : L.Structure M := hStr
  exact ⟨M, hStr, hNe, hMod, a, b, fun i j ↦ by simpa using hab i j⟩

/-- Negation invariance of `Theory.IsStableFormula`. -/
theorem Theory.isStableFormula_not_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    T.IsStableFormula (∼φ) ↔ T.IsStableFormula φ :=
  not_congr Theory.hasOrderProperty_not_iff

end Symmetries

/-! ### 3. Local `2`-Rank, Binary `φ`-Trees, Ramsey Dichotomy, and Hodges–Shelah Extraction -/

section BinaryTrees

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

namespace Formula

/-- Recursive finite local `2`-rank predicate: `φ.HasLocalTwoRankAtLeast M X h` asserts that `X`
can be recursively split `h` times by instances `φ(x; b)` and `∼φ(x; b)` into nonempty pieces. -/
def HasLocalTwoRankAtLeast (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (X : Set (α → M)) : ℕ → Prop
  | 0 => X.Nonempty
  | h + 1 =>
    ∃ b : β → M,
      φ.HasLocalTwoRankAtLeast M (X ∩ {a | φ.Realize (Sum.elim a b)}) h ∧
      φ.HasLocalTwoRankAtLeast M (X ∩ {a | ¬ φ.Realize (Sum.elim a b)}) h

/-- Definitional equality for `Formula.HasLocalTwoRankAtLeast`. -/
theorem hasLocalTwoRankAtLeast_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (X : Set (α → M)) (h : ℕ) : φ.HasLocalTwoRankAtLeast M X h =
      match h with
      | 0 => X.Nonempty
      | h' + 1 => ∃ b : β → M,
          φ.HasLocalTwoRankAtLeast M (X ∩ {a | φ.Realize (Sum.elim a b)}) h' ∧
          φ.HasLocalTwoRankAtLeast M (X ∩ {a | ¬ φ.Realize (Sum.elim a b)}) h' := by
  cases h <;> rfl

/-- A set `X` has local `2`-rank at least `0` for `φ` in `M` if and only if `X` is nonempty. -/
@[simp, grind =] theorem hasLocalTwoRankAtLeast_zero (φ : L.Formula (α ⊕ β)) (M : Type w)
    [L.Structure M] (X : Set (α → M)) : φ.HasLocalTwoRankAtLeast M X 0 ↔ X.Nonempty := Iff.rfl

/-- Recursive step for `Formula.HasLocalTwoRankAtLeast` at `h + 1`. -/
@[simp, grind =] theorem hasLocalTwoRankAtLeast_succ (φ : L.Formula (α ⊕ β)) (M : Type w)
    [L.Structure M] (X : Set (α → M)) (h : ℕ) :
    φ.HasLocalTwoRankAtLeast M X (h + 1) ↔
      ∃ b : β → M,
        φ.HasLocalTwoRankAtLeast M (X ∩ {a | φ.Realize (Sum.elim a b)}) h ∧
        φ.HasLocalTwoRankAtLeast M (X ∩ {a | ¬ φ.Realize (Sum.elim a b)}) h := Iff.rfl

/-- Upward monotonicity of `HasLocalTwoRankAtLeast` in the ambient set `X`. -/
theorem HasLocalTwoRankAtLeast.mono_set {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {X Y : Set (α → M)} {h : ℕ} (hXY : X ⊆ Y) (hr : φ.HasLocalTwoRankAtLeast M X h) :
    φ.HasLocalTwoRankAtLeast M Y h := by
  induction h generalizing X Y with
  | zero => exact hr.mono hXY
  | succ h ih =>
    rcases hr with ⟨b, hpos, hneg⟩
    exact ⟨b, ih (Set.inter_subset_inter_left _ hXY) hpos,
      ih (Set.inter_subset_inter_left _ hXY) hneg⟩

/-- Downward monotonicity of `HasLocalTwoRankAtLeast` in the rank bound `h`. -/
theorem HasLocalTwoRankAtLeast.mono {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {X : Set (α → M)} {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) (hr : φ.HasLocalTwoRankAtLeast M X h₂) :
    φ.HasLocalTwoRankAtLeast M X h₁ := by
  induction hh with
  | refl => exact hr
  | @step m _ ih => rcases hr with ⟨_, hpos, _⟩; exact ih (hpos.mono_set Set.inter_subset_left)

/-- Existence of a binary `φ`-tree of height `h` with leaves in `X ⊆ M^α`: internal nodes are
indexed by prefixes `σ : Fin r → Bool` (`0 ≤ r < h`) carrying `b r σ : β → M`, and leaves are
indexed by `τ : Fin h → Bool` carrying `a τ ∈ X` with `M ⊨ φ(a τ; b r (τ ↾ r))` iff `τ r = true`. -/
def HasBinaryPhiTreeIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (X : Set (α → M)) (h : ℕ) : Prop :=
  ∃ (b : ∀ r : Fin h, (Fin r.val → Bool) → β → M) (a : (Fin h → Bool) → α → M),
    (∀ τ, a τ ∈ X) ∧ ∀ (τ : Fin h → Bool) (r : Fin h),
      φ.Realize (Sum.elim (a τ) (b r (fun i ↦ τ ⟨i.val, i.isLt.trans r.isLt⟩))) ↔ τ r = true

/-- Definitional equality for `Formula.HasBinaryPhiTreeIn`. -/
theorem hasBinaryPhiTreeIn_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (X : Set (α → M)) (h : ℕ) : φ.HasBinaryPhiTreeIn M X h =
      ∃ (b : ∀ r : Fin h, (Fin r.val → Bool) → β → M) (a : (Fin h → Bool) → α → M),
        (∀ τ, a τ ∈ X) ∧ ∀ (τ : Fin h → Bool) (r : Fin h),
          φ.Realize (Sum.elim (a τ) (b r (fun i ↦ τ ⟨i.val, i.isLt.trans r.isLt⟩))) ↔
            τ r = true := rfl

/-- Unfolding equivalence for `Formula.HasBinaryPhiTreeIn`. -/
@[simp, grind =] theorem hasBinaryPhiTreeIn_iff {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {X : Set (α → M)} {h : ℕ} : φ.HasBinaryPhiTreeIn M X h ↔
      ∃ (b : ∀ r : Fin h, (Fin r.val → Bool) → β → M) (a : (Fin h → Bool) → α → M),
        (∀ τ, a τ ∈ X) ∧ ∀ (τ : Fin h → Bool) (r : Fin h),
          φ.Realize (Sum.elim (a τ) (b r (fun i ↦ τ ⟨i.val, i.isLt.trans r.isLt⟩))) ↔
            τ r = true := Iff.rfl

/-- Existence of an unrestricted binary `φ`-tree of height `h` in `M`. -/
def HasBinaryPhiTree (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (h : ℕ) : Prop :=
  φ.HasBinaryPhiTreeIn M Set.univ h

/-- Definitional equality for `Formula.HasBinaryPhiTree`. -/
theorem hasBinaryPhiTree_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (h : ℕ) :
    φ.HasBinaryPhiTree M h = φ.HasBinaryPhiTreeIn M Set.univ h := rfl

/-- Unfolding equivalence for `Formula.HasBinaryPhiTree`. -/
@[simp, grind =] theorem hasBinaryPhiTree_iff {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {h : ℕ} : φ.HasBinaryPhiTree M h ↔ φ.HasBinaryPhiTreeIn M Set.univ h := Iff.rfl

end Formula

/-! ### Internal Binary Tree Representation -/

private inductive BinTree (ν : Type*) (μ : Type*)
  | leaf : μ → BinTree ν μ
  | node : ν → BinTree ν μ → BinTree ν μ → BinTree ν μ

namespace BinTree

private def IsFull {ν μ : Type*} : ℕ → BinTree ν μ → Prop
  | 0, .leaf _ => True
  | 0, .node _ _ _ => False
  | _ + 1, .leaf _ => False
  | h + 1, .node _ l r => IsFull h l ∧ IsFull h r

private def leafSet {ν μ : Type*} : BinTree ν μ → Set μ
  | .leaf a => {a}
  | .node _ l r => leafSet l ∪ leafSet r

private def nodeSet {ν μ : Type*} : BinTree ν μ → Set ν
  | .leaf _ => ∅
  | .node b l r => insert b (nodeSet l ∪ nodeSet r)

private def firstLeaf {ν μ : Type*} : BinTree ν μ → μ
  | .leaf a => a
  | .node _ l _ => firstLeaf l

private lemma firstLeaf_mem {ν μ : Type*} (t : BinTree ν μ) : t.firstLeaf ∈ t.leafSet := by
  induction t with
  | leaf a => exact Set.mem_singleton a
  | node _ l _ ih => exact Set.mem_union_left _ ih

private def IsPhiOrdered (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] :
    BinTree (β → M) (α → M) → Prop
  | .leaf _ => True
  | .node b l r =>
    (∀ a ∈ l.leafSet, ¬ φ.Realize (Sum.elim a b)) ∧
    (∀ a ∈ r.leafSet, φ.Realize (Sum.elim a b)) ∧ IsPhiOrdered φ M l ∧ IsPhiOrdered φ M r

private lemma exists_tree_iff_hasLocalTwoRankAtLeast {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] {X : Set (α → M)} {h : ℕ} :
    (∃ t : BinTree (β → M) (α → M), t.IsFull h ∧ t.leafSet ⊆ X ∧ t.IsPhiOrdered φ M) ↔
      φ.HasLocalTwoRankAtLeast M X h := by
  induction h generalizing X with
  | zero =>
    refine ⟨fun ⟨t, ht, hX, _⟩ ↦ ?_, fun ⟨a, ha⟩ ↦
      ⟨.leaf a, trivial, Set.singleton_subset_iff.mpr ha, trivial⟩⟩
    cases t with
    | leaf a => exact ⟨a, hX (Set.mem_singleton a)⟩
    | node _ _ _ => exact False.elim ht
  | succ h ih =>
    constructor
    · rintro ⟨t, ht, hX, hord⟩
      cases t with
      | leaf _ => exact False.elim ht
      | node b l r =>
        rcases ht with ⟨hlF, hrF⟩; rcases hord with ⟨hlNeg, hrPos, hlOrd, hrOrd⟩
        exact ⟨b,
          ih.mp ⟨r, hrF, fun a ha ↦ ⟨hX (Set.mem_union_right _ ha), hrPos a ha⟩, hrOrd⟩,
          ih.mp ⟨l, hlF, fun a ha ↦ ⟨hX (Set.mem_union_left _ ha), hlNeg a ha⟩, hlOrd⟩⟩
    · rintro ⟨b, hpos, hneg⟩
      rcases ih.mpr hpos with ⟨r, hrF, hrX, hrOrd⟩
      rcases ih.mpr hneg with ⟨l, hlF, hlX, hlOrd⟩
      exact ⟨.node b l r, ⟨hlF, hrF⟩, fun a h ↦ h.elim (fun ha ↦ (hlX ha).1) fun ha ↦ (hrX ha).1,
        fun a ha ↦ (hlX ha).2, fun a ha ↦ (hrX ha).2, hlOrd, hrOrd⟩

private lemma exists_maps {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {Q : (β → M) → Prop} :
    ∀ {h : ℕ} {X : Set (α → M)} {t : BinTree (β → M) (α → M)},
      t.IsFull h → t.leafSet ⊆ X → t.IsPhiOrdered φ M → (∀ d ∈ t.nodeSet, Q d) →
      ∃ (b : ∀ r : Fin h, (Fin r.val → Bool) → β → M) (a : (Fin h → Bool) → α → M),
        (∀ τ, a τ ∈ X) ∧ (∀ r σ, Q (b r σ)) ∧
        ∀ (τ : Fin h → Bool) (r : Fin h),
          φ.Realize (Sum.elim (a τ) (b r (fun i ↦ τ ⟨i.val, i.isLt.trans r.isLt⟩))) ↔
            τ r = true := by
  intro h; induction h with
  | zero =>
    intro X t hs hX _ _
    cases t with
    | leaf a₀ => exact ⟨finZeroElim, fun _ ↦ a₀, fun _ ↦ hX (Set.mem_singleton a₀),
        fun r ↦ r.elim0, fun _ r ↦ r.elim0⟩
    | node _ _ _ => exact False.elim hs
  | succ h ih =>
    intro X t hs hX hord hQ
    cases t with
    | leaf _ => exact False.elim hs
    | node d₀ l r =>
      rcases hs with ⟨hlF, hrF⟩; rcases hord with ⟨hlNeg, hrPos, hlOrd, hrOrd⟩
      rcases ih (X := X ∩ {a | ¬ φ.Realize (Sum.elim a d₀)}) hlF
        (fun a ha ↦ ⟨hX (Set.mem_union_left _ ha), hlNeg a ha⟩) hlOrd
        (fun d hd ↦ hQ d (Set.mem_insert_of_mem _ (Set.mem_union_left _ hd))) with
        ⟨bL, aL, haLX, hbLQ, hbaL⟩
      rcases ih (X := X ∩ {a | φ.Realize (Sum.elim a d₀)}) hrF
        (fun a ha ↦ ⟨hX (Set.mem_union_right _ ha), hrPos a ha⟩) hrOrd
        (fun d hd ↦ hQ d (Set.mem_insert_of_mem _ (Set.mem_union_right _ hd))) with
        ⟨bR, aR, haRX, hbRQ, hbaR⟩
      let b : ∀ q : Fin (h + 1), (Fin q.val → Bool) → β → M :=
        Fin.cases (fun _ ↦ d₀) (fun q σ ↦
          if σ ⟨0, Nat.succ_pos q.val⟩ then bR q (fun i ↦ σ i.succ) else bL q (fun i ↦ σ i.succ))
      let a : (Fin (h + 1) → Bool) → α → M :=
        fun τ ↦ if τ 0 then aR (fun i ↦ τ i.succ) else aL (fun i ↦ τ i.succ)
      refine ⟨b, a, fun τ ↦ ?_, fun q ↦ ?_, fun τ q ↦ ?_⟩
      · dsimp only [a]; split_ifs <;> [exact (haRX _).1; exact (haLX _).1]
      · refine Fin.cases (fun _ ↦ hQ d₀ (Set.mem_insert _ _)) (fun q' σ ↦ ?_) q
        dsimp only [b]; rw [Fin.cases_succ]; split_ifs <;> [exact hbRQ q' _; exact hbLQ q' _]
      · refine Fin.cases ?_ (fun q' ↦ ?_) q
        · dsimp only [a, b]; rw [Fin.cases_zero]
          cases hτ0 : τ 0
          · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact (haLX _).2
          · simp only [↓reduceIte, iff_true]; exact (haRX _).2
        · dsimp only [a, b]; rw [Fin.cases_succ]
          cases hτ0 : τ 0
          · have h0 : τ ⟨0, (Nat.succ_pos q'.val).trans q'.succ.isLt⟩ = false := hτ0
            simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hbaL (fun i ↦ τ i.succ) q'
          · have h0 : τ ⟨0, (Nat.succ_pos q'.val).trans q'.succ.isLt⟩ = true := hτ0
            simp only [h0, ↓reduceIte]; exact hbaR (fun i ↦ τ i.succ) q'

/-- Ramsey monochromatic subtree extraction on internal `BinTree` witnesses. -/
private lemma ramsey_subtree {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (P : (β → M) → Prop) :
    ∀ {s r₀ r₁ : ℕ} {t : BinTree (β → M) (α → M)},
      r₀ + r₁ = s → t.IsFull s → t.IsPhiOrdered φ M →
      (∃ s₀ : BinTree (β → M) (α → M),
        s₀.IsFull r₀ ∧ s₀.leafSet ⊆ t.leafSet ∧ s₀.nodeSet ⊆ t.nodeSet ∧
        s₀.IsPhiOrdered φ M ∧ ∀ d ∈ s₀.nodeSet, ¬ P d) ∨
      (∃ s₁ : BinTree (β → M) (α → M),
        s₁.IsFull r₁ ∧ s₁.leafSet ⊆ t.leafSet ∧ s₁.nodeSet ⊆ t.nodeSet ∧
        s₁.IsPhiOrdered φ M ∧ ∀ d ∈ s₁.nodeSet, P d) := by
  intro s; induction s with
  | zero =>
    intro r₀ r₁ t hs _ _; obtain rfl : r₀ = 0 := by omega
    exact Or.inl ⟨.leaf t.firstLeaf, trivial, Set.singleton_subset_iff.mpr t.firstLeaf_mem,
      Set.empty_subset _, trivial, fun _ hd ↦ False.elim hd⟩
  | succ s ih =>
    intro r₀ r₁ t hs hfull hord
    have hleaf (Q : (β → M) → Prop) : ∃ u : BinTree (β → M) (α → M),
        u.IsFull 0 ∧ u.leafSet ⊆ t.leafSet ∧ u.nodeSet ⊆ t.nodeSet ∧
        u.IsPhiOrdered φ M ∧ ∀ d ∈ u.nodeSet, Q d :=
      ⟨.leaf t.firstLeaf, trivial, Set.singleton_subset_iff.mpr t.firstLeaf_mem,
        Set.empty_subset _, trivial, fun _ hd ↦ False.elim hd⟩
    rcases Nat.eq_zero_or_pos r₀ with rfl | hr₀; · exact Or.inl (hleaf _)
    rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁; · exact Or.inr (hleaf _)
    obtain ⟨r₀', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr₀)
    obtain ⟨r₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr₁)
    cases t with
    | leaf _ => exact False.elim hfull
    | node d₀ tL tR =>
      rcases hfull with ⟨hlF, hrF⟩; rcases hord with ⟨hlNeg, hrPos, hlOrd, hrOrd⟩
      have subL {u : BinTree (β → M) (α → M)} (hN : u.nodeSet ⊆ tL.nodeSet) :
          u.nodeSet ⊆ (BinTree.node d₀ tL tR).nodeSet :=
        hN.trans (Set.subset_union_left.trans (Set.subset_insert _ _))
      have subR {u : BinTree (β → M) (α → M)} (hN : u.nodeSet ⊆ tR.nodeSet) :
          u.nodeSet ⊆ (BinTree.node d₀ tL tR).nodeSet :=
        hN.trans (Set.subset_union_right.trans (Set.subset_insert _ _))
      by_cases hd₀ : P d₀
      · have hs' : (r₀' + 1) + r₁' = s := by omega
        rcases ih hs' hlF hlOrd with
          ⟨sL, hsLF, hsLL, hsLN, hsLOrd, hsLP⟩ | ⟨sL, hsLF, hsLL, hsLN, hsLOrd, hsLP⟩
        · exact Or.inl ⟨sL, hsLF, hsLL.trans Set.subset_union_left, subL hsLN, hsLOrd, hsLP⟩
        rcases ih hs' hrF hrOrd with
          ⟨sR, hsRF, hsRL, hsRN, hsROrd, hsRP⟩ | ⟨sR, hsRF, hsRL, hsRN, hsROrd, hsRP⟩
        · exact Or.inl ⟨sR, hsRF, hsRL.trans Set.subset_union_right, subR hsRN, hsROrd, hsRP⟩
        exact Or.inr ⟨.node d₀ sL sR, ⟨hsLF, hsRF⟩, Set.union_subset_union hsLL hsRL,
          Set.insert_subset_insert (Set.union_subset_union hsLN hsRN),
          ⟨fun a ha ↦ hlNeg a (hsLL ha), fun a ha ↦ hrPos a (hsRL ha), hsLOrd, hsROrd⟩,
          fun d hd ↦ hd.elim (fun h ↦ h ▸ hd₀) fun h ↦ h.elim (hsLP d) (hsRP d)⟩
      · have hs' : r₀' + (r₁' + 1) = s := by omega
        rcases ih hs' hlF hlOrd with
          ⟨sL, hsLF, hsLL, hsLN, hsLOrd, hsLP⟩ | ⟨sL, hsLF, hsLL, hsLN, hsLOrd, hsLP⟩
        · rcases ih hs' hrF hrOrd with
            ⟨sR, hsRF, hsRL, hsRN, hsROrd, hsRP⟩ | ⟨sR, hsRF, hsRL, hsRN, hsROrd, hsRP⟩
          · exact Or.inl ⟨.node d₀ sL sR, ⟨hsLF, hsRF⟩, Set.union_subset_union hsLL hsRL,
              Set.insert_subset_insert (Set.union_subset_union hsLN hsRN),
              ⟨fun a ha ↦ hlNeg a (hsLL ha), fun a ha ↦ hrPos a (hsRL ha), hsLOrd, hsROrd⟩,
              fun d hd ↦ hd.elim (fun h ↦ h ▸ hd₀) fun h ↦ h.elim (hsLP d) (hsRP d)⟩
          · exact Or.inr ⟨sR, hsRF, hsRL.trans Set.subset_union_right, subR hsRN, hsROrd, hsRP⟩
        · exact Or.inr ⟨sL, hsLF, hsLL.trans Set.subset_union_left, subL hsLN, hsLOrd, hsLP⟩

end BinTree

private lemma hasLocalTwoRankAtLeast_of_hasBinaryPhiTreeIn {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] :
    ∀ {h : ℕ} {X : Set (α → M)}, φ.HasBinaryPhiTreeIn M X h → φ.HasLocalTwoRankAtLeast M X h
  | 0, _, ⟨_, a, haX, _⟩ => ⟨a finZeroElim, haX finZeroElim⟩
  | h + 1, X, ⟨b, a, haX, hba⟩ => by
    have branch (c : Bool) : φ.HasBinaryPhiTreeIn M
        (X ∩ {x | φ.Realize (Sum.elim x (b 0 finZeroElim)) ↔ c = true}) h := by
      refine ⟨fun r σ ↦ b r.succ (Fin.cons (α := fun _ ↦ Bool) c σ),
        fun τ ↦ a (Fin.cons (α := fun _ ↦ Bool) c τ), fun τ ↦ ⟨haX _, ?_⟩, fun τ r ↦ ?_⟩
      · have h0 := hba (Fin.cons (α := fun _ ↦ Bool) c τ) 0
        have hp : (fun i : Fin (0 : Fin (h + 1)).val ↦
            (Fin.cons (α := fun _ ↦ Bool) c τ) ⟨i.val, i.isLt.trans (0 : Fin (h + 1)).isLt⟩) =
            finZeroElim := funext fun i ↦ i.elim0
        exact hp ▸ h0
      · have hr := hba (Fin.cons (α := fun _ ↦ Bool) c τ) r.succ
        have hc : (fun i : Fin r.succ.val ↦
            (Fin.cons (α := fun _ ↦ Bool) c τ) ⟨i.val, i.isLt.trans r.succ.isLt⟩) =
            Fin.cons (α := fun _ ↦ Bool) c (fun j : Fin r.val ↦ τ ⟨j.val, j.isLt.trans r.isLt⟩) :=
          funext (Fin.cases rfl fun _ ↦ rfl)
        dsimp only; rw [← hc]; exact hr
    refine ⟨b 0 finZeroElim,
      Formula.HasLocalTwoRankAtLeast.mono_set ?_
        (hasLocalTwoRankAtLeast_of_hasBinaryPhiTreeIn (branch true)),
      Formula.HasLocalTwoRankAtLeast.mono_set ?_
        (hasLocalTwoRankAtLeast_of_hasBinaryPhiTreeIn (branch false))⟩
    · exact fun _ hx ↦ ⟨hx.1, hx.2.mpr rfl⟩
    · exact fun _ hx ↦ ⟨hx.1, fun hφ ↦ Bool.false_ne_true (hx.2.mp hφ)⟩

/-- Equivalence between finite local `2`-rank at least `h` on `X` and existence of a binary
`φ`-tree of height `h` with leaves in `X`. -/
theorem Formula.hasLocalTwoRankAtLeast_iff_hasBinaryPhiTreeIn {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] {X : Set (α → M)} {h : ℕ} :
    φ.HasLocalTwoRankAtLeast M X h ↔ φ.HasBinaryPhiTreeIn M X h := by
  refine ⟨fun hr ↦ ?_, hasLocalTwoRankAtLeast_of_hasBinaryPhiTreeIn⟩
  rcases BinTree.exists_tree_iff_hasLocalTwoRankAtLeast.mpr hr with ⟨t, hF, hX, hO⟩
  rcases BinTree.exists_maps (Q := fun _ ↦ True) hF hX hO (fun _ _ ↦ trivial) with
    ⟨b, a, haX, _, hba⟩
  exact ⟨b, a, haX, hba⟩

/-- **Ramsey Monochromatic Binary Subtree Lemma**: given a binary `φ`-tree of height `r₀ + r₁`
inside `X` and any predicate `P` on `β → M`, either `X` contains a binary `φ`-tree of height `r₀`
all of whose node parameters satisfy `¬ P`, or `X` contains a binary `φ`-tree of height `r₁` all
of whose node parameters satisfy `P`. -/
theorem Formula.HasBinaryPhiTreeIn.ramsey_dichotomy {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] {X : Set (α → M)} {r₀ r₁ : ℕ}
    (ht : φ.HasBinaryPhiTreeIn M X (r₀ + r₁)) (P : (β → M) → Prop) :
    (∃ (b : ∀ r : Fin r₀, (Fin r.val → Bool) → β → M) (a : (Fin r₀ → Bool) → α → M),
      (∀ τ, a τ ∈ X) ∧ (∀ r σ, ¬ P (b r σ)) ∧
      ∀ (τ : Fin r₀ → Bool) (r : Fin r₀),
        φ.Realize (Sum.elim (a τ) (b r (fun i ↦ τ ⟨i.val, i.isLt.trans r.isLt⟩))) ↔
          τ r = true) ∨
    (∃ (b : ∀ r : Fin r₁, (Fin r.val → Bool) → β → M) (a : (Fin r₁ → Bool) → α → M),
      (∀ τ, a τ ∈ X) ∧ (∀ r σ, P (b r σ)) ∧
      ∀ (τ : Fin r₁ → Bool) (r : Fin r₁),
        φ.Realize (Sum.elim (a τ) (b r (fun i ↦ τ ⟨i.val, i.isLt.trans r.isLt⟩))) ↔
          τ r = true) := by
  rcases BinTree.exists_tree_iff_hasLocalTwoRankAtLeast.mpr
    (Formula.hasLocalTwoRankAtLeast_iff_hasBinaryPhiTreeIn.mpr ht) with ⟨t, htF, htX, htOrd⟩
  rcases BinTree.ramsey_subtree P rfl htF htOrd with
    ⟨s₀, hs₀F, hs₀L, _, hs₀Ord, hs₀P⟩ | ⟨s₁, hs₁F, hs₁L, _, hs₁Ord, hs₁P⟩
  · exact Or.inl (BinTree.exists_maps hs₀F (hs₀L.trans htX) hs₀Ord hs₀P)
  · exact Or.inr (BinTree.exists_maps hs₁F (hs₁L.trans htX) hs₁Ord hs₁P)

/-- Explicit recursive Ramsey height bound for the Hodges–Shelah finite order extraction theorem:
any binary `φ`-tree of height `hodgesShelahHeight k l` (with `1 ≤ k` and `1 ≤ l`) contains either
a strict `<`-pattern of length `k` or a non-strict `≤`-pattern of length `l`. -/
def hodgesShelahHeight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ + 1 => 1
  | _ + 2, 1 => 1
  | k + 2, l + 2 => hodgesShelahHeight (k + 1) (l + 2) + hodgesShelahHeight (k + 2) (l + 1) + 2

/-- Definitional equality for `hodgesShelahHeight`. -/
theorem hodgesShelahHeight_def (k l : ℕ) :
    hodgesShelahHeight k l =
      match k, l with
      | 0, _ => 0
      | _, 0 => 0
      | 1, _ + 1 => 1
      | _ + 2, 1 => 1
      | k' + 2, l' + 2 =>
        hodgesShelahHeight (k' + 1) (l' + 2) + hodgesShelahHeight (k' + 2) (l' + 1) + 2 := by
  rcases k with _ | _ | k <;> rcases l with _ | _ | l <;> simp [hodgesShelahHeight]

/-- Base case `hodgesShelahHeight 0 l = 0`. -/
@[simp, grind =] theorem hodgesShelahHeight_zero_left (l : ℕ) : hodgesShelahHeight 0 l = 0 := by
  simp [hodgesShelahHeight]

/-- Base case `hodgesShelahHeight k 0 = 0`. -/
@[simp, grind =] theorem hodgesShelahHeight_zero_right (k : ℕ) : hodgesShelahHeight k 0 = 0 := by
  cases k <;> simp [hodgesShelahHeight]

/-- Base case `hodgesShelahHeight 1 (l + 1) = 1`. -/
@[simp, grind =] theorem hodgesShelahHeight_one_left (l : ℕ) :
    hodgesShelahHeight 1 (l + 1) = 1 := by simp [hodgesShelahHeight]

/-- Base case `hodgesShelahHeight (k + 2) 1 = 1`. -/
@[simp, grind =] theorem hodgesShelahHeight_one_right (k : ℕ) :
    hodgesShelahHeight (k + 2) 1 = 1 := by simp [hodgesShelahHeight]

/-- Recursive step for `hodgesShelahHeight` when both arguments are at least `2`. -/
@[simp, grind =] theorem hodgesShelahHeight_succ_succ (k l : ℕ) :
    hodgesShelahHeight (k + 2) (l + 2) =
      hodgesShelahHeight (k + 1) (l + 2) + hodgesShelahHeight (k + 2) (l + 1) + 2 := by
  simp [hodgesShelahHeight]

private lemma BinTree.exists_lt_or_le_pattern {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] :
    ∀ {n k l : ℕ} {t : BinTree (β → M) (α → M)},
      k + l = n → 1 ≤ k → 1 ≤ l → t.IsFull (hodgesShelahHeight k l) → t.IsPhiOrdered φ M →
      (∃ (c : Fin k → α → M) (d : Fin k → β → M),
        (∀ i, c i ∈ t.leafSet) ∧ (∀ j, d j ∈ t.nodeSet) ∧
        ∀ i j : Fin k, φ.Realize (Sum.elim (c i) (d j)) ↔ i < j) ∨
      (∃ (c : Fin l → α → M) (d : Fin l → β → M),
        (∀ i, c i ∈ t.leafSet) ∧ (∀ j, d j ∈ t.nodeSet) ∧
        ∀ i j : Fin l, φ.Realize (Sum.elim (c i) (d j)) ↔ i ≤ j) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k l t hkl hk1 hl1 hfull hord
    obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨l₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    cases k₀ with
    | zero =>
      rw [hodgesShelahHeight_one_left] at hfull
      cases t with
      | leaf _ => exact False.elim hfull
      | node b₀ tL tR =>
        rcases hord with ⟨hlNeg, _, _, _⟩
        refine Or.inl ⟨fun _ ↦ tL.firstLeaf, fun _ ↦ b₀,
          fun _ ↦ Set.mem_union_left _ tL.firstLeaf_mem, fun _ ↦ Set.mem_insert b₀ _, fun i j ↦ ?_⟩
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [hlNeg tL.firstLeaf tL.firstLeaf_mem]
    | succ k' =>
      cases l₀ with
      | zero =>
        rw [hodgesShelahHeight_one_right] at hfull
        cases t with
        | leaf _ => exact False.elim hfull
        | node b₀ tL tR =>
          rcases hord with ⟨_, hrPos, _, _⟩
          refine Or.inr ⟨fun _ ↦ tR.firstLeaf, fun _ ↦ b₀,
            fun _ ↦ Set.mem_union_right _ tR.firstLeaf_mem,
            fun _ ↦ Set.mem_insert b₀ _, fun i j ↦ ?_⟩
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          simp [hrPos tR.firstLeaf tR.firstLeaf_mem]
      | succ l' =>
        rw [hodgesShelahHeight_succ_succ] at hfull
        cases t with
        | leaf _ => exact False.elim hfull
        | node bRoot tL tR =>
          rcases hfull with ⟨_, hrFull⟩; rcases hord with ⟨hlNeg, hrPos, _, hrOrd⟩
          let aStar : α → M := tL.firstLeaf
          have haStarL : aStar ∈ tL.leafSet := tL.firstLeaf_mem
          have haStarRoot : ¬ φ.Realize (Sum.elim aStar bRoot) := hlNeg aStar haStarL
          have hsum : hodgesShelahHeight (k' + 1) (l' + 2) +
              (hodgesShelahHeight (k' + 2) (l' + 1) + 1) =
              hodgesShelahHeight (k' + 1) (l' + 2) + hodgesShelahHeight (k' + 2) (l' + 1) + 1 :=
            (Nat.add_assoc _ _ _).symm
          rcases BinTree.ramsey_subtree (fun d ↦ φ.Realize (Sum.elim aStar d)) hsum hrFull hrOrd
            with ⟨s₀, hs₀F, hs₀L, hs₀N, hs₀Ord, hs₀Neg⟩ | ⟨s₁, hs₁F, hs₁L, hs₁N, hs₁Ord, hs₁Pos⟩
          · rcases ih ((k' + 1) + (l' + 2)) (by omega) rfl (by omega) (by omega) hs₀F hs₀Ord with
              ⟨c, d, hcL, hdN, hcd⟩ | ⟨c, d, hcL, hdN, hcd⟩
            · refine Or.inl ⟨Fin.snoc c aStar, Fin.snoc d bRoot,
                Fin.lastCases (by rw [Fin.snoc_last]; exact Set.mem_union_left _ haStarL)
                  (fun i₀ ↦ by rw [Fin.snoc_castSucc]; exact Set.mem_union_right _ (hs₀L (hcL i₀))),
                Fin.lastCases (by rw [Fin.snoc_last]; exact Set.mem_insert bRoot _)
                  (fun j₀ ↦ by
                    rw [Fin.snoc_castSucc]
                    exact Set.mem_insert_of_mem _ (Set.mem_union_right _ (hs₀N (hdN j₀)))),
                fun i j ↦ ?_⟩
              refine Fin.lastCases (Fin.lastCases ?_ fun j₀ ↦ ?_)
                (fun i₀ ↦ Fin.lastCases ?_ fun j₀ ↦ ?_) j i
              · simp [haStarRoot]
              · simp [hrPos (c j₀) (hs₀L (hcL j₀)), Fin.castSucc_lt_last]
              · have hlt : ¬ (Fin.last (k' + 1) < i₀.castSucc) := not_lt.mpr (Fin.le_last _)
                simp [hs₀Neg (d i₀) (hdN i₀), hlt]
              · simp [hcd j₀ i₀]
            · exact Or.inr ⟨c, d, fun i ↦ Set.mem_union_right _ (hs₀L (hcL i)),
                fun j ↦ Set.mem_insert_of_mem _ (Set.mem_union_right _ (hs₀N (hdN j))), hcd⟩
          · cases s₁ with
            | leaf _ => exact False.elim hs₁F
            | node dStar s₁L s₁R =>
              rcases hs₁F with ⟨hs₁LF, _⟩; rcases hs₁Ord with ⟨hs₁LNeg, _, hs₁LOrd, _⟩
              have hdStarPos : φ.Realize (Sum.elim aStar dStar) :=
                hs₁Pos dStar (Set.mem_insert dStar _)
              rcases ih ((k' + 2) + (l' + 1)) (by omega) rfl (by omega) (by omega) hs₁LF hs₁LOrd
                with ⟨c, d, hcL, hdN, hcd⟩ | ⟨c, d, hcL, hdN, hcd⟩
              · exact Or.inl ⟨c, d,
                  fun i ↦ Set.mem_union_right _ (hs₁L (Set.mem_union_left _ (hcL i))),
                  fun j ↦ Set.mem_insert_of_mem _ (Set.mem_union_right _
                    (hs₁N (Set.mem_insert_of_mem _ (Set.mem_union_left _ (hdN j))))), hcd⟩
              · refine Or.inr ⟨Fin.cons (α := fun _ ↦ α → M) aStar c,
                  Fin.cons (α := fun _ ↦ β → M) dStar d,
                  Fin.cases (Set.mem_union_left _ haStarL) (fun i₀ ↦
                    Set.mem_union_right _ (hs₁L (Set.mem_union_left _ (hcL i₀)))),
                  Fin.cases (Set.mem_insert_of_mem _
                    (Set.mem_union_right _ (hs₁N (Set.mem_insert dStar _))))
                    (fun j₀ ↦ Set.mem_insert_of_mem _ (Set.mem_union_right _
                      (hs₁N (Set.mem_insert_of_mem _ (Set.mem_union_left _ (hdN j₀)))))),
                  fun i j ↦ ?_⟩
                refine Fin.cases (Fin.cases ?_ fun i₀ ↦ ?_)
                  (fun j₀ ↦ Fin.cases ?_ fun i₀ ↦ ?_) j i
                · simp [hdStarPos]
                · have hle : ¬ (i₀.succ ≤ 0) := not_le.mpr (Fin.succ_pos i₀)
                  simp [hs₁LNeg (c i₀) (hcL i₀), hle]
                · have hpos : φ.Realize (Sum.elim aStar (d j₀)) :=
                    hs₁Pos (d j₀) (Set.mem_insert_of_mem _ (Set.mem_union_left _ (hdN j₀)))
                  simp [hpos]
                · simp [hcd i₀ j₀]

/-- **Hodges–Shelah Finite Order Extraction Theorem**: for any `1 ≤ k` and `1 ≤ l`, if `M` contains
a binary `φ`-tree of height `hodgesShelahHeight k l`, then either `φ` has the `k`-order property in
`M` (`i < j`), or `M` contains a non-strict `≤`-pattern of length `l` for `φ`. -/
theorem Formula.HasBinaryPhiTree.exists_lt_or_le_pattern {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (ht : φ.HasBinaryPhiTree M (hodgesShelahHeight k l)) :
    φ.HasOrderPropertyAt M k ∨
      ∃ (c : Fin l → α → M) (d : Fin l → β → M),
        ∀ i j : Fin l, φ.Realize (Sum.elim (c i) (d j)) ↔ i ≤ j := by
  rw [Formula.hasBinaryPhiTree_iff, ← Formula.hasLocalTwoRankAtLeast_iff_hasBinaryPhiTreeIn,
    ← BinTree.exists_tree_iff_hasLocalTwoRankAtLeast] at ht
  rcases ht with ⟨t, hfull, _, hord⟩
  rcases BinTree.exists_lt_or_le_pattern rfl hk hl hfull hord with
    ⟨c, d, _, _, hcd⟩ | ⟨c, d, _, _, hcd⟩
  · exact Or.inl ⟨c, d, hcd⟩
  · exact Or.inr ⟨c, d, hcd⟩

/-- Every binary `φ`-tree of height `hodgesShelahHeight k (k + 1)` in `M` (`1 ≤ k`) witnesses the
`k`-order property of `φ` in `M`. -/
theorem Formula.HasBinaryPhiTree.hasOrderPropertyAt {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] {k : ℕ} (hk : 1 ≤ k)
    (ht : φ.HasBinaryPhiTree M (hodgesShelahHeight k (k + 1))) :
    φ.HasOrderPropertyAt M k := by
  rcases ht.exists_lt_or_le_pattern hk (by omega) with hlt | ⟨c, d, hle⟩
  · exact hlt
  · refine ⟨fun i ↦ c i.succ, fun j ↦ d j.castSucc, fun i j ↦ ?_⟩
    rw [hle i.succ j.castSucc]
    change i.val + 1 ≤ j.val ↔ i.val < j.val; omega

/-- **Shelah's Unstable Formula Tree Criterion**: if for every `h : ℕ` there exists a nonempty model
of `T` containing a binary `φ`-tree of height `h`, then `T` gives `φ` the order property. -/
theorem Theory.hasOrderProperty_of_forall_hasBinaryPhiTree {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    (htree : ∀ h : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M)
      (_ : M ⊨ T), φ.HasBinaryPhiTree M h) :
    T.HasOrderProperty φ := by
  rw [Theory.hasOrderProperty_iff_forall_nat]; intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨M, hStr, hNe, hMod, _⟩ := htree 0
    let _ : L.Structure M := hStr
    exact ⟨M, hStr, hNe, hMod, Formula.hasOrderPropertyAt_zero φ M⟩
  · obtain ⟨M, hStr, hNe, hMod, hT⟩ := htree (hodgesShelahHeight k (k + 1))
    let _ : L.Structure M := hStr
    exact ⟨M, hStr, hNe, hMod, hT.hasOrderPropertyAt hk⟩

end BinaryTrees

/-! ### 4. Nontrivial Separation Witnesses -/

section SeparationWitnesses

/-- The canonical partitioned equality formula `x = y` in `L.Formula (Unit ⊕ Unit)`. -/
def eqFormula (L : Language.{u, v}) : L.Formula (Unit ⊕ Unit) :=
  (Term.var (Sum.inl ())).equal (Term.var (Sum.inr ()))

/-- Definitional equality for `eqFormula`. -/
theorem eqFormula_def (L : Language.{u, v}) :
    eqFormula L = (Term.var (Sum.inl ())).equal (Term.var (Sum.inr ())) := rfl

/-- Realization of `eqFormula L` tests equality of the two coordinate values. -/
@[simp, grind =] theorem realize_eqFormula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (v : Unit ⊕ Unit → M) : (eqFormula L).Realize v ↔ v (Sum.inl ()) = v (Sum.inr ()) := by
  simp [eqFormula]

/-- The equality formula `x = y` never has the `3`-order property in any `L`-structure `M`. -/
theorem not_hasOrderPropertyAt_eqFormula_three {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    ¬ (eqFormula L).HasOrderPropertyAt M 3 := by
  rintro ⟨a, b, hab⟩
  have h01 : a 0 () = b 1 () := by simpa using (hab 0 1).mpr (by decide)
  have h02 : a 0 () = b 2 () := by simpa using (hab 0 2).mpr (by decide)
  have h12 : a 1 () = b 2 () := by simpa using (hab 1 2).mpr (by decide)
  have h11 : ¬ (a 1 () = b 1 ()) := by simpa using (hab 1 1).not.mpr (by decide)
  exact h11 (h12.trans (h02.symm.trans h01))

/-- The equality formula `x = y` is stable in every `L`-structure `M`. -/
theorem isStableIn_eqFormula {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    (eqFormula L).IsStableIn M :=
  Formula.isStableIn_of_not_hasOrderPropertyAt (not_hasOrderPropertyAt_eqFormula_three M)

/-- The equality formula `x = y` is a stable formula over every first-order theory `T`. -/
theorem isStableFormula_eqFormula {L : Language.{u, v}} (T : L.Theory) :
    T.IsStableFormula (eqFormula L) := by
  rintro ⟨M, hStr, _, _, hIn⟩; let _ : L.Structure M := hStr; exact isStableIn_eqFormula M hIn

/-- The canonical partitioned order formula `x ≤ y` in `Language.order.Formula (Unit ⊕ Unit)`. -/
def leFormula : Language.order.Formula (Unit ⊕ Unit) :=
  Term.le (Term.var (Sum.inl (Sum.inl ()))) (Term.var (Sum.inl (Sum.inr ())))

/-- Definitional equality for `leFormula`. -/
theorem leFormula_def :
    leFormula = Term.le (Term.var (Sum.inl (Sum.inl ()))) (Term.var (Sum.inl (Sum.inr ()))) := rfl

/-- Realization of `leFormula` in `(ℤ, ≤)` tests `≤` on the two coordinate values. -/
@[simp, grind =] theorem realize_leFormula_int (v : Unit ⊕ Unit → ℤ) :
    @Formula.Realize Language.order ℤ (Language.orderStructure ℤ) (Unit ⊕ Unit) leFormula v ↔
      v (Sum.inl ()) ≤ v (Sum.inr ()) := by
  let _ : Language.order.Structure ℤ := Language.orderStructure ℤ
  exact Iff.rfl

/-- In `(ℤ, ≤)`, the order formula `x ≤ y` has the infinite order property, witnessed by `aᵢ = i`
and `bⱼ = j - 1`. -/
theorem hasOrderPropertyIn_leFormula_int :
    @Formula.HasOrderPropertyIn Language.order Unit Unit leFormula ℤ
      (Language.orderStructure ℤ) := by
  refine ⟨fun i _ ↦ (i : ℤ), fun j _ ↦ (j : ℤ) - 1, fun i j ↦ ?_⟩
  rw [realize_leFormula_int]; simp only [Sum.elim_inl, Sum.elim_inr]; omega

/-- In `(ℤ, ≤)`, the order formula `x ≤ y` is not stable. -/
theorem not_isStableIn_leFormula_int :
    ¬ @Formula.IsStableIn Language.order Unit Unit leFormula ℤ (Language.orderStructure ℤ) :=
  fun h ↦ h hasOrderPropertyIn_leFormula_int

/-- Positive `[Nontrivial]` separation witness: there exists a nontrivial `Language.order`-structure
(`ℤ`) and a partitioned formula (`x = y`) that is stable in it. -/
theorem exists_nontrivial_isStableIn :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.order.Structure M)
      (φ : Language.order.Formula (Unit ⊕ Unit)), φ.IsStableIn M :=
  ⟨ℤ, inferInstance, Language.orderStructure ℤ, eqFormula Language.order,
    @isStableIn_eqFormula Language.order ℤ (Language.orderStructure ℤ)⟩

/-- Negative `[Nontrivial]` separation witness: there exists a nontrivial `Language.order`-structure
(`ℤ`) and a partitioned formula (`x ≤ y`) that is unstable in it. -/
theorem exists_nontrivial_not_isStableIn :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.order.Structure M)
      (φ : Language.order.Formula (Unit ⊕ Unit)), ¬ φ.IsStableIn M :=
  ⟨ℤ, inferInstance, Language.orderStructure ℤ, leFormula, not_isStableIn_leFormula_int⟩

end SeparationWitnesses

end FirstOrder.Language
