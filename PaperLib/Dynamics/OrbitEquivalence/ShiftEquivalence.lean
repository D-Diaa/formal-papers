module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.Dynamics.OrbitEquivalence.BowenFranks

/-!
# Categorical, Module, and Matrix Shift Equivalence

This file develops the theory of shift equivalence of endomorphisms at three levels of
abstraction following Williams (1973), Lind–Marcus (§7.3), Szymczak (1995), and
Franks–Richeson (2000):

1. **Categorical shift equivalence** (`CategoryTheory.ShiftEquiv`): two endomorphisms
   $\alpha : A \to A$ and $\beta : B \to B$ in an arbitrary category $\mathcal{C}$ are shift
   equivalent if there exist morphisms $r : A \to B$, $s : B \to A$, and a positive lag $m > 0$
   such that $\alpha \gg r = r \gg \beta$, $\beta \gg s = s \gg \alpha$, $r \gg s = \alpha^m$,
   and $s \gg r = \beta^m$. We prove that this is an equivalence relation, is coarser than
   isomorphism conjugacy and elementary strong shift equivalence, is preserved by arbitrary
   functors, and is preserved by positive powers.
2. **Module endomorphism shift equivalence** (`Module.End.ShiftEquiv`): shift equivalence of
   semimodule endomorphisms over a semiring $R$, including invariance under linear equivalences,
   elementary strong shift equivalence, scalar restriction, positive powers, and exact
   identification with categorical shift equivalence in `SemimoduleCat R` and `ModuleCat R`.
3. **Matrix shift equivalence and Bowen–Franks invariance** (`Matrix.ShiftEquiv`): shift
   equivalence of finite square matrices over a semiring $R$, its identification with
   `Module.End.ShiftEquiv` on `Matrix.mulVecLin` over commutative semirings, invariance under
   conjugation, elementary strong shift equivalence ($PQ \leftrightarrow QP$), ring homomorphisms,
   and reindexing, eventual trace-of-powers equality, and the explicit Bowen–Franks group
   isomorphism `Matrix.bowenFranksEquivOfShift : BowenFranks A ≃+ BowenFranks B` for shift
   equivalent integer matrices.

All results are proved under standard Lean axioms.

## Main declarations

* `CategoryTheory.ShiftEquiv`: categorical shift equivalence of endomorphisms.
* `CategoryTheory.shiftEquiv_refl`, `CategoryTheory.shiftEquiv_symm`,
  `CategoryTheory.shiftEquiv_trans`: equivalence relation properties.
* `CategoryTheory.ShiftEquiv.of_iso`, `CategoryTheory.ShiftEquiv.map`,
  `CategoryTheory.ShiftEquiv.of_strong`, `CategoryTheory.ShiftEquiv.pow`: structural closure
  and functoriality.
* `Module.End.ShiftEquiv`: shift equivalence of module endomorphisms over a semiring.
* `Module.End.shiftEquiv_iff_semimoduleCat`, `Module.End.shiftEquiv_iff_categoryTheory`:
  exact bridges between `Module.End.ShiftEquiv` and `CategoryTheory.ShiftEquiv`.
* `Matrix.ShiftEquiv`: shift equivalence of square matrices over a semiring.
* `Matrix.shiftEquiv_iff_mulVecLin`: equivalence with `Module.End.ShiftEquiv` on `mulVecLin`.
* `Matrix.bowenFranksEquivOfShift`: explicit additive group isomorphism
  $\mathrm{BF}(A) \simeq+ \mathrm{BF}(B)$ induced by shift-equivalence witnesses.
* `Matrix.ShiftEquiv.bowenFranks_nonempty_equiv`: Bowen–Franks invariance under matrix shift
  equivalence.
-/

public section

/-! ### Categorical shift equivalence -/

namespace CategoryTheory

universe u v u' v'

/-- Categorical shift equivalence (Williams, Szymczak): two endomorphisms `α : A ⟶ A` and
`β : B ⟶ B` in a category `C` are shift equivalent if there exist morphisms `r : A ⟶ B`,
`s : B ⟶ A`, and a positive lag `m > 0` satisfying `α ≫ r = r ≫ β`, `β ≫ s = s ≫ α`,
`r ≫ s = (End.of α ^ m).asHom`, and `s ≫ r = (End.of β ^ m).asHom`. -/
def ShiftEquiv {C : Type u} [Category.{v} C] {A B : C} (α : A ⟶ A) (β : B ⟶ B) : Prop :=
  ∃ (r : A ⟶ B) (s : B ⟶ A) (m : ℕ),
    0 < m ∧ α ≫ r = r ≫ β ∧ β ≫ s = s ≫ α ∧
      r ≫ s = (End.of α ^ m).asHom ∧ s ≫ r = (End.of β ^ m).asHom

/-- Characterization of `CategoryTheory.ShiftEquiv` in terms of intertwining morphisms and a
positive lag `m > 0`. -/
theorem shiftEquiv_iff {C : Type u} [Category.{v} C] {A B : C} (α : A ⟶ A) (β : B ⟶ B) :
    ShiftEquiv α β ↔
      ∃ (r : A ⟶ B) (s : B ⟶ A) (m : ℕ),
        0 < m ∧ α ≫ r = r ≫ β ∧ β ≫ s = s ≫ α ∧
          r ≫ s = (End.of α ^ m).asHom ∧ s ≫ r = (End.of β ^ m).asHom :=
  Iff.rfl

private lemma end_pow_succ_asHom {C : Type u} [Category.{v} C] {A : C} (α : A ⟶ A) (m : ℕ) :
    (End.of α ^ (m + 1)).asHom = α ≫ (End.of α ^ m).asHom := by
  rw [pow_succ, End.mul_asHom]

private lemma end_pow_add_asHom {C : Type u} [Category.{v} C] {A : C} (α : A ⟶ A) (m n : ℕ) :
    (End.of α ^ (m + n)).asHom = (End.of α ^ m).asHom ≫ (End.of α ^ n).asHom := by
  rw [Nat.add_comm, pow_add, End.mul_asHom]

private lemma end_pow_intertwine {C : Type u} [Category.{v} C] {A B : C}
    {α : A ⟶ A} {β : B ⟶ B} {f : A ⟶ B} (hf : α ≫ f = f ≫ β) (k : ℕ) :
    (End.of α ^ k).asHom ≫ f = f ≫ (End.of β ^ k).asHom := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [end_pow_succ_asHom, Category.assoc, ih, ← Category.assoc, hf, Category.assoc,
      ← end_pow_succ_asHom]

private lemma map_end_pow_asHom {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) {A : C} (α : A ⟶ A) (k : ℕ) :
    F.map (End.of α ^ k).asHom = (End.of (F.map α) ^ k).asHom := by
  induction k with
  | zero => simp
  | succ k ih => rw [end_pow_succ_asHom, F.map_comp, ih, ← end_pow_succ_asHom]

/-- Categorical shift equivalence is reflexive (witnessed at lag `1` by `r = α` and `s = 𝟙 A`). -/
@[simp]
theorem shiftEquiv_refl {C : Type u} [Category.{v} C] {A : C} (α : A ⟶ A) :
    ShiftEquiv α α :=
  ⟨α, 𝟙 A, 1, Nat.zero_lt_one, rfl, by simp, by simp, by simp⟩

/-- Categorical shift equivalence is symmetric. -/
theorem shiftEquiv_symm {C : Type u} [Category.{v} C] {A B : C} {α : A ⟶ A} {β : B ⟶ B}
    (h : ShiftEquiv α β) : ShiftEquiv β α := by
  rcases h with ⟨r, s, m, hm, hαr, hβs, hrs, hsr⟩
  exact ⟨s, r, m, hm, hβs, hαr, hsr, hrs⟩

/-- Categorical shift equivalence is transitive, adding lags via composition of intertwining
morphisms. -/
theorem shiftEquiv_trans {C : Type u} [Category.{v} C] {A B D : C}
    {α : A ⟶ A} {β : B ⟶ B} {γ : D ⟶ D}
    (h₁ : ShiftEquiv α β) (h₂ : ShiftEquiv β γ) : ShiftEquiv α γ := by
  rcases h₁ with ⟨r₁, s₁, m₁, hm₁, hαr₁, hβs₁, hrs₁, hsr₁⟩
  rcases h₂ with ⟨r₂, s₂, m₂, hm₂, hβr₂, hγs₂, hrs₂, hsr₂⟩
  refine ⟨r₁ ≫ r₂, s₂ ≫ s₁, m₁ + m₂, Nat.add_pos_left hm₁ m₂, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hαr₁, Category.assoc, hβr₂, ← Category.assoc]
  · rw [← Category.assoc, hγs₂, Category.assoc, hβs₁, ← Category.assoc]
  · calc
      (r₁ ≫ r₂) ≫ (s₂ ≫ s₁) = r₁ ≫ (r₂ ≫ s₂) ≫ s₁ := by simp only [Category.assoc]
      _ = r₁ ≫ (End.of β ^ m₂).asHom ≫ s₁ := by rw [hrs₂]
      _ = r₁ ≫ s₁ ≫ (End.of α ^ m₂).asHom := by rw [end_pow_intertwine hβs₁ m₂]
      _ = (r₁ ≫ s₁) ≫ (End.of α ^ m₂).asHom := by simp only [Category.assoc]
      _ = (End.of α ^ m₁).asHom ≫ (End.of α ^ m₂).asHom := by rw [hrs₁]
      _ = (End.of α ^ (m₁ + m₂)).asHom := (end_pow_add_asHom α m₁ m₂).symm
  · calc
      (s₂ ≫ s₁) ≫ (r₁ ≫ r₂) = s₂ ≫ (s₁ ≫ r₁) ≫ r₂ := by simp only [Category.assoc]
      _ = s₂ ≫ (End.of β ^ m₁).asHom ≫ r₂ := by rw [hsr₁]
      _ = s₂ ≫ r₂ ≫ (End.of γ ^ m₁).asHom := by rw [end_pow_intertwine hβr₂ m₁]
      _ = (s₂ ≫ r₂) ≫ (End.of γ ^ m₁).asHom := by simp only [Category.assoc]
      _ = (End.of γ ^ m₂).asHom ≫ (End.of γ ^ m₁).asHom := by rw [hsr₂]
      _ = (End.of γ ^ (m₂ + m₁)).asHom := (end_pow_add_asHom γ m₂ m₁).symm
      _ = (End.of γ ^ (m₁ + m₂)).asHom := by rw [Nat.add_comm]

/-- Isomorphic (conjugate) endomorphisms are categorically shift equivalent at lag `1`. -/
theorem ShiftEquiv.of_iso {C : Type u} [Category.{v} C] {A B : C}
    {α : A ⟶ A} {β : B ⟶ B} (e : A ≅ B) (h : α ≫ e.hom = e.hom ≫ β) :
    ShiftEquiv α β := by
  have hinv : β ≫ e.inv = e.inv ≫ α := by
    calc
      β ≫ e.inv = e.inv ≫ e.hom ≫ β ≫ e.inv := by simp
      _ = e.inv ≫ (e.hom ≫ β) ≫ e.inv := by simp only [Category.assoc]
      _ = e.inv ≫ (α ≫ e.hom) ≫ e.inv := by rw [← h]
      _ = e.inv ≫ α := by simp
  refine ⟨α ≫ e.hom, e.inv, 1, Nat.zero_lt_one, ?_, hinv, ?_, ?_⟩
  · rw [Category.assoc, h, ← Category.assoc]
  · simp
  · rw [← Category.assoc, ← hinv, Category.assoc]
    simp

/-- Every functor preserves categorical shift equivalence of endomorphisms. -/
theorem ShiftEquiv.map {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) {A B : C} {α : A ⟶ A} {β : B ⟶ B} (h : ShiftEquiv α β) :
    ShiftEquiv (F.map α) (F.map β) := by
  rcases h with ⟨r, s, m, hm, hαr, hβs, hrs, hsr⟩
  refine ⟨F.map r, F.map s, m, hm, ?_, ?_, ?_, ?_⟩
  · rw [← F.map_comp, hαr, F.map_comp]
  · rw [← F.map_comp, hβs, F.map_comp]
  · rw [← F.map_comp, hrs, map_end_pow_asHom]
  · rw [← F.map_comp, hsr, map_end_pow_asHom]

/-- Elementary strong shift equivalence (`α = u ≫ v` and `β = v ≫ u`) implies categorical shift
equivalence at lag `1`. -/
theorem ShiftEquiv.of_strong {C : Type u} [Category.{v} C] {A B : C}
    {α : A ⟶ A} {β : B ⟶ B} {u : A ⟶ B} {v : B ⟶ A}
    (hα : α = u ≫ v) (hβ : β = v ≫ u) : ShiftEquiv α β := by
  subst hα
  subst hβ
  exact ⟨u, v, 1, Nat.zero_lt_one, Category.assoc u v u, Category.assoc v u v, by simp, by simp⟩

/-- Categorical shift equivalence is preserved by taking any positive power `k > 0`. -/
theorem ShiftEquiv.pow {C : Type u} [Category.{v} C] {A B : C} {α : A ⟶ A} {β : B ⟶ B}
    (h : ShiftEquiv α β) {k : ℕ} (hk : 0 < k) :
    ShiftEquiv (End.of α ^ k).asHom (End.of β ^ k).asHom := by
  rcases h with ⟨r, s, m, hm, hαr, hβs, hrs, hsr⟩
  have hkm : m * (k - 1) + m = k * m := by
    calc
      m * (k - 1) + m = m * (k - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = m * k := by rw [Nat.sub_add_cancel hk]
      _ = k * m := Nat.mul_comm m k
  refine ⟨(End.of α ^ (m * (k - 1))).asHom ≫ r, s, m, hm, ?_, end_pow_intertwine hβs k, ?_, ?_⟩
  · calc
      (End.of α ^ k).asHom ≫ (End.of α ^ (m * (k - 1))).asHom ≫ r
          = ((End.of α ^ k).asHom ≫ (End.of α ^ (m * (k - 1))).asHom) ≫ r := by
            simp only [Category.assoc]
      _ = (End.of α ^ (k + m * (k - 1))).asHom ≫ r := by rw [← end_pow_add_asHom]
      _ = (End.of α ^ (m * (k - 1) + k)).asHom ≫ r := by rw [Nat.add_comm]
      _ = (End.of α ^ (m * (k - 1))).asHom ≫ (End.of α ^ k).asHom ≫ r := by
            rw [end_pow_add_asHom, Category.assoc]
      _ = (End.of α ^ (m * (k - 1))).asHom ≫ r ≫ (End.of β ^ k).asHom := by
            rw [end_pow_intertwine hαr k]
      _ = ((End.of α ^ (m * (k - 1))).asHom ≫ r) ≫ (End.of β ^ k).asHom := by
            simp only [Category.assoc]
  · calc
      ((End.of α ^ (m * (k - 1))).asHom ≫ r) ≫ s
          = (End.of α ^ (m * (k - 1))).asHom ≫ (r ≫ s) := Category.assoc _ _ _
      _ = (End.of α ^ (m * (k - 1))).asHom ≫ (End.of α ^ m).asHom := by rw [hrs]
      _ = (End.of α ^ (m * (k - 1) + m)).asHom := (end_pow_add_asHom α _ _).symm
      _ = (End.of α ^ (k * m)).asHom := by rw [hkm]
      _ = (End.of (End.of α ^ k).asHom ^ m).asHom := congrArg End.asHom (pow_mul (End.of α) k m)
  · calc
      s ≫ (End.of α ^ (m * (k - 1))).asHom ≫ r
          = (s ≫ (End.of α ^ (m * (k - 1))).asHom) ≫ r := (Category.assoc _ _ _).symm
      _ = ((End.of β ^ (m * (k - 1))).asHom ≫ s) ≫ r := by
            rw [← end_pow_intertwine hβs (m * (k - 1))]
      _ = (End.of β ^ (m * (k - 1))).asHom ≫ (s ≫ r) := Category.assoc _ _ _
      _ = (End.of β ^ (m * (k - 1))).asHom ≫ (End.of β ^ m).asHom := by rw [hsr]
      _ = (End.of β ^ (m * (k - 1) + m)).asHom := (end_pow_add_asHom β _ _).symm
      _ = (End.of β ^ (k * m)).asHom := by rw [hkm]
      _ = (End.of (End.of β ^ k).asHom ^ m).asHom := congrArg End.asHom (pow_mul (End.of β) k m)

end CategoryTheory

/-! ### Module endomorphism shift equivalence -/

namespace Module.End

section Semiring

variable {R : Type*} [Semiring R]

/-- Shift equivalence of module endomorphisms over a semiring `R`: endomorphisms
`α : Module.End R M` and `β : Module.End R N` are shift equivalent if there exist linear maps
`r : M →ₗ[R] N`, `s : N →ₗ[R] M`, and a positive lag `m > 0` such that `r ∘ₗ α = β ∘ₗ r`,
`s ∘ₗ β = α ∘ₗ s`, `s ∘ₗ r = α ^ m`, and `r ∘ₗ s = β ^ m`. -/
def ShiftEquiv {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (α : Module.End R M) (β : Module.End R N) : Prop :=
  ∃ (r : M →ₗ[R] N) (s : N →ₗ[R] M) (m : ℕ),
    0 < m ∧ r.comp α = β.comp r ∧ s.comp β = α.comp s ∧ s.comp r = α ^ m ∧ r.comp s = β ^ m

/-- Characterization of `Module.End.ShiftEquiv` in terms of intertwining linear maps and a
positive lag `m > 0`. -/
theorem shiftEquiv_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (α : Module.End R M) (β : Module.End R N) :
    ShiftEquiv α β ↔
      ∃ (r : M →ₗ[R] N) (s : N →ₗ[R] M) (m : ℕ),
        0 < m ∧ r.comp α = β.comp r ∧ s.comp β = α.comp s ∧ s.comp r = α ^ m ∧ r.comp s = β ^ m :=
  Iff.rfl

private lemma comp_pow_intertwine {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {α : Module.End R M} {β : Module.End R N} {f : M →ₗ[R] N}
    (hf : f.comp α = β.comp f) (k : ℕ) :
    f.comp (α ^ k) = (β ^ k).comp f := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc]

/-- Module endomorphism shift equivalence is reflexive. -/
@[simp]
theorem shiftEquiv_refl {M : Type*} [AddCommMonoid M] [Module R M] (α : Module.End R M) :
    ShiftEquiv α α :=
  ⟨α, LinearMap.id, 1, Nat.zero_lt_one, rfl, by simp, by simp, by simp⟩

/-- Module endomorphism shift equivalence is symmetric. -/
theorem shiftEquiv_symm {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {α : Module.End R M} {β : Module.End R N}
    (h : ShiftEquiv α β) : ShiftEquiv β α := by
  rcases h with ⟨r, s, m, hm, hαr, hβs, hsr, hrs⟩
  exact ⟨s, r, m, hm, hβs, hαr, hrs, hsr⟩

/-- Module endomorphism shift equivalence is transitive. -/
theorem shiftEquiv_trans {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module R M] [Module R N] [Module R P]
    {α : Module.End R M} {β : Module.End R N} {γ : Module.End R P}
    (h₁ : ShiftEquiv α β) (h₂ : ShiftEquiv β γ) : ShiftEquiv α γ := by
  rcases h₁ with ⟨r₁, s₁, m₁, hm₁, hαr₁, hβs₁, hsr₁, hrs₁⟩
  rcases h₂ with ⟨r₂, s₂, m₂, hm₂, hβr₂, hγs₂, hsr₂, hrs₂⟩
  refine ⟨r₂.comp r₁, s₁.comp s₂, m₁ + m₂, Nat.add_pos_left hm₁ m₂, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.comp_assoc, hαr₁, ← LinearMap.comp_assoc, hβr₂, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hγs₂, ← LinearMap.comp_assoc, hβs₁, LinearMap.comp_assoc]
  · calc
      (s₁.comp s₂).comp (r₂.comp r₁) = s₁.comp ((s₂.comp r₂).comp r₁) := by
        simp only [LinearMap.comp_assoc]
      _ = s₁.comp ((β ^ m₂).comp r₁) := by rw [hsr₂]
      _ = (s₁.comp (β ^ m₂)).comp r₁ := (LinearMap.comp_assoc _ _ _).symm
      _ = ((α ^ m₂).comp s₁).comp r₁ := by rw [comp_pow_intertwine hβs₁ m₂]
      _ = (α ^ m₂).comp (s₁.comp r₁) := LinearMap.comp_assoc _ _ _
      _ = (α ^ m₂).comp (α ^ m₁) := by rw [hsr₁]
      _ = α ^ (m₁ + m₂) := by rw [← Module.End.mul_eq_comp, ← pow_add, Nat.add_comm]
  · calc
      (r₂.comp r₁).comp (s₁.comp s₂) = r₂.comp ((r₁.comp s₁).comp s₂) := by
        simp only [LinearMap.comp_assoc]
      _ = r₂.comp ((β ^ m₁).comp s₂) := by rw [hrs₁]
      _ = (r₂.comp (β ^ m₁)).comp s₂ := (LinearMap.comp_assoc _ _ _).symm
      _ = ((γ ^ m₁).comp r₂).comp s₂ := by rw [comp_pow_intertwine hβr₂ m₁]
      _ = (γ ^ m₁).comp (r₂.comp s₂) := LinearMap.comp_assoc _ _ _
      _ = (γ ^ m₁).comp (γ ^ m₂) := by rw [hrs₂]
      _ = γ ^ (m₁ + m₂) := by rw [← Module.End.mul_eq_comp, ← pow_add]

/-- Conjugate module endomorphisms along a linear equivalence `e : M ≃ₗ[R] N` are shift
equivalent at lag `1`. -/
theorem ShiftEquiv.of_linearEquiv {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {α : Module.End R M} {β : Module.End R N}
    (e : M ≃ₗ[R] N) (h : e.toLinearMap.comp α = β.comp e.toLinearMap) :
    ShiftEquiv α β := by
  have hinv : e.symm.toLinearMap.comp β = α.comp e.symm.toLinearMap := by
    ext y
    have hy := congrArg (fun f : M →ₗ[R] N ↦ e.symm (f (e.symm y))) h
    simpa using hy.symm
  refine ⟨e.toLinearMap.comp α, e.symm.toLinearMap, 1, Nat.zero_lt_one, ?_, hinv, ?_, ?_⟩
  · rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc]
  · ext x
    simp
  · rw [LinearMap.comp_assoc, ← hinv, ← LinearMap.comp_assoc]
    ext y
    simp

/-- Elementary strong shift equivalence of module endomorphisms (`α = s ∘ₗ r` and `β = r ∘ₗ s`)
implies `Module.End.ShiftEquiv α β` at lag `1`. -/
theorem ShiftEquiv.of_comp_comm {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {α : Module.End R M} {β : Module.End R N}
    {r : M →ₗ[R] N} {s : N →ₗ[R] M} (hα : α = s.comp r) (hβ : β = r.comp s) :
    ShiftEquiv α β := by
  subst hα
  subst hβ
  exact ⟨r, s, 1, Nat.zero_lt_one, (LinearMap.comp_assoc r s r).symm,
    (LinearMap.comp_assoc s r s).symm, by simp, by simp⟩

/-- Shift equivalence of module endomorphisms is preserved by taking any positive power `k > 0`. -/
theorem ShiftEquiv.pow {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {α : Module.End R M} {β : Module.End R N}
    (h : ShiftEquiv α β) {k : ℕ} (hk : 0 < k) :
    ShiftEquiv (α ^ k) (β ^ k) := by
  rcases h with ⟨r, s, m, hm, hαr, hβs, hsr, hrs⟩
  have hkm : m * (k - 1) + m = k * m := by
    calc
      m * (k - 1) + m = m * (k - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = m * k := by rw [Nat.sub_add_cancel hk]
      _ = k * m := Nat.mul_comm m k
  refine ⟨r.comp (α ^ (m * (k - 1))), s, m, hm, ?_, comp_pow_intertwine hβs k, ?_, ?_⟩
  · calc
      (r.comp (α ^ (m * (k - 1)))).comp (α ^ k)
          = r.comp ((α ^ (m * (k - 1))).comp (α ^ k)) := LinearMap.comp_assoc _ _ _
      _ = r.comp (α ^ (m * (k - 1) + k)) := by rw [← Module.End.mul_eq_comp, ← pow_add]
      _ = r.comp (α ^ (k + m * (k - 1))) := by rw [Nat.add_comm]
      _ = (r.comp (α ^ k)).comp (α ^ (m * (k - 1))) := by
            rw [pow_add, Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
      _ = ((β ^ k).comp r).comp (α ^ (m * (k - 1))) := by rw [comp_pow_intertwine hαr k]
      _ = (β ^ k).comp (r.comp (α ^ (m * (k - 1)))) := LinearMap.comp_assoc _ _ _
  · calc
      s.comp (r.comp (α ^ (m * (k - 1))))
          = (s.comp r).comp (α ^ (m * (k - 1))) := (LinearMap.comp_assoc _ _ _).symm
      _ = (α ^ m).comp (α ^ (m * (k - 1))) := by rw [hsr]
      _ = α ^ (m + m * (k - 1)) := by rw [← Module.End.mul_eq_comp, ← pow_add]
      _ = α ^ (k * m) := by rw [Nat.add_comm, hkm]
      _ = (α ^ k) ^ m := pow_mul α k m
  · calc
      (r.comp (α ^ (m * (k - 1)))).comp s
          = r.comp ((α ^ (m * (k - 1))).comp s) := LinearMap.comp_assoc _ _ _
      _ = r.comp (s.comp (β ^ (m * (k - 1)))) := by rw [comp_pow_intertwine hβs (m * (k - 1))]
      _ = (r.comp s).comp (β ^ (m * (k - 1))) := (LinearMap.comp_assoc _ _ _).symm
      _ = (β ^ m).comp (β ^ (m * (k - 1))) := by rw [hrs]
      _ = β ^ (m + m * (k - 1)) := by rw [← Module.End.mul_eq_comp, ← pow_add]
      _ = β ^ (k * m) := by rw [Nat.add_comm, hkm]
      _ = (β ^ k) ^ m := pow_mul β k m

end Semiring

section RestrictScalars

private lemma restrictScalars_pow {R S : Type*} [Semiring R] [Semiring S] {M : Type*}
    [AddCommMonoid M] [Module R M] [Module S M] [LinearMap.CompatibleSMul M M R S]
    (α : Module.End S M) (m : ℕ) :
    (α ^ m).restrictScalars R = (α.restrictScalars R) ^ m := by
  induction m with
  | zero =>
    ext x
    simp [Module.End.one_eq_id]
  | succ m ih =>
    ext x
    simp [pow_succ, Module.End.mul_eq_comp, ← ih]

/-- Shift equivalence of `S`-linear endomorphisms descends to `R`-linear endomorphisms under
scalar restriction. -/
theorem ShiftEquiv.restrictScalars (R : Type*) [Semiring R] {S : Type*} [Semiring S]
    {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module S M] [Module R N] [Module S N]
    [LinearMap.CompatibleSMul M M R S] [LinearMap.CompatibleSMul N N R S]
    [LinearMap.CompatibleSMul M N R S] [LinearMap.CompatibleSMul N M R S]
    {α : Module.End S M} {β : Module.End S N} (h : ShiftEquiv α β) :
    ShiftEquiv (α.restrictScalars R) (β.restrictScalars R) := by
  rcases h with ⟨r, s, m, hm, hαr, hβs, hsr, hrs⟩
  refine ⟨r.restrictScalars R, s.restrictScalars R, m, hm, ?_, ?_, ?_, ?_⟩
  · ext x
    exact congrArg (fun f : M →ₗ[S] N ↦ f x) hαr
  · ext y
    exact congrArg (fun f : N →ₗ[S] M ↦ f y) hβs
  · rw [← restrictScalars_pow]
    ext x
    exact congrArg (fun f : M →ₗ[S] M ↦ f x) hsr
  · rw [← restrictScalars_pow]
    ext y
    exact congrArg (fun f : N →ₗ[S] N ↦ f y) hrs

end RestrictScalars

section CategoricalBridge

universe u v

private lemma semimoduleCat_end_pow_hom {R : Type u} [Semiring R] {M : Type v}
    [AddCommMonoid M] [Module R M] (α : Module.End R M) (m : ℕ) :
    ((CategoryTheory.End.of (SemimoduleCat.ofHom α) ^ m).asHom).hom = α ^ m := by
  induction m with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    rw [pow_succ, CategoryTheory.End.mul_asHom, SemimoduleCat.hom_comp, ih,
      SemimoduleCat.hom_ofHom, pow_succ, Module.End.mul_eq_comp]

/-- Exact equivalence between `Module.End.ShiftEquiv` over a semiring `R` and categorical shift
equivalence in `SemimoduleCat R`. -/
theorem shiftEquiv_iff_semimoduleCat {R : Type u} [Semiring R] {M N : Type v}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (α : Module.End R M) (β : Module.End R N) :
    ShiftEquiv α β ↔
      CategoryTheory.ShiftEquiv (SemimoduleCat.ofHom α) (SemimoduleCat.ofHom β) := by
  constructor
  · rintro ⟨r, s, m, hm, hαr, hβs, hsr, hrs⟩
    refine ⟨SemimoduleCat.ofHom r, SemimoduleCat.ofHom s, m, hm, ?_, ?_, ?_, ?_⟩
    · exact SemimoduleCat.hom_ext hαr
    · exact SemimoduleCat.hom_ext hβs
    · apply SemimoduleCat.hom_ext
      rw [SemimoduleCat.hom_comp, SemimoduleCat.hom_ofHom, SemimoduleCat.hom_ofHom,
        semimoduleCat_end_pow_hom, hsr]
    · apply SemimoduleCat.hom_ext
      rw [SemimoduleCat.hom_comp, SemimoduleCat.hom_ofHom, SemimoduleCat.hom_ofHom,
        semimoduleCat_end_pow_hom, hrs]
  · rintro ⟨r, s, m, hm, hαr, hβs, hrs, hsr⟩
    refine ⟨r.hom, s.hom, m, hm, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg SemimoduleCat.Hom.hom hαr
    · simpa using congrArg SemimoduleCat.Hom.hom hβs
    · simpa [semimoduleCat_end_pow_hom] using congrArg SemimoduleCat.Hom.hom hrs
    · simpa [semimoduleCat_end_pow_hom] using congrArg SemimoduleCat.Hom.hom hsr

private lemma moduleCat_end_pow_hom {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] (α : Module.End R M) (m : ℕ) :
    ((CategoryTheory.End.of (ModuleCat.ofHom α) ^ m).asHom).hom = α ^ m := by
  induction m with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    rw [pow_succ, CategoryTheory.End.mul_asHom, ModuleCat.hom_comp, ih,
      ModuleCat.hom_ofHom, pow_succ, Module.End.mul_eq_comp]

/-- Exact equivalence between `Module.End.ShiftEquiv` over a ring `R` and categorical shift
equivalence in `ModuleCat R`. -/
theorem shiftEquiv_iff_categoryTheory {R : Type u} [Ring R] {M N : Type v}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (α : Module.End R M) (β : Module.End R N) :
    ShiftEquiv α β ↔
      CategoryTheory.ShiftEquiv (ModuleCat.ofHom α) (ModuleCat.ofHom β) := by
  constructor
  · rintro ⟨r, s, m, hm, hαr, hβs, hsr, hrs⟩
    refine ⟨ModuleCat.ofHom r, ModuleCat.ofHom s, m, hm, ?_, ?_, ?_, ?_⟩
    · exact ModuleCat.hom_ext hαr
    · exact ModuleCat.hom_ext hβs
    · apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        moduleCat_end_pow_hom, hsr]
    · apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        moduleCat_end_pow_hom, hrs]
  · rintro ⟨r, s, m, hm, hαr, hβs, hrs, hsr⟩
    refine ⟨r.hom, s.hom, m, hm, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg ModuleCat.Hom.hom hαr
    · simpa using congrArg ModuleCat.Hom.hom hβs
    · simpa [moduleCat_end_pow_hom] using congrArg ModuleCat.Hom.hom hrs
    · simpa [moduleCat_end_pow_hom] using congrArg ModuleCat.Hom.hom hsr

end CategoricalBridge

end Module.End

/-! ### Matrix shift equivalence and Bowen–Franks invariance -/

namespace Matrix

section Semiring

variable {R : Type*} [Semiring R]

/-- Matrix shift equivalence (Williams 1973, Lind–Marcus): square matrices `A : Matrix I I R`
and `B : Matrix J J R` over a semiring `R` are shift equivalent if there exist rectangular
matrices `P : Matrix J I R`, `Q : Matrix I J R`, and a positive lag `m > 0` such that
`P * A = B * P`, `Q * B = A * Q`, `Q * P = A ^ m`, and `P * Q = B ^ m`. -/
def ShiftEquiv {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I R) (B : Matrix J J R) : Prop :=
  ∃ (P : Matrix J I R) (Q : Matrix I J R) (m : ℕ),
    0 < m ∧ P * A = B * P ∧ Q * B = A * Q ∧ Q * P = A ^ m ∧ P * Q = B ^ m

/-- Characterization of `Matrix.ShiftEquiv` in terms of intertwining rectangular matrices and a
positive lag `m > 0`. -/
theorem shiftEquiv_iff {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I R) (B : Matrix J J R) :
    ShiftEquiv A B ↔
      ∃ (P : Matrix J I R) (Q : Matrix I J R) (m : ℕ),
        0 < m ∧ P * A = B * P ∧ Q * B = A * Q ∧ Q * P = A ^ m ∧ P * Q = B ^ m :=
  Iff.rfl

private lemma mul_pow_intertwine {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I I R} {B : Matrix J J R} {P : Matrix J I R}
    (hPA : P * A = B * P) (k : ℕ) :
    P * A ^ k = B ^ k * P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hPA, ← Matrix.mul_assoc]

/-- Matrix shift equivalence is reflexive. -/
@[simp]
theorem shiftEquiv_refl {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I R) :
    ShiftEquiv A A :=
  ⟨A, 1, 1, Nat.zero_lt_one, rfl, by simp, by simp, by simp⟩

/-- Matrix shift equivalence is symmetric. -/
theorem shiftEquiv_symm {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I I R} {B : Matrix J J R} (h : ShiftEquiv A B) : ShiftEquiv B A := by
  rcases h with ⟨P, Q, m, hm, hPA, hQB, hQP, hPQ⟩
  exact ⟨Q, P, m, hm, hQB, hPA, hPQ, hQP⟩

/-- Matrix shift equivalence is transitive. -/
theorem shiftEquiv_trans {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]
    {A : Matrix I I R} {B : Matrix J J R} {C : Matrix K K R}
    (h₁ : ShiftEquiv A B) (h₂ : ShiftEquiv B C) : ShiftEquiv A C := by
  rcases h₁ with ⟨P₁, Q₁, m₁, hm₁, hPA₁, hQB₁, hQP₁, hPQ₁⟩
  rcases h₂ with ⟨P₂, Q₂, m₂, hm₂, hPB₂, hQC₂, hQP₂, hPQ₂⟩
  refine ⟨P₂ * P₁, Q₁ * Q₂, m₁ + m₂, Nat.add_pos_left hm₁ m₂, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hPA₁, ← Matrix.mul_assoc, hPB₂, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hQC₂, ← Matrix.mul_assoc, hQB₁, Matrix.mul_assoc]
  · calc
      (Q₁ * Q₂) * (P₂ * P₁) = Q₁ * (Q₂ * P₂) * P₁ := by simp only [Matrix.mul_assoc]
      _ = Q₁ * B ^ m₂ * P₁ := by rw [hQP₂]
      _ = A ^ m₂ * Q₁ * P₁ := by rw [mul_pow_intertwine hQB₁ m₂]
      _ = A ^ m₂ * (Q₁ * P₁) := Matrix.mul_assoc _ _ _
      _ = A ^ m₂ * A ^ m₁ := by rw [hQP₁]
      _ = A ^ (m₁ + m₂) := by rw [← pow_add, Nat.add_comm]
  · calc
      (P₂ * P₁) * (Q₁ * Q₂) = P₂ * (P₁ * Q₁) * Q₂ := by simp only [Matrix.mul_assoc]
      _ = P₂ * B ^ m₁ * Q₂ := by rw [hPQ₁]
      _ = C ^ m₁ * P₂ * Q₂ := by rw [mul_pow_intertwine hPB₂ m₁]
      _ = C ^ m₁ * (P₂ * Q₂) := Matrix.mul_assoc _ _ _
      _ = C ^ m₁ * C ^ m₂ := by rw [hPQ₂]
      _ = C ^ (m₁ + m₂) := (pow_add C m₁ m₂).symm

/-- Matrix conjugacy by an invertible matrix `U : (Matrix I I R)ˣ` implies matrix shift
equivalence at lag `1`. -/
theorem ShiftEquiv.of_conj {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I R} (U : (Matrix I I R)ˣ)
    (h : B = U.val * A * U.inv) :
    ShiftEquiv A B := by
  subst h
  refine ⟨U.val * A, U.inv, 1, Nat.zero_lt_one, ?_, ?_, ?_, ?_⟩
  · calc
      (U.val * A) * A = U.val * A * (U.inv * U.val) * A := by rw [U.inv_val, Matrix.mul_one]
      _ = (U.val * A * U.inv) * (U.val * A) := by simp only [Matrix.mul_assoc]
  · calc
      U.inv * (U.val * A * U.inv) = (U.inv * U.val) * A * U.inv := by simp only [Matrix.mul_assoc]
      _ = A * U.inv := by rw [U.inv_val, Matrix.one_mul]
  · calc
      U.inv * (U.val * A) = (U.inv * U.val) * A := (Matrix.mul_assoc _ _ _).symm
      _ = A ^ 1 := by rw [U.inv_val, Matrix.one_mul, pow_one]
  · rw [pow_one]

/-- Elementary strong shift equivalence (`P * Q` and `Q * P`) implies matrix shift equivalence
at lag `1`. -/
theorem ShiftEquiv.of_mul_comm {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (P : Matrix I J R) (Q : Matrix J I R) :
    ShiftEquiv (P * Q) (Q * P) :=
  ⟨Q, P, 1, Nat.zero_lt_one, (Matrix.mul_assoc Q P Q).symm, (Matrix.mul_assoc P Q P).symm,
    by simp, by simp⟩

private lemma map_pow_ringHom {S : Type*} [Semiring S] {K : Type*} [Fintype K] [DecidableEq K]
    (f : R →+* S) (M : Matrix K K R) (m : ℕ) :
    (M ^ m).map f = (M.map f) ^ m := by
  induction m with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.map_mul, ih]

/-- Any ring homomorphism `f : R →+* S` preserves matrix shift equivalence entrywise. -/
theorem ShiftEquiv.map {S : Type*} [Semiring S] {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (f : R →+* S) {A : Matrix I I R} {B : Matrix J J R}
    (h : ShiftEquiv A B) : ShiftEquiv (A.map f) (B.map f) := by
  rcases h with ⟨P, Q, m, hm, hPA, hQB, hQP, hPQ⟩
  refine ⟨P.map f, Q.map f, m, hm, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, hPA, Matrix.map_mul]
  · rw [← Matrix.map_mul, hQB, Matrix.map_mul]
  · rw [← Matrix.map_mul, hQP, map_pow_ringHom]
  · rw [← Matrix.map_mul, hPQ, map_pow_ringHom]

private lemma reindex_mul_reindex {I J K I' J' K' : Type*} [Fintype J] [Fintype J']
    (eI : I ≃ I') (eJ : J ≃ J') (eK : K ≃ K') (M : Matrix I J R) (N : Matrix J K R) :
    M.reindex eI eJ * N.reindex eJ eK = (M * N).reindex eI eK := by
  simp only [reindex_apply, submatrix_mul_equiv]

private lemma reindex_pow {I I' : Type*} [Fintype I] [DecidableEq I]
    [Fintype I'] [DecidableEq I'] (e : I ≃ I') (A : Matrix I I R) (m : ℕ) :
    (A ^ m).reindex e e = (A.reindex e e) ^ m := by
  induction m with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, pow_succ, ← reindex_mul_reindex e e e, ih]

/-- Reindexing rows and columns simultaneously preserves matrix shift equivalence. -/
theorem ShiftEquiv.reindex {I J I' J' : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']
    {A : Matrix I I R} {B : Matrix J J R} (eI : I ≃ I') (eJ : J ≃ J')
    (h : ShiftEquiv A B) :
    ShiftEquiv (A.reindex eI eI) (B.reindex eJ eJ) := by
  rcases h with ⟨P, Q, m, hm, hPA, hQB, hQP, hPQ⟩
  refine ⟨P.reindex eJ eI, Q.reindex eI eJ, m, hm, ?_, ?_, ?_, ?_⟩
  · rw [reindex_mul_reindex, hPA, ← reindex_mul_reindex eJ eJ eI]
  · rw [reindex_mul_reindex, hQB, ← reindex_mul_reindex eI eI eJ]
  · rw [reindex_mul_reindex, hQP, reindex_pow]
  · rw [reindex_mul_reindex, hPQ, reindex_pow]

/-- Matrix shift equivalence is preserved by taking any positive power `k > 0`. -/
theorem ShiftEquiv.pow {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I I R} {B : Matrix J J R} (h : ShiftEquiv A B) {k : ℕ} (hk : 0 < k) :
    ShiftEquiv (A ^ k) (B ^ k) := by
  rcases h with ⟨P, Q, m, hm, hPA, hQB, hQP, hPQ⟩
  have hkm : m * (k - 1) + m = k * m := by
    calc
      m * (k - 1) + m = m * (k - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = m * k := by rw [Nat.sub_add_cancel hk]
      _ = k * m := Nat.mul_comm m k
  refine ⟨P * A ^ (m * (k - 1)), Q, m, hm, ?_, mul_pow_intertwine hQB k, ?_, ?_⟩
  · calc
      (P * A ^ (m * (k - 1))) * A ^ k = P * (A ^ (m * (k - 1)) * A ^ k) := Matrix.mul_assoc _ _ _
      _ = P * A ^ (m * (k - 1) + k) := by rw [← pow_add]
      _ = P * A ^ (k + m * (k - 1)) := by rw [Nat.add_comm]
      _ = (P * A ^ k) * A ^ (m * (k - 1)) := by rw [pow_add, ← Matrix.mul_assoc]
      _ = (B ^ k * P) * A ^ (m * (k - 1)) := by rw [mul_pow_intertwine hPA k]
      _ = B ^ k * (P * A ^ (m * (k - 1))) := Matrix.mul_assoc _ _ _
  · calc
      Q * (P * A ^ (m * (k - 1))) = (Q * P) * A ^ (m * (k - 1)) := (Matrix.mul_assoc _ _ _).symm
      _ = A ^ m * A ^ (m * (k - 1)) := by rw [hQP]
      _ = A ^ (m + m * (k - 1)) := (pow_add A _ _).symm
      _ = A ^ (k * m) := by rw [Nat.add_comm, hkm]
      _ = (A ^ k) ^ m := pow_mul A k m
  · calc
      (P * A ^ (m * (k - 1))) * Q = P * (A ^ (m * (k - 1)) * Q) := Matrix.mul_assoc _ _ _
      _ = P * (Q * B ^ (m * (k - 1))) := by rw [mul_pow_intertwine hQB (m * (k - 1))]
      _ = (P * Q) * B ^ (m * (k - 1)) := (Matrix.mul_assoc _ _ _).symm
      _ = B ^ m * B ^ (m * (k - 1)) := by rw [hPQ]
      _ = B ^ (m + m * (k - 1)) := (pow_add B _ _).symm
      _ = B ^ (k * m) := by rw [Nat.add_comm, hkm]
      _ = (B ^ k) ^ m := pow_mul B k m

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring, two square matrices are shift equivalent if and only if their
associated left-multiplication linear endomorphisms `Matrix.mulVecLin` are shift equivalent. -/
theorem shiftEquiv_iff_mulVecLin {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I R) (B : Matrix J J R) :
    ShiftEquiv A B ↔ Module.End.ShiftEquiv A.mulVecLin B.mulVecLin := by
  constructor
  · rintro ⟨P, Q, m, hm, hPA, hQB, hQP, hPQ⟩
    refine ⟨P.mulVecLin, Q.mulVecLin, m, hm, ?_, ?_, ?_, ?_⟩
    · rw [← Matrix.mulVecLin_mul, hPA, Matrix.mulVecLin_mul]
    · rw [← Matrix.mulVecLin_mul, hQB, Matrix.mulVecLin_mul]
    · rw [← Matrix.mulVecLin_mul, hQP, ← Matrix.toLin'_apply', Matrix.toLin'_pow,
        Matrix.toLin'_apply']
    · rw [← Matrix.mulVecLin_mul, hPQ, ← Matrix.toLin'_apply', Matrix.toLin'_pow,
        Matrix.toLin'_apply']
  · rintro ⟨r, s, m, hm, hαr, hβs, hsr, hrs⟩
    refine ⟨LinearMap.toMatrix' r, LinearMap.toMatrix' s, m, hm, ?_, ?_, ?_, ?_⟩
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      simpa only [Matrix.toLin'_apply'] using hαr
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      simpa only [Matrix.toLin'_apply'] using hβs
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_pow,
        Matrix.toLin'_apply']
      exact hsr
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_pow,
        Matrix.toLin'_apply']
      exact hrs

/-- Shift equivalent square matrices over a commutative semiring have identical traces for all
sufficiently large powers `k ≥ m` (from the lag `m > 0` onwards). -/
theorem ShiftEquiv.exists_trace_pow_eq {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I I R} {B : Matrix J J R} (h : ShiftEquiv A B) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, m ≤ k → (A ^ k).trace = (B ^ k).trace := by
  rcases h with ⟨P, Q, m, hm, hPA, _, hQP, hPQ⟩
  refine ⟨m, hm, fun k hk ↦ ?_⟩
  have hkm : m + (k - m) = k := Nat.add_sub_of_le hk
  calc
    (A ^ k).trace = (A ^ (m + (k - m))).trace := by rw [hkm]
    _ = (A ^ m * A ^ (k - m)).trace := by rw [pow_add]
    _ = (Q * P * A ^ (k - m)).trace := by rw [hQP]
    _ = (Q * (P * A ^ (k - m))).trace := by rw [Matrix.mul_assoc]
    _ = ((P * A ^ (k - m)) * Q).trace := Matrix.trace_mul_comm Q (P * A ^ (k - m))
    _ = (B ^ (k - m) * P * Q).trace := by rw [mul_pow_intertwine hPA (k - m)]
    _ = (B ^ (k - m) * (P * Q)).trace := by rw [Matrix.mul_assoc]
    _ = (B ^ (k - m) * B ^ m).trace := by rw [hPQ]
    _ = (B ^ ((k - m) + m)).trace := by rw [← pow_add]
    _ = (B ^ k).trace := by rw [Nat.add_comm, hkm]

end CommSemiring

section BowenFranksInvariance

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private lemma one_sub_mul_geom_sum (A : Matrix I I ℤ) (m : ℕ) :
    (1 - A) * (∑ k ∈ Finset.range m, A ^ k) = 1 - A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private lemma bowenFranksMk_pow_mulVec (A : Matrix I I ℤ) (m : ℕ) (v : I → ℤ) :
    bowenFranksMk A ((A ^ m).mulVec v) = bowenFranksMk A v := by
  rw [bowenFranksMk_eq_iff]
  refine ⟨-((∑ k ∈ Finset.range m, A ^ k).mulVec v), ?_⟩
  rw [mulVec_neg, mulVec_mulVec, one_sub_mul_geom_sum, sub_mulVec, one_mulVec, neg_sub]

private def bowenFranksShiftMap {A : Matrix I I ℤ} {B : Matrix J J ℤ}
    (P : Matrix J I ℤ) (hPA : P * A = B * P) : BowenFranks A → BowenFranks B :=
  Quotient.lift (fun v ↦ bowenFranksMk B (P.mulVec v)) (by
    intro v₁ v₂ h
    have hq : bowenFranksMk A v₁ = bowenFranksMk A v₂ :=
      (bowenFranksMk_def A v₁).trans ((Quotient.sound h).trans (bowenFranksMk_def A v₂).symm)
    obtain ⟨u, hu⟩ := bowenFranksMk_eq_iff.mp hq
    rw [bowenFranksMk_eq_iff]
    refine ⟨P.mulVec u, ?_⟩
    rw [← mulVec_sub, ← hu, mulVec_mulVec, mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hPA])

private lemma bowenFranksShiftMap_mk {A : Matrix I I ℤ} {B : Matrix J J ℤ}
    (P : Matrix J I ℤ) (hPA : P * A = B * P) (v : I → ℤ) :
    bowenFranksShiftMap P hPA (bowenFranksMk A v) = bowenFranksMk B (P.mulVec v) := by
  rw [bowenFranksMk_def]
  rfl

/-- Explicit additive group isomorphism `BowenFranks A ≃+ BowenFranks B` induced by integer
shift-equivalence witnesses `P * A = B * P`, `Q * B = A * Q`, `Q * P = A ^ m`, `P * Q = B ^ m`,
mapping `[v]` to `[P *ᵥ v]` with inverse `[w] ↦ [Q *ᵥ w]`. -/
def bowenFranksEquivOfShift {A : Matrix I I ℤ} {B : Matrix J J ℤ}
    (P : Matrix J I ℤ) (Q : Matrix I J ℤ) (m : ℕ)
    (hPA : P * A = B * P) (hQB : Q * B = A * Q) (hQP : Q * P = A ^ m) (hPQ : P * Q = B ^ m) :
    BowenFranks A ≃+ BowenFranks B where
  toFun := bowenFranksShiftMap P hPA
  invFun := bowenFranksShiftMap Q hQB
  left_inv z := by
    obtain ⟨v, rfl⟩ := bowenFranksMk_surjective A z
    rw [bowenFranksShiftMap_mk, bowenFranksShiftMap_mk, mulVec_mulVec, hQP,
      bowenFranksMk_pow_mulVec]
  right_inv z := by
    obtain ⟨w, rfl⟩ := bowenFranksMk_surjective B z
    rw [bowenFranksShiftMap_mk, bowenFranksShiftMap_mk, mulVec_mulVec, hPQ,
      bowenFranksMk_pow_mulVec]
  map_add' z₁ z₂ := by
    obtain ⟨v₁, rfl⟩ := bowenFranksMk_surjective A z₁
    obtain ⟨v₂, rfl⟩ := bowenFranksMk_surjective A z₂
    rw [← map_add, bowenFranksShiftMap_mk, bowenFranksShiftMap_mk, bowenFranksShiftMap_mk,
      mulVec_add, map_add]

/-- Evaluation of `Matrix.bowenFranksEquivOfShift` on quotient classes via left multiplication
by `P`. -/
@[simp, grind =]
theorem bowenFranksEquivOfShift_apply {A : Matrix I I ℤ} {B : Matrix J J ℤ}
    (P : Matrix J I ℤ) (Q : Matrix I J ℤ) (m : ℕ)
    (hPA : P * A = B * P) (hQB : Q * B = A * Q) (hQP : Q * P = A ^ m) (hPQ : P * Q = B ^ m)
    (v : I → ℤ) :
    bowenFranksEquivOfShift P Q m hPA hQB hQP hPQ (bowenFranksMk A v) =
      bowenFranksMk B (P.mulVec v) :=
  bowenFranksShiftMap_mk P hPA v

/-- Evaluation of `(Matrix.bowenFranksEquivOfShift ...).symm` on quotient classes via left
multiplication by `Q`. -/
@[simp, grind =]
theorem bowenFranksEquivOfShift_symm_apply {A : Matrix I I ℤ} {B : Matrix J J ℤ}
    (P : Matrix J I ℤ) (Q : Matrix I J ℤ) (m : ℕ)
    (hPA : P * A = B * P) (hQB : Q * B = A * Q) (hQP : Q * P = A ^ m) (hPQ : P * Q = B ^ m)
    (w : J → ℤ) :
    (bowenFranksEquivOfShift P Q m hPA hQB hQP hPQ).symm (bowenFranksMk B w) =
      bowenFranksMk A (Q.mulVec w) :=
  bowenFranksShiftMap_mk Q hQB w

/-- Bowen–Franks invariance under shift equivalence: shift equivalent square integer matrices
have isomorphic Bowen–Franks groups. -/
theorem ShiftEquiv.bowenFranks_nonempty_equiv {A : Matrix I I ℤ} {B : Matrix J J ℤ}
    (h : ShiftEquiv A B) : Nonempty (BowenFranks A ≃+ BowenFranks B) := by
  rcases h with ⟨P, Q, m, _, hPA, hQB, hQP, hPQ⟩
  exact ⟨bowenFranksEquivOfShift P Q m hPA hQB hQP hPQ⟩

end BowenFranksInvariance

section Witnesses

/-- Non-vacuity and sharpness witness on `Fin 2`: the matrices
`A = [[2, 1], [2, 1]]` and `B = [[3, 0], [0, 0]]` are shift equivalent over `ℤ` (at lag `1`),
have nontrivial isomorphic Bowen–Franks groups (`≃+ ℤ/2ℤ`), yet are not conjugate in
`GL₂(ℤ)` (every entry of any integral conjugate of `B` is divisible by `3`). -/
theorem shiftEquiv_fin_two_nonconj_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ j ↦ if j = 0 then 2 else 1
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 else 0
    ShiftEquiv A B ∧
      Nonempty (BowenFranks A ≃+ BowenFranks B) ∧
      Nontrivial (BowenFranks B) ∧
      ∀ U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ, U.val * A * U.inv ≠ B := by
  intro A B
  let P : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else 0
  let Q : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hQP : Q * P = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, P, Q, Matrix.mul_apply]
  have hPQ : P * Q = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, P, Q, Matrix.mul_apply]
  have hSE : ShiftEquiv A B := by
    rw [← hQP, ← hPQ]
    exact ShiftEquiv.of_mul_comm Q P
  have hBF : Nonempty (BowenFranks A ≃+ BowenFranks B) := hSE.bowenFranks_nonempty_equiv
  have hNontriv : Nontrivial (BowenFranks B) := by
    refine ⟨⟨bowenFranksMk B (fun i ↦ if i = 0 then 1 else 0), 0, ?_⟩⟩
    intro h0
    obtain ⟨u, hu⟩ := bowenFranksMk_eq_zero_iff.mp h0
    have h00 := congrFun hu 0
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h00
    omega
  have hNonConj : ∀ U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ, U.val * A * U.inv ≠ B := by
    intro U hU
    have hAeq : A = U.inv * B * U.val := by
      calc
        A = (U.inv * U.val) * A * (U.inv * U.val) := by
          rw [U.inv_val, Matrix.one_mul, Matrix.mul_one]
        _ = U.inv * (U.val * A * U.inv) * U.val := by simp only [Matrix.mul_assoc]
        _ = U.inv * B * U.val := by rw [hU]
    have h01 : 1 = U.inv 0 0 * 3 * U.val 0 1 := by
      simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAeq 0) 1
    have hdvd : (3 : ℤ) ∣ 1 := ⟨U.inv 0 0 * U.val 0 1, h01.trans (by ring)⟩
    exact absurd hdvd (by decide)
  exact ⟨hSE, hBF, hNontriv, hNonConj⟩

/-- Separation witness on `Fin 2`: `2 • 1` and `3 • 1` are not shift equivalent over `ℤ`,
distinguished by `Matrix.ShiftEquiv.bowenFranks_nonempty_equiv` because
`BowenFranks (2 • 1)` is trivial whereas `BowenFranks (3 • 1)` is nontrivial. -/
theorem not_shiftEquiv_two_smul_three_smul_fin_two :
    ¬ ShiftEquiv ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))
        ((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
  intro hSE
  obtain ⟨e⟩ := hSE.bowenFranks_nonempty_equiv
  let e₀ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
  have htriv : ∀ z : BowenFranks ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)), z = 0 := by
    intro z
    obtain ⟨v, rfl⟩ := bowenFranksMk_surjective _ z
    rw [bowenFranksMk_eq_zero_iff]
    refine ⟨-v, ?_⟩
    ext i
    simp [Matrix.sub_mulVec]
    ring
  have hzero : bowenFranksMk ((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) e₀ = 0 := by
    have hpre : e.symm (bowenFranksMk ((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) e₀) = 0 :=
      htriv _
    simpa [hpre] using (e.apply_symm_apply
      (bowenFranksMk ((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) e₀)).symm
  obtain ⟨u, hu⟩ := bowenFranksMk_eq_zero_iff.mp hzero
  have h0 := congrFun hu 0
  simp [e₀, Matrix.sub_mulVec] at h0
  omega

end Witnesses

end Matrix
