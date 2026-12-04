module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Poset Nerves and Star-Decomposition Gluing

Defines the combinatorial posets `SSet.QPoset`, `SSet.PPoset`, `SSet.Q'Poset`, `SSet.P'Poset`,
`SSet.QPlain`, and `SSet.QPlain'`, the subcomplexes `SSet.WSubcomplex` and
`SSet.KPlainSubcomplex`, and their star-decomposition and boundary gluing lemmas
(`SSet.nerveQ_glue`, `SSet.WSubcomplex.glue`, `SSet.nerveQPlain_glue`,
`SSet.KPlainSubcomplex.glue`).
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

/-! ### 1. Poset definitions and order homomorphisms -/

section PosetDefs

/-- The underlying `Type 0` poset `Q_n` formed from `P_n = {(i, j) | j ≤ i}` (ordered
contravariantly in `i`, covariantly in `j`) together with a copy of `Fin (n + 1)` above it via
`inl i j ≤ inr k ↔ j ≤ k`. -/
inductive QPoset0 (n : ℕ) : Type
  /-- Element `(i, j)` with `j ≤ i` in the lower poset `P_n`. -/
  | inl (i j : Fin (n + 1)) (h : j ≤ i)
  /-- Element `k` in the upper chain `Fin (n + 1)`. -/
  | inr (k : Fin (n + 1))
  deriving DecidableEq

/-- Partial order relation on `QPoset0 n`. -/
@[expose] def QPoset0.le {n : ℕ} : QPoset0 n → QPoset0 n → Prop
  | .inl i₁ j₁ _, .inl i₂ j₂ _ => i₂ ≤ i₁ ∧ j₁ ≤ j₂
  | .inr k₁, .inr k₂ => k₁ ≤ k₂
  | .inl _ j₁ _, .inr k₂ => j₁ ≤ k₂
  | .inr _, .inl _ _ _ => False

instance instDecidableQPoset0Le {n : ℕ} (x y : QPoset0 n) : Decidable (QPoset0.le x y) := by
  cases x <;> cases y <;> dsimp [QPoset0.le] <;> infer_instance

instance instPartialOrderQPoset0 (n : ℕ) : PartialOrder (QPoset0 n) where
  le := QPoset0.le
  le_refl x := by cases x <;> simp [QPoset0.le]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z
    · exact ⟨le_trans hyz.1 hxy.1, le_trans hxy.2 hyz.2⟩
    · exact le_trans hxy.2 hyz
    · exact False.elim hyz
    · exact le_trans hxy hyz
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    cases x <;> cases y
    · have hi := le_antisymm hyx.1 hxy.1
      have hj := le_antisymm hxy.2 hyx.2
      subst hi hj; rfl
    · exact False.elim hyx
    · exact False.elim hxy
    · exact congrArg QPoset0.inr (le_antisymm hxy hyx)

@[simp] lemma QPoset0.inl_le_inl {n : ℕ} {i₁ j₁ i₂ j₂ : Fin (n + 1)}
    {h₁ : j₁ ≤ i₁} {h₂ : j₂ ≤ i₂} :
    QPoset0.inl i₁ j₁ h₁ ≤ QPoset0.inl i₂ j₂ h₂ ↔ i₂ ≤ i₁ ∧ j₁ ≤ j₂ := Iff.rfl

@[simp] lemma QPoset0.inr_le_inr {n : ℕ} {k₁ k₂ : Fin (n + 1)} :
    QPoset0.inr k₁ ≤ QPoset0.inr k₂ ↔ k₁ ≤ k₂ := Iff.rfl

@[simp] lemma QPoset0.inl_le_inr {n : ℕ} {i₁ j₁ k₂ : Fin (n + 1)} {h₁ : j₁ ≤ i₁} :
    QPoset0.inl i₁ j₁ h₁ ≤ QPoset0.inr k₂ ↔ j₁ ≤ k₂ := Iff.rfl

@[simp] lemma QPoset0.not_inr_le_inl {n : ℕ} {k₁ i₂ j₂ : Fin (n + 1)} {h₂ : j₂ ≤ i₂} :
    ¬ (QPoset0.inr k₁ ≤ QPoset0.inl i₂ j₂ h₂) := id

/-- Predicate testing whether a `QPoset0 n` element belongs to the lower half `P_n`. -/
@[expose] def QPoset0.isLeft {n : ℕ} : QPoset0 n → Prop
  | .inl _ _ _ => True
  | .inr _ => False

@[simp] lemma QPoset0.isLeft_inl {n : ℕ} (i j : Fin (n + 1)) (h : j ≤ i) :
    (QPoset0.inl i j h).isLeft := trivial

@[simp] lemma QPoset0.not_isLeft_inr {n : ℕ} (k : Fin (n + 1)) :
    ¬ (QPoset0.inr k).isLeft := id

instance instDecidableQPoset0IsLeft {n : ℕ} (q : QPoset0 n) : Decidable q.isLeft := by
  cases q <;> dsimp [QPoset0.isLeft] <;> infer_instance

/-- The coordinate support of a `QPoset0 n` element in `Fin (n + 1)`. -/
@[expose] def QPoset0.supp {n : ℕ} : QPoset0 n → Finset (Fin (n + 1))
  | .inl i j _ => {i, j}
  | .inr k => {k}

@[simp] lemma QPoset0.supp_inl {n : ℕ} (i j : Fin (n + 1)) (h : j ≤ i) :
    (QPoset0.inl i j h).supp = {i, j} := rfl

@[simp] lemma QPoset0.supp_inr {n : ℕ} (k : Fin (n + 1)) :
    (QPoset0.inr k).supp = {k} := rfl

/-- Universe-lifted poset `Q_n` in `Type u`. -/
abbrev QPoset (n : ℕ) : Type u := ULift.{u} (QPoset0 n)

/-- The `Type 0` lower poset `P_n = {(i, j) | j ≤ i}` ordered contravariantly in `i` and
covariantly in `j`. -/
structure PPoset0 (n : ℕ) : Type where
  /-- First coordinate `i`. -/
  fst : Fin (n + 1)
  /-- Second coordinate `j`. -/
  snd : Fin (n + 1)
  /-- Constraint `j ≤ i`. -/
  le : snd ≤ fst
  deriving DecidableEq

instance instPartialOrderPPoset0 (n : ℕ) : PartialOrder (PPoset0 n) where
  le p q := q.fst ≤ p.fst ∧ p.snd ≤ q.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨le_trans h2.1 h1.1, le_trans h1.2 h2.2⟩
  le_antisymm p q hpq hqp := by
    cases p; cases q
    have h1 := le_antisymm hqp.1 hpq.1
    have h2 := le_antisymm hpq.2 hqp.2
    subst h1 h2; rfl

/-- Universe-lifted lower poset `P_n` in `Type u`. -/
abbrev PPoset (n : ℕ) : Type u := ULift.{u} (PPoset0 n)

/-- The punctured poset `Q'_n = Q_n \ {inl (last n) (last n)}` in `Type 0`. -/
abbrev Q'Poset0 (n : ℕ) : Type :=
  { q : QPoset0 n // q ≠ .inl (Fin.last n) (Fin.last n) le_rfl }

/-- Universe-lifted punctured poset `Q'_n` in `Type u`. -/
abbrev Q'Poset (n : ℕ) : Type u := ULift.{u} (Q'Poset0 n)

/-- The punctured lower poset `P'_n = {(i, j) ∈ P_n | j < last n}` in `Type 0`. -/
abbrev P'Poset0 (n : ℕ) : Type :=
  { p : PPoset0 n // p.snd < Fin.last n }

/-- Universe-lifted punctured lower poset `P'_n` in `Type u`. -/
abbrev P'Poset (n : ℕ) : Type u := ULift.{u} (P'Poset0 n)

/-- If `inl i j h ≠ inl (last n) (last n) le_rfl`, then `j < Fin.last n`. -/
lemma QPoset0.j_lt_last_of_ne {n : ℕ} {i j : Fin (n + 1)} {h : j ≤ i}
    (hne : QPoset0.inl i j h ≠ .inl (Fin.last n) (Fin.last n) le_rfl) :
    j < Fin.last n := by
  by_contra hlt
  have hj : j = Fin.last n := le_antisymm (Fin.le_last j) (not_lt.mp hlt)
  have hi : i = Fin.last n := le_antisymm (Fin.le_last i) (hj ▸ h)
  subst hi hj
  exact hne rfl

/-- Functorial action of a simplex map `f : ⦋m⦌ ⟶ ⦋n⦌` on `QPoset`. -/
@[expose] def QPoset.map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : QPoset.{u} m →o QPoset.{u} n where
  toFun q := ULift.up <| match q.down with
    | .inl i j h => .inl (f.toOrderHom i) (f.toOrderHom j) (f.toOrderHom.monotone h)
    | .inr k => .inr (f.toOrderHom k)
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    cases a <;> cases b
    · exact ⟨f.toOrderHom.monotone hab.1, f.toOrderHom.monotone hab.2⟩
    · exact f.toOrderHom.monotone hab
    · exact False.elim hab
    · exact f.toOrderHom.monotone hab

@[simp] lemma QPoset.map_id (n : ℕ) :
    QPoset.map.{u} (𝟙 ⦋n⦌) = OrderHom.id := by
  ext ⟨q⟩; cases q <;> rfl

@[simp] lemma QPoset.map_comp {k m n : ℕ} (f : ⦋k⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    QPoset.map.{u} (f ≫ g) = (QPoset.map.{u} g).comp (QPoset.map.{u} f) := by
  ext ⟨q⟩; cases q <;> rfl

/-- Functorial action of a simplex map `f : ⦋m⦌ ⟶ ⦋n⦌` on `PPoset`. -/
@[expose] def PPoset.map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : PPoset.{u} m →o PPoset.{u} n where
  toFun p := ULift.up ⟨f.toOrderHom p.down.fst, f.toOrderHom p.down.snd,
    f.toOrderHom.monotone p.down.le⟩
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    exact ⟨f.toOrderHom.monotone hab.1, f.toOrderHom.monotone hab.2⟩

/-- Inclusion `PPoset n →o QPoset n`. -/
@[expose] def PPoset.toQ (n : ℕ) : PPoset.{u} n →o QPoset.{u} n where
  toFun p := ULift.up (.inl p.down.fst p.down.snd p.down.le)
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    exact hab

/-- First (reversed) projection `PPoset n →o ULift (Fin (n + 1))` sending `(i, j) ↦ i.rev`. -/
@[expose] def PPoset.projA (n : ℕ) : PPoset.{u} n →o ULift.{u} (Fin (n + 1)) where
  toFun p := ULift.up p.down.fst.rev
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    exact Fin.rev_le_rev.mpr hab.1

/-- Second projection `PPoset n →o ULift (Fin (n + 1))` sending `(i, j) ↦ j`. -/
@[expose] def PPoset.projB (n : ℕ) : PPoset.{u} n →o ULift.{u} (Fin (n + 1)) where
  toFun p := ULift.up p.down.snd
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    exact hab.2

/-- Upper inclusion `ULift (Fin (n + 1)) →o QPoset n` sending `k ↦ inr k`. -/
@[expose] def QPoset.ofRight (n : ℕ) : ULift.{u} (Fin (n + 1)) →o QPoset.{u} n where
  toFun k := ULift.up (.inr k.down)
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    exact hab

/-- Inclusion `Q'Poset n →o QPoset n`. -/
@[expose] def Q'Poset.toQ (n : ℕ) : Q'Poset.{u} n →o QPoset.{u} n where
  toFun q := ULift.up q.down.1
  monotone' _ _ hab := hab

/-- Injectivity of `Q'Poset.toQ n`. -/
lemma Q'Poset.toQ_injective (n : ℕ) : Function.Injective (Q'Poset.toQ.{u} n) := by
  rintro ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ h
  have : a = b := congrArg ULift.down h
  subst this; rfl

/-- Inclusion `P'Poset n →o Q'Poset n`. -/
@[expose] def P'Poset.toQ' (n : ℕ) : P'Poset.{u} n →o Q'Poset.{u} n where
  toFun p := ULift.up ⟨.inl p.down.1.fst p.down.1.snd p.down.1.le, fun h ↦ by
    have hj : p.down.1.snd = Fin.last n := by injection h
    exact (ne_of_lt p.down.2) hj⟩
  monotone' a b hab := by
    rcases a with ⟨⟨a, _⟩⟩; rcases b with ⟨⟨b, _⟩⟩
    exact hab

/-- Inclusion `P'Poset n →o PPoset n`. -/
@[expose] def P'Poset.toP (n : ℕ) : P'Poset.{u} n →o PPoset.{u} n where
  toFun p := ULift.up p.down.1
  monotone' _ _ hab := hab

/-- Upper inclusion `ULift (Fin (n + 1)) →o Q'Poset n`. -/
@[expose] def Q'Poset.ofRight (n : ℕ) : ULift.{u} (Fin (n + 1)) →o Q'Poset.{u} n where
  toFun k := ULift.up ⟨.inr k.down, by intro h; cases h⟩
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    exact hab

/-- For `n = m + 1`, the second projection of `P'Poset (m + 1)` lands in `Fin (m + 1)`. -/
@[expose] def P'Poset.projB' (m : ℕ) : P'Poset.{u} (m + 1) →o ULift.{u} (Fin (m + 1)) where
  toFun p := ULift.up ⟨p.down.1.snd.val, p.down.2⟩
  monotone' a b hab := by
    rcases a with ⟨⟨a, ha⟩⟩; rcases b with ⟨⟨b, hb⟩⟩
    exact hab.2

/-- The cone inclusion `ULift (Fin (n + 2)) →o QPoset n` spanning all elements comparable to
`inl (last n) (last n)`: `castSucc j ↦ inl (last n) j`, `last (n + 1) ↦ inr (last n)`. -/
@[expose] def QPoset.coneHom (n : ℕ) : ULift.{u} (Fin (n + 2)) →o QPoset.{u} n where
  toFun x := ULift.up <| Fin.lastCases (.inr (Fin.last n))
    (fun j ↦ .inl (Fin.last n) j (Fin.le_last j)) x.down
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    revert hab
    refine Fin.lastCases ?_ (fun ia ↦ ?_) a
    · intro hab
      have hb : b = Fin.last (n + 1) := le_antisymm (Fin.le_last b) hab
      subst hb; simp
    · refine Fin.lastCases ?_ (fun ib ↦ ?_) b
      · intro _; simp [Fin.le_last]
      · intro hab
        simp only [Fin.lastCases_castSucc, QPoset0.inl_le_inl]
        exact ⟨le_rfl, Fin.castSucc_le_castSucc_iff.mp hab⟩

@[simp] lemma QPoset.coneHom_last (n : ℕ) :
    (QPoset.coneHom.{u} n (ULift.up (Fin.last (n + 1)))).down = .inr (Fin.last n) :=
  @Fin.lastCases_last (n + 1) (fun _ ↦ QPoset0 n) _ _

@[simp] lemma QPoset.coneHom_castSucc (n : ℕ) (j : Fin (n + 1)) :
    (QPoset.coneHom.{u} n (ULift.up j.castSucc)).down = .inl (Fin.last n) j (Fin.le_last j) :=
  @Fin.lastCases_castSucc (n + 1) (fun _ ↦ QPoset0 n) _ _ j

/-- The `n`-th face of `QPoset.coneHom n`, landing inside `Q'Poset n`:
`castSucc j ↦ inl (last n) (castSucc j)`, `last n ↦ inr (last n)`. -/
@[expose] def Q'Poset.coneFaceHom (n : ℕ) : ULift.{u} (Fin (n + 1)) →o Q'Poset.{u} n where
  toFun x := ULift.up <| Fin.lastCases ⟨.inr (Fin.last n), by intro h; cases h⟩
    (fun j ↦ ⟨.inl (Fin.last n) j.castSucc (Fin.le_last _), fun h ↦ by
      have hj : j.castSucc = Fin.last n := by injection h
      exact absurd hj (Fin.castSucc_ne_last j)⟩) x.down
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    revert hab
    refine Fin.lastCases ?_ (fun ia ↦ ?_) a
    · intro hab
      have hb : b = Fin.last n := le_antisymm (Fin.le_last b) hab
      subst hb; simp
    · refine Fin.lastCases ?_ (fun ib ↦ ?_) b
      · intro _; simp [Fin.le_last]
      · intro hab
        simp only [Fin.lastCases_castSucc]
        change QPoset0.inl (Fin.last n) ia.castSucc _ ≤ QPoset0.inl (Fin.last n) ib.castSucc _
        simp only [QPoset0.inl_le_inl]
        exact ⟨le_rfl, Fin.castSucc_le_castSucc_iff.mp hab⟩

@[simp] lemma Q'Poset.coneFaceHom_last (n : ℕ) :
    (Q'Poset.coneFaceHom.{u} n (ULift.up (Fin.last n))).down.1 = .inr (Fin.last n) :=
  congrArg Subtype.val (@Fin.lastCases_last n (fun _ ↦ Q'Poset0 n) _ _)

@[simp] lemma Q'Poset.coneFaceHom_castSucc (n : ℕ) (j : Fin n) :
    (Q'Poset.coneFaceHom.{u} n (ULift.up j.castSucc)).down.1 =
      .inl (Fin.last n) j.castSucc (Fin.le_last _) :=
  congrArg Subtype.val (@Fin.lastCases_castSucc n (fun _ ↦ Q'Poset0 n) _ _ j)

/-- Lift of `f : ⦋m⦌ ⟶ ⦋n⦌` to an order hom `ULift (Fin (m + 1)) →o ULift (Fin (n + 1))`. -/
@[expose] def uliftOrderHom {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ULift.{u} (Fin (m + 1)) →o ULift.{u} (Fin (n + 1)) where
  toFun x := ULift.up (f.toOrderHom x.down)
  monotone' _ _ hab := f.toOrderHom.monotone hab

lemma coneFaceHom_comp_toQ (n : ℕ) :
    (Q'Poset.toQ.{u} n).comp (Q'Poset.coneFaceHom.{u} n) =
      (QPoset.coneHom.{u} n).comp
        (uliftOrderHom.{u} (SimplexCategory.δ (Fin.last n).castSucc)) := by
  ext ⟨x⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · have h : (Fin.last n).castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl
    change (Q'Poset.coneFaceHom.{u} n (ULift.up (Fin.last n))).down.1 =
      (QPoset.coneHom.{u} n (ULift.up ((Fin.last n).castSucc.succAbove (Fin.last n)))).down
    rw [h, Q'Poset.coneFaceHom_last.{u}, QPoset.coneHom_last.{u}]
  · have h : (Fin.last n).castSucc.succAbove j.castSucc = j.castSucc.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr j.castSucc_lt_last)]
    change (Q'Poset.coneFaceHom.{u} n (ULift.up j.castSucc)).down.1 =
      (QPoset.coneHom.{u} n (ULift.up ((Fin.last n).castSucc.succAbove j.castSucc))).down
    rw [h, Q'Poset.coneFaceHom_castSucc.{u}, QPoset.coneHom_castSucc.{u}]

end PosetDefs

/-! ### 2. Star decomposition gluing on `nerve (QPoset n)` -/

section StarGluing

private lemma QPoset0.mem_range_coneHom_of_comparable {n : ℕ} {q : QPoset0 n}
    (hc : q ≤ .inl (Fin.last n) (Fin.last n) le_rfl ∨
      .inl (Fin.last n) (Fin.last n) le_rfl ≤ q) :
    ∃ x : Fin (n + 2), (QPoset.coneHom.{u} n (ULift.up x)).down = q := by
  rcases hc with hle | hge
  · cases q with
    | inl i j h =>
      simp only [QPoset0.inl_le_inl] at hle
      have hi : i = Fin.last n := le_antisymm (Fin.le_last i) hle.1
      subst hi
      exact ⟨j.castSucc, QPoset.coneHom_castSucc.{u} n j⟩
    | inr k => exact False.elim hle
  · cases q with
    | inl i j h =>
      simp only [QPoset0.inl_le_inl] at hge
      have hj : j = Fin.last n := le_antisymm (Fin.le_last j) hge.2
      have hi : i = Fin.last n := le_antisymm (Fin.le_last i) (hj ▸ h)
      subst hi hj
      exact ⟨(Fin.last n).castSucc, QPoset.coneHom_castSucc.{u} n (Fin.last n)⟩
    | inr k =>
      simp only [QPoset0.inl_le_inr] at hge
      have hk : k = Fin.last n := le_antisymm (Fin.le_last k) hge
      subst hk
      exact ⟨Fin.last (n + 1), QPoset.coneHom_last.{u} n⟩

private lemma coneHom_le_iff {n : ℕ} (x y : ULift.{u} (Fin (n + 2))) :
    QPoset.coneHom.{u} n x ≤ QPoset.coneHom.{u} n y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ (QPoset.coneHom n).monotone h⟩
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  rw [ULift.up_le]
  revert h
  refine Fin.lastCases ?_ (fun ix ↦ ?_) x
  · refine Fin.lastCases ?_ (fun iy ↦ ?_) y
    · intro _; exact le_rfl
    · intro h
      have h' : (QPoset.coneHom.{u} n (ULift.up (Fin.last (n + 1)))).down ≤
          (QPoset.coneHom.{u} n (ULift.up iy.castSucc)).down := h
      rw [QPoset.coneHom_last.{u}, QPoset.coneHom_castSucc.{u}] at h'
      exact False.elim h'
  · refine Fin.lastCases ?_ (fun iy ↦ ?_) y
    · intro _; exact Fin.le_last _
    · intro h
      have h' : (QPoset.coneHom.{u} n (ULift.up ix.castSucc)).down ≤
          (QPoset.coneHom.{u} n (ULift.up iy.castSucc)).down := h
      rw [QPoset.coneHom_castSucc.{u}, QPoset.coneHom_castSucc.{u}, QPoset0.inl_le_inl] at h'
      exact Fin.castSucc_le_castSucc_iff.mpr h'.2

private lemma coneHom_injective (n : ℕ) : Function.Injective (QPoset.coneHom.{u} n) :=
  fun _ _ h ↦ le_antisymm ((coneHom_le_iff _ _).1 h.le) ((coneHom_le_iff _ _).1 h.ge)

private lemma coneFaceHom_of_coneHom_ne {n : ℕ} (x : ULift.{u} (Fin (n + 2)))
    (hne : (QPoset.coneHom.{u} n x).down ≠ .inl (Fin.last n) (Fin.last n) le_rfl) :
    ∃ y : ULift.{u} (Fin (n + 1)),
      uliftOrderHom.{u} (SimplexCategory.δ (Fin.last n).castSucc) y = x ∧
      (Q'Poset.coneFaceHom.{u} n y).down.1 = (QPoset.coneHom.{u} n x).down := by
  rcases x with ⟨x⟩
  revert hne
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · intro _
    refine ⟨ULift.up (Fin.last n), ?_, ?_⟩
    · apply congrArg ULift.up
      change (Fin.last n).castSucc.succAbove (Fin.last n) = Fin.last (n + 1)
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl
    · rw [Q'Poset.coneFaceHom_last.{u}, QPoset.coneHom_last.{u}]
  · intro hne
    have hj : j ≠ Fin.last n := fun h ↦ by
      subst h; exact hne (QPoset.coneHom_castSucc.{u} n (Fin.last n))
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    refine ⟨ULift.up j'.castSucc, ?_, ?_⟩
    · apply congrArg ULift.up
      change (Fin.last n).castSucc.succAbove j'.castSucc = j'.castSucc.castSucc
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr j'.castSucc_lt_last)]
    · rw [Q'Poset.coneFaceHom_castSucc.{u}, QPoset.coneHom_castSucc.{u}]

/-- **Star-decomposition gluing for `nerve (QPoset n)`**: a map `nerve (QPoset n) ⟶ C` is uniquely
determined by compatible maps from `nerve (Q'Poset n)` and `nerve (ULift (Fin (n + 2)))` agreeing
along the `n`-th face `coneFaceHom n`. -/
theorem nerveQ_glue {n : ℕ} {C : SSet.{u}}
    (σ' : nerve (Q'Poset.{u} n) ⟶ C)
    (τ : nerve (ULift.{u} (Fin (n + 2))) ⟶ C)
    (hcompat :
      nerveMap (Q'Poset.coneFaceHom.{u} n).monotone.functor ≫ σ' =
        nerveMap (uliftOrderHom.{u} (SimplexCategory.δ (Fin.last n).castSucc)).monotone.functor ≫
          τ) :
    ∃ σ : nerve (QPoset.{u} n) ⟶ C,
      nerveMap (Q'Poset.toQ.{u} n).monotone.functor ≫ σ = σ' ∧
      nerveMap (QPoset.coneHom.{u} n).monotone.functor ≫ σ = τ := by
  classical
  let topPt : QPoset.{u} n := ULift.up (.inl (Fin.last n) (Fin.last n) le_rfl)
  let δn := uliftOrderHom.{u} (SimplexCategory.δ (Fin.last n).castSucc)
  let liftQ' {d : ℕ} (s : (nerve (QPoset.{u} n)) _⦋d⦌) (h : topPt ∉ Set.range s.obj) :
      (nerve (Q'Poset.{u} n)) _⦋d⦌ :=
    (show Monotone (fun a : Fin (d + 1) ↦
        (ULift.up ⟨(s.obj a).down, fun heq ↦ h ⟨a, ULift.ext heq⟩⟩ : Q'Poset.{u} n)) from
      fun _ _ hab ↦ s.monotone hab).functor
  have hmemCone : ∀ {d : ℕ} (s : (nerve (QPoset.{u} n)) _⦋d⦌)
      (_ : topPt ∈ Set.range s.obj) (a : Fin (d + 1)),
      ∃ x : Fin (n + 2), (QPoset.coneHom.{u} n (ULift.up x)).down = (s.obj a).down := by
    intro d s h a
    obtain ⟨a₀, ha₀⟩ := h
    refine QPoset0.mem_range_coneHom_of_comparable.{u} ?_
    rcases le_total a a₀ with hle | hge
    · exact Or.inl (by have := s.monotone hle; rw [ha₀] at this; exact this)
    · exact Or.inr (by have := s.monotone hge; rw [ha₀] at this; exact this)
  let liftCone {d : ℕ} (s : (nerve (QPoset.{u} n)) _⦋d⦌) (h : topPt ∈ Set.range s.obj) :
      (nerve (ULift.{u} (Fin (n + 2)))) _⦋d⦌ :=
    (show Monotone (fun a : Fin (d + 1) ↦ ULift.up (hmemCone s h a).choose) from fun a b hab ↦
      (coneHom_le_iff _ _).1 (by
        rw [ULift.ext (hmemCone s h a).choose_spec, ULift.ext (hmemCone s h b).choose_spec]
        exact s.monotone hab)).functor
  have hliftCone_eq : ∀ {d : ℕ} (s : (nerve (QPoset.{u} n)) _⦋d⦌)
      (h : topPt ∈ Set.range s.obj),
      (nerveMap (QPoset.coneHom.{u} n).monotone.functor).app (op ⦋d⦌) (liftCone s h) = s := by
    intro d s h
    refine ComposableArrows.ext (fun a ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    exact ULift.ext (hmemCone s h a).choose_spec
  have hliftQ'_eq : ∀ {d : ℕ} (s : (nerve (QPoset.{u} n)) _⦋d⦌)
      (h : topPt ∉ Set.range s.obj),
      (nerveMap (Q'Poset.toQ.{u} n).monotone.functor).app (op ⦋d⦌) (liftQ' s h) = s := by
    intro d s h
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  have hagree : ∀ {d : ℕ} (s' : (nerve (Q'Poset.{u} n)) _⦋d⦌)
      (sc : (nerve (ULift.{u} (Fin (n + 2)))) _⦋d⦌),
      (nerveMap (Q'Poset.toQ.{u} n).monotone.functor).app (op ⦋d⦌) s' =
        (nerveMap (QPoset.coneHom.{u} n).monotone.functor).app (op ⦋d⦌) sc →
      σ'.app (op ⦋d⦌) s' = τ.app (op ⦋d⦌) sc := by
    intro d s' sc heq
    have hv : ∀ a, ∃ y : ULift.{u} (Fin (n + 1)),
        δn y = sc.obj a ∧
        (Q'Poset.coneFaceHom.{u} n y).down.1 = (QPoset.coneHom.{u} n (sc.obj a)).down := fun a ↦
      coneFaceHom_of_coneHom_ne (sc.obj a) (by
        have hobj : (Q'Poset.toQ.{u} n (s'.obj a)).down =
            (QPoset.coneHom.{u} n (sc.obj a)).down :=
          congrArg ULift.down (Functor.congr_obj heq a)
        rw [← hobj]; exact (s'.obj a).down.2)
    let g : Fin (d + 1) → ULift.{u} (Fin (n + 1)) := fun a ↦ (hv a).choose
    have hg1 : ∀ a, δn (g a) = sc.obj a := fun a ↦ (hv a).choose_spec.1
    have hg2 : ∀ a, Q'Poset.coneFaceHom.{u} n (g a) = s'.obj a := fun a ↦ by
      apply Q'Poset.toQ_injective n
      have hobj : (Q'Poset.toQ.{u} n (s'.obj a)).down =
          (QPoset.coneHom.{u} n (sc.obj a)).down :=
        congrArg ULift.down (Functor.congr_obj heq a)
      exact ULift.ext ((hv a).choose_spec.2.trans hobj.symm)
    have hgm : Monotone g := fun a b hab ↦ by
      have h1 : δn (g a) ≤ δn (g b) := by rw [hg1, hg1]; exact sc.monotone hab
      exact (Fin.succAbove_le_succAbove_iff (p := (Fin.last n).castSucc)).1 h1
    let sg : (nerve (ULift.{u} (Fin (n + 1)))) _⦋d⦌ := hgm.functor
    have hs' : (nerveMap (Q'Poset.coneFaceHom.{u} n).monotone.functor).app (op ⦋d⦌) sg = s' :=
      ComposableArrows.ext hg2 (fun _ _ ↦ Subsingleton.elim _ _)
    have hsc : (nerveMap δn.monotone.functor).app (op ⦋d⦌) sg = sc :=
      ComposableArrows.ext hg1 (fun _ _ ↦ Subsingleton.elim _ _)
    rw [← hs', ← hsc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hcompat (op ⦋d⦌)) sg
  let appFun : ∀ (m : SimplexCategoryᵒᵖ), (nerve (QPoset.{u} n)).obj m → C.obj m := fun m s ↦
    match m with
    | op ⟨d⟩ =>
      if h : topPt ∈ Set.range s.obj then τ.app (op ⦋d⦌) (liftCone s h)
      else σ'.app (op ⦋d⦌) (liftQ' s h)
  have happ_Q' : ∀ {d : ℕ} (s' : (nerve (Q'Poset.{u} n)) _⦋d⦌),
      appFun (op ⦋d⦌) ((nerveMap (Q'Poset.toQ.{u} n).monotone.functor).app (op ⦋d⦌) s') =
        σ'.app (op ⦋d⦌) s' := by
    intro d s'
    have hnot : topPt ∉ Set.range
        ((nerveMap (Q'Poset.toQ.{u} n).monotone.functor).app (op ⦋d⦌) s').obj := by
      rintro ⟨a, ha⟩
      exact (s'.obj a).down.2 (congrArg ULift.down ha)
    dsimp only [appFun]
    split_ifs with h
    · exact False.elim (hnot h)
    · congr 1
  have happ_cone : ∀ {d : ℕ} (sc : (nerve (ULift.{u} (Fin (n + 2)))) _⦋d⦌),
      appFun (op ⦋d⦌) ((nerveMap (QPoset.coneHom.{u} n).monotone.functor).app (op ⦋d⦌) sc) =
        τ.app (op ⦋d⦌) sc := by
    intro d sc
    dsimp only [appFun]
    split_ifs with h
    · congr 1
      refine ComposableArrows.ext (fun a ↦ coneHom_injective n ?_)
        (fun _ _ ↦ Subsingleton.elim _ _)
      exact Functor.congr_obj (hliftCone_eq _ h) a
    · exact hagree _ sc (hliftQ'_eq _ h)
  refine ⟨{
    app := fun m ↦ TypeCat.ofHom (appFun m)
    naturality := fun {m k} f ↦ by
      rcases m with ⟨m⟩; rcases k with ⟨k⟩
      induction m using SimplexCategory.rec with | _ dm =>
      induction k using SimplexCategory.rec with | _ dk =>
      ext s
      change appFun (op ⦋dk⦌) ((nerve (QPoset.{u} n)).map f s) =
        C.map f (appFun (op ⦋dm⦌) s)
      by_cases hm : topPt ∈ Set.range s.obj
      · have hs : s = (nerveMap (QPoset.coneHom.{u} n).monotone.functor).app (op ⦋dm⦌)
            (liftCone s hm) := (hliftCone_eq s hm).symm
        have hnat : (nerve (QPoset.{u} n)).map f
            ((nerveMap (QPoset.coneHom.{u} n).monotone.functor).app (op ⦋dm⦌) (liftCone s hm)) =
            (nerveMap (QPoset.coneHom.{u} n).monotone.functor).app (op ⦋dk⦌)
              ((nerve (ULift.{u} (Fin (n + 2)))).map f (liftCone s hm)) :=
          (ConcreteCategory.congr_hom
            ((nerveMap (QPoset.coneHom.{u} n).monotone.functor).naturality f)
            (liftCone s hm)).symm
        conv_lhs => rw [hs, hnat]
        conv_rhs => rw [hs]
        rw [happ_cone, happ_cone]
        simp
      · have hs : s = (nerveMap (Q'Poset.toQ.{u} n).monotone.functor).app (op ⦋dm⦌)
            (liftQ' s hm) := (hliftQ'_eq s hm).symm
        have hnat : (nerve (QPoset.{u} n)).map f
            ((nerveMap (Q'Poset.toQ.{u} n).monotone.functor).app (op ⦋dm⦌) (liftQ' s hm)) =
            (nerveMap (Q'Poset.toQ.{u} n).monotone.functor).app (op ⦋dk⦌)
              ((nerve (Q'Poset.{u} n)).map f (liftQ' s hm)) :=
          (ConcreteCategory.congr_hom
            ((nerveMap (Q'Poset.toQ.{u} n).monotone.functor).naturality f)
            (liftQ' s hm)).symm
        conv_lhs => rw [hs, hnat]
        conv_rhs => rw [hs]
        rw [happ_Q', happ_Q']
        simp },
    ?_, ?_⟩
  · ext ⟨m⟩ s'
    induction m using SimplexCategory.rec with | _ d =>
    exact happ_Q' s'
  · ext ⟨m⟩ sc
    induction m using SimplexCategory.rec with | _ d =>
    exact happ_cone sc

end StarGluing

/-! ### 3. The subcomplex `WSubcomplex` and its gluing lemma -/

section WSubcomplexDef

/-- The subcomplex `W_n ⊆ nerve (Q'_n)` consisting of simplices that are entirely in `P'_n`,
entirely in `Fin (n + 1)` (`inr`), or miss at least one coordinate `k : Fin (n + 1)` from their
support. -/
@[expose] def WSubcomplex (n : ℕ) : (nerve (Q'Poset.{u} n)).Subcomplex where
  obj m := { s : (nerve (Q'Poset.{u} n)).obj m |
    (∀ a, (s.obj a).down.1.isLeft) ∨
    (∀ a, ¬ (s.obj a).down.1.isLeft) ∨
    (∃ k : Fin (n + 1), ∀ a, k ∉ (s.obj a).down.1.supp) }
  map f s hs := by
    rcases hs with hL | hR | ⟨k, hk⟩
    · exact Or.inl fun a ↦ hL (f.unop.toOrderHom a)
    · exact Or.inr (Or.inl fun a ↦ hR (f.unop.toOrderHom a))
    · exact Or.inr (Or.inr ⟨k, fun a ↦ hk (f.unop.toOrderHom a)⟩)

@[simp] lemma mem_WSubcomplex_iff {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌) :
    s ∈ (WSubcomplex.{u} n).obj (op ⦋d⦌) ↔
      (∀ a, (s.obj a).down.1.isLeft) ∨
      (∀ a, ¬ (s.obj a).down.1.isLeft) ∨
      (∃ k : Fin (n + 1), ∀ a, k ∉ (s.obj a).down.1.supp) := Iff.rfl

private lemma QPoset.map_δ_le_iff {m : ℕ} (k : Fin (m + 2)) (x y : QPoset.{u} m) :
    QPoset.map.{u} (SimplexCategory.δ k) x ≤ QPoset.map.{u} (SimplexCategory.δ k) y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ (QPoset.map (SimplexCategory.δ k)).monotone h⟩
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  rw [ULift.up_le] at h ⊢
  cases x <;> cases y
  · exact ⟨(Fin.succAbove_le_succAbove_iff (p := k)).1 h.1,
      (Fin.succAbove_le_succAbove_iff (p := k)).1 h.2⟩
  · exact (Fin.succAbove_le_succAbove_iff (p := k)).1 h
  · exact False.elim h
  · exact (Fin.succAbove_le_succAbove_iff (p := k)).1 h

private lemma QPoset0.exists_preimage_δ {m : ℕ} (k : Fin (m + 2)) (q : QPoset0 (m + 1))
    (hk : k ∉ q.supp) :
    ∃ r : QPoset0 m, (QPoset.map.{u} (SimplexCategory.δ k) (ULift.up r)).down = q := by
  cases q with
  | inl i j h =>
    have hi : i ≠ k := fun heq ↦ hk (by simp [heq])
    have hj : j ≠ k := fun heq ↦ hk (by simp [heq])
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hi
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj
    have h' : j' ≤ i' := (Fin.succAbove_le_succAbove_iff (p := k)).1 (by rw [hi', hj']; exact h)
    refine ⟨.inl i' j' h', ?_⟩
    change QPoset0.inl (k.succAbove i') (k.succAbove j') _ = QPoset0.inl i j h
    simp [hi', hj']
  | inr r =>
    have hr : r ≠ k := fun heq ↦ hk (by simp [heq])
    obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hr
    refine ⟨.inr r', ?_⟩
    change QPoset0.inr (k.succAbove r') = QPoset0.inr r
    simp [hr']

private def Q'Poset.toP' {m : ℕ} (q : Q'Poset.{u} (m + 1)) (hL : q.down.1.isLeft) :
    P'Poset.{u} (m + 1) :=
  match q with
  | ⟨⟨.inl i j h, hne⟩⟩ => ULift.up ⟨⟨i, j, h⟩, QPoset0.j_lt_last_of_ne hne⟩
  | ⟨⟨.inr _, _⟩⟩ => False.elim hL

private lemma Q'Poset.toQ'_toP' {m : ℕ} (q : Q'Poset.{u} (m + 1)) (hL : q.down.1.isLeft) :
    P'Poset.toQ'.{u} (m + 1) (Q'Poset.toP' q hL) = q := by
  rcases q with ⟨⟨q, hne⟩⟩
  cases q with
  | inl i j h => rfl
  | inr _ => exact False.elim hL

private def Q'Poset.toR {m : ℕ} (q : Q'Poset.{u} (m + 1)) (hR : ¬ q.down.1.isLeft) :
    ULift.{u} (Fin (m + 2)) :=
  match q with
  | ⟨⟨.inl _ _ _, _⟩⟩ => False.elim (hR trivial)
  | ⟨⟨.inr k, _⟩⟩ => ULift.up k

private lemma Q'Poset.ofRight_toR {m : ℕ} (q : Q'Poset.{u} (m + 1)) (hR : ¬ q.down.1.isLeft) :
    Q'Poset.ofRight.{u} (m + 1) (Q'Poset.toR q hR) = q := by
  rcases q with ⟨⟨q, hne⟩⟩
  cases q with
  | inl _ _ _ => exact False.elim (hR trivial)
  | inr k => rfl

/-- Gluing maps on `WSubcomplex (m + 1)` from compatible maps on `nerve (P'Poset (m + 1))`,
`nerve (ULift (Fin (m + 2)))`, and the `m + 2` coordinate faces `nerve (QPoset m)`. -/
theorem WSubcomplex.glue {m : ℕ} {C : SSet.{u}}
    (fP : nerve (P'Poset.{u} (m + 1)) ⟶ C)
    (fR : nerve (ULift.{u} (Fin (m + 2))) ⟶ C)
    (fFace : ∀ _ : Fin (m + 2), nerve (QPoset.{u} m) ⟶ C)
    (hfP : ∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPoset.{u} m)) _⦋d⦌)
      (sp : (nerve (P'Poset.{u} (m + 1))) _⦋d⦌),
      (nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf =
        (nerveMap ((Q'Poset.toQ.{u} (m + 1)).comp (P'Poset.toQ'.{u} (m + 1))).monotone.functor).app
          (op ⦋d⦌) sp →
      (fFace k).app (op ⦋d⦌) sf = fP.app (op ⦋d⦌) sp)
    (hfR : ∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPoset.{u} m)) _⦋d⦌)
      (sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌),
      (nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf =
        (nerveMap (QPoset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr →
      (fFace k).app (op ⦋d⦌) sf = fR.app (op ⦋d⦌) sr)
    (hfFace : ∀ (k₁ k₂ : Fin (m + 2)) {d : ℕ} (s₁ s₂ : (nerve (QPoset.{u} m)) _⦋d⦌),
      (nerveMap (QPoset.map.{u} (SimplexCategory.δ k₁)).monotone.functor).app (op ⦋d⦌) s₁ =
        (nerveMap (QPoset.map.{u} (SimplexCategory.δ k₂)).monotone.functor).app (op ⦋d⦌) s₂ →
      (fFace k₁).app (op ⦋d⦌) s₁ = (fFace k₂).app (op ⦋d⦌) s₂) :
    ∃ g : (WSubcomplex.{u} (m + 1) : SSet.{u}) ⟶ C,
      (∀ {d : ℕ} (sp : (nerve (P'Poset.{u} (m + 1))) _⦋d⦌) (hmem),
        g.app (op ⦋d⦌)
          ⟨(nerveMap (P'Poset.toQ'.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sp, hmem⟩ =
          fP.app (op ⦋d⦌) sp) ∧
      (∀ {d : ℕ} (sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌) (hmem),
        g.app (op ⦋d⦌)
          ⟨(nerveMap (Q'Poset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr, hmem⟩ =
          fR.app (op ⦋d⦌) sr) ∧
      (∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPoset.{u} m)) _⦋d⦌)
        (sq : (nerve (Q'Poset.{u} (m + 1))) _⦋d⦌) (hmem),
        (nerveMap (Q'Poset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sq =
          (nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf →
        g.app (op ⦋d⦌) ⟨sq, hmem⟩ = (fFace k).app (op ⦋d⦌) sf) := by
  classical
  let liftP {d : ℕ} (s : (nerve (Q'Poset.{u} (m + 1))) _⦋d⦌)
      (hL : ∀ a, (s.obj a).down.1.isLeft) : (nerve (P'Poset.{u} (m + 1))) _⦋d⦌ :=
    (show Monotone (fun a : Fin (d + 1) ↦ Q'Poset.toP' (s.obj a) (hL a)) from fun a b hab ↦ by
      have hle : P'Poset.toQ'.{u} (m + 1) (Q'Poset.toP' (s.obj a) (hL a)) ≤
          P'Poset.toQ'.{u} (m + 1) (Q'Poset.toP' (s.obj b) (hL b)) := by
        rw [Q'Poset.toQ'_toP', Q'Poset.toQ'_toP']; exact s.monotone hab
      exact hle).functor
  have hliftP_eq : ∀ {d : ℕ} (s : (nerve (Q'Poset.{u} (m + 1))) _⦋d⦌)
      (hL : ∀ a, (s.obj a).down.1.isLeft),
      (nerveMap (P'Poset.toQ'.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) (liftP s hL) = s := by
    intro d s hL
    exact ComposableArrows.ext (fun a ↦ Q'Poset.toQ'_toP' (s.obj a) (hL a))
      (fun _ _ ↦ Subsingleton.elim _ _)
  let liftR {d : ℕ} (s : (nerve (Q'Poset.{u} (m + 1))) _⦋d⦌)
      (hR : ∀ a, ¬ (s.obj a).down.1.isLeft) : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌ :=
    (show Monotone (fun a : Fin (d + 1) ↦ Q'Poset.toR (s.obj a) (hR a)) from fun a b hab ↦ by
      have hle : Q'Poset.ofRight.{u} (m + 1) (Q'Poset.toR (s.obj a) (hR a)) ≤
          Q'Poset.ofRight.{u} (m + 1) (Q'Poset.toR (s.obj b) (hR b)) := by
        rw [Q'Poset.ofRight_toR, Q'Poset.ofRight_toR]; exact s.monotone hab
      exact hle).functor
  have hliftR_eq : ∀ {d : ℕ} (s : (nerve (Q'Poset.{u} (m + 1))) _⦋d⦌)
      (hR : ∀ a, ¬ (s.obj a).down.1.isLeft),
      (nerveMap (Q'Poset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) (liftR s hR) = s := by
    intro d s hR
    exact ComposableArrows.ext (fun a ↦ Q'Poset.ofRight_toR (s.obj a) (hR a))
      (fun _ _ ↦ Subsingleton.elim _ _)
  let liftFace {d : ℕ} (s : (nerve (Q'Poset.{u} (m + 1))) _⦋d⦌) (k : Fin (m + 2))
      (hk : ∀ a, k ∉ (s.obj a).down.1.supp) : (nerve (QPoset.{u} m)) _⦋d⦌ := by
    let ffun : Fin (d + 1) → QPoset.{u} m := fun a ↦
      ULift.up (QPoset0.exists_preimage_δ.{u} k (s.obj a).down.1 (hk a)).choose
    have hffun : ∀ a, QPoset.map.{u} (SimplexCategory.δ k) (ffun a) =
        Q'Poset.toQ.{u} (m + 1) (s.obj a) := fun a ↦
      ULift.ext (QPoset0.exists_preimage_δ.{u} k (s.obj a).down.1 (hk a)).choose_spec
    have hmono : Monotone ffun := fun a b hab ↦
      (QPoset.map_δ_le_iff k _ _).1 (by rw [hffun, hffun]; exact s.monotone hab)
    exact hmono.functor
  have hliftFace_eq : ∀ {d : ℕ} (s : (nerve (Q'Poset.{u} (m + 1))) _⦋d⦌) (k : Fin (m + 2))
      (hk : ∀ a, k ∉ (s.obj a).down.1.supp),
      (nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌)
          (liftFace s k hk) =
        (nerveMap (Q'Poset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) s := by
    intro d s k hk
    refine ComposableArrows.ext (fun a ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    exact ULift.ext (QPoset0.exists_preimage_δ.{u} k (s.obj a).down.1 (hk a)).choose_spec
  let appFun : ∀ (n : SimplexCategoryᵒᵖ), (WSubcomplex.{u} (m + 1)).obj n → C.obj n :=
    fun n ⟨s, hs⟩ ↦
      match n with
      | op ⟨d⟩ =>
        if hL : ∀ a, (s.obj a).down.1.isLeft then fP.app (op ⦋d⦌) (liftP s hL)
        else if hR : ∀ a, ¬ (s.obj a).down.1.isLeft then fR.app (op ⦋d⦌) (liftR s hR)
        else
          have hex : ∃ k : Fin (m + 2), ∀ a, k ∉ (s.obj a).down.1.supp :=
            (hs.resolve_left hL).resolve_left hR
          (fFace hex.choose).app (op ⦋d⦌) (liftFace s hex.choose hex.choose_spec)
  have hP_eval : ∀ {d : ℕ} (sp : (nerve (P'Poset.{u} (m + 1))) _⦋d⦌) (hmem),
      appFun (op ⦋d⦌)
        ⟨(nerveMap (P'Poset.toQ'.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sp, hmem⟩ =
        fP.app (op ⦋d⦌) sp := by
    intro d sp hmem
    dsimp only [appFun]
    split_ifs with hL hR
    · congr 1
    · exact False.elim (hL fun _ ↦ trivial)
    · exact False.elim (hL fun _ ↦ trivial)
  have hR_eval : ∀ {d : ℕ} (sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌) (hmem),
      appFun (op ⦋d⦌)
        ⟨(nerveMap (Q'Poset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr, hmem⟩ =
        fR.app (op ⦋d⦌) sr := by
    intro d sr hmem
    dsimp only [appFun]
    split_ifs with hL hR
    · exact False.elim (hL 0)
    · congr 1
    · exact False.elim (hR fun _ h ↦ h)
  have hF_eval : ∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPoset.{u} m)) _⦋d⦌)
      (sq : (nerve (Q'Poset.{u} (m + 1))) _⦋d⦌) (hmem),
      (nerveMap (Q'Poset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sq =
        (nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf →
      appFun (op ⦋d⦌) ⟨sq, hmem⟩ = (fFace k).app (op ⦋d⦌) sf := by
    intro k d sf sq hmem heq
    dsimp only [appFun]
    split_ifs with hL hR
    · symm
      refine hfP k sf (liftP sq hL) ?_
      rw [← heq]
      have h1 := hliftP_eq sq hL
      refine ComposableArrows.ext (fun a ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      exact congrArg (Q'Poset.toQ.{u} (m + 1)) (Functor.congr_obj h1 a).symm
    · symm
      refine hfR k sf (liftR sq hR) ?_
      rw [← heq]
      have h1 := hliftR_eq sq hR
      refine ComposableArrows.ext (fun a ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      exact congrArg (Q'Poset.toQ.{u} (m + 1)) (Functor.congr_obj h1 a).symm
    · have hex : ∃ k' : Fin (m + 2), ∀ a, k' ∉ (sq.obj a).down.1.supp :=
        (hmem.resolve_left hL).resolve_left hR
      exact hfFace hex.choose k _ sf ((hliftFace_eq sq hex.choose hex.choose_spec).trans heq)
  let g : (WSubcomplex.{u} (m + 1) : SSet.{u}) ⟶ C := {
    app := fun n ↦ TypeCat.ofHom (appFun n)
    naturality := fun {n l} f ↦ by
      rcases n with ⟨n⟩; rcases l with ⟨l⟩
      induction n using SimplexCategory.rec with | _ dn =>
      induction l using SimplexCategory.rec with | _ dl =>
      ext x
      rcases x with ⟨s, hs⟩
      change appFun (op ⦋dl⦌)
          ⟨(nerve (Q'Poset.{u} (m + 1))).map f s, (WSubcomplex (m + 1)).map f hs⟩ =
        C.map f (appFun (op ⦋dn⦌) ⟨s, hs⟩)
      rcases hs with hL | hR | ⟨k, hk⟩
      · have h1 := hliftP_eq s hL
        have h2 : (nerve (Q'Poset.{u} (m + 1))).map f s =
            (nerveMap (P'Poset.toQ'.{u} (m + 1)).monotone.functor).app (op ⦋dl⦌)
              ((nerve (P'Poset.{u} (m + 1))).map f (liftP s hL)) := by
          conv_lhs => rw [← h1]
          simp
        have hlhs : appFun (op ⦋dl⦌)
            ⟨(nerve (Q'Poset.{u} (m + 1))).map f s, (WSubcomplex (m + 1)).map f (Or.inl hL)⟩ =
            fP.app (op ⦋dl⦌) ((nerve (P'Poset.{u} (m + 1))).map f (liftP s hL)) := by
          have hm : (nerveMap (P'Poset.toQ'.{u} (m + 1)).monotone.functor).app (op ⦋dl⦌)
              ((nerve (P'Poset.{u} (m + 1))).map f (liftP s hL)) ∈
              (WSubcomplex (m + 1)).obj (op ⦋dl⦌) := by
            rw [← h2]; exact (WSubcomplex (m + 1)).map f (Or.inl hL)
          have hsub : (⟨(nerve (Q'Poset.{u} (m + 1))).map f s,
              (WSubcomplex (m + 1)).map f (Or.inl hL)⟩ : (WSubcomplex (m + 1)).obj (op ⦋dl⦌)) =
              ⟨_, hm⟩ := Subtype.ext h2
          rw [hsub]; exact hP_eval _ hm
        have hrhs : appFun (op ⦋dn⦌) ⟨s, Or.inl hL⟩ = fP.app (op ⦋dn⦌) (liftP s hL) := by
          have hm : (nerveMap (P'Poset.toQ'.{u} (m + 1)).monotone.functor).app (op ⦋dn⦌)
              (liftP s hL) ∈ (WSubcomplex (m + 1)).obj (op ⦋dn⦌) := by
            rw [h1]; exact Or.inl hL
          have hsub : (⟨s, Or.inl hL⟩ : (WSubcomplex (m + 1)).obj (op ⦋dn⦌)) =
              ⟨_, hm⟩ := Subtype.ext h1.symm
          rw [hsub]; exact hP_eval _ hm
        rw [hlhs, hrhs]; simp
      · have h1 := hliftR_eq s hR
        have h2 : (nerve (Q'Poset.{u} (m + 1))).map f s =
            (nerveMap (Q'Poset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋dl⦌)
              ((nerve (ULift.{u} (Fin (m + 2)))).map f (liftR s hR)) := by
          conv_lhs => rw [← h1]
          simp
        have hlhs : appFun (op ⦋dl⦌)
            ⟨(nerve (Q'Poset.{u} (m + 1))).map f s,
              (WSubcomplex (m + 1)).map f (Or.inr (Or.inl hR))⟩ =
            fR.app (op ⦋dl⦌) ((nerve (ULift.{u} (Fin (m + 2)))).map f (liftR s hR)) := by
          have hm : (nerveMap (Q'Poset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋dl⦌)
              ((nerve (ULift.{u} (Fin (m + 2)))).map f (liftR s hR)) ∈
              (WSubcomplex (m + 1)).obj (op ⦋dl⦌) := by
            rw [← h2]; exact (WSubcomplex (m + 1)).map f (Or.inr (Or.inl hR))
          have hsub : (⟨(nerve (Q'Poset.{u} (m + 1))).map f s,
              (WSubcomplex (m + 1)).map f (Or.inr (Or.inl hR))⟩ :
                (WSubcomplex (m + 1)).obj (op ⦋dl⦌)) =
              ⟨_, hm⟩ := Subtype.ext h2
          rw [hsub]; exact hR_eval _ hm
        have hrhs : appFun (op ⦋dn⦌) ⟨s, Or.inr (Or.inl hR)⟩ = fR.app (op ⦋dn⦌) (liftR s hR) := by
          have hm : (nerveMap (Q'Poset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋dn⦌)
              (liftR s hR) ∈ (WSubcomplex (m + 1)).obj (op ⦋dn⦌) := by
            rw [h1]; exact Or.inr (Or.inl hR)
          have hsub : (⟨s, Or.inr (Or.inl hR)⟩ : (WSubcomplex (m + 1)).obj (op ⦋dn⦌)) =
              ⟨_, hm⟩ := Subtype.ext h1.symm
          rw [hsub]; exact hR_eval _ hm
        rw [hlhs, hrhs]; simp
      · have h1 := (hliftFace_eq s k hk).symm
        have h2 : (nerveMap (Q'Poset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋dl⦌)
              ((nerve (Q'Poset.{u} (m + 1))).map f s) =
            (nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋dl⦌)
              ((nerve (QPoset.{u} m)).map f (liftFace s k hk)) := by
          have hn1 : (nerveMap (Q'Poset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋dl⦌)
              ((nerve (Q'Poset.{u} (m + 1))).map f s) =
              (nerve (QPoset.{u} (m + 1))).map f
                ((nerveMap (Q'Poset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋dn⦌) s) := by
            simp
          rw [hn1, h1]; simp
        rw [hF_eval k ((nerve (QPoset.{u} m)).map f (liftFace s k hk)) _
              ((WSubcomplex (m + 1)).map f (Or.inr (Or.inr ⟨k, hk⟩))) h2,
          hF_eval k (liftFace s k hk) s (Or.inr (Or.inr ⟨k, hk⟩)) h1]
        simp }
  exact ⟨g, hP_eval, hR_eval, hF_eval⟩

end WSubcomplexDef

/-! ### 4. Product poset `QPlain` (`Fin (n + 1) × Fin 2`) and its gluing lemmas -/

section QPlainDefs

/-- Product poset `Fin (n + 1) × Fin 2` in `Type u`, representing `Δ[n] ⊗ Δ[1]`. -/
abbrev QPlain (n : ℕ) : Type u := ULift.{u} (Fin (n + 1) × Fin 2)

/-- Punctured product poset `(Fin (n + 1) × Fin 2) \ {(last n, 0)}` in `Type 0`. -/
abbrev QPlain'0 (n : ℕ) : Type := { q : Fin (n + 1) × Fin 2 // q ≠ (Fin.last n, 0) }

/-- Universe-lifted punctured product poset in `Type u`. -/
abbrev QPlain' (n : ℕ) : Type u := ULift.{u} (QPlain'0 n)

/-- Functorial action of `f : ⦋m⦌ ⟶ ⦋n⦌` on `QPlain`. -/
@[expose] def QPlain.map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : QPlain.{u} m →o QPlain.{u} n where
  toFun q := ULift.up (f.toOrderHom q.down.1, q.down.2)
  monotone' _ _ hab := ⟨f.toOrderHom.monotone hab.1, hab.2⟩

/-- Inclusion `QPlain' n →o QPlain n`. -/
@[expose] def QPlain'.toQ (n : ℕ) : QPlain'.{u} n →o QPlain.{u} n where
  toFun q := ULift.up q.down.1
  monotone' _ _ hab := hab

/-- Injectivity of `QPlain'.toQ n`. -/
lemma QPlain'.toQ_injective (n : ℕ) : Function.Injective (QPlain'.toQ.{u} n) := by
  rintro ⟨⟨a, _⟩⟩ ⟨⟨b, _⟩⟩ h
  have : a = b := congrArg ULift.down h
  subst this; rfl

/-- Upper inclusion `ULift (Fin (n + 1)) →o QPlain n` sending `k ↦ (k, 1)`. -/
@[expose] def QPlain.ofRight (n : ℕ) : ULift.{u} (Fin (n + 1)) →o QPlain.{u} n where
  toFun k := ULift.up (k.down, 1)
  monotone' _ _ hab := ⟨hab, le_rfl⟩

/-- Lower inclusion `ULift (Fin (n + 1)) →o QPlain n` sending `k ↦ (k, 0)`. -/
@[expose] def QPlain.ofLeft (n : ℕ) : ULift.{u} (Fin (n + 1)) →o QPlain.{u} n where
  toFun k := ULift.up (k.down, 0)
  monotone' _ _ hab := ⟨hab, le_rfl⟩

/-- Upper inclusion `ULift (Fin (n + 1)) →o QPlain' n` sending `k ↦ (k, 1)`. -/
@[expose] def QPlain'.ofRight (n : ℕ) : ULift.{u} (Fin (n + 1)) →o QPlain'.{u} n where
  toFun k := ULift.up ⟨(k.down, 1), fun h ↦ by
    have h2 : (1 : Fin 2) = 0 := congrArg Prod.snd h
    exact absurd h2 (by decide)⟩
  monotone' _ _ hab := ⟨hab, le_rfl⟩

/-- Natural projection `QPoset n →o QPlain n` sending `inl i j ↦ (j, 0)` and `inr k ↦ (k, 1)`. -/
@[expose] def QPoset.toPlain (n : ℕ) : QPoset.{u} n →o QPlain.{u} n where
  toFun q := ULift.up <| match q.down with
    | .inl _ j _ => (j, 0)
    | .inr k => (k, 1)
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    cases a <;> cases b
    · exact ⟨hab.2, le_rfl⟩
    · exact ⟨hab, Fin.zero_le 1⟩
    · exact False.elim hab
    · exact ⟨hab, le_rfl⟩

/-- Cone inclusion `ULift (Fin (n + 2)) →o QPlain n` spanning all elements comparable to
`(last n, 0)`: `castSucc j ↦ (j, 0)`, `last (n + 1) ↦ (last n, 1)`. -/
@[expose] def QPlain.coneHom (n : ℕ) : ULift.{u} (Fin (n + 2)) →o QPlain.{u} n where
  toFun x := ULift.up <| Fin.lastCases (Fin.last n, 1) (fun j ↦ (j, 0)) x.down
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    revert hab
    refine Fin.lastCases ?_ (fun ia ↦ ?_) a
    · intro hab
      have hb : b = Fin.last (n + 1) := le_antisymm (Fin.le_last b) hab
      subst hb; simp
    · refine Fin.lastCases ?_ (fun ib ↦ ?_) b
      · intro _; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact ⟨Fin.le_last _, show (0 : Fin 2) ≤ 1 by decide⟩
      · intro hab; simp only [Fin.lastCases_castSucc]
        exact ⟨Fin.castSucc_le_castSucc_iff.mp hab, le_rfl⟩

@[simp] lemma QPlain.coneHom_last (n : ℕ) :
    (QPlain.coneHom.{u} n (ULift.up (Fin.last (n + 1)))).down = (Fin.last n, 1) :=
  @Fin.lastCases_last (n + 1) (fun _ ↦ Fin (n + 1) × Fin 2) _ _

@[simp] lemma QPlain.coneHom_castSucc (n : ℕ) (j : Fin (n + 1)) :
    (QPlain.coneHom.{u} n (ULift.up j.castSucc)).down = (j, 0) :=
  @Fin.lastCases_castSucc (n + 1) (fun _ ↦ Fin (n + 1) × Fin 2) _ _ j

/-- The `n`-th face of `QPlain.coneHom n`, landing inside `QPlain' n`. -/
@[expose] def QPlain'.coneFaceHom (n : ℕ) : ULift.{u} (Fin (n + 1)) →o QPlain'.{u} n where
  toFun x := ULift.up <|
    Fin.lastCases
      ⟨(Fin.last n, 1), fun h ↦ by
        have h2 : (1 : Fin 2) = 0 := congrArg Prod.snd h
        exact absurd h2 (by decide)⟩
      (fun j ↦ ⟨(j.castSucc, 0), fun h ↦ by
        have hj : j.castSucc = Fin.last n := congrArg Prod.fst h
        exact absurd hj (Fin.castSucc_ne_last j)⟩) x.down
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    revert hab
    refine Fin.lastCases ?_ (fun ia ↦ ?_) a
    · intro hab
      have hb : b = Fin.last n := le_antisymm (Fin.le_last b) hab
      subst hb; simp
    · refine Fin.lastCases ?_ (fun ib ↦ ?_) b
      · intro _; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact ⟨Fin.le_last _, show (0 : Fin 2) ≤ 1 by decide⟩
      · intro hab; simp only [Fin.lastCases_castSucc]
        exact ⟨Fin.castSucc_le_castSucc_iff.mp hab, le_rfl⟩

@[simp] lemma QPlain'.coneFaceHom_last (n : ℕ) :
    (QPlain'.coneFaceHom.{u} n (ULift.up (Fin.last n))).down.1 = (Fin.last n, 1) :=
  congrArg Subtype.val (@Fin.lastCases_last n (fun _ ↦ QPlain'0 n) _ _)

@[simp] lemma QPlain'.coneFaceHom_castSucc (n : ℕ) (j : Fin n) :
    (QPlain'.coneFaceHom.{u} n (ULift.up j.castSucc)).down.1 = (j.castSucc, 0) :=
  congrArg Subtype.val (@Fin.lastCases_castSucc n (fun _ ↦ QPlain'0 n) _ _ j)

/-- The boundary-plus-top subcomplex `KPlainSubcomplex n ⊆ nerve (QPlain' n)` of simplices either
contained in `Δ[n] × {1}` or missing some coordinate `k : Fin (n + 1)`. -/
@[expose] def KPlainSubcomplex (n : ℕ) : (nerve (QPlain'.{u} n)).Subcomplex where
  obj m := { s : (nerve (QPlain'.{u} n)).obj m |
    (∀ a, (s.obj a).down.1.2 = 1) ∨ (∃ k : Fin (n + 1), ∀ a, (s.obj a).down.1.1 ≠ k) }
  map f s hs := by
    rcases hs with hR | ⟨k, hk⟩
    · exact Or.inl fun a ↦ hR (f.unop.toOrderHom a)
    · exact Or.inr ⟨k, fun a ↦ hk (f.unop.toOrderHom a)⟩

@[simp] lemma mem_KPlainSubcomplex_iff {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌) :
    s ∈ (KPlainSubcomplex.{u} n).obj (op ⦋d⦌) ↔
      (∀ a, (s.obj a).down.1.2 = 1) ∨ (∃ k : Fin (n + 1), ∀ a, (s.obj a).down.1.1 ≠ k) := Iff.rfl

private lemma plainConeHom_le_iff {n : ℕ} (x y : ULift.{u} (Fin (n + 2))) :
    QPlain.coneHom.{u} n x ≤ QPlain.coneHom.{u} n y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ (QPlain.coneHom n).monotone h⟩
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  rw [ULift.up_le]
  revert h
  refine Fin.lastCases ?_ (fun ix ↦ ?_) x
  · refine Fin.lastCases ?_ (fun iy ↦ ?_) y
    · intro _; exact le_rfl
    · intro h
      have h' : (QPlain.coneHom.{u} n (ULift.up (Fin.last (n + 1)))).down ≤
          (QPlain.coneHom.{u} n (ULift.up iy.castSucc)).down := h
      rw [QPlain.coneHom_last.{u}, QPlain.coneHom_castSucc.{u}] at h'
      have h2 : (1 : Fin 2) ≤ 0 := h'.2
      exact absurd h2 (by decide)
  · refine Fin.lastCases ?_ (fun iy ↦ ?_) y
    · intro _; exact Fin.le_last _
    · intro h
      have h' : (QPlain.coneHom.{u} n (ULift.up ix.castSucc)).down ≤
          (QPlain.coneHom.{u} n (ULift.up iy.castSucc)).down := h
      rw [QPlain.coneHom_castSucc.{u}, QPlain.coneHom_castSucc.{u}] at h'
      exact Fin.castSucc_le_castSucc_iff.mpr h'.1

private lemma plainConeHom_injective (n : ℕ) : Function.Injective (QPlain.coneHom.{u} n) :=
  fun _ _ h ↦ le_antisymm ((plainConeHom_le_iff _ _).1 h.le) ((plainConeHom_le_iff _ _).1 h.ge)

/-- **Star-decomposition gluing for `nerve (QPlain n)`**: a map `nerve (QPlain n) ⟶ C` is uniquely
determined by compatible maps from `nerve (QPlain' n)` and `nerve (ULift (Fin (n + 2)))`. -/
theorem nerveQPlain_glue {n : ℕ} {C : SSet.{u}}
    (σ' : nerve (QPlain'.{u} n) ⟶ C)
    (τ : nerve (ULift.{u} (Fin (n + 2))) ⟶ C)
    (hcompat :
      nerveMap (QPlain'.coneFaceHom.{u} n).monotone.functor ≫ σ' =
        nerveMap (uliftOrderHom.{u} (SimplexCategory.δ (Fin.last n).castSucc)).monotone.functor ≫
          τ) :
    ∃ σ : nerve (QPlain.{u} n) ⟶ C,
      nerveMap (QPlain'.toQ.{u} n).monotone.functor ≫ σ = σ' ∧
      nerveMap (QPlain.coneHom.{u} n).monotone.functor ≫ σ = τ := by
  classical
  let topPt : QPlain.{u} n := ULift.up (Fin.last n, 0)
  let δn := uliftOrderHom.{u} (SimplexCategory.δ (Fin.last n).castSucc)
  let liftQ' {d : ℕ} (s : (nerve (QPlain.{u} n)) _⦋d⦌) (h : topPt ∉ Set.range s.obj) :
      (nerve (QPlain'.{u} n)) _⦋d⦌ :=
    (show Monotone (fun a : Fin (d + 1) ↦
        (ULift.up ⟨(s.obj a).down, fun heq ↦ h ⟨a, ULift.ext heq⟩⟩ : QPlain'.{u} n)) from
      fun _ _ hab ↦ s.monotone hab).functor
  have hmemCone : ∀ {d : ℕ} (s : (nerve (QPlain.{u} n)) _⦋d⦌)
      (_ : topPt ∈ Set.range s.obj) (a : Fin (d + 1)),
      ∃ x : Fin (n + 2), (QPlain.coneHom.{u} n (ULift.up x)).down = (s.obj a).down := by
    intro d s h a
    obtain ⟨a₀, ha₀⟩ := h
    rcases le_total a a₀ with hle | hge
    · have h1 := s.monotone hle; rw [ha₀] at h1
      have h2 : (s.obj a).down.2 = 0 := le_antisymm h1.2 (Fin.zero_le _)
      exact ⟨(s.obj a).down.1.castSucc, by
        rw [QPlain.coneHom_castSucc.{u}]; exact Prod.ext rfl h2.symm⟩
    · have h1 := s.monotone hge; rw [ha₀] at h1
      have h2 : (s.obj a).down.1 = Fin.last n := le_antisymm (Fin.le_last _) h1.1
      rcases Fin.eq_zero_or_eq_succ (s.obj a).down.2 with hz | ⟨j, ho⟩
      · exact ⟨(Fin.last n).castSucc, by
          rw [QPlain.coneHom_castSucc.{u}]; exact Prod.ext h2.symm hz.symm⟩
      · have ho' : (s.obj a).down.2 = 1 := by rw [ho, Fin.eq_zero j]; rfl
        exact ⟨Fin.last (n + 1), by
          rw [QPlain.coneHom_last.{u}]; exact Prod.ext h2.symm ho'.symm⟩
  let liftCone {d : ℕ} (s : (nerve (QPlain.{u} n)) _⦋d⦌) (h : topPt ∈ Set.range s.obj) :
      (nerve (ULift.{u} (Fin (n + 2)))) _⦋d⦌ :=
    (show Monotone (fun a : Fin (d + 1) ↦ ULift.up (hmemCone s h a).choose) from fun a b hab ↦
      (plainConeHom_le_iff _ _).1 (by
        rw [ULift.ext (hmemCone s h a).choose_spec, ULift.ext (hmemCone s h b).choose_spec]
        exact s.monotone hab)).functor
  have hliftCone_eq : ∀ {d : ℕ} (s : (nerve (QPlain.{u} n)) _⦋d⦌)
      (h : topPt ∈ Set.range s.obj),
      (nerveMap (QPlain.coneHom.{u} n).monotone.functor).app (op ⦋d⦌) (liftCone s h) = s := by
    intro d s h
    refine ComposableArrows.ext (fun a ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    exact ULift.ext (hmemCone s h a).choose_spec
  have hliftQ'_eq : ∀ {d : ℕ} (s : (nerve (QPlain.{u} n)) _⦋d⦌)
      (h : topPt ∉ Set.range s.obj),
      (nerveMap (QPlain'.toQ.{u} n).monotone.functor).app (op ⦋d⦌) (liftQ' s h) = s :=
    fun _ _ ↦ ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  have hagree : ∀ {d : ℕ} (s' : (nerve (QPlain'.{u} n)) _⦋d⦌)
      (sc : (nerve (ULift.{u} (Fin (n + 2)))) _⦋d⦌),
      (nerveMap (QPlain'.toQ.{u} n).monotone.functor).app (op ⦋d⦌) s' =
        (nerveMap (QPlain.coneHom.{u} n).monotone.functor).app (op ⦋d⦌) sc →
      σ'.app (op ⦋d⦌) s' = τ.app (op ⦋d⦌) sc := by
    intro d s' sc heq
    have hv : ∀ a, ∃ y : ULift.{u} (Fin (n + 1)),
        δn y = sc.obj a ∧
        (QPlain'.coneFaceHom.{u} n y).down.1 = (QPlain.coneHom.{u} n (sc.obj a)).down := fun a ↦ by
      have hne0 : (QPlain.coneHom.{u} n (sc.obj a)).down ≠ (Fin.last n, 0) := by
        have hobj : (QPlain'.toQ.{u} n (s'.obj a)).down =
            (QPlain.coneHom.{u} n (sc.obj a)).down :=
          congrArg ULift.down (Functor.congr_obj heq a)
        rw [← hobj]; exact (s'.obj a).down.2
      rcases hxa : sc.obj a with ⟨x⟩
      rw [hxa] at hne0
      revert hne0
      refine Fin.lastCases ?_ (fun j ↦ ?_) x
      · intro _
        refine ⟨ULift.up (Fin.last n), ?_, ?_⟩
        · apply congrArg ULift.up
          change (Fin.last n).castSucc.succAbove (Fin.last n) = Fin.last (n + 1)
          rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl
        · rw [QPlain'.coneFaceHom_last.{u}, QPlain.coneHom_last.{u}]
      · intro hne
        have hj : j ≠ Fin.last n := fun h ↦ by
          subst h; exact hne (QPlain.coneHom_castSucc.{u} n (Fin.last n))
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        refine ⟨ULift.up j'.castSucc, ?_, ?_⟩
        · apply congrArg ULift.up
          change (Fin.last n).castSucc.succAbove j'.castSucc = j'.castSucc.castSucc
          rw [Fin.succAbove_of_castSucc_lt _ _
            (Fin.castSucc_lt_castSucc_iff.mpr j'.castSucc_lt_last)]
        · rw [QPlain'.coneFaceHom_castSucc.{u}, QPlain.coneHom_castSucc.{u}]
    let g : Fin (d + 1) → ULift.{u} (Fin (n + 1)) := fun a ↦ (hv a).choose
    have hg1 : ∀ a, δn (g a) = sc.obj a := fun a ↦ (hv a).choose_spec.1
    have hg2 : ∀ a, QPlain'.coneFaceHom.{u} n (g a) = s'.obj a := fun a ↦ by
      apply QPlain'.toQ_injective n
      have hobj : (QPlain'.toQ.{u} n (s'.obj a)).down =
          (QPlain.coneHom.{u} n (sc.obj a)).down :=
        congrArg ULift.down (Functor.congr_obj heq a)
      exact ULift.ext ((hv a).choose_spec.2.trans hobj.symm)
    have hgm : Monotone g := fun a b hab ↦ by
      have h1 : δn (g a) ≤ δn (g b) := by rw [hg1, hg1]; exact sc.monotone hab
      exact (Fin.succAbove_le_succAbove_iff (p := (Fin.last n).castSucc)).1 h1
    let sg : (nerve (ULift.{u} (Fin (n + 1)))) _⦋d⦌ := hgm.functor
    have hs' : (nerveMap (QPlain'.coneFaceHom.{u} n).monotone.functor).app (op ⦋d⦌) sg = s' :=
      ComposableArrows.ext hg2 (fun _ _ ↦ Subsingleton.elim _ _)
    have hsc : (nerveMap δn.monotone.functor).app (op ⦋d⦌) sg = sc :=
      ComposableArrows.ext hg1 (fun _ _ ↦ Subsingleton.elim _ _)
    rw [← hs', ← hsc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hcompat (op ⦋d⦌)) sg
  let appFun : ∀ (m : SimplexCategoryᵒᵖ), (nerve (QPlain.{u} n)).obj m → C.obj m := fun m s ↦
    match m with
    | op ⟨d⟩ =>
      if h : topPt ∈ Set.range s.obj then τ.app (op ⦋d⦌) (liftCone s h)
      else σ'.app (op ⦋d⦌) (liftQ' s h)
  have happ_Q' : ∀ {d : ℕ} (s' : (nerve (QPlain'.{u} n)) _⦋d⦌),
      appFun (op ⦋d⦌) ((nerveMap (QPlain'.toQ.{u} n).monotone.functor).app (op ⦋d⦌) s') =
        σ'.app (op ⦋d⦌) s' := by
    intro d s'
    have hnot : topPt ∉ Set.range
        ((nerveMap (QPlain'.toQ.{u} n).monotone.functor).app (op ⦋d⦌) s').obj := by
      rintro ⟨a, ha⟩; exact (s'.obj a).down.2 (congrArg ULift.down ha)
    dsimp only [appFun]
    split_ifs with h
    · exact False.elim (hnot h)
    · congr 1
  have happ_cone : ∀ {d : ℕ} (sc : (nerve (ULift.{u} (Fin (n + 2)))) _⦋d⦌),
      appFun (op ⦋d⦌) ((nerveMap (QPlain.coneHom.{u} n).monotone.functor).app (op ⦋d⦌) sc) =
        τ.app (op ⦋d⦌) sc := by
    intro d sc
    dsimp only [appFun]
    split_ifs with h
    · congr 1
      refine ComposableArrows.ext (fun a ↦ plainConeHom_injective n ?_)
        (fun _ _ ↦ Subsingleton.elim _ _)
      exact Functor.congr_obj (hliftCone_eq _ h) a
    · exact hagree _ sc (hliftQ'_eq _ h)
  refine ⟨{
    app := fun m ↦ TypeCat.ofHom (appFun m)
    naturality := fun {m k} f ↦ by
      rcases m with ⟨m⟩; rcases k with ⟨k⟩
      induction m using SimplexCategory.rec with | _ dm =>
      induction k using SimplexCategory.rec with | _ dk =>
      ext s
      change appFun (op ⦋dk⦌) ((nerve (QPlain.{u} n)).map f s) =
        C.map f (appFun (op ⦋dm⦌) s)
      by_cases hm : topPt ∈ Set.range s.obj
      · have hs : s = (nerveMap (QPlain.coneHom.{u} n).monotone.functor).app (op ⦋dm⦌)
            (liftCone s hm) := (hliftCone_eq s hm).symm
        have hnat : (nerve (QPlain.{u} n)).map f
            ((nerveMap (QPlain.coneHom.{u} n).monotone.functor).app (op ⦋dm⦌) (liftCone s hm)) =
            (nerveMap (QPlain.coneHom.{u} n).monotone.functor).app (op ⦋dk⦌)
              ((nerve (ULift.{u} (Fin (n + 2)))).map f (liftCone s hm)) :=
          (ConcreteCategory.congr_hom
            ((nerveMap (QPlain.coneHom.{u} n).monotone.functor).naturality f)
            (liftCone s hm)).symm
        conv_lhs => rw [hs, hnat]
        conv_rhs => rw [hs]
        rw [happ_cone, happ_cone]
        simp
      · have hs : s = (nerveMap (QPlain'.toQ.{u} n).monotone.functor).app (op ⦋dm⦌)
            (liftQ' s hm) := (hliftQ'_eq s hm).symm
        have hnat : (nerve (QPlain.{u} n)).map f
            ((nerveMap (QPlain'.toQ.{u} n).monotone.functor).app (op ⦋dm⦌) (liftQ' s hm)) =
            (nerveMap (QPlain'.toQ.{u} n).monotone.functor).app (op ⦋dk⦌)
              ((nerve (QPlain'.{u} n)).map f (liftQ' s hm)) :=
          (ConcreteCategory.congr_hom
            ((nerveMap (QPlain'.toQ.{u} n).monotone.functor).naturality f)
            (liftQ' s hm)).symm
        conv_lhs => rw [hs, hnat]
        conv_rhs => rw [hs]
        rw [happ_Q', happ_Q']
        simp },
    ?_, ?_⟩
  · ext ⟨m⟩ s'
    induction m using SimplexCategory.rec with | _ d =>
    exact happ_Q' s'
  · ext ⟨m⟩ sc
    induction m using SimplexCategory.rec with | _ d =>
    exact happ_cone sc

/-- Gluing maps on `KPlainSubcomplex (m + 1)` from compatible maps on the top face
`nerve (ULift (Fin (m + 2)))` and the `m + 2` coordinate faces `nerve (QPlain m)`. -/
theorem KPlainSubcomplex.glue {m : ℕ} {C : SSet.{u}}
    (fR : nerve (ULift.{u} (Fin (m + 2))) ⟶ C)
    (fFace : ∀ _ : Fin (m + 2), nerve (QPlain.{u} m) ⟶ C)
    (hfR : ∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPlain.{u} m)) _⦋d⦌)
      (sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌),
      (nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf =
        (nerveMap (QPlain.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr →
      (fFace k).app (op ⦋d⦌) sf = fR.app (op ⦋d⦌) sr)
    (hfFace : ∀ (k₁ k₂ : Fin (m + 2)) {d : ℕ} (s₁ s₂ : (nerve (QPlain.{u} m)) _⦋d⦌),
      (nerveMap (QPlain.map.{u} (SimplexCategory.δ k₁)).monotone.functor).app (op ⦋d⦌) s₁ =
        (nerveMap (QPlain.map.{u} (SimplexCategory.δ k₂)).monotone.functor).app (op ⦋d⦌) s₂ →
      (fFace k₁).app (op ⦋d⦌) s₁ = (fFace k₂).app (op ⦋d⦌) s₂) :
    ∃ g : (KPlainSubcomplex.{u} (m + 1) : SSet.{u}) ⟶ C,
      (∀ {d : ℕ} (sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌) (hmem),
        g.app (op ⦋d⦌)
          ⟨(nerveMap (QPlain'.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr, hmem⟩ =
          fR.app (op ⦋d⦌) sr) ∧
      (∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPlain.{u} m)) _⦋d⦌)
        (sq : (nerve (QPlain'.{u} (m + 1))) _⦋d⦌) (hmem),
        (nerveMap (QPlain'.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sq =
          (nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf →
        g.app (op ⦋d⦌) ⟨sq, hmem⟩ = (fFace k).app (op ⦋d⦌) sf) := by
  classical
  let liftR {d : ℕ} (s : (nerve (QPlain'.{u} (m + 1))) _⦋d⦌)
      (_ : ∀ a, (s.obj a).down.1.2 = 1) : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌ :=
    (show Monotone (fun a : Fin (d + 1) ↦ ULift.up (s.obj a).down.1.1) from
      fun _ _ hab ↦ (s.monotone hab).1).functor
  have hliftR_eq : ∀ {d : ℕ} (s : (nerve (QPlain'.{u} (m + 1))) _⦋d⦌)
      (hR : ∀ a, (s.obj a).down.1.2 = 1),
      (nerveMap (QPlain'.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) (liftR s hR) = s := by
    intro d s hR
    refine ComposableArrows.ext (fun a ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    apply QPlain'.toQ_injective (m + 1)
    exact ULift.ext (Prod.ext (by rfl) (by exact (hR a).symm))
  let liftFace {d : ℕ} (s : (nerve (QPlain'.{u} (m + 1))) _⦋d⦌) (k : Fin (m + 2))
      (hk : ∀ a, (s.obj a).down.1.1 ≠ k) : (nerve (QPlain.{u} m)) _⦋d⦌ := by
    let ffun : Fin (d + 1) → QPlain.{u} m := fun a ↦
      ULift.up ((Fin.exists_succAbove_eq (hk a)).choose, (s.obj a).down.1.2)
    have hffun : ∀ a, QPlain.map.{u} (SimplexCategory.δ k) (ffun a) =
        QPlain'.toQ.{u} (m + 1) (s.obj a) := fun a ↦
      ULift.ext (Prod.ext (Fin.exists_succAbove_eq (hk a)).choose_spec rfl)
    have hmono : Monotone ffun := fun a b hab ↦ by
      have h1 : QPlain.map.{u} (SimplexCategory.δ k) (ffun a) ≤
          QPlain.map.{u} (SimplexCategory.δ k) (ffun b) := by
        rw [hffun, hffun]; exact s.monotone hab
      exact ⟨(Fin.succAbove_le_succAbove_iff (p := k)).1 h1.1, h1.2⟩
    exact hmono.functor
  have hliftFace_eq : ∀ {d : ℕ} (s : (nerve (QPlain'.{u} (m + 1))) _⦋d⦌) (k : Fin (m + 2))
      (hk : ∀ a, (s.obj a).down.1.1 ≠ k),
      (nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌)
          (liftFace s k hk) =
        (nerveMap (QPlain'.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) s := by
    intro d s k hk
    refine ComposableArrows.ext (fun a ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    exact ULift.ext (Prod.ext (Fin.exists_succAbove_eq (hk a)).choose_spec rfl)
  let appFun : ∀ (n : SimplexCategoryᵒᵖ), (KPlainSubcomplex.{u} (m + 1)).obj n → C.obj n :=
    fun n ⟨s, hs⟩ ↦
      match n with
      | op ⟨d⟩ =>
        if hR : ∀ a, (s.obj a).down.1.2 = 1 then fR.app (op ⦋d⦌) (liftR s hR)
        else
          have hex : ∃ k : Fin (m + 2), ∀ a, (s.obj a).down.1.1 ≠ k := hs.resolve_left hR
          (fFace hex.choose).app (op ⦋d⦌) (liftFace s hex.choose hex.choose_spec)
  have hR_eval : ∀ {d : ℕ} (sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌) (hmem),
      appFun (op ⦋d⦌)
        ⟨(nerveMap (QPlain'.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr, hmem⟩ =
        fR.app (op ⦋d⦌) sr := by
    intro d sr hmem
    dsimp only [appFun]
    split_ifs with hR
    · congr 1
    · exact False.elim (hR fun a ↦ by dsimp [QPlain'.ofRight]; rfl)
  have hF_eval : ∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPlain.{u} m)) _⦋d⦌)
      (sq : (nerve (QPlain'.{u} (m + 1))) _⦋d⦌) (hmem),
      (nerveMap (QPlain'.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sq =
        (nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf →
      appFun (op ⦋d⦌) ⟨sq, hmem⟩ = (fFace k).app (op ⦋d⦌) sf := by
    intro k d sf sq hmem heq
    dsimp only [appFun]
    split_ifs with hR
    · symm
      refine hfR k sf (liftR sq hR) ?_
      rw [← heq]
      have h1 := hliftR_eq sq hR
      refine ComposableArrows.ext (fun a ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      exact congrArg (QPlain'.toQ.{u} (m + 1)) (Functor.congr_obj h1 a).symm
    · have hex : ∃ k' : Fin (m + 2), ∀ a, (sq.obj a).down.1.1 ≠ k' := hmem.resolve_left hR
      exact hfFace hex.choose k _ sf ((hliftFace_eq sq hex.choose hex.choose_spec).trans heq)
  let g : (KPlainSubcomplex.{u} (m + 1) : SSet.{u}) ⟶ C := {
    app := fun n ↦ TypeCat.ofHom (appFun n)
    naturality := fun {n l} f ↦ by
      rcases n with ⟨n⟩; rcases l with ⟨l⟩
      induction n using SimplexCategory.rec with | _ dn =>
      induction l using SimplexCategory.rec with | _ dl =>
      ext x
      rcases x with ⟨s, hs⟩
      change appFun (op ⦋dl⦌)
          ⟨(nerve (QPlain'.{u} (m + 1))).map f s, (KPlainSubcomplex (m + 1)).map f hs⟩ =
        C.map f (appFun (op ⦋dn⦌) ⟨s, hs⟩)
      rcases hs with hR | ⟨k, hk⟩
      · have h1 := hliftR_eq s hR
        have h2 : (nerve (QPlain'.{u} (m + 1))).map f s =
            (nerveMap (QPlain'.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋dl⦌)
              ((nerve (ULift.{u} (Fin (m + 2)))).map f (liftR s hR)) := by
          conv_lhs => rw [← h1]
          simp
        have hlhs : appFun (op ⦋dl⦌)
            ⟨(nerve (QPlain'.{u} (m + 1))).map f s,
              (KPlainSubcomplex (m + 1)).map f (Or.inl hR)⟩ =
            fR.app (op ⦋dl⦌) ((nerve (ULift.{u} (Fin (m + 2)))).map f (liftR s hR)) := by
          have hm : (nerveMap (QPlain'.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋dl⦌)
              ((nerve (ULift.{u} (Fin (m + 2)))).map f (liftR s hR)) ∈
              (KPlainSubcomplex (m + 1)).obj (op ⦋dl⦌) := by
            rw [← h2]; exact (KPlainSubcomplex (m + 1)).map f (Or.inl hR)
          have hsub : (⟨(nerve (QPlain'.{u} (m + 1))).map f s,
              (KPlainSubcomplex (m + 1)).map f (Or.inl hR)⟩ :
                (KPlainSubcomplex (m + 1)).obj (op ⦋dl⦌)) =
              ⟨_, hm⟩ := Subtype.ext h2
          rw [hsub]; exact hR_eval _ hm
        have hrhs : appFun (op ⦋dn⦌) ⟨s, Or.inl hR⟩ = fR.app (op ⦋dn⦌) (liftR s hR) := by
          have hm : (nerveMap (QPlain'.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋dn⦌)
              (liftR s hR) ∈ (KPlainSubcomplex (m + 1)).obj (op ⦋dn⦌) := by
            rw [h1]; exact Or.inl hR
          have hsub : (⟨s, Or.inl hR⟩ : (KPlainSubcomplex (m + 1)).obj (op ⦋dn⦌)) =
              ⟨_, hm⟩ := Subtype.ext h1.symm
          rw [hsub]; exact hR_eval _ hm
        rw [hlhs, hrhs]; simp
      · have h1 := (hliftFace_eq s k hk).symm
        have h2 : (nerveMap (QPlain'.toQ.{u} (m + 1)).monotone.functor).app (op ⦋dl⦌)
              ((nerve (QPlain'.{u} (m + 1))).map f s) =
            (nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋dl⦌)
              ((nerve (QPlain.{u} m)).map f (liftFace s k hk)) := by
          have hn1 : (nerveMap (QPlain'.toQ.{u} (m + 1)).monotone.functor).app (op ⦋dl⦌)
              ((nerve (QPlain'.{u} (m + 1))).map f s) =
              (nerve (QPlain.{u} (m + 1))).map f
                ((nerveMap (QPlain'.toQ.{u} (m + 1)).monotone.functor).app (op ⦋dn⦌) s) := by
            simp
          rw [hn1, h1]; simp
        rw [hF_eval k ((nerve (QPlain.{u} m)).map f (liftFace s k hk)) _
              ((KPlainSubcomplex (m + 1)).map f (Or.inr ⟨k, hk⟩)) h2,
          hF_eval k (liftFace s k hk) s (Or.inr ⟨k, hk⟩) h1]
        simp }
  exact ⟨g, hR_eval, hF_eval⟩

end QPlainDefs

end SSet
