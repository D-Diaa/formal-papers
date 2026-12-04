module

public import PaperLib.ModelTheory.MultiSorted.ElementaryMap

/-!
# Multi-Sorted Prenex Fragments and Normal-Form Reductions

Extends `PaperLib.ModelTheory.MultiSorted` with bound-variable context weakening and lifting
(`weakenHead`, `weakenAppend`, `liftAppend`, reusing canonical `BVar.inlAppend` and
`BVar.inrAppend` from `PaperLib.ModelTheory.MultiSorted.ElementaryMap`), iterated quantifier
semantics (`realize_alls_iff`, `realize_exs_iff`), strict prenex fragments ($\forall^*$,
$\exists^*$, $\forall\Rightarrow\forall$, $\forall^*\exists^*$, $\exists^*\forall^*$), exact prenex
translations `aiaToAE`/`aiaToEA` over nonempty-sort structures, preservation along language
morphisms `LHom`, a concrete `Bool`-sorted witness, and an empty-sort counterexample demonstrating
sharpness of `[∀ s, Nonempty (M s)]`.

## Main declarations

- `FirstOrder.MSLanguage.BVar.appendEnv`, `MSBoundedFormula.weakenHead`, `weakenAppend`,
  `liftAppend`, `realize_alls_iff`, `realize_exs_iff`.
- `FirstOrder.MSLanguage.MSBoundedFormula.IsPrenexUniversal`, `IsPrenexExistential`, `IsAIA`,
  `IsPrenexAE`, `IsPrenexEA`, and their `DecidablePred` instances.
- `FirstOrder.MSLanguage.MSBoundedFormula.aiaToAE`, `aiaToEA`, `isPrenexAE_aiaToAE`,
  `isPrenexEA_aiaToEA`, `realize_aiaToAE_iff`, `realize_aiaToEA_iff`,
  `MSSentence.ValidOn`, `validOn_aiaToAE_iff`, `validOn_aiaToEA_iff`.
- `FirstOrder.MSLanguage.LHom.isQF_onBoundedFormula_iff`, `onBoundedFormula_isPrenexUniversal`,
  `onBoundedFormula_isPrenexExistential`, `onBoundedFormula_isAIA`, `onBoundedFormula_isPrenexAE`,
  `onBoundedFormula_isPrenexEA`.
- `FirstOrder.MSLanguage.exists_concrete_aia_prenex_witness`,
  `FirstOrder.MSLanguage.exists_aiaToEA_fail_of_empty_sort`.
-/

public section

/- Explicit universe variables parameterize symbol, sort, carrier, and variable universes. -/
universe u v u' v' w w₁ z₁ z₂

namespace FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage
variable {S : Type w}

namespace BVar

/-- Concatenates bound-variable assignments `ys` on `Δ` and `xs` on `Γ` into `Δ ++ Γ`. -/
@[expose] def appendEnv {M : S → Sort*} : ∀ {Δ Γ : List S},
    (∀ ⦃s⦄, BVar Δ s → M s) → (∀ ⦃s⦄, BVar Γ s → M s) →
    ∀ ⦃s⦄, BVar (Δ ++ Γ) s → M s
  | [], _, _, xs, _, v => xs v
  | _ :: _, _, ys, _, _, .zero => ys .zero
  | _ :: _, _, ys, xs, _, .succ v => appendEnv (fun ⦃_⦄ w ↦ ys (.succ w)) xs v

@[simp, grind =] lemma appendEnv_nil {M : S → Sort*} {Γ : List S}
    (ys : ∀ ⦃s⦄, BVar [] s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    appendEnv ys xs = xs := rfl

lemma appendEnv_cons {M : S → Sort*} {s₀ : S} {Δ Γ : List S} (a : M s₀)
    (ys : ∀ ⦃s⦄, BVar Δ s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    appendEnv (cons a ys) xs = cons a (appendEnv ys xs) := by
  funext s v; cases v <;> rfl

@[simp, grind =] lemma appendEnv_inrAppend {M : S → Sort*} {Δ Γ : List S}
    (ys : ∀ ⦃s⦄, BVar Δ s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) {s : S}
    (v : BVar Γ s) :
    appendEnv ys xs (inrAppend Δ v) = xs v := by
  induction Δ with
  | nil => rfl
  | cons _ Δ ih => exact ih (fun ⦃_⦄ w ↦ ys (.succ w))

@[simp, grind =] lemma appendEnv_inlAppend {M : S → Sort*} {Δ Γ : List S}
    (ys : ∀ ⦃s⦄, BVar Δ s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) {s : S}
    (v : BVar Δ s) :
    appendEnv ys xs (inlAppend v) = ys v := by
  induction v with
  | zero => rfl
  | succ _ ih => exact ih (fun ⦃_⦄ w ↦ ys (.succ w))

private lemma eq_cons {M : S → Sort*} {s₀ : S} {Δ : List S}
    (ys : ∀ ⦃s⦄, BVar (s₀ :: Δ) s → M s) :
    ys = cons (ys .zero) (fun ⦃_⦄ w ↦ ys (.succ w)) := by
  funext t u; cases u <;> rfl

end BVar

namespace MSBoundedFormula
variable {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S}
  {α : S → Type z₁} {β : S → Type z₂} {M : S → Type w₁} [L.MSStructure M]

/-- Weakens a bounded formula by inserting an unused innermost bound variable of sort `s`. -/
@[expose] def weakenHead {Γ : List S} (s : S) (φ : L.MSBoundedFormula α Γ) :
    L.MSBoundedFormula α (s :: Γ) :=
  φ.renameBound fun ⦃_⦄ v ↦ v.succ

lemma weakenHead_def {Γ : List S} (s : S) (φ : L.MSBoundedFormula α Γ) :
    φ.weakenHead s = φ.renameBound fun ⦃_⦄ v ↦ v.succ := rfl

@[simp, grind =] lemma realize_weakenHead {Γ : List S} (s : S) (φ : L.MSBoundedFormula α Γ)
    (v : ∀ t, α t → M t) (a : M s) (xs : ∀ ⦃t⦄, BVar Γ t → M t) :
    (φ.weakenHead s).Realize v (BVar.cons a xs) ↔ φ.Realize v xs := by
  simp [weakenHead]

@[grind =] lemma isQF_weakenHead_iff {Γ : List S} (s : S) (φ : L.MSBoundedFormula α Γ) :
    (φ.weakenHead s).IsQF ↔ φ.IsQF :=
  isQF_mapVars_iff _ φ

/-- Weakens a formula in context `Γ` to `Δ ++ Γ` by shifting bound variables past `Δ`. -/
@[expose] def weakenAppend {Γ : List S} (Δ : List S) (φ : L.MSBoundedFormula α Γ) :
    L.MSBoundedFormula α (Δ ++ Γ) :=
  φ.renameBound fun ⦃_⦄ v ↦ BVar.inrAppend Δ v

lemma weakenAppend_def {Γ : List S} (Δ : List S) (φ : L.MSBoundedFormula α Γ) :
    φ.weakenAppend Δ = φ.renameBound fun ⦃_⦄ v ↦ BVar.inrAppend Δ v := rfl

@[simp, grind =] lemma realize_weakenAppend {Δ Γ : List S} (φ : L.MSBoundedFormula α Γ)
    (v : ∀ t, α t → M t) (ys : ∀ ⦃t⦄, BVar Δ t → M t)
    (xs : ∀ ⦃t⦄, BVar Γ t → M t) :
    (φ.weakenAppend Δ).Realize v (BVar.appendEnv ys xs) ↔ φ.Realize v xs := by
  simp [weakenAppend]

@[grind =] lemma isQF_weakenAppend_iff {Δ Γ : List S}
    (φ : L.MSBoundedFormula α Γ) :
    (φ.weakenAppend Δ).IsQF ↔ φ.IsQF :=
  isQF_mapVars_iff _ φ

/-- Lifts a formula in context `Δ` to `Δ ++ Γ` by appending unused outer variables `Γ`. -/
@[expose] def liftAppend {Δ : List S} (Γ : List S) (φ : L.MSBoundedFormula α Δ) :
    L.MSBoundedFormula α (Δ ++ Γ) :=
  φ.renameBound fun ⦃_⦄ v ↦ BVar.inlAppend v

lemma liftAppend_def {Δ : List S} (Γ : List S) (φ : L.MSBoundedFormula α Δ) :
    φ.liftAppend Γ = φ.renameBound fun ⦃_⦄ v ↦ BVar.inlAppend v := rfl

@[simp, grind =] lemma realize_liftAppend {Δ Γ : List S} (φ : L.MSBoundedFormula α Δ)
    (v : ∀ t, α t → M t) (ys : ∀ ⦃t⦄, BVar Δ t → M t)
    (xs : ∀ ⦃t⦄, BVar Γ t → M t) :
    (φ.liftAppend Γ).Realize v (BVar.appendEnv ys xs) ↔ φ.Realize v ys := by
  simp [liftAppend]

@[grind =] lemma isQF_liftAppend_iff {Δ Γ : List S}
    (φ : L.MSBoundedFormula α Δ) :
    (φ.liftAppend Γ).IsQF ↔ φ.IsQF :=
  isQF_mapVars_iff _ φ

/-- Semantics of iterated universal quantification `alls Δ φ`. -/
theorem realize_alls_iff {Δ Γ : List S} (φ : L.MSBoundedFormula α (Δ ++ Γ))
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (alls Δ φ).Realize v xs ↔
      ∀ ys : (∀ ⦃s⦄, BVar Δ s → M s), φ.Realize v (BVar.appendEnv ys xs) := by
  induction Δ with
  | nil => exact ⟨fun h _ ↦ h, fun h ↦ h BVar.elimNil⟩
  | cons s Δ ih =>
    change (alls Δ (φ.all s)).Realize v xs ↔ _
    simp only [ih, realize_all]
    exact ⟨fun h ys ↦ by rw [BVar.eq_cons ys, BVar.appendEnv_cons]; exact h _ _,
      fun h ys a ↦ by rw [← BVar.appendEnv_cons]; exact h (BVar.cons a ys)⟩

/-- Semantics of iterated existential quantification `exs Δ φ`. -/
theorem realize_exs_iff {Δ Γ : List S} (φ : L.MSBoundedFormula α (Δ ++ Γ))
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (exs Δ φ).Realize v xs ↔
      ∃ ys : (∀ ⦃s⦄, BVar Δ s → M s), φ.Realize v (BVar.appendEnv ys xs) := by
  induction Δ with
  | nil => exact ⟨fun h ↦ ⟨BVar.elimNil, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | cons s Δ ih =>
    change (exs Δ (φ.ex s)).Realize v xs ↔ _
    simp only [ih, realize_ex]
    exact ⟨fun ⟨ys, a, h⟩ ↦ ⟨BVar.cons a ys, by rwa [BVar.appendEnv_cons]⟩,
      fun ⟨ys, h⟩ ↦ ⟨_, ys .zero, by
        rwa [← BVar.appendEnv_cons, ← BVar.eq_cons ys]⟩⟩

/-- Strict prenex universal ($\forall^*$) bounded formulas. -/
inductive IsPrenexUniversal : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  | of_isQF {Γ} {φ : L.MSBoundedFormula α Γ} (h : φ.IsQF) : IsPrenexUniversal φ
  | all {Γ} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)} (h : φ.IsPrenexUniversal) :
      IsPrenexUniversal (φ.all s)

/-- Strict prenex existential ($\exists^*$) bounded formulas. -/
inductive IsPrenexExistential : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  | of_isQF {Γ} {φ : L.MSBoundedFormula α Γ} (h : φ.IsQF) : IsPrenexExistential φ
  | ex {Γ} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)} (h : φ.IsPrenexExistential) :
      IsPrenexExistential (φ.ex s)

/-- The $\forall\Rightarrow\forall$ fragment: implications of strict prenex universal formulas. -/
inductive IsAIA {Γ : List S} : L.MSBoundedFormula α Γ → Prop
  | imp {φ₁ φ₂ : L.MSBoundedFormula α Γ} (h₁ : φ₁.IsPrenexUniversal)
      (h₂ : φ₂.IsPrenexUniversal) : IsAIA (φ₁.imp φ₂)

/-- Strict prenex universal-existential ($\forall^*\exists^*$) bounded formulas. -/
inductive IsPrenexAE : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  | of_isPrenexExistential {Γ} {φ : L.MSBoundedFormula α Γ} (h : φ.IsPrenexExistential) :
      IsPrenexAE φ
  | all {Γ} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)} (h : φ.IsPrenexAE) :
      IsPrenexAE (φ.all s)

/-- Strict prenex existential-universal ($\exists^*\forall^*$) bounded formulas. -/
inductive IsPrenexEA : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  | of_isPrenexUniversal {Γ} {φ : L.MSBoundedFormula α Γ} (h : φ.IsPrenexUniversal) :
      IsPrenexEA φ
  | ex {Γ} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)} (h : φ.IsPrenexEA) :
      IsPrenexEA (φ.ex s)

/-- Strips a leading existential quantifier `φ.ex s = ∼(∼φ).all s`, if present. -/
@[expose] def unEx {Γ : List S} :
    L.MSBoundedFormula α Γ → Option (Σ s : S, L.MSBoundedFormula α (s :: Γ))
  | .imp (.all s (.imp φ .falsum)) .falsum => some ⟨s, φ⟩
  | _ => none

lemma unEx_eq_some_iff {Γ : List S} {φ : L.MSBoundedFormula α Γ} {s : S}
    {ψ : L.MSBoundedFormula α (s :: Γ)} :
    unEx φ = some ⟨s, ψ⟩ ↔ φ = MSBoundedFormula.ex s ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  cases φ with
  | imp φ₁ φ₂ => cases φ₂ with
    | falsum => cases φ₁ with
      | all s' θ => cases θ with
        | imp χ₁ χ₂ => cases χ₂ with
          | falsum =>
            simp only [unEx, Option.some.injEq, Sigma.mk.injEq] at h
            rcases h with ⟨rfl, hψ⟩; cases eq_of_heq hψ; rfl
          | _ => simp only [unEx] at h; cases h
        | _ => simp only [unEx] at h; cases h
      | _ => simp only [unEx] at h; cases h
    | _ => simp only [unEx] at h; cases h
  | _ => simp only [unEx] at h; cases h

@[simp, grind =] lemma unEx_ex {Γ : List S} (s : S) (ψ : L.MSBoundedFormula α (s :: Γ)) :
    unEx (MSBoundedFormula.ex s ψ) = some ⟨s, ψ⟩ := rfl

lemma sizeOf_lt_sizeOf_ex {Γ : List S} (s : S) (ψ : L.MSBoundedFormula α (s :: Γ)) :
    sizeOf ψ < sizeOf (MSBoundedFormula.ex s ψ) := by
  have h1 : sizeOf ψ < sizeOf (MSBoundedFormula.imp ψ .falsum) := by
    simp only [MSBoundedFormula.imp.sizeOf_spec]; omega
  have h2 : sizeOf (MSBoundedFormula.imp ψ .falsum) <
      sizeOf (MSBoundedFormula.all s (MSBoundedFormula.imp ψ .falsum)) := by
    simp only [MSBoundedFormula.all.sizeOf_spec]; omega
  have h3 : sizeOf (MSBoundedFormula.all s (MSBoundedFormula.imp ψ .falsum)) <
      sizeOf (MSBoundedFormula.imp
        (MSBoundedFormula.all s (MSBoundedFormula.imp ψ .falsum)) .falsum) := by
    simp only [MSBoundedFormula.imp.sizeOf_spec]; omega
  exact lt_trans h1 (lt_trans h2 h3)

@[simp, grind =] lemma isPrenexUniversal_all_iff {Γ : List S} {s : S}
    {φ : L.MSBoundedFormula α (s :: Γ)} :
    (φ.all s).IsPrenexUniversal ↔ φ.IsPrenexUniversal :=
  ⟨fun h ↦ by
    cases h with
    | of_isQF hq => exact False.elim (not_all_isQF s φ hq)
    | all _ h => exact h, .all s⟩

lemma isPrenexUniversal_of_not_all {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : ∀ s ψ, φ ≠ .all s ψ) : φ.IsPrenexUniversal ↔ φ.IsQF :=
  ⟨fun hu ↦ by
    cases hu with
    | of_isQF hq => exact hq
    | all s _ => exact False.elim (h s _ rfl), .of_isQF⟩

@[simp, grind =] lemma isPrenexExistential_ex_iff {Γ : List S} {s : S}
    {φ : L.MSBoundedFormula α (s :: Γ)} :
    (φ.ex s).IsPrenexExistential ↔ φ.IsPrenexExistential := by
  refine ⟨fun h ↦ ?_, .ex s⟩
  cases h with
  | of_isQF hq => simp at hq
  | ex _ h => exact h

lemma isPrenexExistential_of_unEx_none {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : unEx φ = none) : φ.IsPrenexExistential ↔ φ.IsQF := by
  refine ⟨fun he ↦ ?_, .of_isQF⟩
  cases he with
  | of_isQF hq => exact hq
  | ex s ψ => rw [unEx_eq_some_iff.mpr rfl] at h; cases h

@[simp, grind =] lemma isAIA_imp_iff {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ} :
    (φ₁.imp φ₂).IsAIA ↔ φ₁.IsPrenexUniversal ∧ φ₂.IsPrenexUniversal :=
  ⟨fun h ↦ by cases h with | imp h₁ h₂ => exact ⟨h₁, h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ .imp h₁ h₂⟩

@[simp, grind =] lemma isPrenexAE_all_iff {Γ : List S} {s : S}
    {φ : L.MSBoundedFormula α (s :: Γ)} : (φ.all s).IsPrenexAE ↔ φ.IsPrenexAE :=
  ⟨fun h ↦ by
    cases h with
    | of_isPrenexExistential he => cases he with
      | of_isQF hq => exact False.elim (not_all_isQF s φ hq)
    | all _ h => exact h, .all s⟩

lemma isPrenexAE_of_not_all {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : ∀ s ψ, φ ≠ .all s ψ) : φ.IsPrenexAE ↔ φ.IsPrenexExistential :=
  ⟨fun ha ↦ by
    cases ha with
    | of_isPrenexExistential he => exact he
    | all s _ => exact False.elim (h s _ rfl), .of_isPrenexExistential⟩

@[simp, grind =] lemma isPrenexEA_ex_iff {Γ : List S} {s : S}
    {φ : L.MSBoundedFormula α (s :: Γ)} : (φ.ex s).IsPrenexEA ↔ φ.IsPrenexEA := by
  refine ⟨fun h ↦ ?_, .ex s⟩
  cases h with
  | of_isPrenexUniversal hu =>
    have hq := (isPrenexUniversal_of_not_all fun _ _ h ↦ by cases h).mp hu; simp at hq
  | ex _ h => exact h

lemma isPrenexEA_of_unEx_none {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : unEx φ = none) : φ.IsPrenexEA ↔ φ.IsPrenexUniversal := by
  refine ⟨fun he ↦ ?_, .of_isPrenexUniversal⟩
  cases he with
  | of_isPrenexUniversal hu => exact hu
  | ex s ψ => rw [unEx_eq_some_iff.mpr rfl] at h; cases h

instance instDecidablePredIsQF {Γ : List S} :
    DecidablePred (IsQF (L := L) (α := α) (Γ := Γ)) :=
  fun φ ↦ decidable_of_iff (φ.isQFBool = true) isQF_iff.symm

instance instDecidablePredIsPrenexUniversal {Γ : List S} :
    DecidablePred (IsPrenexUniversal (L := L) (α := α) (Γ := Γ))
  | .all _ φ =>
    let := instDecidablePredIsPrenexUniversal φ
    decidable_of_iff _ isPrenexUniversal_all_iff.symm
  | .falsum => isTrue (.of_isQF rfl)
  | .equal _ _ => isTrue (.of_isQF rfl)
  | .rel _ _ => isTrue (.of_isQF rfl)
  | .imp _ _ =>
    decidable_of_iff _ (isPrenexUniversal_of_not_all fun _ _ h ↦ by cases h).symm

/-- Boolean decision procedure for `IsPrenexExistential`. -/
def isPrenexExistentialBool {Γ : List S} (φ : L.MSBoundedFormula α Γ) : Bool :=
  match h : unEx φ with
  | none => φ.isQFBool
  | some ⟨s, ψ⟩ =>
    have _hlt : sizeOf ψ < sizeOf φ := unEx_eq_some_iff.mp h ▸ sizeOf_lt_sizeOf_ex s ψ
    ψ.isPrenexExistentialBool
termination_by sizeOf φ

lemma isPrenexExistentialBool_eq_true_iff {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    φ.isPrenexExistentialBool = true ↔ φ.IsPrenexExistential := by
  rw [isPrenexExistentialBool]
  split
  · rename_i h; rw [isPrenexExistential_of_unEx_none h, isQF_iff]
  · rename_i s ψ h
    have heq := unEx_eq_some_iff.mp h
    have _hlt : sizeOf ψ < sizeOf φ := heq ▸ sizeOf_lt_sizeOf_ex s ψ
    rw [isPrenexExistentialBool_eq_true_iff ψ, heq, isPrenexExistential_ex_iff]
termination_by sizeOf φ

instance instDecidablePredIsPrenexExistential {Γ : List S} :
    DecidablePred (IsPrenexExistential (L := L) (α := α) (Γ := Γ)) :=
  fun φ ↦ decidable_of_iff (φ.isPrenexExistentialBool = true)
    (isPrenexExistentialBool_eq_true_iff φ)

instance instDecidablePredIsAIA {Γ : List S} :
    DecidablePred (IsAIA (L := L) (α := α) (Γ := Γ))
  | .imp _ _ => decidable_of_iff _ isAIA_imp_iff.symm
  | .falsum | .equal _ _ | .rel _ _ | .all _ _ => isFalse fun h ↦ nomatch h

instance instDecidablePredIsPrenexAE {Γ : List S} :
    DecidablePred (IsPrenexAE (L := L) (α := α) (Γ := Γ))
  | .all _ φ =>
    let := instDecidablePredIsPrenexAE φ
    decidable_of_iff _ isPrenexAE_all_iff.symm
  | .falsum => isTrue (.of_isPrenexExistential (.of_isQF rfl))
  | .equal _ _ => isTrue (.of_isPrenexExistential (.of_isQF rfl))
  | .rel _ _ => isTrue (.of_isPrenexExistential (.of_isQF rfl))
  | .imp _ _ =>
    decidable_of_iff _ (isPrenexAE_of_not_all fun _ _ h ↦ by cases h).symm

/-- Boolean decision procedure for `IsPrenexEA`. -/
def isPrenexEABool {Γ : List S} (φ : L.MSBoundedFormula α Γ) : Bool :=
  match h : unEx φ with
  | none => decide φ.IsPrenexUniversal
  | some ⟨s, ψ⟩ =>
    have _hlt : sizeOf ψ < sizeOf φ := unEx_eq_some_iff.mp h ▸ sizeOf_lt_sizeOf_ex s ψ
    ψ.isPrenexEABool
termination_by sizeOf φ

lemma isPrenexEABool_eq_true_iff {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    φ.isPrenexEABool = true ↔ φ.IsPrenexEA := by
  rw [isPrenexEABool]
  split
  · rename_i h; rw [isPrenexEA_of_unEx_none h, decide_eq_true_eq]
  · rename_i s ψ h
    have heq := unEx_eq_some_iff.mp h
    have _hlt : sizeOf ψ < sizeOf φ := heq ▸ sizeOf_lt_sizeOf_ex s ψ
    rw [isPrenexEABool_eq_true_iff ψ, heq, isPrenexEA_ex_iff]
termination_by sizeOf φ

instance instDecidablePredIsPrenexEA {Γ : List S} :
    DecidablePred (IsPrenexEA (L := L) (α := α) (Γ := Γ)) :=
  fun φ ↦ decidable_of_iff (φ.isPrenexEABool = true) (isPrenexEABool_eq_true_iff φ)

/-- Inclusions into `IsUniversal`, `IsExistential`, `IsUniversalExistential`, and preservation
under iterated quantifiers `alls`/`exs`. -/
theorem IsPrenexUniversal.isUniversal {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPrenexUniversal) : φ.IsUniversal := by
  induction h with | of_isQF hq => exact .of_isQF hq | all s _ ih => exact .all s ih

theorem IsPrenexExistential.isExistential {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPrenexExistential) : φ.IsExistential := by
  induction h with | of_isQF hq => exact .of_isQF hq | ex s _ ih => exact .ex s ih

theorem IsPrenexAE.isUniversalExistential {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPrenexAE) : φ.IsUniversalExistential := by
  induction h with
  | of_isPrenexExistential he => exact .of_isExistential he.isExistential
  | all s _ ih => exact .all s ih

theorem isPrenexUniversal_alls {Δ Γ : List S} {φ : L.MSBoundedFormula α (Δ ++ Γ)}
    (h : φ.IsPrenexUniversal) : (alls Δ φ).IsPrenexUniversal := by
  induction Δ with | nil => exact h | cons s _ ih => exact ih (.all s h)

theorem isPrenexExistential_exs {Δ Γ : List S} {φ : L.MSBoundedFormula α (Δ ++ Γ)}
    (h : φ.IsPrenexExistential) : (exs Δ φ).IsPrenexExistential := by
  induction Δ with | nil => exact h | cons s _ ih => exact ih (.ex s h)

theorem isPrenexAE_alls {Δ Γ : List S} {φ : L.MSBoundedFormula α (Δ ++ Γ)}
    (h : φ.IsPrenexAE) : (alls Δ φ).IsPrenexAE := by
  induction Δ with | nil => exact h | cons s _ ih => exact ih (.all s h)

theorem isPrenexEA_exs {Δ Γ : List S} {φ : L.MSBoundedFormula α (Δ ++ Γ)}
    (h : φ.IsPrenexEA) : (exs Δ φ).IsPrenexEA := by
  induction Δ with | nil => exact h | cons s _ ih => exact ih (.ex s h)

lemma IsPrenexUniversal.mapVars {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s)
    {φ : L.MSBoundedFormula α Γ} (h : φ.IsPrenexUniversal) :
    (φ.mapVars g).IsPrenexUniversal := by
  induction h generalizing Δ with
  | of_isQF hq => exact .of_isQF (hq.mapVars g)
  | all s _ ih => exact .all s (ih (BVar.liftVarMap g))

lemma IsPrenexUniversal.weakenHead {Γ : List S} (s : S) {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPrenexUniversal) : (φ.weakenHead s).IsPrenexUniversal :=
  h.mapVars _

lemma IsPrenexUniversal.weakenAppend {Γ : List S} (Δ : List S) {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPrenexUniversal) : (φ.weakenAppend Δ).IsPrenexUniversal :=
  h.mapVars _

lemma IsPrenexUniversal.liftAppend {Δ : List S} (Γ : List S) {φ : L.MSBoundedFormula α Δ}
    (h : φ.IsPrenexUniversal) : (φ.liftAppend Γ).IsPrenexUniversal :=
  h.mapVars _

/-- Pulls leading universal quantifiers from the antecedent of `φ₁ ⟹ φ₂` outward as existentials. -/
@[expose] def impAllLeftToEx : ∀ {Γ : List S},
    L.MSBoundedFormula α Γ → L.MSBoundedFormula α Γ → L.MSBoundedFormula α Γ
  | _, .all s φ₁, φ₂ => (impAllLeftToEx φ₁ (φ₂.weakenHead s)).ex s
  | _, φ₁, φ₂ => φ₁.imp φ₂

/-- Pulls leading universal quantifiers from the consequent of `φ₁ ⟹ φ₂` outward as universals. -/
@[expose] def impAllRightToAll : ∀ {Γ : List S},
    L.MSBoundedFormula α Γ → L.MSBoundedFormula α Γ → L.MSBoundedFormula α Γ
  | _, φ₁, .all s φ₂ => (impAllRightToAll (φ₁.weakenHead s) φ₂).all s
  | _, φ₁, φ₂ => φ₁.imp φ₂

/-- Converts an implication `φ₁ ⟹ φ₂` of universal formulas to a strict `∀* ∃*` prenex formula. -/
@[expose] def impToAE : ∀ {Γ : List S},
    L.MSBoundedFormula α Γ → L.MSBoundedFormula α Γ → L.MSBoundedFormula α Γ
  | _, φ₁, .all s φ₂ => (impToAE (φ₁.weakenHead s) φ₂).all s
  | _, φ₁, φ₂ => impAllLeftToEx φ₁ φ₂

/-- Converts an implication `φ₁ ⟹ φ₂` of universal formulas to a strict `∃* ∀*` prenex formula. -/
@[expose] def impToEA : ∀ {Γ : List S},
    L.MSBoundedFormula α Γ → L.MSBoundedFormula α Γ → L.MSBoundedFormula α Γ
  | _, .all s φ₁, φ₂ => (impToEA φ₁ (φ₂.weakenHead s)).ex s
  | _, φ₁, φ₂ => impAllRightToAll φ₁ φ₂

/-- Translates a `∀ ⇒ ∀` formula into an equivalent strict `∀* ∃*` prenex formula. -/
@[expose] def aiaToAE {Γ : List S} : L.MSBoundedFormula α Γ → L.MSBoundedFormula α Γ
  | .imp φ₁ φ₂ => impToAE φ₁ φ₂
  | φ => φ

/-- Translates a `∀ ⇒ ∀` formula into an equivalent strict `∃* ∀*` prenex formula. -/
@[expose] def aiaToEA {Γ : List S} : L.MSBoundedFormula α Γ → L.MSBoundedFormula α Γ
  | .imp φ₁ φ₂ => impToEA φ₁ φ₂
  | φ => φ

@[simp, grind =] lemma impAllLeftToEx_all {Γ : List S} (s : S)
    (φ₁ : L.MSBoundedFormula α (s :: Γ)) (φ₂ : L.MSBoundedFormula α Γ) :
    impAllLeftToEx (φ₁.all s) φ₂ = (impAllLeftToEx φ₁ (φ₂.weakenHead s)).ex s := rfl

lemma impAllLeftToEx_of_not_all {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
    (h : ∀ s ψ, φ₁ ≠ .all s ψ) : impAllLeftToEx φ₁ φ₂ = φ₁.imp φ₂ := by
  cases φ₁ with | all s ψ => exact False.elim (h s ψ rfl) | _ => rfl

@[simp, grind =] lemma impAllRightToAll_all {Γ : List S} (φ₁ : L.MSBoundedFormula α Γ) (s : S)
    (φ₂ : L.MSBoundedFormula α (s :: Γ)) :
    impAllRightToAll φ₁ (φ₂.all s) = (impAllRightToAll (φ₁.weakenHead s) φ₂).all s := rfl

lemma impAllRightToAll_of_not_all {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
    (h : ∀ s ψ, φ₂ ≠ .all s ψ) : impAllRightToAll φ₁ φ₂ = φ₁.imp φ₂ := by
  cases φ₂ with | all s ψ => exact False.elim (h s ψ rfl) | _ => rfl

@[simp, grind =] lemma impToAE_all {Γ : List S} (φ₁ : L.MSBoundedFormula α Γ) (s : S)
    (φ₂ : L.MSBoundedFormula α (s :: Γ)) :
    impToAE φ₁ (φ₂.all s) = (impToAE (φ₁.weakenHead s) φ₂).all s := rfl

lemma impToAE_of_not_all {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
    (h : ∀ s ψ, φ₂ ≠ .all s ψ) : impToAE φ₁ φ₂ = impAllLeftToEx φ₁ φ₂ := by
  cases φ₂ with | all s ψ => exact False.elim (h s ψ rfl) | _ => rfl

@[simp, grind =] lemma impToEA_all {Γ : List S} (s : S)
    (φ₁ : L.MSBoundedFormula α (s :: Γ)) (φ₂ : L.MSBoundedFormula α Γ) :
    impToEA (φ₁.all s) φ₂ = (impToEA φ₁ (φ₂.weakenHead s)).ex s := rfl

lemma impToEA_of_not_all {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
    (h : ∀ s ψ, φ₁ ≠ .all s ψ) : impToEA φ₁ φ₂ = impAllRightToAll φ₁ φ₂ := by
  cases φ₁ with | all s ψ => exact False.elim (h s ψ rfl) | _ => rfl

@[simp, grind =] lemma aiaToAE_imp {Γ : List S} (φ₁ φ₂ : L.MSBoundedFormula α Γ) :
    (φ₁.imp φ₂).aiaToAE = impToAE φ₁ φ₂ := rfl

lemma aiaToAE_of_not_imp {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : ∀ φ₁ φ₂ : L.MSBoundedFormula α Γ, φ ≠ φ₁.imp φ₂) : φ.aiaToAE = φ := by
  cases φ with | imp φ₁ φ₂ => exact False.elim (h φ₁ φ₂ rfl) | _ => rfl

@[simp, grind =] lemma aiaToEA_imp {Γ : List S} (φ₁ φ₂ : L.MSBoundedFormula α Γ) :
    (φ₁.imp φ₂).aiaToEA = impToEA φ₁ φ₂ := rfl

lemma aiaToEA_of_not_imp {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : ∀ φ₁ φ₂ : L.MSBoundedFormula α Γ, φ ≠ φ₁.imp φ₂) : φ.aiaToEA = φ := by
  cases φ with | imp φ₁ φ₂ => exact False.elim (h φ₁ φ₂ rfl) | _ => rfl

private lemma isQF_imp_of_isQF {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
    (h₁ : φ₁.IsQF) (h₂ : φ₂.IsQF) : (φ₁.imp φ₂).IsQF := by
  simp only [isQF_iff, isQFBool_imp, Bool.and_eq_true]; exact ⟨h₁, h₂⟩

private lemma isPrenexExistential_impAllLeftToEx {Γ : List S}
    {φ₁ φ₂ : L.MSBoundedFormula α Γ}
    (h₁ : φ₁.IsPrenexUniversal) (h₂ : φ₂.IsQF) :
    (impAllLeftToEx φ₁ φ₂).IsPrenexExistential := by
  induction φ₁ with
  | all s _ ih =>
    exact .ex s (ih (isPrenexUniversal_all_iff.mp h₁) ((isQF_weakenHead_iff s φ₂).mpr h₂))
  | falsum | equal _ _ | rel _ _ | imp _ _ =>
    exact .of_isQF (isQF_imp_of_isQF
      ((isPrenexUniversal_of_not_all fun _ _ h ↦ by cases h).mp h₁) h₂)

private lemma isPrenexUniversal_impAllRightToAll {Γ : List S}
    {φ₁ φ₂ : L.MSBoundedFormula α Γ}
    (h₁ : φ₁.IsQF) (h₂ : φ₂.IsPrenexUniversal) :
    (impAllRightToAll φ₁ φ₂).IsPrenexUniversal := by
  induction φ₂ with
  | all s _ ih =>
    exact .all s (ih ((isQF_weakenHead_iff s φ₁).mpr h₁) (isPrenexUniversal_all_iff.mp h₂))
  | falsum | equal _ _ | rel _ _ | imp _ _ =>
    exact .of_isQF (isQF_imp_of_isQF h₁
      ((isPrenexUniversal_of_not_all fun _ _ h ↦ by cases h).mp h₂))

/-- `aiaToAE` maps every $\forall\Rightarrow\forall$ formula to $\forall^*\exists^*$. -/
theorem isPrenexAE_aiaToAE {Γ : List S} {φ : L.MSBoundedFormula α Γ} (h : φ.IsAIA) :
    φ.aiaToAE.IsPrenexAE := by
  rcases h with @⟨φ₁, φ₂, h₁, h₂⟩; change (impToAE φ₁ φ₂).IsPrenexAE
  induction φ₂ with
  | all s _ ih => exact .all s (ih (h₁.weakenHead s) (isPrenexUniversal_all_iff.mp h₂))
  | falsum | equal _ _ | rel _ _ | imp _ _ =>
    exact .of_isPrenexExistential (isPrenexExistential_impAllLeftToEx h₁
      ((isPrenexUniversal_of_not_all fun _ _ h ↦ by cases h).mp h₂))

/-- `aiaToEA` maps every $\forall\Rightarrow\forall$ formula to $\exists^*\forall^*$. -/
theorem isPrenexEA_aiaToEA {Γ : List S} {φ : L.MSBoundedFormula α Γ} (h : φ.IsAIA) :
    φ.aiaToEA.IsPrenexEA := by
  rcases h with @⟨φ₁, φ₂, h₁, h₂⟩; change (impToEA φ₁ φ₂).IsPrenexEA
  induction φ₁ with
  | all s _ ih => exact .ex s (ih (isPrenexUniversal_all_iff.mp h₁) (h₂.weakenHead s))
  | falsum | equal _ _ | rel _ _ | imp _ _ =>
    exact .of_isPrenexUniversal (isPrenexUniversal_impAllRightToAll
      ((isPrenexUniversal_of_not_all fun _ _ h ↦ by cases h).mp h₁) h₂)

private lemma exists_imp_iff_forall_imp {ι : Type*} [Nonempty ι] {P : ι → Prop} {Q : Prop} :
    (∃ a : ι, P a → Q) ↔ ((∀ a : ι, P a) → Q) := by
  refine ⟨fun ⟨a, ha⟩ hP ↦ ha (hP a), fun h ↦ ?_⟩
  by_cases hP : ∀ a : ι, P a
  · obtain ⟨a⟩ := ‹Nonempty ι›; exact ⟨a, fun _ ↦ h hP⟩
  · push Not at hP; obtain ⟨a, ha⟩ := hP; exact ⟨a, fun hPa ↦ False.elim (ha hPa)⟩

private lemma realize_impAllLeftToEx [∀ s, Nonempty (M s)] {Γ : List S}
    (φ₁ φ₂ : L.MSBoundedFormula α Γ) (v : ∀ s, α s → M s)
    (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (impAllLeftToEx φ₁ φ₂).Realize v xs ↔ (φ₁.Realize v xs → φ₂.Realize v xs) := by
  induction φ₁ with
  | all s _ ih =>
    simp only [impAllLeftToEx, realize_ex, ih, realize_weakenHead, realize_all]
    exact exists_imp_iff_forall_imp
  | _ => rfl

private lemma realize_impAllRightToAll {Γ : List S} (φ₁ φ₂ : L.MSBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (impAllRightToAll φ₁ φ₂).Realize v xs ↔
      (φ₁.Realize v xs → φ₂.Realize v xs) := by
  induction φ₂ with
  | all s _ ih =>
    simp only [impAllRightToAll, realize_all, ih, realize_weakenHead]
    exact ⟨fun h h₁ a ↦ h a h₁, fun h a h₁ ↦ h h₁ a⟩
  | _ => rfl

/-- Over any nonempty-sort structure, `aiaToAE φ` and `aiaToEA φ` are equivalent to `φ`. -/
theorem realize_aiaToAE_iff [∀ s, Nonempty (M s)] {Γ : List S} (φ : L.MSBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.aiaToAE.Realize v xs ↔ φ.Realize v xs := by
  cases φ with
  | imp φ₁ φ₂ =>
    change (impToAE φ₁ φ₂).Realize v xs ↔ (φ₁.Realize v xs → φ₂.Realize v xs)
    induction φ₂ with
    | all s _ ih =>
      simp only [impToAE, realize_all, ih, realize_weakenHead]
      exact ⟨fun h h₁ a ↦ h a h₁, fun h a h₁ ↦ h h₁ a⟩
    | _ => exact realize_impAllLeftToEx φ₁ _ v xs
  | _ => rfl

theorem realize_aiaToEA_iff [∀ s, Nonempty (M s)] {Γ : List S} (φ : L.MSBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.aiaToEA.Realize v xs ↔ φ.Realize v xs := by
  cases φ with
  | imp φ₁ φ₂ =>
    change (impToEA φ₁ φ₂).Realize v xs ↔ (φ₁.Realize v xs → φ₂.Realize v xs)
    induction φ₁ with
    | all s _ ih =>
      simp only [impToEA, realize_ex, ih, realize_weakenHead, realize_all]
      exact exists_imp_iff_forall_imp
    | _ => exact realize_impAllRightToAll _ φ₂ v xs
  | _ => rfl

end MSBoundedFormula

/-- Sentence-level satisfaction equivalence for `aiaToAE` and `aiaToEA` over nonempty sorts. -/
theorem MSSentence.realize_aiaToAE_iff {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] [∀ s, Nonempty (M s)] (φ : L.MSSentence) : M ⊨ φ.aiaToAE ↔ M ⊨ φ :=
  MSBoundedFormula.realize_aiaToAE_iff φ _ _

theorem MSSentence.realize_aiaToEA_iff {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] [∀ s, Nonempty (M s)] (φ : L.MSSentence) : M ⊨ φ.aiaToEA ↔ M ⊨ φ :=
  MSBoundedFormula.realize_aiaToEA_iff φ _ _

/-- Validity of a sentence `φ` over a class `K` of multi-sorted `L`-structures. -/
@[expose] def MSSentence.ValidOn {L : MSLanguage.{u, v, w} S}
    (K : Set (Σ M : S → Type w₁, L.MSStructure M)) (φ : L.MSSentence) : Prop :=
  ∀ M ∈ K, @MSSentence.Realize _ L M.1 M.2 φ

lemma MSSentence.validOn_def {L : MSLanguage.{u, v, w} S}
    (K : Set (Σ M : S → Type w₁, L.MSStructure M)) (φ : L.MSSentence) :
    φ.ValidOn K ↔ ∀ M ∈ K, @MSSentence.Realize _ L M.1 M.2 φ := Iff.rfl

lemma validOn_aiaToAE_iff {L : MSLanguage.{u, v, w} S}
    {K : Set (Σ M : S → Type w₁, L.MSStructure M)} (hK : ∀ M ∈ K, ∀ s, Nonempty (M.1 s))
    (φ : L.MSSentence) : MSSentence.ValidOn K φ.aiaToAE ↔ φ.ValidOn K :=
  forall₂_congr fun M hM ↦ @MSSentence.realize_aiaToAE_iff S L M.1 M.2 (hK M hM) φ

lemma validOn_aiaToEA_iff {L : MSLanguage.{u, v, w} S}
    {K : Set (Σ M : S → Type w₁, L.MSStructure M)} (hK : ∀ M ∈ K, ∀ s, Nonempty (M.1 s))
    (φ : L.MSSentence) : MSSentence.ValidOn K φ.aiaToEA ↔ φ.ValidOn K :=
  forall₂_congr fun M hM ↦ @MSSentence.realize_aiaToEA_iff S L M.1 M.2 (hK M hM) φ

namespace LHom
variable {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S} {α : S → Type z₁}

@[simp, grind =] lemma onBoundedFormula_ex (ϕ : L →ᴸ L') {Γ : List S} (s : S)
    (φ : L.MSBoundedFormula α (s :: Γ)) :
    ϕ.onBoundedFormula (φ.ex s) = (ϕ.onBoundedFormula φ).ex s := rfl

@[simp, grind =] lemma isQFBool_onBoundedFormula (ϕ : L →ᴸ L') {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) : (ϕ.onBoundedFormula φ).isQFBool = φ.isQFBool := by
  induction φ with | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂] | _ => rfl

/-- Language morphisms preserve quantifier-free and strict prenex formula classes. -/
@[grind =] theorem isQF_onBoundedFormula_iff (ϕ : L →ᴸ L') {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) : (ϕ.onBoundedFormula φ).IsQF ↔ φ.IsQF := by
  simp [MSBoundedFormula.isQF_iff]

theorem onBoundedFormula_isPrenexUniversal (ϕ : L →ᴸ L') {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (h : φ.IsPrenexUniversal) :
    (ϕ.onBoundedFormula φ).IsPrenexUniversal := by
  induction h with
  | of_isQF hq => exact .of_isQF ((ϕ.isQF_onBoundedFormula_iff _).mpr hq)
  | all s _ ih => exact .all s ih

theorem onBoundedFormula_isPrenexExistential (ϕ : L →ᴸ L') {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (h : φ.IsPrenexExistential) :
    (ϕ.onBoundedFormula φ).IsPrenexExistential := by
  induction h with
  | of_isQF hq => exact .of_isQF ((ϕ.isQF_onBoundedFormula_iff _).mpr hq)
  | ex s _ ih => exact .ex s ih

theorem onBoundedFormula_isAIA (ϕ : L →ᴸ L') {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsAIA) : (ϕ.onBoundedFormula φ).IsAIA := by
  rcases h with ⟨h₁, h₂⟩
  exact .imp (ϕ.onBoundedFormula_isPrenexUniversal h₁)
    (ϕ.onBoundedFormula_isPrenexUniversal h₂)

theorem onBoundedFormula_isPrenexAE (ϕ : L →ᴸ L') {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPrenexAE) : (ϕ.onBoundedFormula φ).IsPrenexAE := by
  induction h with
  | of_isPrenexExistential he =>
    exact .of_isPrenexExistential (ϕ.onBoundedFormula_isPrenexExistential he)
  | all s _ ih => exact .all s ih

theorem onBoundedFormula_isPrenexEA (ϕ : L →ᴸ L') {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPrenexEA) : (ϕ.onBoundedFormula φ).IsPrenexEA := by
  induction h with
  | of_isPrenexUniversal hu =>
    exact .of_isPrenexUniversal (ϕ.onBoundedFormula_isPrenexUniversal hu)
  | ex s _ ih => exact .ex s ih

end LHom

/-- Non-vacuity witness on `MSLanguage.empty Bool`: concrete $\forall\Rightarrow\forall$ sentence
with explicit `aiaToAE` and `aiaToEA` evaluations. -/
theorem exists_concrete_aia_prenex_witness :
    let L := MSLanguage.empty.{0, 0, 0} Bool
    let x₀ : L.MSTerm (fun t ↦ Empty ⊕ BVar [false] t) false := .var (.inr .zero)
    let y₀ : L.MSTerm (fun t ↦ Empty ⊕ BVar [true] t) true := .var (.inr .zero)
    let φ : L.MSSentence := ((x₀ =' x₀).all false).imp ((y₀ =' y₀).all true)
    φ.IsAIA ∧ φ.aiaToAE.IsPrenexAE ∧ φ.aiaToEA.IsPrenexEA ∧
      φ.aiaToAE =
        ((((.var (.inr .zero) =' .var (.inr .zero)).imp
          (.var (.inr (.succ .zero)) =' .var (.inr (.succ .zero)))).ex false).all true) ∧
      φ.aiaToEA =
        ((((.var (.inr (.succ .zero)) =' .var (.inr (.succ .zero))).imp
          (.var (.inr .zero) =' .var (.inr .zero))).all true).ex false) := by
  intro L x₀ y₀ φ
  have hAIA : φ.IsAIA := .imp (.all false (.of_isQF rfl)) (.all true (.of_isQF rfl))
  exact ⟨hAIA, MSBoundedFormula.isPrenexAE_aiaToAE hAIA, MSBoundedFormula.isPrenexEA_aiaToEA hAIA,
    rfl, rfl⟩

/-- Empty-sort sharpness counterexample: on `MSLanguage.empty Bool` with `M false = PEmpty` and
`M true = PUnit`, `(∀ false, ⊥) ⟹ (∀ true, y = y)` holds while both `aiaToAE` and `aiaToEA`
fail, proving `[∀ s, Nonempty (M s)]` cannot be dropped. -/
theorem exists_aiaToEA_fail_of_empty_sort :
    ∃ (M : Bool → Type) (s : (MSLanguage.empty.{0, 0, 0} Bool).MSStructure M)
      (φ : (MSLanguage.empty.{0, 0, 0} Bool).MSSentence),
      φ.IsAIA ∧ @MSSentence.Realize _ _ M s φ ∧
      ¬ @MSSentence.Realize _ _ M s φ.aiaToAE ∧ ¬ @MSSentence.Realize _ _ M s φ.aiaToEA := by
  let M : Bool → Type := fun b ↦ if b then PUnit else PEmpty
  let st : (MSLanguage.empty.{0, 0, 0} Bool).MSStructure M :=
    ⟨fun f ↦ f.elim, fun R ↦ R.elim⟩
  let y₀ : (MSLanguage.empty.{0, 0, 0} Bool).MSTerm (fun t ↦ Empty ⊕ BVar [true] t) true :=
    .var (.inr .zero)
  let φ : (MSLanguage.empty.{0, 0, 0} Bool).MSSentence :=
    (MSBoundedFormula.falsum.all false).imp ((y₀ =' y₀).all true)
  refine ⟨M, st, φ, .imp (.all false (.of_isQF rfl)) (.all true (.of_isQF rfl)),
    fun _ _ ↦ rfl, ?_, ?_⟩
  · intro h
    change ((((MSBoundedFormula.falsum.imp ((y₀ =' y₀).weakenHead false)).ex false).all
      true)).Realize (fun _ ↦ Empty.elim) BVar.elimNil at h
    rw [MSBoundedFormula.realize_all] at h
    have h1 := h PUnit.unit
    rw [MSBoundedFormula.realize_ex] at h1
    rcases h1 with ⟨a, _⟩; exact a.elim
  · intro h
    change (((MSBoundedFormula.falsum.impAllRightToAll
      (((y₀ =' y₀).all true).weakenHead false)).ex false)).Realize (fun _ ↦ Empty.elim)
      BVar.elimNil at h
    rw [MSBoundedFormula.realize_ex] at h
    rcases h with ⟨a, _⟩; exact a.elim

end FirstOrder.MSLanguage
