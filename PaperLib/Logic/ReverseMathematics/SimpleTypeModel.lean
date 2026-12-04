module

public import PaperLib.Computability.TypeTheory.SimpleType
public import PaperLib.Logic.ReverseMathematics.HenkinHierarchy
public import PaperLib.Logic.ReverseMathematics.WeakArithmeticPrinciples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Full Second-Order Arithmetic and Simple-Type Models for Higher-Order Reverse Mathematics

This module formalizes full second-order $\mathcal{L}_2^{\mathrm{exp}}$ syntax and general
applicative finite-type models (`TypeStructure`) over arbitrary `ExpArith` carriers for higher-order
Reverse Mathematics ($\mathsf{RCA}_0^\omega$, $\mathsf{ACA}_0^\omega$, $\mathsf{Z}_2^\omega$):
- full second-order formulas `L2FullFormula` extending `L2Formula` with second-order universal
  quantification `L2FullFormula.allSet`, Tarskian satisfaction `L2FullFormula.Holds`, the syntactic
  embedding `L2Formula.toFull` with `L2Formula.holds_toFull_iff`, and full second-order
  comprehension `ModelsZ2` (`ModelsZ2.modelsACA0`, `modelsZ2_nat_univ`, `not_modelsZ2_nat_empty`);
- applicative type structures `TypeStructure` over `SimpleType` (reused from
  `PaperLib.Computability.TypeTheory.SimpleType` with scoped arrow notation `⇒`) and an
  arbitrary `ExpArith` ground carrier `natCarrier`, shipped with `ofNat`, `toNat`, `evalNat`,
  `evalNat1`, `evalApp2`, `evalApp2Fun`, `TypeStructure.omegaModel`, and `TypeStructure.IsBinSeq`;
- modular higher-order axioms on `TypeStructure`: `HasCombinators`, `HasArithOps` (type-$0$
  `natRec0`), `ModelsQFIA`, `ModelsQFAC10`, `ModelsQFAC01`, `IsRCA0Omega` with
  `IsRCA0Omega.modelsRCA0`, `IsKleeneExists2On`, `ModelsExists2`, `ModelsMu0`, `ModelsMu`,
  `IsACA0Omega`, `IsZ2Omega`, `ModelsWKL`, `ModelsMUC`, `ModelsCInj`, `ModelsCBij`, `ModelsCEnum`;
- the canonical full model `TypeStructure.full`, `TypeStructure.toHenkinHierarchy` when
  `M.natCarrier = ℕ` (`toHenkinHierarchy_full`), and evaluations on `TypeStructure.full`.

## Main declarations

- `L2FullFormula`, `L2FullFormula.Holds`, `L2FullFormula.not`, `L2FullFormula.top`,
  `L2FullFormula.or`, `L2FullFormula.and`, `L2FullFormula.iff`, `L2FullFormula.ex`,
  `L2FullFormula.exSet`, `L2Formula.toFull`, `L2Formula.holds_toFull_iff`, `ModelsZ2`,
  `ModelsZ2.modelsACA0`, `modelsZ2_nat_univ`, `not_modelsZ2_nat_empty`.
- `TypeStructure`, `TypeStructure.ofNat`, `TypeStructure.toNat`, `TypeStructure.evalNat`,
  `TypeStructure.evalNat1`, `TypeStructure.evalApp2`, `TypeStructure.evalApp2Fun`,
  `TypeStructure.RepresentsNatSet`, `TypeStructure.omegaModel`, `TypeStructure.IsBinSeq`.
- `TypeStructure.HasCombinators`, `TypeStructure.HasArithOps`, `TypeStructure.ModelsQFIA`,
  `TypeStructure.ModelsQFAC10`, `TypeStructure.ModelsQFAC10.exists_natFun`,
  `TypeStructure.ModelsQFAC01`, `TypeStructure.IsRCA0Omega`, `TypeStructure.IsRCA0Omega.modelsRCA0`,
  `TypeStructure.IsKleeneExists2On`,
  `TypeStructure.ModelsExists2`, `TypeStructure.ModelsMu0`, `TypeStructure.ModelsMu`,
  `TypeStructure.ModelsMu.modelsMu0`, `TypeStructure.ModelsMu0.modelsExists2`,
  `TypeStructure.ModelsMu.modelsQFAC10`,
  `TypeStructure.IsACA0Omega`, `TypeStructure.IsZ2Omega`, `TypeStructure.IsCodedBinTree`,
  `TypeStructure.IsInfCodedBinTree`, `TypeStructure.IsBinBranch`, `TypeStructure.ModelsWKL`,
  `TypeStructure.ModelsMUC`, `TypeStructure.ModelsCInj`, `TypeStructure.ModelsCBij`,
  `TypeStructure.ModelsCEnum`, `TypeStructure.ModelsCBij.modelsCInj`,
  `TypeStructure.IsRCA0Omega.not_modelsCEnum`.
- `TypeStructure.full`, `TypeStructure.toHenkinHierarchy`, `TypeStructure.toHenkinHierarchy_full`,
  `TypeStructure.isRCA0Omega_full`, `TypeStructure.isACA0Omega_full`,
  `TypeStructure.isZ2Omega_full`, `TypeStructure.modelsQFAC01_full`,
  `TypeStructure.modelsWKL_full`, `TypeStructure.not_modelsMUC_full`,
  `TypeStructure.not_modelsCInj_full`, `TypeStructure.not_modelsCBij_full`,
  `TypeStructure.not_modelsCEnum_full`.

## Source correspondence

- General finite-type Reverse Mathematics infrastructure over `ExpArith` (`L2FullFormula`,
  `ModelsZ2`, `TypeStructure`, `IsRCA0Omega`, `IsACA0Omega`, `IsZ2Omega`, `ModelsWKL`,
  `ModelsMUC`, `ModelsCInj`, `ModelsCBij`, `ModelsCEnum`), interfacing with
  `PaperLib.Computability.TypeTheory.SimpleType` and `PaperLib.Logic.ReverseMathematics`.
-/

@[expose] public section

namespace SimpleType

/-- Scoped right-associative arrow notation $\sigma \Rightarrow \tau$ for `SimpleType.arrow`. -/
scoped infixr:25 " ⇒ " => SimpleType.arrow

end SimpleType

open scoped SimpleType

section FullSecondOrderSyntax

/-- Full second-order formulas of $\mathcal{L}_2^{\mathrm{exp}}$ in $m$ free number variables and
$k$ set parameters, extending `L2Formula` with second-order universal quantification `allSet`
binding parameter index `Fin.last k`. -/
inductive L2FullFormula : ℕ → ℕ → Type
  /-- Falsity $\bot$. -/
  | falsum {m k : ℕ} : L2FullFormula m k
  /-- Equality $t_1 = t_2$. -/
  | eq {m k : ℕ} (t₁ t₂ : L2Term m) : L2FullFormula m k
  /-- Inequality $t_1 \le t_2$. -/
  | le {m k : ℕ} (t₁ t₂ : L2Term m) : L2FullFormula m k
  /-- Set membership $t \in X_j$. -/
  | mem {m k : ℕ} (j : Fin k) (t : L2Term m) : L2FullFormula m k
  /-- Implication $\varphi \to \psi$. -/
  | imp {m k : ℕ} (φ ψ : L2FullFormula m k) : L2FullFormula m k
  /-- First-order universal quantifier $\forall x,\;\varphi$. -/
  | all {m k : ℕ} (φ : L2FullFormula (m + 1) k) : L2FullFormula m k
  /-- Second-order universal quantifier $\forall X,\;\varphi$. -/
  | allSet {m k : ℕ} (φ : L2FullFormula m (k + 1)) : L2FullFormula m k
  deriving DecidableEq
namespace L2FullFormula
/-- Default inhabitant `.falsum` of `L2FullFormula m k`. -/
instance instInhabited (m k : ℕ) : Inhabited (L2FullFormula m k) := ⟨.falsum⟩
/-- Every `L2FullFormula m k` is nontrivial since `.falsum ≠ .imp .falsum .falsum`. -/
instance instNontrivial (m k : ℕ) : Nontrivial (L2FullFormula m k) :=
  ⟨⟨.falsum, .imp .falsum .falsum, fun h ↦ by nomatch h⟩⟩
/-- Derived negation $\neg \varphi$. -/
def not {m k : ℕ} (φ : L2FullFormula m k) : L2FullFormula m k := .imp φ .falsum
theorem not_def {m k : ℕ} (φ : L2FullFormula m k) : φ.not = .imp φ .falsum := rfl
/-- Derived truth $\top$. -/
def top {m k : ℕ} : L2FullFormula m k := not .falsum
theorem top_def {m k : ℕ} : (top : L2FullFormula m k) = not .falsum := rfl
/-- Derived disjunction $\varphi \lor \psi$. -/
def or {m k : ℕ} (φ ψ : L2FullFormula m k) : L2FullFormula m k := .imp φ.not ψ
theorem or_def {m k : ℕ} (φ ψ : L2FullFormula m k) : φ.or ψ = .imp φ.not ψ := rfl
/-- Derived conjunction $\varphi \land \psi$. -/
def and {m k : ℕ} (φ ψ : L2FullFormula m k) : L2FullFormula m k := not (.imp φ ψ.not)
theorem and_def {m k : ℕ} (φ ψ : L2FullFormula m k) : φ.and ψ = not (.imp φ ψ.not) := rfl
/-- Derived biconditional $\varphi \leftrightarrow \psi$. -/
def iff {m k : ℕ} (φ ψ : L2FullFormula m k) : L2FullFormula m k :=
  (L2FullFormula.imp φ ψ).and (.imp ψ φ)
theorem iff_def {m k : ℕ} (φ ψ : L2FullFormula m k) :
    φ.iff ψ = (L2FullFormula.imp φ ψ).and (.imp ψ φ) := rfl
/-- Derived first-order existential quantifier $\exists x,\;\varphi$. -/
def ex {m k : ℕ} (φ : L2FullFormula (m + 1) k) : L2FullFormula m k := not (.all φ.not)
theorem ex_def {m k : ℕ} (φ : L2FullFormula (m + 1) k) : φ.ex = not (.all φ.not) := rfl
/-- Derived second-order existential quantifier $\exists X,\;\varphi$. -/
def exSet {m k : ℕ} (φ : L2FullFormula m (k + 1)) : L2FullFormula m k := not (.allSet φ.not)
theorem exSet_def {m k : ℕ} (φ : L2FullFormula m (k + 1)) : φ.exSet = not (.allSet φ.not) := rfl
/-- Tarskian satisfaction $(M, \mathcal{S}) \vDash \varphi[v, S]$ of `L2FullFormula`. -/
def Holds {M : Type*} [ExpArith M] {m k : ℕ} (φ : L2FullFormula m k)
    (𝒮 : Set (Set M)) (v : Fin m → M) (S : Fin k → Set M) : Prop :=
  match φ with
  | .falsum => False | .eq t₁ t₂ => t₁.eval v = t₂.eval v
  | .le t₁ t₂ => t₁.eval v ≤ t₂.eval v | .mem j t => t.eval v ∈ S j
  | .imp φ ψ => φ.Holds 𝒮 v S → ψ.Holds 𝒮 v S
  | .all φ => ∀ x : M, φ.Holds 𝒮 (Fin.snoc v x) S
  | .allSet φ => ∀ X ∈ 𝒮, φ.Holds 𝒮 v (Fin.snoc S X)
section HoldsSimp
variable {M : Type*} [ExpArith M] {m k : ℕ} (φ ψ : L2FullFormula m k)
  (t₁ t₂ : L2Term m) (𝒮 : Set (Set M)) (v : Fin m → M) (S : Fin k → Set M)
@[simp, grind =] theorem holds_falsum : (falsum : L2FullFormula m k).Holds 𝒮 v S ↔ False := Iff.rfl
@[simp, grind =] theorem holds_eq : (eq t₁ t₂).Holds 𝒮 v S ↔ t₁.eval v = t₂.eval v := Iff.rfl
@[simp, grind =] theorem holds_le : (le t₁ t₂).Holds 𝒮 v S ↔ t₁.eval v ≤ t₂.eval v := Iff.rfl
@[simp, grind =] theorem holds_mem (j : Fin k) (t : L2Term m) :
    (mem j t).Holds 𝒮 v S ↔ t.eval v ∈ S j := Iff.rfl
@[simp, grind =] theorem holds_imp :
    (imp φ ψ).Holds 𝒮 v S ↔ (φ.Holds 𝒮 v S → ψ.Holds 𝒮 v S) := Iff.rfl
@[simp, grind =] theorem holds_all (θ : L2FullFormula (m + 1) k) :
    (all θ).Holds 𝒮 v S ↔ ∀ x : M, θ.Holds 𝒮 (Fin.snoc v x) S := Iff.rfl
@[simp, grind =] theorem holds_allSet (θ : L2FullFormula m (k + 1)) :
    (allSet θ).Holds 𝒮 v S ↔ ∀ X ∈ 𝒮, θ.Holds 𝒮 v (Fin.snoc S X) := Iff.rfl
@[simp, grind =] theorem holds_not : φ.not.Holds 𝒮 v S ↔ ¬ φ.Holds 𝒮 v S := Iff.rfl
@[simp, grind =] theorem holds_top :
    (top : L2FullFormula m k).Holds 𝒮 v S ↔ True := by simp [top_def]
@[simp, grind =] theorem holds_or : (φ.or ψ).Holds 𝒮 v S ↔ φ.Holds 𝒮 v S ∨ ψ.Holds 𝒮 v S := by
  simp only [or_def, holds_imp, holds_not]; tauto
@[simp, grind =] theorem holds_and : (φ.and ψ).Holds 𝒮 v S ↔ φ.Holds 𝒮 v S ∧ ψ.Holds 𝒮 v S := by
  simp only [and_def, holds_not, holds_imp]; tauto
@[simp, grind =] theorem holds_iff :
    (φ.iff ψ).Holds 𝒮 v S ↔ (φ.Holds 𝒮 v S ↔ ψ.Holds 𝒮 v S) := by
  simp only [iff_def, holds_and, holds_imp]; tauto
@[simp, grind =] theorem holds_ex (θ : L2FullFormula (m + 1) k) :
    θ.ex.Holds 𝒮 v S ↔ ∃ x : M, θ.Holds 𝒮 (Fin.snoc v x) S := by
  simp only [ex_def, holds_not, holds_all]; push Not; rfl
@[simp, grind =] theorem holds_exSet (θ : L2FullFormula m (k + 1)) :
    θ.exSet.Holds 𝒮 v S ↔ ∃ X ∈ 𝒮, θ.Holds 𝒮 v (Fin.snoc S X) := by
  simp only [exSet_def, holds_not, holds_allSet]; push Not; rfl
end HoldsSimp
/-- Satisfaction of a full second-order formula depends only on pointwise variable/set values. -/
theorem holds_congr {M : Type*} [ExpArith M] {m k : ℕ} (φ : L2FullFormula m k)
    (𝒮 : Set (Set M)) {v₁ v₂ : Fin m → M} {S₁ S₂ : Fin k → Set M}
    (hv : ∀ i, v₁ i = v₂ i) (hS : ∀ j, S₁ j = S₂ j) :
    φ.Holds 𝒮 v₁ S₁ ↔ φ.Holds 𝒮 v₂ S₂ := by rw [funext hv, funext hS]
end L2FullFormula
namespace L2Formula
/-- Embeds a first-order $\mathcal{L}_2^{\mathrm{exp}}$ formula into `L2FullFormula`. -/
def toFull : ∀ {m k : ℕ}, L2Formula m k → L2FullFormula m k
  | _, _, .falsum => .falsum | _, _, .eq t₁ t₂ => .eq t₁ t₂
  | _, _, .le t₁ t₂ => .le t₁ t₂ | _, _, .mem j t => .mem j t
  | _, _, .imp φ ψ => .imp φ.toFull ψ.toFull | _, _, .all φ => .all φ.toFull
@[simp, grind =] theorem toFull_falsum {m k : ℕ} :
    (L2Formula.falsum : L2Formula m k).toFull = .falsum := rfl
@[simp, grind =] theorem toFull_eq {m k : ℕ} (t₁ t₂ : L2Term m) :
    (L2Formula.eq t₁ t₂ : L2Formula m k).toFull = .eq t₁ t₂ := rfl
@[simp, grind =] theorem toFull_le {m k : ℕ} (t₁ t₂ : L2Term m) :
    (L2Formula.le t₁ t₂ : L2Formula m k).toFull = .le t₁ t₂ := rfl
@[simp, grind =] theorem toFull_mem {m k : ℕ} (j : Fin k) (t : L2Term m) :
    (L2Formula.mem j t : L2Formula m k).toFull = .mem j t := rfl
@[simp, grind =] theorem toFull_imp {m k : ℕ} (φ ψ : L2Formula m k) :
    (L2Formula.imp φ ψ).toFull = .imp φ.toFull ψ.toFull := rfl
@[simp, grind =] theorem toFull_all {m k : ℕ} (φ : L2Formula (m + 1) k) :
    (L2Formula.all φ).toFull = .all φ.toFull := rfl
/-- Satisfaction of `φ.toFull` in `(M, 𝒮)` coincides with `L2Formula.Holds`. -/
@[simp, grind =] theorem holds_toFull_iff {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : L2Formula m k) (𝒮 : Set (Set M)) (v : Fin m → M) (S : Fin k → Set M) :
    φ.toFull.Holds 𝒮 v S ↔ φ.Holds v S := by
  induction φ with
  | falsum | eq _ _ | le _ _ | mem _ _ => simp
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih => simp [ih]
end L2Formula
/-- Full second-order arithmetic subsystem $\mathsf{Z}_2$ on $(M, \mathcal{S})$. -/
def ModelsZ2 (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ModelsRCA0 M 𝒮 ∧
    ∀ {m k : ℕ} (φ : L2FullFormula (m + 1) k) (v : Fin m → M) (S : Fin k → Set M),
      (∀ j, S j ∈ 𝒮) → {x : M | φ.Holds 𝒮 (Fin.snoc v x) S} ∈ 𝒮
@[simp, grind =] theorem modelsZ2_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)} :
    ModelsZ2 M 𝒮 ↔ ModelsRCA0 M 𝒮 ∧
      ∀ {m k : ℕ} (φ : L2FullFormula (m + 1) k) (v : Fin m → M) (S : Fin k → Set M),
        (∀ j, S j ∈ 𝒮) → {x : M | φ.Holds 𝒮 (Fin.snoc v x) S} ∈ 𝒮 := Iff.rfl
/-- Every model of full second-order arithmetic $\mathsf{Z}_2$ satisfies $\mathsf{ACA}_0$. -/
theorem ModelsZ2.modelsACA0 {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hZ : ModelsZ2 M 𝒮) : ModelsACA0 M 𝒮 := by
  refine ⟨hZ.1, fun {m k} φ v S hS ↦ ?_⟩
  have hset : {x : M | φ.Holds (Fin.snoc v x) S} =
      {x : M | φ.toFull.Holds 𝒮 (Fin.snoc v x) S} := by
    ext x; exact (L2Formula.holds_toFull_iff φ 𝒮 (Fin.snoc v x) S).symm
  rw [hset]; exact hZ.2 φ.toFull v S hS
/-- The full standard model $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ satisfies $\mathsf{Z}_2$. -/
theorem modelsZ2_nat_univ : ModelsZ2 ℕ Set.univ :=
  ⟨modelsRCA0_nat_univ, fun _ _ _ _ ↦ Set.mem_univ _⟩
/-- Negative witness: $(\mathbb{N}, \emptyset)$ fails $\mathsf{Z}_2$. -/
theorem not_modelsZ2_nat_empty : ¬ ModelsZ2 ℕ ∅ :=
  fun h ↦ not_modelsACA0_nat_empty h.modelsACA0
end FullSecondOrderSyntax

section TypeStructureCore
/-- Extensional applicative finite-type structure over an `ExpArith` ground carrier `natCarrier`.
-/
structure TypeStructure : Type 1 where
  /-- Ground carrier representing type $0$. -/
  natCarrier : Type
  /-- Exponential ordered semiring structure on `natCarrier`. -/
  [expArith : ExpArith natCarrier]
  /-- Type-indexed family of carriers for each finite type. -/
  carrier : SimpleType → Type
  /-- Equivalence identifying `carrier .base` with `natCarrier`. -/
  natEquiv : carrier .base ≃ natCarrier
  /-- Internal applicative operation on arrow types. -/
  app : ∀ {σ τ : SimpleType}, carrier (σ ⇒ τ) → carrier σ → carrier τ
  /-- Function extensionality: `app` is injective on every arrow type. -/
  app_injective : ∀ {σ τ : SimpleType}, Function.Injective (@app σ τ)
  /-- Type-1 extensionality over `natCarrier` coupling `natEquiv` and `app`. -/
  evalNat1_injective : ∀ {f g : carrier (.base ⇒ .base)},
    (∀ x : natCarrier, natEquiv (app f (natEquiv.symm x)) = natEquiv (app g (natEquiv.symm x))) →
      f = g :=
    fun {_ _} h ↦ app_injective (funext fun x ↦ natEquiv.injective (by simpa using h (natEquiv x)))
namespace TypeStructure
/-- Registers `M.expArith` as an instance on `M.natCarrier`. -/
instance instExpArithNatCarrier (M : TypeStructure) : ExpArith M.natCarrier := M.expArith

/-- Embeds `n : M.natCarrier` into `M.carrier .base`. -/
def ofNat (M : TypeStructure) (n : M.natCarrier) : M.carrier .base := M.natEquiv.symm n
theorem ofNat_def (M : TypeStructure) (n : M.natCarrier) : M.ofNat n = M.natEquiv.symm n := rfl
/-- Projects `x : M.carrier .base` to `M.natCarrier`. -/
def toNat (M : TypeStructure) (x : M.carrier .base) : M.natCarrier := M.natEquiv x
theorem toNat_def (M : TypeStructure) (x : M.carrier .base) : M.toNat x = M.natEquiv x := rfl
@[simp, grind =] theorem toNat_ofNat (M : TypeStructure) (n : M.natCarrier) :
    M.toNat (M.ofNat n) = n := M.natEquiv.apply_symm_apply n
@[simp, grind =] theorem ofNat_toNat (M : TypeStructure) (x : M.carrier .base) :
    M.ofNat (M.toNat x) = x := M.natEquiv.symm_apply_apply x
@[simp, grind =] theorem ofNat_inj (M : TypeStructure) {m n : M.natCarrier} :
    M.ofNat m = M.ofNat n ↔ m = n := M.natEquiv.symm.injective.eq_iff
@[simp, grind =] theorem toNat_inj (M : TypeStructure) {x y : M.carrier .base} :
    M.toNat x = M.toNat y ↔ x = y := M.natEquiv.injective.eq_iff
/-- Embeds a standard natural numeral `n : ℕ` into `M.carrier .base`. -/
def evalNat (M : TypeStructure) (n : ℕ) : M.carrier .base := M.ofNat (n : M.natCarrier)
theorem evalNat_def (M : TypeStructure) (n : ℕ) : M.evalNat n = M.ofNat (n : M.natCarrier) := rfl
@[simp, grind =] theorem toNat_evalNat (M : TypeStructure) (n : ℕ) :
    M.toNat (M.evalNat n) = (n : M.natCarrier) := M.toNat_ofNat (n : M.natCarrier)
/-- Evaluates `f : M.carrier (.base ⇒ .base)` at `x : M.natCarrier`. -/
def evalNat1 (M : TypeStructure) (f : M.carrier (.base ⇒ .base)) (x : M.natCarrier) :
    M.natCarrier := M.toNat (M.app f (M.ofNat x))
theorem evalNat1_def (M : TypeStructure) (f : M.carrier (.base ⇒ .base)) (x : M.natCarrier) :
    M.evalNat1 f x = M.toNat (M.app f (M.ofNat x)) := rfl
/-- Evaluates `G : M.carrier ((.base ⇒ .base) ⇒ .base)` on `f`. -/
def evalApp2 (M : TypeStructure) (G : M.carrier ((.base ⇒ .base) ⇒ .base))
    (f : M.carrier (.base ⇒ .base)) : M.natCarrier := M.toNat (M.app G f)
theorem evalApp2_def (M : TypeStructure) (G : M.carrier ((.base ⇒ .base) ⇒ .base))
    (f : M.carrier (.base ⇒ .base)) : M.evalApp2 G f = M.toNat (M.app G f) := rfl
/-- Applies `Y : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base)` to `f`. -/
def evalApp2Fun (M : TypeStructure) (Y : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base))
    (f : M.carrier (.base ⇒ .base)) : M.carrier (.base ⇒ .base) := M.app Y f
theorem evalApp2Fun_def (M : TypeStructure) (Y : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base))
    (f : M.carrier (.base ⇒ .base)) : M.evalApp2Fun Y f = M.app Y f := rfl
@[simp, grind =] theorem app_inj (M : TypeStructure) {σ τ : SimpleType} {f g : M.carrier (σ ⇒ τ)} :
    M.app f = M.app g ↔ f = g := M.app_injective.eq_iff
/-- Extensionality for arrow-type elements in `M.carrier (σ ⇒ τ)`. -/
theorem ext_app (M : TypeStructure) {σ τ : SimpleType} {f g : M.carrier (σ ⇒ τ)}
    (h : ∀ x : M.carrier σ, M.app f x = M.app g x) : f = g := M.app_injective (funext h)
/-- Extensionality for type-1 functions via `evalNat1`. -/
theorem ext_evalNat1 (M : TypeStructure) {f g : M.carrier (.base ⇒ .base)}
    (h : ∀ x : M.natCarrier, M.evalNat1 f x = M.evalNat1 g x) : f = g :=
  M.ext_app fun x ↦
    M.toNat_inj.mp (by simpa only [evalNat1_def, ofNat_toNat] using h (M.toNat x))
/-- A subset $X \subseteq M.\mathrm{natCarrier}$ is represented in `M` via `evalNat1 χ x = 1`. -/
def RepresentsNatSet (M : TypeStructure) (X : Set M.natCarrier) : Prop :=
  ∃ χ : M.carrier (.base ⇒ .base), ∀ x : M.natCarrier, x ∈ X ↔ M.evalNat1 χ x = 1
@[simp, grind =] theorem representsNatSet_iff (M : TypeStructure) {X : Set M.natCarrier} :
    M.RepresentsNatSet X ↔
      ∃ χ : M.carrier (.base ⇒ .base), ∀ x : M.natCarrier, x ∈ X ↔ M.evalNat1 χ x = 1 := Iff.rfl
/-- Second-order $\omega$-model projection of `M : TypeStructure`. -/
def omegaModel (M : TypeStructure) : Set (Set M.natCarrier) :=
  {X : Set M.natCarrier | M.RepresentsNatSet X}
theorem omegaModel_def (M : TypeStructure) :
    M.omegaModel = {X : Set M.natCarrier | M.RepresentsNatSet X} := rfl
@[simp, grind =] theorem mem_omegaModel_iff (M : TypeStructure) {X : Set M.natCarrier} :
    X ∈ M.omegaModel ↔
      ∃ χ : M.carrier (.base ⇒ .base), ∀ x : M.natCarrier, x ∈ X ↔ M.evalNat1 χ x = 1 := Iff.rfl
/-- Predicate asserting that `f : M.carrier (.base ⇒ .base)` is binary ($f(x) \le 1$). -/
def IsBinSeq (M : TypeStructure) (f : M.carrier (.base ⇒ .base)) : Prop :=
  ∀ x : M.natCarrier, M.evalNat1 f x ≤ 1
@[simp, grind =] theorem isBinSeq_iff (M : TypeStructure) {f : M.carrier (.base ⇒ .base)} :
    M.IsBinSeq f ↔ ∀ x : M.natCarrier, M.evalNat1 f x ≤ 1 := Iff.rfl
end TypeStructure
end TypeStructureCore

section TypeStructureAxioms
namespace TypeStructure
/-- Combinatory completeness (`K` and `S` combinators) at all simple types in `M`. -/
def HasCombinators (M : TypeStructure) : Prop :=
  (∀ σ τ : SimpleType, ∃ k : M.carrier (σ ⇒ τ ⇒ σ),
    ∀ (x : M.carrier σ) (y : M.carrier τ), M.app (M.app k x) y = x) ∧
  (∀ σ τ ρ : SimpleType, ∃ s : M.carrier ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ),
    ∀ (x : M.carrier (σ ⇒ τ ⇒ ρ)) (y : M.carrier (σ ⇒ τ)) (z : M.carrier σ),
      M.app (M.app (M.app s x) y) z = M.app (M.app x z) (M.app y z))
/-- Primitive-recursive base arithmetic operations on `M` ($\mathsf{E\text{-}PRA}^\omega$). -/
def HasArithOps (M : TypeStructure) : Prop :=
  (∃ c0 : M.carrier .base, M.toNat c0 = 0) ∧
  (∃ c1 : M.carrier .base, M.toNat c1 = 1) ∧
  (∃ add : M.carrier (.base ⇒ .base ⇒ .base), ∀ x y : M.natCarrier,
    M.toNat (M.app (M.app add (M.ofNat x)) (M.ofNat y)) = x + y) ∧
  (∃ mul : M.carrier (.base ⇒ .base ⇒ .base), ∀ x y : M.natCarrier,
    M.toNat (M.app (M.app mul (M.ofNat x)) (M.ofNat y)) = x * y) ∧
  (∃ exp2Op : M.carrier (.base ⇒ .base), ∀ x : M.natCarrier,
    M.evalNat1 exp2Op x = ExpArith.exp2 x) ∧
  (∃ eqInd : M.carrier (.base ⇒ .base ⇒ .base), ∀ x y : M.natCarrier,
    M.toNat (M.app (M.app eqInd (M.ofNat x)) (M.ofNat y)) ≤ 1 ∧
      (M.toNat (M.app (M.app eqInd (M.ofNat x)) (M.ofNat y)) = 1 ↔ x = y)) ∧
  (∃ leInd : M.carrier (.base ⇒ .base ⇒ .base), ∀ x y : M.natCarrier,
    M.toNat (M.app (M.app leInd (M.ofNat x)) (M.ofNat y)) ≤ 1 ∧
      (M.toNat (M.app (M.app leInd (M.ofNat x)) (M.ofNat y)) = 1 ↔ x ≤ y)) ∧
  (∃ natRec0 : M.carrier (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base),
    ∀ (z : M.carrier .base) (step : M.carrier (.base ⇒ .base ⇒ .base)),
      M.app (M.app (M.app natRec0 z) step) (M.ofNat 0) = z ∧
      ∀ n : M.natCarrier,
        M.app (M.app (M.app natRec0 z) step) (M.ofNat (n + 1)) =
          M.app (M.app step (M.ofNat n)) (M.app (M.app (M.app natRec0 z) step) (M.ofNat n)))
/-- Quantifier-free induction schema $\mathsf{QF\text{-}IA}$ on `M`. -/
def ModelsQFIA (M : TypeStructure) : Prop :=
  ∀ P : M.carrier (.base ⇒ .base), M.evalNat1 P 0 = 0 →
    (∀ x : M.natCarrier, M.evalNat1 P x = 0 → M.evalNat1 P (x + 1) = 0) →
    ∀ x : M.natCarrier, M.evalNat1 P x = 0
/-- Quantifier-free axiom of choice $\mathsf{QF\text{-}AC}^{1,0}$ on `M` (for fixed parameters of
arbitrary type, internalized via application into `P`). -/
def ModelsQFAC10 (M : TypeStructure) : Prop :=
  ∀ P : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base),
    (∀ f : M.carrier (.base ⇒ .base),
      ∃ n : M.natCarrier, M.evalNat1 (M.app P f) n = 0) →
    ∃ Y : M.carrier ((.base ⇒ .base) ⇒ .base),
      ∀ f : M.carrier (.base ⇒ .base),
        M.evalNat1 (M.app P f) (M.toNat (M.app Y f)) = 0
/-- Quantifier-free axiom of choice $\mathsf{QF\text{-}AC}^{0,1}$ on `M` (for fixed parameters of
arbitrary type, internalized via application into `P`). -/
def ModelsQFAC01 (M : TypeStructure) : Prop :=
  ∀ P : M.carrier (.base ⇒ (.base ⇒ .base) ⇒ .base),
    (∀ n : M.natCarrier,
      ∃ f : M.carrier (.base ⇒ .base),
        M.toNat (M.app (M.app P (M.ofNat n)) f) = 0) →
    ∃ Φ : M.carrier (.base ⇒ .base ⇒ .base),
      ∀ n : M.natCarrier,
        M.toNat (M.app (M.app P (M.ofNat n)) (M.app Φ (M.ofNat n))) = 0
/-- Kohlenbach's higher-order base system $\mathsf{RCA}_0^\omega$. -/
def IsRCA0Omega (M : TypeStructure) : Prop :=
  M.HasCombinators ∧ M.HasArithOps ∧ M.ModelsQFIA ∧ M.ModelsQFAC10 ∧
    ModelsISigma 1 M.natCarrier M.omegaModel
@[simp, grind =] theorem isRCA0Omega_iff {M : TypeStructure} :
    M.IsRCA0Omega ↔ M.HasCombinators ∧ M.HasArithOps ∧ M.ModelsQFIA ∧ M.ModelsQFAC10 ∧
      ModelsISigma 1 M.natCarrier M.omegaModel := Iff.rfl
end TypeStructure
end TypeStructureAxioms

section RCA0Reduction

namespace TypeStructure

private theorem eq_zero_of_le_one_of_ne_one {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 1) : a = 0 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with h0 | hpos
  · exact h0.symm
  · exact absurd (le_antisymm ha (by simpa using ExpArith.add_one_le_iff.mpr hpos)) hne
private theorem mul_eq_one_of_le_one {M₀ : Type*} [ExpArith M₀] {a b : M₀}
    (ha : a ≤ 1) (hb : b ≤ 1) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  refine ⟨fun hm ↦ ⟨by_contra fun ha1 ↦ ?_, by_contra fun hb1 ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2, one_mul]⟩
  · rw [eq_zero_of_le_one_of_ne_one ha ha1, zero_mul] at hm; exact zero_ne_one hm
  · rw [eq_zero_of_le_one_of_ne_one hb hb1, mul_zero] at hm; exact zero_ne_one hm
private noncomputable def combK {M : TypeStructure} (hC : M.HasCombinators) (σ τ : SimpleType) :
    M.carrier (σ ⇒ τ ⇒ σ) := Classical.choose (hC.1 σ τ)
private theorem app_combK {M : TypeStructure} (hC : M.HasCombinators) {σ τ : SimpleType}
    (x : M.carrier σ) (y : M.carrier τ) :
    M.app (M.app (combK hC σ τ) x) y = x := Classical.choose_spec (hC.1 σ τ) x y
private noncomputable def combS {M : TypeStructure} (hC : M.HasCombinators) (σ τ ρ : SimpleType) :
    M.carrier ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) := Classical.choose (hC.2 σ τ ρ)
private theorem app_combS {M : TypeStructure} (hC : M.HasCombinators) {σ τ ρ : SimpleType}
    (x : M.carrier (σ ⇒ τ ⇒ ρ)) (y : M.carrier (σ ⇒ τ)) (z : M.carrier σ) :
    M.app (M.app (M.app (combS hC σ τ ρ) x) y) z = M.app (M.app x z) (M.app y z) :=
  Classical.choose_spec (hC.2 σ τ ρ) x y z
private noncomputable def combI {M : TypeStructure} (hC : M.HasCombinators) (σ : SimpleType) :
    M.carrier (σ ⇒ σ) :=
  M.app (M.app (combS hC σ (σ ⇒ σ) σ) (combK hC σ (σ ⇒ σ))) (combK hC σ σ)
private theorem app_combI {M : TypeStructure} (hC : M.HasCombinators) {σ : SimpleType}
    (x : M.carrier σ) : M.app (combI hC σ) x = x := by rw [combI, app_combS, app_combK]
private noncomputable def combB {M : TypeStructure} (hC : M.HasCombinators)
    (σ τ ρ : SimpleType) : M.carrier ((τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) :=
  M.app (M.app (combS hC (τ ⇒ ρ) (σ ⇒ τ ⇒ ρ) ((σ ⇒ τ) ⇒ σ ⇒ ρ))
    (M.app (combK hC ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) (τ ⇒ ρ)) (combS hC σ τ ρ)))
    (combK hC (τ ⇒ ρ) σ)
private theorem app_combB {M : TypeStructure} (hC : M.HasCombinators) {σ τ ρ : SimpleType}
    (g : M.carrier (τ ⇒ ρ)) (f : M.carrier (σ ⇒ τ)) (x : M.carrier σ) :
    M.app (M.app (M.app (combB hC σ τ ρ) g) f) x = M.app g (M.app f x) := by
  rw [combB, app_combS, app_combK, app_combS, app_combK]
private noncomputable def combC {M : TypeStructure} (hC : M.HasCombinators)
    (α β γ : SimpleType) : M.carrier ((α ⇒ β ⇒ γ) ⇒ β ⇒ α ⇒ γ) :=
  let s := combS hC α β γ; let b2 := combB hC β (α ⇒ β) (α ⇒ γ)
  let b1 := combB hC (α ⇒ β ⇒ γ) ((α ⇒ β) ⇒ α ⇒ γ) ((β ⇒ α ⇒ β) ⇒ β ⇒ α ⇒ γ)
  let kk2 := M.app (combK hC (β ⇒ α ⇒ β) (α ⇒ β ⇒ γ)) (combK hC β α)
  M.app (M.app (combS hC (α ⇒ β ⇒ γ) (β ⇒ α ⇒ β) (β ⇒ α ⇒ γ)) (M.app (M.app b1 b2) s)) kk2
private theorem app_combC {M : TypeStructure} (hC : M.HasCombinators) {α β γ : SimpleType}
    (f : M.carrier (α ⇒ β ⇒ γ)) (y : M.carrier β) (x : M.carrier α) :
    M.app (M.app (M.app (combC hC α β γ) f) y) x = M.app (M.app f x) y := by
  rw [combC, app_combS, app_combK, app_combB, app_combB, app_combS, app_combK]
private noncomputable def opAdd {M : TypeStructure} (hA : M.HasArithOps) :=
  Classical.choose hA.2.2.1
private theorem eval_opAdd {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opAdd hA) (M.ofNat x)) (M.ofNat y)) = x + y :=
  Classical.choose_spec hA.2.2.1 x y
private noncomputable def opMul {M : TypeStructure} (hA : M.HasArithOps) :=
  Classical.choose hA.2.2.2.1
private theorem eval_opMul {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opMul hA) (M.ofNat x)) (M.ofNat y)) = x * y :=
  Classical.choose_spec hA.2.2.2.1 x y
private noncomputable def opExp2 {M : TypeStructure} (hA : M.HasArithOps) :=
  Classical.choose hA.2.2.2.2.1
private theorem eval_opExp2 {M : TypeStructure} (hA : M.HasArithOps) (x : M.natCarrier) :
    M.evalNat1 (opExp2 hA) x = ExpArith.exp2 x := Classical.choose_spec hA.2.2.2.2.1 x
private noncomputable def opEqInd {M : TypeStructure} (hA : M.HasArithOps) :=
  Classical.choose hA.2.2.2.2.2.1
private theorem eval_opEqInd_le {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opEqInd hA) (M.ofNat x)) (M.ofNat y)) ≤ 1 :=
  (Classical.choose_spec hA.2.2.2.2.2.1 x y).1
private theorem eval_opEqInd_eq_one_iff {M : TypeStructure} (hA : M.HasArithOps)
    (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opEqInd hA) (M.ofNat x)) (M.ofNat y)) = 1 ↔ x = y :=
  (Classical.choose_spec hA.2.2.2.2.2.1 x y).2
private theorem eqInd_zero_ne_zero_iff {M : TypeStructure} (hA : M.HasArithOps) (a : M.natCarrier) :
    M.toNat (M.app (M.app (opEqInd hA) (M.ofNat a)) (M.ofNat 0)) = 0 ↔ a ≠ 0 :=
  ⟨fun h0 ha ↦ by rw [(eval_opEqInd_eq_one_iff hA a 0).mpr ha] at h0; exact one_ne_zero h0,
   fun hne ↦ eq_zero_of_le_one_of_ne_one (eval_opEqInd_le hA a 0)
     (mt (eval_opEqInd_eq_one_iff hA a 0).mp hne)⟩
private theorem eqInd_zero_eq_zero_iff {M : TypeStructure} (hA : M.HasArithOps) {a : M.natCarrier}
    (ha : a ≤ 1) :
    M.toNat (M.app (M.app (opEqInd hA) (M.ofNat a)) (M.ofNat 0)) = 0 ↔ a = 1 :=
  (eqInd_zero_ne_zero_iff hA a).trans
    ⟨fun hne ↦ by_contra fun h1 ↦ hne (eq_zero_of_le_one_of_ne_one ha h1),
     fun h1 ↦ h1 ▸ one_ne_zero⟩
private noncomputable def opLeInd {M : TypeStructure} (hA : M.HasArithOps) :=
  Classical.choose hA.2.2.2.2.2.2.1
private theorem eval_opLeInd_le {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opLeInd hA) (M.ofNat x)) (M.ofNat y)) ≤ 1 :=
  (Classical.choose_spec hA.2.2.2.2.2.2.1 x y).1
private theorem eval_opLeInd_eq_one_iff {M : TypeStructure} (hA : M.HasArithOps)
    (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opLeInd hA) (M.ofNat x)) (M.ofNat y)) = 1 ↔ x ≤ y :=
  (Classical.choose_spec hA.2.2.2.2.2.2.1 x y).2
private theorem leInd_one_iff_imp {M : TypeStructure} (hA : M.HasArithOps) {a b : M.natCarrier}
    (ha : a ≤ 1) (hb : b ≤ 1) :
    M.toNat (M.app (M.app (opLeInd hA) (M.ofNat a)) (M.ofNat b)) = 1 ↔ (a = 1 → b = 1) := by
  rw [eval_opLeInd_eq_one_iff]
  refine ⟨fun hle h1 ↦ le_antisymm hb (h1 ▸ hle), fun himp ↦ ?_⟩
  by_cases h1 : a = 1
  · rw [h1, himp h1]
  · rw [eq_zero_of_le_one_of_ne_one ha h1]; exact zero_le
private noncomputable def opNatRec0 {M : TypeStructure} (hA : M.HasArithOps) :=
  Classical.choose hA.2.2.2.2.2.2.2
private theorem eval_opNatRec0_zero {M : TypeStructure} (hA : M.HasArithOps) (z : M.carrier .base)
    (step : M.carrier (.base ⇒ .base ⇒ .base)) :
    M.app (M.app (M.app (opNatRec0 hA) z) step) (M.ofNat 0) = z :=
  (Classical.choose_spec hA.2.2.2.2.2.2.2 z step).1
private theorem eval_opNatRec0_succ {M : TypeStructure} (hA : M.HasArithOps) (z : M.carrier .base)
    (step : M.carrier (.base ⇒ .base ⇒ .base)) (n : M.natCarrier) :
    M.app (M.app (M.app (opNatRec0 hA) z) step) (M.ofNat (n + 1)) =
      M.app (M.app step (M.ofNat n)) (M.app (M.app (M.app (opNatRec0 hA) z) step) (M.ofNat n)) :=
  (Classical.choose_spec hA.2.2.2.2.2.2.2 z step).2 n
private abbrev natFunType (m : ℕ) : SimpleType := Nat.rec .base (fun _ τ ↦ .base ⇒ τ) m
private def evalNatFun (M : TypeStructure) :
    ∀ {m : ℕ}, M.carrier (natFunType m) → (Fin m → M.natCarrier) → M.natCarrier
  | 0, x, _ => M.toNat x
  | m + 1, f, v => evalNatFun M (M.app f (M.ofNat (v (Fin.last m)))) (v ∘ Fin.castSucc)
private theorem evalNatFun_snoc (M : TypeStructure) {m : ℕ}
    (f : M.carrier (natFunType (m + 1))) (v : Fin m → M.natCarrier) (x : M.natCarrier) :
    evalNatFun M f (Fin.snoc v x) = evalNatFun M (M.app f (M.ofNat x)) v := by
  simp only [evalNatFun, Fin.snoc_last]
  have hcomp : Fin.snoc v x ∘ Fin.castSucc = v := by ext i; simp
  rw [hcomp]
private noncomputable def liftNatFun {M : TypeStructure} (hC : M.HasCombinators) {m : ℕ}
    (f : M.carrier (natFunType m)) : M.carrier (natFunType (m + 1)) :=
  M.app (combK hC (natFunType m) .base) f
private theorem evalNatFun_liftNatFun {M : TypeStructure} (hC : M.HasCombinators) {m : ℕ}
    (f : M.carrier (natFunType m)) (v : Fin m → M.natCarrier) (x : M.natCarrier) :
    evalNatFun M (liftNatFun hC f) (Fin.snoc v x) = evalNatFun M f v := by
  rw [evalNatFun_snoc, liftNatFun, app_combK]
private noncomputable def constNatFun {M : TypeStructure} (hC : M.HasCombinators) :
    ∀ (m : ℕ), M.carrier .base → M.carrier (natFunType m)
  | 0, c => c
  | m + 1, c => liftNatFun hC (constNatFun hC m c)
private theorem evalNatFun_constNatFun {M : TypeStructure} (hC : M.HasCombinators) :
    ∀ (m : ℕ) (c : M.natCarrier) (v : Fin m → M.natCarrier),
      evalNatFun M (constNatFun hC m (M.ofNat c)) v = c
  | 0, c, _ => M.toNat_ofNat c
  | m + 1, c, v => by
    rw [← Fin.snoc_init_self v, constNatFun, evalNatFun_liftNatFun, evalNatFun_constNatFun]
private noncomputable def constNatFunOp {M : TypeStructure} (hC : M.HasCombinators) :
    ∀ (m : ℕ), M.carrier (.base ⇒ natFunType m)
  | 0 => combI hC .base
  | m + 1 => M.app (M.app (combB hC .base (natFunType m) (natFunType (m + 1)))
      (combK hC (natFunType m) .base)) (constNatFunOp hC m)
private theorem app_constNatFunOp {M : TypeStructure} (hC : M.HasCombinators) :
    ∀ (m : ℕ) (c : M.carrier .base), M.app (constNatFunOp hC m) c = constNatFun hC m c
  | 0, c => app_combI hC c
  | m + 1, c => by rw [constNatFunOp, app_combB, app_constNatFunOp hC m c]; rfl
private noncomputable def projNatFun {M : TypeStructure} (hC : M.HasCombinators) :
    ∀ {m : ℕ}, Fin m → M.carrier (natFunType m)
  | 0, i => Fin.elim0 i
  | m + 1, i => Fin.lastCases (constNatFunOp hC m) (fun j ↦ liftNatFun hC (projNatFun hC j)) i
private theorem evalNatFun_projNatFun {M : TypeStructure} (hC : M.HasCombinators) :
    ∀ {m : ℕ} (i : Fin m) (v : Fin m → M.natCarrier), evalNatFun M (projNatFun hC i) v = v i
  | 0, i, _ => Fin.elim0 i
  | m + 1, i, v => by
    rw [← Fin.snoc_init_self v]
    cases i using Fin.lastCases with
    | last => rw [projNatFun, Fin.lastCases_last, evalNatFun_snoc, app_constNatFunOp,
        evalNatFun_constNatFun, Fin.snoc_last]
    | cast j => rw [projNatFun, Fin.lastCases_castSucc, evalNatFun_liftNatFun,
        evalNatFun_projNatFun hC j, Fin.snoc_castSucc]
private noncomputable def map1Op {M : TypeStructure} (hC : M.HasCombinators) :
    ∀ (m : ℕ), M.carrier ((.base ⇒ .base) ⇒ natFunType m ⇒ natFunType m)
  | 0 => combI hC (.base ⇒ .base)
  | m + 1 => M.app (M.app (combB hC (.base ⇒ .base) (natFunType m ⇒ natFunType m)
      (natFunType (m + 1) ⇒ natFunType (m + 1)))
      (combB hC .base (natFunType m) (natFunType m))) (map1Op hC m)
private theorem evalNatFun_map1Op {M : TypeStructure} (hC : M.HasCombinators) :
    ∀ (m : ℕ) (g : M.carrier (.base ⇒ .base)) (f : M.carrier (natFunType m))
      (v : Fin m → M.natCarrier),
      evalNatFun M (M.app (M.app (map1Op hC m) g) f) v = M.evalNat1 g (evalNatFun M f v)
  | 0, g, f, _ => by rw [map1Op, app_combI]; simp only [evalNatFun, evalNat1_def, ofNat_toNat]
  | m + 1, g, f, v => by
    rw [← Fin.snoc_init_self v, map1Op, app_combB, evalNatFun_snoc, app_combB,
      evalNatFun_map1Op hC m, evalNatFun_snoc]
private noncomputable def map2Op {M : TypeStructure} (hC : M.HasCombinators)
    (op : M.carrier (.base ⇒ .base ⇒ .base)) :
    ∀ (m : ℕ), M.carrier (natFunType m ⇒ natFunType m ⇒ natFunType m)
  | 0 => op
  | m + 1 =>
    let b1 := combB hC .base (natFunType m) (natFunType m ⇒ natFunType m)
    let s1 := combS hC .base (natFunType m) (natFunType m)
    let b2 := combB hC (natFunType (m + 1)) (.base ⇒ natFunType m ⇒ natFunType m)
      (natFunType (m + 1) ⇒ natFunType (m + 1))
    M.app (M.app b2 s1) (M.app b1 (map2Op hC op m))
private theorem evalNatFun_map2Op {M : TypeStructure} (hC : M.HasCombinators)
    (op : M.carrier (.base ⇒ .base ⇒ .base)) :
    ∀ (m : ℕ) (f₁ f₂ : M.carrier (natFunType m)) (v : Fin m → M.natCarrier),
      evalNatFun M (M.app (M.app (map2Op hC op m) f₁) f₂) v =
        M.toNat (M.app (M.app op (M.ofNat (evalNatFun M f₁ v))) (M.ofNat (evalNatFun M f₂ v)))
  | 0, f₁, f₂, _ => by simp only [map2Op, evalNatFun, ofNat_toNat]
  | m + 1, f₁, f₂, v => by
    rw [← Fin.snoc_init_self v, map2Op, evalNatFun_snoc, app_combB, app_combS, app_combB,
      evalNatFun_map2Op hC op m, evalNatFun_snoc, evalNatFun_snoc]
private noncomputable def const1Op {M : TypeStructure} (hC : M.HasCombinators) (c : M.natCarrier) :
    M.carrier (.base ⇒ .base) := M.app (combK hC .base .base) (M.ofNat c)
private theorem evalNat1_const1Op {M : TypeStructure} (hC : M.HasCombinators) (c t : M.natCarrier) :
    M.evalNat1 (const1Op hC c) t = c := by rw [evalNat1_def, const1Op, app_combK, toNat_ofNat]
private noncomputable def map2Op1 {M : TypeStructure} (hC : M.HasCombinators)
    (op : M.carrier (.base ⇒ .base ⇒ .base)) (f₁ f₂ : M.carrier (.base ⇒ .base)) :
    M.carrier (.base ⇒ .base) := M.app (M.app (map2Op hC op 1) f₁) f₂
private theorem evalNat1_map2Op1 {M : TypeStructure} (hC : M.HasCombinators)
    (op : M.carrier (.base ⇒ .base ⇒ .base)) (f₁ f₂ : M.carrier (.base ⇒ .base))
    (t : M.natCarrier) :
    M.evalNat1 (map2Op1 hC op f₁ f₂) t =
      M.toNat (M.app (M.app op (M.ofNat (M.evalNat1 f₁ t))) (M.ofNat (M.evalNat1 f₂ t))) := by
  change evalNatFun M (M.app (M.app (map2Op hC op 1) f₁) f₂) ![t] = _
  rw [evalNatFun_map2Op]; rfl
private noncomputable def substFirstOp {M : TypeStructure} (hC : M.HasCombinators) :
    ∀ (m : ℕ), M.carrier ((.base ⇒ natFunType m) ⇒ natFunType m ⇒ natFunType m)
  | 0 => combI hC (.base ⇒ .base)
  | m + 1 =>
    let cH := combC hC .base .base (natFunType m)
    let s1 := combS hC .base (natFunType m) (natFunType m)
    let bSub := combB hC .base (.base ⇒ natFunType m) (natFunType m ⇒ natFunType m)
    let bMid := combB hC (.base ⇒ natFunType (m + 1)) (.base ⇒ .base ⇒ natFunType m)
      (.base ⇒ natFunType m ⇒ natFunType m)
    let bTop := combB hC (.base ⇒ natFunType (m + 1)) (.base ⇒ natFunType m ⇒ natFunType m)
      (natFunType (m + 1) ⇒ natFunType (m + 1))
    M.app (M.app bTop s1) (M.app (M.app bMid (M.app bSub (substFirstOp hC m))) cH)
private theorem evalNatFun_substFirstOp {M : TypeStructure} (hC : M.HasCombinators) :
    ∀ (m : ℕ) (H : M.carrier (.base ⇒ natFunType m)) (B : M.carrier (natFunType m))
      (v : Fin m → M.natCarrier),
      evalNatFun M (M.app (M.app (substFirstOp hC m) H) B) v =
        evalNatFun M (M.app H (M.ofNat (evalNatFun M B v))) v
  | 0, H, B, _ => by
    let H0 : M.carrier (.base ⇒ .base) := H; let B0 : M.carrier .base := B
    change M.toNat (M.app (M.app (combI hC (.base ⇒ .base)) H0) B0) =
      M.toNat (M.app H0 (M.ofNat (M.toNat B0)))
    exact (congrArg (fun g ↦ M.toNat (M.app g B0)) (app_combI hC H0)).trans
      (congrArg (fun x ↦ M.toNat (M.app H0 x)) (M.ofNat_toNat B0).symm)
  | m + 1, H, B, v => by
    rw [← Fin.snoc_init_self v, substFirstOp, evalNatFun_snoc, app_combB, app_combB, app_combS,
      app_combB, evalNatFun_substFirstOp hC m, app_combC, evalNatFun_snoc, evalNatFun_snoc]
private noncomputable def evalAtVec {M : TypeStructure} (hC : M.HasCombinators) :
    ∀ {m : ℕ}, (Fin m → M.natCarrier) → M.carrier (natFunType m ⇒ .base)
  | 0, _ => combI hC .base
  | m + 1, v =>
    let evalLast := M.app (M.app (combC hC (natFunType (m + 1)) .base (natFunType m))
      (combI hC (natFunType (m + 1)))) (M.ofNat (v (Fin.last m)))
    M.app (M.app (combB hC (natFunType (m + 1)) (natFunType m) .base)
      (evalAtVec hC (v ∘ Fin.castSucc))) evalLast
private theorem toNat_app_evalAtVec {M : TypeStructure} (hC : M.HasCombinators) :
    ∀ {m : ℕ} (v : Fin m → M.natCarrier) (f : M.carrier (natFunType m)),
      M.toNat (M.app (evalAtVec hC v) f) = evalNatFun M f v
  | 0, _, f => by
    rw [evalAtVec]; change M.toNat (M.app (combI hC .base) (f : M.carrier .base)) = _
    rw [app_combI]; rfl
  | m + 1, v, f => by
    rw [evalAtVec, app_combB, app_combC, app_combI, toNat_app_evalAtVec hC (v ∘ Fin.castSucc)]; rfl
private noncomputable def recBasePrefix {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
  let stepOf := M.app (combB hC .base .base (.base ⇒ .base))
    (M.app (combC hC .base .base .base) (opMul hA))
  M.app (M.app (combB hC (.base ⇒ .base) (.base ⇒ .base ⇒ .base) (.base ⇒ .base))
    (M.app (opNatRec0 hA) (M.ofNat 1))) stepOf
private noncomputable def recAllPrefix {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) :
    ∀ (m : ℕ), M.carrier ((.base ⇒ natFunType m) ⇒ .base ⇒ natFunType m)
  | 0 => recBasePrefix hC hA
  | m + 1 =>
    let T := natFunType m
    let flipBK1 := M.app (M.app (combC hC ((.base ⇒ .base) ⇒ .base ⇒ T)
      (.base ⇒ .base ⇒ .base) (.base ⇒ .base ⇒ T))
      (combB hC .base (.base ⇒ .base) (.base ⇒ T))) (combK hC .base .base)
    let dropLast := M.app (M.app (combB hC (.base ⇒ .base ⇒ T) ((.base ⇒ .base) ⇒ .base ⇒ T)
      (.base ⇒ .base ⇒ T)) flipBK1) (combS hC .base .base T)
    let bRec := M.app (combB hC .base (.base ⇒ T) (.base ⇒ T)) (recAllPrefix hC hA m)
    let withArg := M.app (M.app (combB hC (.base ⇒ .base ⇒ T) (.base ⇒ .base ⇒ T)
      (.base ⇒ .base ⇒ T)) bRec) dropLast
    M.app (M.app (combB hC (.base ⇒ .base ⇒ T) (.base ⇒ .base ⇒ T) (.base ⇒ .base ⇒ T))
      (combC hC .base .base T)) withArg
private theorem eval_recAllPrefix_eq {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) :
    ∀ {m : ℕ} (F : M.carrier (.base ⇒ natFunType m)) (v : Fin m → M.natCarrier)
      (t : M.natCarrier),
      evalNatFun M (M.app (M.app (recAllPrefix hC hA m) F) (M.ofNat t)) v =
        M.evalNat1 (M.app (recBasePrefix hC hA)
          (M.app (M.app (combB hC .base (natFunType m) .base) (evalAtVec hC v)) F)) t
  | 0, F, v, t => by
    have hf : M.app (M.app (combB hC .base (natFunType 0) .base) (evalAtVec hC v)) F = F :=
      M.ext_app fun x ↦ by
        rw [app_combB, evalAtVec]
        change M.app (combI hC .base) (M.app F x : M.carrier .base) = M.app F x; rw [app_combI]
    rw [hf]; rfl
  | m + 1, F, v, t => by
    let F' := M.app (M.app (combS hC .base .base (natFunType m)) F)
      (M.app (combK hC .base .base) (M.ofNat (v (Fin.last m))))
    have hrec : evalNatFun M (M.app (M.app (recAllPrefix hC hA (m + 1)) F) (M.ofNat t)) v =
        evalNatFun M (M.app (M.app (recAllPrefix hC hA m) F') (M.ofNat t)) (v ∘ Fin.castSucc) := by
      conv_lhs => rw [← Fin.snoc_init_self v]
      rw [recAllPrefix, app_combB, evalNatFun_snoc, app_combC, app_combB, app_combB, app_combB,
        app_combC, app_combB]; rfl
    have hf_eq : M.app (M.app (combB hC .base (natFunType m) .base)
        (evalAtVec hC (v ∘ Fin.castSucc))) F' =
        M.app (M.app (combB hC .base (natFunType (m + 1)) .base) (evalAtVec hC v)) F := by
      refine M.ext_evalNat1 fun y ↦ ?_
      simp only [evalNat1_def, app_combB, toNat_app_evalAtVec, F']
      rw [app_combS, app_combK]
      conv_rhs => rw [← Fin.snoc_init_self v, evalNatFun_snoc]
      rfl
    rw [hrec, eval_recAllPrefix_eq hC hA F' (v ∘ Fin.castSucc) t, hf_eq]
private theorem add_ne_zero_iff_of_le_one {M₀ : Type*} [ExpArith M₀] {a b : M₀}
    (ha : a ≤ 1) (hb : b ≤ 1) : a + b ≠ 0 ↔ a = 1 ∨ b = 1 := by
  refine ⟨fun hnz ↦ by_contra fun hnor ↦ ?_, fun hdisj h0 ↦ ?_⟩
  · push Not at hnor
    rw [eq_zero_of_le_one_of_ne_one ha hnor.1, eq_zero_of_le_one_of_ne_one hb hnor.2] at hnz
    rw [add_zero] at hnz; exact hnz rfl
  · rcases hdisj with h1 | h2
    · have hlt : 0 < a + b := h1 ▸ lt_of_lt_of_le zero_lt_one le_self_add
      rw [h0] at hlt; exact lt_irrefl 0 hlt
    · have hlt : 0 < a + b := h2 ▸ lt_of_lt_of_le zero_lt_one le_add_self
      rw [h0] at hlt; exact lt_irrefl 0 hlt
private theorem qf_ind_01 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (P₀ : M.carrier (.base ⇒ .base)) (hle : ∀ t, M.evalNat1 P₀ t ≤ 1)
    (Q : M.natCarrier → Prop) (hQ : ∀ t, M.evalNat1 P₀ t = 1 ↔ Q t)
    (hb : Q 0) (hs : ∀ t, Q t → Q (t + 1)) : ∀ t, Q t := by
  let notZ := M.app (M.app (combC hC .base .base .base) (opEqInd hA)) (M.ofNat 0)
  let P' := M.app (M.app (combB hC .base .base .base) notZ) P₀
  have hP' : ∀ x, M.evalNat1 P' x = 0 ↔ Q x := fun x ↦ by
    simp only [P', notZ, evalNat1_def, app_combB, app_combC]
    rw [← M.ofNat_toNat (M.app P₀ (M.ofNat x)), ← evalNat1_def]
    exact (eqInd_zero_eq_zero_iff hA (hle x)).trans (hQ x)
  exact fun t ↦ (hP' t).mp
    (hQF P' ((hP' 0).mpr hb) (fun x hx ↦ (hP' (x + 1)).mpr (hs x ((hP' x).mp hx))) t)
private theorem qf_leInd_spec {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (f₁ f₂ : M.carrier (.base ⇒ .base)) (Q₁ Q₂ : M.natCarrier → Prop)
    (h₁ : ∀ t, M.evalNat1 f₁ t ≤ 1 ∧ (M.evalNat1 f₁ t = 1 ↔ Q₁ t))
    (h₂ : ∀ t, M.evalNat1 f₂ t ≤ 1 ∧ (M.evalNat1 f₂ t = 1 ↔ Q₂ t)) :
    ∀ t, M.evalNat1 (map2Op1 hC (opLeInd hA) f₁ f₂) t ≤ 1 ∧
      (M.evalNat1 (map2Op1 hC (opLeInd hA) f₁ f₂) t = 1 ↔ (Q₁ t → Q₂ t)) :=
  fun t ↦ by
    rw [evalNat1_map2Op1]
    exact ⟨eval_opLeInd_le hA _ _,
      (leInd_one_iff_imp hA (h₁ t).1 (h₂ t).1).trans (imp_congr (h₁ t).2 (h₂ t).2)⟩
private theorem recPrefix_spec {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {m : ℕ}
    (F : M.carrier (.base ⇒ natFunType m)) (v : Fin m → M.natCarrier)
    (hF : ∀ y : M.natCarrier, evalNatFun M F (Fin.snoc v y) ≤ 1) :
    ∀ t : M.natCarrier,
      evalNatFun M (M.app (M.app (recAllPrefix hC hA m) F) (M.ofNat t)) v ≤ 1 ∧
        (evalNatFun M (M.app (M.app (recAllPrefix hC hA m) F) (M.ofNat t)) v = 1 ↔
          ∀ y < t, evalNatFun M F (Fin.snoc v y) = 1) := by
  let fFun := M.app (M.app (combB hC .base (natFunType m) .base) (evalAtVec hC v)) F
  let gFun := M.app (recBasePrefix hC hA) fFun
  have hfFun : ∀ y, M.evalNat1 fFun y = evalNatFun M F (Fin.snoc v y) := fun y ↦ by
    simp only [fFun, evalNat1_def, app_combB, toNat_app_evalAtVec, evalNatFun_snoc]
  have hgFun : ∀ t, evalNatFun M (M.app (M.app (recAllPrefix hC hA m) F) (M.ofNat t)) v =
      M.evalNat1 gFun t := fun t ↦ eval_recAllPrefix_eq hC hA F v t
  have hg0 : M.evalNat1 gFun 0 = 1 := by
    dsimp only [gFun]; rw [evalNat1_def, recBasePrefix, app_combB, eval_opNatRec0_zero, toNat_ofNat]
  have hgsucc : ∀ t, M.evalNat1 gFun (t + 1) = M.evalNat1 gFun t * M.evalNat1 fFun t := fun t ↦ by
    dsimp only [gFun]; simp only [evalNat1_def, recBasePrefix, app_combB]
    rw [eval_opNatRec0_succ, app_combB, app_combC,
      ← M.ofNat_toNat (M.app fFun (M.ofNat t)),
      ← M.ofNat_toNat (M.app (M.app (M.app (opNatRec0 hA) (M.ofNat 1)) _) (M.ofNat t)),
      eval_opMul]
    simp only [toNat_ofNat]
  have hg_le : ∀ t, M.evalNat1 gFun t ≤ 1 := by
    refine qf_ind_01 hC hA hQF (map2Op1 hC (opLeInd hA) gFun (const1Op hC 1))
      (fun t ↦ by rw [evalNat1_map2Op1]; exact eval_opLeInd_le hA _ _)
      (fun t ↦ M.evalNat1 gFun t ≤ 1)
      (fun t ↦ by rw [evalNat1_map2Op1, evalNat1_const1Op, eval_opLeInd_eq_one_iff])
      (by rw [hg0]) (fun x hx ↦ ?_)
    rw [hgsucc x]; exact (mul_le_mul' hx (hfFun x ▸ hF x)).trans_eq (one_mul 1)
  have hg_fwd : ∀ y₀ t, y₀ < t → M.evalNat1 gFun t = 1 → M.evalNat1 fFun y₀ = 1 := by
    intro y₀
    let indLe := map2Op1 hC (opLeInd hA) (const1Op hC (y₀ + 1)) (combI hC .base)
    let indEq := map2Op1 hC (opEqInd hA) gFun (const1Op hC 1)
    let indA := map2Op1 hC (opMul hA) indLe indEq
    let indB := map2Op1 hC (opEqInd hA) (const1Op hC (M.evalNat1 fFun y₀)) (const1Op hC 1)
    have hLe (t) : M.evalNat1 indLe t ≤ 1 ∧ (M.evalNat1 indLe t = 1 ↔ y₀ + 1 ≤ t) := by
      dsimp only [indLe]; rw [evalNat1_map2Op1, evalNat1_const1Op]
      simp only [evalNat1_def, app_combI, toNat_ofNat]
      exact ⟨eval_opLeInd_le hA _ _, eval_opLeInd_eq_one_iff hA _ _⟩
    have hEq (t) : M.evalNat1 indEq t ≤ 1 ∧ (M.evalNat1 indEq t = 1 ↔ M.evalNat1 gFun t = 1) := by
      dsimp only [indEq]; rw [evalNat1_map2Op1, evalNat1_const1Op]
      exact ⟨eval_opEqInd_le hA _ _, eval_opEqInd_eq_one_iff hA _ _⟩
    have hA' (t) : M.evalNat1 indA t ≤ 1 ∧
        (M.evalNat1 indA t = 1 ↔ y₀ + 1 ≤ t ∧ M.evalNat1 gFun t = 1) := by
      dsimp only [indA]; rw [evalNat1_map2Op1, eval_opMul]
      refine ⟨(mul_le_mul' (hLe t).1 (hEq t).1).trans_eq (one_mul 1), ?_⟩
      rw [mul_eq_one_of_le_one (hLe t).1 (hEq t).1, (hLe t).2, (hEq t).2]
    have hB' (t) : M.evalNat1 indB t ≤ 1 ∧ (M.evalNat1 indB t = 1 ↔ M.evalNat1 fFun y₀ = 1) := by
      dsimp only [indB]; rw [evalNat1_map2Op1, evalNat1_const1Op, evalNat1_const1Op]
      exact ⟨eval_opEqInd_le hA _ _, eval_opEqInd_eq_one_iff hA _ _⟩
    have hP := qf_leInd_spec hC hA indA indB _ _ hA' hB'
    have hAll := qf_ind_01 hC hA hQF _ (fun t ↦ (hP t).1) _ (fun t ↦ (hP t).2)
      (fun ⟨hle, _⟩ ↦ absurd hle (not_le_of_gt (lt_of_le_of_lt zero_le (ExpArith.lt_add_one y₀))))
      (fun t ht ⟨hyt, hg1⟩ ↦ by
        rw [hgsucc t] at hg1
        obtain ⟨hgt1, hft1⟩ := (mul_eq_one_of_le_one (hg_le t) (hfFun t ▸ hF t)).mp hg1
        rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp (ExpArith.add_one_le_iff.mp hyt)) with
          hlt | rfl
        · exact ht ⟨by simpa using ExpArith.add_one_le_iff.mpr hlt, hgt1⟩
        · exact hft1)
    intro t hlt hg1; exact hAll t ⟨by simpa using ExpArith.add_one_le_iff.mpr hlt, hg1⟩
  have hg_bwd : ∀ t₀, (∀ y < t₀, M.evalNat1 fFun y = 1) → ∀ t ≤ t₀, M.evalNat1 gFun t = 1 := by
    intro t₀ hall
    let fL := map2Op1 hC (opLeInd hA) (combI hC .base) (const1Op hC t₀)
    let fR := map2Op1 hC (opEqInd hA) gFun (const1Op hC 1)
    have hP := qf_leInd_spec hC hA fL fR (fun t ↦ t ≤ t₀) (fun t ↦ M.evalNat1 gFun t = 1)
      (fun t ↦ by
        dsimp only [fL]; rw [evalNat1_map2Op1, evalNat1_const1Op]
        simp only [evalNat1_def, app_combI, toNat_ofNat]
        exact ⟨eval_opLeInd_le hA _ _, eval_opLeInd_eq_one_iff hA _ _⟩)
      (fun t ↦ by
        dsimp only [fR]; rw [evalNat1_map2Op1, evalNat1_const1Op]
        exact ⟨eval_opEqInd_le hA _ _, eval_opEqInd_eq_one_iff hA _ _⟩)
    exact qf_ind_01 hC hA hQF _ (fun t ↦ (hP t).1) _ (fun t ↦ (hP t).2) (fun _ ↦ hg0)
      (fun t ht ht1 ↦ by
        have hlt := ExpArith.add_one_le_iff.mp ht1
        rw [hgsucc t, ht (le_of_lt hlt), hall t hlt, one_mul])
  intro t
  refine ⟨hgFun t ▸ hg_le t, ⟨fun hg1 y hy ↦ ?_, fun hall ↦ ?_⟩⟩
  · rw [← hfFun]; exact hg_fwd y t hy (hgFun t ▸ hg1)
  · rw [hgFun t]; exact hg_bwd t (fun y hy ↦ hfFun y ▸ hall y hy) t le_rfl
private theorem compileL2Term {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    ∀ {m : ℕ} (t : L2Term m),
      ∃ T : M.carrier (natFunType m), ∀ v : Fin m → M.natCarrier, evalNatFun M T v = t.eval v
  | m, .var i => ⟨projNatFun hC i, fun v ↦ evalNatFun_projNatFun hC i v⟩
  | m, .zero => ⟨constNatFun hC m (M.ofNat 0), fun v ↦ evalNatFun_constNatFun hC m 0 v⟩
  | m, .one => ⟨constNatFun hC m (M.ofNat 1), fun v ↦ evalNatFun_constNatFun hC m 1 v⟩
  | m, .add t₁ t₂ => by
    obtain ⟨T₁, h₁⟩ := compileL2Term hC hA t₁; obtain ⟨T₂, h₂⟩ := compileL2Term hC hA t₂
    exact ⟨M.app (M.app (map2Op hC (opAdd hA) m) T₁) T₂,
      fun v ↦ by rw [evalNatFun_map2Op, h₁ v, h₂ v, eval_opAdd, L2Term.eval_add]⟩
  | m, .mul t₁ t₂ => by
    obtain ⟨T₁, h₁⟩ := compileL2Term hC hA t₁; obtain ⟨T₂, h₂⟩ := compileL2Term hC hA t₂
    exact ⟨M.app (M.app (map2Op hC (opMul hA) m) T₁) T₂,
      fun v ↦ by rw [evalNatFun_map2Op, h₁ v, h₂ v, eval_opMul, L2Term.eval_mul]⟩
  | m, .exp2 t => by
    obtain ⟨T, ht⟩ := compileL2Term hC hA t
    exact ⟨M.app (M.app (map1Op hC m) (opExp2 hA)) T,
      fun v ↦ by rw [evalNatFun_map1Op, ht v, eval_opExp2, L2Term.eval_exp2]⟩
private theorem compileSigma0 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) :
    ∀ {m k : ℕ} {φ : L2Formula m k} (_ : φ.IsSigma0) (S : Fin k → Set M.natCarrier),
      (∀ j, S j ∈ M.omegaModel) →
      ∃ F : M.carrier (natFunType m), ∀ v : Fin m → M.natCarrier,
        evalNatFun M F v ≤ 1 ∧ (evalNatFun M F v = 1 ↔ φ.Holds v S)
  | m, _, _, .falsum, _, _ => ⟨constNatFun hC m (M.ofNat 0), fun v ↦ by
      rw [evalNatFun_constNatFun]
      exact ⟨zero_le, ⟨fun h ↦ absurd h zero_ne_one, fun h ↦ h.elim⟩⟩⟩
  | m, _, _, .eq t₁ t₂, _, _ => by
    obtain ⟨T₁, h₁⟩ := compileL2Term hC hA t₁; obtain ⟨T₂, h₂⟩ := compileL2Term hC hA t₂
    exact ⟨M.app (M.app (map2Op hC (opEqInd hA) m) T₁) T₂, fun v ↦ by
      rw [evalNatFun_map2Op, h₁ v, h₂ v]
      exact ⟨eval_opEqInd_le hA _ _, (eval_opEqInd_eq_one_iff hA _ _).trans (by simp)⟩⟩
  | m, _, _, .le t₁ t₂, _, _ => by
    obtain ⟨T₁, h₁⟩ := compileL2Term hC hA t₁; obtain ⟨T₂, h₂⟩ := compileL2Term hC hA t₂
    exact ⟨M.app (M.app (map2Op hC (opLeInd hA) m) T₁) T₂, fun v ↦ by
      rw [evalNatFun_map2Op, h₁ v, h₂ v]
      exact ⟨eval_opLeInd_le hA _ _, (eval_opLeInd_eq_one_iff hA _ _).trans (by simp)⟩⟩
  | m, _, _, .mem j t, S, hS => by
    obtain ⟨χ, hχ⟩ := M.mem_omegaModel_iff.mp (hS j)
    obtain ⟨T, ht⟩ := compileL2Term hC hA t
    exact ⟨M.app (M.app (map2Op hC (opEqInd hA) m) (M.app (M.app (map1Op hC m) χ) T))
      (constNatFun hC m (M.ofNat 1)), fun v ↦ by
      rw [evalNatFun_map2Op, evalNatFun_map1Op, evalNatFun_constNatFun, ht v]
      exact ⟨eval_opEqInd_le hA _ _, (eval_opEqInd_eq_one_iff hA _ 1).trans
        ((hχ (t.eval v)).symm.trans (by simp))⟩⟩
  | m, _, _, .imp h₁ h₂, S, hS => by
    obtain ⟨F₁, hF₁⟩ := compileSigma0 hC hA hQF h₁ S hS
    obtain ⟨F₂, hF₂⟩ := compileSigma0 hC hA hQF h₂ S hS
    refine ⟨M.app (M.app (map2Op hC (opLeInd hA) m) F₁) F₂, fun v ↦ ?_⟩
    rw [evalNatFun_map2Op]
    exact ⟨eval_opLeInd_le hA _ _, (leInd_one_iff_imp hA (hF₁ v).1 (hF₂ v).1).trans
      (imp_congr (hF₁ v).2 (hF₂ v).2)⟩
  | m, _, _, .bdAllLe b hψ, S, hS => by
    obtain ⟨F, hF⟩ := compileSigma0 hC hA hQF hψ S hS
    obtain ⟨B, hB⟩ := compileL2Term hC hA b
    let B1 := M.app (M.app (map2Op hC (opAdd hA) m) B) (constNatFun hC m (M.ofNat 1))
    let G := M.app (M.app (substFirstOp hC m) (M.app (recAllPrefix hC hA m) F)) B1
    refine ⟨G, fun v ↦ ?_⟩
    have hB1 : evalNatFun M B1 v = b.eval v + 1 := by
      simp only [B1, evalNatFun_map2Op, evalNatFun_constNatFun, hB v, eval_opAdd]
    have hG : evalNatFun M G v =
        evalNatFun M (M.app (M.app (recAllPrefix hC hA m) F) (M.ofNat (b.eval v + 1))) v := by
      simp only [G, evalNatFun_substFirstOp, hB1]
    rw [hG]
    obtain ⟨hle, hiff⟩ :=
      recPrefix_spec hC hA hQF F v (fun y ↦ (hF (Fin.snoc v y)).1) (b.eval v + 1)
    refine ⟨hle, hiff.trans ?_⟩; simp only [L2Formula.holds_bdAllLe]
    exact forall_congr' fun y ↦ ⟨fun h hy ↦ ((hF _).2).mp (h (ExpArith.lt_add_one_iff.mpr hy)),
      fun h hy ↦ ((hF _).2).mpr (h (ExpArith.lt_add_one_iff.mp hy))⟩
  | m, _, _, .bdExLe b hψ, S, hS => by
    obtain ⟨F, hF⟩ := compileSigma0 hC hA hQF hψ S hS
    obtain ⟨B, hB⟩ := compileL2Term hC hA b
    let notF := M.app (M.app (map2Op hC (opEqInd hA) (m + 1)) F)
      (constNatFun hC (m + 1) (M.ofNat 0))
    let B1 := M.app (M.app (map2Op hC (opAdd hA) m) B) (constNatFun hC m (M.ofNat 1))
    let Gall := M.app (M.app (substFirstOp hC m) (M.app (recAllPrefix hC hA m) notF)) B1
    let G := M.app (M.app (map2Op hC (opEqInd hA) m) Gall) (constNatFun hC m (M.ofNat 0))
    have hnotF (w) : evalNatFun M notF w ≤ 1 ∧
        (evalNatFun M notF w = 1 ↔ evalNatFun M F w ≠ 1) := by
      simp only [notF, evalNatFun_map2Op, evalNatFun_constNatFun]
      exact ⟨eval_opEqInd_le hA _ _, (eval_opEqInd_eq_one_iff hA _ 0).trans
        ⟨fun h0 h1 ↦ zero_ne_one (h0 ▸ h1), fun hne ↦ eq_zero_of_le_one_of_ne_one (hF w).1 hne⟩⟩
    refine ⟨G, fun v ↦ ?_⟩
    have hB1 : evalNatFun M B1 v = b.eval v + 1 := by
      simp only [B1, evalNatFun_map2Op, evalNatFun_constNatFun, hB v, eval_opAdd]
    have hGall_ev : evalNatFun M Gall v =
        evalNatFun M (M.app (M.app (recAllPrefix hC hA m) notF) (M.ofNat (b.eval v + 1))) v := by
      simp only [Gall, evalNatFun_substFirstOp, hB1]
    obtain ⟨hle_all, hiff_all⟩ :=
      recPrefix_spec hC hA hQF notF v (fun y ↦ (hnotF (Fin.snoc v y)).1) (b.eval v + 1)
    rw [← hGall_ev] at hle_all hiff_all
    simp only [G, evalNatFun_map2Op, evalNatFun_constNatFun]
    refine ⟨eval_opEqInd_le hA _ _, (eval_opEqInd_eq_one_iff hA _ 0).trans ?_⟩
    have hz_iff : evalNatFun M Gall v = 0 ↔ evalNatFun M Gall v ≠ 1 :=
      ⟨fun h0 ↦ h0.symm ▸ zero_ne_one, eq_zero_of_le_one_of_ne_one hle_all⟩
    rw [hz_iff, ne_eq, hiff_all]; push Not; simp only [L2Formula.holds_bdExLe]
    exact exists_congr fun y ↦ ⟨fun ⟨hy, hy1⟩ ↦ ⟨ExpArith.lt_add_one_iff.mp hy,
        ((hF _).2).mp (by_contra fun hne ↦ hy1 ((hnotF _).2.mpr hne))⟩,
      fun ⟨hy, hhold⟩ ↦ ⟨ExpArith.lt_add_one_iff.mpr hy,
        fun h1 ↦ (hnotF _).2.mp h1 (((hF _).2).mpr hhold)⟩⟩
private theorem curryLast2 {M : TypeStructure} (hC : M.HasCombinators) {m : ℕ}
    (F : M.carrier (natFunType (m + 2))) (v : Fin m → M.natCarrier) :
    ∃ G : M.carrier (.base ⇒ .base ⇒ .base), ∀ x p : M.natCarrier,
      M.toNat (M.app (M.app G (M.ofNat x)) (M.ofNat p)) =
        evalNatFun M F (Fin.snoc (Fin.snoc v x) p) := by
  let ev := evalAtVec hC v; let F_arr : M.carrier (.base ⇒ .base ⇒ natFunType m) := F
  let b1 := combB hC .base (natFunType m) .base
  let b2 := combB hC .base (.base ⇒ natFunType m) (.base ⇒ .base)
  let G := M.app (combC hC .base .base .base) (M.app (M.app b2 (M.app b1 ev)) F_arr)
  refine ⟨G, fun x p ↦ ?_⟩
  simp only [G, app_combC, app_combB, b2, b1]; rw [toNat_app_evalAtVec hC v]
  let Fp : M.carrier (natFunType (m + 1)) := M.app F_arr (M.ofNat p)
  exact (evalNatFun_snoc M Fp v x).symm.trans (evalNatFun_snoc M F (Fin.snoc v x) p).symm

/-- Quantifier-free choice $\mathsf{QF\text{-}AC}^{0,0}$ derived from `ModelsQFAC10` and
`HasCombinators`: given $P : 0 \to 0 \to 0$ with $\forall x,\;\exists y,\;P(x, y) = 0$, there is a
type-$1$ selector $g : 0 \to 0$ in `M` with $\forall x,\;P(x, g(x)) = 0$. -/
theorem ModelsQFAC10.exists_natFun {M : TypeStructure} (hC : M.HasCombinators)
    (hAC : M.ModelsQFAC10) (P : M.carrier (.base ⇒ .base ⇒ .base))
    (htot : ∀ x : M.natCarrier, ∃ y : M.natCarrier, M.evalNat1 (M.app P (M.ofNat x)) y = 0) :
    ∃ g : M.carrier (.base ⇒ .base),
      ∀ x : M.natCarrier, M.evalNat1 (M.app P (M.ofNat x)) (M.evalNat1 g x) = 0 := by
  let eval0 : M.carrier ((.base ⇒ .base) ⇒ .base) :=
    M.app (M.app (combC hC (.base ⇒ .base) .base .base) (combI hC (.base ⇒ .base))) (M.ofNat 0)
  let Q : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
    M.app (M.app (combB hC (.base ⇒ .base) .base (.base ⇒ .base)) P) eval0
  obtain ⟨Y, hY⟩ := hAC Q fun f ↦ by
    have hq : M.app Q f = M.app P (M.ofNat (M.toNat (M.app f (M.ofNat 0)))) := by
      simp only [Q, eval0, app_combB, app_combC, app_combI, ofNat_toNat]
    rw [hq]; exact htot _
  let g : M.carrier (.base ⇒ .base) :=
    M.app (M.app (combB hC .base (.base ⇒ .base) .base) Y) (combK hC .base .base)
  refine ⟨g, fun x ↦ ?_⟩
  have hg := hY (M.app (combK hC .base .base) (M.ofNat x))
  have hq : M.app Q (M.app (combK hC .base .base) (M.ofNat x)) = M.app P (M.ofNat x) := by
    simp only [Q, eval0, app_combB, app_combC, app_combI, app_combK]
  simpa only [hq, g, evalNat1_def, app_combB] using hg

/-- Every `TypeStructure` modeling $\mathsf{RCA}_0^\omega$ induces a second-order model
`(M.natCarrier, M.omegaModel)` satisfying $\mathsf{RCA}_0$. -/
theorem IsRCA0Omega.modelsRCA0 {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    ModelsRCA0 M.natCarrier M.omegaModel := by
  rcases hRCA with ⟨hC, hA, hQF, hAC10, hI1⟩
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := fun φ hφ ↦ hI1 φ (.of_isSigma0 hφ)
  refine ⟨⟨hI0, ?_⟩, hI1⟩
  intro m k φ ψ hφ hψ v S hS hequiv
  obtain ⟨θ₁, hθ₁, h₁⟩ := exists_single_ex_of_isSigma1 hI0 hφ
  obtain ⟨θ₂, hθ₂, h₂⟩ := exists_single_all_of_isPi1 hI0 hψ
  obtain ⟨F₁, hF₁⟩ := compileSigma0 hC hA hQF hθ₁ S hS
  obtain ⟨F₂, hF₂⟩ := compileSigma0 hC hA hQF hθ₂.not S hS
  obtain ⟨G₁, hG₁⟩ := curryLast2 hC F₁ v; obtain ⟨G₂, hG₂⟩ := curryLast2 hC F₂ v
  let G₁' : M.carrier (natFunType 2) := G₁; let G₂' : M.carrier (natFunType 2) := G₂
  let chk2 : M.carrier (natFunType 2) := M.app (M.app (map2Op hC (opEqInd hA) 2)
    (M.app (M.app (map2Op hC (opAdd hA) 2) G₁') G₂')) (constNatFun hC 2 (M.ofNat 0))
  let chk : M.carrier (.base ⇒ .base ⇒ .base) := chk2
  have hP_zero_iff (x p : M.natCarrier) :
      M.evalNat1 (M.app chk (M.ofNat x)) p = 0 ↔
        evalNatFun M F₁ (Fin.snoc (Fin.snoc v x) p) = 1 ∨
          evalNatFun M F₂ (Fin.snoc (Fin.snoc v x) p) = 1 := by
    have hev : M.evalNat1 (M.app chk (M.ofNat x)) p = evalNatFun M chk2 ![p, x] := rfl
    rw [hev]
    simp only [chk2, evalNatFun_map2Op, evalNatFun_constNatFun, eval_opAdd]
    have hg12 : evalNatFun M G₁' ![p, x] = evalNatFun M F₁ (Fin.snoc (Fin.snoc v x) p) ∧
        evalNatFun M G₂' ![p, x] = evalNatFun M F₂ (Fin.snoc (Fin.snoc v x) p) :=
      ⟨hG₁ x p, hG₂ x p⟩
    rw [hg12.1, hg12.2, eqInd_zero_ne_zero_iff hA]
    exact add_ne_zero_iff_of_le_one (hF₁ _).1 (hF₂ _).1
  have htot (x : M.natCarrier) : ∃ p : M.natCarrier, M.evalNat1 (M.app chk (M.ofNat x)) p = 0 := by
    by_cases hx : φ.Holds (Fin.snoc v x) S
    · obtain ⟨p, hp⟩ := (h₁ (Fin.snoc v x) S).mp hx
      exact ⟨p, (hP_zero_iff x p).mpr (Or.inl ((hF₁ _).2.mpr hp))⟩
    · have hnp : ¬ ψ.Holds (Fin.snoc v x) S := mt (hequiv x).mpr hx
      rw [h₂ (Fin.snoc v x) S] at hnp; push Not at hnp
      obtain ⟨p, hp⟩ := hnp
      exact ⟨p, (hP_zero_iff x p).mpr (Or.inr ((hF₂ _).2.mpr (by simpa using hp)))⟩
  obtain ⟨yFun, hyFun⟩ := hAC10.exists_natFun hC chk htot
  let χ := M.app (M.app (combS hC .base .base .base) G₁) yFun
  refine M.mem_omegaModel_iff.mpr ⟨χ, fun x ↦ ?_⟩
  have hχ : M.evalNat1 χ x = evalNatFun M F₁ (Fin.snoc (Fin.snoc v x) (M.evalNat1 yFun x)) := by
    simp only [χ, evalNat1_def, app_combS, ← hG₁ x, ofNat_toNat]
  have hy_disj : evalNatFun M F₁ (Fin.snoc (Fin.snoc v x) (M.evalNat1 yFun x)) = 1 ∨
      evalNatFun M F₂ (Fin.snoc (Fin.snoc v x) (M.evalNat1 yFun x)) = 1 :=
    (hP_zero_iff x (M.evalNat1 yFun x)).mp (hyFun x)
  rw [Set.mem_ofPred_eq, hχ]
  refine ⟨fun hx ↦ hy_disj.elim (fun h1 ↦ h1) fun h2 ↦ ?_, fun h1 ↦ ?_⟩
  · have hnot := (hF₂ _).2.mp h2; simp only [L2Formula.holds_not] at hnot
    exact absurd ((hequiv x).mp hx) (by rw [h₂]; exact fun hall ↦ hnot (hall _))
  · exact (h₁ (Fin.snoc v x) S).mpr ⟨M.evalNat1 yFun x, (hF₁ _).2.mp h1⟩

end TypeStructure

end RCA0Reduction

section HigherOrderPrinciples

namespace TypeStructure

/-- Predicate asserting that `E` realizes Kleene's $(\exists^2)$ inside `M`. -/
def IsKleeneExists2On (M : TypeStructure) (E : M.carrier ((.base ⇒ .base) ⇒ .base)) : Prop :=
  (∀ f : M.carrier (.base ⇒ .base), M.evalApp2 E f ≤ 1) ∧
    ∀ f : M.carrier (.base ⇒ .base),
      (M.evalApp2 E f = 0 ↔ ∃ n : M.natCarrier, M.evalNat1 f n = 0)
@[simp, grind =] theorem isKleeneExists2On_iff {M : TypeStructure}
    {E : M.carrier ((.base ⇒ .base) ⇒ .base)} :
    M.IsKleeneExists2On E ↔ (∀ f, M.evalApp2 E f ≤ 1) ∧
      ∀ f, (M.evalApp2 E f = 0 ↔ ∃ n, M.evalNat1 f n = 0) := Iff.rfl
/-- Principle $(\exists^2)$ on `M`. -/
def ModelsExists2 (M : TypeStructure) : Prop :=
  ∃ E : M.carrier ((.base ⇒ .base) ⇒ .base), M.IsKleeneExists2On E
@[simp, grind =] theorem modelsExists2_iff {M : TypeStructure} :
    M.ModelsExists2 ↔ ∃ E, M.IsKleeneExists2On E := Iff.rfl
/-- Weak search functional principle $(\mu_0)$ on `M`. -/
def ModelsMu0 (M : TypeStructure) : Prop :=
  ∃ μ₀ : M.carrier ((.base ⇒ .base) ⇒ .base),
    ∀ f : M.carrier (.base ⇒ .base),
      (∃ n : M.natCarrier, M.evalNat1 f n = 0) → M.evalNat1 f (M.evalApp2 μ₀ f) = 0
/-- Feferman's least-zero search functional principle $(\mu)$ on `M`. -/
def ModelsMu (M : TypeStructure) : Prop :=
  ∃ μ : M.carrier ((.base ⇒ .base) ⇒ .base),
    ∀ f : M.carrier (.base ⇒ .base),
      (∃ n : M.natCarrier, M.evalNat1 f n = 0) →
        M.evalNat1 f (M.evalApp2 μ f) = 0 ∧
          ∀ t : M.natCarrier, t < M.evalApp2 μ f → M.evalNat1 f t ≠ 0
/-- Feferman's $(\mu)$ implies $(\mu_0)$ on every `TypeStructure`. -/
theorem ModelsMu.modelsMu0 {M : TypeStructure} (hμ : M.ModelsMu) : M.ModelsMu0 :=
  let ⟨μ, h⟩ := hμ; ⟨μ, fun f hf ↦ (h f hf).1⟩
/-- Over `HasCombinators` and `HasArithOps`, $(\mu_0)$ implies $(\exists^2)$. -/
theorem ModelsMu0.modelsExists2 {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hμ : M.ModelsMu0) : M.ModelsExists2 := by
  obtain ⟨μ₀, hμ₀⟩ := hμ
  let fAtMu0 := M.app (M.app (combS hC (.base ⇒ .base) .base .base) (combI hC (.base ⇒ .base))) μ₀
  let eqZero := M.app (M.app (combC hC .base .base .base) (opEqInd hA)) (M.ofNat 0)
  let b := combB hC (.base ⇒ .base) .base .base
  let E := M.app (M.app b eqZero) (M.app (M.app b eqZero) fAtMu0)
  have heqZ_le : ∀ x, M.evalNat1 eqZero x ≤ 1 := fun x ↦ by
    simp only [eqZero, evalNat1_def, app_combC]; exact eval_opEqInd_le hA x 0
  have heqZ_zero : ∀ x, M.evalNat1 eqZero x = 0 ↔ x ≠ 0 := fun x ↦ by
    simp only [eqZero, evalNat1_def, app_combC]; exact eqInd_zero_ne_zero_iff hA x
  refine ⟨E, fun f ↦ ?_, fun f ↦ ?_⟩
  · simp only [E, evalApp2_def, app_combB, b]
    rw [← M.ofNat_toNat (M.app eqZero (M.app fAtMu0 f)), ← evalNat1_def]; exact heqZ_le _
  · simp only [E, evalApp2_def, app_combB, b, fAtMu0, app_combS, app_combI]
    have h1 : M.toNat (M.app eqZero (M.app eqZero (M.app f (M.app μ₀ f)))) =
        M.evalNat1 eqZero (M.evalNat1 eqZero (M.evalNat1 f (M.evalApp2 μ₀ f))) := by
      simp only [evalNat1_def, evalApp2_def, ofNat_toNat]
    rw [h1, heqZ_zero, ne_eq, heqZ_zero, not_not]
    exact ⟨fun hf0 ↦ ⟨M.evalApp2 μ₀ f, hf0⟩, hμ₀ f⟩
/-- Over `HasCombinators`, Feferman's $(\mu)$ implies $\mathsf{QF\text{-}AC}^{1,0}$. -/
theorem ModelsMu.modelsQFAC10 {M : TypeStructure} (hC : M.HasCombinators) (hμ : M.ModelsMu) :
    M.ModelsQFAC10 := by
  obtain ⟨μ, hμ⟩ := hμ
  intro P htot
  refine ⟨M.app (M.app (combB hC (.base ⇒ .base) (.base ⇒ .base) .base) μ) P, fun f ↦ ?_⟩
  rw [app_combB]; exact (hμ (M.app P f) (htot f)).1
/-- Higher-order arithmetical comprehension subsystem $\mathsf{ACA}_0^\omega$. -/
def IsACA0Omega (M : TypeStructure) : Prop :=
  M.IsRCA0Omega ∧ M.ModelsExists2 ∧ ModelsACA0 M.natCarrier M.omegaModel
@[simp, grind =] theorem isACA0Omega_iff {M : TypeStructure} :
    M.IsACA0Omega ↔ M.IsRCA0Omega ∧ M.ModelsExists2 ∧ ModelsACA0 M.natCarrier M.omegaModel :=
  Iff.rfl
/-- Full second-order finite-type system $\mathsf{Z}_2^\omega$ (`IsZ2Omega`). -/
def IsZ2Omega (M : TypeStructure) : Prop :=
  M.IsACA0Omega ∧ ModelsZ2 M.natCarrier M.omegaModel
@[simp, grind =] theorem isZ2Omega_iff {M : TypeStructure} :
    M.IsZ2Omega ↔ M.IsACA0Omega ∧ ModelsZ2 M.natCarrier M.omegaModel := Iff.rfl
/-- `T : M.carrier (.base ⇒ .base)` codes a binary tree over `M.natCarrier`. -/
def IsCodedBinTree (M : TypeStructure) (T : M.carrier (.base ⇒ .base)) : Prop :=
  ∀ n c : M.natCarrier, c < ExpArith.exp2 n → M.evalNat1 T (ExpArith.mPair n c) = 1 →
    (∀ i < n, ExpArith.seqAt 1 c i < 2) ∧
      ∀ k ≤ n, M.evalNat1 T (ExpArith.mPair k (ExpArith.seqPrefix 1 c k)) = 1
/-- `T : M.carrier (.base ⇒ .base)` codes an infinite binary tree over `M.natCarrier`. -/
def IsInfCodedBinTree (M : TypeStructure) (T : M.carrier (.base ⇒ .base)) : Prop :=
  M.IsCodedBinTree T ∧ ∀ n, ∃ c < ExpArith.exp2 n, M.evalNat1 T (ExpArith.mPair n c) = 1
/-- `f : M.carrier (.base ⇒ .base)` is an infinite binary branch of `T`. -/
def IsBinBranch (M : TypeStructure) (T f : M.carrier (.base ⇒ .base)) : Prop :=
  M.IsBinSeq f ∧ ∀ n : M.natCarrier, ∃ c < ExpArith.exp2 n,
    (∀ i < n, ExpArith.seqAt 1 c i = M.evalNat1 f i) ∧ M.evalNat1 T (ExpArith.mPair n c) = 1
/-- Uniform Weak König's Lemma ($\mathsf{WKL}$) on `M`. -/
def ModelsWKL (M : TypeStructure) : Prop :=
  ∃ WKL : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)),
    ∀ T, M.IsInfCodedBinTree T → M.IsBinBranch T (M.app WKL T)
/-- Uniform modulus of continuity ($\mathsf{MUC}$) on Cantor space in `M`. -/
def ModelsMUC (M : TypeStructure) : Prop :=
  ∃ Φ : M.carrier (((.base ⇒ .base) ⇒ .base) ⇒ .base),
    ∀ F f g, M.IsBinSeq f → M.IsBinSeq g →
      (∀ i < M.toNat (M.app Φ F), M.evalNat1 f i = M.evalNat1 g i) → M.app F f = M.app F g
/-- Countable-injection principle $\mathsf{C}_{\mathrm{inj}}$ on Cantor space in `M`. -/
def ModelsCInj (M : TypeStructure) : Prop :=
  ∃ Φ : M.carrier ((.base ⇒ .base) ⇒ .base),
    ∀ f g, M.IsBinSeq f → M.IsBinSeq g → M.app Φ f = M.app Φ g → f = g
/-- Countable-bijection principle $\mathsf{C}_{\mathrm{bij}}$ on Cantor space in `M`. -/
def ModelsCBij (M : TypeStructure) : Prop :=
  ∃ Φ : M.carrier ((.base ⇒ .base) ⇒ .base),
    (∀ f g, M.IsBinSeq f → M.IsBinSeq g → M.app Φ f = M.app Φ g → f = g) ∧
    (∀ n : M.natCarrier, ∃ f, M.IsBinSeq f ∧ M.app Φ f = M.ofNat n)
/-- $\mathsf{C}_{\mathrm{bij}}$ implies $\mathsf{C}_{\mathrm{inj}}$ in every `TypeStructure`. -/
theorem ModelsCBij.modelsCInj {M : TypeStructure} (h : M.ModelsCBij) : M.ModelsCInj :=
  let ⟨Φ, hinj, _⟩ := h; ⟨Φ, hinj⟩
/-- Countable-enumeration principle $\mathsf{C}_{\mathrm{enum}}$ on Cantor space in `M`. -/
def ModelsCEnum (M : TypeStructure) : Prop :=
  ∃ Φ : M.carrier (.base ⇒ .base ⇒ .base),
    ∀ g, M.IsBinSeq g → ∃ n : M.natCarrier, M.app Φ (M.ofNat n) = g
/-- Cantor diagonalization: every `TypeStructure` modeling $\mathsf{RCA}_0^\omega$ refutes
$\mathsf{C}_{\mathrm{enum}}$. -/
theorem IsRCA0Omega.not_modelsCEnum {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    ¬ M.ModelsCEnum := by
  rintro ⟨Φ, hΦ⟩; obtain ⟨hC, hA, _, _, _⟩ := hRCA
  let diag := M.app (M.app (combS hC .base .base .base) Φ) (combI hC .base)
  let eqZero := M.app (M.app (combC hC .base .base .base) (opEqInd hA)) (M.ofNat 0)
  let g := M.app (M.app (combB hC .base .base .base) eqZero) diag
  have hg_bin : M.IsBinSeq g := fun x ↦ by
    simp only [g, diag, eqZero, evalNat1_def, app_combB, app_combC]
    rw [← M.ofNat_toNat (M.app (M.app (M.app (combS hC .base .base .base) Φ) (combI hC .base))
      (M.ofNat x))]
    exact eval_opEqInd_le hA _ 0
  obtain ⟨n, hn⟩ := hΦ g hg_bin
  have hgn := congrArg (fun h ↦ M.evalNat1 h n) hn
  have hdiag : M.evalNat1 g n = M.toNat (M.app (M.app (opEqInd hA)
      (M.ofNat (M.evalNat1 (M.app Φ (M.ofNat n)) n))) (M.ofNat 0)) := by
    simp only [g, diag, eqZero, evalNat1_def, app_combB, app_combS, app_combI, app_combC,
      ofNat_toNat]
  rw [hgn] at hdiag
  by_cases h0 : M.evalNat1 g n = 0
  · have h1 := (eval_opEqInd_eq_one_iff hA (M.evalNat1 g n) 0).mpr h0
    rw [← hdiag, h0] at h1; exact zero_ne_one h1
  · have h1 := le_antisymm (hg_bin n)
      (by simpa using ExpArith.add_one_le_iff.mpr (lt_of_le_of_ne zero_le (Ne.symm h0)))
    rw [hdiag] at h1; exact h0 ((eval_opEqInd_eq_one_iff hA (M.evalNat1 g n) 0).mp h1)
end TypeStructure
end HigherOrderPrinciples

section FullModelAndHenkinBridge
namespace TypeStructure

/-- The canonical full standard finite-type structure over $\mathbb{N}$, interpreting each
`σ : SimpleType` as `SimpleType.carrier σ` (`σ.interp ℕ`). -/
def full : TypeStructure where
  natCarrier := ℕ; expArith := instExpArithNat; carrier := SimpleType.carrier
  natEquiv := Equiv.refl ℕ; app f x := f x; app_injective h := h
/-- Default inhabitant `TypeStructure.full` of `TypeStructure`. -/
instance instInhabited : Inhabited TypeStructure := ⟨full⟩
@[simp, grind =] theorem full_natCarrier : full.natCarrier = ℕ := rfl
@[simp, grind =] theorem full_carrier (σ : SimpleType) : full.carrier σ = σ.carrier := rfl
@[simp, grind =] theorem full_ofNat (n : ℕ) : full.ofNat n = (n : full.carrier .base) := rfl
@[simp, grind =] theorem full_toNat (n : full.carrier .base) : full.toNat n = (n : ℕ) := rfl
@[simp, grind =] theorem full_evalNat (n : ℕ) : full.evalNat n = (n : full.carrier .base) := rfl
@[simp, grind =] theorem full_app {σ τ : SimpleType} (f : full.carrier (σ ⇒ τ))
    (x : full.carrier σ) : full.app f x = (f : full.carrier σ → full.carrier τ) x := rfl
@[simp, grind =] theorem full_evalNat1 (f : ℕ → ℕ) (x : ℕ) :
    full.evalNat1 (f : full.carrier (.base ⇒ .base)) x = f x := rfl
@[simp, grind =] theorem full_evalApp2 (G : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) :
    full.evalApp2 (G : full.carrier ((.base ⇒ .base) ⇒ .base))
      (f : full.carrier (.base ⇒ .base)) = G f := rfl
@[simp, grind =] theorem full_evalApp2Fun (Y : (ℕ → ℕ) → ℕ → ℕ) (f : ℕ → ℕ) :
    full.evalApp2Fun (Y : full.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base))
      (f : full.carrier (.base ⇒ .base)) = (Y f : full.carrier (.base ⇒ .base)) := rfl
@[simp, grind =] theorem full_omegaModel : full.omegaModel = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun X ↦ full.mem_omegaModel_iff.mpr ?_
  let χ : ℕ → ℕ := fun n ↦ if n ∈ X then 1 else 0
  refine ⟨(χ : full.carrier (.base ⇒ .base)), fun n ↦ ?_⟩
  change n ∈ X ↔ χ n = 1; by_cases hn : n ∈ X <;> simp [χ]
/-- Equivalence identifying `M.carrier .base` with `ℕ` when `M.natCarrier = ℕ`. -/
def natBaseEquiv (M : TypeStructure) (hnat : M.natCarrier = ℕ) : M.carrier .base ≃ ℕ :=
  M.natEquiv.trans (Equiv.cast hnat)
/-- Sequence `ℕ → ℕ` induced by `f : M.carrier (.base ⇒ .base)` when `M.natCarrier = ℕ`. -/
def seqFun (M : TypeStructure) (hnat : M.natCarrier = ℕ)
    (f : M.carrier (.base ⇒ .base)) (n : ℕ) : ℕ :=
  M.natBaseEquiv hnat (M.app f ((M.natBaseEquiv hnat).symm n))
theorem seqFun_def (M : TypeStructure) (hnat : M.natCarrier = ℕ)
    (f : M.carrier (.base ⇒ .base)) (n : ℕ) :
    M.seqFun hnat f n = M.natBaseEquiv hnat (M.app f ((M.natBaseEquiv hnat).symm n)) := rfl
@[simp, grind =] theorem full_seqFun (f : ℕ → ℕ) :
    full.seqFun rfl (f : full.carrier (.base ⇒ .base)) = f := rfl
/-- `M.seqFun hnat` is injective on `M.carrier (.base ⇒ .base)`. -/
theorem seqFun_injective (M : TypeStructure) (hnat : M.natCarrier = ℕ) :
    Function.Injective (M.seqFun hnat) := by
  intro f₁ f₂ h; refine M.ext_app fun x ↦ ?_
  have hx := congrFun h (M.natBaseEquiv hnat x)
  simp only [seqFun_def, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq] at hx; exact hx
/-- Type-2 Baire functional `(ℕ → ℕ) → ℕ` induced by `G` when `M.natCarrier = ℕ`. -/
noncomputable def type2Fun1 (M : TypeStructure) (hnat : M.natCarrier = ℕ)
    (G : M.carrier ((.base ⇒ .base) ⇒ .base)) (s : ℕ → ℕ) : ℕ := by
  classical exact if h : ∃ f : M.carrier (.base ⇒ .base), M.seqFun hnat f = s then
    M.natBaseEquiv hnat (M.app G (Classical.choose h)) else 0
@[simp, grind =] theorem type2Fun1_seqFun (M : TypeStructure) (hnat : M.natCarrier = ℕ)
    (G : M.carrier ((.base ⇒ .base) ⇒ .base)) (f : M.carrier (.base ⇒ .base)) :
    M.type2Fun1 hnat G (M.seqFun hnat f) = M.natBaseEquiv hnat (M.app G f) := by
  classical
  have hex : ∃ f' : M.carrier (.base ⇒ .base), M.seqFun hnat f' = M.seqFun hnat f := ⟨f, rfl⟩
  rw [type2Fun1, dite_eq_left hex, M.seqFun_injective hnat (Classical.choose_spec hex)]
@[simp, grind =] theorem full_type2Fun1 (G : (ℕ → ℕ) → ℕ) :
    full.type2Fun1 rfl (G : full.carrier ((.base ⇒ .base) ⇒ .base)) = G := by
  funext s
  have h1 := full.type2Fun1_seqFun rfl (G : full.carrier ((.base ⇒ .base) ⇒ .base))
    (s : full.carrier (.base ⇒ .base))
  rw [full_seqFun] at h1; exact h1
/-- Parameterized type-2 functional `(ℕ → ℕ) → ℕ → ℕ` induced by `Y` when `M.natCarrier = ℕ`. -/
noncomputable def type2Fun2 (M : TypeStructure) (hnat : M.natCarrier = ℕ)
    (Y : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base)) (s : ℕ → ℕ) : ℕ → ℕ := by
  classical exact if h : ∃ f : M.carrier (.base ⇒ .base), M.seqFun hnat f = s then
    M.seqFun hnat (M.app Y (Classical.choose h)) else fun _ ↦ 0
@[simp, grind =] theorem type2Fun2_seqFun (M : TypeStructure) (hnat : M.natCarrier = ℕ)
    (Y : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base)) (f : M.carrier (.base ⇒ .base)) :
    M.type2Fun2 hnat Y (M.seqFun hnat f) = M.seqFun hnat (M.app Y f) := by
  classical
  have hex : ∃ f' : M.carrier (.base ⇒ .base), M.seqFun hnat f' = M.seqFun hnat f := ⟨f, rfl⟩
  rw [type2Fun2, dite_eq_left hex, M.seqFun_injective hnat (Classical.choose_spec hex)]
@[simp, grind =] theorem full_type2Fun2 (Y : (ℕ → ℕ) → ℕ → ℕ) :
    full.type2Fun2 rfl (Y : full.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base)) = Y := by
  funext s
  have h1 := full.type2Fun2_seqFun rfl (Y : full.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base))
    (s : full.carrier (.base ⇒ .base))
  rw [full_seqFun] at h1; exact h1

/-- Type-3 functional `((ℕ → ℕ) → ℕ) → ℕ` induced by `E₃` when `M.natCarrier = ℕ`. -/
noncomputable def type3Fun (M : TypeStructure) (hnat : M.natCarrier = ℕ)
    (E₃ : M.carrier (((.base ⇒ .base) ⇒ .base) ⇒ .base)) (F : (ℕ → ℕ) → ℕ) : ℕ := by
  classical exact if h : ∃ G : M.carrier ((.base ⇒ .base) ⇒ .base), M.type2Fun1 hnat G = F then
    M.natBaseEquiv hnat (M.app E₃ (Classical.choose h)) else 0

/-- Projects a `TypeStructure` with `M.natCarrier = ℕ` to a seven-sorted `HenkinHierarchy`. -/
noncomputable def toHenkinHierarchy (M : TypeStructure) (hnat : M.natCarrier = ℕ) :
    HenkinHierarchy where
  seqs := Set.range (M.seqFun hnat)
  reals := let R := Set.range (M.seqFun hnat)
    {x : ℝ | cantorToSeq (MeasureTheory.realToCantor (Int.fract x)) ∈ R}
  realSeqs := let R := Set.range (M.seqFun hnat)
    {u : ℕ → ℝ | (∀ n, cantorToSeq (MeasureTheory.realToCantor (Int.fract (u n))) ∈ R) ∧
      (fun m ↦ cantorToSeq (MeasureTheory.realToCantor (u m.unpair.1)) m.unpair.2) ∈ R}
  realFuns := let R := Set.range (M.seqFun hnat)
    {F : ℝ → ℝ |
      (∀ x, cantorToSeq (MeasureTheory.realToCantor (Int.fract x)) ∈ R →
        cantorToSeq (MeasureTheory.realToCantor (Int.fract (F x))) ∈ R) ∧
      (∀ u : ℕ → ℝ,
        ((∀ n, cantorToSeq (MeasureTheory.realToCantor (Int.fract (u n))) ∈ R) ∧
          (fun m ↦ cantorToSeq (MeasureTheory.realToCantor (u m.unpair.1)) m.unpair.2) ∈ R) →
        (∀ n, cantorToSeq (MeasureTheory.realToCantor (Int.fract (F (u n)))) ∈ R) ∧
          (fun m ↦ cantorToSeq (MeasureTheory.realToCantor (F (u m.unpair.1))) m.unpair.2) ∈ R)}
  baireFuns1 := Set.range (M.type2Fun1 hnat)
  baireFuns2 := Set.range (M.type2Fun2 hnat)
  type3Funs := Set.range (M.type3Fun hnat)
@[simp, grind =] theorem toHenkinHierarchy_seqs (M : TypeStructure) (hnat : M.natCarrier = ℕ) :
    (M.toHenkinHierarchy hnat).seqs = Set.range (M.seqFun hnat) := rfl
@[simp, grind =] theorem toHenkinHierarchy_baireFuns1 (M : TypeStructure)
    (hnat : M.natCarrier = ℕ) :
    (M.toHenkinHierarchy hnat).baireFuns1 = Set.range (M.type2Fun1 hnat) := rfl
@[simp, grind =] theorem toHenkinHierarchy_baireFuns2 (M : TypeStructure)
    (hnat : M.natCarrier = ℕ) :
    (M.toHenkinHierarchy hnat).baireFuns2 = Set.range (M.type2Fun2 hnat) := rfl
@[simp, grind =] theorem toHenkinHierarchy_type3Funs (M : TypeStructure)
    (hnat : M.natCarrier = ℕ) :
    (M.toHenkinHierarchy hnat).type3Funs = Set.range (M.type3Fun hnat) := rfl

private theorem toHenkin_omega_aux {M₀ : Type} [ea : ExpArith M₀] (h : M₀ = ℕ)
    (he : HEq ea instExpArithNat) {carrier : SimpleType → Type} (natEquiv : carrier .base ≃ M₀)
    (app : ∀ {σ τ : SimpleType}, carrier (σ ⇒ τ) → carrier σ → carrier τ)
    (app_inj : ∀ {σ τ : SimpleType}, Function.Injective (@app σ τ))
    (ev_inj : ∀ {f g : carrier (.base ⇒ .base)},
      (∀ x : M₀, natEquiv (app f (natEquiv.symm x)) = natEquiv (app g (natEquiv.symm x))) →
        f = g) (X : Set ℕ) :
    X ∈ ((@TypeStructure.mk M₀ ea carrier natEquiv (@app) (@app_inj) (@ev_inj)).toHenkinHierarchy
        h).omegaModel ↔
      (cast h.symm '' X) ∈
        (@TypeStructure.mk M₀ ea carrier natEquiv (@app) (@app_inj) (@ev_inj)).omegaModel := by
  subst h; cases he
  simp only [HenkinHierarchy.mem_omegaModel_iff, HenkinHierarchy.representsNatSet_iff,
    toHenkinHierarchy_seqs, Set.mem_range]
  constructor
  · rintro ⟨χ, ⟨f, rfl⟩, hf⟩; refine ⟨f, fun x ↦ ?_⟩
    simpa [seqFun_def, natBaseEquiv, evalNat1_def, ofNat_def, toNat_def] using hf x
  · rintro ⟨f, hf⟩; refine ⟨seqFun _ rfl f, ⟨f, rfl⟩, fun n ↦ ?_⟩
    simpa [seqFun_def, natBaseEquiv, evalNat1_def, ofNat_def, toNat_def] using hf n

/-- When `M.natCarrier = ℕ` and `M.expArith` agrees heterogeneously with `instExpArithNat`,
the $\omega$-model of `M.toHenkinHierarchy hnat` is the image of `M.omegaModel`. -/
theorem mem_toHenkinHierarchy_omegaModel_iff (M : TypeStructure)
    (hnat : M.natCarrier = ℕ) (he : HEq M.expArith instExpArithNat) (X : Set ℕ) :
    X ∈ (M.toHenkinHierarchy hnat).omegaModel ↔ (cast hnat.symm '' X) ∈ M.omegaModel := by
  rcases M with @⟨nc, ea, c, ne, ap, hi, hev⟩
  exact toHenkin_omega_aux hnat he ne ap (fun {_ _} ↦ hi) (fun {_ _} ↦ hev) X
/-- The Henkin projection of `TypeStructure.full` is the full classical Henkin hierarchy `⊤`. -/
@[simp, grind =] theorem toHenkinHierarchy_full : full.toHenkinHierarchy rfl = ⊤ := by
  have hmem (s : ℕ → ℕ) : s ∈ Set.range (full.seqFun rfl) :=
    ⟨(s : full.carrier (.base ⇒ .base)), full_seqFun s⟩
  have hseqs : Set.range (full.seqFun rfl) = Set.univ := Set.eq_univ_of_forall hmem
  have hb1 : Set.range (full.type2Fun1 rfl) = Set.univ :=
    Set.eq_univ_of_forall fun G ↦ ⟨(G : full.carrier ((.base ⇒ .base) ⇒ .base)), full_type2Fun1 G⟩
  have hb2 : Set.range (full.type2Fun2 rfl) = Set.univ :=
    Set.eq_univ_of_forall fun Y ↦
      ⟨(Y : full.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base)), full_type2Fun2 Y⟩
  have ht3 : Set.range (full.type3Fun rfl) = Set.univ := by
    classical
    refine Set.eq_univ_of_forall fun E₃ ↦ ⟨(E₃ : full.carrier (((.base ⇒ .base) ⇒ .base) ⇒ .base)),
      ?_⟩
    funext F
    have hex : ∃ G : full.carrier ((.base ⇒ .base) ⇒ .base), full.type2Fun1 rfl G = F :=
      ⟨(F : full.carrier ((.base ⇒ .base) ⇒ .base)), full_type2Fun1 F⟩
    simp only [type3Fun, dite_eq_left hex]
    have hG : full.type2Fun1 rfl ((Classical.choose hex : (ℕ → ℕ) → ℕ)) = F :=
      Classical.choose_spec hex
    rw [full_type2Fun1] at hG; change E₃ (Classical.choose hex) = E₃ F; rw [hG]
  refine HenkinHierarchy.ext hseqs (Set.eq_univ_of_forall fun _ ↦ hmem _)
    (Set.eq_univ_of_forall fun _ ↦ ⟨fun _ ↦ hmem _, hmem _⟩)
    (Set.eq_univ_of_forall fun _ ↦ ⟨fun _ _ ↦ hmem _, fun _ _ ↦ ⟨fun _ ↦ hmem _, hmem _⟩⟩)
    hb1 hb2 ht3
/-- `TypeStructure.full` satisfies combinatory completeness `HasCombinators`. -/
theorem hasCombinators_full : full.HasCombinators :=
  ⟨fun σ τ ↦ ⟨(fun (x : σ.carrier) (_ : τ.carrier) ↦ x : full.carrier (σ ⇒ τ ⇒ σ)), fun _ _ ↦ rfl⟩,
   fun σ τ ρ ↦ ⟨(fun (x : σ.carrier → τ.carrier → ρ.carrier) (y : σ.carrier → τ.carrier)
       (z : σ.carrier) ↦ x z (y z) : full.carrier ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ)),
     fun _ _ _ ↦ rfl⟩⟩
/-- `TypeStructure.full` satisfies primitive-recursive arithmetic `HasArithOps`. -/
theorem hasArithOps_full : full.HasArithOps := by
  classical
  let eqF : ℕ → ℕ → ℕ := fun x y ↦ if x = y then 1 else 0
  let leF : ℕ → ℕ → ℕ := fun x y ↦ if x ≤ y then 1 else 0
  let recF : ℕ → (ℕ → ℕ → ℕ) → ℕ → ℕ := fun z step n ↦ Nat.rec z (fun k y ↦ step k y) n
  refine ⟨⟨(0 : ℕ), rfl⟩, ⟨(1 : ℕ), rfl⟩, ⟨((· + ·) : ℕ → ℕ → ℕ), fun _ _ ↦ rfl⟩,
    ⟨((· * ·) : ℕ → ℕ → ℕ), fun _ _ ↦ rfl⟩, ⟨(fun n : ℕ ↦ 2 ^ n : ℕ → ℕ), fun _ ↦ rfl⟩,
    ⟨eqF, fun x y ↦ ?_⟩, ⟨leF, fun x y ↦ ?_⟩, ⟨recF, fun z step ↦ ⟨rfl, fun _ ↦ rfl⟩⟩⟩
  · change (if (x : ℕ) = (y : ℕ) then 1 else 0) ≤ 1 ∧
        ((if (x : ℕ) = (y : ℕ) then 1 else 0) = 1 ↔ (x : ℕ) = (y : ℕ))
    split_ifs with h
    · exact ⟨le_rfl, ⟨fun _ ↦ h, fun _ ↦ rfl⟩⟩
    · exact ⟨zero_le, ⟨fun h0 ↦ absurd h0 (by decide), fun hx ↦ absurd hx h⟩⟩
  · change (if (x : ℕ) ≤ (y : ℕ) then 1 else 0) ≤ 1 ∧
        ((if (x : ℕ) ≤ (y : ℕ) then 1 else 0) = 1 ↔ (x : ℕ) ≤ (y : ℕ))
    split_ifs with h
    · exact ⟨le_rfl, ⟨fun _ ↦ h, fun _ ↦ rfl⟩⟩
    · exact ⟨zero_le, ⟨fun h0 ↦ absurd h0 (by decide), fun hx ↦ absurd hx h⟩⟩
/-- `TypeStructure.full` models $\mathsf{QF\text{-}IA}$. -/
theorem modelsQFIA_full : full.ModelsQFIA := fun P h0 hstep n ↦ by
  let P' : ℕ → ℕ := P; change P' n = 0
  induction (n : ℕ) with | zero => exact h0 | succ k ih => exact hstep k ih
/-- `TypeStructure.full` models $\mathsf{QF\text{-}AC}^{1,0}$. -/
theorem modelsQFAC10_full : full.ModelsQFAC10 := by
  classical
  intro P htot
  refine ⟨(fun (f : full.carrier (.base ⇒ .base)) ↦
      (Classical.choose (htot f) : ℕ) : full.carrier ((.base ⇒ .base) ⇒ .base)),
    fun f ↦ Classical.choose_spec (htot f)⟩
/-- `TypeStructure.full` models $\mathsf{QF\text{-}AC}^{0,1}$. -/
theorem modelsQFAC01_full : full.ModelsQFAC01 := by
  classical
  intro P htot
  refine ⟨(fun (n : ℕ) ↦ (Classical.choose (htot n) : ℕ → ℕ) :
      full.carrier (.base ⇒ .base ⇒ .base)),
    fun n ↦ Classical.choose_spec (htot n)⟩
/-- `TypeStructure.full` models $\mathsf{RCA}_0^\omega$. -/
theorem isRCA0Omega_full : full.IsRCA0Omega :=
  ⟨hasCombinators_full, hasArithOps_full, modelsQFIA_full, modelsQFAC10_full, by
    rw [full_omegaModel]; exact modelsISigma_nat 1 Set.univ⟩
/-- `TypeStructure.full` models Kleene's $(\exists^2)$. -/
theorem modelsExists2_full : full.ModelsExists2 :=
  ⟨(kleeneExists2 : (ℕ → ℕ) → ℕ),
   fun f ↦ kleeneExists2_le_one (f : ℕ → ℕ),
   fun f ↦ kleeneExists2_eq_zero_iff (f : ℕ → ℕ)⟩
/-- `TypeStructure.full` models Feferman's $(\mu)$. -/
theorem modelsMu_full : full.ModelsMu := by
  classical
  let μF : (ℕ → ℕ) → ℕ := fun f ↦ if h : ∃ n : ℕ, f n = 0 then Nat.find h else 0
  refine ⟨(μF : full.carrier ((.base ⇒ .base) ⇒ .base)), fun f hf ↦ ?_⟩
  let f' : ℕ → ℕ := f; have hf' : ∃ n : ℕ, f' n = 0 := hf
  change f' (μF f') = 0 ∧ ∀ t < μF f', f' t ≠ 0
  dsimp only [μF]; rw [dite_eq_left hf']; exact ⟨Nat.find_spec hf', fun t ht ↦ Nat.find_min hf' ht⟩
/-- `TypeStructure.full` models $(\mu_0)$. -/
theorem modelsMu0_full : full.ModelsMu0 := modelsMu_full.modelsMu0
/-- `TypeStructure.full` models $\mathsf{ACA}_0^\omega$. -/
theorem isACA0Omega_full : full.IsACA0Omega :=
  ⟨isRCA0Omega_full, modelsExists2_full, by rw [full_omegaModel]; exact modelsACA0_nat_univ⟩
/-- `TypeStructure.full` models $\mathsf{Z}_2^\omega$. -/
theorem isZ2Omega_full : full.IsZ2Omega :=
  ⟨isACA0Omega_full, by rw [full_omegaModel]; exact modelsZ2_nat_univ⟩
private noncomputable def fullWKLBranch (T : ℕ → ℕ) : ℕ → ℕ := by
  classical
  let InfNode : ℕ → ℕ → Prop := fun n c ↦
    c < 2 ^ n ∧ ∀ m ≥ n, ∃ c' < 2 ^ m, T (ExpArith.mPair m c') = 1 ∧ ExpArith.seqPrefix 1 c' n = c
  let seq : ℕ → ℕ := Nat.rec 0 fun n c ↦
    @ite _ (InfNode (n + 1) c) (Classical.propDecidable _) c (c + 2 ^ n)
  exact fun n ↦ @ite _ (InfNode (n + 1) (seq n)) (Classical.propDecidable _) 0 1
/-- `TypeStructure.full` models Uniform Weak König's Lemma ($\mathsf{WKL}$). -/
theorem modelsWKL_full : full.ModelsWKL := by
  classical
  refine ⟨(fullWKLBranch : full.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))), fun T hT ↦ ?_⟩
  let T' : ℕ → ℕ := T; have hI0 : ModelsISigma 0 ℕ Set.univ := modelsISigma_nat 0 Set.univ
  let InfNode : ℕ → ℕ → Prop := fun n c ↦ c < 2 ^ n ∧
    ∀ m ≥ n, ∃ c' < 2 ^ m, T' (ExpArith.mPair m c') = 1 ∧ ExpArith.seqPrefix 1 c' n = c
  let seq : ℕ → ℕ := Nat.rec 0 fun n c ↦
    @ite _ (InfNode (n + 1) c) (Classical.propDecidable _) c (c + 2 ^ n)
  have hbranch_at (k : ℕ) : fullWKLBranch T' k =
      @ite _ (InfNode (k + 1) (seq k)) (Classical.propDecidable _) 0 1 := rfl
  have hexp : ∀ n : ℕ, ExpArith.exp2 n = 2 ^ n := fun _ ↦ rfl
  have h0_inf : InfNode 0 0 := ⟨by norm_num, fun m _ ↦
    let ⟨c', hc', hTc'⟩ := hT.2 m; ⟨c', hc', hTc', ExpArith.seqPrefix_zero 1 c'⟩⟩
  have hext : ∀ n c : ℕ, InfNode n c → InfNode (n + 1) c ∨ InfNode (n + 1) (c + 2 ^ n) := by
    intro n c ⟨hc, hinf⟩; by_contra hnot; push Not at hnot
    have h0_fail := hnot.1; have h1_fail := hnot.2
    have hlt0 : c < 2 ^ (n + 1) := by rw [pow_succ, mul_two]; omega
    have hlt1 : c + 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ, mul_two]; omega
    simp only [InfNode, hlt0, hlt1, true_and, not_forall, not_exists, not_and] at h0_fail h1_fail
    obtain ⟨m₀, hm₀_ge, hm₀⟩ := h0_fail; obtain ⟨m₁, hm₁_ge, hm₁⟩ := h1_fail
    let M := max m₀ m₁
    obtain ⟨c', hc'M, hTc', hpref⟩ :=
      hinf M (le_trans (Nat.le_succ n) (le_trans hm₀_ge (le_max_left _ _)))
    have hbit : ExpArith.seqAt 1 c' n < 2 := by
      simpa only [ExpArith.exp2_one] using ExpArith.seqAt_lt hI0 1 c' n
    have hstep_pref : ExpArith.seqPrefix 1 c' (n + 1) = c + 2 ^ n * ExpArith.seqAt 1 c' n := by
      simpa [hpref, one_mul, hexp] using ExpArith.seqPrefix_append hI0 1 c' n
    have hfail (m' : ℕ) (hm'_ge : n + 1 ≤ m') (hm'M : m' ≤ M)
        (hbad : ∀ c'' < 2 ^ m', T' (ExpArith.mPair m' c'') = 1 →
          ExpArith.seqPrefix 1 c'' (n + 1) ≠ ExpArith.seqPrefix 1 c' (n + 1)) : False :=
      hbad (ExpArith.seqPrefix 1 c' m')
        (by simpa [one_mul, hexp] using ExpArith.seqPrefix_lt hI0 1 c' m')
        ((hT.1 M c' hc'M hTc').2 m' hm'M) (ExpArith.seqPrefix_seqPrefix hI0 hm'_ge)
    rcases (by omega : ExpArith.seqAt 1 c' n = 0 ∨ ExpArith.seqAt 1 c' n = 1) with hb | hb
    · rw [hb, mul_zero, add_zero] at hstep_pref
      exact hfail m₀ hm₀_ge (le_max_left _ _) (by simpa [hstep_pref] using hm₀)
    · rw [hb, mul_one] at hstep_pref
      exact hfail m₁ hm₁_ge (le_max_right _ _) (by simpa [hstep_pref] using hm₁)
  have hseq_inf : ∀ n : ℕ, InfNode n (seq n) := fun n ↦ by
    induction n with
    | zero => exact h0_inf
    | succ n ih =>
      dsimp only [seq]; split_ifs with h0
      · exact h0
      · exact (hext n (seq n) ih).resolve_left h0
  have hseq_bits : ∀ n : ℕ, ∀ i < n, ExpArith.seqAt 1 (seq n) i = fullWKLBranch T' i := by
    intro n; induction n with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro i hi
      have hsn_step : seq (n + 1) = seq n + 2 ^ n * fullWKLBranch T' n := by
        rw [hbranch_at n]; dsimp only [seq]; split_ifs with h0 <;> simp
      have hbit_lt : fullWKLBranch T' n < 2 := by
        rcases Classical.em (InfNode (n + 1) (seq n)) with h | h <;> simp [hbranch_at n, h]
      have happ := ExpArith.seqAt_append hI0 (k := 1) (n := n) (code := seq n)
        (val := fullWKLBranch T' n) (by rw [one_mul, hexp]; exact (hseq_inf n).1)
        (by simpa [ExpArith.exp2_one] using hbit_lt)
      simp only [one_mul] at happ; rw [hsn_step]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact (happ.2.2 i hlt).trans (ih i hlt)
      · exact happ.2.1
  refine ⟨fun (n : ℕ) ↦ ?_, fun (n : ℕ) ↦ ?_⟩
  · change fullWKLBranch T' n ≤ 1
    rcases Classical.em (InfNode (n + 1) (seq n)) with h | h <;> simp [hbranch_at n, h]
  · refine ⟨seq n, (hseq_inf n).1, hseq_bits n, ?_⟩
    obtain ⟨c', hc', hTc', hpref⟩ := (hseq_inf n).2 n le_rfl
    have heq : c' = seq n := (ExpArith.seqPrefix_eq_self (K := 1) (c := c') (t := n)
      (by rw [one_mul, hexp]; exact hc')).symm.trans hpref
    change T' (ExpArith.mPair n (seq n)) = 1; simpa [heq] using hTc'
/-- `TypeStructure.full` refutes uniform modulus of continuity ($\mathsf{MUC}$) because
`kleeneExists2` is discontinuous on Cantor space. -/
theorem not_modelsMUC_full : ¬ full.ModelsMUC := by
  rintro ⟨Φ, hΦ⟩
  let Φ' : ((ℕ → ℕ) → ℕ) → ℕ := Φ; let N := Φ' kleeneExists2
  let f : ℕ → ℕ := fun _ ↦ 1; let g : ℕ → ℕ := fun n ↦ if n = N then 0 else 1
  have hagree : ∀ i < full.toNat (full.app Φ (kleeneExists2 : (ℕ → ℕ) → ℕ)),
      full.evalNat1 (f : full.carrier (.base ⇒ .base)) i =
        full.evalNat1 (g : full.carrier (.base ⇒ .base)) i := fun i hi ↦ by
    change f i = g i; dsimp only [f, g]; split_ifs with h
    · exact absurd h (ne_of_lt hi)
    · rfl
  have heq := hΦ (kleeneExists2 : (ℕ → ℕ) → ℕ) (f : full.carrier (.base ⇒ .base))
    (g : full.carrier (.base ⇒ .base)) (fun _ ↦ le_rfl)
    (fun n ↦ by change g n ≤ 1; dsimp [g]; split_ifs <;> omega) hagree
  change kleeneExists2 f = kleeneExists2 g at heq
  rw [(kleeneExists2_eq_one_iff f).mpr fun _ ↦ one_ne_zero,
    (kleeneExists2_eq_zero_iff g).mpr ⟨N, by simp [g]⟩] at heq
  exact one_ne_zero heq
/-- `TypeStructure.full` refutes $\mathsf{C}_{\mathrm{inj}}$ by Cantor's uncountability theorem. -/
theorem not_modelsCInj_full : ¬ full.ModelsCInj := by
  rintro ⟨Φ, hΦ⟩; let Φ' : (ℕ → ℕ) → ℕ := Φ
  refine not_exists_injective_cantor ⟨fun α ↦ Φ' (cantorToSeq α), fun α β hαβ ↦ ?_⟩
  exact injective_cantorToSeq
    (hΦ (cantorToSeq α : ℕ → ℕ) (cantorToSeq β : ℕ → ℕ)
      (cantorToSeq_le_one α) (cantorToSeq_le_one β) hαβ)
/-- `TypeStructure.full` refutes $\mathsf{C}_{\mathrm{bij}}$. -/
theorem not_modelsCBij_full : ¬ full.ModelsCBij := fun h ↦ not_modelsCInj_full h.modelsCInj
/-- `TypeStructure.full` refutes $\mathsf{C}_{\mathrm{enum}}$. -/
theorem not_modelsCEnum_full : ¬ full.ModelsCEnum := isRCA0Omega_full.not_modelsCEnum
end TypeStructure
end FullModelAndHenkinBridge
