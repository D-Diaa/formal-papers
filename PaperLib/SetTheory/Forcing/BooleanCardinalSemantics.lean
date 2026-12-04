module

public import PaperLib.SetTheory.Forcing.BooleanSemantics
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Boolean-Valued Cardinal, Cofinality, and Continuum Semantics

We develop Boolean-valued predicates for functions, injections, surjections, bijections,
cofinal maps, regular cardinals, cardinals, cofinalities, and continuum inequalities in the
Boolean-valued model $V^{(B)}$ over an arbitrary complete Boolean algebra $B$, together with
first-order $\mathcal{L}_{\in}$-formula bridges, Boolean-valued graph builders, and general
cardinal/cofinality preservation reductions under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Forcing.BVSet.bvOrdLe`, `Forcing.BVSet.bvIsFunc`, `Forcing.BVSet.bvIsInj`,
  `Forcing.BVSet.bvIsSurj`, `Forcing.BVSet.bvIsBij`, `Forcing.BVSet.bvIsCofinal`:
  Boolean truth values of function, bijection, and cofinality predicates in $V^{(B)}$.
- `Forcing.BVSet.bvIsRegular`, `Forcing.BVSet.bvIsCardinal`, `Forcing.BVSet.bvCofEq`,
  `Forcing.BVSet.bvContinuumGe`, `Forcing.BVSet.bvContinuumLe`, `Forcing.BVSet.bvContinuumEq`:
  Boolean-valued regularity, cardinality, cofinality, and continuum predicates.
- `Forcing.BVSet.isFuncFormula`, `Forcing.BVSet.funcCoveredByFormula`,
  `Forcing.BVSet.continuumGeFormula`, `Forcing.BVSet.continuumEqFormula`:
  first-order $\mathcal{L}_{\in}$-formulas and evaluation bridges.
- `Forcing.BVSet.mkBVGraph`, `Forcing.BVSet.bvIsCardinal_of_bvIsRegular`,
  `Forcing.BVSet.bvIsRegular_aleph0`, `Forcing.BVSet.bvIsCardinal_of_lt_aleph0`,
  `Forcing.BVSet.bvIsCardinal_of_forall_lt_regular`,
  `Forcing.BVSet.bvCofEq_of_bvIsRegular_cof`: graph builders and unconditional cardinal and
  cofinality preservation reductions in $V^{(B)}$.
-/

public section

universe u v

namespace Forcing

open FirstOrder FirstOrder.Language
open scoped Cardinal Ordinal

namespace BVSet

section Predicates

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Boolean truth value of non-strict ordinal inclusion $x \le y$ ($x \in y \lor x = y$) in
$V^{(B)}$. -/
@[expose] def bvOrdLe (x y : BVSet.{u, u} B) : B :=
  bvMem x y ⊔ bvEq x y

theorem bvOrdLe_def (x y : BVSet.{u, u} B) : bvOrdLe x y = bvMem x y ⊔ bvEq x y := rfl

@[simp, grind =] theorem bvOrdLe_apply (x y : BVSet.{u, u} B) :
    bvOrdLe x y = bvMem x y ⊔ bvEq x y := rfl

/-- Boolean truth value of "$f$ is a function from $X$ to $Y$" ($f \colon X \to Y$) in
$V^{(B)}$. -/
@[expose] def bvIsFunc (f X Y : BVSet.{u, u} B) : B :=
  (⨅ z : BVSet.{u, u} B, bvMem z f ⇨
    ⨆ x : BVSet.{u, u} B, bvMem x X ⊓ ⨆ y : BVSet.{u, u} B, bvMem y Y ⊓ bvEq z (bvOPair x y)) ⊓
  (⨅ x : BVSet.{u, u} B, bvMem x X ⇨
    ⨅ y₁ : BVSet.{u, u} B, bvMem y₁ Y ⇨
      ⨅ y₂ : BVSet.{u, u} B, bvMem y₂ Y ⇨
        (bvMem (bvOPair x y₁) f ⊓ bvMem (bvOPair x y₂) f) ⇨ bvEq y₁ y₂) ⊓
  (⨅ x : BVSet.{u, u} B, bvMem x X ⇨
    ⨆ y : BVSet.{u, u} B, bvMem y Y ⊓ bvMem (bvOPair x y) f)

theorem bvIsFunc_def (f X Y : BVSet.{u, u} B) :
    bvIsFunc f X Y =
      (⨅ z : BVSet.{u, u} B, bvMem z f ⇨
        ⨆ x : BVSet.{u, u} B, bvMem x X ⊓
          ⨆ y : BVSet.{u, u} B, bvMem y Y ⊓ bvEq z (bvOPair x y)) ⊓
      (⨅ x : BVSet.{u, u} B, bvMem x X ⇨
        ⨅ y₁ : BVSet.{u, u} B, bvMem y₁ Y ⇨
          ⨅ y₂ : BVSet.{u, u} B, bvMem y₂ Y ⇨
            (bvMem (bvOPair x y₁) f ⊓ bvMem (bvOPair x y₂) f) ⇨ bvEq y₁ y₂) ⊓
      (⨅ x : BVSet.{u, u} B, bvMem x X ⇨
        ⨆ y : BVSet.{u, u} B, bvMem y Y ⊓ bvMem (bvOPair x y) f) := rfl

/-- Boolean truth value of "$f \colon X \to Y$ is injective" in $V^{(B)}$. -/
@[expose] def bvIsInj (f X Y : BVSet.{u, u} B) : B :=
  bvIsFunc f X Y ⊓
    (⨅ x₁ : BVSet.{u, u} B, bvMem x₁ X ⇨
      ⨅ x₂ : BVSet.{u, u} B, bvMem x₂ X ⇨
        ⨅ y : BVSet.{u, u} B, bvMem y Y ⇨
          (bvMem (bvOPair x₁ y) f ⊓ bvMem (bvOPair x₂ y) f) ⇨ bvEq x₁ x₂)

theorem bvIsInj_def (f X Y : BVSet.{u, u} B) :
    bvIsInj f X Y = (bvIsFunc f X Y ⊓
      (⨅ x₁ : BVSet.{u, u} B, bvMem x₁ X ⇨
        ⨅ x₂ : BVSet.{u, u} B, bvMem x₂ X ⇨
          ⨅ y : BVSet.{u, u} B, bvMem y Y ⇨
            (bvMem (bvOPair x₁ y) f ⊓ bvMem (bvOPair x₂ y) f) ⇨ bvEq x₁ x₂)) := rfl

/-- Boolean truth value of "$f \colon X \to Y$ is surjective" in $V^{(B)}$. -/
@[expose] def bvIsSurj (f X Y : BVSet.{u, u} B) : B :=
  bvIsFunc f X Y ⊓
    (⨅ y : BVSet.{u, u} B, bvMem y Y ⇨
      ⨆ x : BVSet.{u, u} B, bvMem x X ⊓ bvMem (bvOPair x y) f)

theorem bvIsSurj_def (f X Y : BVSet.{u, u} B) :
    bvIsSurj f X Y = (bvIsFunc f X Y ⊓
      (⨅ y : BVSet.{u, u} B, bvMem y Y ⇨
        ⨆ x : BVSet.{u, u} B, bvMem x X ⊓ bvMem (bvOPair x y) f)) := rfl

/-- Boolean truth value of "$f \colon X \to Y$ is bijective" in $V^{(B)}$. -/
@[expose] def bvIsBij (f X Y : BVSet.{u, u} B) : B :=
  bvIsInj f X Y ⊓ bvIsSurj f X Y

theorem bvIsBij_def (f X Y : BVSet.{u, u} B) :
    bvIsBij f X Y = (bvIsInj f X Y ⊓ bvIsSurj f X Y) := rfl

/-- Boolean truth value of "$f \colon \gamma \to \alpha$ is cofinal in $\alpha$" in $V^{(B)}$. -/
@[expose] def bvIsCofinal (f γ α : BVSet.{u, u} B) : B :=
  bvIsFunc f γ α ⊓
    (⨅ ξ : BVSet.{u, u} B, bvMem ξ α ⇨
      ⨆ η : BVSet.{u, u} B, bvMem η γ ⊓
        ⨆ ζ : BVSet.{u, u} B, bvMem ζ α ⊓ (bvMem (bvOPair η ζ) f ⊓ bvOrdLe ξ ζ))

theorem bvIsCofinal_def (f γ α : BVSet.{u, u} B) :
    bvIsCofinal f γ α = (bvIsFunc f γ α ⊓
      (⨅ ξ : BVSet.{u, u} B, bvMem ξ α ⇨
        ⨆ η : BVSet.{u, u} B, bvMem η γ ⊓
          ⨆ ζ : BVSet.{u, u} B, bvMem ζ α ⊓ (bvMem (bvOPair η ζ) f ⊓ bvOrdLe ξ ζ))) := rfl

end Predicates

section ExplicitAlgebraPredicates

/-- Assertion that the ground cardinal `lam` remains a regular cardinal in $V^{(B)}$
($\llbracket \check{\lambda} \text{ is regular} \rrbracket_B = \top$). -/
@[expose] def bvIsRegular (B : Type u) [CompleteBooleanAlgebra B] (lam : Cardinal.{u}) : Prop :=
  ℵ₀ ≤ lam ∧ ∀ γ : Ordinal.{u}, γ < lam.ord → ∀ f : BVSet.{u, u} B,
    bvIsCofinal f (checkZF γ.toZFSet) (checkZF lam.ord.toZFSet) = ⊥

theorem bvIsRegular_def (B : Type u) [CompleteBooleanAlgebra B] (lam : Cardinal.{u}) :
    bvIsRegular B lam = (ℵ₀ ≤ lam ∧ ∀ γ : Ordinal.{u}, γ < lam.ord → ∀ f : BVSet.{u, u} B,
      bvIsCofinal f (checkZF γ.toZFSet) (checkZF lam.ord.toZFSet) = ⊥) := rfl

@[simp, grind =] theorem bvIsRegular_iff {B : Type u} [CompleteBooleanAlgebra B]
    {lam : Cardinal.{u}} : bvIsRegular B lam ↔ ℵ₀ ≤ lam ∧ ∀ γ : Ordinal.{u}, γ < lam.ord →
      ∀ f : BVSet.{u, u} B, bvIsCofinal f (checkZF γ.toZFSet) (checkZF lam.ord.toZFSet) = ⊥ :=
  Iff.rfl

/-- Assertion that the ground cardinal `μ` remains a cardinal in $V^{(B)}$
($\llbracket \check{\mu} \text{ is a cardinal} \rrbracket_B = \top$). -/
@[expose] def bvIsCardinal (B : Type u) [CompleteBooleanAlgebra B] (μ : Cardinal.{u}) : Prop :=
  ∀ γ : Ordinal.{u}, γ < μ.ord → ∀ f : BVSet.{u, u} B,
    bvIsSurj f (checkZF γ.toZFSet) (checkZF μ.ord.toZFSet) = ⊥

theorem bvIsCardinal_def (B : Type u) [CompleteBooleanAlgebra B] (μ : Cardinal.{u}) :
    bvIsCardinal B μ = (∀ γ : Ordinal.{u}, γ < μ.ord → ∀ f : BVSet.{u, u} B,
      bvIsSurj f (checkZF γ.toZFSet) (checkZF μ.ord.toZFSet) = ⊥) := rfl

@[simp, grind =] theorem bvIsCardinal_iff {B : Type u} [CompleteBooleanAlgebra B]
    {μ : Cardinal.{u}} : bvIsCardinal B μ ↔ ∀ γ : Ordinal.{u}, γ < μ.ord →
      ∀ f : BVSet.{u, u} B, bvIsSurj f (checkZF γ.toZFSet) (checkZF μ.ord.toZFSet) = ⊥ :=
  Iff.rfl

/-- Assertion that the ground ordinal `α` has cofinality `lam` in $V^{(B)}$
($\llbracket \mathrm{cf}(\check{\alpha}) = \check{\lambda} \rrbracket_B = \top$). -/
@[expose] def bvCofEq (B : Type u) [CompleteBooleanAlgebra B] (α : Ordinal.{u})
    (lam : Cardinal.{u}) : Prop :=
  (∃ f : BVSet.{u, u} B, bvIsCofinal f (checkZF lam.ord.toZFSet) (checkZF α.toZFSet) = ⊤) ∧
  (∀ γ : Ordinal.{u}, γ < lam.ord → ∀ f : BVSet.{u, u} B,
    bvIsCofinal f (checkZF γ.toZFSet) (checkZF α.toZFSet) = ⊥)

theorem bvCofEq_def (B : Type u) [CompleteBooleanAlgebra B] (α : Ordinal.{u})
    (lam : Cardinal.{u}) : bvCofEq B α lam =
      ((∃ f : BVSet.{u, u} B, bvIsCofinal f (checkZF lam.ord.toZFSet) (checkZF α.toZFSet) = ⊤) ∧
       (∀ γ : Ordinal.{u}, γ < lam.ord → ∀ f : BVSet.{u, u} B,
         bvIsCofinal f (checkZF γ.toZFSet) (checkZF α.toZFSet) = ⊥)) := rfl

@[simp, grind =] theorem bvCofEq_iff {B : Type u} [CompleteBooleanAlgebra B]
    {α : Ordinal.{u}} {lam : Cardinal.{u}} : bvCofEq B α lam ↔
      (∃ f : BVSet.{u, u} B, bvIsCofinal f (checkZF lam.ord.toZFSet) (checkZF α.toZFSet) = ⊤) ∧
      (∀ γ : Ordinal.{u}, γ < lam.ord → ∀ f : BVSet.{u, u} B,
        bvIsCofinal f (checkZF γ.toZFSet) (checkZF α.toZFSet) = ⊥) := Iff.rfl

/-- Assertion that $2^{\check{\mu}} \ge \check{\nu}$ in $V^{(B)}$ (existence of an injection
$\check{\nu} \hookrightarrow \mathcal{P}(\check{\mu})$ with Boolean value $\top$). -/
@[expose] def bvContinuumGe (B : Type u) [CompleteBooleanAlgebra B] (μ ν : Cardinal.{u}) : Prop :=
  ∃ h : BVSet.{u, u} B,
    bvIsInj h (checkZF ν.ord.toZFSet) (bvPowerset (checkZF μ.ord.toZFSet)) = ⊤

theorem bvContinuumGe_def (B : Type u) [CompleteBooleanAlgebra B] (μ ν : Cardinal.{u}) :
    bvContinuumGe B μ ν = (∃ h : BVSet.{u, u} B,
      bvIsInj h (checkZF ν.ord.toZFSet) (bvPowerset (checkZF μ.ord.toZFSet)) = ⊤) := rfl

@[simp, grind =] theorem bvContinuumGe_iff {B : Type u} [CompleteBooleanAlgebra B]
    {μ ν : Cardinal.{u}} : bvContinuumGe B μ ν ↔ ∃ h : BVSet.{u, u} B,
      bvIsInj h (checkZF ν.ord.toZFSet) (bvPowerset (checkZF μ.ord.toZFSet)) = ⊤ := Iff.rfl

/-- Assertion that $2^{\check{\mu}} \le \check{\nu}$ in $V^{(B)}$ (existence of a surjection
$\check{\nu} \twoheadrightarrow \mathcal{P}(\check{\mu})$ with Boolean value $\top$). -/
@[expose] def bvContinuumLe (B : Type u) [CompleteBooleanAlgebra B] (μ ν : Cardinal.{u}) : Prop :=
  ∃ s : BVSet.{u, u} B,
    bvIsSurj s (checkZF ν.ord.toZFSet) (bvPowerset (checkZF μ.ord.toZFSet)) = ⊤

theorem bvContinuumLe_def (B : Type u) [CompleteBooleanAlgebra B] (μ ν : Cardinal.{u}) :
    bvContinuumLe B μ ν = (∃ s : BVSet.{u, u} B,
      bvIsSurj s (checkZF ν.ord.toZFSet) (bvPowerset (checkZF μ.ord.toZFSet)) = ⊤) := rfl

@[simp, grind =] theorem bvContinuumLe_iff {B : Type u} [CompleteBooleanAlgebra B]
    {μ ν : Cardinal.{u}} : bvContinuumLe B μ ν ↔ ∃ s : BVSet.{u, u} B,
      bvIsSurj s (checkZF ν.ord.toZFSet) (bvPowerset (checkZF μ.ord.toZFSet)) = ⊤ := Iff.rfl

/-- Assertion that $2^{\check{\mu}} = \check{\nu}$ in $V^{(B)}$ (existence of a bijection
$\check{\nu} \xrightarrow{\sim} \mathcal{P}(\check{\mu})$ with Boolean value $\top$). -/
@[expose] def bvContinuumEq (B : Type u) [CompleteBooleanAlgebra B] (μ ν : Cardinal.{u}) : Prop :=
  ∃ b : BVSet.{u, u} B,
    bvIsBij b (checkZF ν.ord.toZFSet) (bvPowerset (checkZF μ.ord.toZFSet)) = ⊤

theorem bvContinuumEq_def (B : Type u) [CompleteBooleanAlgebra B] (μ ν : Cardinal.{u}) :
    bvContinuumEq B μ ν = (∃ b : BVSet.{u, u} B,
      bvIsBij b (checkZF ν.ord.toZFSet) (bvPowerset (checkZF μ.ord.toZFSet)) = ⊤) := rfl

@[simp, grind =] theorem bvContinuumEq_iff {B : Type u} [CompleteBooleanAlgebra B]
    {μ ν : Cardinal.{u}} : bvContinuumEq B μ ν ↔ ∃ b : BVSet.{u, u} B,
      bvIsBij b (checkZF ν.ord.toZFSet) (bvPowerset (checkZF μ.ord.toZFSet)) = ⊤ := Iff.rfl

end ExplicitAlgebraPredicates

section PairAndFuncLemmas

variable {B : Type u} [CompleteBooleanAlgebra B]

private lemma bvEq_checkZF_pairSet (x y : ZFSet.{u}) :
    bvEq (checkZF (B := B) ({x, y} : ZFSet.{u})) (pair (checkZF x) (checkZF y)) = ⊤ := by
  rw [bvEq_eq_iInf_bihimp, eq_top_iff, le_iInf_iff]
  intro z
  rw [bvMem_checkZF_eq_biSup, bvMem_pair]
  have hsup : (⨆ a : ZFSet.{u}, ⨆ (_ : a ∈ ({x, y} : ZFSet.{u})), bvEq z (checkZF a)) =
      bvEq z (checkZF x) ⊔ bvEq z (checkZF y) := by
    refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (sup_le ?_ ?_)
    · rcases ZFSet.mem_pair.mp ha with rfl | rfl
      · exact le_sup_left
      · exact le_sup_right
    · exact le_iSup₂_of_le x (ZFSet.mem_pair.mpr (Or.inl rfl)) le_rfl
    · exact le_iSup₂_of_le y (ZFSet.mem_pair.mpr (Or.inr rfl)) le_rfl
  rw [hsup, bihimp_self]

/-- Check names of Kuratowski ordered pairs agree with `bvOPair` in $V^{(B)}$ with value $\top$. -/
theorem bvEq_checkZF_pair (a b : ZFSet.{u}) :
    bvEq (checkZF (B := B) (ZFSet.pair a b)) (bvOPair (checkZF a) (checkZF b)) = ⊤ := by
  rw [ZFSet.pair, bvOPair_def, singleton_def]
  have h1 : bvEq (checkZF (B := B) ({a, b} : ZFSet.{u})) (pair (checkZF a) (checkZF b)) = ⊤ :=
    bvEq_checkZF_pairSet a b
  have hself : ({a, a} : ZFSet.{u}) = {a} := by ext; simp
  have h2 : bvEq (checkZF (B := B) ({a} : ZFSet.{u})) (pair (checkZF a) (checkZF a)) = ⊤ := by
    simpa only [hself] using bvEq_checkZF_pairSet a a
  have h3 := bvEq_checkZF_pairSet (B := B) ({a} : ZFSet.{u}) {a, b}
  have h4 : bvEq (pair (checkZF (B := B) {a}) (checkZF {a, b}))
      (pair (pair (checkZF a) (checkZF a)) (pair (checkZF a) (checkZF b))) = ⊤ := by
    rw [eq_top_iff]
    calc
      (⊤ : B) = bvEq (checkZF (B := B) {a}) (pair (checkZF a) (checkZF a)) ⊓
          bvEq (checkZF {a, b}) (pair (checkZF a) (checkZF b)) := by rw [h2, h1, top_inf_eq]
      _ ≤ _ := bvEq_pair_of_le _ _ _ _
  rw [eq_top_iff]
  calc
    (⊤ : B) = bvEq (checkZF (B := B) {{a}, {a, b}})
          (pair (checkZF (B := B) {a}) (checkZF {a, b})) ⊓
        bvEq (pair (checkZF (B := B) {a}) (checkZF {a, b}))
          (pair (pair (checkZF a) (checkZF a)) (pair (checkZF a) (checkZF b))) := by
        rw [h3, h4, top_inf_eq]
    _ ≤ _ := bvEq_trans (checkZF (B := B) {{a}, {a, b}})
        (pair (checkZF (B := B) {a}) (checkZF {a, b}))
        (pair (pair (checkZF a) (checkZF a)) (pair (checkZF a) (checkZF b)))

private lemma bvMem_bvOPair_checkZF_eq (g x y : ZFSet.{u}) :
    bvMem (bvOPair (checkZF (B := B) x) (checkZF y)) (checkZF g) =
      bvMem (checkZF (ZFSet.pair x y)) (checkZF g) := by
  refine le_antisymm ?_ ?_
  · have h := bvMem_congr_left (bvOPair (checkZF (B := B) x) (checkZF y))
      (checkZF (ZFSet.pair x y)) (checkZF g)
    rwa [bvEq_symm, bvEq_checkZF_pair, top_inf_eq] at h
  · have h := bvMem_congr_left (checkZF (B := B) (ZFSet.pair x y))
      (bvOPair (checkZF x) (checkZF y)) (checkZF g)
    rwa [bvEq_checkZF_pair, top_inf_eq] at h

/-- Membership of $\langle \check{x}, \check{y} \rangle_B$ in $\check{g}$ equals $\top$ when
$\langle x, y \rangle \in g$. -/
@[simp] theorem bvMem_bvOPair_checkZF_of_mem {g x y : ZFSet.{u}} (h : ZFSet.pair x y ∈ g) :
    bvMem (bvOPair (checkZF (B := B) x) (checkZF y)) (checkZF g) = ⊤ := by
  rw [bvMem_bvOPair_checkZF_eq, bvMem_checkZF_of_mem h]

/-- Membership of $\langle \check{x}, \check{y} \rangle_B$ in $\check{g}$ equals $\bot$ when
$\langle x, y \rangle \notin g$. -/
@[simp] theorem bvMem_bvOPair_checkZF_of_not_mem {g x y : ZFSet.{u}} (h : ZFSet.pair x y ∉ g) :
    bvMem (bvOPair (checkZF (B := B) x) (checkZF y)) (checkZF g) = ⊥ := by
  rw [bvMem_bvOPair_checkZF_eq, bvMem_checkZF_of_not_mem h]

/-- Left-distributed supremum elimination for membership in a check set `checkZF X`. -/
theorem biSup_bvEq_inf_le {X : ZFSet.{u}} {z : BVSet.{u, u} B} {p c : B}
    (h : ∀ x ∈ X, p ⊓ bvEq z (checkZF x) ≤ c) :
    p ⊓ bvMem z (checkZF X) ≤ c := by
  rw [bvMem_checkZF_eq_biSup, inf_iSup_eq]
  refine iSup_le fun x ↦ ?_
  rw [inf_iSup_eq]
  exact iSup_le fun hx ↦ h x hx

/-- Supremum elimination for membership in a check set `checkZF X`. -/
theorem biSup_bvEq_le {X : ZFSet.{u}} {z : BVSet.{u, u} B} {c : B}
    (h : ∀ x ∈ X, bvEq z (checkZF x) ≤ c) :
    bvMem z (checkZF X) ≤ c := by
  rw [← top_inf_eq (bvMem z (checkZF X))]
  exact biSup_bvEq_inf_le fun x hx ↦ inf_le_right.trans (h x hx)

/-- Totality extraction from `b ≤ bvIsFunc f (checkZF X) (checkZF Y)`. -/
theorem le_biSup_bvMem_bvOPair_of_le_bvIsFunc {b : B} {f : BVSet.{u, u} B}
    {X Y : ZFSet.{u}} (hb : b ≤ bvIsFunc f (checkZF X) (checkZF Y))
    {x : ZFSet.{u}} (hx : x ∈ X) :
    b ≤ ⨆ (y : ZFSet.{u}) (_ : y ∈ Y), bvMem (bvOPair (checkZF x) (checkZF y)) f := by
  have htot := hb.trans inf_le_right
  have hx' := (htot.trans (iInf_le _ (checkZF x))).trans (by
    rw [bvMem_checkZF_of_mem hx, top_himp])
  refine hx'.trans (iSup_le fun y ↦ le_himp_iff.mp ?_)
  rw [le_himp_iff, inf_comm]
  refine biSup_bvEq_inf_le fun y₀ hy₀ ↦ ?_
  have hpair : bvEq y (checkZF y₀) ≤
      bvEq (bvOPair (checkZF (B := B) x) y) (bvOPair (checkZF x) (checkZF y₀)) := by
    have h := bvEq_bvOPair_of_le (checkZF (B := B) x) (checkZF x) y (checkZF y₀)
    rwa [bvEq_refl, top_inf_eq] at h
  refine le_iSup₂_of_le y₀ hy₀ ((inf_le_inf_left _ hpair).trans ?_)
  rw [inf_comm]
  exact bvMem_congr_left _ _ f

/-- Single-valuedness extraction from `b ≤ bvIsFunc f (checkZF X) (checkZF Y)`. -/
theorem inf_bvMem_bvOPair_eq_bot_of_le_bvIsFunc {b : B} {f : BVSet.{u, u} B}
    {X Y : ZFSet.{u}} (hb : b ≤ bvIsFunc f (checkZF X) (checkZF Y))
    {x : ZFSet.{u}} (hx : x ∈ X) {y₁ y₂ : ZFSet.{u}} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (hne : y₁ ≠ y₂) :
    b ⊓ bvMem (bvOPair (checkZF x) (checkZF y₁)) f ⊓
      bvMem (bvOPair (checkZF x) (checkZF y₂)) f = ⊥ := by
  have hfun := hb.trans (inf_le_left.trans inf_le_right)
  have h1 := (hfun.trans (iInf_le _ (checkZF x))).trans (by
    rw [bvMem_checkZF_of_mem hx, top_himp])
  have h2 := (h1.trans (iInf_le _ (checkZF y₁))).trans (by
    rw [bvMem_checkZF_of_mem hy₁, top_himp])
  have h3 := (h2.trans (iInf_le _ (checkZF y₂))).trans (by
    rw [bvMem_checkZF_of_mem hy₂, top_himp])
  rw [← le_bot_iff, inf_assoc]
  exact ((inf_le_inf_left _ le_rfl).trans (le_himp_iff.mp h3)).trans
    (bvEq_checkZF_of_ne hne).le

/-- Graph-pair extraction from `b ≤ bvIsFunc f (checkZF X) (checkZF Y)`. -/
theorem inf_bvMem_le_biSup_bvEq_bvOPair_of_le_bvIsFunc {b : B} {f : BVSet.{u, u} B}
    {X Y : ZFSet.{u}} (hb : b ≤ bvIsFunc f (checkZF X) (checkZF Y)) (z : BVSet.{u, u} B) :
    b ⊓ bvMem z f ≤ ⨆ (x : ZFSet.{u}) (_ : x ∈ X), ⨆ (y : ZFSet.{u}) (_ : y ∈ Y),
      bvEq z (bvOPair (checkZF x) (checkZF y)) := by
  have hrel := hb.trans (inf_le_left.trans inf_le_left)
  have hz := le_himp_iff.mp (hrel.trans (iInf_le _ z))
  refine hz.trans (iSup_le fun x ↦ ?_)
  rw [inf_comm]
  refine biSup_bvEq_inf_le (B := B) fun x₀ hx₀ ↦ ?_
  rw [inf_comm, inf_iSup_eq]
  refine iSup_le fun y ↦ ?_
  rw [inf_comm (bvMem y (checkZF Y)), ← inf_assoc]
  refine biSup_bvEq_inf_le (B := B) fun y₀ hy₀ ↦ ?_
  have hle : bvEq x (checkZF x₀) ⊓ bvEq z (bvOPair x y) ⊓ bvEq y (checkZF y₀) ≤
      bvEq z (bvOPair (checkZF x₀) (checkZF y₀)) := by
    rw [inf_comm (bvEq x (checkZF x₀)), inf_assoc]
    exact (inf_le_inf_left _ (bvEq_bvOPair_of_le _ _ _ _)).trans (bvEq_trans _ _ _)
  exact hle.trans
    (le_iSup₂_of_le
      (f := fun x (_ : x ∈ X) ↦ ⨆ (y : ZFSet.{u}) (_ : y ∈ Y),
        bvEq z (bvOPair (checkZF x) (checkZF y)))
      x₀ hx₀ (le_iSup₂_of_le y₀ hy₀ le_rfl))

private lemma bvMem_bvOPair_checkZF_func_le {X Y g : ZFSet.{u}} (hg : ZFSet.IsFunc X Y g)
    (x y₁ y₂ : BVSet.{u, u} B) :
    bvMem (bvOPair x y₁) (checkZF g) ⊓ bvMem (bvOPair x y₂) (checkZF g) ≤ bvEq y₁ y₂ := by
  rw [bvMem_checkZF_eq_biSup, bvMem_checkZF_eq_biSup]
  rw [iSup_inf_eq (f := fun w₁ : ZFSet.{u} ↦ ⨆ (_ : w₁ ∈ g), bvEq (bvOPair x y₁) (checkZF w₁))]
  refine iSup_le fun w₁ ↦ ?_
  rw [iSup_inf_eq]
  refine iSup_le fun hw₁ ↦ ?_
  rw [inf_iSup_eq (f := fun w₂ : ZFSet.{u} ↦ ⨆ (_ : w₂ ∈ g), bvEq (bvOPair x y₂) (checkZF w₂))]
  refine iSup_le fun w₂ ↦ ?_
  rw [inf_iSup_eq]
  refine iSup_le fun hw₂ ↦ ?_
  obtain ⟨x₁, hx₁, y₁₀, _, rfl⟩ := ZFSet.mem_prod.mp (hg.1 hw₁)
  obtain ⟨x₂, _, y₂₀, _, rfl⟩ := ZFSet.mem_prod.mp (hg.1 hw₂)
  rcases eq_or_ne x₁ x₂ with rfl | hx12
  · obtain ⟨_, _, huniq⟩ := hg.2 x₁ hx₁
    have hy12 : y₁₀ = y₂₀ := (huniq y₁₀ hw₁).trans (huniq y₂₀ hw₂).symm
    subst hy12
    have hp1 : bvEq (bvOPair x y₁) (checkZF (B := B) (ZFSet.pair x₁ y₁₀)) ≤
        bvEq x (checkZF x₁) ⊓ bvEq y₁ (checkZF y₁₀) := by
      have ht := bvEq_trans (bvOPair x y₁) (checkZF (B := B) (ZFSet.pair x₁ y₁₀))
        (bvOPair (checkZF x₁) (checkZF y₁₀))
      rw [bvEq_checkZF_pair, inf_top_eq] at ht
      exact ht.trans (bvEq_bvOPair_le _ _ _ _)
    have hp2 : bvEq (bvOPair x y₂) (checkZF (B := B) (ZFSet.pair x₁ y₁₀)) ≤
        bvEq x (checkZF x₁) ⊓ bvEq y₂ (checkZF y₁₀) := by
      have ht := bvEq_trans (bvOPair x y₂) (checkZF (B := B) (ZFSet.pair x₁ y₁₀))
        (bvOPair (checkZF x₁) (checkZF y₁₀))
      rw [bvEq_checkZF_pair, inf_top_eq] at ht
      exact ht.trans (bvEq_bvOPair_le _ _ _ _)
    exact (inf_le_inf (hp1.trans inf_le_right) (hp2.trans inf_le_right)).trans
      ((inf_le_inf_left _ (bvEq_symm y₂ (checkZF y₁₀)).le).trans (bvEq_trans _ _ _))
  · have hp1 : bvEq (bvOPair x y₁) (checkZF (B := B) (ZFSet.pair x₁ y₁₀)) ≤
        bvEq x (checkZF x₁) ⊓ bvEq y₁ (checkZF y₁₀) := by
      have ht := bvEq_trans (bvOPair x y₁) (checkZF (B := B) (ZFSet.pair x₁ y₁₀))
        (bvOPair (checkZF x₁) (checkZF y₁₀))
      rw [bvEq_checkZF_pair, inf_top_eq] at ht
      exact ht.trans (bvEq_bvOPair_le _ _ _ _)
    have hp2 : bvEq (bvOPair x y₂) (checkZF (B := B) (ZFSet.pair x₂ y₂₀)) ≤
        bvEq x (checkZF x₂) ⊓ bvEq y₂ (checkZF y₂₀) := by
      have ht := bvEq_trans (bvOPair x y₂) (checkZF (B := B) (ZFSet.pair x₂ y₂₀))
        (bvOPair (checkZF x₂) (checkZF y₂₀))
      rw [bvEq_checkZF_pair, inf_top_eq] at ht
      exact ht.trans (bvEq_bvOPair_le _ _ _ _)
    exact (inf_le_inf (hp1.trans inf_le_left) (hp2.trans inf_le_left)).trans
      ((inf_le_inf_right _ (bvEq_symm x (checkZF x₁)).le).trans
        ((bvEq_trans _ _ _).trans ((bvEq_checkZF_of_ne hx12).le.trans bot_le)))

/-- Every ground ZFC function `ZFSet.IsFunc X Y g` embeds as a Boolean function
`checkZF g : checkZF X → checkZF Y` with Boolean value $\top$. -/
theorem bvIsFunc_checkZF_of_isFunc {X Y g : ZFSet.{u}} (hg : ZFSet.IsFunc X Y g) :
    bvIsFunc (checkZF (B := B) g) (checkZF X) (checkZF Y) = ⊤ := by
  rw [eq_top_iff, bvIsFunc_def, le_inf_iff, le_inf_iff]
  refine ⟨⟨le_iInf fun z ↦ le_himp_iff.mpr ?_, le_iInf fun x ↦ le_himp_iff.mpr ?_⟩,
    le_iInf fun x ↦ le_himp_iff.mpr ?_⟩
  · rw [top_inf_eq, bvMem_checkZF_eq_biSup]
    refine iSup₂_le fun w hw ↦ ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hg.1 hw)
    have hle : bvEq z (checkZF (B := B) (ZFSet.pair x y)) ≤
        bvEq z (bvOPair (checkZF x) (checkZF y)) := by
      have ht := bvEq_trans z (checkZF (B := B) (ZFSet.pair x y))
        (bvOPair (checkZF x) (checkZF y))
      rwa [bvEq_checkZF_pair, inf_top_eq] at ht
    exact le_iSup_of_le (checkZF x) (le_inf (le_top.trans (bvMem_checkZF_of_mem hx).ge)
      (le_iSup_of_le (checkZF y) (le_inf (le_top.trans (bvMem_checkZF_of_mem hy).ge) hle)))
  · rw [top_inf_eq]
    refine le_iInf fun y₁ ↦ le_himp_iff.mpr (le_iInf fun y₂ ↦ le_himp_iff.mpr (le_himp_iff.mpr ?_))
    exact inf_le_right.trans (bvMem_bvOPair_checkZF_func_le hg x y₁ y₂)
  · rw [top_inf_eq]
    refine biSup_bvEq_le fun x₀ hx₀ ↦ ?_
    obtain ⟨y₀, hy₀g, _⟩ := hg.2 x₀ hx₀
    have hy₀Y : y₀ ∈ Y := (ZFSet.pair_mem_prod.mp (hg.1 hy₀g)).2
    have hmem : bvEq x (checkZF (B := B) x₀) ≤ bvMem (bvOPair x (checkZF y₀)) (checkZF g) := by
      have hp : bvEq x (checkZF (B := B) x₀) ≤
          bvEq (bvOPair (checkZF x₀) (checkZF y₀)) (bvOPair x (checkZF y₀)) := by
        rw [bvEq_symm x (checkZF x₀)]
        have h := bvEq_bvOPair_of_le (checkZF (B := B) x₀) x (checkZF y₀) (checkZF y₀)
        rwa [bvEq_refl, inf_top_eq] at h
      have hm := bvMem_congr_left (bvOPair (checkZF (B := B) x₀) (checkZF y₀))
        (bvOPair x (checkZF y₀)) (checkZF g)
      rw [bvMem_bvOPair_checkZF_of_mem hy₀g, inf_top_eq] at hm
      exact hp.trans hm
    exact le_iSup_of_le (checkZF y₀)
      (le_inf (le_top.trans (bvMem_checkZF_of_mem hy₀Y).ge) hmem)

/-- Every ground cofinal map `c : α → β` embeds as a Boolean cofinal function
`checkZF g : checkZF α → checkZF β` with Boolean value $\top$. -/
theorem bvIsCofinal_checkZF_of_cofinal {α β : Ordinal.{u}} {c : Ordinal.{u} → Ordinal.{u}}
    (hc : ∀ ξ < α, c ξ < β) (hcof : ∀ η < β, ∃ ξ < α, η ≤ c ξ) :
    ∃ g : BVSet.{u, u} B,
      bvIsCofinal g (checkZF α.toZFSet) (checkZF β.toZFSet) = ⊤ := by
  let g_set : ZFSet.{u} := (α.toZFSet.prod β.toZFSet).sep fun z ↦
    ∃ ξ : Ordinal.{u}, ξ < α ∧ z = ZFSet.pair ξ.toZFSet (c ξ).toZFSet
  have hg_func : ZFSet.IsFunc α.toZFSet β.toZFSet g_set := by
    refine ⟨ZFSet.sep_subset, fun z hz ↦ ?_⟩
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    refine ⟨(c ξ).toZFSet, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨hz, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hc ξ hξ)⟩, ξ, hξ, rfl⟩, fun w hw ↦ ?_⟩
    obtain ⟨_, ξ', _, hpair⟩ := ZFSet.mem_sep.mp hw
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hpair
    cases Ordinal.toZFSet_injective h1
    exact h2
  refine ⟨checkZF g_set, ?_⟩
  rw [eq_top_iff, bvIsCofinal_def, le_inf_iff]
  refine ⟨(bvIsFunc_checkZF_of_isFunc hg_func).ge, le_iInf fun ξ ↦ le_himp_iff.mpr ?_⟩
  rw [top_inf_eq]
  refine biSup_bvEq_le fun ξ₀ hξ₀ ↦ ?_
  obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ₀
  obtain ⟨ζ, hζ, hηζ⟩ := hcof η hη
  have hpair_mem : ZFSet.pair ζ.toZFSet (c ζ).toZFSet ∈ g_set :=
    ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hζ,
       Ordinal.toZFSet_mem_toZFSet_iff.mpr (hc ζ hζ)⟩, ζ, hζ, rfl⟩
  have hord : bvEq ξ (checkZF (B := B) η.toZFSet) ≤ bvOrdLe ξ (checkZF (c ζ).toZFSet) := by
    rcases lt_or_eq_of_le hηζ with hlt | rfl
    · have hm := bvMem_congr_left (checkZF (B := B) η.toZFSet) ξ (checkZF (c ζ).toZFSet)
      rw [bvEq_symm, bvMem_checkZF_of_mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt),
        inf_top_eq] at hm
      exact hm.trans le_sup_left
    · exact le_sup_right
  refine le_iSup_of_le (checkZF ζ.toZFSet) (le_inf
    (le_top.trans (bvMem_checkZF_of_mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr hζ)).ge)
    (le_iSup_of_le (checkZF (c ζ).toZFSet) (le_inf
      (le_top.trans (bvMem_checkZF_of_mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hc ζ hζ))).ge)
      (le_inf (le_top.trans (bvMem_bvOPair_checkZF_of_mem hpair_mem).ge) hord))))

end PairAndFuncLemmas

section FirstOrderFormulas

private def isSingForm {k : ℕ} (a s : Language.set.Term (Empty ⊕ Fin k)) :
    Language.set.BoundedFormula Empty k :=
  let w : Language.set.Term (Empty ⊕ Fin (k + 1)) := &(Fin.last k)
  ((w.bdMem (s.liftAt 1 k)).iff (w.bdEqual (a.liftAt 1 k))).all

private def isPairForm {k : ℕ} (a b s : Language.set.Term (Empty ⊕ Fin k)) :
    Language.set.BoundedFormula Empty k :=
  let w : Language.set.Term (Empty ⊕ Fin (k + 1)) := &(Fin.last k)
  ((w.bdMem (s.liftAt 1 k)).iff ((w.bdEqual (a.liftAt 1 k)) ⊔ (w.bdEqual (b.liftAt 1 k)))).all

private def isOPairForm {k : ℕ} (a b p : Language.set.Term (Empty ⊕ Fin k)) :
    Language.set.BoundedFormula Empty k :=
  let a1 := a.liftAt 1 k
  let b1 := b.liftAt 1 k
  let p1 := p.liftAt 1 k
  let s1 : Language.set.Term (Empty ⊕ Fin (k + 1)) := &(Fin.last k)
  let s2 : Language.set.Term (Empty ⊕ Fin (k + 2)) := &(Fin.last (k + 1))
  (isSingForm a1 s1 ⊓
    (isPairForm (a1.liftAt 1 (k + 1)) (b1.liftAt 1 (k + 1)) s2 ⊓
      isPairForm (s1.liftAt 1 (k + 1)) s2 (p1.liftAt 1 (k + 1))).ex).ex

private def hasOPairMem {k : ℕ} (a b f : Language.set.Term (Empty ⊕ Fin k)) :
    Language.set.BoundedFormula Empty k :=
  let p : Language.set.Term (Empty ⊕ Fin (k + 1)) := &(Fin.last k)
  (isOPairForm (a.liftAt 1 k) (b.liftAt 1 k) p ⊓ p.bdMem (f.liftAt 1 k)).ex

private lemma bvVal_isSingForm {B : Type u} [CompleteBooleanAlgebra B] {k : ℕ}
    (a s : Language.set.Term (Empty ⊕ Fin k)) (xs : Fin k → BVSet.{u, u} B) :
    bvVal (isSingForm a s) Empty.elim xs =
      bvEq (bvTermVal (Sum.elim Empty.elim xs) s)
        (singleton (bvTermVal (Sum.elim Empty.elim xs) a)) := by
  simp only [isSingForm, bvVal_all, bvVal_iff, bvVal_bdMem, bvVal_bdEqual, Function.comp_apply,
    bvTermVal_var, bvTermVal_liftAt_one_self, Sum.elim_inr, Fin.snoc_last]
  have h : ∀ z : BVSet.{u, u} B,
      (bvMem z (bvTermVal (Sum.elim Empty.elim xs) s) ⇨
          bvEq z (bvTermVal (Sum.elim Empty.elim xs) a)) ⊓
        (bvEq z (bvTermVal (Sum.elim Empty.elim xs) a) ⇨
          bvMem z (bvTermVal (Sum.elim Empty.elim xs) s)) =
      (bvMem z (bvTermVal (Sum.elim Empty.elim xs) s) ⇨
          bvMem z (singleton (bvTermVal (Sum.elim Empty.elim xs) a))) ⊓
        (bvMem z (singleton (bvTermVal (Sum.elim Empty.elim xs) a)) ⇨
          bvMem z (bvTermVal (Sum.elim Empty.elim xs) s)) :=
    fun z ↦ by rw [bvMem_singleton]
  simp_rw [h]
  exact (bvEq_eq_iInf_himp (B := B) _ _).symm

private lemma bvVal_isPairForm {B : Type u} [CompleteBooleanAlgebra B] {k : ℕ}
    (a b s : Language.set.Term (Empty ⊕ Fin k)) (xs : Fin k → BVSet.{u, u} B) :
    bvVal (isPairForm a b s) Empty.elim xs =
      bvEq (bvTermVal (Sum.elim Empty.elim xs) s)
        (pair (bvTermVal (Sum.elim Empty.elim xs) a) (bvTermVal (Sum.elim Empty.elim xs) b)) := by
  simp only [isPairForm, bvVal_all, bvVal_iff, bvVal_bdMem, bvVal_bdEqual, bvVal_sup,
    Function.comp_apply, bvTermVal_var, bvTermVal_liftAt_one_self, Sum.elim_inr, Fin.snoc_last]
  simp_rw [← bvMem_pair]
  exact (bvEq_eq_iInf_himp (B := B) _ _).symm

private lemma bvVal_isOPairForm {B : Type u} [CompleteBooleanAlgebra B] {k : ℕ}
    (a b p : Language.set.Term (Empty ⊕ Fin k)) (xs : Fin k → BVSet.{u, u} B) :
    bvVal (isOPairForm a b p) Empty.elim xs =
      bvEq (bvTermVal (Sum.elim Empty.elim xs) p)
        (bvOPair (bvTermVal (Sum.elim Empty.elim xs) a) (bvTermVal (Sum.elim Empty.elim xs) b))
          := by
  simp only [isOPairForm, bvVal_ex, bvVal_inf, bvVal_isSingForm, bvVal_isPairForm,
    Function.comp_apply, bvTermVal_var, bvTermVal_liftAt_one_self, Sum.elim_inr, Fin.snoc_last,
    bvOPair_def]
  set a' := bvTermVal (Sum.elim Empty.elim xs) a
  set b' := bvTermVal (Sum.elim Empty.elim xs) b
  set p' := bvTermVal (Sum.elim Empty.elim xs) p
  refine le_antisymm (iSup_le fun s1 ↦ ?_) ?_
  · rw [inf_iSup_eq]
    refine iSup_le fun s2 ↦ ?_
    have hp : bvEq s1 (singleton a') ⊓ bvEq s2 (pair a' b') ≤
        bvEq (pair s1 s2) (pair (singleton a') (pair a' b')) := bvEq_pair_of_le _ _ _ _
    calc
      bvEq s1 (singleton a') ⊓ (bvEq s2 (pair a' b') ⊓ bvEq p' (pair s1 s2))
          = bvEq p' (pair s1 s2) ⊓ (bvEq s1 (singleton a') ⊓ bvEq s2 (pair a' b')) := by ac_rfl
      _ ≤ bvEq p' (pair s1 s2) ⊓ bvEq (pair s1 s2) (pair (singleton a') (pair a' b')) :=
          inf_le_inf_left _ hp
      _ ≤ bvEq p' (pair (singleton a') (pair a' b')) := bvEq_trans _ _ _
  · refine le_iSup_of_le (singleton a') (le_inf (by rw [bvEq_refl]; exact le_top)
      (le_iSup_of_le (pair a' b') (le_inf (by rw [bvEq_refl]; exact le_top) le_rfl)))

private lemma bvVal_hasOPairMem {B : Type u} [CompleteBooleanAlgebra B] {k : ℕ}
    (a b f : Language.set.Term (Empty ⊕ Fin k)) (xs : Fin k → BVSet.{u, u} B) :
    bvVal (hasOPairMem a b f) Empty.elim xs =
      bvMem (bvOPair (bvTermVal (Sum.elim Empty.elim xs) a)
        (bvTermVal (Sum.elim Empty.elim xs) b)) (bvTermVal (Sum.elim Empty.elim xs) f) := by
  simp only [hasOPairMem, bvVal_ex, bvVal_inf, bvVal_isOPairForm, bvVal_bdMem,
    Function.comp_apply, bvTermVal_var, bvTermVal_liftAt_one_self, Sum.elim_inr, Fin.snoc_last]
  refine le_antisymm (iSup_le fun p ↦ bvMem_congr_left _ _ _) ?_
  refine le_iSup_of_le (bvOPair (bvTermVal (Sum.elim Empty.elim xs) a)
    (bvTermVal (Sum.elim Empty.elim xs) b)) ?_
  rw [bvEq_refl, top_inf_eq]

private def isFuncForm {k : ℕ} (f x y : Language.set.Term (Empty ⊕ Fin k)) :
    Language.set.BoundedFormula Empty k :=
  let relPart : Language.set.BoundedFormula Empty k :=
    let z : Language.set.Term (Empty ⊕ Fin (k + 1)) := &(Fin.last k)
    let a : Language.set.Term (Empty ⊕ Fin (k + 2)) := &(Fin.last (k + 1))
    let b : Language.set.Term (Empty ⊕ Fin (k + 3)) := &(Fin.last (k + 2))
    BoundedFormula.bdAll f
      (BoundedFormula.bdEx (x.liftAt 1 k)
        (BoundedFormula.bdEx ((y.liftAt 1 k).liftAt 1 (k + 1))
          (isOPairForm (a.liftAt 1 (k + 2)) b ((z.liftAt 1 (k + 1)).liftAt 1 (k + 2)))))
  let uniqPart : Language.set.BoundedFormula Empty k :=
    let a : Language.set.Term (Empty ⊕ Fin (k + 1)) := &(Fin.last k)
    let b1 : Language.set.Term (Empty ⊕ Fin (k + 2)) := &(Fin.last (k + 1))
    let b2 : Language.set.Term (Empty ⊕ Fin (k + 3)) := &(Fin.last (k + 2))
    let f3 := ((f.liftAt 1 k).liftAt 1 (k + 1)).liftAt 1 (k + 2)
    BoundedFormula.bdAll x
      (BoundedFormula.bdAll (y.liftAt 1 k)
        (BoundedFormula.bdAll ((y.liftAt 1 k).liftAt 1 (k + 1))
          ((hasOPairMem ((a.liftAt 1 (k + 1)).liftAt 1 (k + 2)) (b1.liftAt 1 (k + 2)) f3 ⊓
            hasOPairMem ((a.liftAt 1 (k + 1)).liftAt 1 (k + 2)) b2 f3).imp
              ((b1.liftAt 1 (k + 2)).bdEqual b2))))
  let totPart : Language.set.BoundedFormula Empty k :=
    let a : Language.set.Term (Empty ⊕ Fin (k + 1)) := &(Fin.last k)
    let b : Language.set.Term (Empty ⊕ Fin (k + 2)) := &(Fin.last (k + 1))
    BoundedFormula.bdAll x
      (BoundedFormula.bdEx (y.liftAt 1 k)
        (hasOPairMem (a.liftAt 1 (k + 1)) b ((f.liftAt 1 k).liftAt 1 (k + 1))))
  relPart ⊓ uniqPart ⊓ totPart

private def isInjForm {k : ℕ} (f x y : Language.set.Term (Empty ⊕ Fin k)) :
    Language.set.BoundedFormula Empty k :=
  let a1 : Language.set.Term (Empty ⊕ Fin (k + 1)) := &(Fin.last k)
  let a2 : Language.set.Term (Empty ⊕ Fin (k + 2)) := &(Fin.last (k + 1))
  let b : Language.set.Term (Empty ⊕ Fin (k + 3)) := &(Fin.last (k + 2))
  let f3 := ((f.liftAt 1 k).liftAt 1 (k + 1)).liftAt 1 (k + 2)
  isFuncForm f x y ⊓
    BoundedFormula.bdAll x
      (BoundedFormula.bdAll (x.liftAt 1 k)
        (BoundedFormula.bdAll ((y.liftAt 1 k).liftAt 1 (k + 1))
          ((hasOPairMem ((a1.liftAt 1 (k + 1)).liftAt 1 (k + 2)) b f3 ⊓
            hasOPairMem (a2.liftAt 1 (k + 2)) b f3).imp
              (((a1.liftAt 1 (k + 1)).liftAt 1 (k + 2)).bdEqual (a2.liftAt 1 (k + 2))))))

private def isSurjForm {k : ℕ} (f x y : Language.set.Term (Empty ⊕ Fin k)) :
    Language.set.BoundedFormula Empty k :=
  let b : Language.set.Term (Empty ⊕ Fin (k + 1)) := &(Fin.last k)
  let a : Language.set.Term (Empty ⊕ Fin (k + 2)) := &(Fin.last (k + 1))
  isFuncForm f x y ⊓
    BoundedFormula.bdAll y
      (BoundedFormula.bdEx (x.liftAt 1 k)
        (hasOPairMem a (b.liftAt 1 (k + 1)) ((f.liftAt 1 k).liftAt 1 (k + 1))))

private def isBijForm {k : ℕ} (f x y : Language.set.Term (Empty ⊕ Fin k)) :
    Language.set.BoundedFormula Empty k :=
  isInjForm f x y ⊓ isSurjForm f x y

private lemma bvVal_isFuncForm {B : Type u} [CompleteBooleanAlgebra B] {k : ℕ}
    (f x y : Language.set.Term (Empty ⊕ Fin k)) (xs : Fin k → BVSet.{u, u} B) :
    bvVal (isFuncForm f x y) Empty.elim xs =
      bvIsFunc (bvTermVal (Sum.elim Empty.elim xs) f)
        (bvTermVal (Sum.elim Empty.elim xs) x) (bvTermVal (Sum.elim Empty.elim xs) y) := by
  simp only [isFuncForm, bvVal_inf, bvVal_bdAll, bvVal_bdEx, bvVal_imp, bvVal_bdEqual,
    bvVal_isOPairForm, bvVal_hasOPairMem, Function.comp_apply, bvTermVal_var,
    bvTermVal_liftAt_one_self, Sum.elim_inr, Fin.snoc_last]
  rfl

private lemma bvVal_isInjForm {B : Type u} [CompleteBooleanAlgebra B] {k : ℕ}
    (f x y : Language.set.Term (Empty ⊕ Fin k)) (xs : Fin k → BVSet.{u, u} B) :
    bvVal (isInjForm f x y) Empty.elim xs =
      bvIsInj (bvTermVal (Sum.elim Empty.elim xs) f)
        (bvTermVal (Sum.elim Empty.elim xs) x) (bvTermVal (Sum.elim Empty.elim xs) y) := by
  simp only [isInjForm, bvVal_inf, bvVal_isFuncForm, bvVal_bdAll, bvVal_imp,
    bvVal_bdEqual, bvVal_hasOPairMem, Function.comp_apply, bvTermVal_var,
    bvTermVal_liftAt_one_self, Sum.elim_inr, Fin.snoc_last]
  rfl

private lemma bvVal_isSurjForm {B : Type u} [CompleteBooleanAlgebra B] {k : ℕ}
    (f x y : Language.set.Term (Empty ⊕ Fin k)) (xs : Fin k → BVSet.{u, u} B) :
    bvVal (isSurjForm f x y) Empty.elim xs =
      bvIsSurj (bvTermVal (Sum.elim Empty.elim xs) f)
        (bvTermVal (Sum.elim Empty.elim xs) x) (bvTermVal (Sum.elim Empty.elim xs) y) := by
  simp only [isSurjForm, bvVal_inf, bvVal_isFuncForm, bvVal_bdAll, bvVal_bdEx,
    bvVal_hasOPairMem, Function.comp_apply, bvTermVal_var,
    bvTermVal_liftAt_one_self, Sum.elim_inr, Fin.snoc_last]
  rfl

private lemma bvVal_isBijForm {B : Type u} [CompleteBooleanAlgebra B] {k : ℕ}
    (f x y : Language.set.Term (Empty ⊕ Fin k)) (xs : Fin k → BVSet.{u, u} B) :
    bvVal (isBijForm f x y) Empty.elim xs =
      bvIsBij (bvTermVal (Sum.elim Empty.elim xs) f)
        (bvTermVal (Sum.elim Empty.elim xs) x) (bvTermVal (Sum.elim Empty.elim xs) y) := by
  simp only [isBijForm, bvVal_inf, bvVal_isInjForm, bvVal_isSurjForm, bvIsBij_def]

/-- First-order $\mathcal{L}_{\in}$-formula expressing that `v₀` is a function `v₁ → v₂`. -/
def isFuncFormula : Language.set.BoundedFormula Empty 3 :=
  isFuncForm (&0) (&1) (&2)

/-- First-order $\mathcal{L}_{\in}$-formula expressing that `v₀` is covered on every pair
$\langle x, y \rangle \in v_0$ by `y ∈ v₁(x)`. -/
def funcCoveredByFormula : Language.set.BoundedFormula Empty 2 :=
  let x : Language.set.Term (Empty ⊕ Fin 5) := &2
  let y : Language.set.Term (Empty ⊕ Fin 5) := &3
  let s : Language.set.Term (Empty ⊕ Fin 5) := &4
  ((hasOPairMem x y (&0) ⊓ hasOPairMem x s (&1)).imp (y.bdMem s)).all.all.all

/-- First-order $\mathcal{L}_{\in}$-formula expressing that $|v_0| \le |\mathcal{P}(v_1)|$
($2^{|v_1|} \ge |v_0|$). -/
def continuumGeFormula : Language.set.BoundedFormula Empty 2 :=
  let z : Language.set.Term (Empty ⊕ Fin 4) := &(Fin.last 3)
  let w : Language.set.Term (Empty ⊕ Fin 5) := &(Fin.last 4)
  let p3 : Language.set.Term (Empty ⊕ Fin 3) := &(Fin.last 2)
  let isPow : Language.set.BoundedFormula Empty 3 :=
    ((z.bdMem (p3.liftAt 1 3)).iff
      (BoundedFormula.bdAll z (w.bdMem (&1 : Language.set.Term (Empty ⊕ Fin 5))))).all
  let h4 : Language.set.Term (Empty ⊕ Fin 4) := &(Fin.last 3)
  (isPow ⊓ (isInjForm h4 (&0) (p3.liftAt 1 3)).ex).ex

/-- First-order $\mathcal{L}_{\in}$-formula expressing that $|v_0| = |\mathcal{P}(v_1)|$
($2^{|v_1|} = |v_0|$). -/
def continuumEqFormula : Language.set.BoundedFormula Empty 2 :=
  let z : Language.set.Term (Empty ⊕ Fin 4) := &(Fin.last 3)
  let w : Language.set.Term (Empty ⊕ Fin 5) := &(Fin.last 4)
  let p3 : Language.set.Term (Empty ⊕ Fin 3) := &(Fin.last 2)
  let isPow : Language.set.BoundedFormula Empty 3 :=
    ((z.bdMem (p3.liftAt 1 3)).iff
      (BoundedFormula.bdAll z (w.bdMem (&1 : Language.set.Term (Empty ⊕ Fin 5))))).all
  let b4 : Language.set.Term (Empty ⊕ Fin 4) := &(Fin.last 3)
  (isPow ⊓ (isBijForm b4 (&0) (p3.liftAt 1 3)).ex).ex

@[simp] theorem bvVal_isFuncFormula {B : Type u} [CompleteBooleanAlgebra B]
    (f X Y : BVSet.{u, u} B) :
    bvVal isFuncFormula Empty.elim ![f, X, Y] = bvIsFunc f X Y := by
  simp [isFuncFormula, bvVal_isFuncForm]

@[simp] theorem bvVal_funcCoveredByFormula {B : Type u} [CompleteBooleanAlgebra B]
    (f H : BVSet.{u, u} B) :
    bvVal funcCoveredByFormula Empty.elim ![f, H] =
      ⨅ x : BVSet.{u, u} B, ⨅ y : BVSet.{u, u} B, ⨅ s : BVSet.{u, u} B,
        (bvMem (bvOPair x y) f ⊓ bvMem (bvOPair x s) H) ⇨ bvMem y s := by
  simp only [funcCoveredByFormula, bvVal_all, bvVal_imp, bvVal_inf, bvVal_hasOPairMem,
    bvVal_bdMem]
  rfl

theorem bvVal_continuumGeFormula_of_bvContinuumGe {B : Type u} [CompleteBooleanAlgebra B]
    {μ ν : Cardinal.{u}} (h : bvContinuumGe B μ ν) :
    bvVal continuumGeFormula Empty.elim
      ![checkZF (B := B) ν.ord.toZFSet, checkZF (B := B) μ.ord.toZFSet] = ⊤ := by
  obtain ⟨hname, hh⟩ := h
  rw [eq_top_iff, continuumGeFormula, bvVal_ex]
  refine le_iSup_of_le (bvPowerset (checkZF μ.ord.toZFSet)) ?_
  rw [bvVal_inf, le_inf_iff]
  refine ⟨?_, ?_⟩
  · rw [bvVal_all]
    refine le_iInf fun z ↦ ?_
    simp only [bvVal_iff, bvVal_bdMem, bvVal_bdAll, Function.comp_apply, bvTermVal_var,
      bvTermVal_liftAt_one_self, Sum.elim_inr, Fin.snoc_last]
    have hmu : ∀ w : BVSet.{u, u} B,
        Fin.snoc (α := fun _ ↦ BVSet.{u, u} B)
          (Fin.snoc (α := fun _ ↦ BVSet.{u, u} B)
            (Fin.snoc (α := fun _ ↦ BVSet.{u, u} B)
              ![checkZF (B := B) ν.ord.toZFSet, checkZF μ.ord.toZFSet]
              (bvPowerset (checkZF μ.ord.toZFSet))) z) w 1 = checkZF μ.ord.toZFSet :=
      fun _ ↦ rfl
    simp_rw [hmu, bvMem_bvPowerset, himp_self, inf_idem]
    exact le_rfl
  · rw [bvVal_ex]
    refine le_iSup_of_le hname ?_
    rw [bvVal_isInjForm]
    change (⊤ : B) ≤ bvIsInj hname (checkZF ν.ord.toZFSet) (bvPowerset (checkZF μ.ord.toZFSet))
    exact hh.ge

theorem bvVal_continuumEqFormula_of_bvContinuumEq {B : Type u} [CompleteBooleanAlgebra B]
    {μ ν : Cardinal.{u}} (h : bvContinuumEq B μ ν) :
    bvVal continuumEqFormula Empty.elim
      ![checkZF (B := B) ν.ord.toZFSet, checkZF (B := B) μ.ord.toZFSet] = ⊤ := by
  obtain ⟨bname, hb⟩ := h
  rw [eq_top_iff, continuumEqFormula, bvVal_ex]
  refine le_iSup_of_le (bvPowerset (checkZF μ.ord.toZFSet)) ?_
  rw [bvVal_inf, le_inf_iff]
  refine ⟨?_, ?_⟩
  · rw [bvVal_all]
    refine le_iInf fun z ↦ ?_
    simp only [bvVal_iff, bvVal_bdMem, bvVal_bdAll, Function.comp_apply, bvTermVal_var,
      bvTermVal_liftAt_one_self, Sum.elim_inr, Fin.snoc_last]
    have hmu : ∀ w : BVSet.{u, u} B,
        Fin.snoc (α := fun _ ↦ BVSet.{u, u} B)
          (Fin.snoc (α := fun _ ↦ BVSet.{u, u} B)
            (Fin.snoc (α := fun _ ↦ BVSet.{u, u} B)
              ![checkZF (B := B) ν.ord.toZFSet, checkZF μ.ord.toZFSet]
              (bvPowerset (checkZF μ.ord.toZFSet))) z) w 1 = checkZF μ.ord.toZFSet :=
      fun _ ↦ rfl
    simp_rw [hmu, bvMem_bvPowerset, himp_self, inf_idem]
    exact le_rfl
  · rw [bvVal_ex]
    refine le_iSup_of_le bname ?_
    rw [bvVal_isBijForm]
    change (⊤ : B) ≤ bvIsBij bname (checkZF ν.ord.toZFSet) (bvPowerset (checkZF μ.ord.toZFSet))
    exact hb.ge

end FirstOrderFormulas

section CardinalAndContinuumBridges

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Congruence of ordered-pair membership in both coordinates. -/
theorem bvMem_bvOPair_congr {f x₁ x₂ y₁ y₂ : BVSet.{u, u} B} :
    bvEq x₁ x₂ ⊓ bvEq y₁ y₂ ⊓ bvMem (bvOPair x₁ y₁) f ≤ bvMem (bvOPair x₂ y₂) f :=
  (inf_le_inf_right _ (bvEq_bvOPair_of_le x₁ x₂ y₁ y₂)).trans (bvMem_congr_left _ _ f)

/-- Single-valuedness extraction from a Boolean function with value `⊤`. -/
theorem bvIsFunc_uniq {f X Y : BVSet.{u, u} B} (hf : (⊤ : B) ≤ bvIsFunc f X Y)
    (x y₁ y₂ : BVSet.{u, u} B) :
    bvMem x X ⊓ bvMem y₁ Y ⊓ bvMem y₂ Y ⊓
      bvMem (bvOPair x y₁) f ⊓ bvMem (bvOPair x y₂) f ≤ bvEq y₁ y₂ := by
  have h1 := le_himp_iff.mp ((hf.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ x))
  have h2 := le_himp_iff.mp (h1.trans (iInf_le _ y₁))
  have h3 := le_himp_iff.mp (h2.trans (iInf_le _ y₂))
  have h4 := le_himp_iff.mp h3
  rw [top_inf_eq] at h4
  exact (le_inf (inf_le_left.trans inf_le_left)
    (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).trans h4

/-- Injectivity extraction from a Boolean injection with value `⊤`. -/
theorem bvIsInj_inj {f X Y : BVSet.{u, u} B} (hf : (⊤ : B) ≤ bvIsInj f X Y)
    (x₁ x₂ y : BVSet.{u, u} B) :
    bvMem x₁ X ⊓ bvMem x₂ X ⊓ bvMem y Y ⊓
      bvMem (bvOPair x₁ y) f ⊓ bvMem (bvOPair x₂ y) f ≤ bvEq x₁ x₂ := by
  have h1 := le_himp_iff.mp ((hf.trans inf_le_right).trans (iInf_le _ x₁))
  have h2 := le_himp_iff.mp (h1.trans (iInf_le _ x₂))
  have h3 := le_himp_iff.mp (h2.trans (iInf_le _ y))
  have h4 := le_himp_iff.mp h3
  rw [top_inf_eq] at h4
  exact (le_inf (inf_le_left.trans inf_le_left)
    (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).trans h4

/-- Totality extraction from a Boolean function with value `⊤`. -/
theorem bvIsFunc_tot {f X Y : BVSet.{u, u} B} (hf : (⊤ : B) ≤ bvIsFunc f X Y)
    (x : BVSet.{u, u} B) :
    bvMem x X ≤ ⨆ y : BVSet.{u, u} B, bvMem y Y ⊓ bvMem (bvOPair x y) f := by
  simpa only [top_inf_eq] using le_himp_iff.mp ((hf.trans inf_le_right).trans (iInf_le _ x))

/-- Surjectivity extraction from a Boolean surjection with value `⊤`. -/
theorem bvIsSurj_surj {f X Y : BVSet.{u, u} B} (hf : (⊤ : B) ≤ bvIsSurj f X Y)
    (y : BVSet.{u, u} B) :
    bvMem y Y ≤ ⨆ x : BVSet.{u, u} B, bvMem x X ⊓ bvMem (bvOPair x y) f := by
  simpa only [top_inf_eq] using le_himp_iff.mp ((hf.trans inf_le_right).trans (iInf_le _ y))

/-- Boolean-valued graph of a relation `R : BVSet B → BVSet B → B` restricted to `X × Y`. -/
@[expose] def mkBVGraph (X Y : BVSet.{u, u} B) (R : BVSet.{u, u} B → BVSet.{u, u} B → B) :
    BVSet.{u, u} B :=
  ⟨X.dom × Y.dom, fun p ↦ bvOPair (X.elem p.1) (Y.elem p.2),
    fun p ↦ X.val p.1 ⊓ Y.val p.2 ⊓ R (X.elem p.1) (Y.elem p.2)⟩

theorem mkBVGraph_def (X Y : BVSet.{u, u} B) (R : BVSet.{u, u} B → BVSet.{u, u} B → B) :
    mkBVGraph X Y R = ⟨X.dom × Y.dom, fun p ↦ bvOPair (X.elem p.1) (Y.elem p.2),
      fun p ↦ X.val p.1 ⊓ Y.val p.2 ⊓ R (X.elem p.1) (Y.elem p.2)⟩ := rfl

private lemma bvMem_mkBVGraph_le {X Y : BVSet.{u, u} B}
    {R : BVSet.{u, u} B → BVSet.{u, u} B → B} (z : BVSet.{u, u} B) :
    bvMem z (mkBVGraph X Y R) ≤
      ⨆ x : BVSet.{u, u} B, bvMem x X ⊓
        ⨆ y : BVSet.{u, u} B, bvMem y Y ⊓ bvEq z (bvOPair x y) := by
  rw [mkBVGraph_def, bvMem_mk]
  refine iSup_le fun p ↦ le_iSup_of_le (X.elem p.1) (le_inf
    ((inf_le_left.trans (inf_le_left.trans inf_le_left)).trans (val_le_bvMem_elem X p.1))
    (le_iSup_of_le (Y.elem p.2) (le_inf
      ((inf_le_left.trans (inf_le_left.trans inf_le_right)).trans (val_le_bvMem_elem Y p.2))
      inf_le_right)))

/-- Pair membership in `mkBVGraph X Y R` for an extensional relation `R`. -/
theorem bvMem_bvOPair_mkBVGraph {X Y : BVSet.{u, u} B}
    {R : BVSet.{u, u} B → BVSet.{u, u} B → B}
    (hR : ∀ x₁ x₂ y₁ y₂, bvEq x₁ x₂ ⊓ bvEq y₁ y₂ ⊓ R x₁ y₁ ≤ R x₂ y₂)
    (x y : BVSet.{u, u} B) :
    bvMem (bvOPair x y) (mkBVGraph X Y R) = bvMem x X ⊓ bvMem y Y ⊓ R x y := by
  refine le_antisymm ?_ ?_
  · rw [mkBVGraph_def, bvMem_mk]
    refine iSup_le fun p ↦ ?_
    have hp := bvEq_bvOPair_le x y (X.elem p.1) (Y.elem p.2)
    refine le_inf (le_inf ?_ ?_) ?_
    · rw [bvMem_eq_iSup]; exact le_iSup_of_le p.1 (le_inf
        (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (inf_le_right.trans (hp.trans inf_le_left)))
    · rw [bvMem_eq_iSup]; exact le_iSup_of_le p.2 (le_inf
        (inf_le_left.trans (inf_le_left.trans inf_le_right))
        (inf_le_right.trans (hp.trans inf_le_right)))
    · refine (le_inf (le_inf ?_ ?_) (inf_le_left.trans inf_le_right)).trans (hR _ x _ y)
      · rw [bvEq_symm (X.elem p.1) x]; exact inf_le_right.trans (hp.trans inf_le_left)
      · rw [bvEq_symm (Y.elem p.2) y]; exact inf_le_right.trans (hp.trans inf_le_right)
  · rw [bvMem_eq_iSup x X, bvMem_eq_iSup y Y, iSup_inf_eq, iSup_inf_eq]
    refine iSup_le fun i ↦ ?_; rw [inf_iSup_eq, iSup_inf_eq]
    refine iSup_le fun j ↦ ?_; rw [mkBVGraph_def, bvMem_mk]
    refine le_iSup_of_le (i, j) (le_inf (le_inf (le_inf
      (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (inf_le_left.trans (inf_le_right.trans inf_le_left))) ?_) ?_)
    · exact (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
        (inf_le_left.trans (inf_le_right.trans inf_le_right))) inf_le_right).trans (hR x _ y _)
    · exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
        (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans (bvEq_bvOPair_of_le x _ y _)

/-- Lower bound for `bvIsFunc (mkBVGraph X Y R) X Y` from single-valuedness and totality. -/
theorem le_bvIsFunc_mkBVGraph {b : B} {X Y : BVSet.{u, u} B}
    {R : BVSet.{u, u} B → BVSet.{u, u} B → B}
    (hR : ∀ x₁ x₂ y₁ y₂, bvEq x₁ x₂ ⊓ bvEq y₁ y₂ ⊓ R x₁ y₁ ≤ R x₂ y₂)
    (huniq : ∀ x y₁ y₂, b ⊓ bvMem x X ⊓ bvMem y₁ Y ⊓ bvMem y₂ Y ⊓ R x y₁ ⊓ R x y₂ ≤ bvEq y₁ y₂)
    (htot : ∀ x, b ⊓ bvMem x X ≤ ⨆ y : BVSet.{u, u} B, bvMem y Y ⊓ R x y) :
    b ≤ bvIsFunc (mkBVGraph X Y R) X Y := by
  rw [bvIsFunc_def, le_inf_iff, le_inf_iff]
  refine ⟨⟨le_iInf fun z ↦ le_himp_iff.mpr (inf_le_right.trans (bvMem_mkBVGraph_le z)),
    le_iInf fun x ↦ le_himp_iff.mpr (le_iInf fun y₁ ↦ le_himp_iff.mpr
      (le_iInf fun y₂ ↦ le_himp_iff.mpr (le_himp_iff.mpr ?_)))⟩,
    le_iInf fun x ↦ le_himp_iff.mpr ?_⟩
  · rw [bvMem_bvOPair_mkBVGraph hR, bvMem_bvOPair_mkBVGraph hR]
    exact (le_inf (le_inf (le_inf (le_inf (le_inf
      (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
      (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
      (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      (inf_le_left.trans inf_le_right))
      (inf_le_right.trans (inf_le_left.trans inf_le_right)))
      (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans (huniq x y₁ y₂)
  · refine (le_inf inf_le_right (htot x)).trans ?_; rw [inf_iSup_eq]
    refine iSup_le fun y ↦ le_iSup_of_le y ?_; rw [bvMem_bvOPair_mkBVGraph hR]
    exact le_inf (inf_le_right.trans inf_le_left)
      (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (inf_le_right.trans inf_le_right))

/-- Lower bound for `bvIsInj (mkBVGraph X Y R) X Y`. -/
theorem le_bvIsInj_mkBVGraph {b : B} {X Y : BVSet.{u, u} B}
    {R : BVSet.{u, u} B → BVSet.{u, u} B → B}
    (hR : ∀ x₁ x₂ y₁ y₂, bvEq x₁ x₂ ⊓ bvEq y₁ y₂ ⊓ R x₁ y₁ ≤ R x₂ y₂)
    (hfunc : b ≤ bvIsFunc (mkBVGraph X Y R) X Y)
    (hinj : ∀ x₁ x₂ y, b ⊓ bvMem x₁ X ⊓ bvMem x₂ X ⊓ bvMem y Y ⊓ R x₁ y ⊓ R x₂ y ≤ bvEq x₁ x₂) :
    b ≤ bvIsInj (mkBVGraph X Y R) X Y := by
  rw [bvIsInj_def, le_inf_iff]
  refine ⟨hfunc, le_iInf fun x₁ ↦ le_himp_iff.mpr (le_iInf fun x₂ ↦ le_himp_iff.mpr
    (le_iInf fun y ↦ le_himp_iff.mpr (le_himp_iff.mpr ?_)))⟩
  rw [bvMem_bvOPair_mkBVGraph hR, bvMem_bvOPair_mkBVGraph hR]
  exact (le_inf (le_inf (le_inf (le_inf (le_inf
    (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
    (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
    (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    (inf_le_left.trans inf_le_right))
    (inf_le_right.trans (inf_le_left.trans inf_le_right)))
    (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans (hinj x₁ x₂ y)

/-- Lower bound for `bvIsSurj (mkBVGraph X Y R) X Y`. -/
theorem le_bvIsSurj_mkBVGraph {b : B} {X Y : BVSet.{u, u} B}
    {R : BVSet.{u, u} B → BVSet.{u, u} B → B}
    (hR : ∀ x₁ x₂ y₁ y₂, bvEq x₁ x₂ ⊓ bvEq y₁ y₂ ⊓ R x₁ y₁ ≤ R x₂ y₂)
    (hfunc : b ≤ bvIsFunc (mkBVGraph X Y R) X Y)
    (hsurj : ∀ y, b ⊓ bvMem y Y ≤ ⨆ x : BVSet.{u, u} B, bvMem x X ⊓ R x y) :
    b ≤ bvIsSurj (mkBVGraph X Y R) X Y := by
  rw [bvIsSurj_def, le_inf_iff]
  refine ⟨hfunc, le_iInf fun y ↦ le_himp_iff.mpr ?_⟩
  refine (le_inf inf_le_right (hsurj y)).trans ?_; rw [inf_iSup_eq]
  refine iSup_le fun x ↦ le_iSup_of_le x ?_; rw [bvMem_bvOPair_mkBVGraph hR]
  exact le_inf (inf_le_right.trans inf_le_left)
    (le_inf (le_inf (inf_le_right.trans inf_le_left) inf_le_left) (inf_le_right.trans inf_le_right))

private lemma bvFunc_postcomp_le {b : B} {X A C : ZFSet.{u}} {f : BVSet.{u, u} B}
    (hb : b ≤ bvIsFunc f (checkZF X) (checkZF A))
    (π : ZFSet.{u} → ZFSet.{u}) (hπ : ∀ z ∈ A, π z ∈ C) :
    let R : BVSet.{u, u} B → BVSet.{u, u} B → B :=
      fun x y ↦ ⨆ (z : ZFSet.{u}) (_ : z ∈ A),
        bvMem (bvOPair x (checkZF z)) f ⊓ bvEq y (checkZF (π z))
    (∀ x₁ x₂ y₁ y₂, bvEq x₁ x₂ ⊓ bvEq y₁ y₂ ⊓ R x₁ y₁ ≤ R x₂ y₂) ∧
    b ≤ bvIsFunc (mkBVGraph (checkZF X) (checkZF C) R) (checkZF X) (checkZF C) := by
  intro R
  have hR : ∀ x₁ x₂ y₁ y₂, bvEq x₁ x₂ ⊓ bvEq y₁ y₂ ⊓ R x₁ y₁ ≤ R x₂ y₂ := by
    intro x₁ x₂ y₁ y₂; dsimp only [R]; rw [inf_iSup_eq]
    refine iSup_le fun z ↦ ?_; rw [inf_iSup_eq]
    refine iSup_le fun hz ↦ le_iSup₂_of_le z hz (le_inf ?_ ?_)
    · have hc : bvEq x₁ x₂ ⊓ bvEq (checkZF z) (checkZF z) ⊓ bvMem (bvOPair x₁ (checkZF z)) f ≤
          bvMem (bvOPair x₂ (checkZF z)) f := bvMem_bvOPair_congr
      rw [bvEq_refl, inf_top_eq] at hc
      exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans hc
    · refine (le_inf ?_ (inf_le_right.trans inf_le_right)).trans (bvEq_trans _ _ _)
      rw [bvEq_symm y₂ y₁]; exact inf_le_left.trans inf_le_right
  refine ⟨hR, le_bvIsFunc_mkBVGraph hR ?_ ?_⟩
  · intro x y₁ y₂; dsimp only [R]
    refine (inf_le_inf_right _ (inf_le_inf_right _ (inf_le_left.trans inf_le_left))).trans ?_
    rw [inf_iSup_eq]; refine iSup_le fun z₂ ↦ ?_; rw [inf_iSup_eq]; refine iSup_le fun hz₂ ↦ ?_
    rw [inf_assoc (b ⊓ bvMem x (checkZF X)), inf_comm (⨆ z ∈ A, _), ← inf_assoc, inf_iSup_eq]
    refine iSup_le fun z₁ ↦ ?_; rw [inf_iSup_eq]; refine iSup_le fun hz₁ ↦ ?_
    rcases eq_or_ne z₁ z₂ with rfl | hne
    · refine (le_inf (inf_le_right.trans inf_le_right) ?_).trans (bvEq_trans y₁ (checkZF (π z₁)) y₂)
      rw [bvEq_symm]; exact inf_le_left.trans (inf_le_right.trans inf_le_right)
    · refine le_trans (b := (b ⊓ bvMem (bvOPair x (checkZF z₁)) f ⊓
          bvMem (bvOPair x (checkZF z₂)) f) ⊓ bvMem x (checkZF X))
        (le_inf (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
          (inf_le_right.trans inf_le_left)) (inf_le_left.trans (inf_le_right.trans inf_le_left)))
          (inf_le_left.trans (inf_le_left.trans inf_le_right)))
        ((biSup_bvEq_inf_le fun x₀ hx₀ ↦ ?_).trans bot_le)
      have hc : ∀ z, bvEq x (checkZF x₀) ⊓ bvMem (bvOPair x (checkZF z)) f ≤
          bvMem (bvOPair (checkZF x₀) (checkZF z)) f := fun z ↦ by
        have h := bvMem_bvOPair_congr (f := f) (x₁ := x) (x₂ := checkZF x₀)
          (y₁ := checkZF z) (y₂ := checkZF z)
        rwa [bvEq_refl, inf_top_eq] at h
      exact (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        ((le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans (hc z₁)))
        ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (hc z₂))).trans
        (inf_bvMem_bvOPair_eq_bot_of_le_bvIsFunc hb hx₀ hz₁ hz₂ hne).le
  · intro x
    refine biSup_bvEq_inf_le fun x₀ hx₀ ↦ ?_
    refine (le_inf inf_le_right (inf_le_left.trans
      (le_biSup_bvMem_bvOPair_of_le_bvIsFunc hb hx₀))).trans ?_
    rw [inf_iSup_eq]; refine iSup_le fun z ↦ ?_; rw [inf_iSup_eq]
    refine iSup_le fun hz ↦ le_iSup_of_le (checkZF (π z)) (le_inf
      (le_top.trans (bvMem_checkZF_of_mem (hπ z hz)).ge)
      (le_iSup₂_of_le z hz (le_inf ?_ (le_top.trans (bvEq_refl _).ge))))
    have hc := bvMem_bvOPair_congr (f := f) (x₁ := checkZF x₀) (x₂ := x)
      (y₁ := checkZF z) (y₂ := checkZF z)
    rwa [bvEq_refl, inf_top_eq, bvEq_symm] at hc

/-- Every regular cardinal in $V^{(B)}$ is a cardinal in $V^{(B)}$. -/
theorem bvIsCardinal_of_bvIsRegular {lam : Cardinal.{u}} (hreg : bvIsRegular B lam) :
    bvIsCardinal B lam := by
  intro γ hγ f
  rw [← le_bot_iff, ← hreg.2 γ hγ f, bvIsSurj_def, bvIsCofinal_def, le_inf_iff]
  refine ⟨inf_le_left, le_iInf fun ξ ↦ le_himp_iff.mpr ?_⟩
  refine (le_inf inf_le_right (le_himp_iff.mp (inf_le_right.trans (iInf_le _ ξ)))).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun η ↦ le_iSup_of_le η (le_inf (inf_le_right.trans inf_le_left)
    (le_iSup_of_le ξ (le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_right) ?_))))
  rw [bvOrdLe_apply, bvEq_refl]; exact le_sup_right.trans' le_top

/-- $\aleph_0$ is regular in every Boolean-valued model $V^{(B)}$. -/
theorem bvIsRegular_aleph0 : bvIsRegular B ℵ₀ := by
  refine ⟨le_rfl, fun γ hγ f ↦ ?_⟩
  rw [Cardinal.ord_aleph0] at hγ
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hγ
  set b := bvIsCofinal f (checkZF (n : Ordinal.{u}).toZFSet)
    (checkZF (ℵ₀ : Cardinal.{u}).ord.toZFSet)
  have hfunc : b ≤ bvIsFunc f (checkZF (n : Ordinal.{u}).toZFSet)
      (checkZF (ℵ₀ : Cardinal.{u}).ord.toZFSet) := inf_le_left
  have hbound : ∀ m : ℕ, m ≤ n →
      b ≤ ⨆ M : ℕ, ⨅ k : ℕ, ⨅ (_ : k < m), ⨆ j : ℕ, ⨆ (_ : j ≤ M),
        bvMem (bvOPair (checkZF (k : Ordinal.{u}).toZFSet)
          (checkZF (j : Ordinal.{u}).toZFSet)) f := by
    intro m; induction m with
    | zero =>
      exact fun _ ↦ le_iSup_of_le 0 (le_iInf fun _ ↦ le_iInf fun h ↦ (Nat.not_lt_zero _ h).elim)
    | succ m ih =>
      intro hm
      have hmn : (m : Ordinal.{u}) < (n : Ordinal.{u}) := by
        exact_mod_cast Nat.lt_of_succ_le hm
      have htot' : b ≤ ⨆ j : ℕ, bvMem (bvOPair (checkZF (m : Ordinal.{u}).toZFSet)
          (checkZF (j : Ordinal.{u}).toZFSet)) f := by
        refine (le_biSup_bvMem_bvOPair_of_le_bvIsFunc hfunc
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr hmn)).trans (iSup₂_le fun y hy ↦ ?_)
        obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
        rw [Cardinal.ord_aleph0] at hα; obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp hα
        exact le_iSup_of_le j le_rfl
      refine (le_inf (ih (Nat.le_of_succ_le hm)) htot').trans ?_; rw [iSup_inf_eq]
      refine iSup_le fun M ↦ ?_; rw [inf_iSup_eq]
      refine iSup_le fun j₀ ↦ le_iSup_of_le (max M j₀) (le_iInf fun k ↦ le_iInf fun hk ↦ ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact (inf_le_left.trans (iInf_le_of_le k (iInf_le _ hlt))).trans
          (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (hj.trans (le_max_left M j₀)) le_rfl)
      · exact inf_le_right.trans (le_iSup₂_of_le j₀ (le_max_right M j₀) le_rfl)
  rw [← le_bot_iff]
  refine (le_inf le_rfl (hbound n le_rfl)).trans ?_; rw [inf_iSup_eq]
  refine iSup_le fun M ↦ ?_
  have hM1 : ((M + 1 : ℕ) : Ordinal.{u}) < (ℵ₀ : Cardinal.{u}).ord := by
    rw [Cardinal.ord_aleph0]; exact Ordinal.natCast_lt_omega0 (M + 1)
  have hcof : b ≤ ⨆ η : BVSet.{u, u} B, bvMem η (checkZF (n : Ordinal.{u}).toZFSet) ⊓
      ⨆ ζ : BVSet.{u, u} B, bvMem ζ (checkZF (ℵ₀ : Cardinal.{u}).ord.toZFSet) ⊓
        (bvMem (bvOPair η ζ) f ⊓
          bvOrdLe (checkZF ((M + 1 : ℕ) : Ordinal.{u}).toZFSet) ζ) := by
    refine (inf_le_right.trans
      (iInf_le _ (checkZF ((M + 1 : ℕ) : Ordinal.{u}).toZFSet))).trans ?_
    rw [bvMem_checkZF_of_mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr hM1), top_himp]
  refine (le_inf le_rfl (inf_le_left.trans hcof)).trans ?_; rw [inf_iSup_eq]
  refine iSup_le fun η ↦ ?_; rw [inf_comm (bvMem η _), ← inf_assoc]
  refine biSup_bvEq_inf_le fun x₀ hx₀ ↦ ?_
  obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx₀
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (Ordinal.natCast_lt_omega0 n))
  have hkn : k < n := by exact_mod_cast hα
  rw [inf_assoc, inf_comm _ (bvEq η _), inf_iSup_eq, inf_iSup_eq]
  refine iSup_le fun ζ ↦ ?_; rw [inf_comm (bvMem ζ _), ← inf_assoc, ← inf_assoc]
  refine biSup_bvEq_inf_le fun y₀ hy₀ ↦ ?_
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy₀
  rw [Cardinal.ord_aleph0] at hβ; obtain ⟨r, rfl⟩ := Ordinal.lt_omega0.mp hβ
  rcases (by omega : M + 1 ≤ r ∨ r ≤ M) with hge | hleM
  · refine (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
      ((le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) inf_le_right)
        (inf_le_left.trans (inf_le_right.trans inf_le_left))).trans
          (bvMem_bvOPair_congr (f := f))))
      ((inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans
        ((iInf_le _ k).trans (iInf_le _ hkn)))).trans ?_
    rw [inf_iSup_eq]; refine iSup_le fun j ↦ ?_; rw [inf_iSup_eq]; refine iSup_le fun hjM ↦ ?_
    have hne : (r : Ordinal.{u}).toZFSet ≠ (j : Ordinal.{u}).toZFSet := fun heq ↦ by
      have : r = j := by exact_mod_cast Ordinal.toZFSet_injective heq
      omega
    have hr_mem : (r : Ordinal.{u}).toZFSet ∈ (ℵ₀ : Cardinal.{u}).ord.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (by
        rw [Cardinal.ord_aleph0]; exact Ordinal.natCast_lt_omega0 r)
    have hj_mem : (j : Ordinal.{u}).toZFSet ∈ (ℵ₀ : Cardinal.{u}).ord.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (by
        rw [Cardinal.ord_aleph0]; exact Ordinal.natCast_lt_omega0 j)
    exact (inf_bvMem_bvOPair_eq_bot_of_le_bvIsFunc hfunc
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα) hr_mem hj_mem hne).le
  · have hnot : bvOrdLe (checkZF (B := B) ((M + 1 : ℕ) : Ordinal.{u}).toZFSet)
        (checkZF (r : Ordinal.{u}).toZFSet) = ⊥ := by
      rw [bvOrdLe_apply, bvMem_checkZF_of_not_mem, bvEq_checkZF_of_ne, bot_sup_eq]
      · intro heq
        have : M + 1 = r := by exact_mod_cast Ordinal.toZFSet_injective heq
        omega
      · rw [Ordinal.toZFSet_mem_toZFSet_iff]; intro hlt
        have : M + 1 < r := by exact_mod_cast hlt
        omega
    have hord : bvEq ζ (checkZF (r : Ordinal.{u}).toZFSet) ⊓
        bvOrdLe (checkZF (B := B) ((M + 1 : ℕ) : Ordinal.{u}).toZFSet) ζ ≤ ⊥ := by
      rw [← hnot, bvOrdLe_apply, bvOrdLe_apply, inf_sup_left]
      exact sup_le ((bvMem_congr_right _ _ _).trans le_sup_left)
        (((inf_le_inf_left _ le_rfl).trans (by rw [inf_comm]; exact bvEq_trans _ _ _)).trans
          le_sup_right)
    exact (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans hord

/-- Every finite cardinal remains a cardinal in every Boolean-valued model $V^{(B)}$. -/
theorem bvIsCardinal_of_lt_aleph0 {μ : Cardinal.{u}} (hμ : μ < ℵ₀) : bvIsCardinal B μ := by
  classical
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hμ
  let zfOfFinset : Finset ℕ → ZFSet.{u} := fun S ↦
    (ω : Ordinal.{u}).toZFSet.sep fun z ↦ ∃ k ∈ S, z = (k : Ordinal.{u}).toZFSet
  have mem_zfOfFinset : ∀ {S : Finset ℕ} {z : ZFSet.{u}},
      z ∈ zfOfFinset S ↔ ∃ k ∈ S, z = (k : Ordinal.{u}).toZFSet := fun {S z} ↦ by
    dsimp only [zfOfFinset]; rw [ZFSet.mem_sep]
    refine ⟨fun h ↦ h.2, fun ⟨k, hk, hz⟩ ↦ ⟨?_, k, hk, hz⟩⟩
    rw [hz]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k)
  have haux : ∀ m : ℕ, ∀ S : Finset ℕ, m < S.card → ∀ f : BVSet.{u, u} B,
      bvIsSurj f (checkZF (m : Ordinal.{u}).toZFSet) (checkZF (zfOfFinset S)) = ⊥ := by
    intro m; induction m with
    | zero =>
      intro S hS f; obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hS
      rw [← le_bot_iff, bvIsSurj_def]
      have hy₀_mem : (y₀ : Ordinal.{u}).toZFSet ∈ zfOfFinset S :=
        mem_zfOfFinset.mpr ⟨y₀, hy₀, rfl⟩
      refine ((inf_le_right.trans (iInf_le _ (checkZF (y₀ : Ordinal.{u}).toZFSet))).trans (by
        rw [bvMem_checkZF_of_mem hy₀_mem, top_himp])).trans (iSup_le fun x ↦ ?_)
      simp only [Nat.cast_zero, Ordinal.toZFSet_zero, bvMem_checkZF_eq_biSup]
      exact inf_le_left.trans (iSup₂_le fun a ha ↦ (ZFSet.notMem_empty a ha).elim)
    | succ m ih =>
      intro S hS f
      set Szf : ZFSet.{u} := zfOfFinset S
      set b := bvIsSurj f (checkZF ((m + 1 : ℕ) : Ordinal.{u}).toZFSet) (checkZF Szf)
      have hfunc : b ≤ bvIsFunc f (checkZF ((m + 1 : ℕ) : Ordinal.{u}).toZFSet) (checkZF Szf) :=
        inf_le_left
      have hm_mem : (m : Ordinal.{u}).toZFSet ∈ ((m + 1 : ℕ) : Ordinal.{u}).toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast Nat.lt_succ_self m)
      rw [← le_bot_iff]
      refine (le_inf le_rfl (le_biSup_bvMem_bvOPair_of_le_bvIsFunc hfunc hm_mem)).trans ?_
      rw [inf_iSup_eq]; refine iSup_le fun y ↦ ?_; rw [inf_iSup_eq]; refine iSup_le fun hy ↦ ?_
      obtain ⟨k₀, hk₀, rfl⟩ := mem_zfOfFinset.mp hy
      let S' : Finset ℕ := S.erase k₀
      have hS' : m < S'.card := by
        dsimp only [S']; rw [Finset.card_erase_of_mem hk₀]; omega
      set S'zf : ZFSet.{u} := zfOfFinset S'
      have hS'sub : ∀ z ∈ S'zf, z ∈ Szf := fun z hz ↦ by
        obtain ⟨k, hk, rfl⟩ := mem_zfOfFinset.mp hz
        exact mem_zfOfFinset.mpr ⟨k, Finset.mem_of_mem_erase hk, rfl⟩
      have hk₀_notMem : (k₀ : Ordinal.{u}).toZFSet ∉ S'zf := by
        intro hmem; obtain ⟨k, hk, heq⟩ := mem_zfOfFinset.mp hmem
        have : k₀ = k := by exact_mod_cast Ordinal.toZFSet_injective heq
        rw [← this] at hk; exact Finset.notMem_erase k₀ S hk
      obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hS')
      have hd₀_mem : (d₀ : Ordinal.{u}).toZFSet ∈ S'zf := mem_zfOfFinset.mpr ⟨d₀, hd₀, rfl⟩
      let π : ZFSet.{u} → ZFSet.{u} := fun z ↦ if z ∈ S'zf then z else (d₀ : Ordinal.{u}).toZFSet
      have hπ : ∀ z ∈ Szf, π z ∈ S'zf := fun z _ ↦ by
        dsimp only [π]; split_ifs with h; exacts [h, hd₀_mem]
      have hxm_sub : ∀ x : BVSet.{u, u} B, bvMem x (checkZF (m : Ordinal.{u}).toZFSet) ≤
          bvMem x (checkZF ((m + 1 : ℕ) : Ordinal.{u}).toZFSet) := fun x ↦ by
        rw [bvMem_checkZF_eq_biSup, bvMem_checkZF_eq_biSup]
        exact iSup₂_le fun a ha ↦ le_iSup₂_of_le a (by
          obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
            (hα.trans (by exact_mod_cast Nat.lt_succ_self m))) le_rfl
      let f_res := mkBVGraph (checkZF (m : Ordinal.{u}).toZFSet) (checkZF Szf)
        (fun x y ↦ bvMem (bvOPair x y) f)
      have hf_res : b ≤ bvIsFunc f_res (checkZF (m : Ordinal.{u}).toZFSet) (checkZF Szf) := by
        refine le_bvIsFunc_mkBVGraph (fun _ _ _ _ ↦ bvMem_bvOPair_congr)
          (fun x y₁ y₂ ↦ ?_) (fun x ↦ ?_)
        · have hu := le_himp_iff.mp (le_himp_iff.mp (le_himp_iff.mp (le_himp_iff.mp
            ((hfunc.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ x) |>.trans
              (by exact le_rfl)) |>.trans (iInf_le _ y₁)) |>.trans (iInf_le _ y₂)))
          refine (le_inf (le_inf (le_inf (le_inf
            (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
              (inf_le_left.trans inf_le_left))))
            ((inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
              (inf_le_left.trans inf_le_right)))).trans (hxm_sub x)))
            (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
            (inf_le_left.trans (inf_le_left.trans inf_le_right)))
            (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).trans hu
        · exact (inf_le_inf_left _ (hxm_sub x)).trans
            (le_himp_iff.mp ((hfunc.trans inf_le_right).trans (iInf_le _ x)))
      obtain ⟨hRπ, hfπ⟩ := bvFunc_postcomp_le hf_res π hπ
      let Rπ : BVSet.{u, u} B → BVSet.{u, u} B → B :=
        fun x y ↦ ⨆ z ∈ Szf, bvMem (bvOPair x (checkZF z)) f_res ⊓ bvEq y (checkZF (π z))
      let g := mkBVGraph (checkZF (m : Ordinal.{u}).toZFSet) (checkZF S'zf) Rπ
      rw [← ih S' hS' g]
      refine le_bvIsSurj_mkBVGraph hRπ (inf_le_left.trans hfπ) fun y ↦ ?_
      refine biSup_bvEq_inf_le fun y₀ hy₀ ↦ ?_
      have hne_yk : y₀ ≠ (k₀ : Ordinal.{u}).toZFSet := fun h ↦ hk₀_notMem (h ▸ hy₀)
      have hsurj : b ≤ ⨆ x : BVSet.{u, u} B,
          bvMem x (checkZF ((m + 1 : ℕ) : Ordinal.{u}).toZFSet) ⊓
            bvMem (bvOPair x (checkZF y₀)) f := by
        refine (inf_le_right.trans (iInf_le _ (checkZF y₀))).trans ?_
        rw [bvMem_checkZF_of_mem (hS'sub y₀ hy₀), top_himp]
      refine (le_inf le_rfl ((inf_le_left.trans inf_le_left).trans hsurj)).trans ?_
      rw [inf_iSup_eq]
      refine iSup_le fun x ↦ ?_; rw [inf_comm (bvMem x _), ← inf_assoc]
      refine biSup_bvEq_inf_le fun x₀ hx₀ ↦ ?_
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx₀
      obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (Ordinal.natCast_lt_omega0 (m + 1)))
      have hjm : j < m + 1 := by exact_mod_cast hα
      have hc : ∀ w : BVSet.{u, u} B, bvEq x w ⊓ bvMem (bvOPair x (checkZF y₀)) f ≤
          bvMem (bvOPair w (checkZF y₀)) f := fun w ↦ by
        have h := bvMem_bvOPair_congr (f := f) (x₁ := x) (x₂ := w)
          (y₁ := checkZF y₀) (y₂ := checkZF y₀)
        rwa [bvEq_refl, inf_top_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | rfl
      · have hj_mem : (j : Ordinal.{u}).toZFSet ∈ (m : Ordinal.{u}).toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast hlt)
        refine le_iSup_of_le (checkZF (j : Ordinal.{u}).toZFSet) (le_inf
          (le_top.trans (bvMem_checkZF_of_mem hj_mem).ge)
          (le_iSup₂_of_le y₀ (hS'sub y₀ hy₀) (le_inf ?_ ?_)))
        · rw [bvMem_bvOPair_mkBVGraph (fun _ _ _ _ ↦ bvMem_bvOPair_congr)]
          exact le_inf (le_inf (le_top.trans (bvMem_checkZF_of_mem hj_mem).ge)
            (le_top.trans (bvMem_checkZF_of_mem (hS'sub y₀ hy₀)).ge))
            ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (hc _))
        · dsimp only [π]; rw [ite_eq_left_iff.mpr fun h ↦ (h hy₀).elim]
          exact inf_le_left.trans (inf_le_left.trans inf_le_right)
      · exact (le_inf (le_inf
          (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
          (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
          ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (hc _))).trans
          ((inf_bvMem_bvOPair_eq_bot_of_le_bvIsFunc hfunc hm_mem hy (hS'sub y₀ hy₀)
            hne_yk.symm).le.trans bot_le)
  intro γ hγ f
  rw [Cardinal.ord_natCast] at hγ
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (hγ.trans (Ordinal.natCast_lt_omega0 n))
  have hS : zfOfFinset (Finset.range n) = (n : Ordinal.{u}).toZFSet := by
    ext z; rw [mem_zfOfFinset, Ordinal.mem_toZFSet_iff]
    refine ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, by exact_mod_cast Finset.mem_range.mp hk, h.symm⟩, ?_⟩
    rintro ⟨α, hα, rfl⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨k, Finset.mem_range.mpr (by exact_mod_cast hα), rfl⟩
  rw [Cardinal.ord_natCast, ← hS]
  exact haux m (Finset.range n) (by simpa using (show m < n by exact_mod_cast hγ)) f

/-- If every smaller cardinal `θ < μ` is bounded by some regular cardinal `lam ≤ μ` that remains
regular in $V^{(B)}$, then `μ` remains a cardinal in $V^{(B)}$. -/
theorem bvIsCardinal_of_forall_lt_regular {μ : Cardinal.{u}}
    (h : ∀ θ < μ, ∃ lam : Cardinal.{u}, θ < lam ∧ lam ≤ μ ∧ bvIsRegular B lam) :
    bvIsCardinal B μ := by
  classical
  intro γ hγ f
  obtain ⟨lam, hγlam, hlamμ, hreg⟩ := h γ.card (Cardinal.lt_ord.mp hγ)
  have hγ_lt : γ < lam.ord := Cardinal.lt_ord.mpr hγlam
  have hlam_le : lam.ord ≤ μ.ord := Cardinal.ord_le_ord.mpr hlamμ
  have hzero_lt : (0 : Ordinal.{u}) < lam.ord :=
    Cardinal.ord_pos.mpr (lt_of_lt_of_le Cardinal.aleph0_pos hreg.1)
  let π : ZFSet.{u} → ZFSet.{u} :=
    fun z ↦ if z ∈ lam.ord.toZFSet then z else (0 : Ordinal.{u}).toZFSet
  have hπ : ∀ z ∈ μ.ord.toZFSet, π z ∈ lam.ord.toZFSet := fun z _ ↦ by
    dsimp only [π]; split_ifs with hz; exacts [hz, Ordinal.toZFSet_mem_toZFSet_iff.mpr hzero_lt]
  set b := bvIsSurj f (checkZF γ.toZFSet) (checkZF μ.ord.toZFSet)
  obtain ⟨hR, hfπ⟩ := bvFunc_postcomp_le (b := b) (inf_le_left : b ≤ _) π hπ
  let R : BVSet.{u, u} B → BVSet.{u, u} B → B :=
    fun x y ↦ ⨆ z ∈ μ.ord.toZFSet, bvMem (bvOPair x (checkZF z)) f ⊓ bvEq y (checkZF (π z))
  let g := mkBVGraph (checkZF γ.toZFSet) (checkZF lam.ord.toZFSet) R
  rw [← le_bot_iff, ← hreg.2 γ hγ_lt g, bvIsCofinal_def, le_inf_iff]
  refine ⟨hfπ, le_iInf fun ξ ↦ le_himp_iff.mpr ?_⟩
  refine biSup_bvEq_inf_le fun ξ₀ hξ₀ ↦ ?_
  have hξ₀μ : ξ₀ ∈ μ.ord.toZFSet := by
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ₀
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_lt_of_le hα hlam_le)
  have hsurj := (inf_le_right.trans (iInf_le _ (checkZF ξ₀)) : b ≤ _).trans (by
    rw [bvMem_checkZF_of_mem hξ₀μ, top_himp])
  refine (le_inf inf_le_right (inf_le_left.trans hsurj)).trans ?_; rw [inf_iSup_eq]
  refine iSup_le fun η ↦ le_iSup_of_le η (le_inf (inf_le_right.trans inf_le_left)
    (le_iSup_of_le (checkZF ξ₀) (le_inf (le_top.trans (bvMem_checkZF_of_mem hξ₀).ge)
      (le_inf ?_ (inf_le_left.trans le_sup_right)))))
  rw [bvMem_bvOPair_mkBVGraph hR]
  refine le_inf (le_inf (inf_le_right.trans inf_le_left)
    (le_top.trans (bvMem_checkZF_of_mem hξ₀).ge))
    (le_iSup₂_of_le ξ₀ hξ₀μ (le_inf (inf_le_right.trans inf_le_right) ?_))
  dsimp only [π]; rw [ite_eq_left_iff.mpr fun h ↦ (h hξ₀).elim, bvEq_refl]; exact le_top

private lemma exists_strictMono_cofinal_map (α : Ordinal.{u}) :
    ∃ c : Ordinal.{u} → Ordinal.{u},
      (∀ ξ < α.cof.ord, c ξ < α) ∧
      (∀ ξ₁ < α.cof.ord, ∀ ξ₂ < α.cof.ord, ξ₁ < ξ₂ → c ξ₁ < c ξ₂) ∧
      (∀ η < α, ∃ ξ < α.cof.ord, η ≤ c ξ) := by
  classical
  obtain ⟨s, hs_cof, hs_type⟩ := Ordinal.exists_ord_cof_eq (α := α.ToType)
  rw [Ordinal.cof_toType] at hs_type
  have hlt_type : ∀ ξ < α.cof.ord, ξ ∈ Set.Iio (Ordinal.type ((· < ·) : s → s → Prop)) :=
    fun ξ hξ ↦ Set.mem_Iio.mpr (by simpa only [← hs_type] using hξ)
  let c : Ordinal.{u} → Ordinal.{u} := fun ξ ↦
    if h : ξ < α.cof.ord then
      Ordinal.typein ((· < ·) : α.ToType → α.ToType → Prop)
        ((Ordinal.enum ((· < ·) : s → s → Prop) ⟨ξ, hlt_type ξ h⟩).1)
    else 0
  refine ⟨c, fun ξ hξ ↦ ?_, fun ξ₁ hξ₁ ξ₂ hξ₂ h12 ↦ ?_, fun η hη ↦ ?_⟩
  · dsimp only [c]; rw [dite_eq_left hξ]
    exact Ordinal.typein_lt_self _
  · dsimp only [c]; rw [dite_eq_left hξ₁, dite_eq_left hξ₂]
    exact (Ordinal.typein ((· < ·) : α.ToType → α.ToType → Prop)).strictMono
      ((Ordinal.enum ((· < ·) : s → s → Prop)).map_rel_iff.mpr h12)
  · let a : α.ToType := Ordinal.enum ((· < ·) : α.ToType → α.ToType → Prop)
      ⟨η, Set.mem_Iio.mpr (by simpa only [Ordinal.type_toType] using hη)⟩
    obtain ⟨b, hb_mem, hab⟩ := hs_cof a
    let ξ : Ordinal.{u} := Ordinal.typein ((· < ·) : s → s → Prop) ⟨b, hb_mem⟩
    have hξ : ξ < α.cof.ord := by
      have hlt : ξ < Ordinal.type ((· < ·) : s → s → Prop) := Ordinal.typein_lt_type _ _
      simpa only [← hs_type] using hlt
    refine ⟨ξ, hξ, ?_⟩
    dsimp only [c]; rw [dite_eq_left hξ, Ordinal.enum_typein]
    have ha_eq : Ordinal.typein ((· < ·) : α.ToType → α.ToType → Prop) a = η :=
      Ordinal.typein_enum _ _
    rw [← ha_eq]; exact (Ordinal.typein ((· < ·) : α.ToType → α.ToType → Prop)).monotone hab

/-- Preservation of `α.cof` whenever `α.cof` remains regular (unconditional for non-limit `α`). -/
theorem bvCofEq_of_bvIsRegular_cof {α : Ordinal.{u}}
    (hreg : α.cof.IsRegular → bvIsRegular B α.cof) :
    bvCofEq B α α.cof := by
  classical
  rcases eq_or_ne α 0 with rfl | hα0
  · refine ⟨⟨empty, ?_⟩, fun γ hγ ↦ ?_⟩
    · rw [Ordinal.cof_zero, Cardinal.ord_zero, Ordinal.toZFSet_zero, eq_top_iff, bvIsCofinal_def,
        le_inf_iff]
      refine ⟨?_, le_iInf fun ξ ↦ le_himp_iff.mpr ?_⟩
      · rw [bvIsFunc_def, le_inf_iff, le_inf_iff]
        refine ⟨⟨le_iInf fun z ↦ le_himp_iff.mpr (by rw [bvMem_empty, inf_bot_eq]; exact bot_le),
          le_iInf fun x ↦ le_himp_iff.mpr ?_⟩, le_iInf fun x ↦ le_himp_iff.mpr ?_⟩
        · rw [top_inf_eq, bvMem_checkZF_eq_biSup]
          exact iSup₂_le fun a ha ↦ (ZFSet.notMem_empty a ha).elim
        · rw [top_inf_eq, bvMem_checkZF_eq_biSup]
          exact iSup₂_le fun a ha ↦ (ZFSet.notMem_empty a ha).elim
      · rw [top_inf_eq, bvMem_checkZF_eq_biSup]
        exact iSup₂_le fun a ha ↦ (ZFSet.notMem_empty a ha).elim
    · rw [Ordinal.cof_zero, Cardinal.ord_zero] at hγ
      exact (not_lt_zero hγ).elim
  · obtain ⟨c, hc_lt, hc_mono, hc_cof⟩ := exists_strictMono_cofinal_map α
    refine ⟨bvIsCofinal_checkZF_of_cofinal hc_lt hc_cof, fun γ hγ f ↦ ?_⟩
    by_cases hlim : Order.IsSuccLimit α
    · have hbv_reg : bvIsRegular B α.cof := hreg (Cardinal.isRegular_cof hlim)
      let π_ord : Ordinal.{u} → Ordinal.{u} := fun η ↦
        if h : η < α then wellFounded_lt.min {δ : Ordinal.{u} | δ < α.cof.ord ∧ η ≤ c δ}
          (let ⟨δ, h1, h2⟩ := hc_cof η h; ⟨δ, h1, h2⟩)
        else 0
      have hπ_spec : ∀ η < α, π_ord η < α.cof.ord ∧ η ≤ c (π_ord η) := fun η hη ↦ by
        dsimp only [π_ord]; rw [dite_eq_left hη]
        exact wellFounded_lt.min_mem {δ : Ordinal.{u} | δ < α.cof.ord ∧ η ≤ c δ}
          (let ⟨δ, h1, h2⟩ := hc_cof η hη; ⟨δ, h1, h2⟩)
      have hπ_cof : ∀ δ₀ < α.cof.ord, ∀ ζ < α, c δ₀ ≤ ζ → δ₀ ≤ π_ord ζ :=
        fun δ₀ hδ₀ ζ hζ hle ↦ by
          by_contra hlt; push Not at hlt
          exact not_le_of_gt (lt_of_lt_of_le (hc_mono _ (hπ_spec ζ hζ).1 δ₀ hδ₀ hlt) hle)
            (hπ_spec ζ hζ).2
      let π : ZFSet.{u} → ZFSet.{u} := fun z ↦
        if hz : ∃ η : Ordinal.{u}, η < α ∧ z = η.toZFSet then (π_ord hz.choose).toZFSet
        else (0 : Ordinal.{u}).toZFSet
      have hπ_eq : ∀ η < α, π η.toZFSet = (π_ord η).toZFSet := fun η hη ↦ by
        dsimp only [π]
        split_ifs with hz
        · rw [Ordinal.toZFSet_injective hz.choose_spec.2.symm]
        · exact (hz ⟨η, hη, rfl⟩).elim
      have hπ_mem : ∀ z ∈ α.toZFSet, π z ∈ α.cof.ord.toZFSet := fun z hz ↦ by
        obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        rw [hπ_eq η hη]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hπ_spec η hη).1
      set b := bvIsCofinal f (checkZF γ.toZFSet) (checkZF α.toZFSet)
      obtain ⟨hR, hfπ⟩ := bvFunc_postcomp_le (b := b) (inf_le_left : b ≤ _) π hπ_mem
      let R : BVSet.{u, u} B → BVSet.{u, u} B → B :=
        fun x y ↦ ⨆ z ∈ α.toZFSet, bvMem (bvOPair x (checkZF z)) f ⊓ bvEq y (checkZF (π z))
      let g := mkBVGraph (checkZF γ.toZFSet) (checkZF α.cof.ord.toZFSet) R
      rw [← le_bot_iff, ← hbv_reg.2 γ hγ g, bvIsCofinal_def, le_inf_iff]
      refine ⟨hfπ, le_iInf fun ξ ↦ le_himp_iff.mpr ?_⟩
      refine biSup_bvEq_inf_le fun ξ₀ hξ₀ ↦ ?_
      obtain ⟨δ₀, hδ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ₀
      have hcof_f := (inf_le_right.trans (iInf_le _ (checkZF (c δ₀).toZFSet)) : b ≤ _).trans (by
        rw [bvMem_checkZF_of_mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hc_lt δ₀ hδ₀)), top_himp])
      refine (le_inf inf_le_right (inf_le_left.trans hcof_f)).trans ?_; rw [inf_iSup_eq]
      refine iSup_le fun η ↦ ?_
      rw [inf_comm (bvMem η _), ← inf_assoc, inf_comm (bvEq ξ _), inf_assoc, iSup_inf_eq]
      refine iSup_le fun ζ ↦ ?_
      have hreassoc : bvMem ζ (checkZF α.toZFSet) ⊓
          (bvMem (bvOPair η ζ) f ⊓ bvOrdLe (checkZF (c δ₀).toZFSet) ζ) ⊓
          (bvEq ξ (checkZF δ₀.toZFSet) ⊓ bvMem η (checkZF γ.toZFSet)) =
          (bvMem (bvOPair η ζ) f ⊓ bvOrdLe (checkZF (c δ₀).toZFSet) ζ ⊓
            (bvEq ξ (checkZF δ₀.toZFSet) ⊓ bvMem η (checkZF γ.toZFSet))) ⊓
            bvMem ζ (checkZF α.toZFSet) := by ac_rfl
      rw [hreassoc]
      refine biSup_bvEq_inf_le fun z₀ hz₀ ↦ ?_
      obtain ⟨ζ₀, hζ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz₀
      by_cases hcle : c δ₀ ≤ ζ₀
      · have hπζ : (π_ord ζ₀).toZFSet ∈ α.cof.ord.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (hπ_spec ζ₀ hζ₀).1
        refine le_iSup_of_le η (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
          (le_iSup_of_le (checkZF (π_ord ζ₀).toZFSet) (le_inf
            (le_top.trans (bvMem_checkZF_of_mem hπζ).ge) (le_inf ?_ ?_))))
        · rw [bvMem_bvOPair_mkBVGraph hR]
          refine le_inf (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
            (le_top.trans (bvMem_checkZF_of_mem hπζ).ge))
            (le_iSup₂_of_le ζ₀.toZFSet hz₀ (le_inf ?_
              (by rw [hπ_eq ζ₀ hζ₀, bvEq_refl]; exact le_top)))
          have hc := bvMem_bvOPair_congr (f := f) (x₁ := η) (x₂ := η)
            (y₁ := ζ) (y₂ := checkZF ζ₀.toZFSet)
          rw [bvEq_refl, top_inf_eq] at hc
          exact (le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans inf_le_left))).trans hc
        · rcases lt_or_eq_of_le (hπ_cof δ₀ hδ₀ ζ₀ hζ₀ hcle) with hlt | rfl
          · have hm := bvMem_congr_left (checkZF (B := B) δ₀.toZFSet) ξ
              (checkZF (π_ord ζ₀).toZFSet)
            rw [bvEq_symm, bvMem_checkZF_of_mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt),
              inf_top_eq] at hm
            exact (inf_le_left.trans (inf_le_right.trans inf_le_left)).trans (hm.trans le_sup_left)
          · exact (inf_le_left.trans (inf_le_right.trans inf_le_left)).trans le_sup_right
      · have hnot : bvOrdLe (checkZF (B := B) (c δ₀).toZFSet) (checkZF ζ₀.toZFSet) = ⊥ := by
          rw [bvOrdLe_apply, bvMem_checkZF_of_not_mem, bvEq_checkZF_of_ne, bot_sup_eq]
          · intro heq; exact hcle (Ordinal.toZFSet_injective heq).le
          · rw [Ordinal.toZFSet_mem_toZFSet_iff]; intro hlt; exact hcle hlt.le
        have hord : bvEq ζ (checkZF ζ₀.toZFSet) ⊓
            bvOrdLe (checkZF (B := B) (c δ₀).toZFSet) ζ ≤ ⊥ := by
          rw [← hnot, bvOrdLe_apply, bvOrdLe_apply, inf_sup_left]
          exact sup_le ((bvMem_congr_right _ _ _).trans le_sup_left)
            (((inf_le_inf_left _ le_rfl).trans (by rw [inf_comm]; exact bvEq_trans _ _ _)).trans
              le_sup_right)
        exact ((le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans
          hord).trans bot_le
    · have hcof1 : α.cof = 1 := le_antisymm (not_lt.mp (Ordinal.one_lt_cof_iff.not.mpr hlim))
        (Cardinal.one_le_iff_pos.mpr (Ordinal.cof_pos.mpr (pos_iff_ne_zero.mpr hα0)))
      obtain ⟨β, rfl⟩ := Ordinal.cof_eq_one_iff.mp hcof1
      rw [Order.succ_eq_add_one, Ordinal.cof_add_one, Cardinal.ord_one] at hγ
      have hγ0 : γ = 0 := Order.lt_one_iff.mp hγ
      subst hγ0
      rw [← le_bot_iff, bvIsCofinal_def]
      refine ((inf_le_right.trans (iInf_le _ (checkZF β.toZFSet))).trans (by
        rw [bvMem_checkZF_of_mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ β)),
          top_himp])).trans (iSup_le fun η ↦ ?_)
      rw [Ordinal.toZFSet_zero, bvMem_checkZF_eq_biSup]
      exact inf_le_left.trans (iSup₂_le fun a ha ↦ (ZFSet.notMem_empty a ha).elim)

end CardinalAndContinuumBridges

end BVSet

end Forcing
