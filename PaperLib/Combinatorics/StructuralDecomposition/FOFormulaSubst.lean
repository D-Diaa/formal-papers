module

public import PaperLib.Combinatorics.StructuralDecomposition.FirstOrderTransduction

/-!
# Formula Color Lifting and Singleton-Color Variable Substitution

This module provides first-order formula lifting across `graphWithColors` signatures and
singleton-color substitution (`substOneLeft`, `substLeftMany`, `substSubsetLeft`) replacing a
chosen subset of free variables by fresh singleton unary color predicates, proved under standard
Lean axioms for arbitrary clone-equivalence graph structures `coloredEqvGraphStructure` and
specialized to `coloredGraphStructure`.

## Main definitions

* `PaperLib.SimpleGraph.liftColorsHom`, `PaperLib.SimpleGraph.appendColor`: embedding
  `graphWithColors t` into `graphWithColors (t + 1)` with an appended unary color predicate.
* `PaperLib.SimpleGraph.finSubsetEquiv`, `PaperLib.SimpleGraph.substOneLeft`,
  `PaperLib.SimpleGraph.substLeftMany`, `PaperLib.SimpleGraph.substSubsetLeft`: syntactic
  substitution of free left variables by singleton unary color predicates.

## Main results

* `PaperLib.SimpleGraph.liftColorsHom_isExpansionOn_eqv`,
  `PaperLib.SimpleGraph.liftColorsHom_isExpansionOn`: expansion invariance of `liftColorsHom` on
  `coloredEqvGraphStructure` and `coloredGraphStructure`.
* `PaperLib.SimpleGraph.finSubsetEquiv_castAdd_mem`,
  `PaperLib.SimpleGraph.finSubsetEquiv_castAdd_equivFin`: initial-block membership and inverse
  evaluation for `finSubsetEquiv`.
* `PaperLib.SimpleGraph.realize_substOneLeft_eqv`,
  `PaperLib.SimpleGraph.exists_appendColors_substLeftMany_eqv`,
  `PaperLib.SimpleGraph.exists_appendColors_substSubsetLeft_eqv`: semantic correctness of singleton
  color substitution on `coloredEqvGraphStructure` for an arbitrary binary clone-equivalence
  relation `eqv`.
* `PaperLib.SimpleGraph.realize_substOneLeft`,
  `PaperLib.SimpleGraph.exists_appendColors_substLeftMany`,
  `PaperLib.SimpleGraph.exists_appendColors_substSubsetLeft`: semantic correctness of singleton
  color substitution on `coloredGraphStructure`.

## References

* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
  *J. ACM* **69**:1 (2022), Article 3, Section 8, `doi:10.1145/3486655`.
-/

public section

namespace PaperLib.SimpleGraph

open FirstOrder Language

/-! ### Formula Lifting and Singleton-Color Variable Substitution -/

section FormulaHelpers

/-- Language homomorphism embedding `graphWithColors t` into `graphWithColors (t + 1)` by shifting
all `t` existing color symbols via `Fin.castSucc` while preserving adjacency and `sameOrigin`. -/
def liftColorsHom (t : ℕ) : graphWithColors t →ᴸ graphWithColors (t + 1) where
  onFunction := fun {_} f ↦ Empty.elim f
  onRelation := fun
    | _, .color i => .color i.castSucc
    | _, .adj => .adj
    | _, .sameOrigin => .sameOrigin

/-- Appending one unary color set `S` at index `Fin.last t` of a `t`-coloring `col`. -/
def appendColor {V : Type*} {t : ℕ} (col : Fin t → Set V) (S : Set V) :
    Fin (t + 1) → Set V :=
  Fin.snoc col S

@[simp]
theorem appendColor_castSucc {V : Type*} {t : ℕ} (col : Fin t → Set V) (S : Set V) (i : Fin t) :
    appendColor col S i.castSucc = col i := by
  simp [appendColor]

@[simp]
theorem appendColor_last {V : Type*} {t : ℕ} (col : Fin t → Set V) (S : Set V) :
    appendColor col S (Fin.last t) = S := by
  simp [appendColor]

/-- `liftColorsHom t` is an expansion from `coloredEqvGraphStructure G eqv col` to
`coloredEqvGraphStructure G eqv (appendColor col S)` for any binary clone-equivalence relation
`eqv`. -/
theorem liftColorsHom_isExpansionOn_eqv {V : Type*} {t : ℕ} (G : SimpleGraph V)
    (eqv : V → V → Prop) (col : Fin t → Set V) (S : Set V) :
    @LHom.IsExpansionOn _ _ (liftColorsHom t) V
      (coloredEqvGraphStructure G eqv col)
      (coloredEqvGraphStructure G eqv (appendColor col S)) := by
  let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
  let _ : (graphWithColors (t + 1)).Structure V :=
    coloredEqvGraphStructure G eqv (appendColor col S)
  refine ⟨fun {_} f _ ↦ Empty.elim f, fun {_} r xs ↦ ?_⟩
  cases r with
  | color i =>
    exact propext (by
      change xs 0 ∈ appendColor col S i.castSucc ↔ xs 0 ∈ col i
      rw [appendColor_castSucc])
  | adj => rfl
  | sameOrigin => rfl

/-- `liftColorsHom t` is an expansion from `coloredGraphStructure G col` to
`coloredGraphStructure G (appendColor col S)`. -/
theorem liftColorsHom_isExpansionOn {V : Type*} {t : ℕ} (G : SimpleGraph V)
    (col : Fin t → Set V) (S : Set V) :
    @LHom.IsExpansionOn _ _ (liftColorsHom t) V
      (coloredGraphStructure G col) (coloredGraphStructure G (appendColor col S)) :=
  liftColorsHom_isExpansionOn_eqv G (· = ·) col S

/-- Substitute a single free variable `r₀ : Fin (k + 1)` on the left side of a formula `ψ` with
a fresh singleton color at index `Fin.last t`. -/
def substOneLeft {t k ℓ : ℕ}
    (ψ : (graphWithColors t).Formula (Fin (k + 1) ⊕ Fin ℓ ⊕ Fin 1)) (r₀ : Fin (k + 1)) :
    (graphWithColors (t + 1)).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1) :=
  let g : Fin (k + 1) ⊕ Fin ℓ ⊕ Fin 1 → (Fin k ⊕ Fin ℓ ⊕ Fin 1) ⊕ Fin 1 := fun x ↦
    match x with
    | Sum.inl r =>
      if h : r = r₀ then Sum.inr 0
      else
        have hne : r.1 ≠ r₀.1 := fun heq ↦ h (Fin.ext heq)
        Sum.inl (Sum.inl (if hlt : r.1 < r₀.1 then ⟨r.1, by omega⟩ else ⟨r.1 - 1, by omega⟩))
    | Sum.inr y => Sum.inl (Sum.inr y)
  let ψ' : (graphWithColors (t + 1)).BoundedFormula (Fin k ⊕ Fin ℓ ⊕ Fin 1) 1 :=
    BoundedFormula.relabel g ((liftColorsHom t).onFormula ψ)
  let atom : (graphWithColors (t + 1)).BoundedFormula (Fin k ⊕ Fin ℓ ⊕ Fin 1) 1 :=
    BoundedFormula.rel (GraphWithColorsRel.color (Fin.last t) :
      (graphWithColors (t + 1)).Relations 1) ![Term.var (Sum.inr 0)]
  (atom ⊓ ψ').ex

/-- Semantic correctness of `substOneLeft` over `coloredEqvGraphStructure G eqv col` for any
binary clone-equivalence relation `eqv`. -/
theorem realize_substOneLeft_eqv {V : Type*} {t k ℓ : ℕ} (G : SimpleGraph V)
    (eqv : V → V → Prop) (col : Fin t → Set V) (x₀ : V)
    (ψ : (graphWithColors t).Formula (Fin (k + 1) ⊕ Fin ℓ ⊕ Fin 1)) (r₀ : Fin (k + 1))
    (a' : Fin k → V) (b : Fin ℓ → V) (z : Fin 1 → V) :
    @Formula.Realize _ V (coloredEqvGraphStructure G eqv (appendColor col {x₀})) _
      (substOneLeft ψ r₀) (Sum.elim a' (Sum.elim b z)) ↔
    @Formula.Realize _ V (coloredEqvGraphStructure G eqv col) _
      ψ (Sum.elim (Fin.insertNth r₀ x₀ a') (Sum.elim b z)) := by
  let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
  let _ : (graphWithColors (t + 1)).Structure V :=
    coloredEqvGraphStructure G eqv (appendColor col {x₀})
  have _ := liftColorsHom_isExpansionOn_eqv G eqv col {x₀}
  simp only [substOneLeft, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf]
  have hatom : ∀ w : V,
      @BoundedFormula.Realize (graphWithColors (t + 1)) V _ _ 1
        (BoundedFormula.rel (GraphWithColorsRel.color (Fin.last t) :
          (graphWithColors (t + 1)).Relations 1) ![Term.var (Sum.inr 0)])
        (Sum.elim a' (Sum.elim b z)) (Fin.snoc ![] w) ↔ w = x₀ := by
    intro w
    change (@Term.realize (graphWithColors (t + 1)) V _ _
      (Sum.elim (Sum.elim a' (Sum.elim b z)) (Fin.snoc ![] w))
      (Term.var (Sum.inr 0))) ∈ appendColor col {x₀} (Fin.last t) ↔ w = x₀
    simp [appendColor]
  have hxs : (Fin.snoc (default : Fin 0 → V) x₀ ∘ Fin.natAdd 1 : Fin 0 → V) = default :=
    Subsingleton.elim _ _
  have hval_eq :
      (Sum.elim (Sum.elim a' (Sum.elim b z)) (Fin.snoc default x₀ ∘ Fin.castAdd 0) ∘
        fun x : Fin (k + 1) ⊕ Fin ℓ ⊕ Fin 1 ↦
          match x with
          | Sum.inl r =>
            if h : r = r₀ then Sum.inr (0 : Fin 1)
            else
              have hne : r.1 ≠ r₀.1 := fun heq ↦ h (Fin.ext heq)
              Sum.inl (Sum.inl (if hlt : r.1 < r₀.1 then ⟨r.1, by omega⟩
                else ⟨r.1 - 1, by omega⟩))
          | Sum.inr y => Sum.inl (Sum.inr y)) =
      Sum.elim (Fin.insertNth r₀ x₀ a') (Sum.elim b z) := by
    funext x
    rcases x with r | (s | u)
    · dsimp only [Function.comp_apply, Sum.elim_inl]
      by_cases hr : r = r₀
      · subst hr
        simp only [Nat.reduceAdd, Fin.castAdd_zero, Fin.cast_refl, CompTriple.comp_eq, ↓reduceDIte,
          Fin.isValue, Sum.elim_inr, Fin.insertNth_apply_same]
        exact @Fin.snoc_last 0 (fun _ ↦ V) x₀ default
      · simp only [hr, ↓reduceDIte, Sum.elim_inl]
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
        rw [Fin.insertNth_apply_succAbove]
        congr 1
        apply Fin.ext
        split_ifs with hval
        · have hlt : j.castSucc < r₀ := by
            by_contra hge
            have hsucc := Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hge)
            rw [hsucc] at hval; have : r₀.1 ≤ j.1 := not_lt.mp hge; simp at hval; omega
          simp [Fin.succAbove_of_castSucc_lt _ _ hlt]
        · have hge : r₀ ≤ j.castSucc := by
            by_contra hlt
            have hsucc := Fin.succAbove_of_castSucc_lt _ _ (not_le.mp hlt)
            rw [hsucc] at hval; exact hval (not_le.mp hlt)
          simp [Fin.succAbove_of_le_castSucc _ _ hge]
    · rfl
    · rfl
  constructor
  · rintro ⟨w, hw, hψ⟩
    obtain rfl : w = x₀ := (hatom w).mp hw
    rw [BoundedFormula.realize_relabel, hval_eq, hxs] at hψ
    exact (LHom.realize_onBoundedFormula (liftColorsHom t) ψ).mp hψ
  · intro hψ
    refine ⟨x₀, (hatom x₀).mpr rfl, ?_⟩
    rw [BoundedFormula.realize_relabel, hval_eq, hxs]
    exact (LHom.realize_onBoundedFormula (liftColorsHom t) ψ).mpr hψ

/-- Specialization of `realize_substOneLeft_eqv` to `coloredGraphStructure`. -/
theorem realize_substOneLeft {V : Type*} {t k ℓ : ℕ} (G : SimpleGraph V)
    (col : Fin t → Set V) (x₀ : V)
    (ψ : (graphWithColors t).Formula (Fin (k + 1) ⊕ Fin ℓ ⊕ Fin 1)) (r₀ : Fin (k + 1))
    (a' : Fin k → V) (b : Fin ℓ → V) (z : Fin 1 → V) :
    @Formula.Realize _ V (coloredGraphStructure G (appendColor col {x₀})) _
      (substOneLeft ψ r₀) (Sum.elim a' (Sum.elim b z)) ↔
    @Formula.Realize _ V (coloredGraphStructure G col) _
      ψ (Sum.elim (Fin.insertNth r₀ x₀ a') (Sum.elim b z)) :=
  realize_substOneLeft_eqv G (· = ·) col x₀ ψ r₀ a' b z

private def castColorsHom {a b : ℕ} (h : a = b) :
    graphWithColors a →ᴸ graphWithColors b where
  onFunction := fun {_} f ↦ Empty.elim f
  onRelation := fun
    | _, .color i => .color (i.cast h)
    | _, .adj => .adj
    | _, .sameOrigin => .sameOrigin

/-- Iteratively substitute `m` left variables with fresh singleton unary colors, reducing left
arity from `m + k'` to `k'`. -/
def substLeftMany :
    ∀ {t m k' ℓ : ℕ},
      (graphWithColors t).Formula (Fin (m + k') ⊕ Fin ℓ ⊕ Fin 1) →
      (graphWithColors (t + m)).Formula (Fin k' ⊕ Fin ℓ ⊕ Fin 1)
  | _, 0, _, _, ψ =>
    ψ.relabel (Sum.map (Fin.cast (Nat.zero_add _)) id)
  | t, m + 1, k', ℓ, ψ =>
    let ψ' : (graphWithColors t).Formula (Fin ((m + k') + 1) ⊕ Fin ℓ ⊕ Fin 1) :=
      ψ.relabel (Sum.map (Fin.cast (by omega)) id)
    let ψ₁ : (graphWithColors (t + 1)).Formula (Fin (m + k') ⊕ Fin ℓ ⊕ Fin 1) :=
      substOneLeft ψ' 0
    (castColorsHom (by omega : (t + 1) + m = t + (m + 1))).onFormula (substLeftMany ψ₁)

/-- Semantic correctness of `substLeftMany` over `coloredEqvGraphStructure G eqv col` for any
binary clone-equivalence relation `eqv`. -/
theorem exists_appendColors_substLeftMany_eqv {V : Type*} :
    ∀ {t m k' ℓ : ℕ} (G : SimpleGraph V) (eqv : V → V → Prop) (col : Fin t → Set V)
      (ψ : (graphWithColors t).Formula (Fin (m + k') ⊕ Fin ℓ ⊕ Fin 1))
      (c : Fin m → V),
      ∃ col' : Fin (t + m) → Set V,
        ∀ (a' : Fin k' → V) (b : Fin ℓ → V) (z : Fin 1 → V),
          @Formula.Realize _ V (coloredEqvGraphStructure G eqv col') _
            (substLeftMany ψ) (Sum.elim a' (Sum.elim b z)) ↔
          @Formula.Realize _ V (coloredEqvGraphStructure G eqv col) _
            ψ (Sum.elim (Fin.append c a') (Sum.elim b z)) := by
  intro t m
  induction m generalizing t with
  | zero =>
    intro k' ℓ G eqv col ψ c
    refine ⟨col, fun a' b z ↦ ?_⟩
    let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
    simp only [substLeftMany, Formula.realize_relabel]
    refine iff_of_eq (congrArg (fun f ↦
      @Formula.Realize (graphWithColors t) V (coloredEqvGraphStructure G eqv col) _ ψ f) ?_)
    funext x
    rcases x with r | (s | u)
    · dsimp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl]
      have h : Fin.append c a' r = a' (Fin.cast (Nat.zero_add k') r) := by
        simp [Fin.append, Fin.addCases]
      exact h.symm
    · rfl
    · rfl
  | succ m ih =>
    intro k' ℓ G eqv col ψ c
    let ψ' : (graphWithColors t).Formula (Fin ((m + k') + 1) ⊕ Fin ℓ ⊕ Fin 1) :=
      ψ.relabel (Sum.map (Fin.cast (by omega)) id)
    let ψ₁ : (graphWithColors (t + 1)).Formula (Fin (m + k') ⊕ Fin ℓ ⊕ Fin 1) :=
      substOneLeft ψ' 0
    let c₀ : V := c 0
    let c_tail : Fin m → V := fun i ↦ c i.succ
    obtain ⟨col₁, hcol₁⟩ := ih G eqv (appendColor col {c₀}) ψ₁ c_tail
    let col' : Fin (t + (m + 1)) → Set V := fun i ↦ col₁ (i.cast (by omega))
    refine ⟨col', fun a' b z ↦ ?_⟩
    have htm : (t + 1) + m = t + (m + 1) := by omega
    have hexp : @LHom.IsExpansionOn _ _ (castColorsHom htm) V
        (coloredEqvGraphStructure G eqv col₁) (coloredEqvGraphStructure G eqv col') := by
      let _ : (graphWithColors ((t + 1) + m)).Structure V :=
        coloredEqvGraphStructure G eqv col₁
      let _ : (graphWithColors (t + (m + 1))).Structure V :=
        coloredEqvGraphStructure G eqv col'
      refine ⟨fun {_} f _ ↦ Empty.elim f, fun {_} r xs ↦ ?_⟩
      cases r with
      | color i =>
        exact propext (by
          change xs 0 ∈ col' (i.cast htm) ↔ xs 0 ∈ col₁ i
          simp [col'])
      | adj => rfl
      | sameOrigin => rfl
    have hstep1 :
        @Formula.Realize _ V (coloredEqvGraphStructure G eqv col') _
          (substLeftMany ψ) (Sum.elim a' (Sum.elim b z)) ↔
        @Formula.Realize _ V (coloredEqvGraphStructure G eqv col₁) _
          (substLeftMany ψ₁) (Sum.elim a' (Sum.elim b z)) := by
      let _ : (graphWithColors ((t + 1) + m)).Structure V :=
        coloredEqvGraphStructure G eqv col₁
      let _ : (graphWithColors (t + (m + 1))).Structure V :=
        coloredEqvGraphStructure G eqv col'
      have _ := hexp
      dsimp only [substLeftMany]
      exact LHom.realize_onBoundedFormula (castColorsHom htm) (substLeftMany ψ₁)
    rw [hstep1, hcol₁ a' b z, realize_substOneLeft_eqv]
    let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
    simp only [ψ', Formula.realize_relabel]
    refine iff_of_eq (congrArg (fun f ↦
      @Formula.Realize (graphWithColors t) V (coloredEqvGraphStructure G eqv col) _ ψ f) ?_)
    funext x
    rcases x with r | (s | u)
    · dsimp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl]
      by_cases hr0 : r.1 = 0
      · have hcast0 : (Fin.cast (by omega) r : Fin ((m + k') + 1)) = 0 := Fin.ext hr0
        have hr_eq : r = 0 := Fin.ext hr0
        rw [hcast0, Fin.insertNth_zero, Fin.cons_zero, hr_eq]
        simp only [Fin.append, Fin.addCases, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, c₀]
        exact congrArg c (Fin.ext rfl)
      · let r' : Fin (m + k') := ⟨r.1 - 1, by omega⟩
        have hcast_s : (Fin.cast (by omega) r : Fin ((m + k') + 1)) = r'.succ := by
          ext; simp [r']; omega
        rw [hcast_s, Fin.insertNth_zero, Fin.cons_succ]
        by_cases hrm : r.1 < m + 1
        · have hrm' : r'.1 < m := by simp [r']; omega
          rw [show r = Fin.castAdd k' ⟨r.1, hrm⟩ from Fin.ext rfl,
            show r' = Fin.castAdd k' ⟨r'.1, hrm'⟩ from Fin.ext rfl,
            Fin.append_left, Fin.append_left]
          exact congrArg c (Fin.ext (by simp [r']; omega))
        · let j : Fin k' := ⟨r.1 - (m + 1), by omega⟩
          rw [show r = Fin.natAdd (m + 1) j from Fin.ext (by simp [j]; omega),
            show r' = Fin.natAdd m j from Fin.ext (by simp [r', j]; omega),
            Fin.append_right, Fin.append_right]
          exact cast_eq _ _
    · rfl
    · rfl

/-- Specialization of `exists_appendColors_substLeftMany_eqv` to `coloredGraphStructure`. -/
theorem exists_appendColors_substLeftMany {V : Type*} :
    ∀ {t m k' ℓ : ℕ} (G : SimpleGraph V) (col : Fin t → Set V)
      (ψ : (graphWithColors t).Formula (Fin (m + k') ⊕ Fin ℓ ⊕ Fin 1))
      (c : Fin m → V),
      ∃ col' : Fin (t + m) → Set V,
        ∀ (a' : Fin k' → V) (b : Fin ℓ → V) (z : Fin 1 → V),
          @Formula.Realize _ V (coloredGraphStructure G col') _
            (substLeftMany ψ) (Sum.elim a' (Sum.elim b z)) ↔
          @Formula.Realize _ V (coloredGraphStructure G col) _
            ψ (Sum.elim (Fin.append c a') (Sum.elim b z)) :=
  fun G col ψ c ↦ exists_appendColors_substLeftMany_eqv G (· = ·) col ψ c

/-- Canonical equivalence splitting `Fin k` into a subset `S : Finset (Fin k)` (first `S.card`
indices) and its complement `Sᶜ` (remaining `k - S.card` indices). -/
noncomputable def finSubsetEquiv {k : ℕ} (S : Finset (Fin k)) :
    Fin (S.card + (k - S.card)) ≃ Fin k := by
  classical
  have hcompl : Sᶜ.card = k - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  let e1 : Fin S.card ≃ S := S.equivFin.symm
  let e2 : Fin (k - S.card) ≃ (Sᶜ : Finset (Fin k)) := (Sᶜ.equivFinOfCardEq hcompl).symm
  let eSum : Fin S.card ⊕ Fin (k - S.card) ≃ Fin k :=
    { toFun := Sum.elim (fun i ↦ (e1 i).1) (fun j ↦ (e2 j).1)
      invFun := fun r ↦
        if h : r ∈ S then Sum.inl (e1.symm ⟨r, h⟩)
        else Sum.inr (e2.symm ⟨r, Finset.mem_compl.mpr h⟩)
      left_inv := by
        rintro (i | j)
        · simp only [Sum.elim_inl, (e1 i).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hj : (e2 j).1 ∉ S := Finset.mem_compl.mp (e2 j).2
          simp only [Sum.elim_inr, hj, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := by
        intro r
        by_cases h : r ∈ S
        · simp [h]
        · simp [h] }
  exact finSumFinEquiv.symm.trans eSum

/-- For any `i : Fin S.card`, `finSubsetEquiv S` maps the initial-block index
`Fin.castAdd (k - S.card) i` into `S`. -/
theorem finSubsetEquiv_castAdd_mem {k : ℕ} (S : Finset (Fin k)) (i : Fin S.card) :
    finSubsetEquiv S (Fin.castAdd (k - S.card) i) ∈ S := by
  simp only [finSubsetEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.coe_fn_mk, Sum.elim_inl]
  exact (S.equivFin.symm i).2

/-- For any `r ∈ S`, `finSubsetEquiv S` maps `Fin.castAdd (k - S.card) (S.equivFin ⟨r, hr⟩)` back
to `r`. -/
theorem finSubsetEquiv_castAdd_equivFin {k : ℕ} (S : Finset (Fin k)) {r : Fin k} (hr : r ∈ S) :
    finSubsetEquiv S (Fin.castAdd (k - S.card) (S.equivFin ⟨r, hr⟩)) = r := by
  simp only [finSubsetEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.coe_fn_mk, Sum.elim_inl, Equiv.symm_apply_apply]

/-- Substitute all left variables in a subset `S : Finset (Fin k)` with fresh singleton unary
colors, reducing the left arity from `k` to `k - S.card`. -/
noncomputable def substSubsetLeft {t k ℓ : ℕ} (S : Finset (Fin k))
    (ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1)) :
    (graphWithColors (t + S.card)).Formula (Fin (k - S.card) ⊕ Fin ℓ ⊕ Fin 1) :=
  substLeftMany (ψ.relabel (Sum.map (finSubsetEquiv S).symm id))

/-- Semantic correctness of `substSubsetLeft` over `coloredEqvGraphStructure G eqv col` for any
binary clone-equivalence relation `eqv`. -/
theorem exists_appendColors_substSubsetLeft_eqv {V : Type*} {t k ℓ : ℕ}
    (G : SimpleGraph V) (eqv : V → V → Prop) (col : Fin t → Set V) (S : Finset (Fin k))
    (ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1)) (c : Fin k → V) :
    ∃ col' : Fin (t + S.card) → Set V,
      ∀ (a : Fin k → V) (b : Fin ℓ → V) (z : Fin 1 → V),
        @Formula.Realize _ V (coloredEqvGraphStructure G eqv col') _
          (substSubsetLeft S ψ)
          (Sum.elim (fun j ↦ a (finSubsetEquiv S (Fin.natAdd S.card j))) (Sum.elim b z)) ↔
        @Formula.Realize _ V (coloredEqvGraphStructure G eqv col) _
          ψ (Sum.elim (fun r ↦ if r ∈ S then c r else a r) (Sum.elim b z)) := by
  classical
  let cS : Fin S.card → V := fun i ↦ c (finSubsetEquiv S (Fin.castAdd (k - S.card) i))
  obtain ⟨col', hcol'⟩ := exists_appendColors_substLeftMany_eqv G eqv col
    (ψ.relabel (Sum.map (finSubsetEquiv S).symm id)) cS
  refine ⟨col', fun a b z ↦ ?_⟩
  unfold substSubsetLeft
  rw [hcol']
  let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
  simp only [Formula.realize_relabel]
  refine iff_of_eq (congrArg (fun f ↦
    @Formula.Realize (graphWithColors t) V (coloredEqvGraphStructure G eqv col) _ ψ f) ?_)
  funext x
  rcases x with r | (s | u)
  · dsimp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl]
    set p := (finSubsetEquiv S).symm r with hp
    have hr_eq : finSubsetEquiv S p = r := (finSubsetEquiv S).apply_symm_apply r
    -- Determine whether `p` falls in the `Fin S.card` half or `Fin (k - S.card)` half.
    by_cases hlt : p.1 < S.card
    · have hp_cast : p = Fin.castAdd (k - S.card) ⟨p.1, hlt⟩ := Fin.ext rfl
      have hrS : r ∈ S := by
        rw [← hr_eq, hp_cast]
        simp only [finSubsetEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
          Equiv.coe_fn_mk, Sum.elim_inl]
        exact (S.equivFin.symm ⟨p.1, hlt⟩).2
      rw [hp_cast, Fin.append_left]
      simp [hrS, cS, ← hp_cast, hr_eq]
    · have hge : S.card ≤ p.1 := Nat.le_of_not_lt hlt
      let j : Fin (k - S.card) := ⟨p.1 - S.card, by omega⟩
      have hp_nat : p = Fin.natAdd S.card j := Fin.ext (by simp [j]; omega)
      have hrnS : r ∉ S := by
        rw [← hr_eq, hp_nat]
        simp only [finSubsetEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
          Equiv.coe_fn_mk, Sum.elim_inr]
        exact Finset.mem_compl.mp ((Sᶜ.equivFinOfCardEq _).symm j).2
      rw [hp_nat, Fin.append_right]
      simp [hrnS, ← hp_nat, hr_eq]
  · rfl
  · rfl

/-- Specialization of `exists_appendColors_substSubsetLeft_eqv` to `coloredGraphStructure`. -/
theorem exists_appendColors_substSubsetLeft {V : Type*} {t k ℓ : ℕ}
    (G : SimpleGraph V) (col : Fin t → Set V) (S : Finset (Fin k))
    (ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1)) (c : Fin k → V) :
    ∃ col' : Fin (t + S.card) → Set V,
      ∀ (a : Fin k → V) (b : Fin ℓ → V) (z : Fin 1 → V),
        @Formula.Realize _ V (coloredGraphStructure G col') _
          (substSubsetLeft S ψ)
          (Sum.elim (fun j ↦ a (finSubsetEquiv S (Fin.natAdd S.card j))) (Sum.elim b z)) ↔
        @Formula.Realize _ V (coloredGraphStructure G col) _
          ψ (Sum.elim (fun r ↦ if r ∈ S then c r else a r) (Sum.elim b z)) :=
  exists_appendColors_substSubsetLeft_eqv G (· = ·) col S ψ c

end FormulaHelpers

end PaperLib.SimpleGraph
