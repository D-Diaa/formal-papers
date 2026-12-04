module

public import PaperLib.Order.Lattice.CanonicalExtension.Basic

/-!
# Normal Operations and Their Canonical Extensions

This module develops multi-ary order-type-indexed lattice operations (`IsOrderType`, `IsNormalF`,
`IsNormalG`) on a bounded lattice `L`, defines their `σ`- and `π`-extensions (`sigmaExt`, `piExt`)
on `Order.CanonicalExtension L`, establishes order-type preservation, compactness, embedding
agreement, and multi-ary/unary closed and open image laws, and proves complete join- and
meet-preservation (and contravariant reversal) for `F`-normal and `G`-normal operations.

## Main declarations

- `Order.CanonicalExtension.IsOrderType`, `Order.CanonicalExtension.IsNormalF`,
  `Order.CanonicalExtension.IsNormalG`: order-type monotonicity and `F`/`G`-normality.
- `Order.CanonicalExtension.sigmaExtClosed`, `Order.CanonicalExtension.sigmaExt`,
  `Order.CanonicalExtension.piExtOpen`, `Order.CanonicalExtension.piExt`: `σ`- and `π`-extensions.
- `Order.CanonicalExtension.sigmaExt_isOrderType`, `Order.CanonicalExtension.piExt_isOrderType`,
  `Order.CanonicalExtension.sigmaExt_toCE`, `Order.CanonicalExtension.piExt_toCE`: monotonicity
  and embedding agreement.
- `Order.CanonicalExtension.sigmaExt_closedOfFilter_openOfIdeal`,
  `Order.CanonicalExtension.piExt_openOfIdeal_closedOfFilter`,
  `Order.CanonicalExtension.isClosed_sigmaExt_of_isClosed_isOpen`,
  `Order.CanonicalExtension.isOpen_piExt_of_isOpen_isClosed`, and unary specializations.
- `Order.CanonicalExtension.sigmaExt_iSup_pos`, `Order.CanonicalExtension.sigmaExt_iInf_neg`,
  `Order.CanonicalExtension.piExt_iInf_pos`, `Order.CanonicalExtension.piExt_iSup_neg`: complete
  join/meet preservation and contravariant reversal.

## Axioms

All results are proved under standard Lean axioms.
-/

public section

universe u

namespace Order.CanonicalExtension

/-! ### Order-type monotonicity -/

/-- Order-type monotonicity of an `n`-ary operation `f` with variance `ε : Fin n → Bool`
(`true` covariant, `false` contravariant). -/
def IsOrderType {M : Type*} [LE M] {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → M) → M) : Prop :=
  ∀ a b : Fin n → M, (∀ i, if ε i then a i ≤ b i else b i ≤ a i) → f a ≤ f b

/-- Definitional unfolding of `Order.CanonicalExtension.IsOrderType`. -/
theorem isOrderType_def {M : Type*} [LE M] {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → M) → M) :
    IsOrderType ε f =
      (∀ a b : Fin n → M, (∀ i, if ε i then a i ≤ b i else b i ≤ a i) → f a ≤ f b) := by rfl

/-- Characterization of `Order.CanonicalExtension.IsOrderType`. -/
theorem isOrderType_iff {M : Type*} [LE M] {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → M) → M} :
    IsOrderType ε f ↔
      ∀ a b : Fin n → M, (∀ i, if ε i then a i ≤ b i else b i ≤ a i) → f a ≤ f b := by rfl

private lemma isOrderType_of_coord {M : Type*} [Preorder M] {n : ℕ} {ε : Fin n → Bool}
    {f : (Fin n → M) → M}
    (hcoord : ∀ (k : Fin n) (v : Fin n → M) (x y : M),
      (if ε k then x ≤ y else y ≤ x) →
      f (Function.update v k x) ≤ f (Function.update v k y)) :
    IsOrderType ε f := by
  intro a b hab
  let w : ℕ → Fin n → M := fun m i ↦ if i.val < m then b i else a i
  have hstep : ∀ m ≤ n, f a ≤ f (w m) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : w 0 = a := funext fun i ↦ by simp [w]
      rw [h0]
    | succ m ih =>
      let k : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
      have hw1 : Function.update (w m) k (a k) = w m := funext fun i ↦ by
        by_cases hik : i = k <;> simp [hik, w, k]
      have hw2 : Function.update (w m) k (b k) = w (m + 1) := funext fun i ↦ by
        by_cases hik : i = k
        · subst hik; simp [w, k]
        · have hne : i.val ≠ m := fun h ↦ hik (Fin.ext h)
          simp only [Function.update_of_ne hik, w, Nat.lt_succ_iff, le_iff_lt_or_eq, hne, or_false]
      calc f a ≤ f (w m) := ih (Nat.le_of_succ_le hm)
        _ = f (Function.update (w m) k (a k)) := by rw [hw1]
        _ ≤ f (Function.update (w m) k (b k)) := hcoord k (w m) (a k) (b k) (hab k)
        _ = f (w (m + 1)) := by rw [hw2]
  have hwn : w n = b := funext fun i ↦ by simp [w, i.isLt]
  rw [← hwn]; exact hstep n le_rfl

/-! ### `σ`- and `π`-extensions on preorders -/

section PreorderOps

variable {L : Type u} [Preorder L]

/-- Value of the `σ`-extension of `f` on a filter–ideal tuple `(F, I)` of order-type `ε`. -/
def sigmaExtClosed {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L)
    (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L) : CanonicalExtension L :=
  ⨅ (a : Fin n → L) (_ : ∀ i, if ε i then a i ∈ F i else a i ∈ I i), toCE (f a)

/-- Definitional unfolding of `Order.CanonicalExtension.sigmaExtClosed`. -/
theorem sigmaExtClosed_def {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L) :
    sigmaExtClosed ε f = fun F I ↦
      ⨅ (a : Fin n → L) (_ : ∀ i, if ε i then a i ∈ F i else a i ∈ I i), toCE (f a) := by rfl

/-- Evaluation of `Order.CanonicalExtension.sigmaExtClosed` on `(F, I)`. -/
theorem sigmaExtClosed_apply {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L)
    (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L) :
    sigmaExtClosed ε f F I =
      ⨅ (a : Fin n → L) (_ : ∀ i, if ε i then a i ∈ F i else a i ∈ I i), toCE (f a) := by rfl

/-- The `σ`-extension of an `n`-ary operator `f` of order-type `ε`. -/
def sigmaExt {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L)
    (x : Fin n → CanonicalExtension L) : CanonicalExtension L :=
  ⨆ (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L)
    (_ : ∀ i, if ε i then closedOfFilter (F i) ≤ x i else x i ≤ openOfIdeal (I i)),
    sigmaExtClosed ε f F I

/-- Definitional unfolding of `Order.CanonicalExtension.sigmaExt`. -/
theorem sigmaExt_def {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L) :
    sigmaExt ε f = fun x ↦
      ⨆ (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L)
        (_ : ∀ i, if ε i then closedOfFilter (F i) ≤ x i else x i ≤ openOfIdeal (I i)),
        sigmaExtClosed ε f F I := by rfl

/-- Evaluation of `Order.CanonicalExtension.sigmaExt` on `x`. -/
theorem sigmaExt_apply {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L)
    (x : Fin n → CanonicalExtension L) :
    sigmaExt ε f x =
      ⨆ (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L)
        (_ : ∀ i, if ε i then closedOfFilter (F i) ≤ x i else x i ≤ openOfIdeal (I i)),
        sigmaExtClosed ε f F I := by rfl

/-- Order characterization of `sigmaExt ε f x ≤ y`. -/
theorem sigmaExt_le_iff {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    {x : Fin n → CanonicalExtension L} {y : CanonicalExtension L} :
    sigmaExt ε f x ≤ y ↔
      ∀ (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L),
        (∀ i, if ε i then closedOfFilter (F i) ≤ x i else x i ≤ openOfIdeal (I i)) →
        sigmaExtClosed ε f F I ≤ y := by
  rw [sigmaExt_apply]; simp only [iSup_le_iff]

/-- Every admissible filter–ideal pair bounds `sigmaExt ε f x` from below. -/
theorem sigmaExtClosed_le_sigmaExt {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    {x : Fin n → CanonicalExtension L} {F : Fin n → Order.PFilter L}
    {I : Fin n → Order.Ideal L}
    (hFI : ∀ i, if ε i then closedOfFilter (F i) ≤ x i else x i ≤ openOfIdeal (I i)) :
    sigmaExtClosed ε f F I ≤ sigmaExt ε f x :=
  sigmaExt_le_iff.mp le_rfl F I hFI

/-- `sigmaExt ε f` preserves the order-type `ε` on `CanonicalExtension L`. -/
theorem sigmaExt_isOrderType {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L) :
    IsOrderType ε (sigmaExt ε f) := by
  intro x y hxy
  rw [sigmaExt_le_iff]
  intro F I hFI
  refine sigmaExtClosed_le_sigmaExt fun i ↦ ?_
  have hi := hFI i; have hxyi := hxy i
  cases h : ε i
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hi hxyi ⊢; exact hxyi.trans hi
  · simp only [h, ↓reduceIte] at hi hxyi ⊢; exact hi.trans hxyi

/-- The `σ`-extension of an order-type monotone operator extends `f` along `toCE`. -/
theorem sigmaExt_toCE_of_isOrderType {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsOrderType ε f) (a : Fin n → L) :
    sigmaExt ε f (toCE ∘ a) = toCE (f a) := by
  refine le_antisymm ?_ ?_
  · rw [sigmaExt_le_iff]
    intro F I hFI
    rw [sigmaExtClosed_apply]
    refine iInf₂_le a fun i ↦ ?_
    have hi := hFI i
    cases h : ε i
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Function.comp_apply] at hi ⊢
      exact toCE_le_openOfIdeal_iff.mp hi
    · simp only [h, ↓reduceIte, Function.comp_apply] at hi ⊢
      exact closedOfFilter_le_toCE_iff.mp hi
  · refine le_trans ?_ (sigmaExtClosed_le_sigmaExt
      (F := fun i ↦ Order.PFilter.principal (a i))
      (I := fun i ↦ Order.Ideal.principal (a i)) fun i ↦ by cases ε i <;> simp)
    rw [sigmaExtClosed_apply]
    refine le_iInf₂ fun b hb ↦ toCE_mono (hf a b fun i ↦ ?_)
    have hi := hb i
    cases h : ε i
    · simpa [h, Order.Ideal.mem_principal] using hi
    · simpa [h, Order.PFilter.mem_principal] using hi

/-- Value of the `π`-extension of `g` on a filter–ideal tuple `(F, I)` of order-type `ε`. -/
def piExtOpen {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L)
    (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L) : CanonicalExtension L :=
  ⨆ (a : Fin n → L) (_ : ∀ i, if ε i then a i ∈ I i else a i ∈ F i), toCE (g a)

/-- Definitional unfolding of `Order.CanonicalExtension.piExtOpen`. -/
theorem piExtOpen_def {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L) :
    piExtOpen ε g = fun F I ↦
      ⨆ (a : Fin n → L) (_ : ∀ i, if ε i then a i ∈ I i else a i ∈ F i), toCE (g a) := by rfl

/-- Evaluation of `Order.CanonicalExtension.piExtOpen` on `(F, I)`. -/
theorem piExtOpen_apply {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L)
    (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L) :
    piExtOpen ε g F I =
      ⨆ (a : Fin n → L) (_ : ∀ i, if ε i then a i ∈ I i else a i ∈ F i), toCE (g a) := by rfl

/-- The `π`-extension of an `n`-ary operator `g` of order-type `ε`. -/
def piExt {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L)
    (x : Fin n → CanonicalExtension L) : CanonicalExtension L :=
  ⨅ (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L)
    (_ : ∀ i, if ε i then x i ≤ openOfIdeal (I i) else closedOfFilter (F i) ≤ x i),
    piExtOpen ε g F I

/-- Definitional unfolding of `Order.CanonicalExtension.piExt`. -/
theorem piExt_def {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L) :
    piExt ε g = fun x ↦
      ⨅ (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L)
        (_ : ∀ i, if ε i then x i ≤ openOfIdeal (I i) else closedOfFilter (F i) ≤ x i),
        piExtOpen ε g F I := by rfl

/-- Evaluation of `Order.CanonicalExtension.piExt` on `x`. -/
theorem piExt_apply {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L)
    (x : Fin n → CanonicalExtension L) :
    piExt ε g x =
      ⨅ (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L)
        (_ : ∀ i, if ε i then x i ≤ openOfIdeal (I i) else closedOfFilter (F i) ≤ x i),
        piExtOpen ε g F I := by rfl

/-- Order characterization of `y ≤ piExt ε g x`. -/
theorem le_piExt_iff {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    {x : Fin n → CanonicalExtension L} {y : CanonicalExtension L} :
    y ≤ piExt ε g x ↔
      ∀ (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L),
        (∀ i, if ε i then x i ≤ openOfIdeal (I i) else closedOfFilter (F i) ≤ x i) →
        y ≤ piExtOpen ε g F I := by
  rw [piExt_apply]; simp only [le_iInf_iff]

/-- Every admissible filter–ideal pair bounds `piExt ε g x` from above. -/
theorem piExt_le_piExtOpen {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    {x : Fin n → CanonicalExtension L} {F : Fin n → Order.PFilter L}
    {I : Fin n → Order.Ideal L}
    (hFI : ∀ i, if ε i then x i ≤ openOfIdeal (I i) else closedOfFilter (F i) ≤ x i) :
    piExt ε g x ≤ piExtOpen ε g F I :=
  le_piExt_iff.mp le_rfl F I hFI

/-- `piExt ε g` preserves the order-type `ε` on `CanonicalExtension L`. -/
theorem piExt_isOrderType {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L) :
    IsOrderType ε (piExt ε g) := by
  intro x y hxy
  rw [le_piExt_iff]
  intro F I hFI
  refine piExt_le_piExtOpen fun i ↦ ?_
  have hi := hFI i; have hxyi := hxy i
  cases h : ε i
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hi hxyi ⊢; exact hi.trans hxyi
  · simp only [h, ↓reduceIte] at hi hxyi ⊢; exact hxyi.trans hi

/-- The `π`-extension of an order-type monotone operator extends `g` along `toCE`. -/
theorem piExt_toCE_of_isOrderType {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsOrderType ε g) (a : Fin n → L) :
    piExt ε g (toCE ∘ a) = toCE (g a) := by
  refine le_antisymm ?_ ?_
  · refine (piExt_le_piExtOpen
      (F := fun i ↦ Order.PFilter.principal (a i))
      (I := fun i ↦ Order.Ideal.principal (a i)) fun i ↦ by cases ε i <;> simp).trans ?_
    rw [piExtOpen_apply]
    refine iSup₂_le fun b hb ↦ toCE_mono (hg b a fun i ↦ ?_)
    have hi := hb i
    cases h : ε i
    · simpa [h, Order.PFilter.mem_principal] using hi
    · simpa [h, Order.Ideal.mem_principal] using hi
  · rw [le_piExt_iff]
    intro F I hFI
    rw [piExtOpen_apply]
    refine le_iSup₂ (f := fun b (_ : ∀ i, if ε i then b i ∈ I i else b i ∈ F i) ↦ toCE (g b))
      a fun i ↦ ?_
    have hi := hFI i
    cases h : ε i
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Function.comp_apply] at hi ⊢
      exact closedOfFilter_le_toCE_iff.mp hi
    · simp only [h, ↓reduceIte, Function.comp_apply] at hi ⊢
      exact toCE_le_openOfIdeal_iff.mp hi

/-- On a tuple of closed elements in covariant coordinates and open elements in contravariant
coordinates, `sigmaExt` agrees with `sigmaExtClosed`. -/
theorem sigmaExt_closedOfFilter_openOfIdeal {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L)
    (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L) :
    sigmaExt ε f (fun i ↦ if ε i then closedOfFilter (F i) else openOfIdeal (I i)) =
      sigmaExtClosed ε f F I := by
  refine le_antisymm ?_ (sigmaExtClosed_le_sigmaExt fun i ↦ by cases ε i <;> simp)
  rw [sigmaExt_le_iff]
  intro F' I' hFI'
  rw [sigmaExtClosed_apply, sigmaExtClosed_apply]
  refine le_iInf₂ fun a ha ↦ iInf₂_le a fun i ↦ ?_
  have h1 := hFI' i; have h2 := ha i
  cases h : ε i
  · simp only [h, Bool.false_eq_true, ↓reduceIte, openOfIdeal_le_openOfIdeal_iff] at h1 h2 ⊢
    exact h1 h2
  · simp only [h, ↓reduceIte, closedOfFilter_le_closedOfFilter_iff] at h1 h2 ⊢
    exact h1 h2

/-- On a tuple of open elements in covariant coordinates and closed elements in contravariant
coordinates, `piExt` agrees with `piExtOpen`. -/
theorem piExt_openOfIdeal_closedOfFilter {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L)
    (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L) :
    piExt ε g (fun i ↦ if ε i then openOfIdeal (I i) else closedOfFilter (F i)) =
      piExtOpen ε g F I := by
  refine le_antisymm (piExt_le_piExtOpen fun i ↦ by cases ε i <;> simp) ?_
  rw [le_piExt_iff]
  intro F' I' hFI'
  rw [piExtOpen_apply, piExtOpen_apply]
  refine iSup₂_le fun a ha ↦
    le_iSup₂ (f := fun b (_ : ∀ i, if ε i then b i ∈ I' i else b i ∈ F' i) ↦ toCE (g b)) a
      fun i ↦ ?_
  have h1 := hFI' i; have h2 := ha i
  cases h : ε i
  · simp only [h, Bool.false_eq_true, ↓reduceIte, closedOfFilter_le_closedOfFilter_iff] at h1 h2 ⊢
    exact h1 h2
  · simp only [h, ↓reduceIte, openOfIdeal_le_openOfIdeal_iff] at h1 h2 ⊢
    exact h1 h2

/-- Explicit meet formula for the `σ`-extension of a unary covariant operator on a closed
element. -/
theorem sigmaExt_unary_pos_closedOfFilter {ε : Fin 1 → Bool} (hε : ε 0 = true)
    (f : (Fin 1 → L) → L) (F : Order.PFilter L) :
    sigmaExt ε f (fun _ ↦ closedOfFilter F) = ⨅ a ∈ (F : Set L), toCE (f fun _ ↦ a) := by
  obtain ⟨a₀, _⟩ := F.nonempty
  have ht : (fun _ : Fin 1 ↦ closedOfFilter F) =
      fun i ↦ if ε i then closedOfFilter F else openOfIdeal (Order.Ideal.principal a₀) :=
    funext fun i ↦ by rw [Fin.eq_zero i, hε]; simp
  rw [ht, sigmaExt_closedOfFilter_openOfIdeal, sigmaExtClosed_apply]
  refine le_antisymm
    (le_iInf₂ fun a ha ↦ iInf₂_le (fun _ ↦ a) fun i ↦ by rw [Fin.eq_zero i, hε]; simpa using ha)
    (le_iInf₂ fun a ha ↦ ?_)
  have hfun : (fun _ : Fin 1 ↦ a 0) = a := funext fun i ↦ by rw [Fin.eq_zero i]
  simpa [hfun] using (iInf₂_le (a 0) (by simpa [hε] using ha 0 : a 0 ∈ (F : Set L)) :
    (⨅ b ∈ (F : Set L), toCE (f fun _ ↦ b)) ≤ _)

/-- Explicit meet formula for the `σ`-extension of a unary contravariant operator on an open
element. -/
theorem sigmaExt_unary_neg_openOfIdeal {ε : Fin 1 → Bool} (hε : ε 0 = false)
    (f : (Fin 1 → L) → L) (I : Order.Ideal L) :
    sigmaExt ε f (fun _ ↦ openOfIdeal I) = ⨅ a ∈ (I : Set L), toCE (f fun _ ↦ a) := by
  obtain ⟨a₀, _⟩ := I.nonempty
  have ht : (fun _ : Fin 1 ↦ openOfIdeal I) =
      fun i ↦ if ε i then closedOfFilter (Order.PFilter.principal a₀) else openOfIdeal I :=
    funext fun i ↦ by rw [Fin.eq_zero i, hε]; simp
  rw [ht, sigmaExt_closedOfFilter_openOfIdeal, sigmaExtClosed_apply]
  refine le_antisymm
    (le_iInf₂ fun a ha ↦ iInf₂_le (fun _ ↦ a) fun i ↦ by rw [Fin.eq_zero i, hε]; simpa using ha)
    (le_iInf₂ fun a ha ↦ ?_)
  have hfun : (fun _ : Fin 1 ↦ a 0) = a := funext fun i ↦ by rw [Fin.eq_zero i]
  simpa [hfun] using (iInf₂_le (a 0) (by simpa [hε] using ha 0 : a 0 ∈ (I : Set L)) :
    (⨅ b ∈ (I : Set L), toCE (f fun _ ↦ b)) ≤ _)

/-- Explicit join formula for the `π`-extension of a unary covariant operator on an open element. -/
theorem piExt_unary_pos_openOfIdeal {ε : Fin 1 → Bool} (hε : ε 0 = true)
    (g : (Fin 1 → L) → L) (I : Order.Ideal L) :
    piExt ε g (fun _ ↦ openOfIdeal I) = ⨆ a ∈ (I : Set L), toCE (g fun _ ↦ a) := by
  obtain ⟨a₀, _⟩ := I.nonempty
  have ht : (fun _ : Fin 1 ↦ openOfIdeal I) =
      fun i ↦ if ε i then openOfIdeal I else closedOfFilter (Order.PFilter.principal a₀) :=
    funext fun i ↦ by rw [Fin.eq_zero i, hε]; simp
  rw [ht, piExt_openOfIdeal_closedOfFilter, piExtOpen_apply]
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun a ha ↦ le_iSup₂
    (f := fun b (_ : ∀ i : Fin 1, if ε i then b i ∈ I else b i ∈ Order.PFilter.principal a₀) ↦
      toCE (g b)) (fun _ ↦ a) fun i ↦ by rw [Fin.eq_zero i, hε]; simpa using ha)
  have hfun : (fun _ : Fin 1 ↦ a 0) = a := funext fun i ↦ by rw [Fin.eq_zero i]
  have hle : toCE (g fun _ ↦ a 0) ≤ ⨆ b ∈ (I : Set L), toCE (g fun _ ↦ b) :=
    le_iSup₂ (f := fun b (_ : b ∈ (I : Set L)) ↦ toCE (g fun _ ↦ b)) (a 0)
      (by simpa [hε] using ha 0)
  simpa [hfun] using hle

/-- Explicit join formula for the `π`-extension of a unary contravariant operator on a closed
element. -/
theorem piExt_unary_neg_closedOfFilter {ε : Fin 1 → Bool} (hε : ε 0 = false)
    (g : (Fin 1 → L) → L) (F : Order.PFilter L) :
    piExt ε g (fun _ ↦ closedOfFilter F) = ⨆ a ∈ (F : Set L), toCE (g fun _ ↦ a) := by
  obtain ⟨a₀, _⟩ := F.nonempty
  have ht : (fun _ : Fin 1 ↦ closedOfFilter F) =
      fun i ↦ if ε i then openOfIdeal (Order.Ideal.principal a₀) else closedOfFilter F :=
    funext fun i ↦ by rw [Fin.eq_zero i, hε]; simp
  rw [ht, piExt_openOfIdeal_closedOfFilter, piExtOpen_apply]
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun a ha ↦ le_iSup₂
    (f := fun b (_ : ∀ i : Fin 1, if ε i then b i ∈ Order.Ideal.principal a₀ else b i ∈ F) ↦
      toCE (g b)) (fun _ ↦ a) fun i ↦ by rw [Fin.eq_zero i, hε]; simpa using ha)
  have hfun : (fun _ : Fin 1 ↦ a 0) = a := funext fun i ↦ by rw [Fin.eq_zero i]
  have hle : toCE (g fun _ ↦ a 0) ≤ ⨆ b ∈ (F : Set L), toCE (g fun _ ↦ b) :=
    le_iSup₂ (f := fun b (_ : b ∈ (F : Set L)) ↦ toCE (g fun _ ↦ b)) (a 0)
      (by simpa [hε] using ha 0)
  simpa [hfun] using hle

end PreorderOps

/-! ### `F`- and `G`-normality, compactness, and complete preservation -/

section LatticeHelpers

variable {L : Type u} [Lattice L]

private lemma combine_sigma_witness {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsOrderType ε f) (k : Fin n) (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L)
    {b₁ b₂ : Fin n → L}
    (hb₁ : ∀ i ≠ k, if ε i then b₁ i ∈ F i else b₁ i ∈ I i)
    (hb₂ : ∀ i ≠ k, if ε i then b₂ i ∈ F i else b₂ i ∈ I i) :
    let b : Fin n → L := fun i ↦ if ε i then b₁ i ⊓ b₂ i else b₁ i ⊔ b₂ i
    (∀ i ≠ k, if ε i then b i ∈ F i else b i ∈ I i) ∧
    (∀ a, f (Function.update b k a) ≤ f (Function.update b₁ k a)) ∧
    (∀ a, f (Function.update b k a) ≤ f (Function.update b₂ k a)) := by
  intro b
  refine ⟨fun i hik ↦ ?_, fun a ↦ hf _ _ fun i ↦ ?_, fun a ↦ hf _ _ fun i ↦ ?_⟩
  · have h₁ := hb₁ i hik; have h₂ := hb₂ i hik
    cases h : ε i
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
      simpa [b, h] using Order.Ideal.sup_mem h₁ h₂
    · simp only [h, ↓reduceIte] at h₁ h₂ ⊢
      simpa [b, h] using Order.PFilter.inf_mem h₁ h₂
  · by_cases hik : i = k
    · subst hik; cases ε i <;> simp
    · cases h : ε i <;> simp [b, h, Function.update_of_ne hik]
  · by_cases hik : i = k
    · subst hik; cases ε i <;> simp
    · cases h : ε i <;> simp [b, h, Function.update_of_ne hik]

private lemma combine_pi_witness {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsOrderType ε g) (k : Fin n) (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L)
    {b₁ b₂ : Fin n → L}
    (hb₁ : ∀ i ≠ k, if ε i then b₁ i ∈ I i else b₁ i ∈ F i)
    (hb₂ : ∀ i ≠ k, if ε i then b₂ i ∈ I i else b₂ i ∈ F i) :
    let b : Fin n → L := fun i ↦ if ε i then b₁ i ⊔ b₂ i else b₁ i ⊓ b₂ i
    (∀ i ≠ k, if ε i then b i ∈ I i else b i ∈ F i) ∧
    (∀ a, g (Function.update b₁ k a) ≤ g (Function.update b k a)) ∧
    (∀ a, g (Function.update b₂ k a) ≤ g (Function.update b k a)) := by
  intro b
  refine ⟨fun i hik ↦ ?_, fun a ↦ hg _ _ fun i ↦ ?_, fun a ↦ hg _ _ fun i ↦ ?_⟩
  · have h₁ := hb₁ i hik; have h₂ := hb₂ i hik
    cases h : ε i
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
      simpa [b, h] using Order.PFilter.inf_mem h₁ h₂
    · simp only [h, ↓reduceIte] at h₁ h₂ ⊢
      simpa [b, h] using Order.Ideal.sup_mem h₁ h₂
  · by_cases hik : i = k
    · subst hik; cases ε i <;> simp
    · cases h : ε i <;> simp [b, h, Function.update_of_ne hik]
  · by_cases hik : i = k
    · subst hik; cases ε i <;> simp
    · cases h : ε i <;> simp [b, h, Function.update_of_ne hik]

end LatticeHelpers

section BoundedLatticeOps

variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- An `n`-ary lattice operation `f` is `F`-normal (finite-join-preserving in covariant
coordinates and finite-meet-reversing into joins in contravariant coordinates) of order-type `ε`. -/
def IsNormalF {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L) : Prop :=
  ∀ (k : Fin n) (v : Fin n → L),
    if ε k then
      f (Function.update v k ⊥) = ⊥ ∧
      ∀ a b, f (Function.update v k (a ⊔ b)) = f (Function.update v k a) ⊔ f (Function.update v k b)
    else
      f (Function.update v k ⊤) = ⊥ ∧
      ∀ a b, f (Function.update v k (a ⊓ b)) = f (Function.update v k a) ⊔ f (Function.update v k b)

/-- Definitional unfolding of `Order.CanonicalExtension.IsNormalF`. -/
theorem isNormalF_def {n : ℕ} (ε : Fin n → Bool) (f : (Fin n → L) → L) :
    IsNormalF ε f =
      (∀ (k : Fin n) (v : Fin n → L),
        if ε k then
          f (Function.update v k ⊥) = ⊥ ∧
          ∀ a b, f (Function.update v k (a ⊔ b)) =
            f (Function.update v k a) ⊔ f (Function.update v k b)
        else
          f (Function.update v k ⊤) = ⊥ ∧
          ∀ a b, f (Function.update v k (a ⊓ b)) =
            f (Function.update v k a) ⊔ f (Function.update v k b)) := by rfl

/-- Characterization of `Order.CanonicalExtension.IsNormalF`. -/
theorem isNormalF_iff {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L} :
    IsNormalF ε f ↔
      ∀ (k : Fin n) (v : Fin n → L),
        if ε k then
          f (Function.update v k ⊥) = ⊥ ∧
          ∀ a b, f (Function.update v k (a ⊔ b)) =
            f (Function.update v k a) ⊔ f (Function.update v k b)
        else
          f (Function.update v k ⊤) = ⊥ ∧
          ∀ a b, f (Function.update v k (a ⊓ b)) =
            f (Function.update v k a) ⊔ f (Function.update v k b) := by rfl

/-- An `n`-ary lattice operation `g` is `G`-normal (finite-meet-preserving in covariant
coordinates and finite-join-reversing into meets in contravariant coordinates) of order-type `ε`. -/
def IsNormalG {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L) : Prop :=
  ∀ (k : Fin n) (v : Fin n → L),
    if ε k then
      g (Function.update v k ⊤) = ⊤ ∧
      ∀ a b, g (Function.update v k (a ⊓ b)) = g (Function.update v k a) ⊓ g (Function.update v k b)
    else
      g (Function.update v k ⊥) = ⊤ ∧
      ∀ a b, g (Function.update v k (a ⊔ b)) = g (Function.update v k a) ⊓ g (Function.update v k b)

/-- Definitional unfolding of `Order.CanonicalExtension.IsNormalG`. -/
theorem isNormalG_def {n : ℕ} (ε : Fin n → Bool) (g : (Fin n → L) → L) :
    IsNormalG ε g =
      (∀ (k : Fin n) (v : Fin n → L),
        if ε k then
          g (Function.update v k ⊤) = ⊤ ∧
          ∀ a b, g (Function.update v k (a ⊓ b)) =
            g (Function.update v k a) ⊓ g (Function.update v k b)
        else
          g (Function.update v k ⊥) = ⊤ ∧
          ∀ a b, g (Function.update v k (a ⊔ b)) =
            g (Function.update v k a) ⊓ g (Function.update v k b)) := by rfl

/-- Characterization of `Order.CanonicalExtension.IsNormalG`. -/
theorem isNormalG_iff {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L} :
    IsNormalG ε g ↔
      ∀ (k : Fin n) (v : Fin n → L),
        if ε k then
          g (Function.update v k ⊤) = ⊤ ∧
          ∀ a b, g (Function.update v k (a ⊓ b)) =
            g (Function.update v k a) ⊓ g (Function.update v k b)
        else
          g (Function.update v k ⊥) = ⊤ ∧
          ∀ a b, g (Function.update v k (a ⊔ b)) =
            g (Function.update v k a) ⊓ g (Function.update v k b) := by rfl

/-- An `F`-normal operation preserves `⊥` in every covariant coordinate. -/
theorem IsNormalF.map_bot_pos {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsNormalF ε f) {k : Fin n} (hk : ε k = true) (v : Fin n → L) :
    f (Function.update v k ⊥) = ⊥ := by
  have h := isNormalF_iff.mp hf k v; simp only [hk, ↓reduceIte] at h; exact h.1

/-- An `F`-normal operation preserves binary joins in every covariant coordinate. -/
theorem IsNormalF.map_sup_pos {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsNormalF ε f) {k : Fin n} (hk : ε k = true) (v : Fin n → L) (a b : L) :
    f (Function.update v k (a ⊔ b)) = f (Function.update v k a) ⊔ f (Function.update v k b) := by
  have h := isNormalF_iff.mp hf k v; simp only [hk, ↓reduceIte] at h; exact h.2 a b

/-- An `F`-normal operation maps `⊤` to `⊥` in every contravariant coordinate. -/
theorem IsNormalF.map_top_neg {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsNormalF ε f) {k : Fin n} (hk : ε k = false) (v : Fin n → L) :
    f (Function.update v k ⊤) = ⊥ := by
  have h := isNormalF_iff.mp hf k v; simp only [hk, Bool.false_eq_true, ↓reduceIte] at h; exact h.1

/-- An `F`-normal operation maps binary meets to binary joins in every contravariant coordinate. -/
theorem IsNormalF.map_inf_neg {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsNormalF ε f) {k : Fin n} (hk : ε k = false) (v : Fin n → L) (a b : L) :
    f (Function.update v k (a ⊓ b)) = f (Function.update v k a) ⊔ f (Function.update v k b) := by
  have h := isNormalF_iff.mp hf k v
  simp only [hk, Bool.false_eq_true, ↓reduceIte] at h; exact h.2 a b

/-- A `G`-normal operation preserves `⊤` in every covariant coordinate. -/
theorem IsNormalG.map_top_pos {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsNormalG ε g) {k : Fin n} (hk : ε k = true) (v : Fin n → L) :
    g (Function.update v k ⊤) = ⊤ := by
  have h := isNormalG_iff.mp hg k v; simp only [hk, ↓reduceIte] at h; exact h.1

/-- A `G`-normal operation preserves binary meets in every covariant coordinate. -/
theorem IsNormalG.map_inf_pos {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsNormalG ε g) {k : Fin n} (hk : ε k = true) (v : Fin n → L) (a b : L) :
    g (Function.update v k (a ⊓ b)) = g (Function.update v k a) ⊓ g (Function.update v k b) := by
  have h := isNormalG_iff.mp hg k v; simp only [hk, ↓reduceIte] at h; exact h.2 a b

/-- A `G`-normal operation maps `⊥` to `⊤` in every contravariant coordinate. -/
theorem IsNormalG.map_bot_neg {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsNormalG ε g) {k : Fin n} (hk : ε k = false) (v : Fin n → L) :
    g (Function.update v k ⊥) = ⊤ := by
  have h := isNormalG_iff.mp hg k v; simp only [hk, Bool.false_eq_true, ↓reduceIte] at h; exact h.1

/-- A `G`-normal operation maps binary joins to binary meets in every contravariant coordinate. -/
theorem IsNormalG.map_sup_neg {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsNormalG ε g) {k : Fin n} (hk : ε k = false) (v : Fin n → L) (a b : L) :
    g (Function.update v k (a ⊔ b)) = g (Function.update v k a) ⊓ g (Function.update v k b) := by
  have h := isNormalG_iff.mp hg k v
  simp only [hk, Bool.false_eq_true, ↓reduceIte] at h; exact h.2 a b

/-- Every `F`-normal operation of order-type `ε` is order-type monotone of type `ε`. -/
theorem IsNormalF.isOrderType {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsNormalF ε f) : IsOrderType ε f := by
  refine isOrderType_of_coord fun k v x y hxy ↦ ?_
  cases hε : ε k
  · simp only [hε, Bool.false_eq_true, ↓reduceIte] at hxy
    have heq := hf.map_inf_neg hε v y x; rw [inf_eq_left.mpr hxy] at heq
    exact le_sup_right.trans_eq heq.symm
  · simp only [hε, ↓reduceIte] at hxy
    have heq := hf.map_sup_pos hε v x y; rw [sup_eq_right.mpr hxy] at heq
    exact le_sup_left.trans_eq heq.symm

/-- Every `G`-normal operation of order-type `ε` is order-type monotone of type `ε`. -/
theorem IsNormalG.isOrderType {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsNormalG ε g) : IsOrderType ε g := by
  refine isOrderType_of_coord fun k v x y hxy ↦ ?_
  cases hε : ε k
  · simp only [hε, Bool.false_eq_true, ↓reduceIte] at hxy
    have heq := hg.map_sup_neg hε v y x; rw [sup_eq_right.mpr hxy] at heq
    exact heq.le.trans inf_le_left
  · simp only [hε, ↓reduceIte] at hxy
    have heq := hg.map_inf_pos hε v x y; rw [inf_eq_left.mpr hxy] at heq
    exact heq.le.trans inf_le_right

/-- The `σ`-extension of an `F`-normal operator extends `f` along `toCE`. -/
theorem sigmaExt_toCE {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsNormalF ε f) (a : Fin n → L) :
    sigmaExt ε f (toCE ∘ a) = toCE (f a) :=
  sigmaExt_toCE_of_isOrderType hf.isOrderType a

/-- The `π`-extension of a `G`-normal operator extends `g` along `toCE`. -/
theorem piExt_toCE {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsNormalG ε g) (a : Fin n → L) :
    piExt ε g (toCE ∘ a) = toCE (g a) :=
  piExt_toCE_of_isOrderType hg.isOrderType a

private def sigmaFilter {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L} (hf : IsOrderType ε f)
    (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L) : Order.PFilter L :=
  Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
    (F := {y : L | ∃ a : Fin n → L, (∀ i, if ε i then a i ∈ F i else a i ∈ I i) ∧ f a ≤ y})
    (nonempty := ⟨f (fun i ↦ if ε i then ⊤ else ⊥), fun i ↦ if ε i then ⊤ else ⊥,
      fun i ↦ by cases h : ε i <;> simp [h, Order.Ideal.bot_mem, Order.PFilter.top_mem], le_rfl⟩)
    (directed := by
      rintro y₁ ⟨a₁, ha₁, hle₁⟩ y₂ ⟨a₂, ha₂, hle₂⟩
      let a : Fin n → L := fun i ↦ if ε i then a₁ i ⊓ a₂ i else a₁ i ⊔ a₂ i
      have ha : ∀ i, if ε i then a i ∈ F i else a i ∈ I i := fun i ↦ by
        have h₁ := ha₁ i; have h₂ := ha₂ i
        cases h : ε i
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
          simpa [a, h] using Order.Ideal.sup_mem h₁ h₂
        · simp only [h, ↓reduceIte] at h₁ h₂ ⊢
          simpa [a, h] using Order.PFilter.inf_mem h₁ h₂
      have hf₁ : f a ≤ f a₁ := hf a a₁ fun i ↦ by cases h : ε i <;> simp [a, h]
      have hf₂ : f a ≤ f a₂ := hf a a₂ fun i ↦ by cases h : ε i <;> simp [a, h]
      exact ⟨f a, ⟨a, ha, le_rfl⟩, hf₁.trans hle₁, hf₂.trans hle₂⟩)
    (mem_of_le := fun hle ⟨a, ha, hfa⟩ ↦ ⟨a, ha, hfa.trans hle⟩)

private lemma sigmaExtClosed_eq_closedOfFilter {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsOrderType ε f) (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L) :
    sigmaExtClosed ε f F I = closedOfFilter (sigmaFilter hf F I) := by
  rw [sigmaExtClosed_apply, closedOfFilter_eq_iInf]
  exact le_antisymm
    (le_iInf₂ fun _ ⟨a, ha, hfa⟩ ↦ (iInf₂_le a ha).trans (toCE_mono hfa))
    (le_iInf₂ fun a ha ↦ iInf₂_le (f a) ⟨a, ha, le_rfl⟩)

/-- `sigmaExtClosed ε f F I` is a closed element whenever `f` is order-type monotone. -/
@[simp]
theorem isClosed_sigmaExtClosed {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsOrderType ε f) (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L) :
    IsClosed (sigmaExtClosed ε f F I) :=
  ⟨sigmaFilter hf F I, sigmaExtClosed_eq_closedOfFilter hf F I⟩

/-- Compactness characterization of `sigmaExtClosed ε f F I ≤ openOfIdeal K`. -/
theorem sigmaExtClosed_le_openOfIdeal_iff {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsOrderType ε f) (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L)
    (K : Order.Ideal L) :
    sigmaExtClosed ε f F I ≤ openOfIdeal K ↔
      ∃ a : Fin n → L, (∀ i, if ε i then a i ∈ F i else a i ∈ I i) ∧ f a ∈ K := by
  rw [sigmaExtClosed_eq_closedOfFilter hf, closedOfFilter_le_openOfIdeal_iff, canonicalPolarity_iff]
  exact ⟨fun ⟨_, ⟨a, ha, hfa⟩, hyK⟩ ↦ ⟨a, ha, K.lower hfa hyK⟩,
    fun ⟨a, ha, hfaK⟩ ↦ ⟨f a, ⟨a, ha, le_rfl⟩, hfaK⟩⟩

private def piIdeal {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L} (hg : IsOrderType ε g)
    (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L) : Order.Ideal L :=
  Order.IsIdeal.toIdeal
    (I := {y : L | ∃ a : Fin n → L, (∀ i, if ε i then a i ∈ I i else a i ∈ F i) ∧ y ≤ g a})
    ⟨fun _ _ hle ⟨a, ha, hga⟩ ↦ ⟨a, ha, hle.trans hga⟩,
     ⟨g (fun i ↦ if ε i then ⊥ else ⊤), fun i ↦ if ε i then ⊥ else ⊤,
      fun i ↦ by cases h : ε i <;> simp [h, Order.PFilter.top_mem, Order.Ideal.bot_mem], le_rfl⟩,
     by
      rintro y₁ ⟨a₁, ha₁, hle₁⟩ y₂ ⟨a₂, ha₂, hle₂⟩
      let a : Fin n → L := fun i ↦ if ε i then a₁ i ⊔ a₂ i else a₁ i ⊓ a₂ i
      have ha : ∀ i, if ε i then a i ∈ I i else a i ∈ F i := fun i ↦ by
        have h₁ := ha₁ i; have h₂ := ha₂ i
        cases h : ε i
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
          simpa [a, h] using Order.PFilter.inf_mem h₁ h₂
        · simp only [h, ↓reduceIte] at h₁ h₂ ⊢
          simpa [a, h] using Order.Ideal.sup_mem h₁ h₂
      have hg₁ : g a₁ ≤ g a := hg a₁ a fun i ↦ by cases h : ε i <;> simp [a, h]
      have hg₂ : g a₂ ≤ g a := hg a₂ a fun i ↦ by cases h : ε i <;> simp [a, h]
      exact ⟨g a, ⟨a, ha, le_rfl⟩, hle₁.trans hg₁, hle₂.trans hg₂⟩⟩

private lemma piExtOpen_eq_openOfIdeal {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsOrderType ε g) (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L) :
    piExtOpen ε g F I = openOfIdeal (piIdeal hg F I) := by
  rw [piExtOpen_apply, openOfIdeal_eq_iSup]
  refine le_antisymm
    (iSup₂_le fun a ha ↦ le_iSup₂ (f := fun y (_ : y ∈ piIdeal hg F I) ↦ toCE y)
      (g a) ⟨a, ha, le_rfl⟩)
    (iSup₂_le fun _ ⟨a, ha, hya⟩ ↦ (toCE_mono hya).trans
      (le_iSup₂ (f := fun a (_ : ∀ i, if ε i then a i ∈ I i else a i ∈ F i) ↦ toCE (g a)) a ha))

/-- `piExtOpen ε g F I` is an open element whenever `g` is order-type monotone. -/
@[simp]
theorem isOpen_piExtOpen {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsOrderType ε g) (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L) :
    IsOpen (piExtOpen ε g F I) :=
  ⟨piIdeal hg F I, piExtOpen_eq_openOfIdeal hg F I⟩

/-- Compactness characterization of `closedOfFilter K ≤ piExtOpen ε g F I`. -/
theorem closedOfFilter_le_piExtOpen_iff {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsOrderType ε g) (F : Fin n → Order.PFilter L) (I : Fin n → Order.Ideal L)
    (K : Order.PFilter L) :
    closedOfFilter K ≤ piExtOpen ε g F I ↔
      ∃ a : Fin n → L, (∀ i, if ε i then a i ∈ I i else a i ∈ F i) ∧ g a ∈ K := by
  rw [piExtOpen_eq_openOfIdeal hg, closedOfFilter_le_openOfIdeal_iff, canonicalPolarity_iff]
  exact ⟨fun ⟨_, hyK, ⟨a, ha, hya⟩⟩ ↦ ⟨a, ha, K.mem_of_le hya hyK⟩,
    fun ⟨a, ha, hgaK⟩ ↦ ⟨g a, hgaK, ⟨a, ha, le_rfl⟩⟩⟩

/-- For an order-type monotone operator `f`, `sigmaExt ε f` sends tuples that are closed in
covariant coordinates and open in contravariant coordinates to closed elements. -/
theorem isClosed_sigmaExt_of_isClosed_isOpen {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsOrderType ε f) {x : Fin n → CanonicalExtension L}
    (hx : ∀ i, if ε i then IsClosed (x i) else IsOpen (x i)) :
    IsClosed (sigmaExt ε f x) := by
  classical
  let F : Fin n → Order.PFilter L := fun i ↦
    if h : ε i then (by simpa [h] using hx i : IsClosed (x i)).choose else Order.PFilter.principal ⊤
  let I : Fin n → Order.Ideal L := fun i ↦
    if h : ε i then Order.Ideal.principal ⊥ else (by simpa [h] using hx i : IsOpen (x i)).choose
  have hxeq : x = fun i ↦ if ε i then closedOfFilter (F i) else openOfIdeal (I i) := funext fun i ↦
    by by_cases h : ε i
       · simp only [F, h, ↓reduceDIte, ↓reduceIte]
         exact (by simpa [h] using hx i : IsClosed (x i)).choose_spec
       · simp only [I, h]
         exact (by simpa [h] using hx i : IsOpen (x i)).choose_spec
  rw [hxeq, sigmaExt_closedOfFilter_openOfIdeal]; exact isClosed_sigmaExtClosed hf F I

/-- For an order-type monotone operator `g`, `piExt ε g` sends tuples that are open in covariant
coordinates and closed in contravariant coordinates to open elements. -/
theorem isOpen_piExt_of_isOpen_isClosed {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsOrderType ε g) {x : Fin n → CanonicalExtension L}
    (hx : ∀ i, if ε i then IsOpen (x i) else IsClosed (x i)) :
    IsOpen (piExt ε g x) := by
  classical
  let F : Fin n → Order.PFilter L := fun i ↦
    if h : ε i then Order.PFilter.principal ⊤ else (by simpa [h] using hx i : IsClosed (x i)).choose
  let I : Fin n → Order.Ideal L := fun i ↦
    if h : ε i then (by simpa [h] using hx i : IsOpen (x i)).choose else Order.Ideal.principal ⊥
  have hxeq : x = fun i ↦ if ε i then openOfIdeal (I i) else closedOfFilter (F i) := funext fun i ↦
    by by_cases h : ε i
       · simp only [I, h, ↓reduceDIte, ↓reduceIte]
         exact (by simpa [h] using hx i : IsOpen (x i)).choose_spec
       · simp only [F, h]
         exact (by simpa [h] using hx i : IsClosed (x i)).choose_spec
  rw [hxeq, piExt_openOfIdeal_closedOfFilter]; exact isOpen_piExtOpen hg F I

/-- The `σ`-extension of a unary covariant order-type monotone operator maps closed elements to
closed elements. -/
theorem isClosed_sigmaExt_unary_pos {ε : Fin 1 → Bool} (hε : ε 0 = true)
    {f : (Fin 1 → L) → L} (hf : IsOrderType ε f)
    {k : CanonicalExtension L} (hk : IsClosed k) :
    IsClosed (sigmaExt ε f fun _ ↦ k) :=
  isClosed_sigmaExt_of_isClosed_isOpen hf fun i ↦ by rw [Fin.eq_zero i, hε]; simpa using hk

/-- The `σ`-extension of a unary contravariant order-type monotone operator maps open elements to
closed elements. -/
theorem isClosed_sigmaExt_unary_neg {ε : Fin 1 → Bool} (hε : ε 0 = false)
    {f : (Fin 1 → L) → L} (hf : IsOrderType ε f)
    {o : CanonicalExtension L} (ho : IsOpen o) :
    IsClosed (sigmaExt ε f fun _ ↦ o) :=
  isClosed_sigmaExt_of_isClosed_isOpen hf fun i ↦ by rw [Fin.eq_zero i, hε]; simpa using ho

/-- The `π`-extension of a unary covariant order-type monotone operator maps open elements to open
elements. -/
theorem isOpen_piExt_unary_pos {ε : Fin 1 → Bool} (hε : ε 0 = true)
    {g : (Fin 1 → L) → L} (hg : IsOrderType ε g)
    {o : CanonicalExtension L} (ho : IsOpen o) :
    IsOpen (piExt ε g fun _ ↦ o) :=
  isOpen_piExt_of_isOpen_isClosed hg fun i ↦ by rw [Fin.eq_zero i, hε]; simpa using ho

/-- The `π`-extension of a unary contravariant order-type monotone operator maps closed elements to
open elements. -/
theorem isOpen_piExt_unary_neg {ε : Fin 1 → Bool} (hε : ε 0 = false)
    {g : (Fin 1 → L) → L} (hg : IsOrderType ε g)
    {k : CanonicalExtension L} (hk : IsClosed k) :
    IsOpen (piExt ε g fun _ ↦ k) :=
  isOpen_piExt_of_isOpen_isClosed hg fun i ↦ by rw [Fin.eq_zero i, hε]; simpa using hk

/-- The `σ`-extension of an `F`-normal operator preserves arbitrary suprema in every covariant
coordinate. -/
theorem sigmaExt_iSup_pos {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsNormalF ε f) {k : Fin n} (hk : ε k = true)
    (v : Fin n → CanonicalExtension L) {ι : Sort*} (s : ι → CanonicalExtension L) :
    sigmaExt ε f (Function.update v k (⨆ j, s j)) =
      ⨆ j, sigmaExt ε f (Function.update v k (s j)) := by
  refine le_antisymm ?_ (iSup_le fun j ↦ sigmaExt_isOrderType ε f _ _ fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp [hk, le_iSup]
    · simp [Function.update_of_ne hik])
  set RHS := ⨆ j, sigmaExt ε f (Function.update v k (s j))
  rw [sigmaExt_le_iff]; intro F I hFI; rw [le_iff_forall_le_isOpen]; rintro _ ⟨K, rfl⟩ hRHS
  let Jset : Set L :=
    {a | ∃ b : Fin n → L, (∀ i ≠ k, if ε i then b i ∈ F i else b i ∈ I i) ∧
      f (Function.update b k a) ∈ K}
  have hJideal : Order.IsIdeal Jset := by
    refine ⟨fun _ _ hle ⟨b, hb, hfb⟩ ↦ ⟨b, hb, K.lower (hf.isOrderType _ _ fun i ↦ ?_) hfb⟩,
      ⟨⊥, fun i ↦ if ε i then ⊤ else ⊥,
        fun i _ ↦ by cases h : ε i <;> simp [h, Order.Ideal.bot_mem, Order.PFilter.top_mem],
        by rw [hf.map_bot_pos hk]; exact Order.Ideal.bot_mem K⟩, ?_⟩
    · by_cases hik : i = k
      · subst hik; simp [hk, hle]
      · simp [Function.update_of_ne hik]
    · rintro a₁ ⟨b₁, hb₁, hfb₁⟩ a₂ ⟨b₂, hb₂, hfb₂⟩
      obtain ⟨hb, hf₁, hf₂⟩ := combine_sigma_witness hf.isOrderType k F I hb₁ hb₂
      refine ⟨a₁ ⊔ a₂, ⟨_, hb, ?_⟩, le_sup_left, le_sup_right⟩
      rw [hf.map_sup_pos hk]
      exact Order.Ideal.sup_mem (K.lower (hf₁ a₁) hfb₁) (K.lower (hf₂ a₂) hfb₂)
  let J : Order.Ideal L := hJideal.toIdeal
  have hsJ : ⨆ j, s j ≤ openOfIdeal J := iSup_le fun j ↦ le_iff_forall_isClosed_le.mpr <| by
    rintro _ ⟨G, rfl⟩ hG
    have hle : sigmaExtClosed ε f (Function.update F k G) I ≤ openOfIdeal K :=
      le_trans (sigmaExtClosed_le_sigmaExt fun i ↦ by
        by_cases hik : i = k
        · subst hik; simp [hk, hG]
        · have hi := hFI i; simpa [Function.update_of_ne hik] using hi)
        ((le_iSup (fun j ↦ sigmaExt ε f (Function.update v k (s j))) j).trans hRHS)
    obtain ⟨b, hb, hfbK⟩ := (sigmaExtClosed_le_openOfIdeal_iff hf.isOrderType _ _ _).mp hle
    exact closedOfFilter_le_openOfIdeal_iff.mpr ⟨b k, by simpa [hk] using hb k,
      ⟨b, fun i hik ↦ by simpa [Function.update_of_ne hik] using hb i, by simpa using hfbK⟩⟩
  have hFk : closedOfFilter (F k) ≤ openOfIdeal J :=
    (by simpa [hk] using hFI k : closedOfFilter (F k) ≤ ⨆ j, s j).trans hsJ
  obtain ⟨a, haFk, ⟨b, hb, hfbK⟩⟩ := closedOfFilter_le_openOfIdeal_iff.mp hFk
  refine (sigmaExtClosed_le_openOfIdeal_iff hf.isOrderType F I K).mpr
    ⟨Function.update b k a, fun i ↦ ?_, hfbK⟩
  by_cases hik : i = k
  · subst hik; simp only [hk, ↓reduceIte, Function.update_self]; exact haFk
  · simpa [Function.update_of_ne hik] using hb i hik

/-- The `σ`-extension of an `F`-normal operator maps arbitrary infima to suprema in every
contravariant coordinate. -/
theorem sigmaExt_iInf_neg {n : ℕ} {ε : Fin n → Bool} {f : (Fin n → L) → L}
    (hf : IsNormalF ε f) {k : Fin n} (hk : ε k = false)
    (v : Fin n → CanonicalExtension L) {ι : Sort*} (s : ι → CanonicalExtension L) :
    sigmaExt ε f (Function.update v k (⨅ j, s j)) =
      ⨆ j, sigmaExt ε f (Function.update v k (s j)) := by
  refine le_antisymm ?_ (iSup_le fun j ↦ sigmaExt_isOrderType ε f _ _ fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp [hk, iInf_le]
    · simp [Function.update_of_ne hik])
  set RHS := ⨆ j, sigmaExt ε f (Function.update v k (s j))
  rw [sigmaExt_le_iff]; intro F I hFI; rw [le_iff_forall_le_isOpen]; rintro _ ⟨K, rfl⟩ hRHS
  let Gset : Set L :=
    {a | ∃ b : Fin n → L, (∀ i ≠ k, if ε i then b i ∈ F i else b i ∈ I i) ∧
      f (Function.update b k a) ∈ K}
  have hGfilt : Order.IsPFilter Gset := Order.IsPFilter.of_def
    ⟨⊤, fun i ↦ if ε i then ⊤ else ⊥,
      fun i _ ↦ by cases h : ε i <;> simp [h, Order.Ideal.bot_mem, Order.PFilter.top_mem],
      by rw [hf.map_top_neg hk]; exact Order.Ideal.bot_mem K⟩
    (by
      rintro a₁ ⟨b₁, hb₁, hfb₁⟩ a₂ ⟨b₂, hb₂, hfb₂⟩
      obtain ⟨hb, hf₁, hf₂⟩ := combine_sigma_witness hf.isOrderType k F I hb₁ hb₂
      refine ⟨a₁ ⊓ a₂, ⟨_, hb, ?_⟩, inf_le_left, inf_le_right⟩
      rw [hf.map_inf_neg hk]
      exact Order.Ideal.sup_mem (K.lower (hf₁ a₁) hfb₁) (K.lower (hf₂ a₂) hfb₂))
    (fun hle ⟨b, hb, hfb⟩ ↦ ⟨b, hb, K.lower (hf.isOrderType _ _ fun i ↦ by
      by_cases hik : i = k
      · subst hik; simp [hk, hle]
      · simp [Function.update_of_ne hik]) hfb⟩)
  let G : Order.PFilter L := hGfilt.toPFilter
  have hGs : closedOfFilter G ≤ ⨅ j, s j := le_iInf fun j ↦ le_iff_forall_le_isOpen.mpr <| by
    rintro _ ⟨J, rfl⟩ hJ
    have hle : sigmaExtClosed ε f F (Function.update I k J) ≤ openOfIdeal K :=
      le_trans (sigmaExtClosed_le_sigmaExt fun i ↦ by
        by_cases hik : i = k
        · subst hik; simp [hk, hJ]
        · have hi := hFI i; simpa [Function.update_of_ne hik] using hi)
        ((le_iSup (fun j ↦ sigmaExt ε f (Function.update v k (s j))) j).trans hRHS)
    obtain ⟨b, hb, hfbK⟩ := (sigmaExtClosed_le_openOfIdeal_iff hf.isOrderType _ _ _).mp hle
    exact closedOfFilter_le_openOfIdeal_iff.mpr ⟨b k,
      ⟨b, fun i hik ↦ by simpa [Function.update_of_ne hik] using hb i, by simpa using hfbK⟩,
      by simpa [hk] using hb k⟩
  have hGIk : closedOfFilter G ≤ openOfIdeal (I k) := hGs.trans (by simpa [hk] using hFI k)
  obtain ⟨a, ⟨b, hb, hfbK⟩, haIk⟩ := closedOfFilter_le_openOfIdeal_iff.mp hGIk
  refine (sigmaExtClosed_le_openOfIdeal_iff hf.isOrderType F I K).mpr
    ⟨Function.update b k a, fun i ↦ ?_, hfbK⟩
  by_cases hik : i = k
  · subst hik; simp only [hk, Bool.false_eq_true, ↓reduceIte, Function.update_self]; exact haIk
  · simpa [Function.update_of_ne hik] using hb i hik

/-- The `π`-extension of a `G`-normal operator preserves arbitrary infima in every covariant
coordinate. -/
theorem piExt_iInf_pos {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsNormalG ε g) {k : Fin n} (hk : ε k = true)
    (v : Fin n → CanonicalExtension L) {ι : Sort*} (s : ι → CanonicalExtension L) :
    piExt ε g (Function.update v k (⨅ j, s j)) =
      ⨅ j, piExt ε g (Function.update v k (s j)) := by
  refine le_antisymm (le_iInf fun j ↦ piExt_isOrderType ε g _ _ fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp [hk, iInf_le]
    · simp [Function.update_of_ne hik]) ?_
  set LHS := ⨅ j, piExt ε g (Function.update v k (s j))
  rw [le_piExt_iff]; intro F I hFI; rw [le_iff_forall_isClosed_le]; rintro _ ⟨K, rfl⟩ hLHS
  let Hset : Set L :=
    {a | ∃ b : Fin n → L, (∀ i ≠ k, if ε i then b i ∈ I i else b i ∈ F i) ∧
      g (Function.update b k a) ∈ K}
  have hHfilt : Order.IsPFilter Hset := Order.IsPFilter.of_def
    ⟨⊤, fun i ↦ if ε i then ⊥ else ⊤,
      fun i _ ↦ by cases h : ε i <;> simp [h, Order.PFilter.top_mem, Order.Ideal.bot_mem],
      by rw [hg.map_top_pos hk]; exact Order.PFilter.top_mem⟩
    (by
      rintro a₁ ⟨b₁, hb₁, hgb₁⟩ a₂ ⟨b₂, hb₂, hgb₂⟩
      obtain ⟨hb, hg₁, hg₂⟩ := combine_pi_witness hg.isOrderType k F I hb₁ hb₂
      refine ⟨a₁ ⊓ a₂, ⟨_, hb, ?_⟩, inf_le_left, inf_le_right⟩
      rw [hg.map_inf_pos hk]
      exact Order.PFilter.inf_mem (K.mem_of_le (hg₁ a₁) hgb₁) (K.mem_of_le (hg₂ a₂) hgb₂))
    (fun hle ⟨b, hb, hgb⟩ ↦ ⟨b, hb, K.mem_of_le (hg.isOrderType _ _ fun i ↦ by
      by_cases hik : i = k
      · subst hik; simp [hk, hle]
      · simp [Function.update_of_ne hik]) hgb⟩)
  let H : Order.PFilter L := hHfilt.toPFilter
  have hHs : closedOfFilter H ≤ ⨅ j, s j := le_iInf fun j ↦ le_iff_forall_le_isOpen.mpr <| by
    rintro _ ⟨J, rfl⟩ hJ
    have hle : closedOfFilter K ≤ piExtOpen ε g F (Function.update I k J) :=
      (hLHS.trans (iInf_le (fun j ↦ piExt ε g (Function.update v k (s j))) j)).trans
        (piExt_le_piExtOpen fun i ↦ by
          by_cases hik : i = k
          · subst hik; simp [hk, hJ]
          · have hi := hFI i; simpa [Function.update_of_ne hik] using hi)
    obtain ⟨b, hb, hgbK⟩ := (closedOfFilter_le_piExtOpen_iff hg.isOrderType _ _ _).mp hle
    exact closedOfFilter_le_openOfIdeal_iff.mpr ⟨b k,
      ⟨b, fun i hik ↦ by simpa [Function.update_of_ne hik] using hb i, by simpa using hgbK⟩,
      by simpa [hk] using hb k⟩
  have hHIk : closedOfFilter H ≤ openOfIdeal (I k) := hHs.trans (by simpa [hk] using hFI k)
  obtain ⟨a, ⟨b, hb, hgbK⟩, haIk⟩ := closedOfFilter_le_openOfIdeal_iff.mp hHIk
  refine (closedOfFilter_le_piExtOpen_iff hg.isOrderType F I K).mpr
    ⟨Function.update b k a, fun i ↦ ?_, hgbK⟩
  by_cases hik : i = k
  · subst hik; simp only [hk, ↓reduceIte, Function.update_self]; exact haIk
  · simpa [Function.update_of_ne hik] using hb i hik

/-- The `π`-extension of a `G`-normal operator maps arbitrary suprema to infima in every
contravariant coordinate. -/
theorem piExt_iSup_neg {n : ℕ} {ε : Fin n → Bool} {g : (Fin n → L) → L}
    (hg : IsNormalG ε g) {k : Fin n} (hk : ε k = false)
    (v : Fin n → CanonicalExtension L) {ι : Sort*} (s : ι → CanonicalExtension L) :
    piExt ε g (Function.update v k (⨆ j, s j)) =
      ⨅ j, piExt ε g (Function.update v k (s j)) := by
  refine le_antisymm (le_iInf fun j ↦ piExt_isOrderType ε g _ _ fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp [hk, le_iSup]
    · simp [Function.update_of_ne hik]) ?_
  set LHS := ⨅ j, piExt ε g (Function.update v k (s j))
  rw [le_piExt_iff]; intro F I hFI; rw [le_iff_forall_isClosed_le]; rintro _ ⟨K, rfl⟩ hLHS
  let Jset : Set L :=
    {a | ∃ b : Fin n → L, (∀ i ≠ k, if ε i then b i ∈ I i else b i ∈ F i) ∧
      g (Function.update b k a) ∈ K}
  have hJideal : Order.IsIdeal Jset := by
    refine ⟨fun _ _ hle ⟨b, hb, hgb⟩ ↦ ⟨b, hb, K.mem_of_le (hg.isOrderType _ _ fun i ↦ ?_) hgb⟩,
      ⟨⊥, fun i ↦ if ε i then ⊥ else ⊤,
        fun i _ ↦ by cases h : ε i <;> simp [h, Order.PFilter.top_mem, Order.Ideal.bot_mem],
        by rw [hg.map_bot_neg hk]; exact Order.PFilter.top_mem⟩, ?_⟩
    · by_cases hik : i = k
      · subst hik; simp [hk, hle]
      · simp [Function.update_of_ne hik]
    · rintro a₁ ⟨b₁, hb₁, hgb₁⟩ a₂ ⟨b₂, hb₂, hgb₂⟩
      obtain ⟨hb, hg₁, hg₂⟩ := combine_pi_witness hg.isOrderType k F I hb₁ hb₂
      refine ⟨a₁ ⊔ a₂, ⟨_, hb, ?_⟩, le_sup_left, le_sup_right⟩
      rw [hg.map_sup_neg hk]
      exact Order.PFilter.inf_mem (K.mem_of_le (hg₁ a₁) hgb₁) (K.mem_of_le (hg₂ a₂) hgb₂)
  let J : Order.Ideal L := hJideal.toIdeal
  have hsJ : ⨆ j, s j ≤ openOfIdeal J := iSup_le fun j ↦ le_iff_forall_isClosed_le.mpr <| by
    rintro _ ⟨G, rfl⟩ hG
    have hle : closedOfFilter K ≤ piExtOpen ε g (Function.update F k G) I :=
      (hLHS.trans (iInf_le (fun j ↦ piExt ε g (Function.update v k (s j))) j)).trans
        (piExt_le_piExtOpen fun i ↦ by
          by_cases hik : i = k
          · subst hik; simp [hk, hG]
          · have hi := hFI i; simpa [Function.update_of_ne hik] using hi)
    obtain ⟨b, hb, hgbK⟩ := (closedOfFilter_le_piExtOpen_iff hg.isOrderType _ _ _).mp hle
    exact closedOfFilter_le_openOfIdeal_iff.mpr ⟨b k, by simpa [hk] using hb k,
      ⟨b, fun i hik ↦ by simpa [Function.update_of_ne hik] using hb i, by simpa using hgbK⟩⟩
  have hFkJ : closedOfFilter (F k) ≤ openOfIdeal J :=
    (by simpa [hk] using hFI k : closedOfFilter (F k) ≤ ⨆ j, s j).trans hsJ
  obtain ⟨a, haFk, ⟨b, hb, hgbK⟩⟩ := closedOfFilter_le_openOfIdeal_iff.mp hFkJ
  refine (closedOfFilter_le_piExtOpen_iff hg.isOrderType F I K).mpr
    ⟨Function.update b k a, fun i ↦ ?_, hgbK⟩
  by_cases hik : i = k
  · subst hik; simp only [hk, Bool.false_eq_true, ↓reduceIte, Function.update_self]; exact haFk
  · simpa [Function.update_of_ne hik] using hb i hik

end BoundedLatticeOps

end Order.CanonicalExtension
