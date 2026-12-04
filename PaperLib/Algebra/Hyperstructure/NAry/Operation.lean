module

public import PaperLib.Algebra.Hyperstructure.NAry.Tuple
public import Mathlib.Data.Set.Lattice.Bounded

/-!
# $n$-ary Single-Valued Operations and $m$-ary Set-Valued Hyperoperations

This module develops the general calculus for $n$-ary single-valued operations (`NAryOp`) and
$m$-ary set-valued hyperoperations (`NAryHyperop`), following Davvaz--Vougiouklis and
Mirvakili--Davvaz:

1. **`NAryOp`**: setwise lifting (`liftSet`), single-slot lifting (`liftSlot`), Dörnte $n$-ary
   associativity (`IsAssoc`), commutativity (`IsComm`), scalar identity (`IsScalarId`),
   absorbing zero (`IsZero`) with uniqueness for `2 ≤ n`, commutative zero-slot reduction, and
   left-nested iteration (`iter`).
2. **`NAryHyperop`**: setwise lifting (`liftSet`), single-slot lifting (`liftSlot`), nested
   associativity evaluation (`assocEval`), totality (`IsTotal`), associativity (`IsAssoc`),
   commutativity (`IsComm`), reproductivity (`IsReproductive`), scalar identity (`IsScalarId`),
   full-slot distributivity (`IsDistributive`), setwise lifting laws, and left-nested iteration
   (`iter`).

## Main declarations
- `NAryOp.liftSet`, `NAryOp.liftSlot`, `NAryOp.IsAssoc`, `NAryOp.IsComm`, `NAryOp.IsScalarId`,
  `NAryOp.IsZero`, `NAryOp.IsZero.unique`, `NAryOp.IsComm.isScalarId_of_zero_slot`,
  `NAryOp.IsComm.isZero_of_zero_slot`, `NAryOp.iter`: predicates, liftings, and iteration for
  $n$-ary operations.
- `NAryHyperop.liftSet`, `NAryHyperop.liftSlot`, `NAryHyperop.assocEval`, `NAryHyperop.IsTotal`,
  `NAryHyperop.IsAssoc`, `NAryHyperop.IsComm`, `NAryHyperop.IsReproductive`,
  `NAryHyperop.IsScalarId`, `NAryHyperop.IsDistributive`, `NAryHyperop.IsAssoc.liftSet_assoc`,
  `NAryHyperop.IsComm.liftSet_comp_perm`, `NAryHyperop.IsDistributive.liftSlot_liftSet`,
  `NAryHyperop.iter`: predicates, liftings, setwise calculus, and iteration for $m$-ary
  hyperoperations.
-/

public section

/-! ### Section 1: $n$-ary Single-Valued Operations (`NAryOp`) -/

namespace NAryOp
variable {R : Type*} {n : ℕ}

/-- Pointwise setwise lifting `g(A_0, …, A_{n-1}) = {g(x) | ∀ i, x_i ∈ A_i}` of an `n`-ary
operation `g : (Fin n → R) → R`. -/
def liftSet (g : (Fin n → R) → R) (A : Fin n → Set R) : Set R :=
  g '' {x | ∀ i, x i ∈ A i}

/-- Definitional unfolding of `NAryOp.liftSet`. -/
lemma liftSet_def (g : (Fin n → R) → R) (A : Fin n → Set R) :
    liftSet g A = g '' {x | ∀ i, x i ∈ A i} := by rfl

@[simp, grind =] lemma mem_liftSet_iff {g : (Fin n → R) → R} {A : Fin n → Set R} {z : R} :
    z ∈ liftSet g A ↔ ∃ x : Fin n → R, (∀ i, x i ∈ A i) ∧ g x = z := by exact Iff.rfl

/-- Setwise lifting of an `n`-ary operation is coordinatewise monotone. -/
lemma liftSet_mono {g : (Fin n → R) → R} {A B : Fin n → Set R} (h : ∀ i, A i ⊆ B i) :
    liftSet g A ⊆ liftSet g B := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, fun i ↦ h i (hx i), rfl⟩

@[simp] lemma liftSet_singleton (g : (Fin n → R) → R) (x : Fin n → R) :
    liftSet g (fun i ↦ {x i}) = {g x} := by
  ext z; simp only [mem_liftSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨y, hy, hgz⟩ ↦ by rw [← hgz]; congr 1; funext i; exact hy i,
    fun h ↦ ⟨x, fun _ ↦ rfl, h.symm⟩⟩

/-- Single-slot set lifting `g(a_0, …, a_{i-1}, S, a_{i+1}, …, a_{n-1})` of an `n`-ary operation
`g` at coordinate `i`. -/
def liftSlot (g : (Fin n → R) → R) (i : Fin n) (a : Fin n → R) (S : Set R) : Set R :=
  (fun y ↦ g (Function.update a i y)) '' S

/-- Definitional unfolding of `NAryOp.liftSlot`. -/
lemma liftSlot_def (g : (Fin n → R) → R) (i : Fin n) (a : Fin n → R) (S : Set R) :
    liftSlot g i a S = (fun y ↦ g (Function.update a i y)) '' S := by rfl

@[simp, grind =] lemma mem_liftSlot_iff {g : (Fin n → R) → R} {i : Fin n} {a : Fin n → R}
    {S : Set R} {z : R} :
    z ∈ liftSlot g i a S ↔ ∃ y ∈ S, g (Function.update a i y) = z := by exact Iff.rfl

@[simp] lemma liftSlot_empty (g : (Fin n → R) → R) (i : Fin n) (a : Fin n → R) :
    liftSlot g i a ∅ = ∅ := by
  simp [liftSlot_def]

@[simp] lemma liftSlot_singleton (g : (Fin n → R) → R) (i : Fin n) (a : Fin n → R) (y : R) :
    liftSlot g i a {y} = {g (Function.update a i y)} := by
  simp [liftSlot_def]

/-- Single-slot lifting of an `n`-ary operation is monotone in the set argument. -/
lemma liftSlot_mono {g : (Fin n → R) → R} {i : Fin n} {a : Fin n → R} {S T : Set R} (h : S ⊆ T) :
    liftSlot g i a S ⊆ liftSlot g i a T :=
  Set.image_mono h

/-- Single-slot lifting of an `n`-ary operation distributes over binary set unions. -/
lemma liftSlot_union (g : (Fin n → R) → R) (i : Fin n) (a : Fin n → R) (S T : Set R) :
    liftSlot g i a (S ∪ T) = liftSlot g i a S ∪ liftSlot g i a T :=
  Set.image_union _ S T

/-- Associativity (Dörnte $n$-ary associativity) of an `n`-ary operation `g`: all placements of
an inner evaluation window inside a `(2n - 1)`-tuple produce the same result. -/
def IsAssoc (g : (Fin n → R) → R) : Prop :=
  ∀ (x : Fin (2 * n - 1) → R) (i j : Fin n),
    g (NAryTuple.outerTuple x i (g (NAryTuple.innerSlice x i))) =
      g (NAryTuple.outerTuple x j (g (NAryTuple.innerSlice x j)))

/-- Definitional unfolding of `NAryOp.IsAssoc`. -/
lemma isAssoc_def (g : (Fin n → R) → R) :
    IsAssoc g = ∀ (x : Fin (2 * n - 1) → R) (i j : Fin n),
      g (NAryTuple.outerTuple x i (g (NAryTuple.innerSlice x i))) =
        g (NAryTuple.outerTuple x j (g (NAryTuple.innerSlice x j))) := by rfl

@[grind =] lemma isAssoc_iff {g : (Fin n → R) → R} :
    IsAssoc g ↔ ∀ (x : Fin (2 * n - 1) → R) (i j : Fin n),
      g (NAryTuple.outerTuple x i (g (NAryTuple.innerSlice x i))) =
        g (NAryTuple.outerTuple x j (g (NAryTuple.innerSlice x j))) := by exact Iff.rfl

/-- Commutativity (full permutation invariance) of an `n`-ary operation `g`. -/
def IsComm (g : (Fin n → R) → R) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → R), g (x ∘ σ) = g x

/-- Definitional unfolding of `NAryOp.IsComm`. -/
lemma isComm_def (g : (Fin n → R) → R) :
    IsComm g = ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → R), g (x ∘ σ) = g x := by rfl

@[grind =] lemma isComm_iff {g : (Fin n → R) → R} :
    IsComm g ↔ ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → R), g (x ∘ σ) = g x := by exact Iff.rfl

/-- Scalar identity predicate for an `n`-ary operation `g`: placing `x` in any slot `i` with `e`
in all remaining slots returns `x`. -/
def IsScalarId (g : (Fin n → R) → R) (e : R) : Prop :=
  ∀ (i : Fin n) (x : R), g (Function.update (fun _ ↦ e) i x) = x

/-- Definitional unfolding of `NAryOp.IsScalarId`. -/
lemma isScalarId_def (g : (Fin n → R) → R) (e : R) :
    IsScalarId g e = ∀ (i : Fin n) (x : R), g (Function.update (fun _ ↦ e) i x) = x := by rfl

@[grind =] lemma isScalarId_iff {g : (Fin n → R) → R} {e : R} :
    IsScalarId g e ↔ ∀ (i : Fin n) (x : R), g (Function.update (fun _ ↦ e) i x) = x := by
  exact Iff.rfl

/-- Evaluating an `n`-ary operation with `1 ≤ n` at the constant tuple of a scalar identity `e`
returns `e`. -/
theorem IsScalarId.const {g : (Fin n → R) → R} {e : R} (hn : 1 ≤ n) (he : IsScalarId g e) :
    g (fun _ ↦ e) = e := by
  simpa using he ⟨0, by omega⟩ e

/-- Absorbing zero predicate for an `n`-ary operation `g`: placing `z` in any slot `i` yields `z`
regardless of the remaining coordinates. -/
def IsZero (g : (Fin n → R) → R) (z : R) : Prop :=
  ∀ (i : Fin n) (x : Fin n → R), g (Function.update x i z) = z

/-- Definitional unfolding of `NAryOp.IsZero`. -/
lemma isZero_def (g : (Fin n → R) → R) (z : R) :
    IsZero g z = ∀ (i : Fin n) (x : Fin n → R), g (Function.update x i z) = z := by rfl

@[grind =] lemma isZero_iff {g : (Fin n → R) → R} {z : R} :
    IsZero g z ↔ ∀ (i : Fin n) (x : Fin n → R), g (Function.update x i z) = z := by exact Iff.rfl

/-- Evaluating an `n`-ary operation with `1 ≤ n` at the constant tuple of an absorbing zero `z`
returns `z`. -/
theorem IsZero.const {g : (Fin n → R) → R} {z : R} (hn : 1 ≤ n) (hz : IsZero g z) :
    g (fun _ ↦ z) = z := by
  simpa using hz ⟨0, by omega⟩ (fun _ ↦ z)

/-- Uniqueness of an absorbing zero element for any `n`-ary operation with `2 ≤ n`. -/
theorem IsZero.unique {g : (Fin n → R) → R} {z₁ z₂ : R} (hn : 2 ≤ n) (h₁ : IsZero g z₁)
    (h₂ : IsZero g z₂) : z₁ = z₂ := by
  let v : Fin n → R := Function.update (fun _ ↦ z₂) ⟨0, by omega⟩ z₁
  have hv₁ : g v = z₁ := h₁ ⟨0, by omega⟩ (fun _ ↦ z₂)
  have hv₂_eq : Function.update v ⟨1, by omega⟩ z₂ = v := by
    funext k
    by_cases hk : k = ⟨1, by omega⟩
    · subst hk
      have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      simp [v, hne]
    · simp [hk]
  have hv₂ : g v = z₂ := by rw [← hv₂_eq]; exact h₂ ⟨1, by omega⟩ v
  exact hv₁.symm.trans hv₂

private lemma update_comp_swap {α : Type*} {m : ℕ} (a : Fin m → α) (i j : Fin m) (y : α) :
    Function.update a j y ∘ Equiv.swap i j = Function.update (a ∘ Equiv.swap i j) i y := by
  funext k; simp only [Function.comp_apply]
  by_cases hki : k = i
  · subst hki; simp
  · have hne : Equiv.swap i j k ≠ j := by
      intro h
      exact hki ((Equiv.swap i j).injective (h.trans (Equiv.swap_apply_left i j).symm))
    simp [hki, hne]

/-- Under commutativity of `g` (with `1 ≤ n`), checking the scalar identity law at slot `0`
suffices for all slots. -/
theorem IsComm.isScalarId_of_zero_slot {g : (Fin n → R) → R} {e : R} (hc : IsComm g) (hn : 1 ≤ n)
    (h0 : ∀ x : R, g (Function.update (fun _ ↦ e) ⟨0, by omega⟩ x) = x) : IsScalarId g e := by
  intro i x
  let i₀ : Fin n := ⟨0, by omega⟩
  rw [← hc (Equiv.swap i₀ i), update_comp_swap]
  exact h0 x

/-- Under commutativity of `g` (with `1 ≤ n`), checking the absorbing zero law at slot `0`
suffices for all slots. -/
theorem IsComm.isZero_of_zero_slot {g : (Fin n → R) → R} {z : R} (hc : IsComm g) (hn : 1 ≤ n)
    (h0 : ∀ x : Fin n → R, g (Function.update x ⟨0, by omega⟩ z) = z) : IsZero g z := by
  intro i x
  let i₀ : Fin n := ⟨0, by omega⟩
  rw [← hc (Equiv.swap i₀ i), update_comp_swap]
  exact h0 (x ∘ Equiv.swap i₀ i)

/-- Left-nested `l`-fold iteration of an `n`-ary operation `g` on a tuple of length
`l * (n - 1) + 1`. -/
def iter (g : (Fin n → R) → R) : (l : ℕ) → (Fin (l * (n - 1) + 1) → R) → R
  | 0, x => x ⟨0, by omega⟩
  | l + 1, x =>
      g (fun k ↦
        if k.1 = 0 then
          iter g l (fun j ↦ x ⟨j.1, by
            have hle : l * (n - 1) ≤ (l + 1) * (n - 1) :=
              Nat.mul_le_mul_right (n - 1) (Nat.le_succ l)
            omega⟩)
        else
          x ⟨l * (n - 1) + k.1, by
            have hmul : (l + 1) * (n - 1) = l * (n - 1) + (n - 1) := Nat.succ_mul l (n - 1)
            have hkn : k.1 ≤ n - 1 := Nat.le_pred_of_lt k.isLt
            omega⟩)

@[simp] lemma iter_zero (g : (Fin n → R) → R) (x : Fin (0 * (n - 1) + 1) → R) :
    iter g 0 x = x ⟨0, by omega⟩ := by rfl

@[simp] lemma iter_succ (g : (Fin n → R) → R) (l : ℕ) (x : Fin ((l + 1) * (n - 1) + 1) → R) :
    iter g (l + 1) x =
      g (fun k ↦
        if k.1 = 0 then
          iter g l (fun j ↦ x ⟨j.1, by
            have hle : l * (n - 1) ≤ (l + 1) * (n - 1) :=
              Nat.mul_le_mul_right (n - 1) (Nat.le_succ l)
            omega⟩)
        else
          x ⟨l * (n - 1) + k.1, by
            have hmul : (l + 1) * (n - 1) = l * (n - 1) + (n - 1) := Nat.succ_mul l (n - 1)
            have hkn : k.1 ≤ n - 1 := Nat.le_pred_of_lt k.isLt
            omega⟩) := by rfl

/-- Single-step iteration (`l = 1`) recovers a single application of `g`. -/
lemma iter_one (g : (Fin n → R) → R) (x : Fin (1 * (n - 1) + 1) → R) :
    iter g 1 x = g (fun k ↦ x ⟨k.1, by omega⟩) := by
  simp only [iter_succ, iter_zero]
  congr 1; funext k
  by_cases hk : k.1 = 0
  · simp [hk]
  · simp [hk]

end NAryOp

/-! ### Section 2: $m$-ary Set-Valued Hyperoperations (`NAryHyperop`) -/

namespace NAryHyperop
variable {H R : Type*} {m n : ℕ}

/-- Pointwise setwise lifting `f(A_0, …, A_{m-1}) = ⋃ {f(x) | ∀ i, x_i ∈ A_i}` of an `m`-ary
hyperoperation `f : (Fin m → H) → Set H`. -/
def liftSet (f : (Fin m → H) → Set H) (A : Fin m → Set H) : Set H :=
  ⋃ x : Fin m → H, ⋃ (_ : ∀ i, x i ∈ A i), f x

/-- Definitional unfolding of `NAryHyperop.liftSet`. -/
lemma liftSet_def (f : (Fin m → H) → Set H) (A : Fin m → Set H) :
    liftSet f A = ⋃ x : Fin m → H, ⋃ (_ : ∀ i, x i ∈ A i), f x := by rfl

@[simp, grind =] lemma mem_liftSet_iff {f : (Fin m → H) → Set H} {A : Fin m → Set H} {z : H} :
    z ∈ liftSet f A ↔ ∃ x : Fin m → H, (∀ i, x i ∈ A i) ∧ z ∈ f x := by
  simp [liftSet_def]

@[simp] lemma liftSet_singleton (f : (Fin m → H) → Set H) (x : Fin m → H) :
    liftSet f (fun i ↦ {x i}) = f x := by
  ext z; simp only [mem_liftSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨y, hy, hzy⟩ ↦ by convert hzy using 2; funext i; exact (hy i).symm,
    fun hz ↦ ⟨x, fun _ ↦ rfl, hz⟩⟩

/-- Setwise lifting of an `m`-ary hyperoperation is coordinatewise monotone. -/
lemma liftSet_mono {f : (Fin m → H) → Set H} {A B : Fin m → Set H} (h : ∀ i, A i ⊆ B i) :
    liftSet f A ⊆ liftSet f B := fun _ hz ↦ by
  rcases mem_liftSet_iff.mp hz with ⟨x, hx, hzx⟩
  exact mem_liftSet_iff.mpr ⟨x, fun i ↦ h i (hx i), hzx⟩

/-- Single-slot set lifting `f(a_0, …, a_{i-1}, S, a_{i+1}, …, a_{m-1})` of an `m`-ary
hyperoperation `f` at coordinate `i`. -/
def liftSlot (f : (Fin m → H) → Set H) (i : Fin m) (a : Fin m → H) (S : Set H) : Set H :=
  ⋃ y ∈ S, f (Function.update a i y)

/-- Definitional unfolding of `NAryHyperop.liftSlot`. -/
lemma liftSlot_def (f : (Fin m → H) → Set H) (i : Fin m) (a : Fin m → H) (S : Set H) :
    liftSlot f i a S = ⋃ y ∈ S, f (Function.update a i y) := by rfl

@[simp, grind =] lemma mem_liftSlot_iff {f : (Fin m → H) → Set H} {i : Fin m} {a : Fin m → H}
    {S : Set H} {z : H} :
    z ∈ liftSlot f i a S ↔ ∃ y ∈ S, z ∈ f (Function.update a i y) := by
  simp [liftSlot_def]

@[simp] lemma liftSlot_empty (f : (Fin m → H) → Set H) (i : Fin m) (a : Fin m → H) :
    liftSlot f i a ∅ = ∅ := by
  simp [liftSlot_def]

@[simp] lemma liftSlot_singleton (f : (Fin m → H) → Set H) (i : Fin m) (a : Fin m → H) (y : H) :
    liftSlot f i a {y} = f (Function.update a i y) := by
  simp [liftSlot_def]

/-- Single-slot lifting of an `m`-ary hyperoperation is monotone in the set argument. -/
lemma liftSlot_mono {f : (Fin m → H) → Set H} {i : Fin m} {a : Fin m → H} {S T : Set H}
    (h : S ⊆ T) : liftSlot f i a S ⊆ liftSlot f i a T := fun _ hz ↦ by
  rcases mem_liftSlot_iff.mp hz with ⟨y, hy, hzy⟩
  exact mem_liftSlot_iff.mpr ⟨y, h hy, hzy⟩

/-- Single-slot lifting of an `m`-ary hyperoperation distributes over binary set unions. -/
lemma liftSlot_union (f : (Fin m → H) → Set H) (i : Fin m) (a : Fin m → H) (S T : Set H) :
    liftSlot f i a (S ∪ T) = liftSlot f i a S ∪ liftSlot f i a T := by
  ext z; simp only [mem_liftSlot_iff, Set.mem_union]
  exact ⟨fun ⟨y, hy, hz⟩ ↦ hy.elim (fun h ↦ .inl ⟨y, h, hz⟩) (fun h ↦ .inr ⟨y, h, hz⟩),
    fun h ↦ h.elim (fun ⟨y, hy, hz⟩ ↦ ⟨y, .inl hy, hz⟩) (fun ⟨y, hy, hz⟩ ↦ ⟨y, .inr hy, hz⟩)⟩

/-- Updating a singleton-valued family of sets at slot `i` by `S` reduces `liftSet` to
`liftSlot`. -/
lemma liftSet_update_singleton (f : (Fin m → H) → Set H) (i : Fin m) (a : Fin m → H)
    (S : Set H) : liftSet f (Function.update (fun j ↦ {a j}) i S) = liftSlot f i a S := by
  ext z; simp only [mem_liftSet_iff, mem_liftSlot_iff]; constructor
  · rintro ⟨x, hx, hzx⟩
    have hxi : x i ∈ S := by simpa using hx i
    refine ⟨x i, hxi, ?_⟩
    have hx_eq : Function.update a i (x i) = x := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · have hjx : x j ∈ ({a j} : Set H) := by simpa [hj] using hx j
        simp [hj, Set.mem_singleton_iff.mp hjx]
    rwa [hx_eq]
  · rintro ⟨y, hy, hzy⟩
    refine ⟨Function.update a i y, fun j ↦ ?_, hzy⟩
    by_cases hj : j = i
    · subst hj; simpa
    · simp [hj]

/-- Nested associativity evaluation
`f(x_0, …, x_{i-1}, f(x_i, …, x_{i+m-1}), x_{i+m}, …, x_{2m-2})` at window position `i : Fin m`. -/
def assocEval (f : (Fin m → H) → Set H) (x : Fin (2 * m - 1) → H) (i : Fin m) : Set H :=
  ⋃ y ∈ f (NAryTuple.innerSlice x i), f (NAryTuple.outerTuple x i y)

/-- Definitional unfolding of `NAryHyperop.assocEval`. -/
lemma assocEval_def (f : (Fin m → H) → Set H) (x : Fin (2 * m - 1) → H) (i : Fin m) :
    assocEval f x i = ⋃ y ∈ f (NAryTuple.innerSlice x i), f (NAryTuple.outerTuple x i y) := by rfl

@[simp, grind =] lemma mem_assocEval_iff {f : (Fin m → H) → Set H} {x : Fin (2 * m - 1) → H}
    {i : Fin m} {z : H} :
    z ∈ assocEval f x i ↔
      ∃ y ∈ f (NAryTuple.innerSlice x i), z ∈ f (NAryTuple.outerTuple x i y) := by
  simp [assocEval_def]

/-- Totality of an `m`-ary hyperoperation: every hyperproduct `f x` is nonempty. -/
def IsTotal (f : (Fin m → H) → Set H) : Prop := ∀ x : Fin m → H, (f x).Nonempty

/-- Definitional unfolding of `NAryHyperop.IsTotal`. -/
lemma isTotal_def (f : (Fin m → H) → Set H) : IsTotal f = ∀ x : Fin m → H, (f x).Nonempty := by rfl

@[grind =] lemma isTotal_iff {f : (Fin m → H) → Set H} :
    IsTotal f ↔ ∀ x : Fin m → H, (f x).Nonempty := by exact Iff.rfl

/-- Associativity of an `m`-ary hyperoperation: all window placements `i, j : Fin m` in a
`(2m - 1)`-tuple yield the same nested hyperproduct set `assocEval f x i`. -/
def IsAssoc (f : (Fin m → H) → Set H) : Prop :=
  ∀ (x : Fin (2 * m - 1) → H) (i j : Fin m), assocEval f x i = assocEval f x j

/-- Definitional unfolding of `NAryHyperop.IsAssoc`. -/
lemma isAssoc_def (f : (Fin m → H) → Set H) :
    IsAssoc f =
      ∀ (x : Fin (2 * m - 1) → H) (i j : Fin m), assocEval f x i = assocEval f x j := by rfl

@[grind =] lemma isAssoc_iff {f : (Fin m → H) → Set H} :
    IsAssoc f ↔
      ∀ (x : Fin (2 * m - 1) → H) (i j : Fin m), assocEval f x i = assocEval f x j := by
  exact Iff.rfl

private lemma liftSet_assoc_subset {f : (Fin m → H) → Set H} (ha : IsAssoc f)
    (A : Fin (2 * m - 1) → Set H) (i j : Fin m) :
    liftSet f (NAryTuple.outerTuple A i (liftSet f (NAryTuple.innerSlice A i))) ⊆
      liftSet f (NAryTuple.outerTuple A j (liftSet f (NAryTuple.innerSlice A j))) := by
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun hm0 ↦ by subst hm0; exact Fin.elim0 i)
  intro z hz
  rcases mem_liftSet_iff.mp hz with ⟨u, hu, hzu⟩
  have hui : u i ∈ liftSet f (NAryTuple.innerSlice A i) := by
    simpa [NAryTuple.outerTuple_self] using hu i
  rcases mem_liftSet_iff.mp hui with ⟨v, hv, huv⟩
  let x : Fin (2 * m - 1) → H := fun t ↦
    if h₁ : t.1 < i.1 then u ⟨t.1, by omega⟩
    else if h₂ : t.1 < i.1 + m then v ⟨t.1 - i.1, by omega⟩
    else u ⟨t.1 - m + 1, by omega⟩
  have hxA : ∀ t, x t ∈ A t := fun t ↦ by
    by_cases h₁ : t.1 < i.1
    · have hu' := hu ⟨t.1, by omega⟩
      have hlt : (⟨t.1, by omega⟩ : Fin m).1 < i.1 := h₁
      rw [NAryTuple.outerTuple_of_lt A i _ hlt] at hu'
      simpa [x, h₁] using hu'
    · by_cases h₂ : t.1 < i.1 + m
      · have hvt : v ⟨t.1 - i.1, by omega⟩ ∈ A ⟨i.1 + (t.1 - i.1), by omega⟩ := by
          simpa [NAryTuple.innerSlice_apply] using hv ⟨t.1 - i.1, by omega⟩
        have ht_eq : (⟨i.1 + (t.1 - i.1), by omega⟩ : Fin (2 * m - 1)) = t :=
          Fin.ext (by simp; omega)
        rw [ht_eq] at hvt
        simpa [x, h₁, h₂] using hvt
      · have hgt : i.1 < (⟨t.1 - m + 1, by omega⟩ : Fin m).1 := by simp; omega
        have hut := hu ⟨t.1 - m + 1, by omega⟩
        rw [NAryTuple.outerTuple_of_gt A i _ hgt] at hut
        have ht_eq : (⟨t.1 - m + 1 + m - 1, by omega⟩ : Fin (2 * m - 1)) = t :=
          Fin.ext (by simp; omega)
        rw [ht_eq] at hut
        simpa [x, h₁, h₂] using hut
  have hinner : NAryTuple.innerSlice x i = v := by
    funext k
    have h1 : ¬i.1 + k.1 < i.1 := by omega
    have h2 : i.1 + k.1 < i.1 + m := by omega
    simp only [NAryTuple.innerSlice_apply, x, h1, h2, ↓reduceDIte]
    congr 1; exact Fin.ext (by simp)
  have houter : NAryTuple.outerTuple x i (u i) = u := by
    funext k
    by_cases h₁ : k.1 < i.1
    · simp [NAryTuple.outerTuple_of_lt, h₁, x]
    · by_cases h₂ : k.1 = i.1
      · rw [show k = i from Fin.ext h₂]; simp
      · have hgt : i.1 < k.1 := by omega
        have hn1 : ¬k.1 + m - 1 < i.1 := by omega
        have hn2 : ¬k.1 + m - 1 < i.1 + m := by omega
        simp only [NAryTuple.outerTuple_of_gt _ _ _ hgt, x, hn1, hn2, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp; omega)
  have hzi : z ∈ assocEval f x i :=
    mem_assocEval_iff.mpr ⟨u i, hinner.symm ▸ huv, houter.symm ▸ hzu⟩
  rw [ha x i j, mem_assocEval_iff] at hzi
  rcases hzi with ⟨y, hy, hzy⟩
  refine mem_liftSet_iff.mpr ⟨NAryTuple.outerTuple x j y, fun k ↦ ?_, hzy⟩
  by_cases h₁ : k.1 < j.1
  · simpa [NAryTuple.outerTuple_of_lt _ j _ h₁] using hxA ⟨k.1, by omega⟩
  · by_cases h₂ : k.1 = j.1
    · rw [show k = j from Fin.ext h₂]
      simpa using mem_liftSet_iff.mpr
        ⟨NAryTuple.innerSlice x j, fun l ↦ by simpa [NAryTuple.innerSlice_apply] using hxA _, hy⟩
    · have hgt : j.1 < k.1 := by omega
      simpa [NAryTuple.outerTuple_of_gt _ j _ hgt] using hxA ⟨k.1 + m - 1, by omega⟩

/-- Pointwise associativity of an `m`-ary hyperoperation lifts to setwise associativity on
`Fin (2 * m - 1) → Set H`. -/
theorem IsAssoc.liftSet_assoc {f : (Fin m → H) → Set H} (ha : IsAssoc f)
    (A : Fin (2 * m - 1) → Set H) (i j : Fin m) :
    liftSet f (NAryTuple.outerTuple A i (liftSet f (NAryTuple.innerSlice A i))) =
      liftSet f (NAryTuple.outerTuple A j (liftSet f (NAryTuple.innerSlice A j))) :=
  Set.Subset.antisymm (liftSet_assoc_subset ha A i j) (liftSet_assoc_subset ha A j i)

/-- Commutativity (full permutation invariance) of an `m`-ary hyperoperation `f`. -/
def IsComm (f : (Fin m → H) → Set H) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → H), f (x ∘ σ) = f x

/-- Definitional unfolding of `NAryHyperop.IsComm`. -/
lemma isComm_def (f : (Fin m → H) → Set H) :
    IsComm f = ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → H), f (x ∘ σ) = f x := by rfl

@[grind =] lemma isComm_iff {f : (Fin m → H) → Set H} :
    IsComm f ↔ ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → H), f (x ∘ σ) = f x := by exact Iff.rfl

/-- Commutativity of an `m`-ary hyperoperation lifts to permutation invariance of `liftSet`. -/
theorem IsComm.liftSet_comp_perm {f : (Fin m → H) → Set H} (hc : IsComm f)
    (σ : Equiv.Perm (Fin m)) (A : Fin m → Set H) : liftSet f (A ∘ σ) = liftSet f A := by
  ext z; simp only [mem_liftSet_iff, Function.comp_apply]; constructor
  · rintro ⟨x, hx, hzx⟩
    refine ⟨x ∘ σ.symm, fun j ↦ by simpa using hx (σ.symm j), ?_⟩
    have hcomp : (x ∘ σ.symm) ∘ σ = x := by funext i; simp
    rwa [← hc σ (x ∘ σ.symm), hcomp]
  · rintro ⟨x, hx, hzx⟩
    exact ⟨x ∘ σ, fun i ↦ hx (σ i), (hc σ x).symm ▸ hzx⟩

/-- Reproductivity of an `m`-ary hyperoperation: every equation `b ∈ f(a_0, …, x, …, a_{m-1})`
with unknown `x` in any slot `i` has a solution `x : H`. -/
def IsReproductive (f : (Fin m → H) → Set H) : Prop :=
  ∀ (i : Fin m) (a : Fin m → H) (b : H), ∃ x : H, b ∈ f (Function.update a i x)

/-- Definitional unfolding of `NAryHyperop.IsReproductive`. -/
lemma isReproductive_def (f : (Fin m → H) → Set H) :
    IsReproductive f =
      ∀ (i : Fin m) (a : Fin m → H) (b : H), ∃ x : H, b ∈ f (Function.update a i x) := by rfl

@[grind =] lemma isReproductive_iff {f : (Fin m → H) → Set H} :
    IsReproductive f ↔
      ∀ (i : Fin m) (a : Fin m → H) (b : H), ∃ x : H, b ∈ f (Function.update a i x) := by
  exact Iff.rfl

/-- Characterization of `NAryHyperop.IsReproductive` by `liftSlot f i a Set.univ = Set.univ`. -/
theorem isReproductive_iff_liftSlot_univ {f : (Fin m → H) → Set H} :
    IsReproductive f ↔ ∀ (i : Fin m) (a : Fin m → H), liftSlot f i a Set.univ = Set.univ := by
  simp only [isReproductive_iff, Set.eq_univ_iff_forall, mem_liftSlot_iff, Set.mem_univ, true_and]

/-- Scalar identity predicate for an `m`-ary hyperoperation `f`: placing `x` in any slot `i`
with `e` in all remaining slots produces `{x}`. -/
def IsScalarId (f : (Fin m → H) → Set H) (e : H) : Prop :=
  ∀ (i : Fin m) (x : H), f (Function.update (fun _ ↦ e) i x) = {x}

/-- Definitional unfolding of `NAryHyperop.IsScalarId`. -/
lemma isScalarId_def (f : (Fin m → H) → Set H) (e : H) :
    IsScalarId f e = ∀ (i : Fin m) (x : H), f (Function.update (fun _ ↦ e) i x) = {x} := by rfl

@[grind =] lemma isScalarId_iff {f : (Fin m → H) → Set H} {e : H} :
    IsScalarId f e ↔ ∀ (i : Fin m) (x : H), f (Function.update (fun _ ↦ e) i x) = {x} := by
  exact Iff.rfl

/-- Evaluating an `m`-ary hyperoperation with `1 ≤ m` at the constant tuple of a scalar identity
`e` returns `{e}`. -/
theorem IsScalarId.const {f : (Fin m → H) → Set H} {e : H} (hm : 1 ≤ m) (he : IsScalarId f e) :
    f (fun _ ↦ e) = {e} := by
  simpa using he ⟨0, by omega⟩ e

private lemma update_comp_swap {α : Type*} {k : ℕ} (a : Fin k → α) (i j : Fin k) (y : α) :
    Function.update a j y ∘ Equiv.swap i j = Function.update (a ∘ Equiv.swap i j) i y := by
  funext t; simp only [Function.comp_apply]
  by_cases hti : t = i
  · subst hti; simp
  · have hne : Equiv.swap i j t ≠ j := by
      intro h
      exact hti ((Equiv.swap i j).injective (h.trans (Equiv.swap_apply_left i j).symm))
    simp [hti, hne]

/-- Under commutativity of `f` (with `1 ≤ m`), checking the scalar identity law at slot `0`
suffices for all slots. -/
theorem IsComm.isScalarId_of_zero_slot {f : (Fin m → H) → Set H} {e : H} (hc : IsComm f)
    (hm : 1 ≤ m) (h0 : ∀ x : H, f (Function.update (fun _ ↦ e) ⟨0, by omega⟩ x) = {x}) :
    IsScalarId f e := by
  intro i x
  let i₀ : Fin m := ⟨0, by omega⟩
  rw [← hc (Equiv.swap i₀ i), update_comp_swap]
  exact h0 x

/-- Full-slot distributivity of an `n`-ary operation `g : (Fin n → R) → R` over an `m`-ary
hyperoperation `f : (Fin m → R) → Set R`. -/
def IsDistributive (f : (Fin m → R) → Set R) (g : (Fin n → R) → R) : Prop :=
  ∀ (i : Fin n) (a : Fin n → R) (x : Fin m → R),
    (fun y ↦ g (Function.update a i y)) '' f x = f (fun j ↦ g (Function.update a i (x j)))

/-- Definitional unfolding of `NAryHyperop.IsDistributive`. -/
lemma isDistributive_def (f : (Fin m → R) → Set R) (g : (Fin n → R) → R) :
    IsDistributive f g =
      ∀ (i : Fin n) (a : Fin n → R) (x : Fin m → R),
        (fun y ↦ g (Function.update a i y)) '' f x = f (fun j ↦ g (Function.update a i (x j))) := by
  rfl

@[grind =] lemma isDistributive_iff {f : (Fin m → R) → Set R} {g : (Fin n → R) → R} :
    IsDistributive f g ↔
      ∀ (i : Fin n) (a : Fin n → R) (x : Fin m → R),
        (fun y ↦ g (Function.update a i y)) '' f x = f (fun j ↦ g (Function.update a i (x j))) := by
  exact Iff.rfl

/-- Under commutativity of `g` (with `1 ≤ n`), checking distributivity of `g` over `f` at slot
`0` suffices for all slots `i : Fin n`. -/
theorem isDistributive_of_zero_slot {f : (Fin m → R) → Set R} {g : (Fin n → R) → R}
    (hc : NAryOp.IsComm g) (hn : 1 ≤ n)
    (h0 : ∀ (a : Fin n → R) (x : Fin m → R),
      (fun y ↦ g (Function.update a ⟨0, by omega⟩ y)) '' f x =
        f (fun j ↦ g (Function.update a ⟨0, by omega⟩ (x j)))) :
    IsDistributive f g := by
  intro i a x
  let i₀ : Fin n := ⟨0, by omega⟩
  have hfun : ∀ y, g (Function.update a i y) = g (Function.update (a ∘ Equiv.swap i₀ i) i₀ y) :=
    fun y ↦ by rw [← hc (Equiv.swap i₀ i), update_comp_swap]
  simpa only [hfun] using h0 (a ∘ Equiv.swap i₀ i) x

/-- Pointwise distributivity of `g` over `f` lifts to single-slot distributivity over `liftSet`. -/
theorem IsDistributive.liftSlot_liftSet {f : (Fin m → R) → Set R} {g : (Fin n → R) → R}
    (hd : IsDistributive f g) (i : Fin n) (a : Fin n → R) (A : Fin m → Set R) :
    NAryOp.liftSlot g i a (liftSet f A) = liftSet f (fun j ↦ NAryOp.liftSlot g i a (A j)) := by
  classical
  ext z; simp only [NAryOp.mem_liftSlot_iff, mem_liftSet_iff]; constructor
  · rintro ⟨y, ⟨x, hx, hy⟩, rfl⟩
    refine ⟨fun j ↦ g (Function.update a i (x j)), fun j ↦ ⟨x j, hx j, rfl⟩, ?_⟩
    rw [← hd i a x]
    exact ⟨y, hy, rfl⟩
  · rintro ⟨u, hu, hzu⟩
    let x : Fin m → R := fun j ↦ (hu j).choose
    have hxA : ∀ j, x j ∈ A j := fun j ↦ (hu j).choose_spec.1
    have hxu : (fun j ↦ g (Function.update a i (x j))) = u :=
      funext fun j ↦ (hu j).choose_spec.2
    rw [← hxu, ← hd i a x] at hzu
    rcases hzu with ⟨y, hy, rfl⟩
    exact ⟨y, ⟨x, hxA, hy⟩, rfl⟩

/-- Left-nested `l`-fold iteration of an `m`-ary hyperoperation `f` on a tuple of length
`l * (m - 1) + 1`. -/
def iter (f : (Fin m → H) → Set H) : (l : ℕ) → (Fin (l * (m - 1) + 1) → H) → Set H
  | 0, x => {x ⟨0, by omega⟩}
  | l + 1, x =>
      ⋃ y ∈ iter f l (fun j ↦ x ⟨j.1, by
        have hle : l * (m - 1) ≤ (l + 1) * (m - 1) :=
          Nat.mul_le_mul_right (m - 1) (Nat.le_succ l)
        omega⟩),
        f (fun k ↦
          if k.1 = 0 then y
          else x ⟨l * (m - 1) + k.1, by
            have hmul : (l + 1) * (m - 1) = l * (m - 1) + (m - 1) := Nat.succ_mul l (m - 1)
            have hkm : k.1 ≤ m - 1 := Nat.le_pred_of_lt k.isLt
            omega⟩)

@[simp] lemma iter_zero (f : (Fin m → H) → Set H) (x : Fin (0 * (m - 1) + 1) → H) :
    iter f 0 x = {x ⟨0, by omega⟩} := by rfl

@[simp] lemma iter_succ (f : (Fin m → H) → Set H) (l : ℕ) (x : Fin ((l + 1) * (m - 1) + 1) → H) :
    iter f (l + 1) x =
      ⋃ y ∈ iter f l (fun j ↦ x ⟨j.1, by
        have hle : l * (m - 1) ≤ (l + 1) * (m - 1) :=
          Nat.mul_le_mul_right (m - 1) (Nat.le_succ l)
        omega⟩),
        f (fun k ↦
          if k.1 = 0 then y
          else x ⟨l * (m - 1) + k.1, by
            have hmul : (l + 1) * (m - 1) = l * (m - 1) + (m - 1) := Nat.succ_mul l (m - 1)
            have hkm : k.1 ≤ m - 1 := Nat.le_pred_of_lt k.isLt
            omega⟩) := by rfl

/-- Membership characterization for a successor step of `NAryHyperop.iter`. -/
lemma mem_iter_succ_iff {f : (Fin m → H) → Set H} {l : ℕ}
    {x : Fin ((l + 1) * (m - 1) + 1) → H} {z : H} :
    z ∈ iter f (l + 1) x ↔
      ∃ y ∈ iter f l (fun j ↦ x ⟨j.1, by
        have hle : l * (m - 1) ≤ (l + 1) * (m - 1) :=
          Nat.mul_le_mul_right (m - 1) (Nat.le_succ l)
        omega⟩),
        z ∈ f (fun k ↦
          if k.1 = 0 then y
          else x ⟨l * (m - 1) + k.1, by
            have hmul : (l + 1) * (m - 1) = l * (m - 1) + (m - 1) := Nat.succ_mul l (m - 1)
            have hkm : k.1 ≤ m - 1 := Nat.le_pred_of_lt k.isLt
            omega⟩) := by
  simp [iter_succ]

/-- Single-step iteration (`l = 1`) recovers a single application of `f`. -/
lemma iter_one (f : (Fin m → H) → Set H) (x : Fin (1 * (m - 1) + 1) → H) :
    iter f 1 x = f (fun k ↦ x ⟨k.1, by omega⟩) := by
  simp only [iter_succ, iter_zero, Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left]
  congr 1; funext k
  by_cases hk : k.1 = 0
  · simp [hk]
  · simp [hk]

end NAryHyperop

end
