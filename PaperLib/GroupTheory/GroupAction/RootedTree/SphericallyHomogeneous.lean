module

public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar
public import PaperLib.GroupTheory.GroupAction.BranchGroup.Stabilizers
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Spherically Homogeneous Rooted Tree Automorphisms, Wreath Recursion, and Block Grouping

This module develops automorphisms of spherically homogeneous rooted trees determined by a
level-indexed family of alphabets $X : \mathbb{N} \to \mathrm{Type}\;u$ (Grigorchuk 2000;
Nekrashevych 2005), their level-shifted permutation wreath product recursion, vertex and prefix
sections, level stabilizers, and bridges to regular rooted tree automorphism groups `TreeAut`:

1. **Level-indexed words (`TreeAut.SphericalWord`) and prefixes (`TreeAut.SphericalPrefix`)**:
   Length, ending level, concatenation, prefix order `IsPrefix`, constant-alphabet equivalence
   `constEquiv`, and fixed-length prefixes with `Finite` and `Nonempty` instances.
2. **Automorphism group (`TreeAut.SphericalTreeAut`)**:
   Length- and prefix-preserving permutations `IsSphericalTreeAutPerm`,
   `sphericalTreeAutSubgroup`, `SphericalTreeAut X k` with `Group`, `EquivLike`, `FunLike`,
   `MulAction`, `Nontrivial`, and witness `not_isSphericalTreeAutPerm_swap_nil_singleton`.
3. **Wreath recursion, sections, and stabilizers**:
   `levelHom`, `firstLevelPerm`, `firstLevelHom`, `restrictLetter`, `wreathMk`, `rootedAut`,
   `rootedAutHom`, `wreathMulEquiv`, `levelStabilizer`, `levelStabilizerOneMulEquiv`,
   `restrictLetterHom`, `restrict`, and cast-free `restrictPrefix`.
4. **Bridges to `TreeAut`**:
   `constMulEquiv`, `congrMulEquiv`, `shiftMulEquiv`, and `blockHom` with `blockHom_injective`
   and `isSelfSimilar_map_blockHom`.

## Main declarations

- `TreeAut.SphericalWord`, `TreeAut.SphericalPrefix`, `TreeAut.IsSphericalTreeAutPerm`,
  `TreeAut.sphericalTreeAutSubgroup`, `TreeAut.SphericalTreeAut`
- `TreeAut.SphericalTreeAut.firstLevelPerm`, `TreeAut.SphericalTreeAut.restrictLetter`,
  `TreeAut.SphericalTreeAut.wreathMk`, `TreeAut.SphericalTreeAut.rootedAut`,
  `TreeAut.SphericalTreeAut.wreathMulEquiv`, `TreeAut.SphericalTreeAut.levelHom`,
  `TreeAut.SphericalTreeAut.levelStabilizer`,
  `TreeAut.SphericalTreeAut.levelStabilizerOneMulEquiv`,
  `TreeAut.SphericalTreeAut.restrictLetterHom`, `TreeAut.SphericalTreeAut.restrict`,
  `TreeAut.SphericalTreeAut.restrictPrefix`
- `TreeAut.SphericalTreeAut.constMulEquiv`, `TreeAut.SphericalTreeAut.congrMulEquiv`,
  `TreeAut.SphericalTreeAut.shiftMulEquiv`, `TreeAut.SphericalTreeAut.blockHom`,
  `TreeAut.SphericalTreeAut.blockHom_injective`,
  `TreeAut.SphericalTreeAut.isSelfSimilar_map_blockHom`
-/

public section

universe u v

namespace TreeAut

/-! ### 1. Words in a Spherically Homogeneous Rooted Tree -/

/-- Finite words in the subtree rooted at level $k$ of the spherically homogeneous rooted tree
with level alphabets $X : \mathbb{N} \to \mathrm{Type}\;u$. -/
inductive SphericalWord (X : ℕ → Type u) : ℕ → Type u
  /-- The empty word at level $k$. -/
  | nil {k : ℕ} : SphericalWord X k
  /-- Prepending a letter $x \in X_k$ to a word starting at level $k + 1$. -/
  | cons {k : ℕ} : X k → SphericalWord X (k + 1) → SphericalWord X k

namespace SphericalWord

variable {X : ℕ → Type u} {Y : ℕ → Type v} {k k₁ k₂ k₃ : ℕ}

/-- Decidable equality on `SphericalWord X k` when every level alphabet has decidable equality. -/
instance instDecidableEq [∀ i, DecidableEq (X i)] : {k : ℕ} → DecidableEq (SphericalWord X k)
  | _, .nil, .nil => isTrue rfl
  | _, .nil, .cons _ _ => isFalse (by simp)
  | _, .cons _ _, .nil => isFalse (by simp)
  | _, .cons x u, .cons y v =>
    if hxy : x = y then
      match instDecidableEq u v with
      | isTrue huv => isTrue (hxy ▸ huv ▸ rfl)
      | isFalse huv => isFalse (fun h ↦ huv (cons.inj h).2)
    else isFalse (fun h ↦ hxy (cons.inj h).1)

/-- Length of a word in a spherically homogeneous rooted tree. -/
def length : {k : ℕ} → SphericalWord X k → ℕ
  | _, .nil => 0
  | _, .cons _ v => v.length + 1

@[simp, grind =] theorem length_nil : (nil : SphericalWord X k).length = 0 := by rfl
@[simp, grind =] theorem length_cons (x : X k) (v : SphericalWord X (k + 1)) :
    (cons x v).length = v.length + 1 := by rfl
@[simp, grind =] theorem length_eq_zero_iff {v : SphericalWord X k} :
    v.length = 0 ↔ v = nil := by cases v <;> simp

/-- Ending level of a word starting at level $k$: `nil` ends at $k$, and `cons x v` ends at
`v.endLevel`. -/
@[expose] def endLevel : {k : ℕ} → SphericalWord X k → ℕ
  | k, .nil => k
  | _, .cons _ v => v.endLevel

@[simp, grind =] theorem endLevel_nil : (nil : SphericalWord X k).endLevel = k := rfl
@[simp, grind =] theorem endLevel_cons (x : X k) (v : SphericalWord X (k + 1)) :
    (cons x v).endLevel = v.endLevel := rfl

/-- The ending level of a word `v` starting at level `k` equals `k + v.length`. -/
theorem endLevel_eq_add_length (v : SphericalWord X k) : v.endLevel = k + v.length := by
  induction v with | nil => simp | cons _ _ ih => simp [ih]; omega

/-- Transport a `SphericalWord` along an equality of starting levels. -/
def castLevel (h : k₁ = k₂) : SphericalWord X k₁ ≃ SphericalWord X k₂ :=
  Equiv.cast (congrArg (SphericalWord X) h)

@[simp, grind =] theorem castLevel_self (h : k = k) (v : SphericalWord X k) :
    castLevel h v = v := by rfl
@[simp, grind =] theorem castLevel_symm (h : k₁ = k₂) :
    (castLevel (X := X) h).symm = castLevel h.symm := by subst h; rfl
@[simp, grind =] theorem castLevel_trans (h₁ : k₁ = k₂) (h₂ : k₂ = k₃) (v : SphericalWord X k₁) :
    castLevel h₂ (castLevel h₁ v) = castLevel (h₁.trans h₂) v := by subst h₁; subst h₂; rfl
@[simp, grind =] theorem castLevel_nil (h : k₁ = k₂) :
    castLevel h (nil : SphericalWord X k₁) = nil := by subst h; rfl
@[simp, grind =] theorem length_castLevel (h : k₁ = k₂) (v : SphericalWord X k₁) :
    (castLevel h v).length = v.length := by subst h; rfl
@[simp, grind =] theorem endLevel_castLevel (h : k₁ = k₂) (v : SphericalWord X k₁) :
    (castLevel h v).endLevel = v.endLevel := by subst h; rfl

/-- Concatenation of a word `v` starting at level `k` with a word `w` starting at `v.endLevel`. -/
def append : {k : ℕ} → (v : SphericalWord X k) → SphericalWord X v.endLevel → SphericalWord X k
  | _, .nil, w => w
  | _, .cons x v, w => .cons x (v.append w)

@[simp, grind =] theorem nil_append (w : SphericalWord X k) :
    (nil : SphericalWord X k).append w = w := by rfl
@[simp, grind =] theorem cons_append (x : X k) (v : SphericalWord X (k + 1))
    (w : SphericalWord X v.endLevel) : (cons x v).append w = cons x (v.append w) := by rfl
@[simp, grind =] theorem append_nil (v : SphericalWord X k) : v.append nil = v := by
  induction v with | nil => exact nil_append nil | cons _ _ ih => simp [ih]
@[simp, grind =] theorem length_append (v : SphericalWord X k) (w : SphericalWord X v.endLevel) :
    (v.append w).length = v.length + w.length := by
  induction v with
  | nil => dsimp only [endLevel] at w; simp
  | cons _ _ ih => dsimp only [endLevel] at w; simp [ih]; omega
@[simp, grind =] theorem endLevel_append (v : SphericalWord X k)
    (w : SphericalWord X v.endLevel) : (v.append w).endLevel = w.endLevel := by
  induction v with | nil => rfl | cons _ _ ih => exact ih w

/-- Left cancellation for concatenation of spherical words. -/
theorem append_left_cancel {v : SphericalWord X k} {w₁ w₂ : SphericalWord X v.endLevel}
    (h : v.append w₁ = v.append w₂) : w₁ = w₂ := by
  induction v with | nil => exact h | cons _ _ ih => exact ih (cons.inj h).2

@[simp, grind =] theorem append_left_inj {v : SphericalWord X k}
    {w₁ w₂ : SphericalWord X v.endLevel} : v.append w₁ = v.append w₂ ↔ w₁ = w₂ :=
  ⟨append_left_cancel, fun h ↦ h ▸ rfl⟩

private def take : {k : ℕ} → ℕ → SphericalWord X k → SphericalWord X k
  | _, 0, _ => .nil
  | _, _ + 1, .nil => .nil
  | _, n + 1, .cons x v => .cons x (take n v)

private theorem length_take (n : ℕ) (v : SphericalWord X k) :
    (take n v).length = min n v.length := by
  induction v generalizing n with
  | nil => cases n <;> simp [take]
  | cons _ _ ih =>
    cases n with | zero => simp [take] | succ n => simp [take, ih, Nat.succ_min_succ]

/-- Prefix relation on words starting at level `k` in a spherically homogeneous rooted tree. -/
inductive IsPrefix {X : ℕ → Type u} : {k : ℕ} → SphericalWord X k → SphericalWord X k → Prop
  /-- The empty word is a prefix of every word at the same starting level. -/
  | nil {k : ℕ} (w : SphericalWord X k) : IsPrefix nil w
  /-- Prepending the same letter preserves the prefix relation. -/
  | cons {k : ℕ} (x : X k) {v w : SphericalWord X (k + 1)} :
      IsPrefix v w → IsPrefix (cons x v) (cons x w)

@[simp] theorem nil_isPrefix (w : SphericalWord X k) :
    (nil : SphericalWord X k).IsPrefix w := IsPrefix.nil w
@[simp, grind =] theorem isPrefix_nil_iff {v : SphericalWord X k} :
    v.IsPrefix nil ↔ v = nil := ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ IsPrefix.nil nil⟩
@[simp, grind =] theorem cons_isPrefix_cons_iff {x y : X k} {v w : SphericalWord X (k + 1)} :
    (cons x v).IsPrefix (cons y w) ↔ x = y ∧ v.IsPrefix w :=
  ⟨fun h ↦ by cases h with | cons _ hvw => exact ⟨rfl, hvw⟩,
   fun ⟨hxy, hvw⟩ ↦ hxy ▸ IsPrefix.cons x hvw⟩

/-- Reflexivity of the prefix relation on `SphericalWord`. -/
@[simp] theorem isPrefix_refl (v : SphericalWord X k) : v.IsPrefix v := by
  induction v with | nil => exact IsPrefix.nil nil | cons x _ ih => exact IsPrefix.cons x ih

/-- Transitivity of the prefix relation on `SphericalWord`. -/
theorem isPrefix_trans {u v w : SphericalWord X k}
    (h₁ : u.IsPrefix v) (h₂ : v.IsPrefix w) : u.IsPrefix w := by
  induction h₁ with
  | nil _ => exact IsPrefix.nil w
  | cons x _ ih => cases h₂ with | cons _ hvw => exact IsPrefix.cons x (ih hvw)

/-- Antisymmetry of the prefix relation on `SphericalWord`. -/
theorem isPrefix_antisymm {v w : SphericalWord X k}
    (h₁ : v.IsPrefix w) (h₂ : w.IsPrefix v) : v = w := by
  induction h₁ with
  | nil _ => exact (isPrefix_nil_iff.mp h₂).symm
  | cons x _ ih => cases h₂ with | cons _ hvw => exact congrArg (cons x) (ih hvw)

/-- Every word `v` is a prefix of `v.append w`. -/
theorem isPrefix_append (v : SphericalWord X k) (w : SphericalWord X v.endLevel) :
    v.IsPrefix (v.append w) := by
  induction v with | nil => exact IsPrefix.nil w | cons x _ ih => exact IsPrefix.cons x (ih w)

@[simp, grind =] theorem append_isPrefix_append_iff (v : SphericalWord X k)
    {w₁ w₂ : SphericalWord X v.endLevel} :
    (v.append w₁).IsPrefix (v.append w₂) ↔ w₁.IsPrefix w₂ := by
  induction v with
  | nil => dsimp only [endLevel] at w₁ w₂; simp
  | cons _ _ ih => dsimp only [endLevel] at w₁ w₂; simp [ih]

/-- A word `v` is a prefix of `w` iff `w = v.append u` for some suffix `u`. -/
theorem isPrefix_iff_exists_append {v w : SphericalWord X k} :
    v.IsPrefix w ↔ ∃ u : SphericalWord X v.endLevel, v.append u = w := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ isPrefix_append v u⟩
  induction h with
  | nil w => exact ⟨w, rfl⟩
  | cons x _ ih => obtain ⟨u, hu⟩ := ih; exact ⟨u, congrArg (cons x) hu⟩

/-- A prefix has length at most that of the extended word. -/
theorem IsPrefix.length_le {v w : SphericalWord X k} (h : v.IsPrefix w) :
    v.length ≤ w.length := by obtain ⟨u, rfl⟩ := isPrefix_iff_exists_append.mp h; simp

@[simp, grind =] theorem castLevel_isPrefix_iff (h : k₁ = k₂) {v w : SphericalWord X k₁} :
    (castLevel h v).IsPrefix (castLevel h w) ↔ v.IsPrefix w := by subst h; rfl

private theorem take_isPrefix (n : ℕ) (v : SphericalWord X k) : (take n v).IsPrefix v := by
  induction v generalizing n with
  | nil => cases n <;> simp [take]
  | cons x _ ih => cases n with
    | zero => exact IsPrefix.nil _
    | succ n => exact IsPrefix.cons x (ih n)

private theorem IsPrefix.eq_take {v w : SphericalWord X k} (h : v.IsPrefix w) :
    v = take v.length w := by
  induction h with | nil _ => simp [take] | cons x _ ih => simpa [take] using ih

/-- Two prefixes of the same word with equal length are equal. -/
theorem IsPrefix.eq_of_length_eq {u v w : SphericalWord X k}
    (hu : u.IsPrefix w) (hv : v.IsPrefix w) (hlen : u.length = v.length) : u = v := by
  rw [hu.eq_take, hv.eq_take, hlen]

private def toListConst {α : Type u} : {k : ℕ} → SphericalWord (fun _ ↦ α) k → List α
  | _, .nil => []
  | _, .cons x v => x :: toListConst v

private def ofListConst {α : Type u} : (k : ℕ) → List α → SphericalWord (fun _ ↦ α) k
  | _, [] => .nil
  | k, x :: l => .cons x (ofListConst (k + 1) l)

/-- Canonical bijection `SphericalWord (fun _ ↦ α) k ≃ List α` for a constant alphabet `α`. -/
def constEquiv (α : Type u) (k : ℕ) : SphericalWord (fun _ ↦ α) k ≃ List α where
  toFun := toListConst
  invFun := ofListConst k
  left_inv v := by induction v with | nil => rfl | cons x _ ih => exact congrArg (cons x) ih
  right_inv l := by
    induction l generalizing k with
    | nil => rfl
    | cons x _ ih => exact congrArg (x :: ·) (ih (k + 1))

@[simp, grind =] theorem constEquiv_nil (α : Type u) (k : ℕ) :
    constEquiv α k nil = [] := by rfl
@[simp, grind =] theorem constEquiv_cons (α : Type u) (k : ℕ) (x : α)
    (v : SphericalWord (fun _ ↦ α) (k + 1)) :
    constEquiv α k (cons x v) = x :: constEquiv α (k + 1) v := by rfl
@[simp, grind =] theorem length_constEquiv (α : Type u) (k : ℕ)
    (v : SphericalWord (fun _ ↦ α) k) : (constEquiv α k v).length = v.length := by
  induction v with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem constEquiv_append (α : Type u) (k : ℕ)
    (v : SphericalWord (fun _ ↦ α) k) (w : SphericalWord (fun _ ↦ α) v.endLevel) :
    constEquiv α k (v.append w) = constEquiv α k v ++ constEquiv α v.endLevel w := by
  induction v with
  | nil => rfl
  | cons x _ ih => exact congrArg (x :: ·) (ih w)
@[simp, grind =] theorem constEquiv_isPrefix_iff (α : Type u) (k : ℕ)
    {v w : SphericalWord (fun _ ↦ α) k} :
    constEquiv α k v <+: constEquiv α k w ↔ v.IsPrefix w := by
  induction v with
  | nil => simp
  | cons _ _ ih => cases w with | nil => simp | cons _ _ => simp [ih]

private def mapCongr (e : ∀ i, X i ≃ Y i) : {k : ℕ} → SphericalWord X k → SphericalWord Y k
  | _, .nil => .nil
  | k, .cons x v => .cons (e k x) (mapCongr e v)

private def congrEquiv (e : ∀ i, X i ≃ Y i) (k : ℕ) : SphericalWord X k ≃ SphericalWord Y k where
  toFun := mapCongr e
  invFun := mapCongr (fun i ↦ (e i).symm)
  left_inv v := by induction v with | nil => rfl | cons _ _ ih => simp [mapCongr, ih]
  right_inv w := by induction w with | nil => rfl | cons _ _ ih => simp [mapCongr, ih]

private theorem congrEquiv_cons (e : ∀ i, X i ≃ Y i) (k : ℕ) (x : X k)
    (v : SphericalWord X (k + 1)) :
    congrEquiv e k (cons x v) = cons (e k x) (congrEquiv e (k + 1) v) := rfl
private theorem length_congrEquiv (e : ∀ i, X i ≃ Y i) (k : ℕ) (v : SphericalWord X k) :
    (congrEquiv e k v).length = v.length := by
  induction v with | nil => rfl | cons _ _ ih => simp [congrEquiv_cons, ih]
private theorem congrEquiv_isPrefix_iff (e : ∀ i, X i ≃ Y i) (k : ℕ) {v w : SphericalWord X k} :
    (congrEquiv e k v).IsPrefix (congrEquiv e k w) ↔ v.IsPrefix w := by
  induction v with
  | nil => exact ⟨fun _ ↦ IsPrefix.nil _, fun _ ↦ IsPrefix.nil _⟩
  | cons _ _ ih => cases w with
    | nil => simp [congrEquiv, mapCongr]
    | cons _ _ => simp [congrEquiv_cons, ih]

private def shiftWordTo (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) :
    (k : ℕ) → SphericalWord X (k + M) → SphericalWord X k
  | _, .nil => .nil
  | k, .cons x v =>
    .cons (e k x) (shiftWordTo M e (k + 1) (castLevel (Nat.add_right_comm k M 1) v))
termination_by _ v => v.length
decreasing_by simp

private def shiftWordFrom (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) :
    {k : ℕ} → SphericalWord X k → SphericalWord X (k + M)
  | _, .nil => .nil
  | k, .cons x v =>
    .cons ((e k).symm x) (castLevel (Nat.add_right_comm k 1 M) (shiftWordFrom M e v))

private theorem shiftWordFrom_shiftWordTo (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) :
    ∀ {n k : ℕ} (v : SphericalWord X (k + M)), v.length = n →
      shiftWordFrom M e (shiftWordTo M e k v) = v
  | 0, _, .nil, _ => by simp [shiftWordTo, shiftWordFrom]
  | n + 1, k, .cons _ v, h => by
    have hv : (castLevel (Nat.add_right_comm k M 1) v).length = n := by simpa using Nat.succ.inj h
    rw [shiftWordTo, shiftWordFrom, shiftWordFrom_shiftWordTo M e _ hv]
    simp

private theorem shiftWordTo_shiftWordFrom (M : ℕ) (e : ∀ i, X (i + M) ≃ X i)
    (v : SphericalWord X k) : shiftWordTo M e k (shiftWordFrom M e v) = v := by
  induction v with
  | nil => simp [shiftWordFrom, shiftWordTo]
  | cons _ _ ih => rw [shiftWordFrom, shiftWordTo]; simp [ih]

private def shiftEquiv (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (k : ℕ) :
    SphericalWord X (k + M) ≃ SphericalWord X k where
  toFun := shiftWordTo M e k
  invFun := shiftWordFrom M e
  left_inv v := shiftWordFrom_shiftWordTo M e v rfl
  right_inv v := shiftWordTo_shiftWordFrom M e v

private theorem shiftEquiv_cons (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (k : ℕ)
    (x : X (k + M)) (v : SphericalWord X (k + M + 1)) :
    shiftEquiv M e k (cons x v) =
      cons (e k x) (shiftEquiv M e (k + 1) (castLevel (Nat.add_right_comm k M 1) v)) := by
  simp [shiftEquiv, shiftWordTo]

private theorem length_shiftWordFrom (M : ℕ) (e : ∀ i, X (i + M) ≃ X i)
    (v : SphericalWord X k) : (shiftWordFrom M e v).length = v.length := by
  induction v with | nil => rfl | cons _ _ ih => simp [shiftWordFrom, ih]

private theorem length_shiftEquiv_symm (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (k : ℕ)
    (v : SphericalWord X k) : ((shiftEquiv M e k).symm v).length = v.length :=
  length_shiftWordFrom M e v

private theorem length_shiftEquiv (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (k : ℕ)
    (v : SphericalWord X (k + M)) : (shiftEquiv M e k v).length = v.length := by
  simpa using (length_shiftEquiv_symm M e k (shiftEquiv M e k v)).symm

private theorem shiftWordFrom_isPrefix_iff (M : ℕ) (e : ∀ i, X (i + M) ≃ X i)
    {v w : SphericalWord X k} :
    (shiftWordFrom M e v).IsPrefix (shiftWordFrom M e w) ↔ v.IsPrefix w := by
  induction v with
  | nil => simp [shiftWordFrom]
  | cons _ _ ih => cases w with
    | nil => simp [shiftWordFrom]
    | cons _ _ => simp [shiftWordFrom, ih]

private theorem shiftEquiv_symm_isPrefix_iff (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (k : ℕ)
    {v w : SphericalWord X k} :
    ((shiftEquiv M e k).symm v).IsPrefix ((shiftEquiv M e k).symm w) ↔ v.IsPrefix w :=
  shiftWordFrom_isPrefix_iff M e

private theorem shiftEquiv_isPrefix_iff (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (k : ℕ)
    {v w : SphericalWord X (k + M)} :
    (shiftEquiv M e k v).IsPrefix (shiftEquiv M e k w) ↔ v.IsPrefix w := by
  simpa using (shiftEquiv_symm_isPrefix_iff M e k
    (v := shiftEquiv M e k v) (w := shiftEquiv M e k w)).symm

end SphericalWord

/-! ### 2. Fixed-Length Level Words (`SphericalPrefix`) -/

/-- Fixed-length words of length $n$ starting at level $k$ in a spherically homogeneous rooted
tree with level alphabets $X : \mathbb{N} \to \mathrm{Type}\;u$. -/
inductive SphericalPrefix (X : ℕ → Type u) : ℕ → ℕ → Type u
  /-- The unique length-$0$ prefix at level $k$. -/
  | nil {k : ℕ} : SphericalPrefix X k 0
  /-- Prepending a letter $x \in X_k$ to a length-$n$ prefix at level $k + 1$. -/
  | cons {k n : ℕ} : X k → SphericalPrefix X (k + 1) n → SphericalPrefix X k (n + 1)

namespace SphericalPrefix

variable {X : ℕ → Type u} {k n : ℕ}

/-- Forget the length index, embedding `SphericalPrefix X k n` into `SphericalWord X k`. -/
def toWord : {k n : ℕ} → SphericalPrefix X k n → SphericalWord X k
  | _, _, .nil => .nil
  | _, _, .cons x v => .cons x v.toWord

@[simp, grind =] theorem toWord_nil : (nil : SphericalPrefix X k 0).toWord = .nil := by rfl
@[simp, grind =] theorem toWord_cons (x : X k) (v : SphericalPrefix X (k + 1) n) :
    (cons x v).toWord = .cons x v.toWord := by rfl

/-- The embedding `SphericalPrefix.toWord` is injective. -/
theorem toWord_injective : Function.Injective (toWord (X := X) (k := k) (n := n)) := by
  intro u v h
  induction u with
  | nil => cases v; rfl
  | cons x _ ih => cases v with
    | cons _ _ => obtain ⟨rfl, huv⟩ := SphericalWord.cons.inj h; exact congrArg (cons x) (ih huv)

@[simp, grind =] theorem toWord_inj {u v : SphericalPrefix X k n} :
    u.toWord = v.toWord ↔ u = v := toWord_injective.eq_iff
@[simp, grind =] theorem length_toWord (v : SphericalPrefix X k n) : v.toWord.length = n := by
  induction v with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem endLevel_toWord (v : SphericalPrefix X k n) :
    v.toWord.endLevel = k + n := by rw [SphericalWord.endLevel_eq_add_length, length_toWord]

private def ofWord : {k n : ℕ} → (v : SphericalWord X k) → v.length = n → SphericalPrefix X k n
  | _, 0, .nil, _ => .nil
  | _, _ + 1, .cons x v, h => .cons x (ofWord v (Nat.succ.inj h))

private theorem toWord_ofWord (v : SphericalWord X k) (h : v.length = n) :
    (ofWord v h).toWord = v := by
  induction v generalizing n with
  | nil => subst h; rfl
  | cons _ _ ih => cases n with | zero => simp at h | succ n => simp [ofWord, ih]

/-- Canonical bijection $X_k \simeq \mathrm{SphericalPrefix}\;X\;k\;1$. -/
def singletonEquiv (X : ℕ → Type u) (k : ℕ) : X k ≃ SphericalPrefix X k 1 where
  toFun x := .cons x .nil
  invFun | .cons x .nil => x
  left_inv _ := rfl
  right_inv | .cons _ .nil => rfl

@[simp, grind =] theorem singletonEquiv_apply (X : ℕ → Type u) (k : ℕ) (x : X k) :
    singletonEquiv X k x = cons x nil := by rfl
@[simp, grind =] theorem singletonEquiv_symm_cons (X : ℕ → Type u) (k : ℕ) (x : X k) :
    (singletonEquiv X k).symm (cons x nil) = x := by rfl
/-- Underlying word of a singleton prefix `singletonEquiv X k x`. -/
@[grind =] theorem toWord_singletonEquiv (X : ℕ → Type u) (k : ℕ) (x : X k) :
    (singletonEquiv X k x).toWord = .cons x .nil := by rfl

/-- There is a unique length-$0$ prefix at any level $k$. -/
instance instSubsingletonZero : Subsingleton (SphericalPrefix X k 0) where
  allEq u v := by cases u; cases v; rfl

private def consEquiv (X : ℕ → Type u) (k n : ℕ) :
    X k × SphericalPrefix X (k + 1) n ≃ SphericalPrefix X k (n + 1) where
  toFun p := .cons p.1 p.2
  invFun | .cons x v => (x, v)
  left_inv _ := rfl
  right_inv | .cons _ _ => rfl

/-- If every level alphabet `X i` is finite, then `SphericalPrefix X k n` is finite. -/
instance instFinite [∀ i, Finite (X i)] : Finite (SphericalPrefix X k n) := by
  induction n generalizing k with
  | zero => exact Finite.of_subsingleton
  | succ n ih =>
    have : Finite (SphericalPrefix X (k + 1) n) := ih
    exact Finite.of_equiv (X k × SphericalPrefix X (k + 1) n) (consEquiv X k n)

/-- If every level alphabet `X i` is nonempty, then `SphericalPrefix X k n` is nonempty. -/
instance instNonempty [∀ i, Nonempty (X i)] : Nonempty (SphericalPrefix X k n) := by
  induction n generalizing k with
  | zero => exact ⟨.nil⟩
  | succ n ih =>
    obtain ⟨x⟩ := ‹∀ i, Nonempty (X i)› k
    obtain ⟨v⟩ := ih (k := k + 1)
    exact ⟨.cons x v⟩

end SphericalPrefix

/-! ### 3. Automorphism Group `SphericalTreeAut` -/

/-- A permutation of `SphericalWord X k` is an automorphism of the spherically homogeneous
subtree rooted at level $k$ if it preserves word lengths and the prefix order. -/
def IsSphericalTreeAutPerm {X : ℕ → Type u} {k : ℕ}
    (g : Equiv.Perm (SphericalWord X k)) : Prop :=
  (∀ v : SphericalWord X k, (g v).length = v.length) ∧
    ∀ ⦃v w : SphericalWord X k⦄, v.IsPrefix w → (g v).IsPrefix (g w)

/-- Definitional unfolding of `IsSphericalTreeAutPerm g`. -/
theorem isSphericalTreeAutPerm_def {X : ℕ → Type u} {k : ℕ}
    (g : Equiv.Perm (SphericalWord X k)) :
    IsSphericalTreeAutPerm g =
      ((∀ v : SphericalWord X k, (g v).length = v.length) ∧
        ∀ ⦃v w : SphericalWord X k⦄, v.IsPrefix w → (g v).IsPrefix (g w)) := by rfl

/-- `IsSphericalTreeAutPerm g` holds iff `g` preserves word lengths and prefixes. -/
@[grind =] theorem isSphericalTreeAutPerm_iff {X : ℕ → Type u} {k : ℕ}
    {g : Equiv.Perm (SphericalWord X k)} :
    IsSphericalTreeAutPerm g ↔
      (∀ v : SphericalWord X k, (g v).length = v.length) ∧
        ∀ ⦃v w : SphericalWord X k⦄, v.IsPrefix w → (g v).IsPrefix (g w) := by rfl

/-- The identity permutation of `SphericalWord X k` is a spherical rooted tree automorphism. -/
theorem isSphericalTreeAutPerm_one {X : ℕ → Type u} {k : ℕ} :
    IsSphericalTreeAutPerm (1 : Equiv.Perm (SphericalWord X k)) :=
  ⟨fun _ ↦ rfl, fun _ _ h ↦ h⟩

/-- Swapping `nil` and a length-$1$ word in `SphericalWord (fun _ ↦ Fin 2) 0` does not preserve
word length and therefore fails `IsSphericalTreeAutPerm`. -/
theorem not_isSphericalTreeAutPerm_swap_nil_singleton :
    ¬ IsSphericalTreeAutPerm
        (Equiv.swap (.nil : SphericalWord (fun _ ↦ Fin 2) 0) (.cons (0 : Fin 2) .nil)) := by
  intro h
  have hlen := h.1 .nil
  simp at hlen

/-- Subgroup of length- and prefix-preserving permutations of `SphericalWord X k`. -/
def sphericalTreeAutSubgroup (X : ℕ → Type u) (k : ℕ) :
    Subgroup (Equiv.Perm (SphericalWord X k)) where
  carrier := {g | IsSphericalTreeAutPerm g}
  one_mem' := isSphericalTreeAutPerm_one
  mul_mem' hg hh := ⟨fun v ↦ (hg.1 _).trans (hh.1 v), fun _ _ hvw ↦ hg.2 (hh.2 hvw)⟩
  inv_mem' {g} hg := by
    have hlen : ∀ v : SphericalWord X k, (g⁻¹ v).length = v.length :=
      fun v ↦ by simpa using (hg.1 (g⁻¹ v)).symm
    refine ⟨hlen, fun v w hvw ↦ ?_⟩
    have hle : (g⁻¹ v).length ≤ (g⁻¹ w).length := by rw [hlen v, hlen w]; exact hvw.length_le
    set u := SphericalWord.take (g⁻¹ v).length (g⁻¹ w)
    have hgu_pref : (g u).IsPrefix w := by
      simpa [u] using hg.2 (SphericalWord.take_isPrefix (g⁻¹ v).length (g⁻¹ w))
    have hgu_len : (g u).length = v.length := by
      rw [hg.1, SphericalWord.length_take, Nat.min_eq_left hle, hlen]
    have hu_eq : u = g⁻¹ v := g.injective (by simpa using hgu_pref.eq_of_length_eq hvw hgu_len)
    exact hu_eq ▸ SphericalWord.take_isPrefix _ _

@[simp, grind =] theorem mem_sphericalTreeAutSubgroup_iff {X : ℕ → Type u} {k : ℕ}
    {g : Equiv.Perm (SphericalWord X k)} :
    g ∈ sphericalTreeAutSubgroup X k ↔ IsSphericalTreeAutPerm g := by rfl

/-- Automorphism group of the subtree rooted at level $k$ of the spherically homogeneous rooted
tree with level alphabets $X : \mathbb{N} \to \mathrm{Type}\;u$. -/
@[expose] def SphericalTreeAut (X : ℕ → Type u) (k : ℕ) : Type u :=
  ↥(sphericalTreeAutSubgroup X k)

namespace SphericalTreeAut

variable {X : ℕ → Type u} {Y : ℕ → Type v} {k k₁ k₂ k₃ n : ℕ}

/-- Group structure on `SphericalTreeAut X k` under composition of automorphisms. -/
instance instGroup : Group (SphericalTreeAut X k) :=
  Subgroup.toGroup (sphericalTreeAutSubgroup X k)

/-- Inhabited instance on `SphericalTreeAut X k`, witnessed by `1`. -/
instance instInhabited : Inhabited (SphericalTreeAut X k) := ⟨1⟩

/-- Equivalence-like coercion of a spherical tree automorphism to a bijection of words. -/
instance instEquivLike :
    EquivLike (SphericalTreeAut X k) (SphericalWord X k) (SphericalWord X k) where
  coe g := g.1
  inv g := g.1.symm
  left_inv g := g.1.left_inv
  right_inv g := g.1.right_inv
  coe_injective' _ _ heq _ := Subtype.ext (Equiv.ext (congrFun heq))

/-- Function coercion of a spherical tree automorphism to word endomorphisms. -/
instance instFunLike : FunLike (SphericalTreeAut X k) (SphericalWord X k) (SphericalWord X k) :=
  EquivLike.toFunLike

/-- Canonical subgroup inclusion `SphericalTreeAut X k →* Equiv.Perm (SphericalWord X k)`. -/
def toPerm : SphericalTreeAut X k →* Equiv.Perm (SphericalWord X k) :=
  (sphericalTreeAutSubgroup X k).subtype

@[simp, grind =] theorem toPerm_apply (g : SphericalTreeAut X k) (v : SphericalWord X k) :
    toPerm g v = g v := by rfl

/-- The inclusion `toPerm` is injective. -/
theorem toPerm_injective : Function.Injective (toPerm (X := X) (k := k)) :=
  Subtype.val_injective

/-- Natural left multiplication action of `SphericalTreeAut X k` on `SphericalWord X k`. -/
instance instMulActionWord : MulAction (SphericalTreeAut X k) (SphericalWord X k) where
  smul g v := g v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp, grind =] theorem smul_word_apply (g : SphericalTreeAut X k) (v : SphericalWord X k) :
    g • v = g v := by rfl

/-- Extensionality for `SphericalTreeAut X k` via pointwise action on `SphericalWord X k`. -/
@[ext] theorem ext {g h : SphericalTreeAut X k} (H : ∀ v : SphericalWord X k, g v = h v) :
    g = h := DFunLike.ext g h H

@[simp, grind =] theorem one_apply (v : SphericalWord X k) :
    (1 : SphericalTreeAut X k) v = v := by rfl
@[simp, grind =] theorem mul_apply (g h : SphericalTreeAut X k) (v : SphericalWord X k) :
    (g * h) v = g (h v) := by rfl
@[simp, grind =] theorem inv_apply_self (g : SphericalTreeAut X k) (v : SphericalWord X k) :
    g⁻¹ (g v) = v := g.1.symm_apply_apply v
@[simp, grind =] theorem apply_inv_self (g : SphericalTreeAut X k) (v : SphericalWord X k) :
    g (g⁻¹ v) = v := g.1.apply_symm_apply v
@[simp, grind =] theorem length_apply (g : SphericalTreeAut X k) (v : SphericalWord X k) :
    (g v).length = v.length := g.2.1 v
@[simp, grind =] theorem endLevel_apply (g : SphericalTreeAut X k) (v : SphericalWord X k) :
    (g v).endLevel = v.endLevel := by
  rw [SphericalWord.endLevel_eq_add_length, SphericalWord.endLevel_eq_add_length, length_apply]
@[simp, grind =] theorem apply_nil (g : SphericalTreeAut X k) : g .nil = .nil := by
  rw [← SphericalWord.length_eq_zero_iff, length_apply, SphericalWord.length_nil]

/-- Every spherical tree automorphism preserves the prefix order. -/
theorem isPrefix_apply (g : SphericalTreeAut X k) {v w : SphericalWord X k}
    (h : v.IsPrefix w) : (g v).IsPrefix (g w) := g.2.2 h

@[simp, grind =] theorem prefix_iff (g : SphericalTreeAut X k) {v w : SphericalWord X k} :
    (g v).IsPrefix (g w) ↔ v.IsPrefix w :=
  ⟨fun h ↦ by simpa using g⁻¹.isPrefix_apply h, fun h ↦ g.isPrefix_apply h⟩

/-- Transport a spherical tree automorphism along an equality of starting levels. -/
def castLevel (h : k₁ = k₂) : SphericalTreeAut X k₁ ≃* SphericalTreeAut X k₂ :=
  h ▸ MulEquiv.refl _

@[simp, grind =] theorem castLevel_self (h : k = k) (g : SphericalTreeAut X k) :
    castLevel h g = g := by rfl
@[simp, grind =] theorem castLevel_symm (h : k₁ = k₂) :
    (castLevel (X := X) h).symm = castLevel h.symm := by subst h; rfl
@[simp, grind =] theorem castLevel_trans (h₁ : k₁ = k₂) (h₂ : k₂ = k₃)
    (g : SphericalTreeAut X k₁) :
    castLevel h₂ (castLevel h₁ g) = castLevel (h₁.trans h₂) g := by subst h₁; subst h₂; rfl
@[simp, grind =] theorem castLevel_apply (h : k₁ = k₂) (g : SphericalTreeAut X k₁)
    (v : SphericalWord X k₂) :
    castLevel h g v = SphericalWord.castLevel h (g (SphericalWord.castLevel h.symm v)) := by
  subst h; rfl

/-! ### 4. First-Level Action, Sections, Wreath Recursion, and Level Stabilizers -/

/-- Level-$n$ action homomorphism
$\pi_n : \mathrm{Aut}(T_k) \to \mathrm{Sym}(\mathrm{SphericalPrefix}\;X\;k\;n)$. -/
def levelHom (n : ℕ) : SphericalTreeAut X k →* Equiv.Perm (SphericalPrefix X k n) where
  toFun g :=
    { toFun := fun v ↦ SphericalPrefix.ofWord (g v.toWord) (by simp)
      invFun := fun v ↦ SphericalPrefix.ofWord (g⁻¹ v.toWord) (by simp)
      left_inv := fun v ↦ SphericalPrefix.toWord_injective
        (by rw [SphericalPrefix.toWord_ofWord, SphericalPrefix.toWord_ofWord, inv_apply_self])
      right_inv := fun v ↦ SphericalPrefix.toWord_injective
        (by rw [SphericalPrefix.toWord_ofWord, SphericalPrefix.toWord_ofWord, apply_inv_self]) }
  map_one' := by
    ext v; exact SphericalPrefix.toWord_injective (by simp [SphericalPrefix.toWord_ofWord])
  map_mul' g h := by
    ext v; exact SphericalPrefix.toWord_injective (by simp [SphericalPrefix.toWord_ofWord])

@[simp, grind =] theorem toWord_levelHom (n : ℕ) (g : SphericalTreeAut X k)
    (v : SphericalPrefix X k n) : (levelHom n g v).toWord = g v.toWord :=
  SphericalPrefix.toWord_ofWord (g v.toWord) (by simp)

/-- First-level permutation $\sigma_g \in \mathrm{Sym}(X_k)$ induced by `g`. -/
def firstLevelPerm (g : SphericalTreeAut X k) : Equiv.Perm (X k) :=
  (SphericalPrefix.singletonEquiv X k).permCongr.symm (levelHom 1 g)

/-- Definitional unfolding of `g.firstLevelPerm` via `levelHom 1 g`. -/
theorem firstLevelPerm_def (g : SphericalTreeAut X k) :
    g.firstLevelPerm =
      (SphericalPrefix.singletonEquiv X k).permCongr.symm (levelHom 1 g) := by rfl

/-- First-level action homomorphism `SphericalTreeAut X k →* Equiv.Perm (X k)`. -/
def firstLevelHom : SphericalTreeAut X k →* Equiv.Perm (X k) :=
  (SphericalPrefix.singletonEquiv X k).symm.permCongrHom.toMonoidHom.comp (levelHom 1)

@[simp, grind =] theorem firstLevelHom_apply (g : SphericalTreeAut X k) :
    firstLevelHom g = g.firstLevelPerm := by rfl
@[simp, grind =] theorem firstLevelPerm_one : (1 : SphericalTreeAut X k).firstLevelPerm = 1 :=
  map_one firstLevelHom
@[simp, grind =] theorem firstLevelPerm_mul (g h : SphericalTreeAut X k) :
    (g * h).firstLevelPerm = g.firstLevelPerm * h.firstLevelPerm := map_mul firstLevelHom g h
@[simp, grind =] theorem firstLevelPerm_inv (g : SphericalTreeAut X k) :
    g⁻¹.firstLevelPerm = g.firstLevelPerm⁻¹ := map_inv firstLevelHom g
@[simp, grind =] theorem firstLevelPerm_pow (g : SphericalTreeAut X k) (m : ℕ) :
    (g ^ m).firstLevelPerm = g.firstLevelPerm ^ m := map_pow firstLevelHom g m
@[simp, grind =] theorem firstLevelPerm_zpow (g : SphericalTreeAut X k) (m : ℤ) :
    (g ^ m).firstLevelPerm = g.firstLevelPerm ^ m := map_zpow firstLevelHom g m

/-- Action of `g : SphericalTreeAut X k` on a length-$1$ word `.cons x .nil`. -/
theorem apply_singleton (g : SphericalTreeAut X k) (x : X k) :
    g (.cons x .nil) = .cons (g.firstLevelPerm x) .nil := by
  have h := congrArg SphericalPrefix.toWord <|
    (SphericalPrefix.singletonEquiv X k).apply_symm_apply
      (levelHom 1 g (SphericalPrefix.singletonEquiv X k x))
  rw [toWord_levelHom, SphericalPrefix.toWord_singletonEquiv] at h
  exact h.symm

private def wordTail : {k : ℕ} → SphericalWord X k → SphericalWord X (k + 1)
  | _, .nil => .nil
  | _, .cons _ u => u

private def restrictLetterFun (g : SphericalTreeAut X k) (x : X k)
    (w : SphericalWord X (k + 1)) : SphericalWord X (k + 1) :=
  wordTail (g (.cons x w))

private theorem apply_cons_eq_restrictLetterFun (g : SphericalTreeAut X k) (x : X k)
    (w : SphericalWord X (k + 1)) :
    g (.cons x w) = .cons (g.firstLevelPerm x) (restrictLetterFun g x w) := by
  cases hv : g (.cons x w) with
  | nil => exact absurd (congrArg SphericalWord.length hv) (by simp)
  | cons y u =>
    have hpref : (g (.cons x .nil)).IsPrefix (g (.cons x w)) :=
      g.isPrefix_apply (.cons x (.nil w))
    rw [apply_singleton, hv, SphericalWord.cons_isPrefix_cons_iff] at hpref
    simp [restrictLetterFun, wordTail, hv, hpref.1]

private theorem restrictLetterFun_mul (g h : SphericalTreeAut X k) (x : X k)
    (w : SphericalWord X (k + 1)) :
    restrictLetterFun (g * h) x w =
      restrictLetterFun g (h.firstLevelPerm x) (restrictLetterFun h x w) := by
  have h1 := apply_cons_eq_restrictLetterFun (g * h) x w
  rw [mul_apply, apply_cons_eq_restrictLetterFun h x w,
    apply_cons_eq_restrictLetterFun g (h.firstLevelPerm x)] at h1
  exact (SphericalWord.cons.inj h1).2.symm

private theorem restrictLetterFun_one (x : X k) (w : SphericalWord X (k + 1)) :
    restrictLetterFun (1 : SphericalTreeAut X k) x w = w :=
  (SphericalWord.cons.inj (apply_cons_eq_restrictLetterFun (1 : SphericalTreeAut X k) x w)).2.symm

private def restrictLetterPerm (g : SphericalTreeAut X k) (x : X k) :
    Equiv.Perm (SphericalWord X (k + 1)) where
  toFun := restrictLetterFun g x
  invFun := restrictLetterFun g⁻¹ (g.firstLevelPerm x)
  left_inv w := by rw [← restrictLetterFun_mul, inv_mul_cancel, restrictLetterFun_one]
  right_inv w := by
    have h := restrictLetterFun_mul g g⁻¹ (g.firstLevelPerm x) w
    rw [mul_inv_cancel, firstLevelPerm_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h
    exact h.symm.trans (restrictLetterFun_one _ _)

/-- Single-letter section $g|_x \in \mathrm{Aut}(T_{k+1})$ of $g \in \mathrm{Aut}(T_k)$ at
$x \in X_k$, characterized by $g(\mathrm{cons}\;x\;w) = \mathrm{cons}\;(\sigma_g(x))\;(g|_x(w))$.
-/
def restrictLetter (g : SphericalTreeAut X k) (x : X k) : SphericalTreeAut X (k + 1) :=
  ⟨restrictLetterPerm g x,
    fun w ↦ by
      have h := congrArg SphericalWord.length (apply_cons_eq_restrictLetterFun g x w)
      rw [length_apply, SphericalWord.length_cons, SphericalWord.length_cons] at h
      exact (Nat.succ.inj h).symm,
    fun {v w} hvw ↦ by
      have h := g.isPrefix_apply (SphericalWord.IsPrefix.cons x hvw)
      rw [apply_cons_eq_restrictLetterFun, apply_cons_eq_restrictLetterFun,
        SphericalWord.cons_isPrefix_cons_iff] at h
      exact h.2⟩

@[simp, grind =] theorem apply_cons (g : SphericalTreeAut X k) (x : X k)
    (w : SphericalWord X (k + 1)) :
    g (.cons x w) = .cons (g.firstLevelPerm x) (g.restrictLetter x w) :=
  apply_cons_eq_restrictLetterFun g x w
@[simp, grind =] theorem one_restrictLetter (x : X k) :
    (1 : SphericalTreeAut X k).restrictLetter x = 1 := ext (restrictLetterFun_one x)
@[simp, grind =] theorem restrictLetter_mul (g h : SphericalTreeAut X k) (x : X k) :
    (g * h).restrictLetter x = g.restrictLetter (h.firstLevelPerm x) * h.restrictLetter x :=
  ext (restrictLetterFun_mul g h x)
@[simp, grind =] theorem restrictLetter_inv (g : SphericalTreeAut X k) (x : X k) :
    g⁻¹.restrictLetter x = (g.restrictLetter (g⁻¹.firstLevelPerm x))⁻¹ := by
  apply mul_left_cancel (a := g.restrictLetter (g⁻¹.firstLevelPerm x))
  rw [← restrictLetter_mul, mul_inv_cancel, one_restrictLetter, mul_inv_cancel]

/-- When `g.firstLevelPerm = 1`, natural powers commute with `restrictLetter`. -/
theorem restrictLetter_pow_of_firstLevelPerm_eq_one {g : SphericalTreeAut X k}
    (hg : g.firstLevelPerm = 1) (m : ℕ) (x : X k) :
    (g ^ m).restrictLetter x = g.restrictLetter x ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, restrictLetter_mul, hg, Equiv.Perm.one_apply, ih, pow_succ]

/-- When `g.firstLevelPerm = 1`, integer powers commute with `restrictLetter`. -/
theorem restrictLetter_zpow_of_firstLevelPerm_eq_one {g : SphericalTreeAut X k}
    (hg : g.firstLevelPerm = 1) (m : ℤ) (x : X k) :
    (g ^ m).restrictLetter x = g.restrictLetter x ^ m := by
  cases m with
  | ofNat m => simpa using restrictLetter_pow_of_firstLevelPerm_eq_one hg m x
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, restrictLetter_inv, firstLevelPerm_inv, firstLevelPerm_pow,
      hg, one_pow, inv_one, Equiv.Perm.one_apply, restrictLetter_pow_of_firstLevelPerm_eq_one hg]

/-- Extensionality for `SphericalTreeAut X k` via `firstLevelPerm` and `restrictLetter`. -/
theorem ext_wreath {g h : SphericalTreeAut X k} (hσ : g.firstLevelPerm = h.firstLevelPerm)
    (hf : ∀ x : X k, g.restrictLetter x = h.restrictLetter x) : g = h := by
  ext v; cases v with | nil => simp | cons x w => simp [hσ, hf]

private def wreathFun (σ : Equiv.Perm (X k)) (f : X k → SphericalTreeAut X (k + 1)) :
    SphericalWord X k → SphericalWord X k
  | .nil => .nil
  | .cons x w => .cons (σ x) (f x w)

private def wreathPerm (σ : Equiv.Perm (X k)) (f : X k → SphericalTreeAut X (k + 1)) :
    Equiv.Perm (SphericalWord X k) where
  toFun := wreathFun σ f
  invFun := wreathFun σ⁻¹ (fun x ↦ (f (σ⁻¹ x))⁻¹)
  left_inv w := by cases w <;> simp [wreathFun]
  right_inv w := by cases w <;> simp [wreathFun]

/-- Assemble a spherical tree automorphism from a first-level permutation `σ : Equiv.Perm (X k)`
and first-level sections `f : X k → SphericalTreeAut X (k + 1)`. -/
def wreathMk (σ : Equiv.Perm (X k)) (f : X k → SphericalTreeAut X (k + 1)) :
    SphericalTreeAut X k :=
  ⟨wreathPerm σ f,
    fun w ↦ by cases w <;> simp [wreathPerm, wreathFun],
    fun {v w} h ↦ by
      rcases v with _ | ⟨x, v⟩
      · exact SphericalWord.IsPrefix.nil _
      rcases w with _ | ⟨y, w⟩
      · simp at h
      obtain ⟨rfl, hvw⟩ := SphericalWord.cons_isPrefix_cons_iff.mp h
      exact SphericalWord.IsPrefix.cons (σ x) ((f x).isPrefix_apply hvw)⟩

/-- `wreathMk σ f` acts on `.cons x w` by `.cons (σ x) (f x w)`. -/
theorem wreathMk_cons (σ : Equiv.Perm (X k)) (f : X k → SphericalTreeAut X (k + 1))
    (x : X k) (w : SphericalWord X (k + 1)) :
    wreathMk σ f (.cons x w) = .cons (σ x) (f x w) := by rfl

@[simp, grind =] theorem firstLevelPerm_wreathMk (σ : Equiv.Perm (X k))
    (f : X k → SphericalTreeAut X (k + 1)) : (wreathMk σ f).firstLevelPerm = σ := by
  ext x
  have h := apply_singleton (wreathMk σ f) x
  rw [wreathMk_cons, apply_nil] at h
  exact (SphericalWord.cons.inj h).1.symm
@[simp, grind =] theorem restrictLetter_wreathMk (σ : Equiv.Perm (X k))
    (f : X k → SphericalTreeAut X (k + 1)) (x : X k) : (wreathMk σ f).restrictLetter x = f x := by
  ext w
  have h := apply_cons (wreathMk σ f) x w
  rw [wreathMk_cons] at h
  exact (SphericalWord.cons.inj h).2.symm
@[simp, grind =] theorem wreathMk_firstLevelPerm_restrictLetter (g : SphericalTreeAut X k) :
    wreathMk g.firstLevelPerm g.restrictLetter = g :=
  ext_wreath (firstLevelPerm_wreathMk _ _) (restrictLetter_wreathMk _ _)
@[simp, grind =] theorem wreathMk_one :
    wreathMk (1 : Equiv.Perm (X k)) (1 : X k → SphericalTreeAut X (k + 1)) = 1 :=
  ext_wreath (by simp) (fun _ ↦ by simp)
@[simp, grind =] theorem wreathMk_mul (σ₁ σ₂ : Equiv.Perm (X k))
    (f₁ f₂ : X k → SphericalTreeAut X (k + 1)) :
    wreathMk σ₁ f₁ * wreathMk σ₂ f₂ = wreathMk (σ₁ * σ₂) (fun x ↦ f₁ (σ₂ x) * f₂ x) :=
  ext_wreath (by simp) (fun _ ↦ by simp)
@[simp, grind =] theorem wreathMk_inv (σ : Equiv.Perm (X k))
    (f : X k → SphericalTreeAut X (k + 1)) :
    (wreathMk σ f)⁻¹ = wreathMk σ⁻¹ (fun x ↦ (f (σ⁻¹ x))⁻¹) :=
  ext_wreath (by simp) (fun _ ↦ by simp)

/-- If the level-$k$ alphabet `X k` is nontrivial, then `SphericalTreeAut X k` is nontrivial. -/
instance instNontrivial [Nontrivial (X k)] : Nontrivial (SphericalTreeAut X k) := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (X k)
  refine ⟨⟨wreathMk (Equiv.swap x y) 1, 1, fun h ↦ hxy.symm ?_⟩⟩
  simpa using congrArg (fun g : SphericalTreeAut X k ↦ g.firstLevelPerm x) h

/-- Rooted automorphism acting on the first letter by `σ` and trivially on deeper subtrees. -/
def rootedAut (σ : Equiv.Perm (X k)) : SphericalTreeAut X k := wreathMk σ 1

/-- Definitional unfolding of `rootedAut σ` as `wreathMk σ 1`. -/
theorem rootedAut_def (σ : Equiv.Perm (X k)) : rootedAut (X := X) σ = wreathMk σ 1 := by rfl

/-- `rootedAut σ` acts on `.cons x w` by `.cons (σ x) w`. -/
theorem rootedAut_cons (σ : Equiv.Perm (X k)) (x : X k) (w : SphericalWord X (k + 1)) :
    rootedAut σ (.cons x w) = .cons (σ x) w := by rfl

@[simp, grind =] theorem firstLevelPerm_rootedAut (σ : Equiv.Perm (X k)) :
    (rootedAut (X := X) σ).firstLevelPerm = σ := firstLevelPerm_wreathMk σ 1
@[simp, grind =] theorem restrictLetter_rootedAut (σ : Equiv.Perm (X k)) (x : X k) :
    (rootedAut (X := X) σ).restrictLetter x = 1 := restrictLetter_wreathMk σ 1 x

/-- Canonical embedding `Equiv.Perm (X k) →* SphericalTreeAut X k` of rooted automorphisms. -/
def rootedAutHom : Equiv.Perm (X k) →* SphericalTreeAut X k where
  toFun := rootedAut
  map_one' := wreathMk_one
  map_mul' _ _ := by apply ext_wreath <;> simp

@[simp, grind =] theorem rootedAutHom_apply (σ : Equiv.Perm (X k)) :
    rootedAutHom (X := X) σ = rootedAut σ := by rfl

/-- The rooted automorphism embedding `rootedAutHom` is injective. -/
theorem rootedAutHom_injective : Function.Injective (rootedAutHom (X := X) (k := k)) :=
  fun _ _ h ↦ by simpa using congrArg firstLevelPerm h

/-- Canonical permutation wreath product isomorphism
$\mathrm{Aut}(T_k) \simeq \mathrm{Aut}(T_{k+1}) \wr \mathrm{Sym}(X_k)$. -/
def wreathMulEquiv :
    SphericalTreeAut X k ≃* TauCeti.WreathProduct (SphericalTreeAut X (k + 1)) (X k) where
  toFun g := ⟨fun y ↦ g.restrictLetter (g.firstLevelPerm⁻¹ y), g.firstLevelPerm⟩
  invFun w := wreathMk w.right (fun x ↦ w.left (w.right x))
  left_inv g := by simp
  right_inv w := by
    apply SemidirectProduct.ext
    · funext y; simp
    · exact firstLevelPerm_wreathMk w.right (fun x ↦ w.left (w.right x))
  map_mul' g h := by
    apply SemidirectProduct.ext
    · funext y
      simp [TauCeti.PermutationWreathProduct.mul_left, mul_inv_rev, Equiv.Perm.smul_def]
    · exact firstLevelPerm_mul g h

@[simp, grind =] theorem wreathMulEquiv_apply_left (g : SphericalTreeAut X k) (y : X k) :
    (wreathMulEquiv g).left y = g.restrictLetter (g.firstLevelPerm⁻¹ y) := by rfl
@[simp, grind =] theorem wreathMulEquiv_apply_right (g : SphericalTreeAut X k) :
    (wreathMulEquiv g).right = g.firstLevelPerm := by rfl
@[simp, grind =] theorem firstLevelPerm_wreathMulEquiv_symm
    (w : TauCeti.WreathProduct (SphericalTreeAut X (k + 1)) (X k)) :
    (wreathMulEquiv.symm w).firstLevelPerm = w.right :=
  firstLevelPerm_wreathMk w.right (fun x ↦ w.left (w.right x))
@[simp, grind =] theorem restrictLetter_wreathMulEquiv_symm
    (w : TauCeti.WreathProduct (SphericalTreeAut X (k + 1)) (X k)) (x : X k) :
    (wreathMulEquiv.symm w).restrictLetter x = w.left (w.right x) :=
  restrictLetter_wreathMk w.right (fun x ↦ w.left (w.right x)) x

/-- Action of `wreathMulEquiv.symm w` on `.cons x v`. -/
theorem wreathMulEquiv_symm_apply_cons
    (w : TauCeti.WreathProduct (SphericalTreeAut X (k + 1)) (X k)) (x : X k)
    (v : SphericalWord X (k + 1)) :
    wreathMulEquiv.symm w (.cons x v) = .cons (w.right x) (w.left (w.right x) v) := by rfl

/-- Level-$n$ stabilizer $\mathrm{St}_G(n) := G \cap \ker(\pi_n)$ of $G \le \mathrm{Aut}(T_k)$. -/
def levelStabilizer (G : Subgroup (SphericalTreeAut X k)) (n : ℕ) :
    Subgroup (SphericalTreeAut X k) := G ⊓ (levelHom n).ker

/-- Definitional unfolding of `levelStabilizer G n`. -/
theorem levelStabilizer_def (G : Subgroup (SphericalTreeAut X k)) (n : ℕ) :
    levelStabilizer G n = G ⊓ (levelHom n).ker := by rfl

@[simp, grind =] theorem mem_levelStabilizer_iff {G : Subgroup (SphericalTreeAut X k)}
    {g : SphericalTreeAut X k} :
    g ∈ levelStabilizer G n ↔ g ∈ G ∧ levelHom n g = 1 := by rfl

/-- Characterization of the first-level stabilizer via `firstLevelPerm`. -/
theorem mem_levelStabilizer_one_iff {G : Subgroup (SphericalTreeAut X k)}
    {g : SphericalTreeAut X k} :
    g ∈ levelStabilizer G 1 ↔ g ∈ G ∧ g.firstLevelPerm = 1 := by
  rw [mem_levelStabilizer_iff]
  refine and_congr_right' ?_
  rw [← firstLevelHom_apply]
  exact (MulEquiv.map_eq_one_iff (SphericalPrefix.singletonEquiv X k).symm.permCongrHom).symm

/-- Canonical isomorphism identifying the full first-level stabilizer
$\mathrm{St}_{\mathrm{Aut}(T_k)}(1)$ with $\prod_{x \in X_k} \mathrm{Aut}(T_{k+1})$. -/
def levelStabilizerOneMulEquiv :
    levelStabilizer (⊤ : Subgroup (SphericalTreeAut X k)) 1 ≃*
      (X k → SphericalTreeAut X (k + 1)) where
  toFun g x := g.1.restrictLetter x
  invFun f := ⟨wreathMk 1 f, mem_levelStabilizer_one_iff.mpr ⟨Subgroup.mem_top _, by simp⟩⟩
  left_inv g := by
    apply Subtype.ext
    have hg : g.1.firstLevelPerm = 1 := (mem_levelStabilizer_one_iff.mp g.2).2
    simpa [hg] using wreathMk_firstLevelPerm_restrictLetter g.1
  right_inv f := funext fun x ↦ restrictLetter_wreathMk 1 f x
  map_mul' g h := by
    funext x
    have hh : h.1.firstLevelPerm = 1 := (mem_levelStabilizer_one_iff.mp h.2).2
    change (g.1 * h.1).restrictLetter x = g.1.restrictLetter x * h.1.restrictLetter x
    rw [restrictLetter_mul, hh, Equiv.Perm.one_apply]

@[simp, grind =] theorem levelStabilizerOneMulEquiv_apply
    (g : levelStabilizer (⊤ : Subgroup (SphericalTreeAut X k)) 1) (x : X k) :
    levelStabilizerOneMulEquiv g x = g.1.restrictLetter x := by rfl
@[simp, grind =] theorem levelStabilizerOneMulEquiv_symm_val
    (f : X k → SphericalTreeAut X (k + 1)) :
    (levelStabilizerOneMulEquiv.symm f).1 = wreathMk 1 f := by rfl

/-- Projection homomorphism from the first-level stabilizer to the section at $x \in X_k$. -/
def restrictLetterHom (x : X k) :
    levelStabilizer (⊤ : Subgroup (SphericalTreeAut X k)) 1 →* SphericalTreeAut X (k + 1) :=
  (Pi.evalMonoidHom (fun _ : X k ↦ SphericalTreeAut X (k + 1)) x).comp
    levelStabilizerOneMulEquiv.toMonoidHom

@[simp, grind =] theorem restrictLetterHom_apply (x : X k)
    (g : levelStabilizer (⊤ : Subgroup (SphericalTreeAut X k)) 1) :
    restrictLetterHom x g = g.1.restrictLetter x := by rfl

/-- Multi-step vertex section $g|_v \in \mathrm{Aut}(T_{\mathrm{endLevel}(v)})$ along
$v \in \mathrm{SphericalWord}\;X\;k$. -/
def restrict : {k : ℕ} → SphericalTreeAut X k →
    (v : SphericalWord X k) → SphericalTreeAut X v.endLevel
  | _, g, .nil => g
  | _, g, .cons x v => (g.restrictLetter x).restrict v

@[simp, grind =] theorem restrict_nil (g : SphericalTreeAut X k) : g.restrict .nil = g := by rfl
@[simp, grind =] theorem restrict_cons (g : SphericalTreeAut X k) (x : X k)
    (v : SphericalWord X (k + 1)) :
    g.restrict (.cons x v) = (g.restrictLetter x).restrict v := by rfl
@[simp, grind =] theorem one_restrict (v : SphericalWord X k) :
    (1 : SphericalTreeAut X k).restrict v = 1 := by
  induction v with | nil => exact restrict_nil 1 | cons _ _ ih => simp [ih]; rfl

private theorem append_castLevel_of_eq {u₁ u₂ : SphericalWord X k} (hu : u₁ = u₂)
    {m : ℕ} (h₁ : m = u₁.endLevel) (h₂ : m = u₂.endLevel) (w : SphericalWord X m) :
    u₁.append (SphericalWord.castLevel h₁ w) = u₂.append (SphericalWord.castLevel h₂ w) := by
  subst hu; rfl

private theorem castLevel_restrict_of_eq (g : SphericalTreeAut X k)
    {u₁ u₂ : SphericalWord X k} (hu : u₁ = u₂) {m : ℕ}
    (h₁ : u₁.endLevel = m) (h₂ : u₂.endLevel = m) :
    castLevel h₁ (g.restrict u₁) = castLevel h₂ (g.restrict u₂) := by
  subst hu; rfl

/-- Prefix-section action identity on concatenated spherical words. -/
theorem apply_append (g : SphericalTreeAut X k) (v : SphericalWord X k)
    (w : SphericalWord X v.endLevel) :
    g (v.append w) =
      (g v).append (SphericalWord.castLevel (g.endLevel_apply v).symm (g.restrict v w)) := by
  induction v with
  | nil =>
    have h1 := append_castLevel_of_eq g.apply_nil (g.endLevel_apply .nil).symm rfl (g w)
    exact h1.symm
  | cons x v ih =>
    have h1 := append_castLevel_of_eq (g.apply_cons x v)
      (g.endLevel_apply (.cons x v)).symm ((g.restrictLetter x).endLevel_apply v).symm
      ((g.restrictLetter x).restrict v w)
    exact (apply_cons g x (v.append w)).trans
      ((congrArg (SphericalWord.cons (g.firstLevelPerm x)) (ih (g.restrictLetter x) w)).trans
        h1.symm)

@[simp, grind =] theorem restrict_append (g : SphericalTreeAut X k) (v : SphericalWord X k)
    (w : SphericalWord X v.endLevel) :
    castLevel (SphericalWord.endLevel_append v w) (g.restrict (v.append w)) =
      (g.restrict v).restrict w := by
  induction v with
  | nil =>
    dsimp only [SphericalWord.endLevel] at *
    exact (castLevel_restrict_of_eq g (SphericalWord.nil_append w) _ rfl).trans (by simp)
  | cons x v ih =>
    dsimp only [SphericalWord.endLevel] at *
    exact (castLevel_restrict_of_eq g (SphericalWord.cons_append x v w) _
      (SphericalWord.endLevel_append v w)).trans (ih (g.restrictLetter x) w)

@[simp, grind =] theorem restrict_mul (g h : SphericalTreeAut X k) (v : SphericalWord X k) :
    (g * h).restrict v = castLevel (h.endLevel_apply v) (g.restrict (h v)) * h.restrict v := by
  induction v with
  | nil =>
    have h1 := castLevel_restrict_of_eq g h.apply_nil (h.endLevel_apply .nil) rfl
    rw [restrict_nil, restrict_nil, h1, castLevel_self, restrict_nil]; rfl
  | cons x v ih =>
    rw [restrict_cons, restrictLetter_mul, ih, restrict_cons]
    have h1 := castLevel_restrict_of_eq g (h.apply_cons x v)
      (h.endLevel_apply (.cons x v)) ((h.restrictLetter x).endLevel_apply v)
    rw [h1, restrict_cons]; rfl

/-- Fixed-length prefix section $g|_v \in \mathrm{Aut}(T_{k+n})$ for
$v \in \mathrm{SphericalPrefix}\;X\;k\;n$. -/
def restrictPrefix (g : SphericalTreeAut X k) (v : SphericalPrefix X k n) :
    SphericalTreeAut X (k + n) :=
  castLevel v.endLevel_toWord (g.restrict v.toWord)

@[simp, grind =] theorem restrictPrefix_nil (g : SphericalTreeAut X k) :
    g.restrictPrefix .nil = g := by
  rw [restrictPrefix]
  exact castLevel_restrict_of_eq g SphericalPrefix.toWord_nil _ rfl
@[simp, grind =] theorem restrictPrefix_cons (g : SphericalTreeAut X k) (x : X k)
    (v : SphericalPrefix X (k + 1) n) :
    g.restrictPrefix (.cons x v) =
      castLevel (Nat.add_right_comm k 1 n) ((g.restrictLetter x).restrictPrefix v) := by
  rw [restrictPrefix, restrictPrefix, castLevel_trans,
    castLevel_restrict_of_eq g (SphericalPrefix.toWord_cons x v) _
      (v.endLevel_toWord.trans (Nat.add_right_comm k 1 n))]
  rfl
@[simp, grind =] theorem one_restrictPrefix (v : SphericalPrefix X k n) :
    (1 : SphericalTreeAut X k).restrictPrefix v = 1 := by simp [restrictPrefix]
@[simp, grind =] theorem restrictPrefix_mul (g h : SphericalTreeAut X k)
    (v : SphericalPrefix X k n) :
    (g * h).restrictPrefix v = g.restrictPrefix (levelHom n h v) * h.restrictPrefix v := by
  rw [restrictPrefix, restrict_mul, map_mul, castLevel_trans]
  have h1 := castLevel_restrict_of_eq g (toWord_levelHom n h v).symm
    ((h.endLevel_apply v.toWord).trans v.endLevel_toWord) (levelHom n h v).endLevel_toWord
  rw [h1]; rfl
@[simp, grind =] theorem restrictPrefix_inv (g : SphericalTreeAut X k)
    (v : SphericalPrefix X k n) :
    g⁻¹.restrictPrefix v = (g.restrictPrefix ((levelHom n g)⁻¹ v))⁻¹ := by
  apply mul_left_cancel (a := g.restrictPrefix ((levelHom n g)⁻¹ v))
  rw [← map_inv, ← restrictPrefix_mul, mul_inv_cancel, one_restrictPrefix, mul_inv_cancel]
/-- Prefix section along a singleton prefix agrees with `restrictLetter`. -/
@[grind =] theorem restrictPrefix_singletonEquiv (g : SphericalTreeAut X k) (x : X k) :
    g.restrictPrefix (SphericalPrefix.singletonEquiv X k x) = g.restrictLetter x := by
  rw [restrictPrefix]
  exact castLevel_restrict_of_eq g (SphericalPrefix.toWord_singletonEquiv X k x) _ rfl

/-! ### 5. Bridges to Regular Rooted Trees, Periodic Shifts, and Block Grouping -/

private def mulEquivOfWordEquiv (φ : SphericalWord X k₁ ≃ SphericalWord Y k₂)
    (hlen : ∀ v, (φ v).length = v.length)
    (hpref : ∀ v w, (φ v).IsPrefix (φ w) ↔ v.IsPrefix w) :
    SphericalTreeAut X k₁ ≃* SphericalTreeAut Y k₂ where
  toFun g :=
    ⟨φ.permCongr g.1,
      fun w ↦ by
        rw [Equiv.permCongr_apply, hlen, g.2.1]
        exact (hlen (φ.symm w)).symm.trans (by simp),
      fun {v w} hvw ↦ by
        rw [Equiv.permCongr_apply, Equiv.permCongr_apply, hpref]
        exact g.2.2 ((hpref (φ.symm v) (φ.symm w)).mp (by simpa using hvw))⟩
  invFun h :=
    ⟨φ.symm.permCongr h.1,
      fun v ↦ by
        have hs : ∀ w, (φ.symm w).length = w.length :=
          fun w ↦ (hlen (φ.symm w)).symm.trans (by simp)
        rw [Equiv.permCongr_apply, hs, h.2.1]; simpa using hlen v,
      fun {v w} hvw ↦ by
        rw [Equiv.permCongr_apply, Equiv.permCongr_apply, ← hpref]
        simpa using h.2.2 ((hpref v w).mpr hvw)⟩
  left_inv g := Subtype.ext (Equiv.ext fun v ↦ by simp [Equiv.permCongr_apply])
  right_inv h := Subtype.ext (Equiv.ext fun w ↦ by simp [Equiv.permCongr_apply])
  map_mul' g₁ g₂ := Subtype.ext (Equiv.permCongr_mul φ g₁.1 g₂.1)

private theorem mulEquivOfWordEquiv_apply (φ : SphericalWord X k₁ ≃ SphericalWord Y k₂)
    (hlen : ∀ v, (φ v).length = v.length) (hpref : ∀ v w, (φ v).IsPrefix (φ w) ↔ v.IsPrefix w)
    (g : SphericalTreeAut X k₁) (v : SphericalWord X k₁) :
    mulEquivOfWordEquiv φ hlen hpref g (φ v) = φ (g v) := by
  change φ (g (φ.symm (φ v))) = φ (g v); simp

/-- Canonical group isomorphism `SphericalTreeAut (fun _ ↦ α) k ≃* TreeAut α`. -/
def constMulEquiv (α : Type u) (k : ℕ) : SphericalTreeAut (fun _ ↦ α) k ≃* TreeAut α where
  toFun g :=
    ⟨(SphericalWord.constEquiv α k).permCongr g.1,
      fun w ↦ by
        rw [Equiv.permCongr_apply, SphericalWord.length_constEquiv, g.2.1]
        simpa using (SphericalWord.length_constEquiv α k
          ((SphericalWord.constEquiv α k).symm w)).symm,
      fun {v w} hvw ↦ by
        rw [Equiv.permCongr_apply, Equiv.permCongr_apply, SphericalWord.constEquiv_isPrefix_iff]
        exact g.2.2 ((SphericalWord.constEquiv_isPrefix_iff α k).mp (by simpa using hvw))⟩
  invFun h :=
    ⟨(SphericalWord.constEquiv α k).symm.permCongr h.1,
      fun v ↦ by
        have hs : ∀ l : List α, ((SphericalWord.constEquiv α k).symm l).length = l.length :=
          fun l ↦ (SphericalWord.length_constEquiv α k _).symm.trans (by simp)
        rw [Equiv.permCongr_apply, hs, h.2.1]; simp,
      fun {v w} hvw ↦ by
        rw [Equiv.permCongr_apply, Equiv.permCongr_apply,
          ← SphericalWord.constEquiv_isPrefix_iff α k]
        simpa using h.2.2 ((SphericalWord.constEquiv_isPrefix_iff α k).mpr hvw)⟩
  left_inv g := Subtype.ext (Equiv.ext fun v ↦ by simp [Equiv.permCongr_apply])
  right_inv h := Subtype.ext (Equiv.ext fun l ↦ by simp [Equiv.permCongr_apply])
  map_mul' g₁ g₂ := Subtype.ext (Equiv.permCongr_mul _ g₁.1 g₂.1)

@[simp, grind =] theorem constMulEquiv_apply_constEquiv (α : Type u) (k : ℕ)
    (g : SphericalTreeAut (fun _ ↦ α) k) (v : SphericalWord (fun _ ↦ α) k) :
    constMulEquiv α k g (SphericalWord.constEquiv α k v) =
      SphericalWord.constEquiv α k (g v) := by
  change SphericalWord.constEquiv α k (g ((SphericalWord.constEquiv α k).symm
    (SphericalWord.constEquiv α k v))) = _; simp

@[simp, grind =] theorem firstLevelPerm_constMulEquiv (α : Type u) (k : ℕ)
    (g : SphericalTreeAut (fun _ ↦ α) k) :
    (constMulEquiv α k g).firstLevelPerm = g.firstLevelPerm := by
  ext x; simpa using constMulEquiv_apply_constEquiv α k g (.cons x .nil)

@[simp, grind =] theorem restrictLetter_constMulEquiv (α : Type u) (k : ℕ)
    (g : SphericalTreeAut (fun _ ↦ α) k) (x : α) :
    (constMulEquiv α k g).restrictLetter x = constMulEquiv α (k + 1) (g.restrictLetter x) := by
  ext1 l; obtain ⟨v, rfl⟩ := (SphericalWord.constEquiv α (k + 1)).surjective l
  simpa using constMulEquiv_apply_constEquiv α k g (.cons x v)

@[simp, grind =] theorem constMulEquiv_wreathMk (α : Type u) (k : ℕ) (σ : Equiv.Perm α)
    (f : α → SphericalTreeAut (fun _ ↦ α) (k + 1)) :
    constMulEquiv α k (wreathMk σ f) =
      TreeAut.wreathMk σ (fun x ↦ constMulEquiv α (k + 1) (f x)) := by
  rw [← TreeAut.wreathMk_firstLevelPerm_restrictLetter (constMulEquiv α k (wreathMk σ f))]
  simp only [firstLevelPerm_constMulEquiv, firstLevelPerm_wreathMk]
  congr 1; funext x; simp

@[simp, grind =] theorem constMulEquiv_rootedAut (α : Type u) (k : ℕ) (σ : Equiv.Perm α) :
    constMulEquiv α k (rootedAut (X := fun _ ↦ α) σ) = TreeAut.wreathMk σ 1 := by
  rw [rootedAut_def, constMulEquiv_wreathMk]; congr 1; funext x; exact map_one _

/-- Group isomorphism `SphericalTreeAut X k ≃* SphericalTreeAut Y k` induced by
`e : ∀ i, X i ≃ Y i`. -/
def congrMulEquiv (e : ∀ i, X i ≃ Y i) (k : ℕ) :
    SphericalTreeAut X k ≃* SphericalTreeAut Y k :=
  mulEquivOfWordEquiv (SphericalWord.congrEquiv e k)
    (SphericalWord.length_congrEquiv e k)
    (fun _ _ ↦ SphericalWord.congrEquiv_isPrefix_iff e k)

private theorem congrMulEquiv_apply_congrEquiv (e : ∀ i, X i ≃ Y i) (k : ℕ)
    (g : SphericalTreeAut X k) (v : SphericalWord X k) :
    congrMulEquiv e k g (SphericalWord.congrEquiv e k v) =
      SphericalWord.congrEquiv e k (g v) := by
  exact mulEquivOfWordEquiv_apply _ _ _ g v

@[simp, grind =] theorem firstLevelPerm_congrMulEquiv (e : ∀ i, X i ≃ Y i) (k : ℕ)
    (g : SphericalTreeAut X k) :
    (congrMulEquiv e k g).firstLevelPerm = (e k).permCongr g.firstLevelPerm := by
  ext y; obtain ⟨x, rfl⟩ := (e k).surjective y
  have h := congrMulEquiv_apply_congrEquiv e k g (.cons x .nil)
  rw [SphericalWord.congrEquiv_cons, apply_cons, apply_cons, SphericalWord.congrEquiv_cons] at h
  simpa [Equiv.permCongr_apply] using (SphericalWord.cons.inj h).1

@[simp, grind =] theorem restrictLetter_congrMulEquiv (e : ∀ i, X i ≃ Y i) (k : ℕ)
    (g : SphericalTreeAut X k) (x : X k) :
    (congrMulEquiv e k g).restrictLetter (e k x) =
      congrMulEquiv e (k + 1) (g.restrictLetter x) := by
  ext w; obtain ⟨v, rfl⟩ := (SphericalWord.congrEquiv e (k + 1)).surjective w
  have h := congrMulEquiv_apply_congrEquiv e k g (.cons x v)
  rw [SphericalWord.congrEquiv_cons, apply_cons, apply_cons, SphericalWord.congrEquiv_cons] at h
  exact (SphericalWord.cons.inj h).2.trans (congrMulEquiv_apply_congrEquiv e (k + 1) _ v).symm

@[simp, grind =] theorem congrMulEquiv_wreathMk (e : ∀ i, X i ≃ Y i) (k : ℕ)
    (σ : Equiv.Perm (X k)) (f : X k → SphericalTreeAut X (k + 1)) :
    congrMulEquiv e k (wreathMk σ f) =
      wreathMk ((e k).permCongr σ) (fun y ↦ congrMulEquiv e (k + 1) (f ((e k).symm y))) := by
  apply ext_wreath
  · simp
  · intro y; obtain ⟨x, rfl⟩ := (e k).surjective y; simp

@[simp, grind =] theorem congrMulEquiv_rootedAut (e : ∀ i, X i ≃ Y i) (k : ℕ)
    (σ : Equiv.Perm (X k)) :
    congrMulEquiv e k (rootedAut σ) = rootedAut ((e k).permCongr σ) := by
  apply ext_wreath
  · simp
  · intro y; obtain ⟨x, rfl⟩ := (e k).surjective y; simp

/-- Periodic shift isomorphism `SphericalTreeAut X (k + M) ≃* SphericalTreeAut X k` induced by
`e : ∀ i, X (i + M) ≃ X i`. -/
def shiftMulEquiv (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (k : ℕ) :
    SphericalTreeAut X (k + M) ≃* SphericalTreeAut X k :=
  mulEquivOfWordEquiv (SphericalWord.shiftEquiv M e k)
    (SphericalWord.length_shiftEquiv M e k)
    (fun _ _ ↦ SphericalWord.shiftEquiv_isPrefix_iff M e k)

private theorem shiftMulEquiv_apply_shiftEquiv (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (k : ℕ)
    (g : SphericalTreeAut X (k + M)) (v : SphericalWord X (k + M)) :
    shiftMulEquiv M e k g (SphericalWord.shiftEquiv M e k v) =
      SphericalWord.shiftEquiv M e k (g v) := by
  exact mulEquivOfWordEquiv_apply _ _ _ g v

@[simp, grind =] theorem firstLevelPerm_shiftMulEquiv (M : ℕ) (e : ∀ i, X (i + M) ≃ X i)
    (k : ℕ) (g : SphericalTreeAut X (k + M)) :
    (shiftMulEquiv M e k g).firstLevelPerm = (e k).permCongr g.firstLevelPerm := by
  ext y; obtain ⟨x, rfl⟩ := (e k).surjective y
  have h := shiftMulEquiv_apply_shiftEquiv M e k g (.cons x .nil)
  rw [SphericalWord.shiftEquiv_cons, apply_cons, apply_cons, SphericalWord.shiftEquiv_cons] at h
  simpa [Equiv.permCongr_apply] using (SphericalWord.cons.inj h).1

@[simp, grind =] theorem restrictLetter_shiftMulEquiv (M : ℕ) (e : ∀ i, X (i + M) ≃ X i)
    (k : ℕ) (g : SphericalTreeAut X (k + M)) (x : X (k + M)) :
    (shiftMulEquiv M e k g).restrictLetter (e k x) =
      shiftMulEquiv M e (k + 1) (castLevel (Nat.add_right_comm k M 1) (g.restrictLetter x)) := by
  ext w; obtain ⟨v, rfl⟩ := (SphericalWord.shiftEquiv M e (k + 1)).surjective w
  have h := shiftMulEquiv_apply_shiftEquiv M e k g
    (.cons x (SphericalWord.castLevel (Nat.add_right_comm k 1 M) v))
  rw [SphericalWord.shiftEquiv_cons, apply_cons, apply_cons, SphericalWord.shiftEquiv_cons,
    SphericalWord.castLevel_trans, SphericalWord.castLevel_self] at h
  have h2 := (SphericalWord.cons.inj h).2
  rw [shiftMulEquiv_apply_shiftEquiv, castLevel_apply]
  exact h2

private def consBlock (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (v : SphericalPrefix X 0 M)
    (w : SphericalWord X 0) : SphericalWord X 0 :=
  v.toWord.append
    (SphericalWord.castLevel v.endLevel_toWord.symm ((SphericalWord.shiftEquiv M e 0).symm w))

private theorem apply_consBlock (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (g : SphericalTreeAut X 0)
    (v : SphericalPrefix X 0 M) (w : SphericalWord X 0) :
    g (consBlock M e v w) =
      consBlock M e (levelHom M g v) (shiftMulEquiv M e 0 (g.restrictPrefix v) w) := by
  rw [consBlock, apply_append]
  have hsec :
      g.restrict v.toWord (SphericalWord.castLevel v.endLevel_toWord.symm
        ((SphericalWord.shiftEquiv M e 0).symm w)) =
      SphericalWord.castLevel v.endLevel_toWord.symm
        ((SphericalWord.shiftEquiv M e 0).symm (shiftMulEquiv M e 0 (g.restrictPrefix v) w)) := by
    have h1 := shiftMulEquiv_apply_shiftEquiv M e 0 (g.restrictPrefix v)
      ((SphericalWord.shiftEquiv M e 0).symm w)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : g.restrictPrefix v ((SphericalWord.shiftEquiv M e 0).symm w) =
        (SphericalWord.shiftEquiv M e 0).symm (shiftMulEquiv M e 0 (g.restrictPrefix v) w) := by
      rw [h1, Equiv.symm_apply_apply]
    conv_lhs at h2 => rw [restrictPrefix, castLevel_apply]
    exact (SphericalWord.castLevel v.endLevel_toWord).injective (by simpa using h2)
  rw [hsec, SphericalWord.castLevel_trans]
  exact append_castLevel_of_eq (toWord_levelHom M g v).symm _ _ _

private def blocksToWord (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) :
    List (SphericalPrefix X 0 M) → SphericalWord X 0
  | [] => .nil
  | v :: L => consBlock M e v (blocksToWord M e L)

private theorem length_blocksToWord (M : ℕ) (e : ∀ i, X (i + M) ≃ X i)
    (L : List (SphericalPrefix X 0 M)) : (blocksToWord M e L).length = L.length * M := by
  induction L with
  | nil => simp [blocksToWord]
  | cons _ _ ih =>
    simp [blocksToWord, consBlock, SphericalWord.length_shiftEquiv_symm, ih, Nat.add_mul,
      Nat.add_comm]

private def blockFun (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (g : SphericalTreeAut X 0) :
    List (SphericalPrefix X 0 M) → List (SphericalPrefix X 0 M)
  | [] => []
  | v :: L => levelHom M g v :: blockFun M e (shiftMulEquiv M e 0 (g.restrictPrefix v)) L

private theorem blockFun_one (M : ℕ) (e : ∀ i, X (i + M) ≃ X i)
    (L : List (SphericalPrefix X 0 M)) : blockFun M e 1 L = L := by
  induction L with | nil => rfl | cons _ _ ih => simp [blockFun, ih]

private theorem blockFun_mul (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (g h : SphericalTreeAut X 0)
    (L : List (SphericalPrefix X 0 M)) :
    blockFun M e (g * h) L = blockFun M e g (blockFun M e h L) := by
  induction L generalizing g h with
  | nil => rfl
  | cons v L ih => simp [blockFun, ih]

private theorem blockFun_isPrefix (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (g : SphericalTreeAut X 0)
    {L₁ L₂ : List (SphericalPrefix X 0 M)} (h : L₁ <+: L₂) :
    blockFun M e g L₁ <+: blockFun M e g L₂ := by
  induction L₁ generalizing g L₂ with
  | nil => exact List.nil_prefix
  | cons v L₁ ih =>
    rcases L₂ with _ | ⟨v₂, L₂⟩
    · simp at h
    obtain ⟨rfl, hL⟩ := List.cons_prefix_cons.mp h
    exact List.cons_prefix_cons.mpr ⟨rfl, ih _ hL⟩

private theorem blocksToWord_blockFun (M : ℕ) (e : ∀ i, X (i + M) ≃ X i)
    (g : SphericalTreeAut X 0) (L : List (SphericalPrefix X 0 M)) :
    blocksToWord M e (blockFun M e g L) = g (blocksToWord M e L) := by
  induction L generalizing g with
  | nil => simp [blockFun, blocksToWord]
  | cons v L ih => rw [blockFun, blocksToWord, blocksToWord, apply_consBlock, ih]

private def blockPerm (M : ℕ) (e : ∀ i, X (i + M) ≃ X i) (g : SphericalTreeAut X 0) :
    Equiv.Perm (List (SphericalPrefix X 0 M)) where
  toFun := blockFun M e g
  invFun := blockFun M e g⁻¹
  left_inv L := by rw [← blockFun_mul, inv_mul_cancel, blockFun_one]
  right_inv L := by rw [← blockFun_mul, mul_inv_cancel, blockFun_one]

/-- Periodic block-grouping homomorphism
`SphericalTreeAut X 0 →* TreeAut (SphericalPrefix X 0 M)` contracting every $M$ consecutive
levels of a period-$M$ spherically homogeneous tree into one level of a regular rooted tree. -/
def blockHom (M : ℕ) (hM : 0 < M) (e : ∀ i, X (i + M) ≃ X i) :
    SphericalTreeAut X 0 →* TreeAut (SphericalPrefix X 0 M) where
  toFun g :=
    ⟨blockPerm M e g,
      fun L ↦ by
        have hlen :
            (blocksToWord M e (blockFun M e g L)).length = (blocksToWord M e L).length := by
          rw [blocksToWord_blockFun, length_apply]
        rw [length_blocksToWord, length_blocksToWord] at hlen
        exact Nat.eq_of_mul_eq_mul_right hM hlen,
      fun {_ _} hL ↦ blockFun_isPrefix M e g hL⟩
  map_one' := TreeAut.ext (blockFun_one M e)
  map_mul' g h := TreeAut.ext (blockFun_mul M e g h)

/-- Action of `blockHom M hM e g` on a nonempty block list `v :: L`. -/
theorem blockHom_apply_cons (M : ℕ) (hM : 0 < M) (e : ∀ i, X (i + M) ≃ X i)
    (g : SphericalTreeAut X 0) (v : SphericalPrefix X 0 M)
    (L : List (SphericalPrefix X 0 M)) :
    blockHom M hM e g (v :: L) =
      levelHom M g v :: blockHom M hM e (shiftMulEquiv M e 0 (g.restrictPrefix v)) L := by rfl

@[simp, grind =] theorem firstLevelPerm_blockHom (M : ℕ) (hM : 0 < M)
    (e : ∀ i, X (i + M) ≃ X i) (g : SphericalTreeAut X 0) :
    (blockHom M hM e g).firstLevelPerm = levelHom M g := by
  ext v; simpa using blockHom_apply_cons M hM e g v []

@[simp, grind =] theorem restrictLetter_blockHom (M : ℕ) (hM : 0 < M)
    (e : ∀ i, X (i + M) ≃ X i) (g : SphericalTreeAut X 0) (v : SphericalPrefix X 0 M) :
    (blockHom M hM e g).restrictLetter v =
      blockHom M hM e (shiftMulEquiv M e 0 (g.restrictPrefix v)) := by
  ext1 L; simpa using blockHom_apply_cons M hM e g v L

private noncomputable def padPrefix [∀ i, Nonempty (X i)] :
    {k : ℕ} → (m : ℕ) → SphericalWord X k → SphericalPrefix X k m × SphericalWord X (k + m)
  | _, 0, v => (.nil, v)
  | k, m + 1, .nil =>
    let p := padPrefix m (.nil : SphericalWord X (k + 1))
    (.cons (Classical.arbitrary (X k)) p.1,
      SphericalWord.castLevel (Nat.add_right_comm k 1 m) p.2)
  | k, m + 1, .cons x v =>
    let p := padPrefix m v
    (.cons x p.1, SphericalWord.castLevel (Nat.add_right_comm k 1 m) p.2)

private theorem isPrefix_padPrefix [∀ i, Nonempty (X i)] {k m : ℕ} (v : SphericalWord X k) :
    v.IsPrefix ((padPrefix m v).1.toWord.append
      (SphericalWord.castLevel (padPrefix m v).1.endLevel_toWord.symm (padPrefix m v).2)) := by
  induction m generalizing k with
  | zero =>
    have h1 := append_castLevel_of_eq (X := X) (k := k)
      SphericalPrefix.toWord_nil SphericalPrefix.nil.endLevel_toWord.symm rfl v
    exact h1.symm ▸ SphericalWord.isPrefix_refl v
  | succ m ih =>
    cases v with
    | nil => exact SphericalWord.IsPrefix.nil _
    | cons x v =>
      have h1 := append_castLevel_of_eq (X := X) (k := k)
        (SphericalPrefix.toWord_cons x (padPrefix m v).1)
        (SphericalPrefix.cons x (padPrefix m v).1).endLevel_toWord.symm
        ((Nat.add_right_comm k 1 m).symm.trans (padPrefix m v).1.endLevel_toWord.symm)
        (SphericalWord.castLevel (Nat.add_right_comm k 1 m) (padPrefix m v).2)
      rw [SphericalWord.castLevel_trans] at h1
      exact h1.symm ▸ SphericalWord.IsPrefix.cons x (ih v)

private theorem length_padPrefix_snd [∀ i, Nonempty (X i)] {k m : ℕ} (v : SphericalWord X k) :
    (padPrefix m v).2.length = v.length - m := by
  induction m generalizing k with
  | zero => simp [padPrefix]
  | succ m ih =>
    cases v with
    | nil => simp [padPrefix, ih]
    | cons x v => simp [padPrefix, ih]

private theorem exists_isPrefix_blocksToWord (M : ℕ) (hM : 0 < M) (e : ∀ i, X (i + M) ≃ X i)
    [∀ i, Nonempty (X i)] :
    ∀ (m : ℕ) (v : SphericalWord X 0), v.length = m →
      ∃ L : List (SphericalPrefix X 0 M), v.IsPrefix (blocksToWord M e L) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v hvm
    cases v with
    | nil => exact ⟨[], SphericalWord.IsPrefix.nil _⟩
    | cons x u =>
      set v := SphericalWord.cons x u
      have hpos : 0 < m := hvm ▸ (by simp [v])
      let p := padPrefix M v
      have hlt : (SphericalWord.shiftEquiv M e 0 p.2).length < m := by
        rw [SphericalWord.length_shiftEquiv, length_padPrefix_snd, hvm]
        exact Nat.sub_lt hpos hM
      obtain ⟨L, hL⟩ := ih _ hlt (SphericalWord.shiftEquiv M e 0 p.2) rfl
      refine ⟨p.1 :: L, SphericalWord.isPrefix_trans (isPrefix_padPrefix (m := M) v) ?_⟩
      rw [blocksToWord, consBlock, SphericalWord.append_isPrefix_append_iff,
        SphericalWord.castLevel_isPrefix_iff, ← SphericalWord.shiftEquiv_isPrefix_iff M e 0,
        Equiv.apply_symm_apply]
      exact hL

/-- When every level alphabet `X i` is nonempty, `blockHom M hM e` is injective. -/
theorem blockHom_injective (M : ℕ) (hM : 0 < M) (e : ∀ i, X (i + M) ≃ X i)
    [∀ i, Nonempty (X i)] : Function.Injective (blockHom M hM e) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  ext v
  obtain ⟨L, hv⟩ := exists_isPrefix_blocksToWord M hM e v.length v rfl
  have hgw : g (blocksToWord M e L) = blocksToWord M e L := by
    have h1 : blocksToWord M e (blockHom M hM e g L) = g (blocksToWord M e L) :=
      blocksToWord_blockFun M e g L
    rw [hg, TreeAut.one_apply] at h1
    exact h1.symm
  exact (hgw ▸ g.isPrefix_apply hv).eq_of_length_eq hv (g.length_apply v)

/-- If a subgroup $G \le \mathrm{Aut}(T_0)$ is closed under period-$M$ shifted prefix sections,
then its image under `blockHom M hM e` is a self-similar subgroup of
`TreeAut (SphericalPrefix X 0 M)`. -/
theorem isSelfSimilar_map_blockHom (M : ℕ) (hM : 0 < M) (e : ∀ i, X (i + M) ≃ X i)
    (G : Subgroup (SphericalTreeAut X 0))
    (hG : ∀ g ∈ G, ∀ v : SphericalPrefix X 0 M, shiftMulEquiv M e 0 (g.restrictPrefix v) ∈ G) :
    TreeAut.IsSelfSimilar (G.map (blockHom M hM e)) := by
  rw [TreeAut.isSelfSimilar_iff_forall_restrictLetter]
  rintro _ ⟨g, hg, rfl⟩ v
  rw [restrictLetter_blockHom]
  exact ⟨shiftMulEquiv M e 0 (g.restrictPrefix v), hG g hg v, rfl⟩

end SphericalTreeAut

/-- Over a nontrivial level-$k$ alphabet `X k`, there exists a non-identity permutation of
`SphericalWord X k` satisfying `IsSphericalTreeAutPerm`. -/
theorem exists_ne_one_isSphericalTreeAutPerm {X : ℕ → Type u} {k : ℕ} [Nontrivial (X k)] :
    ∃ g : Equiv.Perm (SphericalWord X k), g ≠ 1 ∧ IsSphericalTreeAutPerm g := by
  obtain ⟨g, hg⟩ := exists_ne (1 : SphericalTreeAut X k)
  exact ⟨SphericalTreeAut.toPerm g, fun h ↦ hg (SphericalTreeAut.toPerm_injective
    (h.trans (map_one SphericalTreeAut.toPerm).symm)), g.2⟩

end TreeAut
