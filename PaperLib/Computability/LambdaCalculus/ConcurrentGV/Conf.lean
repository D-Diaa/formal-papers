module

public import PaperLib.Computability.LambdaCalculus.ConcurrentGV.TermStep

/-!
# Concurrent GV Markers, Buffered Messages, Configurations, and Structural Congruence

This module formalizes thread markers (`ConcurrentGV.Marker` and `Marker.add?`/`Marker.Add`),
buffered messages (`ConcurrentGV.Msg`), Concurrent GV configurations (`ConcurrentGV.Conf`),
thread and configuration evaluation contexts (`ConcurrentGV.ThreadCtx`, `ConcurrentGV.ConfCtx`),
and configuration structural congruence (`ConcurrentGV.ConfStructCong`).

## Main declarations

- `ConcurrentGV.Marker`: thread markers `main` (`◆`) and `child` (`◇`), with `instInhabited`,
  `instNontrivial`, partial addition `Marker.add?`, and relational composition `Marker.Add`
  characterized by `Marker.add_iff`.
- `ConcurrentGV.Msg`: buffered messages carrying either a term or a branch label, with `Msg.fn`,
  `Msg.perm`, `Msg.substTerm`, and `Msg.substName`.
- `ConcurrentGV.Conf`: Concurrent GV configurations (`thread`, `par`, `res`, `esub`), with
  `instInhabited`, `instNontrivial`, `Conf.size`, `Conf.size_pos`, `Conf.size_rec`, `Conf.fn`,
  `Conf.perm`, `Conf.substTerm`, and `Conf.substName`.
- `ConcurrentGV.ThreadCtx`, `ConcurrentGV.ConfCtx`: thread and configuration evaluation contexts
  with `fill`, `fn`, `perm`, `holeBinders`, `HoleNotUnderSub`, and `fn_fill_eq`.
- `ConcurrentGV.ConfStructCong`: configuration structural congruence `≡C` with `equivalence`,
  `fill` (closure under `ConfCtx`), and `fn_eq` (free-name invariance).
-/

public section

universe u v

namespace ConcurrentGV

/-! ### Thread Markers -/

/-- Thread marker distinguishing the unique main thread (`◆`) from child threads (`◇`). -/
inductive Marker : Type
  /-- Main thread marker `◆`. -/
  | main : Marker
  /-- Child thread marker `◇`. -/
  | child : Marker
  deriving DecidableEq, Repr

namespace Marker

/-- Child marker `Marker.child` provides a canonical `Inhabited` instance. -/
instance instInhabited : Inhabited Marker := ⟨.child⟩

/-- `Marker` is nontrivial since `.main ≠ .child`. -/
instance instNontrivial : Nontrivial Marker :=
  ⟨⟨.main, .child, fun h ↦ by cases h⟩⟩

/-- Partial addition `φ₁ + φ₂` on thread markers, undefined when combining two main markers. -/
def add? : Marker → Marker → Option Marker
  | .main, .child => some .main
  | .child, .main => some .main
  | .child, .child => some .child
  | .main, .main => none

/-- Definitional unfolding of `Marker.add?`. -/
theorem add?_def (φ₁ φ₂ : Marker) :
    φ₁.add? φ₂ = match φ₁, φ₂ with
      | .main, .child => some .main
      | .child, .main => some .main
      | .child, .child => some .child
      | .main, .main => none := by
  cases φ₁ <;> cases φ₂ <;> rfl

@[simp] theorem add?_main_child : Marker.main.add? .child = some .main := by rw [add?]

@[simp] theorem add?_child_main : Marker.child.add? .main = some .main := by rw [add?]

@[simp] theorem add?_child_child : Marker.child.add? .child = some .child := by rw [add?]

@[simp] theorem add?_main_main : Marker.main.add? .main = none := by rw [add?]

/-- Relational composition `Add φ₁ φ₂ φ₃` expressing that `φ₁ + φ₂ = φ₃` is defined. -/
inductive Add : Marker → Marker → Marker → Prop
  | main_child : Add .main .child .main
  | child_main : Add .child .main .main
  | child_child : Add .child .child .child

/-- Characterization of relational marker addition `Marker.Add`. -/
@[simp] theorem add_iff (φ₁ φ₂ φ₃ : Marker) :
    Add φ₁ φ₂ φ₃ ↔
      (φ₁ = .main ∧ φ₂ = .child ∧ φ₃ = .main) ∨
      (φ₁ = .child ∧ φ₂ = .main ∧ φ₃ = .main) ∨
      (φ₁ = .child ∧ φ₂ = .child ∧ φ₃ = .child) := by
  constructor
  · intro h
    cases h <;> simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact .main_child
    · exact .child_main
    · exact .child_child

/-- Equivalence between partial marker addition `add?` and relational `Add`. -/
theorem add?_eq_some_iff (φ₁ φ₂ φ₃ : Marker) :
    φ₁.add? φ₂ = some φ₃ ↔ Add φ₁ φ₂ φ₃ := by
  cases φ₁ <;> cases φ₂ <;> cases φ₃ <;> simp

end Marker

/-! ### Buffered Messages -/

/-- Messages stored in directed channel buffers: either a runtime term `M` or a label `ℓ`. -/
inductive Msg (Name : Type u) (Label : Type v) : Type (max u v)
  /-- Transmitted runtime term `M`. -/
  | term (val : Term Name Label) : Msg Name Label
  /-- Transmitted selection label `ℓ`. -/
  | label (lbl : Label) : Msg Name Label

namespace Msg

/-- Unit-term message provides a canonical `Inhabited` instance. -/
instance instInhabited {Name : Type u} {Label : Type v} : Inhabited (Msg Name Label) :=
  ⟨.term .unit⟩

/-- Free names occurring in a buffered message. -/
def fn {Name : Type u} {Label : Type v} [DecidableEq Name] : Msg Name Label → Finset Name
  | .term M => M.fn
  | .label _ => ∅

/-- Definitional unfolding of `Msg.fn`. -/
theorem fn_def {Name : Type u} {Label : Type v} [DecidableEq Name] (m : Msg Name Label) :
    m.fn = match m with
      | .term M => M.fn
      | .label _ => ∅ := by
  cases m <;> rfl

@[simp] theorem fn_term {Name : Type u} {Label : Type v} [DecidableEq Name] (M : Term Name Label) :
    (Msg.term M : Msg Name Label).fn = M.fn := by rw [fn]

@[simp] theorem fn_label {Name : Type u} {Label : Type v} [DecidableEq Name] (ℓ : Label) :
    (Msg.label ℓ : Msg Name Label).fn = ∅ := by rw [fn]

/-- Bijective name permutation applied to a buffered message. -/
def perm {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) :
    Msg Name Label → Msg Name Label
  | .term M => .term (M.perm π)
  | .label ℓ => .label ℓ

/-- Definitional unfolding of `Msg.perm`. -/
theorem perm_def {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) (m : Msg Name Label) :
    m.perm π = match m with
      | .term M => .term (M.perm π)
      | .label ℓ => .label ℓ := by
  cases m <;> rfl

@[simp] theorem perm_term {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M : Term Name Label) : (Msg.term M : Msg Name Label).perm π = .term (M.perm π) := by
  rw [perm]

@[simp] theorem perm_label {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) (ℓ : Label) :
    (Msg.label ℓ : Msg Name Label).perm π = .label ℓ := by
  rw [perm]

/-- The identity permutation leaves every buffered message unchanged. -/
@[simp] theorem perm_one {Name : Type u} {Label : Type v} (m : Msg Name Label) :
    m.perm 1 = m := by
  cases m <;> simp

/-- Permutation composition acts functorially on buffered messages. -/
theorem perm_mul {Name : Type u} {Label : Type v} (π₁ π₂ : Equiv.Perm Name)
    (m : Msg Name Label) : m.perm (π₁ * π₂) = (m.perm π₂).perm π₁ := by
  cases m <;> simp [Term.perm_mul]

/-- Permuting a buffered message maps its free names via `π`. -/
theorem fn_perm {Name : Type u} {Label : Type v} [DecidableEq Name] (π : Equiv.Perm Name)
    (m : Msg Name Label) : (m.perm π).fn = m.fn.map π.toEmbedding := by
  cases m <;> simp [Term.fn_perm]

/-- Membership in free names of a permuted message equates to `π⁻¹ z` before `π`. -/
@[simp] theorem mem_fn_perm {Name : Type u} {Label : Type v} [DecidableEq Name]
    (π : Equiv.Perm Name) (m : Msg Name Label) (z : Name) :
    z ∈ (m.perm π).fn ↔ π⁻¹ z ∈ m.fn := by
  cases m <;> simp

/-- Capture-avoiding term substitution into a buffered message. -/
noncomputable def substTerm {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (m : Msg Name Label) (x : Name) (N : Term Name Label) : Msg Name Label :=
  match m with
  | .term M => .term (M.substTerm x N)
  | .label ℓ => .label ℓ

/-- Definitional unfolding of `Msg.substTerm`. -/
theorem substTerm_def {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (m : Msg Name Label) (x : Name) (N : Term Name Label) :
    m.substTerm x N = match m with
      | .term M => .term (M.substTerm x N)
      | .label ℓ => .label ℓ := by
  cases m <;> rfl

@[simp] theorem substTerm_term {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (M : Term Name Label) (x : Name) (N : Term Name Label) :
    (Msg.term M : Msg Name Label).substTerm x N = .term (M.substTerm x N) := by
  rw [substTerm]

@[simp] theorem substTerm_label {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (ℓ : Label) (x : Name) (N : Term Name Label) :
    (Msg.label ℓ : Msg Name Label).substTerm x N = .label ℓ := by
  rw [substTerm]

/-- Capture-avoiding name substitution into a buffered message. -/
noncomputable def substName {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (m : Msg Name Label) (x y : Name) : Msg Name Label :=
  m.substTerm x (.var y)

/-- Expansion of `Msg.substName` in terms of `Msg.substTerm`. -/
theorem substName_def {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (m : Msg Name Label) (x y : Name) :
    m.substName x y = m.substTerm x (.var y) := by
  rw [substName]

@[simp] theorem substName_term {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (M : Term Name Label) (x y : Name) :
    (Msg.term M : Msg Name Label).substName x y = .term (M.substName x y) := by
  simp [substName_def, Term.substName_eq_substTerm]

@[simp] theorem substName_label {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (ℓ : Label) (x y : Name) :
    (Msg.label ℓ : Msg Name Label).substName x y = .label ℓ := by
  simp [substName_def]

end Msg

/-! ### Configurations -/

/-- Concurrent GV runtime configurations `C, D, E`.
Buffers `buf : List (Msg Name Label)` are stored in left-to-right source order `m₁, ..., mₖ`,
so adding on `outEnd` prepends `m :: buf` and reading on `inEnd` pops `buf ++ [m]`. -/
inductive Conf (Name : Type u) (Label : Type v) : Type (max u v)
  /-- Marked thread `φ M`. -/
  | thread (marker : Marker) (body : Term Name Label) : Conf Name Label
  /-- Parallel composition `C ∥ D`. -/
  | par (left right : Conf Name Label) : Conf Name Label
  /-- Buffered channel restriction `ν(x[m⃗⟩y) C` binding `x` and `y` in `C` and `m⃗`. -/
  | res (outEnd inEnd : Name) (buf : List (Msg Name Label)) (body : Conf Name Label) :
      Conf Name Label
  /-- Configuration-level explicit substitution `C⦃M/x⦄` binding `x` in `C`. -/
  | esub (body : Conf Name Label) (replacement : Term Name Label) (var : Name) : Conf Name Label

namespace Conf

/-- Child unit thread provides a canonical `Inhabited` instance. -/
instance instInhabited {Name : Type u} {Label : Type v} : Inhabited (Conf Name Label) :=
  ⟨.thread .child .unit⟩

/-- `Conf` is nontrivial since `.thread .main .unit ≠ .thread .child .unit`. -/
instance instNontrivial {Name : Type u} {Label : Type v} : Nontrivial (Conf Name Label) :=
  ⟨⟨.thread .main .unit, .thread .child .unit, fun h ↦ by cases h⟩⟩

/-- Structural AST size of a configuration, strictly positive on every configuration. -/
def size {Name : Type u} {Label : Type v} : Conf Name Label → ℕ
  | .thread _ M => 1 + M.size
  | .par C D => 1 + C.size + D.size
  | .res _ _ _ C => 1 + C.size
  | .esub C M _ => 1 + C.size + M.size

/-- Definitional unfolding of `Conf.size`. -/
theorem size_def {Name : Type u} {Label : Type v} (C : Conf Name Label) :
    C.size = match C with
      | .thread _ M => 1 + M.size
      | .par C₁ C₂ => 1 + C₁.size + C₂.size
      | .res _ _ _ C₁ => 1 + C₁.size
      | .esub C₁ M _ => 1 + C₁.size + M.size := by
  cases C <;> rfl

@[simp] theorem size_thread {Name : Type u} {Label : Type v} (φ : Marker)
    (M : Term Name Label) : (Conf.thread φ M).size = 1 + M.size := by rw [size]

@[simp] theorem size_par {Name : Type u} {Label : Type v} (C D : Conf Name Label) :
    (Conf.par C D).size = 1 + C.size + D.size := by rw [size]

@[simp] theorem size_res {Name : Type u} {Label : Type v} (x y : Name)
    (ms : List (Msg Name Label)) (C : Conf Name Label) :
    (Conf.res x y ms C).size = 1 + C.size := by rw [size]

@[simp] theorem size_esub {Name : Type u} {Label : Type v} (C : Conf Name Label)
    (M : Term Name Label) (x : Name) :
    (Conf.esub C M x).size = 1 + C.size + M.size := by rw [size]

/-- Every Concurrent GV configuration has strictly positive structural size. -/
theorem size_pos {Name : Type u} {Label : Type v} (C : Conf Name Label) : 0 < C.size := by
  cases C <;> simp <;> omega

private theorem size_rec_aux {Name : Type u} {Label : Type v} {P : Conf Name Label → Prop}
    (h : ∀ C, (∀ D, D.size < C.size → P D) → P C) (n : ℕ) :
    ∀ C, C.size ≤ n → P C := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro C hC
    exact h C fun D hDC ↦ ih D.size (lt_of_lt_of_le hDC hC) D (Nat.le_refl _)

/-- Strong induction principle on `Conf` well-founded by `Conf.size`. -/
theorem size_rec {Name : Type u} {Label : Type v} {P : Conf Name Label → Prop}
    (h : ∀ C, (∀ D, D.size < C.size → P D) → P C) (C : Conf Name Label) : P C :=
  size_rec_aux h C.size C (Nat.le_refl _)

private def fnBuf {Name : Type u} {Label : Type v} [DecidableEq Name] :
    List (Msg Name Label) → Finset Name
  | [] => ∅
  | m :: ms => m.fn ∪ fnBuf ms

private theorem fnBuf_eq_foldr {Name : Type u} {Label : Type v} [DecidableEq Name]
    (ms : List (Msg Name Label)) :
    fnBuf ms = ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅ := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [fnBuf, ih]

/-- Free names of a configuration `fn(C)`. Note that `res x y ms C` binds both `x` and `y` in
both the buffer `ms` (supporting `T-ResBuf`) and the body `C`. -/
def fn {Name : Type u} {Label : Type v} [DecidableEq Name] : Conf Name Label → Finset Name
  | .thread _ M => M.fn
  | .par C D => C.fn ∪ D.fn
  | .res x y ms C => (((ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅) ∪ C.fn).erase x).erase y
  | .esub C M x => C.fn.erase x ∪ M.fn

/-- Definitional unfolding of `Conf.fn`. -/
theorem fn_def {Name : Type u} {Label : Type v} [DecidableEq Name] (C : Conf Name Label) :
    C.fn = match C with
      | .thread _ M => M.fn
      | .par C₁ C₂ => C₁.fn ∪ C₂.fn
      | .res x y ms C₁ => (((ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅) ∪ C₁.fn).erase x).erase y
      | .esub C₁ M x => C₁.fn.erase x ∪ M.fn := by
  cases C <;> rfl

@[simp] theorem fn_thread {Name : Type u} {Label : Type v} [DecidableEq Name] (φ : Marker)
    (M : Term Name Label) : (Conf.thread φ M).fn = M.fn := by rw [fn]

@[simp] theorem fn_par {Name : Type u} {Label : Type v} [DecidableEq Name]
    (C D : Conf Name Label) : (Conf.par C D).fn = C.fn ∪ D.fn := by rw [fn]

@[simp] theorem fn_res {Name : Type u} {Label : Type v} [DecidableEq Name] (x y : Name)
    (ms : List (Msg Name Label)) (C : Conf Name Label) :
    (Conf.res x y ms C).fn =
      (((ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅) ∪ C.fn).erase x).erase y := by
  rw [fn]

@[simp] theorem fn_esub {Name : Type u} {Label : Type v} [DecidableEq Name]
    (C : Conf Name Label) (M : Term Name Label) (x : Name) :
    (Conf.esub C M x).fn = C.fn.erase x ∪ M.fn := by rw [fn]

private theorem mem_foldr_msg_fn_iff {Name : Type u} {Label : Type v} [DecidableEq Name]
    (ms : List (Msg Name Label)) (z : Name) :
    z ∈ ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅ ↔ ∃ m ∈ ms, z ∈ m.fn := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-- Bijective name permutation applied uniformly to a configuration. -/
def perm {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) :
    Conf Name Label → Conf Name Label
  | .thread φ M => .thread φ (M.perm π)
  | .par C D => .par (C.perm π) (D.perm π)
  | .res x y ms C => .res (π x) (π y) (ms.map (Msg.perm π)) (C.perm π)
  | .esub C M x => .esub (C.perm π) (M.perm π) (π x)

/-- Definitional unfolding of `Conf.perm`. -/
theorem perm_def {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) (C : Conf Name Label) :
    C.perm π = match C with
      | .thread φ M => .thread φ (M.perm π)
      | .par C₁ C₂ => .par (C₁.perm π) (C₂.perm π)
      | .res x y ms C₁ => .res (π x) (π y) (ms.map (Msg.perm π)) (C₁.perm π)
      | .esub C₁ M x => .esub (C₁.perm π) (M.perm π) (π x) := by
  cases C <;> rfl

@[simp] theorem perm_thread {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (φ : Marker) (M : Term Name Label) :
    (Conf.thread φ M).perm π = .thread φ (M.perm π) := by rw [perm]

@[simp] theorem perm_par {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (C D : Conf Name Label) : (Conf.par C D).perm π = .par (C.perm π) (D.perm π) := by
  rw [perm]

@[simp] theorem perm_res {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (x y : Name) (ms : List (Msg Name Label)) (C : Conf Name Label) :
    (Conf.res x y ms C).perm π = .res (π x) (π y) (ms.map (Msg.perm π)) (C.perm π) := by
  rw [perm]

@[simp] theorem perm_esub {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (C : Conf Name Label) (M : Term Name Label) (x : Name) :
    (Conf.esub C M x).perm π = .esub (C.perm π) (M.perm π) (π x) := by rw [perm]

/-- The identity permutation leaves every configuration unchanged. -/
@[simp] theorem perm_one {Name : Type u} {Label : Type v} (C : Conf Name Label) :
    C.perm 1 = C := by
  induction C with
  | thread _ _ => simp
  | par _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | res _ _ ms _ ih =>
    simp only [perm_res, Equiv.Perm.one_apply, ih, Conf.res.injEq, true_and, and_true]
    exact (List.map_congr_left fun m _ ↦ Msg.perm_one m).trans (List.map_id _)
  | esub _ _ _ ih => simp [ih]

/-- Permutation composition acts functorially on configurations. -/
theorem perm_mul {Name : Type u} {Label : Type v} (π₁ π₂ : Equiv.Perm Name)
    (C : Conf Name Label) : C.perm (π₁ * π₂) = (C.perm π₂).perm π₁ := by
  induction C with
  | thread _ _ => simp [Term.perm_mul]
  | par _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | res _ _ ms _ ih =>
    simp only [perm_res, Equiv.Perm.mul_apply, List.map_map, ih, Conf.res.injEq, true_and, and_true]
    exact List.map_congr_left fun m _ ↦ Msg.perm_mul π₁ π₂ m
  | esub _ _ _ ih => simp [ih, Term.perm_mul]

/-- Name permutations preserve structural AST size of configurations. -/
@[simp] theorem size_perm {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (C : Conf Name Label) : (C.perm π).size = C.size := by
  induction C <;> simp [*]

/-- Permuting a configuration maps its free names via `π`. -/
theorem fn_perm {Name : Type u} {Label : Type v} [DecidableEq Name] (π : Equiv.Perm Name)
    (C : Conf Name Label) : (C.perm π).fn = C.fn.map π.toEmbedding := by
  induction C with
  | thread _ M => simp [Term.fn_perm]
  | par C D ih₁ ih₂ => simp [ih₁, ih₂, Finset.map_union]
  | res x y ms C ih =>
    simp only [perm_res, fn_res, ih]
    ext z
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding,
      mem_foldr_msg_fn_iff, List.mem_map]
    constructor
    · rintro ⟨hzy, hzx, ⟨m, ⟨m₀, hm₀, rfl⟩, hzm⟩ | ⟨u, hu, rfl⟩⟩
      · rw [Msg.mem_fn_perm] at hzm
        refine ⟨π⁻¹ z, ⟨fun h ↦ hzy (by rw [← h]; simp), fun h ↦ hzx (by rw [← h]; simp),
          Or.inl ⟨m₀, hm₀, hzm⟩⟩, by simp⟩
      · exact ⟨u, ⟨fun h ↦ hzy (by rw [h]), fun h ↦ hzx (by rw [h]), Or.inr hu⟩, rfl⟩
    · rintro ⟨u, ⟨huy, hux, ⟨m₀, hm₀, hum⟩ | hu⟩, rfl⟩
      · exact ⟨fun h ↦ huy (π.injective h), fun h ↦ hux (π.injective h),
          Or.inl ⟨m₀.perm π, ⟨m₀, hm₀, rfl⟩, by simpa using hum⟩⟩
      · exact ⟨fun h ↦ huy (π.injective h), fun h ↦ hux (π.injective h),
          Or.inr ⟨u, hu, rfl⟩⟩
  | esub C M x ih =>
    simp only [perm_esub, fn_esub, ih, Term.fn_perm]
    ext z
    simp [Equiv.symm_apply_eq]

/-- Membership of `z` in free names of a permuted configuration equates to `π⁻¹ z` before `π`. -/
@[simp] theorem mem_fn_perm {Name : Type u} {Label : Type v} [DecidableEq Name]
    (π : Equiv.Perm Name) (C : Conf Name Label) (z : Name) :
    z ∈ (C.perm π).fn ↔ π⁻¹ z ∈ C.fn := by
  rw [fn_perm]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨u, hu, huz⟩ ↦ by subst huz; simpa using hu, fun h ↦ ⟨π⁻¹ z, h, by simp⟩⟩

/-- Capture-avoiding term substitution `C.substTerm x N` into a configuration. -/
noncomputable def substTerm {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (C : Conf Name Label) (x : Name) (N : Term Name Label) : Conf Name Label :=
  match C with
  | .thread φ M => .thread φ (M.substTerm x N)
  | .par C₁ C₂ => .par (C₁.substTerm x N) (C₂.substTerm x N)
  | .res y₁ y₂ ms C₁ =>
    if x = y₁ ∨ x = y₂ then .res y₁ y₂ ms C₁
    else if y₁ ∈ N.fn ∨ y₂ ∈ N.fn then
      let w₁ := freshName ({x, y₁, y₂} ∪ N.fn ∪
        ((ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅) ∪ C₁.fn))
      let w₂ := freshName ({x, y₁, y₂, w₁} ∪ N.fn ∪
        ((ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅) ∪ C₁.fn))
      let y₁' := Equiv.swap y₁ w₁ y₂
      let ms₁ := (ms.map (Msg.perm (Equiv.swap y₁ w₁))).map (Msg.perm (Equiv.swap y₁' w₂))
      let C₁' := (C₁.perm (Equiv.swap y₁ w₁)).perm (Equiv.swap y₁' w₂)
      .res w₁ w₂ (ms₁.map (fun m ↦ m.substTerm x N)) (C₁'.substTerm x N)
    else .res y₁ y₂ (ms.map (fun m ↦ m.substTerm x N)) (C₁.substTerm x N)
  | .esub C₁ P y =>
    let P' := P.substTerm x N
    if y = x then .esub C₁ P' y
    else if y ∈ N.fn then
      let w := freshName ({x} ∪ N.fn ∪ C₁.fn)
      .esub ((C₁.perm (Equiv.swap y w)).substTerm x N) P' w
    else .esub (C₁.substTerm x N) P' y
termination_by C.size
decreasing_by
  all_goals simp_wf
  all_goals omega

@[simp] theorem substTerm_thread {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (φ : Marker) (M : Term Name Label) (x : Name) (N : Term Name Label) :
    (Conf.thread φ M).substTerm x N = .thread φ (M.substTerm x N) := by rw [substTerm]

@[simp] theorem substTerm_par {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (C D : Conf Name Label) (x : Name) (N : Term Name Label) :
    (Conf.par C D).substTerm x N = .par (C.substTerm x N) (D.substTerm x N) := by
  rw [substTerm]

theorem substTerm_res {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (y₁ y₂ : Name) (ms : List (Msg Name Label)) (C₁ : Conf Name Label) (x : Name)
    (N : Term Name Label) :
    (Conf.res y₁ y₂ ms C₁).substTerm x N =
      if x = y₁ ∨ x = y₂ then .res y₁ y₂ ms C₁
      else if y₁ ∈ N.fn ∨ y₂ ∈ N.fn then
        let w₁ := freshName ({x, y₁, y₂} ∪ N.fn ∪
          ((ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅) ∪ C₁.fn))
        let w₂ := freshName ({x, y₁, y₂, w₁} ∪ N.fn ∪
          ((ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅) ∪ C₁.fn))
        let y₁' := Equiv.swap y₁ w₁ y₂
        let ms₁ := (ms.map (Msg.perm (Equiv.swap y₁ w₁))).map (Msg.perm (Equiv.swap y₁' w₂))
        let C₁' := (C₁.perm (Equiv.swap y₁ w₁)).perm (Equiv.swap y₁' w₂)
        .res w₁ w₂ (ms₁.map (fun m ↦ m.substTerm x N)) (C₁'.substTerm x N)
      else .res y₁ y₂ (ms.map (fun m ↦ m.substTerm x N)) (C₁.substTerm x N) := by
  rw [substTerm]

theorem substTerm_esub {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (C₁ : Conf Name Label) (P : Term Name Label) (y x : Name) (N : Term Name Label) :
    (Conf.esub C₁ P y).substTerm x N =
      let P' := P.substTerm x N
      if y = x then .esub C₁ P' y
      else if y ∈ N.fn then
        let w := freshName ({x} ∪ N.fn ∪ C₁.fn)
        .esub ((C₁.perm (Equiv.swap y w)).substTerm x N) P' w
      else .esub (C₁.substTerm x N) P' y := by
  rw [substTerm]

/-- Definitional unfolding of `Conf.substTerm`. -/
theorem substTerm_def {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (C : Conf Name Label) (x : Name) (N : Term Name Label) :
    C.substTerm x N = match C with
      | .thread φ M => .thread φ (M.substTerm x N)
      | .par C₁ C₂ => .par (C₁.substTerm x N) (C₂.substTerm x N)
      | .res y₁ y₂ ms C₁ =>
        if x = y₁ ∨ x = y₂ then .res y₁ y₂ ms C₁
        else if y₁ ∈ N.fn ∨ y₂ ∈ N.fn then
          let w₁ := freshName ({x, y₁, y₂} ∪ N.fn ∪
            ((ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅) ∪ C₁.fn))
          let w₂ := freshName ({x, y₁, y₂, w₁} ∪ N.fn ∪
            ((ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅) ∪ C₁.fn))
          let y₁' := Equiv.swap y₁ w₁ y₂
          let ms₁ := (ms.map (Msg.perm (Equiv.swap y₁ w₁))).map (Msg.perm (Equiv.swap y₁' w₂))
          let C₁' := (C₁.perm (Equiv.swap y₁ w₁)).perm (Equiv.swap y₁' w₂)
          .res w₁ w₂ (ms₁.map (fun m ↦ m.substTerm x N)) (C₁'.substTerm x N)
        else .res y₁ y₂ (ms.map (fun m ↦ m.substTerm x N)) (C₁.substTerm x N)
      | .esub C₁ P y =>
        let P' := P.substTerm x N
        if y = x then .esub C₁ P' y
        else if y ∈ N.fn then
          let w := freshName ({x} ∪ N.fn ∪ C₁.fn)
          .esub ((C₁.perm (Equiv.swap y w)).substTerm x N) P' w
        else .esub (C₁.substTerm x N) P' y := by
  cases C with
  | thread => simp
  | par => simp
  | res => exact substTerm_res _ _ _ _ x N
  | esub => exact substTerm_esub _ _ _ x N

/-- Capture-avoiding name substitution `C.substName x y` into a configuration. -/
noncomputable def substName {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (C : Conf Name Label) (x y : Name) : Conf Name Label :=
  C.substTerm x (.var y)

/-- Expansion of `Conf.substName` in terms of `Conf.substTerm`. -/
theorem substName_def {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (C : Conf Name Label) (x y : Name) :
    C.substName x y = C.substTerm x (.var y) := by
  rw [substName]

@[simp] theorem substName_thread {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (φ : Marker) (M : Term Name Label) (x y : Name) :
    (Conf.thread φ M).substName x y = .thread φ (M.substName x y) := by
  simp [substName_def, Term.substName_eq_substTerm]

@[simp] theorem substName_par {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (C D : Conf Name Label) (x y : Name) :
    (Conf.par C D).substName x y = .par (C.substName x y) (D.substName x y) := by
  simp [substName_def]

theorem substName_res {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (y₁ y₂ : Name) (ms : List (Msg Name Label)) (C₁ : Conf Name Label) (x y : Name) :
    (Conf.res y₁ y₂ ms C₁).substName x y =
      (Conf.res y₁ y₂ ms C₁).substTerm x (.var y) := by
  rw [substName_def]

theorem substName_esub {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (C₁ : Conf Name Label) (P : Term Name Label) (z x y : Name) :
    (Conf.esub C₁ P z).substName x y = (Conf.esub C₁ P z).substTerm x (.var y) := by
  rw [substName_def]

end Conf

/-! ### Thread Contexts and Configuration Contexts -/

/-- Thread evaluation contexts `F ::= φ R | C⦃R / x⦄` placing a term hole inside a configuration. -/
inductive ThreadCtx (Name : Type u) (Label : Type v) : Type (max u v)
  /-- Marked thread context `φ R`. -/
  | thread (marker : Marker) (ctx : RedCtx Name Label) : ThreadCtx Name Label
  /-- Configuration explicit substitution context `C⦃R / x⦄`. -/
  | esub (conf : Conf Name Label) (ctx : RedCtx Name Label) (var : Name) : ThreadCtx Name Label

namespace ThreadCtx

/-- Child thread with hole `.thread .child .hole` provides a canonical `Inhabited` instance. -/
instance instInhabited {Name : Type u} {Label : Type v} : Inhabited (ThreadCtx Name Label) :=
  ⟨.thread .child .hole⟩

/-- `ThreadCtx` is nontrivial since `.thread .main .hole ≠ .thread .child .hole`. -/
instance instNontrivial {Name : Type u} {Label : Type v} : Nontrivial (ThreadCtx Name Label) :=
  ⟨⟨.thread .main .hole, .thread .child .hole, fun h ↦ by cases h⟩⟩

/-- Plugging a term `M` into a thread context `F` to produce a configuration `F[M]`. -/
def fill {Name : Type u} {Label : Type v} :
    ThreadCtx Name Label → Term Name Label → Conf Name Label
  | .thread φ R, M => .thread φ (R.fill M)
  | .esub C R x, M => .esub C (R.fill M) x

/-- Definitional unfolding of `ThreadCtx.fill`. -/
theorem fill_def {Name : Type u} {Label : Type v} (F : ThreadCtx Name Label)
    (M : Term Name Label) :
    F.fill M = match F with
      | .thread φ R => .thread φ (R.fill M)
      | .esub C R x => .esub C (R.fill M) x := by
  cases F <;> rfl

@[simp] theorem fill_thread {Name : Type u} {Label : Type v} (φ : Marker)
    (R : RedCtx Name Label) (M : Term Name Label) :
    (ThreadCtx.thread φ R).fill M = .thread φ (R.fill M) := by rw [fill]

@[simp] theorem fill_esub {Name : Type u} {Label : Type v} (C : Conf Name Label)
    (R : RedCtx Name Label) (x : Name) (M : Term Name Label) :
    (ThreadCtx.esub C R x).fill M = .esub C (R.fill M) x := by rw [fill]

/-- Free names of a thread context `fn(F)`, defined as `(F.fill .unit).fn`. -/
def fn {Name : Type u} {Label : Type v} [DecidableEq Name] (F : ThreadCtx Name Label) :
    Finset Name :=
  (F.fill .unit).fn

/-- Definitional expansion of `ThreadCtx.fn`. -/
theorem fn_def {Name : Type u} {Label : Type v} [DecidableEq Name] (F : ThreadCtx Name Label) :
    F.fn = (F.fill .unit).fn := by
  rw [fn]

@[simp] theorem fn_thread {Name : Type u} {Label : Type v} [DecidableEq Name] (φ : Marker)
    (R : RedCtx Name Label) : (ThreadCtx.thread φ R).fn = R.fn := by
  simp [fn_def, RedCtx.fn_def]

@[simp] theorem fn_esub {Name : Type u} {Label : Type v} [DecidableEq Name]
    (C : Conf Name Label) (R : RedCtx Name Label) (x : Name) :
    (ThreadCtx.esub C R x).fn = C.fn.erase x ∪ R.fn := by
  simp [fn_def, RedCtx.fn_def]

/-- Bijective name permutation applied uniformly to a thread context. -/
def perm {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) :
    ThreadCtx Name Label → ThreadCtx Name Label
  | .thread φ R => .thread φ (R.perm π)
  | .esub C R x => .esub (C.perm π) (R.perm π) (π x)

/-- Definitional unfolding of `ThreadCtx.perm`. -/
theorem perm_def {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (F : ThreadCtx Name Label) :
    F.perm π = match F with
      | .thread φ R => .thread φ (R.perm π)
      | .esub C R x => .esub (C.perm π) (R.perm π) (π x) := by
  cases F <;> rfl

@[simp] theorem perm_thread {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) (φ : Marker)
    (R : RedCtx Name Label) : (ThreadCtx.thread φ R).perm π = .thread φ (R.perm π) := by
  rw [perm]

@[simp] theorem perm_esub {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (C : Conf Name Label) (R : RedCtx Name Label) (x : Name) :
    (ThreadCtx.esub C R x).perm π = .esub (C.perm π) (R.perm π) (π x) := by
  rw [perm]

/-- The identity permutation leaves every thread context unchanged. -/
@[simp] theorem perm_one {Name : Type u} {Label : Type v} (F : ThreadCtx Name Label) :
    F.perm 1 = F := by
  cases F <;> simp

/-- Permutation composition acts functorially on thread contexts. -/
theorem perm_mul {Name : Type u} {Label : Type v} (π₁ π₂ : Equiv.Perm Name)
    (F : ThreadCtx Name Label) : F.perm (π₁ * π₂) = (F.perm π₂).perm π₁ := by
  cases F <;> simp [Conf.perm_mul, RedCtx.perm_mul]

/-- Permuting a filled thread context commutes with `ThreadCtx.fill`. -/
@[simp] theorem fill_perm {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (F : ThreadCtx Name Label) (M : Term Name Label) :
    (F.perm π).fill (M.perm π) = (F.fill M).perm π := by
  cases F <;> simp

/-- Permuting a thread context maps its free names via `π`. -/
theorem fn_perm {Name : Type u} {Label : Type v} [DecidableEq Name] (π : Equiv.Perm Name)
    (F : ThreadCtx Name Label) : (F.perm π).fn = F.fn.map π.toEmbedding := by
  rw [fn_def, ← Term.perm_unit π, fill_perm, Conf.fn_perm, fn_def]

/-- Names bound over the hole of a thread context `F` by enclosing `esubBody` contexts. -/
def holeBinders {Name : Type u} {Label : Type v} [DecidableEq Name] :
    ThreadCtx Name Label → Finset Name
  | .thread _ R => R.holeBinders
  | .esub _ R _ => R.holeBinders

/-- Definitional unfolding of `ThreadCtx.holeBinders`. -/
theorem holeBinders_def {Name : Type u} {Label : Type v} [DecidableEq Name]
    (F : ThreadCtx Name Label) :
    F.holeBinders = match F with
      | .thread _ R => R.holeBinders
      | .esub _ R _ => R.holeBinders := by
  cases F <;> rfl

@[simp] theorem holeBinders_thread {Name : Type u} {Label : Type v} [DecidableEq Name]
    (φ : Marker) (R : RedCtx Name Label) :
    (ThreadCtx.thread φ R).holeBinders = R.holeBinders := by rw [holeBinders]

@[simp] theorem holeBinders_esub {Name : Type u} {Label : Type v} [DecidableEq Name]
    (C : Conf Name Label) (R : RedCtx Name Label) (x : Name) :
    (ThreadCtx.esub C R x).holeBinders = R.holeBinders := by rw [holeBinders]

/-- Restricted thread context predicate `F-hat`: the hole does not appear inside the body of any
explicit substitution (`R.HoleNotUnderSub`). Note that in `esub C R x`, the hole sits inside the
replacement `R`, so `x` does not bind into `R`. -/
def HoleNotUnderSub {Name : Type u} {Label : Type v} : ThreadCtx Name Label → Prop
  | .thread _ R => R.HoleNotUnderSub
  | .esub _ R _ => R.HoleNotUnderSub

@[simp] theorem holeNotUnderSub_thread {Name : Type u} {Label : Type v} (φ : Marker)
    (R : RedCtx Name Label) :
    (ThreadCtx.thread φ R).HoleNotUnderSub ↔ R.HoleNotUnderSub := by rw [HoleNotUnderSub]

@[simp] theorem holeNotUnderSub_esub {Name : Type u} {Label : Type v} (C : Conf Name Label)
    (R : RedCtx Name Label) (x : Name) :
    (ThreadCtx.esub C R x).HoleNotUnderSub ↔ R.HoleNotUnderSub := by rw [HoleNotUnderSub]

/-- `F.HoleNotUnderSub` holds iff `F.holeBinders = ∅`. -/
theorem holeNotUnderSub_iff_holeBinders {Name : Type u} {Label : Type v} [DecidableEq Name]
    (F : ThreadCtx Name Label) : F.HoleNotUnderSub ↔ F.holeBinders = ∅ := by
  cases F <;> simp [RedCtx.holeNotUnderSub_iff_holeBinders]

/-- Exact free-name formula `(F.fill M).fn = F.fn ∪ (M.fn \ F.holeBinders)`. -/
theorem fn_fill_eq {Name : Type u} {Label : Type v} [DecidableEq Name]
    (F : ThreadCtx Name Label) (M : Term Name Label) :
    (F.fill M).fn = F.fn ∪ (M.fn \ F.holeBinders) := by
  cases F with
  | thread φ R => simp [RedCtx.fn_fill_eq]
  | esub C R x =>
    simp only [fill_esub, Conf.fn_esub, fn_esub, holeBinders_esub, RedCtx.fn_fill_eq,
      Finset.union_assoc]

end ThreadCtx

/-- Configuration evaluation contexts `G ::= [] | G ∥ C | ν(x[m⃗⟩y) G | G⦃M / x⦄`. -/
inductive ConfCtx (Name : Type u) (Label : Type v) : Type (max u v)
  /-- Empty configuration hole `[]`. -/
  | hole : ConfCtx Name Label
  /-- Left parallel composition `G ∥ C`. -/
  | parL (ctx : ConfCtx Name Label) (right : Conf Name Label) : ConfCtx Name Label
  /-- Buffered restriction `ν(x[m⃗⟩y) G`. -/
  | res (outEnd inEnd : Name) (buf : List (Msg Name Label)) (ctx : ConfCtx Name Label) :
      ConfCtx Name Label
  /-- Explicit substitution `G⦃M / x⦄`. -/
  | esub (ctx : ConfCtx Name Label) (rep : Term Name Label) (var : Name) : ConfCtx Name Label

namespace ConfCtx

/-- Empty hole `.hole` provides a canonical `Inhabited` instance. -/
instance instInhabited {Name : Type u} {Label : Type v} : Inhabited (ConfCtx Name Label) :=
  ⟨.hole⟩

/-- `ConfCtx` is nontrivial since `.hole ≠ .parL .hole (.thread .child .unit)`. -/
instance instNontrivial {Name : Type u} {Label : Type v} : Nontrivial (ConfCtx Name Label) :=
  ⟨⟨.hole, .parL .hole (.thread .child .unit), fun h ↦ by cases h⟩⟩

/-- Plugging a configuration `C` into a configuration context `G`. -/
def fill {Name : Type u} {Label : Type v} : ConfCtx Name Label → Conf Name Label → Conf Name Label
  | .hole, C => C
  | .parL G D, C => .par (G.fill C) D
  | .res x y ms G, C => .res x y ms (G.fill C)
  | .esub G M x, C => .esub (G.fill C) M x

/-- Definitional unfolding of `ConfCtx.fill`. -/
theorem fill_def {Name : Type u} {Label : Type v} (G : ConfCtx Name Label)
    (C : Conf Name Label) :
    G.fill C = match G with
      | .hole => C
      | .parL G' D => .par (G'.fill C) D
      | .res x y ms G' => .res x y ms (G'.fill C)
      | .esub G' M x => .esub (G'.fill C) M x := by
  cases G <;> rfl

@[simp] theorem fill_hole {Name : Type u} {Label : Type v} (C : Conf Name Label) :
    (ConfCtx.hole : ConfCtx Name Label).fill C = C := by rw [fill]

@[simp] theorem fill_parL {Name : Type u} {Label : Type v} (G : ConfCtx Name Label)
    (D C : Conf Name Label) : (G.parL D).fill C = .par (G.fill C) D := by rw [fill]

@[simp] theorem fill_res {Name : Type u} {Label : Type v} (x y : Name)
    (ms : List (Msg Name Label)) (G : ConfCtx Name Label) (C : Conf Name Label) :
    (G.res x y ms).fill C = .res x y ms (G.fill C) := by rw [fill]

@[simp] theorem fill_esub {Name : Type u} {Label : Type v} (G : ConfCtx Name Label)
    (M : Term Name Label) (x : Name) (C : Conf Name Label) :
    (G.esub M x).fill C = .esub (G.fill C) M x := by rw [fill]

/-- Free names of a configuration context `fn(G)`,
defined as `(G.fill (.thread .child .unit)).fn`. -/
def fn {Name : Type u} {Label : Type v} [DecidableEq Name] (G : ConfCtx Name Label) : Finset Name :=
  (G.fill (.thread .child .unit)).fn

/-- Definitional expansion of `ConfCtx.fn`. -/
theorem fn_def {Name : Type u} {Label : Type v} [DecidableEq Name] (G : ConfCtx Name Label) :
    G.fn = (G.fill (.thread .child .unit)).fn := by
  rw [fn]

@[simp] theorem fn_hole {Name : Type u} {Label : Type v} [DecidableEq Name] :
    (ConfCtx.hole : ConfCtx Name Label).fn = ∅ := by simp [fn_def]

@[simp] theorem fn_parL {Name : Type u} {Label : Type v} [DecidableEq Name]
    (G : ConfCtx Name Label) (D : Conf Name Label) :
    (G.parL D).fn = G.fn ∪ D.fn := by simp [fn_def]

@[simp] theorem fn_res {Name : Type u} {Label : Type v} [DecidableEq Name] (x y : Name)
    (ms : List (Msg Name Label)) (G : ConfCtx Name Label) :
    (G.res x y ms).fn = (((ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅) ∪ G.fn).erase x).erase y := by
  simp [fn_def]

@[simp] theorem fn_esub {Name : Type u} {Label : Type v} [DecidableEq Name]
    (G : ConfCtx Name Label) (M : Term Name Label) (x : Name) :
    (G.esub M x).fn = G.fn.erase x ∪ M.fn := by simp [fn_def]

/-- Bijective name permutation applied uniformly to a configuration context. -/
def perm {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) :
    ConfCtx Name Label → ConfCtx Name Label
  | .hole => .hole
  | .parL G D => .parL (G.perm π) (D.perm π)
  | .res x y ms G => .res (π x) (π y) (ms.map (Msg.perm π)) (G.perm π)
  | .esub G M x => .esub (G.perm π) (M.perm π) (π x)

/-- Definitional unfolding of `ConfCtx.perm`. -/
theorem perm_def {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (G : ConfCtx Name Label) :
    G.perm π = match G with
      | .hole => .hole
      | .parL G' D => .parL (G'.perm π) (D.perm π)
      | .res x y ms G' => .res (π x) (π y) (ms.map (Msg.perm π)) (G'.perm π)
      | .esub G' M x => .esub (G'.perm π) (M.perm π) (π x) := by
  cases G <;> rfl

@[simp] theorem perm_hole {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) :
    (ConfCtx.hole : ConfCtx Name Label).perm π = .hole := by rw [perm]

@[simp] theorem perm_parL {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (G : ConfCtx Name Label) (D : Conf Name Label) :
    (G.parL D).perm π = .parL (G.perm π) (D.perm π) := by rw [perm]

@[simp] theorem perm_res {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) (x y : Name)
    (ms : List (Msg Name Label)) (G : ConfCtx Name Label) :
    (G.res x y ms).perm π = .res (π x) (π y) (ms.map (Msg.perm π)) (G.perm π) := by rw [perm]

@[simp] theorem perm_esub {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (G : ConfCtx Name Label) (M : Term Name Label) (x : Name) :
    (G.esub M x).perm π = .esub (G.perm π) (M.perm π) (π x) := by rw [perm]

/-- The identity permutation leaves every configuration context unchanged. -/
@[simp] theorem perm_one {Name : Type u} {Label : Type v} (G : ConfCtx Name Label) :
    G.perm 1 = G := by
  induction G with
  | hole => rfl
  | parL _ _ ih => simp [ih]
  | res _ _ ms _ ih =>
    simp only [perm_res, Equiv.Perm.one_apply, ih, ConfCtx.res.injEq, true_and, and_true]
    exact (List.map_congr_left fun m _ ↦ Msg.perm_one m).trans (List.map_id _)
  | esub _ _ _ ih => simp [ih]

/-- Permutation composition acts functorially on configuration contexts. -/
theorem perm_mul {Name : Type u} {Label : Type v} (π₁ π₂ : Equiv.Perm Name)
    (G : ConfCtx Name Label) : G.perm (π₁ * π₂) = (G.perm π₂).perm π₁ := by
  induction G with
  | hole => rfl
  | parL _ _ ih => simp [ih, Conf.perm_mul]
  | res _ _ ms _ ih =>
    simp only [perm_res, Equiv.Perm.mul_apply, List.map_map, ih, ConfCtx.res.injEq, true_and,
      and_true]
    exact List.map_congr_left fun m _ ↦ Msg.perm_mul π₁ π₂ m
  | esub _ _ _ ih => simp [ih, Term.perm_mul]

/-- Permuting a filled configuration context commutes with `ConfCtx.fill`. -/
@[simp] theorem fill_perm {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (G : ConfCtx Name Label) (C : Conf Name Label) :
    (G.perm π).fill (C.perm π) = (G.fill C).perm π := by
  induction G with
  | hole => simp
  | parL _ _ ih => simp [ih]
  | res _ _ _ _ ih => simp [ih]
  | esub _ _ _ ih => simp [ih]

/-- Permuting a configuration context maps its free names via `π`. -/
theorem fn_perm {Name : Type u} {Label : Type v} [DecidableEq Name] (π : Equiv.Perm Name)
    (G : ConfCtx Name Label) : (G.perm π).fn = G.fn.map π.toEmbedding := by
  rw [fn_def]
  have hunit : (Conf.thread .child (.unit : Term Name Label)).perm π = .thread .child .unit := by
    simp
  rw [← hunit, fill_perm, Conf.fn_perm, fn_def]

/-- Names bound over the hole of `G` by enclosing `res` and `esub` constructors. -/
def holeBinders {Name : Type u} {Label : Type v} [DecidableEq Name] :
    ConfCtx Name Label → Finset Name
  | .hole => ∅
  | .parL G _ => G.holeBinders
  | .res x y _ G => insert y (insert x G.holeBinders)
  | .esub G _ x => insert x G.holeBinders

/-- Definitional unfolding of `ConfCtx.holeBinders`. -/
theorem holeBinders_def {Name : Type u} {Label : Type v} [DecidableEq Name]
    (G : ConfCtx Name Label) :
    G.holeBinders = match G with
      | .hole => ∅
      | .parL G' _ => G'.holeBinders
      | .res x y _ G' => insert y (insert x G'.holeBinders)
      | .esub G' _ x => insert x G'.holeBinders := by
  cases G <;> rfl

@[simp] theorem holeBinders_hole {Name : Type u} {Label : Type v} [DecidableEq Name] :
    (ConfCtx.hole : ConfCtx Name Label).holeBinders = ∅ := by rw [holeBinders]

@[simp] theorem holeBinders_parL {Name : Type u} {Label : Type v} [DecidableEq Name]
    (G : ConfCtx Name Label) (D : Conf Name Label) :
    (G.parL D).holeBinders = G.holeBinders := by rw [holeBinders]

@[simp] theorem holeBinders_res {Name : Type u} {Label : Type v} [DecidableEq Name]
    (x y : Name) (ms : List (Msg Name Label)) (G : ConfCtx Name Label) :
    (G.res x y ms).holeBinders = insert y (insert x G.holeBinders) := by rw [holeBinders]

@[simp] theorem holeBinders_esub {Name : Type u} {Label : Type v} [DecidableEq Name]
    (G : ConfCtx Name Label) (M : Term Name Label) (x : Name) :
    (G.esub M x).holeBinders = insert x G.holeBinders := by rw [holeBinders]

/-- Predicate stating that the hole of `G` does not occur under any configuration-level explicit
substitution `G'⦃M / x⦄`. -/
def HoleNotUnderSub {Name : Type u} {Label : Type v} : ConfCtx Name Label → Prop
  | .hole => True
  | .parL G _ => G.HoleNotUnderSub
  | .res _ _ _ G => G.HoleNotUnderSub
  | .esub _ _ _ => False

@[simp] theorem holeNotUnderSub_hole {Name : Type u} {Label : Type v} :
    (ConfCtx.hole : ConfCtx Name Label).HoleNotUnderSub := by rw [HoleNotUnderSub]; trivial

@[simp] theorem holeNotUnderSub_parL {Name : Type u} {Label : Type v} (G : ConfCtx Name Label)
    (D : Conf Name Label) : (G.parL D).HoleNotUnderSub ↔ G.HoleNotUnderSub := by
  rw [HoleNotUnderSub]

@[simp] theorem holeNotUnderSub_res {Name : Type u} {Label : Type v} (x y : Name)
    (ms : List (Msg Name Label)) (G : ConfCtx Name Label) :
    (G.res x y ms).HoleNotUnderSub ↔ G.HoleNotUnderSub := by rw [HoleNotUnderSub]

@[simp] theorem not_holeNotUnderSub_esub {Name : Type u} {Label : Type v}
    (G : ConfCtx Name Label) (M : Term Name Label) (x : Name) :
    ¬ (G.esub M x).HoleNotUnderSub := by rw [HoleNotUnderSub]; exact id

/-- If `G.holeBinders = ∅` then the hole of `G` is not under any explicit substitution. -/
theorem holeNotUnderSub_iff_holeBinders {Name : Type u} {Label : Type v} [DecidableEq Name]
    (G : ConfCtx Name Label) (h : G.holeBinders = ∅) : G.HoleNotUnderSub := by
  induction G with
  | hole => simp
  | parL G' _ ih => exact ih (by simpa using h)
  | res x y _ _ _ => simp at h
  | esub _ _ x _ => simp at h

/-- Free names of `G.fill C` always lie in `G.fn ∪ (C.fn \ G.holeBinders)`. -/
theorem fn_fill_subset {Name : Type u} {Label : Type v} [DecidableEq Name]
    (G : ConfCtx Name Label) (C : Conf Name Label) :
    (G.fill C).fn ⊆ G.fn ∪ (C.fn \ G.holeBinders) := by
  induction G with
  | hole => simp
  | parL G' D ih =>
    intro u hu
    simp only [fill_parL, Conf.fn_par, fn_parL, holeBinders_parL, Finset.mem_union,
      Finset.mem_sdiff] at hu ⊢
    rcases hu with huG | huD
    · rcases Finset.mem_union.mp (ih huG) with h | hC
      · exact Or.inl (Or.inl h)
      · rw [Finset.mem_sdiff] at hC
        exact Or.inr hC
    · exact Or.inl (Or.inr huD)
  | res x y ms G' ih =>
    intro u hu
    simp only [fill_res, Conf.fn_res, fn_res, holeBinders_res, Finset.mem_erase,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, not_or] at hu ⊢
    rcases hu with ⟨huy, hux, hum | huG⟩
    · exact Or.inl ⟨huy, hux, Or.inl hum⟩
    · rcases Finset.mem_union.mp (ih huG) with h | hC
      · exact Or.inl ⟨huy, hux, Or.inr h⟩
      · rw [Finset.mem_sdiff] at hC
        exact Or.inr ⟨hC.1, huy, hux, hC.2⟩
  | esub G' M x ih =>
    intro u hu
    simp only [fill_esub, Conf.fn_esub, fn_esub, holeBinders_esub, Finset.mem_union,
      Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or] at hu ⊢
    rcases hu with ⟨hux, huG⟩ | huM
    · rcases Finset.mem_union.mp (ih huG) with h | hC
      · exact Or.inl (Or.inl ⟨hux, h⟩)
      · rw [Finset.mem_sdiff] at hC
        exact Or.inr ⟨hC.1, hux, hC.2⟩
    · exact Or.inl (Or.inr huM)

/-- Exact free-name formula `(G.fill C).fn = G.fn ∪ (C.fn \ G.holeBinders)`. -/
theorem fn_fill_eq {Name : Type u} {Label : Type v} [DecidableEq Name]
    (G : ConfCtx Name Label) (C : Conf Name Label) :
    (G.fill C).fn = G.fn ∪ (C.fn \ G.holeBinders) := by
  refine Finset.Subset.antisymm (fn_fill_subset G C) ?_
  induction G with
  | hole => simp
  | parL G' D ih =>
    intro u hu
    simp only [fn_parL, holeBinders_parL, Finset.mem_union, Finset.mem_sdiff] at hu
    simp only [fill_parL, Conf.fn_par, Finset.mem_union]
    rcases hu with (huG | huD) | ⟨huC, huB⟩
    · exact Or.inl (ih (Finset.mem_union.mpr (Or.inl huG)))
    · exact Or.inr huD
    · exact Or.inl (ih (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨huC, huB⟩))))
  | res x y ms G' ih =>
    intro u hu
    simp only [fn_res, holeBinders_res, Finset.mem_union, Finset.mem_erase,
      Finset.mem_sdiff, Finset.mem_insert, not_or] at hu
    simp only [fill_res, Conf.fn_res, Finset.mem_erase, Finset.mem_union]
    rcases hu with ⟨huy, hux, hum | huG⟩ | ⟨huC, huy, hux, huB⟩
    · exact ⟨huy, hux, Or.inl hum⟩
    · exact ⟨huy, hux, Or.inr (ih (Finset.mem_union.mpr (Or.inl huG)))⟩
    · exact ⟨huy, hux,
        Or.inr (ih (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨huC, huB⟩))))⟩
  | esub G' M x ih =>
    intro u hu
    simp only [fn_esub, holeBinders_esub, Finset.mem_union, Finset.mem_erase,
      Finset.mem_sdiff, Finset.mem_insert, not_or] at hu
    simp only [fill_esub, Conf.fn_esub, Finset.mem_union, Finset.mem_erase]
    rcases hu with (⟨hux, huG⟩ | huM) | ⟨huC, hux, huB⟩
    · exact Or.inl ⟨hux, ih (Finset.mem_union.mpr (Or.inl huG))⟩
    · exact Or.inr huM
    · exact Or.inl ⟨hux, ih (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨huC, huB⟩)))⟩

end ConfCtx

/-! ### Configuration Structural Congruence -/

/-- Structural congruence `C ≡C D` on Concurrent GV configurations, generated as the smallest
equivalence and configuration-constructor congruence closed under the 12 configuration axioms. -/
inductive ConfStructCong {Name : Type u} {Label : Type v} [DecidableEq Name] :
    Conf Name Label → Conf Name Label → Prop
  | refl (C : Conf Name Label) : ConfStructCong C C
  | symm {C D : Conf Name Label} (h : ConfStructCong C D) : ConfStructCong D C
  | trans {C D E : Conf Name Label} (h₁ : ConfStructCong C D) (h₂ : ConfStructCong D E) :
      ConfStructCong C E
  | congPar {C C' D D' : Conf Name Label} (hC : ConfStructCong C C')
      (hD : ConfStructCong D D') : ConfStructCong (.par C D) (.par C' D')
  | congRes (x y : Name) (ms : List (Msg Name Label)) {C C' : Conf Name Label}
      (hC : ConfStructCong C C') : ConfStructCong (.res x y ms C) (.res x y ms C')
  | congEsub {C C' : Conf Name Label} (M : Term Name Label) (x : Name)
      (hC : ConfStructCong C C') : ConfStructCong (.esub C M x) (.esub C' M x)
  /-- `SC-TermSC`: `M ≡M M' ⇒ φ M ≡C φ M'`. -/
  | termSC (φ : Marker) {M M' : Term Name Label} (h : TermStructCong M M') :
      ConfStructCong (.thread φ M) (.thread φ M')
  /-- `SC-ResSwap`: `ν(x[ε⟩y) C ≡C ν(y[ε⟩x) C`. -/
  | resSwap (x y : Name) (C : Conf Name Label) :
      ConfStructCong (.res x y [] C) (.res y x [] C)
  /-- `SC-ResComm`: `ν(x[m⃗⟩y) ν(z[n⃗⟩w) C ≡C ν(z[n⃗⟩w) ν(x[m⃗⟩y) C` for disjoint endpoints
  and fresh buffers. -/
  | resComm (x y z w : Name) (ms ns : List (Msg Name Label)) (C : Conf Name Label)
      (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w)
      (hxns : x ∉ ns.foldr (fun m acc ↦ m.fn ∪ acc) ∅)
      (hyns : y ∉ ns.foldr (fun m acc ↦ m.fn ∪ acc) ∅)
      (hzms : z ∉ ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅)
      (hwms : w ∉ ms.foldr (fun m acc ↦ m.fn ∪ acc) ∅) :
      ConfStructCong (.res x y ms (.res z w ns C)) (.res z w ns (.res x y ms C))
  /-- `SC-ResExt`: `x, y ∉ fn(C) ⇒ ν(x[m⃗⟩y) (C ∥ D) ≡C C ∥ ν(x[m⃗⟩y) D`. -/
  | resExt (x y : Name) (ms : List (Msg Name Label)) (C D : Conf Name Label)
      (hx : x ∉ C.fn) (hy : y ∉ C.fn) :
      ConfStructCong (.res x y ms (.par C D)) (.par C (.res x y ms D))
  /-- `SC-ResNil`: `x, y ∉ fn(C) ⇒ ν(x[ε⟩y) C ≡C C`. -/
  | resNil (x y : Name) (C : Conf Name Label) (hx : x ∉ C.fn) (hy : y ∉ C.fn) :
      ConfStructCong (.res x y [] C) C
  /-- `SC-Send'`: `ν(x[m⃗⟩y) (F-hat[send'(M, x)] ∥ C) ≡C ν(x[M, m⃗⟩y) (F-hat[x] ∥ C)`. -/
  | sendp (x y : Name) (ms : List (Msg Name Label)) (F : ThreadCtx Name Label)
      (M : Term Name Label) (C : Conf Name Label) (hF : F.HoleNotUnderSub) :
      ConfStructCong (.res x y ms (.par (F.fill (.sendp M (.var x))) C))
        (.res x y (.term M :: ms) (.par (F.fill (.var x)) C))
  /-- `SC-Select`: `ν(x[m⃗⟩y) (F[select ℓ x] ∥ C) ≡C ν(x[ℓ, m⃗⟩y) (F[x] ∥ C)`. -/
  | select (x y : Name) (ms : List (Msg Name Label)) (F : ThreadCtx Name Label)
      (ℓ : Label) (C : Conf Name Label) :
      ConfStructCong (.res x y ms (.par (F.fill (.select ℓ (.var x))) C))
        (.res x y (.label ℓ :: ms) (.par (F.fill (.var x)) C))
  /-- `SC-ParNil`: `C ∥ ◇() ≡C C`. -/
  | parNil (C : Conf Name Label) :
      ConfStructCong (.par C (.thread .child .unit)) C
  /-- `SC-ParComm`: `C ∥ D ≡C D ∥ C`. -/
  | parComm (C D : Conf Name Label) :
      ConfStructCong (.par C D) (.par D C)
  /-- `SC-ParAssoc`: `C ∥ (D ∥ E) ≡C (C ∥ D) ∥ E`. -/
  | parAssoc (C D E : Conf Name Label) :
      ConfStructCong (.par C (.par D E)) (.par (.par C D) E)
  /-- `SC-ConfSubst`: `φ(M⦃N/x⦄) ≡C (φ M)⦃N/x⦄`. -/
  | confSubst (φ : Marker) (M N : Term Name Label) (x : Name) :
      ConfStructCong (.thread φ (.esub M N x)) (.esub (.thread φ M) N x)
  /-- `SC-ConfSubstExt`: `(G[C])⦃M/x⦄ ≡C G[C⦃M/x⦄]` under capture-avoidance. -/
  | confSubstExt (G : ConfCtx Name Label) (C : Conf Name Label) (M : Term Name Label) (x : Name)
      (hfn : x ∉ G.fn) (hb : x ∉ G.holeBinders) (hdisj : Disjoint G.holeBinders M.fn) :
      ConfStructCong (.esub (G.fill C) M x) (G.fill (.esub C M x))

namespace ConfStructCong

/-- Configuration structural congruence is an equivalence relation. -/
theorem equivalence {Name : Type u} {Label : Type v} [DecidableEq Name] :
    Equivalence (ConfStructCong (Name := Name) (Label := Label)) :=
  ⟨ConfStructCong.refl, fun h ↦ ConfStructCong.symm h, fun h₁ h₂ ↦ ConfStructCong.trans h₁ h₂⟩

/-- Configuration structural congruence is preserved under plugging into any context `G`. -/
theorem fill {Name : Type u} {Label : Type v} [DecidableEq Name]
    (G : ConfCtx Name Label) {C C' : Conf Name Label} (h : ConfStructCong C C') :
    ConfStructCong (G.fill C) (G.fill C') := by
  induction G with
  | hole => exact h
  | parL _ D ih => exact .congPar ih (.refl D)
  | res x y ms _ ih => exact .congRes x y ms ih
  | esub _ M x ih => exact .congEsub M x ih

private theorem foldr_msg_fn_eq_union {Name : Type u} {Label : Type v} [DecidableEq Name]
    (m : Msg Name Label) (ms : List (Msg Name Label)) :
    (m :: ms).foldr (fun q acc ↦ q.fn ∪ acc) ∅ =
      m.fn ∪ ms.foldr (fun q acc ↦ q.fn ∪ acc) ∅ :=
  rfl

/-- Structurally congruent configurations have identical free-name finsets. -/
theorem fn_eq {Name : Type u} {Label : Type v} [DecidableEq Name]
    {C D : Conf Name Label} (h : ConfStructCong C D) : C.fn = D.fn := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congPar _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | congRes x y ms _ ih => simp [ih]
  | congEsub M x _ ih => simp [ih]
  | termSC φ hM => simp [hM.fn_eq]
  | resSwap x y C₀ =>
    simp only [Conf.fn_res, List.foldr_nil, Finset.empty_union]
    exact Finset.erase_right_comm
  | resComm x y z w ms ns C₀ _ _ _ _ hxns hyns hzms hwms =>
    simp only [Conf.fn_res]
    ext u
    simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨huy, hux, hums | ⟨huw, huz, huns | huC⟩⟩
      · exact ⟨fun h ↦ hwms (h ▸ hums), fun h ↦ hzms (h ▸ hums), Or.inr ⟨huy, hux, Or.inl hums⟩⟩
      · exact ⟨huw, huz, Or.inl huns⟩
      · exact ⟨huw, huz, Or.inr ⟨huy, hux, Or.inr huC⟩⟩
    · rintro ⟨huw, huz, huns | ⟨huy, hux, hums | huC⟩⟩
      · exact ⟨fun h ↦ hyns (h ▸ huns), fun h ↦ hxns (h ▸ huns), Or.inr ⟨huw, huz, Or.inl huns⟩⟩
      · exact ⟨huy, hux, Or.inl hums⟩
      · exact ⟨huy, hux, Or.inr ⟨huw, huz, Or.inr huC⟩⟩
  | resExt x y ms C₀ D₀ hx hy =>
    simp only [Conf.fn_res, Conf.fn_par]
    ext u
    simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨huy, hux, hum | huC | huD⟩
      · exact Or.inr ⟨huy, hux, Or.inl hum⟩
      · exact Or.inl huC
      · exact Or.inr ⟨huy, hux, Or.inr huD⟩
    · rintro (huC | ⟨huy, hux, hum | huD⟩)
      · exact ⟨fun h ↦ hy (h ▸ huC), fun h ↦ hx (h ▸ huC), Or.inr (Or.inl huC)⟩
      · exact ⟨huy, hux, Or.inl hum⟩
      · exact ⟨huy, hux, Or.inr (Or.inr huD)⟩
  | resNil x y C₀ hx hy =>
    simp only [Conf.fn_res, List.foldr_nil, Finset.empty_union]
    ext u
    simp only [Finset.mem_erase]
    exact ⟨fun ⟨_, _, hu⟩ ↦ hu, fun hu ↦ ⟨fun h ↦ hy (h ▸ hu), fun h ↦ hx (h ▸ hu), hu⟩⟩
  | sendp x y ms F M C₀ hF =>
    have hb : F.holeBinders = ∅ := (ThreadCtx.holeNotUnderSub_iff_holeBinders F).mp hF
    simp only [Conf.fn_res, Conf.fn_par, ThreadCtx.fn_fill_eq, hb, Finset.sdiff_empty,
      Term.fn_sendp, Term.fn_var, foldr_msg_fn_eq_union, Msg.fn_term]
    ext u
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    tauto
  | select x y ms F ℓ C₀ =>
    simp only [Conf.fn_res, Conf.fn_par, ThreadCtx.fn_fill_eq, Term.fn_select, Term.fn_var,
      foldr_msg_fn_eq_union, Msg.fn_label, Finset.empty_union]
  | parNil C₀ => simp
  | parComm C₀ D₀ => simp [Finset.union_comm]
  | parAssoc C₀ D₀ E₀ => simp [Finset.union_assoc]
  | confSubst φ M N x => simp
  | confSubstExt G C₀ M x hfn _ hdisj =>
    simp only [Conf.fn_esub, ConfCtx.fn_fill_eq]
    ext u
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro (⟨hux, huG | ⟨huC, huB⟩⟩ | huM)
      · exact Or.inl huG
      · exact Or.inr ⟨Or.inl ⟨hux, huC⟩, huB⟩
      · have huB : u ∉ G.holeBinders := Finset.disjoint_right.mp hdisj huM
        exact Or.inr ⟨Or.inr huM, huB⟩
    · rintro (huG | ⟨⟨hux, huC⟩ | huM, huB⟩)
      · have hux : u ≠ x := fun h ↦ hfn (h ▸ huG)
        exact Or.inl ⟨hux, Or.inl huG⟩
      · exact Or.inl ⟨hux, Or.inr ⟨huC, huB⟩⟩
      · exact Or.inr huM

end ConfStructCong

end ConcurrentGV
