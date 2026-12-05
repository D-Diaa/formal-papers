module

public import PaperLib.Logic.TransitionSystem.InternalPi.AlphaEquiv
import Mathlib.Data.Finset.Insert

/-!
# Polyadic Internal π-Calculus: Static Contexts, Polarities, and Non-Interaction

This module formalizes static process contexts, free input/output subject polarities, and
non-interaction predicates for the polyadic internal π-calculus (πI):

- `InternalPi.StaticCtx`: static contexts `(ν resNames)(proc | [·])` with plugging (`plug`),
  identity (`id`), composition (`comp`), nominal permutation (`perm`), and free names (`fn`),
  together with equivariance, free-name, and α-congruence laws.
- `InternalPi.HasFreeIn`, `InternalPi.HasFreeOut`: inductive predicates recording when a name
  occurs free in input or output subject position in a process (including through constant
  unfolding), proved to be contained in `Proc.fn`, equivariant, invariant under α-equivalence,
  and stable across α-equivalent constant unfoldings under closed constant environments.
- `InternalPi.CannotInteractProc`, `InternalPi.CannotInteractCtx`: non-interaction predicates
  for processes and static contexts, with symmetry, composition, restriction monotonicity,
  disjoint-support criteria, equivariance, and α-invariance.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

public section

namespace InternalPi

universe u v

private theorem list_toFinset_map {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) : (l.map f).toFinset = l.toFinset.image f := by
  ext x; simp

/-! ### Static Contexts -/

/-- A static context `(ν resNames)(proc | [·])` in the internal π-calculus. -/
@[ext]
structure StaticCtx (Name : Type u) (Const : Type v) : Type (max u v) where
  /-- Outer restricted names of the static context. -/ resNames : List Name
  /-- Parallel companion process of the static context. -/ proc : Proc Name Const
  deriving DecidableEq

namespace StaticCtx

variable {Name : Type u} {Const : Type v}

/-- Plug a process `P` into the hole of a static context `C`. -/
def plug (C : StaticCtx Name Const) (P : Proc Name Const) : Proc Name Const :=
  Proc.resList C.resNames (.par C.proc P)

/-- Unfolding lemma for `StaticCtx.plug`. -/
theorem plug_def (C : StaticCtx Name Const) (P : Proc Name Const) :
    C.plug P = Proc.resList C.resNames (.par C.proc P) := by rfl

/-- The identity static context `0 | [·]`. -/
def id : StaticCtx Name Const := ⟨[], .nil⟩

/-- Definitional expansion of `StaticCtx.id`. -/
lemma id_def : (StaticCtx.id : StaticCtx Name Const) = ⟨[], .nil⟩ := by rfl

@[simp] theorem id_resNames : (StaticCtx.id : StaticCtx Name Const).resNames = [] := by rfl

@[simp] theorem id_proc : (StaticCtx.id : StaticCtx Name Const).proc = .nil := by rfl

/-- Composition of two static contexts. -/
def comp (C₁ C₂ : StaticCtx Name Const) : StaticCtx Name Const :=
  ⟨C₁.resNames ++ C₂.resNames, .par C₁.proc C₂.proc⟩

/-- Definitional expansion of `StaticCtx.comp`. -/
lemma comp_def (C₁ C₂ : StaticCtx Name Const) :
    C₁.comp C₂ = ⟨C₁.resNames ++ C₂.resNames, .par C₁.proc C₂.proc⟩ := by rfl

@[simp] theorem comp_resNames (C₁ C₂ : StaticCtx Name Const) :
    (C₁.comp C₂).resNames = C₁.resNames ++ C₂.resNames := by rfl

@[simp] theorem comp_proc (C₁ C₂ : StaticCtx Name Const) :
    (C₁.comp C₂).proc = .par C₁.proc C₂.proc := by rfl

/-- Action of a name permutation on a static context. -/
def perm (π : Equiv.Perm Name) (C : StaticCtx Name Const) : StaticCtx Name Const :=
  ⟨C.resNames.map π, C.proc.perm π⟩

/-- Definitional expansion of `StaticCtx.perm`. -/
lemma perm_def (π : Equiv.Perm Name) (C : StaticCtx Name Const) :
    C.perm π = ⟨C.resNames.map π, C.proc.perm π⟩ := by rfl

@[simp] theorem perm_resNames (π : Equiv.Perm Name) (C : StaticCtx Name Const) :
    (C.perm π).resNames = C.resNames.map π := by rfl

@[simp] theorem perm_proc (π : Equiv.Perm Name) (C : StaticCtx Name Const) :
    (C.perm π).proc = C.proc.perm π := by rfl

/-- Free names of a static context (companion free names outside its outer restrictions). -/
def fn [DecidableEq Name] (C : StaticCtx Name Const) : Finset Name :=
  C.proc.fn \ C.resNames.toFinset

/-- Unfolding lemma for `StaticCtx.fn`. -/
theorem fn_def [DecidableEq Name] (C : StaticCtx Name Const) :
    C.fn = C.proc.fn \ C.resNames.toFinset := by rfl

@[simp] theorem fn_id [DecidableEq Name] : (StaticCtx.id : StaticCtx Name Const).fn = ∅ := by
  simp [fn_def]

@[simp] theorem fn_perm [DecidableEq Name] (π : Equiv.Perm Name) (C : StaticCtx Name Const) :
    (C.perm π).fn = C.fn.image π := by
  simp [fn_def, Finset.image_sdiff _ _ π.injective, list_toFinset_map]

/-- Free names of a composed static context. -/
theorem fn_comp [DecidableEq Name] (C₁ C₂ : StaticCtx Name Const) :
    (C₁.comp C₂).fn =
      (C₁.proc.fn ∪ C₂.proc.fn) \ (C₁.resNames.toFinset ∪ C₂.resNames.toFinset) := by
  simp [fn_def]

/-- Free names of a composed static context lie in the union of its components' free names. -/
theorem fn_comp_subset [DecidableEq Name] (C₁ C₂ : StaticCtx Name Const) :
    (C₁.comp C₂).fn ⊆ C₁.fn ∪ C₂.fn := by
  intro x hx
  rw [fn_comp, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hx
  rw [Finset.mem_union, fn_def, fn_def, Finset.mem_sdiff, Finset.mem_sdiff]
  rcases hx with ⟨hL | hR, hnot⟩
  · exact Or.inl ⟨hL, fun h => hnot (Or.inl h)⟩
  · exact Or.inr ⟨hR, fun h => hnot (Or.inr h)⟩

@[simp] theorem plug_id (P : Proc Name Const) :
    (StaticCtx.id : StaticCtx Name Const).plug P = .par .nil P := by simp [plug_def]

@[simp] theorem plug_perm (π : Equiv.Perm Name) (C : StaticCtx Name Const) (P : Proc Name Const) :
    (C.perm π).plug (P.perm π) = (C.plug P).perm π := by simp [plug_def]

@[simp] theorem fn_plug [DecidableEq Name] (C : StaticCtx Name Const) (P : Proc Name Const) :
    (C.plug P).fn = (C.proc.fn ∪ P.fn) \ C.resNames.toFinset := by simp [plug_def]

@[simp] theorem perm_one (C : StaticCtx Name Const) : C.perm 1 = C := by ext <;> simp

/-- Composition law for `StaticCtx.perm`. -/
theorem perm_mul (π₁ π₂ : Equiv.Perm Name) (C : StaticCtx Name Const) :
    (C.perm π₂).perm π₁ = C.perm (π₁ * π₂) := by
  ext <;> simp [List.map_map, Function.comp_def, Proc.perm_mul]

@[simp] theorem perm_inv_perm (π : Equiv.Perm Name) (C : StaticCtx Name Const) :
    (C.perm π).perm π⁻¹ = C := by rw [perm_mul, inv_mul_cancel, perm_one]

@[simp] theorem perm_perm_inv (π : Equiv.Perm Name) (C : StaticCtx Name Const) :
    (C.perm π⁻¹).perm π = C := by rw [perm_mul, mul_inv_cancel, perm_one]

@[simp] theorem perm_id (π : Equiv.Perm Name) :
    (StaticCtx.id : StaticCtx Name Const).perm π = StaticCtx.id := by ext <;> simp

@[simp] theorem perm_comp (π : Equiv.Perm Name) (C₁ C₂ : StaticCtx Name Const) :
    (C₁.comp C₂).perm π = (C₁.perm π).comp (C₂.perm π) := by ext <;> simp

/-- Plugging α-equivalent processes into a static context yields α-equivalent processes. -/
theorem plug_equivAlpha [DecidableEq Name] (C : StaticCtx Name Const)
    {P Q : Proc Name Const} (h : Proc.EquivAlpha P Q) :
    Proc.EquivAlpha (C.plug P) (C.plug Q) := by
  rw [plug_def, plug_def]
  exact Proc.EquivAlpha.resList C.resNames (.par (Proc.EquivAlpha.refl C.proc) h)

/-- Plugging α-equivalent processes into static contexts with identical outer restrictions and
α-equivalent companions yields α-equivalent processes. -/
theorem plug_equivAlpha_congr [DecidableEq Name] {C₁ C₂ : StaticCtx Name Const}
    {P Q : Proc Name Const} (hres : C₁.resNames = C₂.resNames)
    (hproc : Proc.EquivAlpha C₁.proc C₂.proc) (hPQ : Proc.EquivAlpha P Q) :
    Proc.EquivAlpha (C₁.plug P) (C₂.plug Q) := by
  rw [plug_def, plug_def, hres]
  exact Proc.EquivAlpha.resList C₂.resNames (.par hproc hPQ)

end StaticCtx

/-! ### Free Input/Output Polarities and Non-Interaction -/

/-- `HasFreeIn env P x` holds when name `x` occurs free in input subject position in `P`
(including through constant unfolding in `env`). -/
inductive HasFreeIn {Name : Type u} {Const : Type v} (env : ConstEnv Name Const) :
    Proc Name Const → Name → Prop
  | inp_subj (a : Name) (bs : List Name) (P : Proc Name Const) : HasFreeIn env (.inp a bs P) a
  | inp_body {a : Name} {bs : List Name} {P : Proc Name Const} {x : Name} :
      x ∉ bs → HasFreeIn env P x → HasFreeIn env (.inp a bs P) x
  | bout_body {a : Name} {bs : List Name} {P : Proc Name Const} {x : Name} :
      x ∉ bs → HasFreeIn env P x → HasFreeIn env (.bout a bs P) x
  | res {a : Name} {P : Proc Name Const} {x : Name} :
      x ≠ a → HasFreeIn env P x → HasFreeIn env (.res a P) x
  | parL {P Q : Proc Name Const} {x : Name} : HasFreeIn env P x → HasFreeIn env (.par P Q) x
  | parR {P Q : Proc Name Const} {x : Name} : HasFreeIn env Q x → HasFreeIn env (.par P Q) x
  | rep_subj (a : Name) (bs : List Name) (P : Proc Name Const) : HasFreeIn env (.rep a bs P) a
  | rep_body {a : Name} {bs : List Name} {P : Proc Name Const} {x : Name} :
      x ∉ bs → HasFreeIn env P x → HasFreeIn env (.rep a bs P) x
  | con {k : Const} {args : List Name} {π : Equiv.Perm Name} {x : Name} :
      (env k).params.map π = args →
      HasFreeIn env ((env k).body.perm π) x →
      HasFreeIn env (.conApp k args) x

/-- `HasFreeOut env P x` holds when name `x` occurs free in output subject position in `P`
(including through constant unfolding in `env`). -/
inductive HasFreeOut {Name : Type u} {Const : Type v} (env : ConstEnv Name Const) :
    Proc Name Const → Name → Prop
  | inp_body {a : Name} {bs : List Name} {P : Proc Name Const} {x : Name} :
      x ∉ bs → HasFreeOut env P x → HasFreeOut env (.inp a bs P) x
  | bout_subj (a : Name) (bs : List Name) (P : Proc Name Const) : HasFreeOut env (.bout a bs P) a
  | bout_body {a : Name} {bs : List Name} {P : Proc Name Const} {x : Name} :
      x ∉ bs → HasFreeOut env P x → HasFreeOut env (.bout a bs P) x
  | res {a : Name} {P : Proc Name Const} {x : Name} :
      x ≠ a → HasFreeOut env P x → HasFreeOut env (.res a P) x
  | parL {P Q : Proc Name Const} {x : Name} : HasFreeOut env P x → HasFreeOut env (.par P Q) x
  | parR {P Q : Proc Name Const} {x : Name} : HasFreeOut env Q x → HasFreeOut env (.par P Q) x
  | rep_body {a : Name} {bs : List Name} {P : Proc Name Const} {x : Name} :
      x ∉ bs → HasFreeOut env P x → HasFreeOut env (.rep a bs P) x
  | con {k : Const} {args : List Name} {π : Equiv.Perm Name} {x : Name} :
      (env k).params.map π = args →
      HasFreeOut env ((env k).body.perm π) x →
      HasFreeOut env (.conApp k args) x

namespace HasFreeIn

variable {Name : Type u} {Const : Type v} {env : ConstEnv Name Const}

@[simp] theorem nil_iff (x : Name) : ¬ HasFreeIn env .nil x := by intro h; cases h

@[simp] theorem inp_iff (a : Name) (bs : List Name) (P : Proc Name Const) (x : Name) :
    HasFreeIn env (.inp a bs P) x ↔ x = a ∨ (x ∉ bs ∧ HasFreeIn env P x) := by
  constructor
  · intro h; cases h with
    | inp_subj => exact Or.inl rfl
    | inp_body hx hP => exact Or.inr ⟨hx, hP⟩
  · rintro (rfl | ⟨hx, hP⟩)
    · exact .inp_subj _ _ _
    · exact .inp_body hx hP

@[simp] theorem bout_iff (a : Name) (bs : List Name) (P : Proc Name Const) (x : Name) :
    HasFreeIn env (.bout a bs P) x ↔ x ∉ bs ∧ HasFreeIn env P x :=
  ⟨fun h => by cases h with | bout_body hx hP => exact ⟨hx, hP⟩, fun ⟨hx, hP⟩ => .bout_body hx hP⟩

@[simp] theorem res_iff (a : Name) (P : Proc Name Const) (x : Name) :
    HasFreeIn env (.res a P) x ↔ x ≠ a ∧ HasFreeIn env P x :=
  ⟨fun h => by cases h with | res hne hP => exact ⟨hne, hP⟩, fun ⟨hne, hP⟩ => .res hne hP⟩

@[simp] theorem resList_iff (cs : List Name) (P : Proc Name Const) (x : Name) :
    HasFreeIn env (Proc.resList cs P) x ↔ x ∉ cs ∧ HasFreeIn env P x := by
  induction cs with
  | nil => simp
  | cons a cs ih => simp [ih, and_assoc]

@[simp] theorem par_iff (P Q : Proc Name Const) (x : Name) :
    HasFreeIn env (.par P Q) x ↔ HasFreeIn env P x ∨ HasFreeIn env Q x := by
  constructor
  · intro h; cases h with
    | parL hP => exact Or.inl hP
    | parR hQ => exact Or.inr hQ
  · rintro (hP | hQ)
    · exact .parL hP
    · exact .parR hQ

@[simp] theorem rep_iff (a : Name) (bs : List Name) (P : Proc Name Const) (x : Name) :
    HasFreeIn env (.rep a bs P) x ↔ x = a ∨ (x ∉ bs ∧ HasFreeIn env P x) := by
  constructor
  · intro h; cases h with
    | rep_subj => exact Or.inl rfl
    | rep_body hx hP => exact Or.inr ⟨hx, hP⟩
  · rintro (rfl | ⟨hx, hP⟩)
    · exact .rep_subj _ _ _
    · exact .rep_body hx hP

/-- Inversion lemma for `HasFreeIn` on constant application. -/
theorem conApp_iff (k : Const) (args : List Name) (x : Name) :
    HasFreeIn env (.conApp k args) x ↔
      ∃ π : Equiv.Perm Name, (env k).params.map π = args ∧
        HasFreeIn env ((env k).body.perm π) x :=
  ⟨fun h => by cases h with | con hmap hbody => exact ⟨_, hmap, hbody⟩,
    fun ⟨_, hmap, hbody⟩ => .con hmap hbody⟩

@[simp] theorem plug_iff (C : StaticCtx Name Const) (P : Proc Name Const) (x : Name) :
    HasFreeIn env (C.plug P) x ↔
      x ∉ C.resNames ∧ (HasFreeIn env C.proc x ∨ HasFreeIn env P x) := by
  simp [StaticCtx.plug_def]

/-- Under a closed constant environment, every free input name is a free name of the process. -/
theorem mem_fn [DecidableEq Name] (henv : env.IsClosed) {P : Proc Name Const} {x : Name}
    (h : HasFreeIn env P x) : x ∈ P.fn := by
  induction h with
  | inp_subj => simp
  | inp_body hx _ ih => simp [ih, hx]
  | bout_body hx _ ih => simp [ih, hx]
  | res hne _ ih => simp [ih, hne]
  | parL _ ih => simp [ih]
  | parR _ ih => simp [ih]
  | rep_subj => simp
  | rep_body hx _ ih => simp [ih, hx]
  | @con k args π x hmap _ ih =>
    rw [Proc.fn_perm] at ih
    rcases Finset.mem_image.mp ih with ⟨y, hy, rfl⟩
    have hy' : y ∈ (env k).params := List.mem_toFinset.mp (henv.body_fn_subset k hy)
    rw [Proc.fn_conApp, ← hmap, List.mem_toFinset]
    exact List.mem_map_of_mem hy'

/-- Equivariance of `HasFreeIn` under name permutations. -/
theorem perm (σ : Equiv.Perm Name) {P : Proc Name Const} {x : Name}
    (h : HasFreeIn env P x) : HasFreeIn env (P.perm σ) (σ x) := by
  induction h with
  | inp_subj => rw [Proc.perm_inp]; exact .inp_subj _ _ _
  | inp_body hx _ ih =>
    rw [Proc.perm_inp]; exact .inp_body (by simpa [σ.injective.eq_iff] using hx) ih
  | bout_body hx _ ih =>
    rw [Proc.perm_bout]; exact .bout_body (by simpa [σ.injective.eq_iff] using hx) ih
  | res hne _ ih => rw [Proc.perm_res]; exact .res (fun h => hne (σ.injective h)) ih
  | parL _ ih => rw [Proc.perm_par]; exact .parL ih
  | parR _ ih => rw [Proc.perm_par]; exact .parR ih
  | rep_subj => rw [Proc.perm_rep]; exact .rep_subj _ _ _
  | rep_body hx _ ih =>
    rw [Proc.perm_rep]; exact .rep_body (by simpa [σ.injective.eq_iff] using hx) ih
  | @con k args π x hmap _ ih =>
    rw [Proc.perm_conApp]
    exact .con (π := σ * π) (by rw [← hmap, List.map_map]; rfl) (by simpa [Proc.perm_mul] using ih)

/-- Equivalence form of equivariance for `HasFreeIn`. -/
@[simp] theorem perm_iff (σ : Equiv.Perm Name) (P : Proc Name Const) (x : Name) :
    HasFreeIn env (P.perm σ) (σ x) ↔ HasFreeIn env P x :=
  ⟨fun h => by simpa using h.perm σ⁻¹, fun h => h.perm σ⟩

/-- Under a closed constant environment, `HasFreeIn` is invariant under α-equivalence. -/
theorem equivAlpha [DecidableEq Name] (henv : env.IsClosed) {P Q : Proc Name Const} {x : Name}
    (h : HasFreeIn env P x) (hα : Proc.EquivAlpha P Q) : HasFreeIn env Q x := by
  induction h generalizing Q with
  | inp_subj => cases hα with | inp => exact .inp_subj _ _ _
  | @inp_body a bs P x hx hP ih =>
    cases hα with
    | @inp _ _ bs₂ _ Q' π hmap hfix hbody =>
      have hx_fix : π x = x := hfix x (Finset.mem_sdiff.mpr ⟨hP.mem_fn henv, by simpa using hx⟩)
      have hx₂ : x ∉ bs₂ := by
        rw [← hmap, List.mem_map]; rintro ⟨b, hb, hbx⟩
        exact hx (π.injective (hbx.trans hx_fix.symm) ▸ hb)
      have hQ' : HasFreeIn env (Q'.perm π⁻¹) x := ih (by simpa using hbody.perm π⁻¹)
      exact .inp_body hx₂ (by simpa [hx_fix] using hQ'.perm π)
  | @bout_body a bs P x hx hP ih =>
    cases hα with
    | @bout _ _ bs₂ _ Q' π hmap hfix hbody =>
      have hx_fix : π x = x := hfix x (Finset.mem_sdiff.mpr ⟨hP.mem_fn henv, by simpa using hx⟩)
      have hx₂ : x ∉ bs₂ := by
        rw [← hmap, List.mem_map]; rintro ⟨b, hb, hbx⟩
        exact hx (π.injective (hbx.trans hx_fix.symm) ▸ hb)
      have hQ' : HasFreeIn env (Q'.perm π⁻¹) x := ih (by simpa using hbody.perm π⁻¹)
      exact .bout_body hx₂ (by simpa [hx_fix] using hQ'.perm π)
  | @res a P x hne hP ih =>
    cases hα with
    | @res _ b _ Q' π hmap hfix hbody =>
      have hx_fix : π x = x := hfix x (Finset.mem_erase.mpr ⟨hne, hP.mem_fn henv⟩)
      have hneb : x ≠ b := fun hxb => hne (π.injective (hx_fix.trans (hxb.trans hmap.symm)))
      have hQ' : HasFreeIn env (Q'.perm π⁻¹) x := ih (by simpa using hbody.perm π⁻¹)
      exact .res hneb (by simpa [hx_fix] using hQ'.perm π)
  | parL _ ih => cases hα with | par hP _ => exact .parL (ih hP)
  | parR _ ih => cases hα with | par _ hQ => exact .parR (ih hQ)
  | rep_subj => cases hα with | rep => exact .rep_subj _ _ _
  | @rep_body a bs P x hx hP ih =>
    cases hα with
    | @rep _ _ bs₂ _ Q' π hmap hfix hbody =>
      have hx_fix : π x = x := hfix x (Finset.mem_sdiff.mpr ⟨hP.mem_fn henv, by simpa using hx⟩)
      have hx₂ : x ∉ bs₂ := by
        rw [← hmap, List.mem_map]; rintro ⟨b, hb, hbx⟩
        exact hx (π.injective (hbx.trans hx_fix.symm) ▸ hb)
      have hQ' : HasFreeIn env (Q'.perm π⁻¹) x := ih (by simpa using hbody.perm π⁻¹)
      exact .rep_body hx₂ (by simpa [hx_fix] using hQ'.perm π)
  | con hmap hbody => cases hα with | conApp => exact .con hmap hbody

/-- Equivalence form of α-invariance for `HasFreeIn`. -/
theorem equivAlpha_iff [DecidableEq Name] (henv : env.IsClosed) {P Q : Proc Name Const}
    (hα : Proc.EquivAlpha P Q) (x : Name) : HasFreeIn env P x ↔ HasFreeIn env Q x :=
  ⟨fun h => h.equivAlpha henv hα, fun h => h.equivAlpha henv hα.symm⟩

/-- Under a closed constant environment, `HasFreeIn` agrees across any α-equivalent unfolding
of a constant application. -/
theorem conApp_iff_of_absEquivAlpha [DecidableEq Name] (henv : env.IsClosed)
    {k : Const} {args : List Name} {P : Proc Name Const}
    (habs : AbsEquivAlpha (env k).params (env k).body args P) (x : Name) :
    HasFreeIn env (.conApp k args) x ↔ HasFreeIn env P x := by
  rcases AbsEquivAlpha.iff.mp habs with ⟨π₂, hmap₂, _, hbody₂⟩
  constructor
  · intro h
    obtain ⟨π₁, hmap₁, hP₁⟩ := (conApp_iff k args x).mp h
    have heq_fn : ∀ y ∈ (env k).body.fn, (π₂⁻¹ * π₁) y = y := by
      intro y hy
      have hy' : y ∈ (env k).params := List.mem_toFinset.mp (henv.body_fn_subset k hy)
      have hEq : (env k).params.map π₁ = (env k).params.map π₂ := hmap₁.trans hmap₂.symm
      simp [List.map_inj_left.mp hEq y hy']
    have hα₁ : Proc.EquivAlpha ((env k).body.perm π₁) ((env k).body.perm π₂) := by
      simpa [Proc.perm_mul] using (Proc.EquivAlpha.perm_of_eqOn_fn heq_fn).perm π₂
    exact hP₁.equivAlpha henv (hα₁.trans hbody₂)
  · intro hP
    exact .con hmap₂ (hP.equivAlpha henv hbody₂.symm)

end HasFreeIn

namespace HasFreeOut

variable {Name : Type u} {Const : Type v} {env : ConstEnv Name Const}

@[simp] theorem nil_iff (x : Name) : ¬ HasFreeOut env .nil x := by intro h; cases h

@[simp] theorem inp_iff (a : Name) (bs : List Name) (P : Proc Name Const) (x : Name) :
    HasFreeOut env (.inp a bs P) x ↔ x ∉ bs ∧ HasFreeOut env P x :=
  ⟨fun h => by cases h with | inp_body hx hP => exact ⟨hx, hP⟩, fun ⟨hx, hP⟩ => .inp_body hx hP⟩

@[simp] theorem bout_iff (a : Name) (bs : List Name) (P : Proc Name Const) (x : Name) :
    HasFreeOut env (.bout a bs P) x ↔ x = a ∨ (x ∉ bs ∧ HasFreeOut env P x) := by
  constructor
  · intro h; cases h with
    | bout_subj => exact Or.inl rfl
    | bout_body hx hP => exact Or.inr ⟨hx, hP⟩
  · rintro (rfl | ⟨hx, hP⟩)
    · exact .bout_subj _ _ _
    · exact .bout_body hx hP

@[simp] theorem res_iff (a : Name) (P : Proc Name Const) (x : Name) :
    HasFreeOut env (.res a P) x ↔ x ≠ a ∧ HasFreeOut env P x :=
  ⟨fun h => by cases h with | res hne hP => exact ⟨hne, hP⟩, fun ⟨hne, hP⟩ => .res hne hP⟩

@[simp] theorem resList_iff (cs : List Name) (P : Proc Name Const) (x : Name) :
    HasFreeOut env (Proc.resList cs P) x ↔ x ∉ cs ∧ HasFreeOut env P x := by
  induction cs with
  | nil => simp
  | cons a cs ih => simp [ih, and_assoc]

@[simp] theorem par_iff (P Q : Proc Name Const) (x : Name) :
    HasFreeOut env (.par P Q) x ↔ HasFreeOut env P x ∨ HasFreeOut env Q x := by
  constructor
  · intro h; cases h with
    | parL hP => exact Or.inl hP
    | parR hQ => exact Or.inr hQ
  · rintro (hP | hQ)
    · exact .parL hP
    · exact .parR hQ

@[simp] theorem rep_iff (a : Name) (bs : List Name) (P : Proc Name Const) (x : Name) :
    HasFreeOut env (.rep a bs P) x ↔ x ∉ bs ∧ HasFreeOut env P x :=
  ⟨fun h => by cases h with | rep_body hx hP => exact ⟨hx, hP⟩, fun ⟨hx, hP⟩ => .rep_body hx hP⟩

/-- Inversion lemma for `HasFreeOut` on constant application. -/
theorem conApp_iff (k : Const) (args : List Name) (x : Name) :
    HasFreeOut env (.conApp k args) x ↔
      ∃ π : Equiv.Perm Name, (env k).params.map π = args ∧
        HasFreeOut env ((env k).body.perm π) x :=
  ⟨fun h => by cases h with | con hmap hbody => exact ⟨_, hmap, hbody⟩,
    fun ⟨_, hmap, hbody⟩ => .con hmap hbody⟩

@[simp] theorem plug_iff (C : StaticCtx Name Const) (P : Proc Name Const) (x : Name) :
    HasFreeOut env (C.plug P) x ↔
      x ∉ C.resNames ∧ (HasFreeOut env C.proc x ∨ HasFreeOut env P x) := by
  simp [StaticCtx.plug_def]

/-- Under a closed constant environment, every free output name is a free name of the process. -/
theorem mem_fn [DecidableEq Name] (henv : env.IsClosed) {P : Proc Name Const} {x : Name}
    (h : HasFreeOut env P x) : x ∈ P.fn := by
  induction h with
  | inp_body hx _ ih => simp [ih, hx]
  | bout_subj => simp
  | bout_body hx _ ih => simp [ih, hx]
  | res hne _ ih => simp [ih, hne]
  | parL _ ih => simp [ih]
  | parR _ ih => simp [ih]
  | rep_body hx _ ih => simp [ih, hx]
  | @con k args π x hmap _ ih =>
    rw [Proc.fn_perm] at ih
    rcases Finset.mem_image.mp ih with ⟨y, hy, rfl⟩
    have hy' : y ∈ (env k).params := List.mem_toFinset.mp (henv.body_fn_subset k hy)
    rw [Proc.fn_conApp, ← hmap, List.mem_toFinset]
    exact List.mem_map_of_mem hy'

/-- Equivariance of `HasFreeOut` under name permutations. -/
theorem perm (σ : Equiv.Perm Name) {P : Proc Name Const} {x : Name}
    (h : HasFreeOut env P x) : HasFreeOut env (P.perm σ) (σ x) := by
  induction h with
  | inp_body hx _ ih =>
    rw [Proc.perm_inp]; exact .inp_body (by simpa [σ.injective.eq_iff] using hx) ih
  | bout_subj => rw [Proc.perm_bout]; exact .bout_subj _ _ _
  | bout_body hx _ ih =>
    rw [Proc.perm_bout]; exact .bout_body (by simpa [σ.injective.eq_iff] using hx) ih
  | res hne _ ih => rw [Proc.perm_res]; exact .res (fun h => hne (σ.injective h)) ih
  | parL _ ih => rw [Proc.perm_par]; exact .parL ih
  | parR _ ih => rw [Proc.perm_par]; exact .parR ih
  | rep_body hx _ ih =>
    rw [Proc.perm_rep]; exact .rep_body (by simpa [σ.injective.eq_iff] using hx) ih
  | @con k args π x hmap _ ih =>
    rw [Proc.perm_conApp]
    exact .con (π := σ * π) (by rw [← hmap, List.map_map]; rfl) (by simpa [Proc.perm_mul] using ih)

/-- Equivalence form of equivariance for `HasFreeOut`. -/
@[simp] theorem perm_iff (σ : Equiv.Perm Name) (P : Proc Name Const) (x : Name) :
    HasFreeOut env (P.perm σ) (σ x) ↔ HasFreeOut env P x :=
  ⟨fun h => by simpa using h.perm σ⁻¹, fun h => h.perm σ⟩

/-- Under a closed constant environment, `HasFreeOut` is invariant under α-equivalence. -/
theorem equivAlpha [DecidableEq Name] (henv : env.IsClosed) {P Q : Proc Name Const} {x : Name}
    (h : HasFreeOut env P x) (hα : Proc.EquivAlpha P Q) : HasFreeOut env Q x := by
  induction h generalizing Q with
  | @inp_body a bs P x hx hP ih =>
    cases hα with
    | @inp _ _ bs₂ _ Q' π hmap hfix hbody =>
      have hx_fix : π x = x := hfix x (Finset.mem_sdiff.mpr ⟨hP.mem_fn henv, by simpa using hx⟩)
      have hx₂ : x ∉ bs₂ := by
        rw [← hmap, List.mem_map]; rintro ⟨b, hb, hbx⟩
        exact hx (π.injective (hbx.trans hx_fix.symm) ▸ hb)
      have hQ' : HasFreeOut env (Q'.perm π⁻¹) x := ih (by simpa using hbody.perm π⁻¹)
      exact .inp_body hx₂ (by simpa [hx_fix] using hQ'.perm π)
  | bout_subj => cases hα with | bout => exact .bout_subj _ _ _
  | @bout_body a bs P x hx hP ih =>
    cases hα with
    | @bout _ _ bs₂ _ Q' π hmap hfix hbody =>
      have hx_fix : π x = x := hfix x (Finset.mem_sdiff.mpr ⟨hP.mem_fn henv, by simpa using hx⟩)
      have hx₂ : x ∉ bs₂ := by
        rw [← hmap, List.mem_map]; rintro ⟨b, hb, hbx⟩
        exact hx (π.injective (hbx.trans hx_fix.symm) ▸ hb)
      have hQ' : HasFreeOut env (Q'.perm π⁻¹) x := ih (by simpa using hbody.perm π⁻¹)
      exact .bout_body hx₂ (by simpa [hx_fix] using hQ'.perm π)
  | @res a P x hne hP ih =>
    cases hα with
    | @res _ b _ Q' π hmap hfix hbody =>
      have hx_fix : π x = x := hfix x (Finset.mem_erase.mpr ⟨hne, hP.mem_fn henv⟩)
      have hneb : x ≠ b := fun hxb => hne (π.injective (hx_fix.trans (hxb.trans hmap.symm)))
      have hQ' : HasFreeOut env (Q'.perm π⁻¹) x := ih (by simpa using hbody.perm π⁻¹)
      exact .res hneb (by simpa [hx_fix] using hQ'.perm π)
  | parL _ ih => cases hα with | par hP _ => exact .parL (ih hP)
  | parR _ ih => cases hα with | par _ hQ => exact .parR (ih hQ)
  | @rep_body a bs P x hx hP ih =>
    cases hα with
    | @rep _ _ bs₂ _ Q' π hmap hfix hbody =>
      have hx_fix : π x = x := hfix x (Finset.mem_sdiff.mpr ⟨hP.mem_fn henv, by simpa using hx⟩)
      have hx₂ : x ∉ bs₂ := by
        rw [← hmap, List.mem_map]; rintro ⟨b, hb, hbx⟩
        exact hx (π.injective (hbx.trans hx_fix.symm) ▸ hb)
      have hQ' : HasFreeOut env (Q'.perm π⁻¹) x := ih (by simpa using hbody.perm π⁻¹)
      exact .rep_body hx₂ (by simpa [hx_fix] using hQ'.perm π)
  | con hmap hbody => cases hα with | conApp => exact .con hmap hbody

/-- Equivalence form of α-invariance for `HasFreeOut`. -/
theorem equivAlpha_iff [DecidableEq Name] (henv : env.IsClosed) {P Q : Proc Name Const}
    (hα : Proc.EquivAlpha P Q) (x : Name) : HasFreeOut env P x ↔ HasFreeOut env Q x :=
  ⟨fun h => h.equivAlpha henv hα, fun h => h.equivAlpha henv hα.symm⟩

/-- Under a closed constant environment, `HasFreeOut` agrees across any α-equivalent unfolding
of a constant application. -/
theorem conApp_iff_of_absEquivAlpha [DecidableEq Name] (henv : env.IsClosed)
    {k : Const} {args : List Name} {P : Proc Name Const}
    (habs : AbsEquivAlpha (env k).params (env k).body args P) (x : Name) :
    HasFreeOut env (.conApp k args) x ↔ HasFreeOut env P x := by
  rcases AbsEquivAlpha.iff.mp habs with ⟨π₂, hmap₂, _, hbody₂⟩
  constructor
  · intro h
    obtain ⟨π₁, hmap₁, hP₁⟩ := (conApp_iff k args x).mp h
    have heq_fn : ∀ y ∈ (env k).body.fn, (π₂⁻¹ * π₁) y = y := by
      intro y hy
      have hy' : y ∈ (env k).params := List.mem_toFinset.mp (henv.body_fn_subset k hy)
      have hEq : (env k).params.map π₁ = (env k).params.map π₂ := hmap₁.trans hmap₂.symm
      simp [List.map_inj_left.mp hEq y hy']
    have hα₁ : Proc.EquivAlpha ((env k).body.perm π₁) ((env k).body.perm π₂) := by
      simpa [Proc.perm_mul] using (Proc.EquivAlpha.perm_of_eqOn_fn heq_fn).perm π₂
    exact hP₁.equivAlpha henv (hα₁.trans hbody₂)
  · intro hP
    exact .con hmap₂ (hP.equivAlpha henv hbody₂.symm)

end HasFreeOut

/-! ### Non-Interaction for Processes and Static Contexts -/

/-- Two processes cannot interact if no name occurs free with opposite input/output polarities
in the two processes. -/
def CannotInteractProc {Name : Type u} {Const : Type v} (env : ConstEnv Name Const)
    (P Q : Proc Name Const) : Prop :=
  (∀ x, HasFreeIn env P x → ¬ HasFreeOut env Q x) ∧
  (∀ x, HasFreeOut env P x → ¬ HasFreeIn env Q x)

/-- Definitional expansion of `CannotInteractProc`. -/
lemma cannotInteractProc_def {Name : Type u} {Const : Type v}
    (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    CannotInteractProc env P Q =
      ((∀ x, HasFreeIn env P x → ¬ HasFreeOut env Q x) ∧
       (∀ x, HasFreeOut env P x → ¬ HasFreeIn env Q x)) := by rfl

/-- Unfolding lemma for `CannotInteractProc`. -/
theorem cannotInteractProc_iff {Name : Type u} {Const : Type v}
    (env : ConstEnv Name Const) (P Q : Proc Name Const) :
    CannotInteractProc env P Q ↔
      (∀ x, HasFreeIn env P x → ¬ HasFreeOut env Q x) ∧
      (∀ x, HasFreeOut env P x → ¬ HasFreeIn env Q x) :=
  Iff.rfl

/-- A static context cannot interact with a process if its companion process cannot interact
with the process. -/
def CannotInteractCtx {Name : Type u} {Const : Type v} (env : ConstEnv Name Const)
    (C : StaticCtx Name Const) (P : Proc Name Const) : Prop :=
  CannotInteractProc env C.proc P

/-- Definitional expansion of `CannotInteractCtx`. -/
lemma cannotInteractCtx_def {Name : Type u} {Const : Type v}
    (env : ConstEnv Name Const) (C : StaticCtx Name Const) (P : Proc Name Const) :
    CannotInteractCtx env C P = CannotInteractProc env C.proc P := by rfl

/-- Unfolding lemma for `CannotInteractCtx`. -/
theorem cannotInteractCtx_iff {Name : Type u} {Const : Type v}
    (env : ConstEnv Name Const) (C : StaticCtx Name Const) (P : Proc Name Const) :
    CannotInteractCtx env C P ↔ CannotInteractProc env C.proc P :=
  Iff.rfl

namespace CannotInteractProc

variable {Name : Type u} {Const : Type v} {env : ConstEnv Name Const}

/-- Symmetry of process non-interaction. -/
theorem symm {P Q : Proc Name Const} (h : CannotInteractProc env P Q) :
    CannotInteractProc env Q P := by
  rcases (cannotInteractProc_iff env P Q).mp h with ⟨h₁, h₂⟩
  exact (cannotInteractProc_iff env Q P).mpr
    ⟨fun x hIn hOut => h₂ x hOut hIn, fun x hOut hIn => h₁ x hIn hOut⟩

@[simp] theorem nil_left (P : Proc Name Const) : CannotInteractProc env .nil P :=
  (cannotInteractProc_iff env .nil P).mpr
    ⟨fun _ h => (HasFreeIn.nil_iff _ h).elim, fun _ h => (HasFreeOut.nil_iff _ h).elim⟩

@[simp] theorem nil_right (P : Proc Name Const) : CannotInteractProc env P .nil :=
  (nil_left P).symm

@[simp] theorem par_left_iff (P₁ P₂ Q : Proc Name Const) :
    CannotInteractProc env (.par P₁ P₂) Q ↔
      CannotInteractProc env P₁ Q ∧ CannotInteractProc env P₂ Q := by
  simp only [cannotInteractProc_iff]
  constructor
  · intro ⟨h₁, h₂⟩
    exact ⟨⟨fun x h => h₁ x (.parL h), fun x h => h₂ x (.parL h)⟩,
      ⟨fun x h => h₁ x (.parR h), fun x h => h₂ x (.parR h)⟩⟩
  · rintro ⟨⟨h₁₁, h₁₂⟩, ⟨h₂₁, h₂₂⟩⟩
    exact ⟨fun x h => (HasFreeIn.par_iff _ _ _).mp h |>.elim (h₁₁ x) (h₂₁ x),
      fun x h => (HasFreeOut.par_iff _ _ _).mp h |>.elim (h₁₂ x) (h₂₂ x)⟩

@[simp] theorem par_right_iff (P Q₁ Q₂ : Proc Name Const) :
    CannotInteractProc env P (.par Q₁ Q₂) ↔
      CannotInteractProc env P Q₁ ∧ CannotInteractProc env P Q₂ := by
  constructor
  · intro h; have h' := (par_left_iff Q₁ Q₂ P).mp h.symm; exact ⟨h'.1.symm, h'.2.symm⟩
  · rintro ⟨h₁, h₂⟩; exact ((par_left_iff Q₁ Q₂ P).mpr ⟨h₁.symm, h₂.symm⟩).symm

/-- Adding a restriction on the left preserves non-interaction. -/
theorem res_left (a : Name) {P Q : Proc Name Const} (h : CannotInteractProc env P Q) :
    CannotInteractProc env (.res a P) Q := by
  rcases (cannotInteractProc_iff env P Q).mp h with ⟨h₁, h₂⟩
  exact (cannotInteractProc_iff env (.res a P) Q).mpr
    ⟨fun x hIn => h₁ x ((HasFreeIn.res_iff a P x).mp hIn).2,
      fun x hOut => h₂ x ((HasFreeOut.res_iff a P x).mp hOut).2⟩

/-- Adding a restriction on the right preserves non-interaction. -/
theorem res_right (a : Name) {P Q : Proc Name Const} (h : CannotInteractProc env P Q) :
    CannotInteractProc env P (.res a Q) := (res_left a h.symm).symm

/-- Adding an iterated restriction on the left preserves non-interaction. -/
theorem resList_left (cs : List Name) {P Q : Proc Name Const} (h : CannotInteractProc env P Q) :
    CannotInteractProc env (Proc.resList cs P) Q := by
  rcases (cannotInteractProc_iff env P Q).mp h with ⟨h₁, h₂⟩
  exact (cannotInteractProc_iff env (Proc.resList cs P) Q).mpr
    ⟨fun x hIn => h₁ x ((HasFreeIn.resList_iff cs P x).mp hIn).2,
      fun x hOut => h₂ x ((HasFreeOut.resList_iff cs P x).mp hOut).2⟩

/-- Adding an iterated restriction on the right preserves non-interaction. -/
theorem resList_right (cs : List Name) {P Q : Proc Name Const} (h : CannotInteractProc env P Q) :
    CannotInteractProc env P (Proc.resList cs Q) := (resList_left cs h.symm).symm

/-- Under a closed constant environment, processes with disjoint free names cannot interact. -/
theorem of_disjoint_fn [DecidableEq Name] (henv : env.IsClosed) {P Q : Proc Name Const}
    (hd : Disjoint P.fn Q.fn) : CannotInteractProc env P Q :=
  (cannotInteractProc_iff env P Q).mpr
    ⟨fun _ hIn hOut => Finset.disjoint_left.mp hd (hIn.mem_fn henv) (hOut.mem_fn henv),
      fun _ hOut hIn => Finset.disjoint_left.mp hd (hOut.mem_fn henv) (hIn.mem_fn henv)⟩

/-- Equivariance of process non-interaction under name permutations. -/
theorem perm (σ : Equiv.Perm Name) {P Q : Proc Name Const} (h : CannotInteractProc env P Q) :
    CannotInteractProc env (P.perm σ) (Q.perm σ) := by
  rcases (cannotInteractProc_iff env P Q).mp h with ⟨h₁, h₂⟩
  refine (cannotInteractProc_iff env (P.perm σ) (Q.perm σ)).mpr
    ⟨fun x hIn hOut => ?_, fun x hOut hIn => ?_⟩
  · exact h₁ (σ⁻¹ x) (by simpa using hIn.perm σ⁻¹) (by simpa using hOut.perm σ⁻¹)
  · exact h₂ (σ⁻¹ x) (by simpa using hOut.perm σ⁻¹) (by simpa using hIn.perm σ⁻¹)

/-- Equivalence form of equivariance for process non-interaction. -/
@[simp] theorem perm_iff (σ : Equiv.Perm Name) (P Q : Proc Name Const) :
    CannotInteractProc env (P.perm σ) (Q.perm σ) ↔ CannotInteractProc env P Q :=
  ⟨fun h => by simpa using h.perm σ⁻¹, fun h => h.perm σ⟩

/-- Under a closed constant environment, non-interaction is invariant under α-equivalence. -/
theorem equivAlpha [DecidableEq Name] (henv : env.IsClosed)
    {P₁ P₂ Q₁ Q₂ : Proc Name Const}
    (h : CannotInteractProc env P₁ Q₁)
    (hP : Proc.EquivAlpha P₁ P₂) (hQ : Proc.EquivAlpha Q₁ Q₂) :
    CannotInteractProc env P₂ Q₂ := by
  rcases (cannotInteractProc_iff env P₁ Q₁).mp h with ⟨h₁, h₂⟩
  exact (cannotInteractProc_iff env P₂ Q₂).mpr
    ⟨fun x hIn hOut => h₁ x (hIn.equivAlpha henv hP.symm) (hOut.equivAlpha henv hQ.symm),
      fun x hOut hIn => h₂ x (hOut.equivAlpha henv hP.symm) (hIn.equivAlpha henv hQ.symm)⟩

/-- Equivalence form of α-invariance for process non-interaction. -/
theorem equivAlpha_iff [DecidableEq Name] (henv : env.IsClosed)
    {P₁ P₂ Q₁ Q₂ : Proc Name Const} (hP : Proc.EquivAlpha P₁ P₂) (hQ : Proc.EquivAlpha Q₁ Q₂) :
    CannotInteractProc env P₁ Q₁ ↔ CannotInteractProc env P₂ Q₂ :=
  ⟨fun h => h.equivAlpha henv hP hQ, fun h => h.equivAlpha henv hP.symm hQ.symm⟩

end CannotInteractProc

namespace CannotInteractCtx

variable {Name : Type u} {Const : Type v} {env : ConstEnv Name Const}

@[simp] theorem id (P : Proc Name Const) : CannotInteractCtx env StaticCtx.id P := by
  rw [cannotInteractCtx_iff, StaticCtx.id_proc]; exact CannotInteractProc.nil_left P

@[simp] theorem nil_right (C : StaticCtx Name Const) : CannotInteractCtx env C .nil := by
  rw [cannotInteractCtx_iff]; exact CannotInteractProc.nil_right C.proc

@[simp] theorem comp_iff (C₁ C₂ : StaticCtx Name Const) (P : Proc Name Const) :
    CannotInteractCtx env (C₁.comp C₂) P ↔
      CannotInteractCtx env C₁ P ∧ CannotInteractCtx env C₂ P := by simp [cannotInteractCtx_iff]

@[simp] theorem par_right_iff (C : StaticCtx Name Const) (P Q : Proc Name Const) :
    CannotInteractCtx env C (.par P Q) ↔
      CannotInteractCtx env C P ∧ CannotInteractCtx env C Q := by simp [cannotInteractCtx_iff]

/-- Adding a restriction to the plugged process preserves context non-interaction. -/
theorem res_right (a : Name) {C : StaticCtx Name Const} {P : Proc Name Const}
    (h : CannotInteractCtx env C P) : CannotInteractCtx env C (.res a P) := by
  rw [cannotInteractCtx_iff] at h ⊢; exact h.res_right a

/-- Adding an iterated restriction to the plugged process preserves context non-interaction. -/
theorem resList_right (cs : List Name) {C : StaticCtx Name Const} {P : Proc Name Const}
    (h : CannotInteractCtx env C P) : CannotInteractCtx env C (Proc.resList cs P) := by
  rw [cannotInteractCtx_iff] at h ⊢; exact h.resList_right cs

/-- Prepending outer restrictions to a static context preserves non-interaction. -/
theorem prependRes (cs : List Name) {C : StaticCtx Name Const} {P : Proc Name Const}
    (h : CannotInteractCtx env C P) : CannotInteractCtx env ⟨cs ++ C.resNames, C.proc⟩ P := by
  rw [cannotInteractCtx_iff] at h ⊢; exact h

/-- Under a closed constant environment, disjoint companion and process free names prevent
interaction. -/
theorem of_disjoint_fn [DecidableEq Name] (henv : env.IsClosed) {C : StaticCtx Name Const}
    {P : Proc Name Const} (hd : Disjoint C.proc.fn P.fn) : CannotInteractCtx env C P := by
  rw [cannotInteractCtx_iff]; exact CannotInteractProc.of_disjoint_fn henv hd

/-- If `C₁` cannot interact with either `C₂.proc` or `P`, it cannot interact with `C₂.plug P`. -/
theorem plug_right {C₁ C₂ : StaticCtx Name Const} {P : Proc Name Const}
    (hproc : CannotInteractCtx env C₁ C₂.proc) (hP : CannotInteractCtx env C₁ P) :
    CannotInteractCtx env C₁ (C₂.plug P) := by
  rw [StaticCtx.plug_def]
  exact resList_right C₂.resNames ((par_right_iff C₁ C₂.proc P).mpr ⟨hproc, hP⟩)

/-- Equivariance of context non-interaction under name permutations. -/
theorem perm (σ : Equiv.Perm Name) {C : StaticCtx Name Const} {P : Proc Name Const}
    (h : CannotInteractCtx env C P) : CannotInteractCtx env (C.perm σ) (P.perm σ) := by
  rw [cannotInteractCtx_iff, StaticCtx.perm_proc]; exact CannotInteractProc.perm σ h

/-- Equivalence form of equivariance for context non-interaction. -/
@[simp] theorem perm_iff (σ : Equiv.Perm Name) (C : StaticCtx Name Const) (P : Proc Name Const) :
    CannotInteractCtx env (C.perm σ) (P.perm σ) ↔ CannotInteractCtx env C P := by
  rw [cannotInteractCtx_iff, cannotInteractCtx_iff, StaticCtx.perm_proc]
  exact CannotInteractProc.perm_iff σ C.proc P

/-- Under a closed constant environment, context non-interaction is invariant under
α-equivalence of the plugged process. -/
theorem equivAlpha [DecidableEq Name] (henv : env.IsClosed)
    {C : StaticCtx Name Const} {P Q : Proc Name Const}
    (h : CannotInteractCtx env C P) (hα : Proc.EquivAlpha P Q) : CannotInteractCtx env C Q := by
  rw [cannotInteractCtx_iff] at h ⊢
  exact CannotInteractProc.equivAlpha henv h (Proc.EquivAlpha.refl C.proc) hα

/-- Under a closed constant environment, context non-interaction is invariant under
α-equivalence of both the companion process and the plugged process. -/
theorem equivAlpha_ctx [DecidableEq Name] (henv : env.IsClosed)
    {C₁ C₂ : StaticCtx Name Const} {P Q : Proc Name Const}
    (h : CannotInteractCtx env C₁ P) (hC : Proc.EquivAlpha C₁.proc C₂.proc)
    (hPQ : Proc.EquivAlpha P Q) : CannotInteractCtx env C₂ Q := by
  rw [cannotInteractCtx_iff] at h ⊢; exact CannotInteractProc.equivAlpha henv h hC hPQ

/-- Equivalence form of α-invariance for context non-interaction. -/
theorem equivAlpha_iff [DecidableEq Name] (henv : env.IsClosed)
    {C : StaticCtx Name Const} {P Q : Proc Name Const} (hα : Proc.EquivAlpha P Q) :
    CannotInteractCtx env C P ↔ CannotInteractCtx env C Q :=
  ⟨fun h => h.equivAlpha henv hα, fun h => h.equivAlpha henv hα.symm⟩

end CannotInteractCtx

end InternalPi

end
