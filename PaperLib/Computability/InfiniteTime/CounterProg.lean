module

public import PaperLib.Computability.InfiniteTime.CounterMachine
public import PaperLib.Computability.InfiniteTime.PartialFunction

/-!
# Structured Register Programs and Frame-Preserving Compilation to Tape-Counter Machines

This module develops structured finite-register programs (`RegProg K`), their deterministic
big-step operational semantics (`RegProg.Eval`), and their verified frame-preserving compilation
into Tape-Counter Machines (`TCMMachine`) and $3$-tape Infinite-Time Turing Machines (`ITTM3`).

## Main declarations

- `RegProg`, `RegProg.seqList`, `RegProg.regs`, `RegProg.lift`, `RegProg.nontrivial`:
  structured register program AST (`skip`, `inc`, `dec`, `seq`, `whileDec`), sequential list
  composition, touched-register support, and register-reindexing lift.
- `RegProg.Eval`, `RegProg.Eval.unique`, `RegProg.Eval.eq_of_notMem_regs`,
  `RegProg.Eval.lift_of_injective`, `RegProg.Eval.lift_injective`, `RegProg.eval_lift_iff`:
  big-step evaluation relation, determinism, frame preservation on untouched registers, and exact
  invariance under injective register reindexing.
- `RegProg.State`, `RegProg.entryTarget`, `RegProg.compileInstr`, `RegProg.EmbeddedIn`:
  control-state tree of active instruction nodes, entry-state resolver, instruction compiler, and
  machine-embedding predicate into an arbitrary `TCMMachine N f Q`.
- `TCMMachine.run_regProg`, `TCMMachine.run_regProg_of_not_eval`:
  verified finite-step execution of terminating programs with untouched-track and global-flag
  cellwise frame guarantees for $\limsup$ compatibility, and finite-horizon non-halting for
  divergent programs.
- `initRegs`, `RegProg.PartialQ`, `RegProg.toPartialTCMMachine`,
  `RegProg.toPartialTCMMachine_halts_iff`, `RegProg.toPartialTCMMachine_evalPartFun`,
  `RegProg.isITTMComputableUnary_of_eval`, `RegProg.isITTMSemiDecidableNat_of_eval`:
  standalone compilation of $K$-register programs into partial `TCMMachine`s with a limit-stage
  self-loop, yielding exact transfinite halting equivalence across all ordinals and automatic
  `IsITTMComputableUnary` and `IsITTMSemiDecidableNat` bridges.
-/

@[expose] public section

section RegProgAST

/-- Structured register program over `K` natural-number counters (`Fin K`), supporting no-op
(`skip`), increment (`inc`), decrement-with-zero-branch (`dec`), sequential composition (`seq`),
and decrement-while-positive loops (`whileDec`). -/
inductive RegProg (K : ℕ) : Type
  /-- No-op program leaving all registers unchanged. -/
  | skip : RegProg K
  /-- Increment register `r` by `1`. -/
  | inc (r : Fin K) : RegProg K
  /-- Test register `r`: if positive, decrement `r` by `1` and run `onPos`, else run `onZero`. -/
  | dec (r : Fin K) (onPos onZero : RegProg K) : RegProg K
  /-- Sequential composition running `p₁` followed by `p₂`. -/
  | seq (p₁ p₂ : RegProg K) : RegProg K
  /-- Loop testing register `r`: while `r > 0`, decrement `r` by `1` and execute `body`. -/
  | whileDec (r : Fin K) (body : RegProg K) : RegProg K
  deriving DecidableEq, Repr

namespace RegProg
section BasicAST
variable {K M L : ℕ}

/-- Canonical `Inhabited` instance on `RegProg K`, defaulting to `RegProg.skip`. -/
instance instInhabited : Inhabited (RegProg K) := ⟨.skip⟩

/-- For every `K : ℕ`, `RegProg K` is nontrivial since `skip` and `seq skip skip` are distinct. -/
theorem nontrivial (K : ℕ) : Nontrivial (RegProg K) := ⟨⟨.skip, .seq .skip .skip, nofun⟩⟩

/-- Right-associated sequential composition of a list of register programs. -/
def seqList : List (RegProg K) → RegProg K
  | [] => .skip
  | p :: ps => .seq p (seqList ps)

lemma seqList_def (ps : List (RegProg K)) :
    seqList ps = match ps with | [] => .skip | p :: rest => .seq p (seqList rest) := by
  cases ps <;> rfl

@[simp, grind =] lemma seqList_nil : seqList ([] : List (RegProg K)) = .skip := rfl

@[simp, grind =] lemma seqList_cons (p : RegProg K) (ps : List (RegProg K)) :
    seqList (p :: ps) = .seq p (seqList ps) := rfl

/-- Finite set of register indices syntactically referenced by a register program `p`. -/
def regs : RegProg K → Finset (Fin K)
  | .skip => ∅
  | .inc r => {r}
  | .dec r onPos onZero => insert r (onPos.regs ∪ onZero.regs)
  | .seq p₁ p₂ => p₁.regs ∪ p₂.regs
  | .whileDec r body => insert r body.regs

lemma regs_def (p : RegProg K) :
    p.regs = match p with
      | .skip => ∅ | .inc r => {r} | .dec r onPos onZero => insert r (onPos.regs ∪ onZero.regs)
      | .seq p₁ p₂ => p₁.regs ∪ p₂.regs | .whileDec r body => insert r body.regs := by
  cases p <;> rfl

@[simp, grind =] lemma regs_skip : (.skip : RegProg K).regs = ∅ := rfl

@[simp, grind =] lemma regs_inc (r : Fin K) : (RegProg.inc r).regs = {r} := rfl

@[simp, grind =] lemma regs_dec (r : Fin K) (onPos onZero : RegProg K) :
    (RegProg.dec r onPos onZero).regs = insert r (onPos.regs ∪ onZero.regs) := rfl

@[simp, grind =] lemma regs_seq (p₁ p₂ : RegProg K) :
    (RegProg.seq p₁ p₂).regs = p₁.regs ∪ p₂.regs := rfl

@[simp, grind =] lemma regs_whileDec (r : Fin K) (body : RegProg K) :
    (RegProg.whileDec r body).regs = insert r body.regs := rfl

/-- Syntactic register reindexing of `RegProg K` into `RegProg M` along `φ : Fin K → Fin M`. -/
def lift (φ : Fin K → Fin M) : RegProg K → RegProg M
  | .skip => .skip
  | .inc r => .inc (φ r)
  | .dec r onPos onZero => .dec (φ r) (onPos.lift φ) (onZero.lift φ)
  | .seq p₁ p₂ => .seq (p₁.lift φ) (p₂.lift φ)
  | .whileDec r body => .whileDec (φ r) (body.lift φ)

lemma lift_def (φ : Fin K → Fin M) (p : RegProg K) :
    p.lift φ = match p with
      | .skip => .skip | .inc r => .inc (φ r)
      | .dec r onPos onZero => .dec (φ r) (onPos.lift φ) (onZero.lift φ)
      | .seq p₁ p₂ => .seq (p₁.lift φ) (p₂.lift φ)
      | .whileDec r body => .whileDec (φ r) (body.lift φ) := by cases p <;> rfl

@[simp, grind =] lemma lift_skip (φ : Fin K → Fin M) : (.skip : RegProg K).lift φ = .skip := rfl

@[simp, grind =] lemma lift_inc (φ : Fin K → Fin M) (r : Fin K) :
    (RegProg.inc r).lift φ = .inc (φ r) := rfl

@[simp, grind =] lemma lift_dec (φ : Fin K → Fin M) (r : Fin K) (onPos onZero : RegProg K) :
    (RegProg.dec r onPos onZero).lift φ = .dec (φ r) (onPos.lift φ) (onZero.lift φ) := rfl

@[simp, grind =] lemma lift_seq (φ : Fin K → Fin M) (p₁ p₂ : RegProg K) :
    (RegProg.seq p₁ p₂).lift φ = .seq (p₁.lift φ) (p₂.lift φ) := rfl

@[simp, grind =] lemma lift_whileDec (φ : Fin K → Fin M) (r : Fin K) (body : RegProg K) :
    (RegProg.whileDec r body).lift φ = .whileDec (φ r) (body.lift φ) := rfl

/-- Lifting along the identity map leaves every register program unchanged. -/
@[simp, grind =] theorem lift_id (p : RegProg K) : p.lift id = p := by induction p <;> simp_all

/-- Functoriality of `RegProg.lift` under composition of register maps. -/
theorem lift_comp (ψ : Fin M → Fin L) (φ : Fin K → Fin M) (p : RegProg K) :
    (p.lift φ).lift ψ = p.lift (ψ ∘ φ) := by induction p <;> simp_all

/-- `RegProg.lift` commutes with `RegProg.seqList` via `List.map`. -/
@[simp, grind =] theorem lift_seqList (φ : Fin K → Fin M) (ps : List (RegProg K)) :
    (seqList ps).lift φ = seqList (ps.map (lift φ)) := by
  induction ps with | nil => rfl | cons p ps ih => simp [ih]

/-- Registers referenced by `p.lift φ` are the image of `p.regs` under `φ`. -/
@[simp] theorem regs_lift (φ : Fin K → Fin M) (p : RegProg K) :
    (p.lift φ).regs = p.regs.image φ := by
  induction p with
  | skip | inc _ => simp
  | dec _ _ _ ih₁ ih₂ | seq _ _ ih₁ ih₂ => simp [ih₁, ih₂, Finset.image_union]
  | whileDec _ _ ih => simp [ih]

end BasicAST

section BigStepSemantics

/-- Deterministic big-step operational evaluation `p.Eval regs regs'` of a register program
`p : RegProg K` from initial counter valuation `regs` to terminal valuation `regs'`. -/
inductive Eval {K : ℕ} : RegProg K → (Fin K → ℕ) → (Fin K → ℕ) → Prop
  /-- `skip` terminates immediately without modifying registers. -/
  | skip (regs : Fin K → ℕ) : Eval .skip regs regs
  /-- `inc r` increments counter `r` by `1`. -/
  | inc (r : Fin K) (regs : Fin K → ℕ) : Eval (.inc r) regs (Function.update regs r (regs r + 1))
  /-- `dec r onPos onZero` when `regs r = v + 1`: decrements `r` to `v` and evaluates `onPos`. -/
  | decPos {r : Fin K} {onPos : RegProg K} (onZero : RegProg K) {regs regs' : Fin K → ℕ} {v : ℕ}
      (hr : regs r = v + 1) (hPos : Eval onPos (Function.update regs r v) regs') :
      Eval (.dec r onPos onZero) regs regs'
  /-- `dec r onPos onZero` when `regs r = 0`: leaves `r` at `0` and evaluates `onZero`. -/
  | decZero {r : Fin K} (onPos : RegProg K) {onZero : RegProg K} {regs regs' : Fin K → ℕ}
      (hr : regs r = 0) (hZero : Eval onZero regs regs') : Eval (.dec r onPos onZero) regs regs'
  /-- `seq p₁ p₂` threads the intermediate valuation from `p₁` into `p₂`. -/
  | seq {p₁ p₂ : RegProg K} {regs₁ regs₂ regs₃ : Fin K → ℕ}
      (h₁ : Eval p₁ regs₁ regs₂) (h₂ : Eval p₂ regs₂ regs₃) : Eval (.seq p₁ p₂) regs₁ regs₃
  /-- `whileDec r body` exits immediately when `regs r = 0`. -/
  | whileZero {r : Fin K} (body : RegProg K) {regs : Fin K → ℕ} (hr : regs r = 0) :
      Eval (.whileDec r body) regs regs
  /-- `whileDec r body` when `regs r = v + 1`: decrements `r`, runs `body`, and repeats. -/
  | whilePos {r : Fin K} {body : RegProg K} {regs₁ regs₂ regs₃ : Fin K → ℕ} {v : ℕ}
      (hr : regs₁ r = v + 1) (hBody : Eval body (Function.update regs₁ r v) regs₂)
      (hLoop : Eval (.whileDec r body) regs₂ regs₃) : Eval (.whileDec r body) regs₁ regs₃

variable {K M : ℕ}

@[simp, grind =] theorem eval_skip_iff {regs regs' : Fin K → ℕ} :
    (RegProg.skip : RegProg K).Eval regs regs' ↔ regs' = regs :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ Eval.skip regs⟩

@[simp, grind =] theorem eval_inc_iff {r : Fin K} {regs regs' : Fin K → ℕ} :
    (RegProg.inc r).Eval regs regs' ↔ regs' = Function.update regs r (regs r + 1) :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ Eval.inc r regs⟩

@[simp, grind =] theorem eval_dec_iff {r : Fin K} {onPos onZero : RegProg K}
    {regs regs' : Fin K → ℕ} :
    (RegProg.dec r onPos onZero).Eval regs regs' ↔
      (regs r = 0 ∧ onZero.Eval regs regs') ∨
        ∃ v : ℕ, regs r = v + 1 ∧ onPos.Eval (Function.update regs r v) regs' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | decZero _ hr hZ => exact Or.inl ⟨hr, hZ⟩
    | decPos _ hr hP => exact Or.inr ⟨_, hr, hP⟩
  · rintro (⟨hr, hZ⟩ | ⟨_, hr, hP⟩)
    · exact Eval.decZero onPos hr hZ
    · exact Eval.decPos onZero hr hP

@[simp, grind =] theorem eval_seq_iff {p₁ p₂ : RegProg K} {regs regs' : Fin K → ℕ} :
    (RegProg.seq p₁ p₂).Eval regs regs' ↔
      ∃ mid : Fin K → ℕ, p₁.Eval regs mid ∧ p₂.Eval mid regs' :=
  ⟨fun h ↦ by cases h with | seq h₁ h₂ => exact ⟨_, h₁, h₂⟩,
    fun ⟨_, h₁, h₂⟩ ↦ Eval.seq h₁ h₂⟩

theorem eval_whileDec_iff {r : Fin K} {body : RegProg K}
    {regs regs' : Fin K → ℕ} :
    (RegProg.whileDec r body).Eval regs regs' ↔
      (regs r = 0 ∧ regs' = regs) ∨ ∃ (v : ℕ) (mid : Fin K → ℕ), regs r = v + 1 ∧
        body.Eval (Function.update regs r v) mid ∧ (RegProg.whileDec r body).Eval mid regs' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | whileZero _ hr => exact Or.inl ⟨hr, rfl⟩
    | whilePos hr hB hL => exact Or.inr ⟨_, _, hr, hB, hL⟩
  · rintro (⟨hr, rfl⟩ | ⟨_, _, hr, hB, hL⟩)
    · exact Eval.whileZero body hr
    · exact Eval.whilePos hr hB hL

/-- Determinism of `RegProg.Eval`: any register program produces at most one final valuation from
a given initial valuation. -/
theorem Eval.unique {p : RegProg K} {regs regs₁ regs₂ : Fin K → ℕ}
    (h₁ : p.Eval regs regs₁) (h₂ : p.Eval regs regs₂) : regs₁ = regs₂ := by
  induction h₁ generalizing regs₂ with
  | skip => exact (eval_skip_iff.mp h₂).symm
  | inc => exact (eval_inc_iff.mp h₂).symm
  | decPos _ hr _ ih =>
    rcases eval_dec_iff.mp h₂ with ⟨_, _⟩ | ⟨v', hr', hP'⟩
    · omega
    · obtain rfl : _ = v' := Nat.succ.inj (hr.symm.trans hr'); exact ih hP'
  | decZero _ hr _ ih =>
    rcases eval_dec_iff.mp h₂ with ⟨_, hZ'⟩ | ⟨_, _, _⟩
    · exact ih hZ'
    · omega
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨_, hm₁, hm₂⟩ := eval_seq_iff.mp h₂; obtain rfl := ih₁ hm₁; exact ih₂ hm₂
  | whileZero _ hr =>
    rcases eval_whileDec_iff.mp h₂ with ⟨_, rfl⟩ | ⟨_, _, _, _, _⟩
    · rfl
    · omega
  | whilePos hr _ _ ihB ihL =>
    rcases eval_whileDec_iff.mp h₂ with ⟨_, _⟩ | ⟨v', _, hr', hB', hL'⟩
    · omega
    · obtain rfl : _ = v' := Nat.succ.inj (hr.symm.trans hr')
      obtain rfl := ihB hB'; exact ihL hL'

/-- Frame property of `RegProg.Eval`: any register outside `p.regs` retains its initial value. -/
theorem Eval.eq_of_notMem_regs {p : RegProg K} {regs regs' : Fin K → ℕ}
    (h : p.Eval regs regs') {t : Fin K} (ht : t ∉ p.regs) : regs' t = regs t := by
  induction h with
  | skip | whileZero => rfl
  | inc r _ => exact Function.update_of_ne (fun heq ↦ ht (by simp [heq])) _ _
  | decPos _ _ _ ih =>
    simp only [regs_dec, Finset.mem_insert, Finset.mem_union, not_or] at ht
    rw [ih ht.2.1, Function.update_of_ne ht.1]
  | decZero _ _ _ ih =>
    simp only [regs_dec, Finset.mem_insert, Finset.mem_union, not_or] at ht; exact ih ht.2.2
  | seq _ _ ih₁ ih₂ =>
    simp only [regs_seq, Finset.mem_union, not_or] at ht; rw [ih₂ ht.2, ih₁ ht.1]
  | whilePos _ _ _ ihB ihL =>
    simp only [regs_whileDec, Finset.mem_insert, not_or] at ht
    rw [ihL (by simp [ht.1, ht.2]), ihB ht.2, Function.update_of_ne ht.1]

private lemma comp_update_of_injective {φ : Fin K → Fin M} (hφ : Function.Injective φ)
    (mRegs : Fin M → ℕ) (r : Fin K) (v : ℕ) :
    Function.update mRegs (φ r) v ∘ φ = Function.update (mRegs ∘ φ) r v := by
  ext s; rcases eq_or_ne s r with rfl | hne <;> simp [*, hφ.ne]

private lemma update_apply_of_injective {φ : Fin K → Fin M} (hφ : Function.Injective φ)
    {mRegs : Fin M → ℕ} {regs : Fin K → ℕ} (hm : ∀ s, mRegs (φ s) = regs s)
    (r : Fin K) (v : ℕ) (s : Fin K) :
    Function.update mRegs (φ r) v (φ s) = Function.update regs r v s := by
  rcases eq_or_ne s r with rfl | hne <;> simp [*, hφ.ne, hm s]

/-- Forward simulation of `RegProg.Eval` along an injective register map `φ : Fin K → Fin M`,
updating mapped registers according to `regs'` and preserving all unmapped registers. -/
theorem Eval.lift_of_injective {φ : Fin K → Fin M} (hφ : Function.Injective φ)
    {p : RegProg K} {regs regs' : Fin K → ℕ} (h : p.Eval regs regs')
    (mRegs : Fin M → ℕ) (hm : ∀ r, mRegs (φ r) = regs r) :
    ∃ mRegs' : Fin M → ℕ, (p.lift φ).Eval mRegs mRegs' ∧
      (∀ r, mRegs' (φ r) = regs' r) ∧ ∀ t ∉ Set.range φ, mRegs' t = mRegs t := by
  induction h generalizing mRegs with
  | skip => exact ⟨mRegs, Eval.skip mRegs, hm, fun _ _ ↦ rfl⟩
  | inc r regs =>
    refine ⟨Function.update mRegs (φ r) (mRegs (φ r) + 1), Eval.inc (φ r) mRegs,
      fun s ↦ ?_, fun t ht ↦ Function.update_of_ne (fun heq ↦ ht ⟨r, heq.symm⟩) _ _⟩
    rw [hm r]; exact update_apply_of_injective hφ hm r (regs r + 1) s
  | @decPos r _ onZero _ _ v hr _ ih =>
    obtain ⟨mRegs', hev, hm', hout⟩ :=
      ih (Function.update mRegs (φ r) v) (update_apply_of_injective hφ hm r v)
    refine ⟨mRegs', Eval.decPos (onZero.lift φ) (by rw [hm]; exact hr) hev, hm', fun t ht ↦ ?_⟩
    rw [hout t ht, Function.update_of_ne (fun heq ↦ ht ⟨r, heq.symm⟩)]
  | decZero onPos hr _ ih =>
    obtain ⟨mRegs', hev, hm', hout⟩ := ih mRegs hm
    exact ⟨mRegs', Eval.decZero (onPos.lift φ) (by rw [hm]; exact hr) hev, hm', hout⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨midM, hev₁, hmid, hout₁⟩ := ih₁ mRegs hm
    obtain ⟨mRegs', hev₂, hm', hout₂⟩ := ih₂ midM hmid
    exact ⟨mRegs', Eval.seq hev₁ hev₂, hm', fun t ht ↦ (hout₂ t ht).trans (hout₁ t ht)⟩
  | whileZero body hr =>
    exact ⟨mRegs, Eval.whileZero (body.lift φ) (by rw [hm]; exact hr), hm, fun _ _ ↦ rfl⟩
  | @whilePos r _ _ _ _ v hr _ _ ihB ihL =>
    obtain ⟨midM, hevB, hmid, houtB⟩ :=
      ihB (Function.update mRegs (φ r) v) (update_apply_of_injective hφ hm r v)
    obtain ⟨mRegs', hevL, hm', houtL⟩ := ihL midM hmid
    refine ⟨mRegs', Eval.whilePos (by rw [hm]; exact hr) hevB hevL, hm', fun t ht ↦ ?_⟩
    rw [houtL t ht, houtB t ht, Function.update_of_ne (fun heq ↦ ht ⟨r, heq.symm⟩)]

/-- Alias for `Eval.lift_of_injective`. -/
theorem Eval.lift_injective {φ : Fin K → Fin M} (hφ : Function.Injective φ)
    {p : RegProg K} {regs regs' : Fin K → ℕ} (h : p.Eval regs regs')
    (mRegs : Fin M → ℕ) (hm : ∀ r, mRegs (φ r) = regs r) :
    ∃ mRegs' : Fin M → ℕ, (p.lift φ).Eval mRegs mRegs' ∧
      (∀ r, mRegs' (φ r) = regs' r) ∧ ∀ t ∉ Set.range φ, mRegs' t = mRegs t :=
  h.lift_of_injective hφ mRegs hm

/-- Backward reflection of `RegProg.Eval` along an injective register map `φ : Fin K → Fin M`. -/
theorem Eval.of_lift_injective {φ : Fin K → Fin M} (hφ : Function.Injective φ)
    {p : RegProg K} {mRegs mRegs' : Fin M → ℕ} (h : (p.lift φ).Eval mRegs mRegs') :
    p.Eval (mRegs ∘ φ) (mRegs' ∘ φ) := by
  generalize hq : p.lift φ = q at h
  induction h generalizing p with
  | skip _ => cases p with | skip => exact Eval.skip _ | _ => nomatch hq
  | inc _ mRegs =>
    cases p with
    | inc r =>
      simp only [lift_inc, inc.injEq] at hq; subst hq
      rw [comp_update_of_injective hφ]; exact Eval.inc r (mRegs ∘ φ)
    | _ => nomatch hq
  | decPos _ hr _ ih =>
    cases p with
    | dec _ _ onZero =>
      simp only [lift_dec, dec.injEq] at hq; obtain ⟨rfl, rfl, rfl⟩ := hq
      have hP := ih rfl; rw [comp_update_of_injective hφ] at hP; exact Eval.decPos onZero hr hP
    | _ => nomatch hq
  | decZero _ hr _ ih =>
    cases p with
    | dec _ onPos _ =>
      simp only [lift_dec, dec.injEq] at hq; obtain ⟨rfl, rfl, rfl⟩ := hq
      exact Eval.decZero onPos hr (ih rfl)
    | _ => nomatch hq
  | seq _ _ ih₁ ih₂ =>
    cases p with
    | seq _ _ =>
      simp only [lift_seq, seq.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
      exact Eval.seq (ih₁ rfl) (ih₂ rfl)
    | _ => nomatch hq
  | whileZero _ hr =>
    cases p with
    | whileDec _ body =>
      simp only [lift_whileDec, whileDec.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
      exact Eval.whileZero body hr
    | _ => nomatch hq
  | whilePos hr _ _ ihB ihL =>
    cases p with
    | whileDec r body =>
      simp only [lift_whileDec, whileDec.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
      have hB := ihB rfl; rw [comp_update_of_injective hφ] at hB
      exact Eval.whilePos hr hB (ihL (lift_whileDec φ r body))
    | _ => nomatch hq

/-- Exact evaluation equivalence for `p.lift φ` under an injective register map `φ`. -/
theorem eval_lift_iff {φ : Fin K → Fin M} (hφ : Function.Injective φ)
    {p : RegProg K} {mRegs mRegs' : Fin M → ℕ} :
    (p.lift φ).Eval mRegs mRegs' ↔
      p.Eval (mRegs ∘ φ) (mRegs' ∘ φ) ∧ ∀ t ∉ Set.range φ, mRegs' t = mRegs t := by
  refine ⟨fun h ↦ ⟨h.of_lift_injective hφ, fun t ht ↦ h.eq_of_notMem_regs ?_⟩, ?_⟩
  · rw [regs_lift]; simp only [Finset.mem_image, not_exists, not_and]
    exact fun r _ heq ↦ ht ⟨r, heq⟩
  · rintro ⟨hp, hout⟩
    obtain ⟨mRegs₂, hev₂, hm₂, hout₂⟩ := hp.lift_of_injective hφ mRegs (fun _ ↦ rfl)
    suffices mRegs₂ = mRegs' by rwa [← this]
    ext t; by_cases ht : t ∈ Set.range φ
    · obtain ⟨r, rfl⟩ := ht; exact hm₂ r
    · exact (hout₂ t ht).trans (hout t ht).symm

/-- Positive witness for `RegProg.Eval` on `RegProg 1`: incrementing register `0` evaluates
`0 ↦ 0` to `0 ↦ 1`. -/
theorem exists_eval :
    ∃ (p : RegProg 1) (regs regs' : Fin 1 → ℕ), regs ≠ regs' ∧ p.Eval regs regs' := by
  refine ⟨.inc 0, fun _ ↦ 0, Function.update (fun _ ↦ 0) 0 1, fun h ↦ ?_, Eval.inc 0 _⟩
  have h0 := congrFun h 0; simp at h0

/-- Infinite-loop witness: `whileDec r (.inc r)` never terminates from any valuation where
`regs r > 0`, because decrementing `r` and immediately incrementing `r` preserves `regs r`. -/
theorem not_eval_whileDec_inc {K : ℕ} (r : Fin K) {regs regs' : Fin K → ℕ} (hr : 0 < regs r) :
    ¬ (RegProg.whileDec r (.inc r)).Eval regs regs' := by
  intro h; generalize hp : RegProg.whileDec r (.inc r) = p at h
  induction h with
  | whileZero _ _ => simp only [whileDec.injEq] at hp; obtain ⟨rfl, _⟩ := hp; omega
  | whilePos _ hB _ _ ihL =>
    simp only [whileDec.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
    rw [eval_inc_iff] at hB; subst hB; exact ihL (by simp) rfl
  | _ => nomatch hp

/-- Negative separation witness for `RegProg.Eval` on `RegProg 1`: there exist a program and
initial valuation admitting no terminating evaluation. -/
theorem exists_not_eval :
    ∃ (p : RegProg 1) (regs : Fin 1 → ℕ), ¬ ∃ regs' : Fin 1 → ℕ, p.Eval regs regs' :=
  ⟨.whileDec 0 (.inc 0), fun _ ↦ 1, fun ⟨_, h⟩ ↦ not_eval_whileDec_inc 0 Nat.one_pos h⟩

end BigStepSemantics

section TCMCCompilation

/-- Tree of active control-state positions inside a structured register program `p : RegProg K`. -/
def State {K : ℕ} : RegProg K → Type
  | .skip => Empty
  | .inc _ => Unit
  | .dec _ onPos onZero => Unit ⊕ onPos.State ⊕ onZero.State
  | .seq p₁ p₂ => p₁.State ⊕ p₂.State
  | .whileDec _ body => Unit ⊕ body.State

lemma state_def {K : ℕ} (p : RegProg K) :
    p.State = match p with
      | .skip => Empty | .inc _ => Unit
      | .dec _ onPos onZero => Unit ⊕ onPos.State ⊕ onZero.State
      | .seq p₁ p₂ => p₁.State ⊕ p₂.State | .whileDec _ body => Unit ⊕ body.State := by
  cases p <;> rfl

/-- Structural decidable equality on `p.State`. -/
instance State.instDecidableEq {K : ℕ} : (p : RegProg K) → DecidableEq p.State
  | .skip => instDecidableEqEmpty
  | .inc _ => instDecidableEqPUnit
  | .dec _ p₁ p₂ =>
      have := instDecidableEq p₁; have := instDecidableEq p₂
      inferInstanceAs (DecidableEq (Unit ⊕ p₁.State ⊕ p₂.State))
  | .seq p₁ p₂ =>
      have := instDecidableEq p₁; have := instDecidableEq p₂
      inferInstanceAs (DecidableEq (p₁.State ⊕ p₂.State))
  | .whileDec _ body =>
      have := instDecidableEq body; inferInstanceAs (DecidableEq (Unit ⊕ body.State))

/-- Finite enumeration of `p.State` for every register program `p : RegProg K`. -/
instance State.instFintype {K : ℕ} : (p : RegProg K) → Fintype p.State
  | .skip => inferInstanceAs (Fintype Empty)
  | .inc _ => inferInstanceAs (Fintype Unit)
  | .dec _ p₁ p₂ =>
      have := instFintype p₁; have := instFintype p₂
      inferInstanceAs (Fintype (Unit ⊕ p₁.State ⊕ p₂.State))
  | .seq p₁ p₂ =>
      have := instFintype p₁; have := instFintype p₂
      inferInstanceAs (Fintype (p₁.State ⊕ p₂.State))
  | .whileDec _ body => have := instFintype body; inferInstanceAs (Fintype (Unit ⊕ body.State))

/-- Resolves the entry control state in `Q` for executing `p : RegProg K` with continuation state
`exitQ : Q` under state-embedding `ι : p.State → Q`. -/
def entryTarget {K : ℕ} {Q : Type} (exitQ : Q) : (p : RegProg K) → (p.State → Q) → Q
  | .skip, _ => exitQ
  | .inc _, ι => ι ()
  | .dec _ _ _, ι => ι (.inl ())
  | .seq p₁ p₂, ι => entryTarget (entryTarget exitQ p₂ (ι ∘ Sum.inr)) p₁ (ι ∘ Sum.inl)
  | .whileDec _ _, ι => ι (.inl ())

lemma entryTarget_def {K : ℕ} {Q : Type} (exitQ : Q) (p : RegProg K) (ι : p.State → Q) :
    entryTarget exitQ p ι = match p, ι with
      | .skip, _ => exitQ | .inc _, ι => ι () | .dec _ _ _, ι => ι (.inl ())
      | .seq p₁ p₂, ι =>
          entryTarget (entryTarget exitQ p₂ (ι ∘ Sum.inr)) p₁ (ι ∘ Sum.inl)
      | .whileDec _ _, ι => ι (.inl ()) := by cases p <;> rfl

@[simp, grind =] lemma entryTarget_skip {K : ℕ} {Q : Type} (exitQ : Q)
    (ι : (RegProg.skip : RegProg K).State → Q) : entryTarget exitQ .skip ι = exitQ := rfl

@[simp, grind =] lemma entryTarget_inc {K : ℕ} {Q : Type} (exitQ : Q) (r : Fin K)
    (ι : (RegProg.inc r).State → Q) : entryTarget exitQ (.inc r) ι = ι () := rfl

@[simp, grind =] lemma entryTarget_dec {K : ℕ} {Q : Type} (exitQ : Q) (r : Fin K)
    (onPos onZero : RegProg K) (ι : (RegProg.dec r onPos onZero).State → Q) :
    entryTarget exitQ (.dec r onPos onZero) ι = ι (.inl ()) := rfl

@[simp, grind =] lemma entryTarget_seq {K : ℕ} {Q : Type} (exitQ : Q) (p₁ p₂ : RegProg K)
    (ι : (RegProg.seq p₁ p₂).State → Q) :
    entryTarget exitQ (.seq p₁ p₂) ι =
      entryTarget (entryTarget exitQ p₂ (ι ∘ Sum.inr)) p₁ (ι ∘ Sum.inl) := rfl

@[simp, grind =] lemma entryTarget_whileDec {K : ℕ} {Q : Type} (exitQ : Q) (r : Fin K)
    (body : RegProg K) (ι : (RegProg.whileDec r body).State → Q) :
    entryTarget exitQ (.whileDec r body) ι = ι (.inl ()) := rfl

/-- Compiles each active node `s : p.State` into a `TCMInstr N f Q` over register-to-track map
`φ : Fin K → Fin N`, exit continuation `exitQ : Q`, and state embedding `ι : p.State → Q`. -/
def compileInstr {K N f : ℕ} {Q : Type} (φ : Fin K → Fin N) (exitQ : Q) :
    (p : RegProg K) → (ι : p.State → Q) → p.State → TCMInstr N f Q
  | .skip, _, s => Empty.elim s
  | .inc r, _, () => .inc (φ r) exitQ
  | .dec r onPos onZero, ι, .inl () =>
      .dec (φ r) (entryTarget exitQ onPos (fun s ↦ ι (.inr (.inl s))))
        (entryTarget exitQ onZero (fun s ↦ ι (.inr (.inr s))))
  | .dec _ onPos _, ι, .inr (.inl s) => compileInstr φ exitQ onPos (fun x ↦ ι (.inr (.inl x))) s
  | .dec _ _ onZero, ι, .inr (.inr s) => compileInstr φ exitQ onZero (fun x ↦ ι (.inr (.inr x))) s
  | .seq p₁ p₂, ι, .inl s => compileInstr φ (entryTarget exitQ p₂ (ι ∘ Sum.inr)) p₁ (ι ∘ Sum.inl) s
  | .seq _ p₂, ι, .inr s => compileInstr φ exitQ p₂ (ι ∘ Sum.inr) s
  | .whileDec r body, ι, .inl () => .dec (φ r) (entryTarget (ι (.inl ())) body (ι ∘ Sum.inr)) exitQ
  | .whileDec _ body, ι, .inr s => compileInstr φ (ι (.inl ())) body (ι ∘ Sum.inr) s

lemma compileInstr_def {K N f : ℕ} {Q : Type} (φ : Fin K → Fin N) (exitQ : Q)
    (p : RegProg K) (ι : p.State → Q) (s : p.State) :
    compileInstr (f := f) φ exitQ p ι s = match p, ι, s with
      | .skip, _, s => Empty.elim s | .inc r, _, () => .inc (φ r) exitQ
      | .dec r onPos onZero, ι, .inl () =>
          .dec (φ r) (entryTarget exitQ onPos (fun x ↦ ι (.inr (.inl x))))
            (entryTarget exitQ onZero (fun x ↦ ι (.inr (.inr x))))
      | .dec _ onPos _, ι, .inr (.inl s) =>
          compileInstr φ exitQ onPos (fun x ↦ ι (.inr (.inl x))) s
      | .dec _ _ onZero, ι, .inr (.inr s) =>
          compileInstr φ exitQ onZero (fun x ↦ ι (.inr (.inr x))) s
      | .seq p₁ p₂, ι, .inl s =>
          compileInstr φ (entryTarget exitQ p₂ (ι ∘ Sum.inr)) p₁ (ι ∘ Sum.inl) s
      | .seq _ p₂, ι, .inr s => compileInstr φ exitQ p₂ (ι ∘ Sum.inr) s
      | .whileDec r body, ι, .inl () =>
          .dec (φ r) (entryTarget (ι (.inl ())) body (ι ∘ Sum.inr)) exitQ
      | .whileDec _ body, ι, .inr s => compileInstr φ (ι (.inl ())) body (ι ∘ Sum.inr) s := by
  cases p with
  | skip => exact Empty.elim s | inc => cases s; rfl
  | dec => rcases s with ⟨⟩ | s | s <;> rfl | seq => rcases s with s | s <;> rfl
  | whileDec => rcases s with ⟨⟩ | s <;> rfl

/-- Predicate asserting that `p : RegProg K` is embedded in `M : TCMMachine N f Q` via track map
`φ : Fin K → Fin N`, exit state `exitQ : Q`, and control-state map `ι : p.State → Q`. -/
def EmbeddedIn {K N f : ℕ} {Q : Type} (p : RegProg K) (M : TCMMachine N f Q)
    (φ : Fin K → Fin N) (exitQ : Q) (ι : p.State → Q) : Prop :=
  ∀ s : p.State, M.prog (ι s) = compileInstr φ exitQ p ι s

lemma embeddedIn_def {K N f : ℕ} {Q : Type} (p : RegProg K) (M : TCMMachine N f Q)
    (φ : Fin K → Fin N) (exitQ : Q) (ι : p.State → Q) :
    p.EmbeddedIn M φ exitQ ι =
      (∀ s : p.State, M.prog (ι s) = compileInstr φ exitQ p ι s) := rfl

@[simp, grind =] lemma embeddedIn_iff {K N f : ℕ} {Q : Type} (p : RegProg K)
    (M : TCMMachine N f Q) (φ : Fin K → Fin N) (exitQ : Q) (ι : p.State → Q) :
    p.EmbeddedIn M φ exitQ ι ↔ ∀ s : p.State, M.prog (ι s) = compileInstr φ exitQ p ι s :=
  Iff.rfl

/-- Positive witness for `RegProg.EmbeddedIn` on `TCMMachine 1 1 (Option Unit)`. -/
theorem exists_embeddedIn :
    ∃ (p : RegProg 1) (M : TCMMachine 1 1 (Option Unit))
      (φ : Fin 1 → Fin 1) (exitQ : Option Unit) (ι : p.State → Option Unit),
      p.EmbeddedIn M φ exitQ ι :=
  ⟨.inc 0, ⟨some (), fun _ ↦ .inc 0 none, fun _ ↦ none⟩, id, none, some, fun () ↦ rfl⟩

/-- Negative witness for `RegProg.EmbeddedIn` on `TCMMachine 1 1 (Option Unit)`. -/
theorem exists_not_embeddedIn :
    ∃ (p : RegProg 1) (M : TCMMachine 1 1 (Option Unit))
      (φ : Fin 1 → Fin 1) (exitQ : Option Unit) (ι : p.State → Option Unit),
      ¬ p.EmbeddedIn M φ exitQ ι :=
  ⟨.inc 0, ⟨some (), fun _ ↦ .halt 0, fun _ ↦ none⟩,
    id, none, some, fun h ↦ by nomatch h ()⟩

end TCMCCompilation
end RegProg
end RegProgAST

section TCMExecution
namespace TCMMachine

private lemma flag_cell_ne_track {N f : ℕ} {j : Fin f} {r : Fin N} {v : ℕ} :
    1 + j.val ≠ f + 1 + N * v + r.val := by omega

private lemma add_natCast_assoc (α : Ordinal.{0}) (a b : ℕ) :
    α + (a : Ordinal.{0}) + (b : Ordinal.{0}) = α + ((a + b : ℕ) : Ordinal.{0}) := by
  rw [add_assoc, ← Nat.cast_add]

private lemma add_sub_natCast {α : Ordinal.{0}} {d k : ℕ} (h : d ≤ k) :
    α + (d : Ordinal.{0}) + ((k - d : ℕ) : Ordinal.{0}) = α + (k : Ordinal.{0}) := by
  rw [add_natCast_assoc, Nat.add_sub_of_le h]

private lemma update_tracks_apply_of_injective {K N : ℕ} {φ : Fin K → Fin N}
    (hφ : Function.Injective φ) {tracks : Fin N → ℕ → Bool} {regs : Fin K → ℕ}
    (htr : ∀ s : Fin K, tracks (φ s) = unaryTape (regs s)) (r : Fin K) (v : ℕ) (s : Fin K) :
    Function.update tracks (φ r) (unaryTape v) (φ s) =
      unaryTape (Function.update regs r v s) := by
  rcases eq_or_ne s r with rfl | hne <;> simp [*, hφ.ne, htr s]

section FrameHelpers
variable {K N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]

private def FrameSeg (M : TCMMachine N f Q) (input : ℕ → Bool) (φ : Fin K → Fin N)
    (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool) (α : Ordinal.{0}) (k : ℕ) : Prop :=
  ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
    (M.toITTM3.evalConfig input β).state ≠ .halt ∧
    (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
    (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
    (∀ j : Fin f, (M.toITTM3.evalConfig input β).scratchTape (1 + j.val) = flags j) ∧
    (∀ t : Fin N, t ∉ Set.range φ → ∀ i : ℕ,
      (M.toITTM3.evalConfig input β).scratchTape (f + 1 + N * i + t.val) = tracks t i)

private lemma track_cell_ne_of_notMem_range {φ : Fin K → Fin N} {t : Fin N}
    (ht : t ∉ Set.range φ) {r : Fin K} {i v : ℕ} :
    f + 1 + N * i + t.val ≠ f + 1 + N * v + (φ r).val := by
  intro heq; have := NeZero.pos N
  have hmod : (N * i + t.val) % N = (N * v + (φ r).val) % N := congrArg (· % N) (by omega)
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (φ r).isLt] at hmod
  exact ht ⟨r, Fin.ext hmod.symm⟩

private lemma frameSeg_trans {M : TCMMachine N f Q} {input : ℕ → Bool} {φ : Fin K → Fin N}
    {tracks₁ tracks₂ : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    {α : Ordinal.{0}} {k₁ k₂ : ℕ} (hout : ∀ t ∉ Set.range φ, tracks₂ t = tracks₁ t)
    (h₁ : FrameSeg M input φ tracks₁ flags α k₁)
    (h₂ : FrameSeg M input φ tracks₂ flags (α + (k₁ : Ordinal.{0})) k₂) :
    FrameSeg M input φ tracks₁ flags α (k₁ + k₂) := by
  intro β hle hlt; rw [Nat.cast_add, ← add_assoc] at hlt
  rcases lt_or_ge β (α + (k₁ : Ordinal.{0})) with hl | hg
  · exact h₁ β hle hl
  · obtain ⟨hs, hin, ho, hfl, htr⟩ := h₂ β hg hlt
    exact ⟨hs, hin, ho, hfl, fun t ht i ↦ (htr t ht i).trans (congrFun (hout t ht) i)⟩

private lemma frameSeg_of_local {M : TCMMachine N f Q} {input : ℕ → Bool} {φ : Fin K → Fin N}
    {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    {α : Ordinal.{0}} {k v : ℕ} {r : Fin K}
    (hseg : ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
      (M.toITTM3.evalConfig input β).state ≠ .halt ∧
      (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
      ∀ p ≠ f + 1 + N * v + (φ r).val,
        (M.toITTM3.evalConfig input β).scratchTape p = tcmEncodedTape tracks flags p) :
    FrameSeg M input φ tracks flags α k := by
  intro β hle hlt; obtain ⟨hs, hin, ho, hscr⟩ := hseg β hle hlt
  exact ⟨hs, hin, ho, fun _ ↦ by rw [hscr _ flag_cell_ne_track, tcmEncodedTape_flag],
    fun _ ht _ ↦ by rw [hscr _ (track_cell_ne_of_notMem_range ht), tcmEncodedTape_track]⟩

private lemma frameSeg_of_const {M : TCMMachine N f Q} {input : ℕ → Bool} {φ : Fin K → Fin N}
    {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool} {α : Ordinal.{0}} {k : ℕ}
    (hseg : ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
      (M.toITTM3.evalConfig input β).state ≠ .halt ∧
      (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig input β).scratchTape = tcmEncodedTape tracks flags ∧
      (M.toITTM3.evalConfig input β).outputTape = unaryTape 0) :
    FrameSeg M input φ tracks flags α k := by
  intro β hle hlt; obtain ⟨hs, hin, hscr, ho⟩ := hseg β hle hlt
  exact ⟨hs, hin, ho, fun _ ↦ by rw [hscr, tcmEncodedTape_flag],
    fun _ _ _ ↦ by rw [hscr, tcmEncodedTape_track]⟩

private theorem run_regProg_aux (M : TCMMachine N f Q) (input : ℕ → Bool)
    {φ : Fin K → Fin N} (hφ : Function.Injective φ)
    {p : RegProg K} {exitQ : Q} {ι : p.State → Q} (hemb : p.EmbeddedIn M φ exitQ ι)
    {α : Ordinal.{0}} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    {regs regs' : Fin K → ℕ}
    (hM : M.Matches input α (RegProg.entryTarget exitQ p ι) tracks flags)
    (htr : ∀ r : Fin K, tracks (φ r) = unaryTape (regs r)) (heval : p.Eval regs regs') :
    ∃ (k : ℕ) (tracks' : Fin N → ℕ → Bool),
      M.Matches input (α + (k : Ordinal.{0})) exitQ tracks' flags ∧
      (∀ r : Fin K, tracks' (φ r) = unaryTape (regs' r)) ∧
      (∀ t ∉ Set.range φ, tracks' t = tracks t) ∧
      FrameSeg M input φ tracks flags α k := by
  induction heval generalizing exitQ α tracks with
  | skip _ =>
    exact ⟨0, tracks, by simpa using hM, htr, fun _ _ ↦ rfl,
      fun _ hle hlt ↦ absurd (by simpa using hlt) (not_lt.mpr hle)⟩
  | inc r regs =>
    obtain ⟨k, _, hend, hseg⟩ := M.step_inc input hM (hemb ()) (htr r)
    exact ⟨k, Function.update tracks (φ r) (unaryTape (regs r + 1)), hend,
      update_tracks_apply_of_injective hφ htr r (regs r + 1),
      fun t ht ↦ Function.update_of_ne (fun heq ↦ ht ⟨r, heq.symm⟩) _ _,
      frameSeg_of_local (r := r) hseg⟩
  | @decPos r _ _ _ _ v hr _ ih =>
    obtain ⟨k₁, _, hend₁, hseg₁⟩ :=
      M.step_dec_pos input hM (hemb (.inl ())) (by rw [htr r, hr])
    have hout₁ : ∀ t ∉ Set.range φ,
        Function.update tracks (φ r) (unaryTape v) t = tracks t :=
      fun t ht ↦ Function.update_of_ne (fun heq ↦ ht ⟨r, heq.symm⟩) _ _
    obtain ⟨k₂, tracks', hend₂, htr', hout₂, hseg₂⟩ :=
      ih (fun s ↦ hemb (.inr (.inl s))) hend₁ (update_tracks_apply_of_injective hφ htr r v)
    rw [add_natCast_assoc] at hend₂
    exact ⟨k₁ + k₂, tracks', hend₂, htr', fun t ht ↦ (hout₂ t ht).trans (hout₁ t ht),
      frameSeg_trans hout₁ (frameSeg_of_local (r := r) hseg₁) hseg₂⟩
  | @decZero r _ _ _ _ hr _ ih =>
    have hr0 : tracks (φ r) 0 = false := by rw [htr r, hr, unaryTape_apply]; decide
    obtain ⟨k₁, _, hend₁, hseg₁⟩ := M.step_dec_zero input hM (hemb (.inl ())) hr0
    obtain ⟨k₂, tracks', hend₂, htr', hout₂, hseg₂⟩ :=
      ih (fun s ↦ hemb (.inr (.inr s))) hend₁ htr
    rw [add_natCast_assoc] at hend₂
    exact ⟨k₁ + k₂, tracks', hend₂, htr', hout₂,
      frameSeg_trans (fun _ _ ↦ rfl) (frameSeg_of_const hseg₁) hseg₂⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨k₁, tracks₁, hend₁, htr₁, hout₁, hseg₁⟩ := ih₁ (fun s ↦ hemb (.inl s)) hM htr
    obtain ⟨k₂, tracks₂, hend₂, htr₂, hout₂, hseg₂⟩ :=
      ih₂ (fun s ↦ hemb (.inr s)) hend₁ htr₁
    rw [add_natCast_assoc] at hend₂
    exact ⟨k₁ + k₂, tracks₂, hend₂, htr₂,
      fun t ht ↦ (hout₂ t ht).trans (hout₁ t ht), frameSeg_trans hout₁ hseg₁ hseg₂⟩
  | @whileZero r _ _ hr =>
    have hr0 : tracks (φ r) 0 = false := by rw [htr r, hr, unaryTape_apply]; decide
    obtain ⟨k, _, hend, hseg⟩ := M.step_dec_zero input hM (hemb (.inl ())) hr0
    exact ⟨k, tracks, hend, htr, fun _ _ ↦ rfl, frameSeg_of_const hseg⟩
  | @whilePos r _ _ _ _ v hr _ _ ihB ihL =>
    obtain ⟨k₁, _, hend₁, hseg₁⟩ :=
      M.step_dec_pos input hM (hemb (.inl ())) (by rw [htr r, hr])
    have hout₁ : ∀ t ∉ Set.range φ,
        Function.update tracks (φ r) (unaryTape v) t = tracks t :=
      fun t ht ↦ Function.update_of_ne (fun heq ↦ ht ⟨r, heq.symm⟩) _ _
    obtain ⟨k₂, tracks₂, hend₂, htr₂, hout₂, hseg₂⟩ :=
      ihB (fun s ↦ hemb (.inr s)) hend₁ (update_tracks_apply_of_injective hφ htr r v)
    rw [add_natCast_assoc] at hend₂
    obtain ⟨k₃, tracks₃, hend₃, htr₃, hout₃, hseg₃⟩ := ihL hemb hend₂ htr₂
    rw [add_natCast_assoc] at hend₃
    have hout₁₂ : ∀ t ∉ Set.range φ, tracks₂ t = tracks t :=
      fun t ht ↦ (hout₂ t ht).trans (hout₁ t ht)
    exact ⟨k₁ + k₂ + k₃, tracks₃, hend₃, htr₃,
      fun t ht ↦ (hout₃ t ht).trans (hout₁₂ t ht),
      frameSeg_trans hout₁₂
        (frameSeg_trans hout₁ (frameSeg_of_local (r := r) hseg₁) hseg₂) hseg₃⟩

/-- **Verified frame-preserving execution of `RegProg.Eval` inside a `TCMMachine`**: if
`p : RegProg K` is embedded in `M : TCMMachine N f Q` via an injective track map
`φ : Fin K → Fin N`, `M` matches `(RegProg.entryTarget exitQ p ι, tracks, flags)` at stage `α`
with `tracks (φ r) = unaryTape (regs r)`, and `p.Eval regs regs'`, then in `k : ℕ` steps `M`
reaches `exitQ` with `tracks' (φ r) = unaryTape (regs' r)` while leaving `flags` and all unmapped
tracks `t ∉ Set.range φ` untouched at every intermediate stage `β ∈ [α, α + k)`. -/
theorem run_regProg (M : TCMMachine N f Q) (input : ℕ → Bool)
    {φ : Fin K → Fin N} (hφ : Function.Injective φ)
    {p : RegProg K} {exitQ : Q} {ι : p.State → Q} (hemb : p.EmbeddedIn M φ exitQ ι)
    {α : Ordinal.{0}} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    {regs regs' : Fin K → ℕ}
    (hM : M.Matches input α (RegProg.entryTarget exitQ p ι) tracks flags)
    (htr : ∀ r : Fin K, tracks (φ r) = unaryTape (regs r)) (heval : p.Eval regs regs') :
    ∃ (k : ℕ) (tracks' : Fin N → ℕ → Bool),
      M.Matches input (α + (k : Ordinal.{0})) exitQ tracks' flags ∧
      (∀ r : Fin K, tracks' (φ r) = unaryTape (regs' r)) ∧
      (∀ t ∉ Set.range φ, tracks' t = tracks t) ∧
      (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        (M.toITTM3.evalConfig input β).state ≠ .halt ∧
        (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
        (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
        (∀ j : Fin f, (M.toITTM3.evalConfig input β).scratchTape (1 + j.val) =
          tcmEncodedTape tracks flags (1 + j.val)) ∧
        (∀ t ∉ Set.range φ, ∀ i : ℕ,
          (M.toITTM3.evalConfig input β).scratchTape (f + 1 + N * i + t.val) =
            tcmEncodedTape tracks flags (f + 1 + N * i + t.val))) := by
  obtain ⟨k, tracks', hM', htr', hout, hseg⟩ := M.run_regProg_aux input hφ hemb hM htr heval
  refine ⟨k, tracks', hM', htr', hout, fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hin, ho, hfl, htk⟩ := hseg β hle hlt
  exact ⟨hs, hin, ho, fun j ↦ by rw [hfl j, tcmEncodedTape_flag],
    fun t ht i ↦ by rw [htk t ht i, tcmEncodedTape_track]⟩

/-- **Finite-horizon non-halting for divergent `RegProg` programs**: if
`¬ ∃ regs', p.Eval regs regs'`, then starting from
`M.Matches input α (RegProg.entryTarget exitQ p ι) tracks flags` with
`tracks (φ r) = unaryTape (regs r)`, `M.toITTM3` never halts and keeps `inputTape = tcmWallTape`
and `outputTape = unaryTape 0` at every finite offset `α + k` (`k : ℕ`). -/
theorem run_regProg_of_not_eval (M : TCMMachine N f Q) (input : ℕ → Bool)
    {φ : Fin K → Fin N} (hφ : Function.Injective φ) {p : RegProg K} :
    ∀ {exitQ : Q} {ι : p.State → Q}, p.EmbeddedIn M φ exitQ ι →
      ∀ {regs : Fin K → ℕ}, (¬ ∃ regs', p.Eval regs regs') →
      ∀ (k : ℕ) {α : Ordinal.{0}} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool},
        M.Matches input α (RegProg.entryTarget exitQ p ι) tracks flags →
        (∀ r : Fin K, tracks (φ r) = unaryTape (regs r)) →
        (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).state ≠ .halt ∧
        (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).inputTape = tcmWallTape ∧
        (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).outputTape = unaryTape 0
  | exitQ, ι, hemb, regs, hdiv, k, α, tracks, flags, hM, htr => by
    cases p with
    | skip => exact False.elim (hdiv ⟨regs, RegProg.Eval.skip regs⟩)
    | inc r => exact False.elim (hdiv ⟨_, RegProg.Eval.inc r regs⟩)
    | dec r onPos onZero =>
      cases hv : regs r with
      | zero =>
        have hr0 : tracks (φ r) 0 = false := by rw [htr r, hv, unaryTape_apply]; decide
        obtain ⟨d, _, hend, hseg⟩ := M.step_dec_zero input hM (hemb (.inl ())) hr0
        by_cases hk : k < d
        · have h := hseg (α + (k : Ordinal.{0})) le_self_add
            ((add_lt_add_iff_left α).mpr (Nat.cast_lt.mpr hk))
          exact ⟨h.1, h.2.1, h.2.2.2⟩
        · have hdivZ : ¬ ∃ regs', onZero.Eval regs regs' :=
            fun ⟨regs', hev⟩ ↦ hdiv ⟨regs', RegProg.Eval.decZero onPos hv hev⟩
          have h := M.run_regProg_of_not_eval input hφ (fun s ↦ hemb (.inr (.inr s)))
            hdivZ (k - d) hend htr
          rwa [add_sub_natCast (by omega)] at h
      | succ v =>
        obtain ⟨d, _, hend, hseg⟩ :=
          M.step_dec_pos input hM (hemb (.inl ())) (by rw [htr r, hv])
        by_cases hk : k < d
        · have h := hseg (α + (k : Ordinal.{0})) le_self_add
            ((add_lt_add_iff_left α).mpr (Nat.cast_lt.mpr hk))
          exact ⟨h.1, h.2.1, h.2.2.1⟩
        · have hdivP : ¬ ∃ regs', onPos.Eval (Function.update regs r v) regs' :=
            fun ⟨regs', hev⟩ ↦ hdiv ⟨regs', RegProg.Eval.decPos onZero hv hev⟩
          have h := M.run_regProg_of_not_eval input hφ (fun s ↦ hemb (.inr (.inl s)))
            hdivP (k - d) hend (update_tracks_apply_of_injective hφ htr r v)
          rwa [add_sub_natCast (by omega)] at h
    | seq p₁ p₂ =>
      by_cases hev₁ : ∃ mid, p₁.Eval regs mid
      · obtain ⟨mid, hmid⟩ := hev₁
        obtain ⟨d, tracks₁, hend₁, htr₁, _, hseg₁⟩ :=
          M.run_regProg_aux input hφ (fun s ↦ hemb (.inl s)) hM htr hmid
        by_cases hk : k < d
        · have h := hseg₁ (α + (k : Ordinal.{0})) le_self_add
            ((add_lt_add_iff_left α).mpr (Nat.cast_lt.mpr hk))
          exact ⟨h.1, h.2.1, h.2.2.1⟩
        · have hdiv₂ : ¬ ∃ regs', p₂.Eval mid regs' :=
            fun ⟨regs', hev₂⟩ ↦ hdiv ⟨regs', RegProg.Eval.seq hmid hev₂⟩
          have h := M.run_regProg_of_not_eval input hφ (fun s ↦ hemb (.inr s))
            hdiv₂ (k - d) hend₁ htr₁
          rwa [add_sub_natCast (by omega)] at h
      · exact M.run_regProg_of_not_eval input hφ (fun s ↦ hemb (.inl s)) hev₁ k hM htr
    | whileDec r body =>
      have hloop : ∀ (m : ℕ) {α' : Ordinal.{0}} {regs₀ : Fin K → ℕ}
          {tracks₀ : Fin N → ℕ → Bool},
          (¬ ∃ regs', (RegProg.whileDec r body).Eval regs₀ regs') →
          M.Matches input α' (ι (.inl ())) tracks₀ flags →
          (∀ s : Fin K, tracks₀ (φ s) = unaryTape (regs₀ s)) →
          (M.toITTM3.evalConfig input (α' + (m : Ordinal.{0}))).state ≠ .halt ∧
          (M.toITTM3.evalConfig input (α' + (m : Ordinal.{0}))).inputTape = tcmWallTape ∧
          (M.toITTM3.evalConfig input (α' + (m : Ordinal.{0}))).outputTape = unaryTape 0 := by
        intro m; induction m using Nat.strongRecOn with
        | ind m ihm =>
          intro α' regs₀ tracks₀ hdiv₀ hM₀ htr₀
          cases hv : regs₀ r with
          | zero => exact False.elim (hdiv₀ ⟨regs₀, RegProg.Eval.whileZero body hv⟩)
          | succ v =>
            obtain ⟨d₁, _, hend₁, hseg₁⟩ :=
              M.step_dec_pos input hM₀ (hemb (.inl ())) (by rw [htr₀ r, hv])
            by_cases hm₁ : m < d₁
            · have h := hseg₁ (α' + (m : Ordinal.{0})) le_self_add
                ((add_lt_add_iff_left α').mpr (Nat.cast_lt.mpr hm₁))
              exact ⟨h.1, h.2.1, h.2.2.1⟩
            · have htr₁ := update_tracks_apply_of_injective hφ htr₀ r v
              by_cases hevB : ∃ mid, body.Eval (Function.update regs₀ r v) mid
              · obtain ⟨mid, hmid⟩ := hevB
                obtain ⟨d₂, tracks₂, hend₂, htr₂, _, hseg₂⟩ :=
                  M.run_regProg_aux input hφ (fun s ↦ hemb (.inr s)) hend₁ htr₁ hmid
                by_cases hm₂ : m - d₁ < d₂
                · have h := hseg₂ (α' + (d₁ : Ordinal.{0}) + ((m - d₁ : ℕ) : Ordinal.{0}))
                    le_self_add ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hm₂))
                  rw [add_sub_natCast (by omega)] at h; exact ⟨h.1, h.2.1, h.2.2.1⟩
                · have hdiv₂ : ¬ ∃ regs', (RegProg.whileDec r body).Eval mid regs' :=
                    fun ⟨regs', hL⟩ ↦ hdiv₀ ⟨regs', RegProg.Eval.whilePos hv hmid hL⟩
                  rw [add_natCast_assoc] at hend₂
                  have h := ihm (m - d₁ - d₂) (by omega) hdiv₂ hend₂ htr₂
                  rw [Nat.sub_sub] at h; rwa [add_sub_natCast (by omega)] at h
              · have h := M.run_regProg_of_not_eval input hφ (fun s ↦ hemb (.inr s)) hevB
                  (m - d₁) hend₁ htr₁
                rwa [add_sub_natCast (by omega)] at h
      exact hloop k hdiv hM htr

end FrameHelpers
end TCMMachine
end TCMExecution

section StandalonePartialTCM

/-- Canonical initial counter valuation placing unary input `x` in register `0` (when `K > 0`) and
`0` in all remaining registers `1, …, K - 1`. -/
def initRegs (K : ℕ) (x : ℕ) : Fin K → ℕ := fun r ↦ if r.val = 0 then x else 0

lemma initRegs_def (K : ℕ) (x : ℕ) : initRegs K x = fun r ↦ if r.val = 0 then x else 0 := rfl

lemma initRegs_apply (K : ℕ) (x : ℕ) (r : Fin K) :
    initRegs K x r = if r.val = 0 then x else 0 := rfl

@[simp, grind =] lemma initRegs_zero {K : ℕ} [NeZero K] (x : ℕ) : initRegs K x 0 = x := rfl

@[simp, grind =] lemma initRegs_of_ne_zero {K : ℕ} [NeZero K] (x : ℕ) {r : Fin K} (hr : r ≠ 0) :
    initRegs K x r = 0 := ite_eq_right (fun h ↦ hr (Fin.ext h))

namespace RegProg

/-- Control state space for compiling a standalone register program `p : RegProg K` into a partial
`TCMMachine`: active instruction states `progState s`, the post-execution halting state `exitHalt`,
and the transfinite sink state `loopForever` entered at limit ordinals so that finite-time
divergence never accidentally halts at or above stage `ω`. -/
inductive PartialQ {K : ℕ} (p : RegProg K) : Type
  /-- Active instruction node of `p`. -/
  | progState (s : p.State) : PartialQ p
  /-- Terminal state unpacking the designated output register and halting. -/
  | exitHalt : PartialQ p
  /-- Non-halting state entered at limit ordinals. -/
  | loopForever : PartialQ p
  deriving DecidableEq

/-- Canonical `Inhabited` instance on `PartialQ p`, defaulting to `exitHalt`. -/
instance PartialQ.instInhabited {K : ℕ} (p : RegProg K) : Inhabited (PartialQ p) := ⟨.exitHalt⟩

/-- `PartialQ p` is nontrivial since `exitHalt` and `loopForever` are distinct. -/
theorem PartialQ.nontrivial {K : ℕ} (p : RegProg K) : Nontrivial (PartialQ p) :=
  ⟨⟨.exitHalt, .loopForever, nofun⟩⟩

/-- Finite enumeration of `PartialQ p` via `p.State ⊕ Bool`. -/
instance PartialQ.instFintype {K : ℕ} (p : RegProg K) : Fintype (PartialQ p) :=
  Fintype.ofEquiv (p.State ⊕ Bool)
    { toFun := fun | .inl s => .progState s | .inr false => .exitHalt | .inr true => .loopForever
      invFun := fun | .progState s => .inl s | .exitHalt => .inr false | .loopForever => .inr true
      left_inv := by rintro (s | (_ | _)) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }

/-- Compiles `p : RegProg K` with designated output register `outReg : Fin K` into a standalone
`TCMMachine K 0 (PartialQ p)` with $0$ global flags: `init` enters `p` with continuation
`exitHalt`, `exitHalt` unpacks track `outReg` onto `outputTape` and halts, `loopForever` executes
`.sweepClear (fun _ ↦ false)`, and `limDispatch` always dispatches to `loopForever` so any run not
halting before `ω` loops across all transfinite ordinals `β ≥ ω`. -/
def toPartialTCMMachine {K : ℕ} (p : RegProg K) (outReg : Fin K) :
    TCMMachine K 0 (PartialQ p) where
  init := entryTarget .exitHalt p PartialQ.progState
  prog
    | .progState s => compileInstr id .exitHalt p PartialQ.progState s
    | .exitHalt => .halt outReg
    | .loopForever => .sweepClear (fun _ ↦ false)
  limDispatch _ := .loopForever

lemma toPartialTCMMachine_def {K : ℕ} (p : RegProg K) (outReg : Fin K) :
    p.toPartialTCMMachine outReg =
      { init := entryTarget .exitHalt p PartialQ.progState
        prog := fun
          | .progState s => compileInstr id .exitHalt p PartialQ.progState s
          | .exitHalt => .halt outReg
          | .loopForever => .sweepClear (fun _ ↦ false)
        limDispatch := fun _ ↦ .loopForever } := rfl

@[simp, grind =] lemma toPartialTCMMachine_init {K : ℕ} (p : RegProg K) (outReg : Fin K) :
    (p.toPartialTCMMachine outReg).init = entryTarget .exitHalt p PartialQ.progState := rfl

@[simp, grind =] lemma toPartialTCMMachine_prog_progState {K : ℕ} (p : RegProg K)
    (outReg : Fin K) (s : p.State) :
    (p.toPartialTCMMachine outReg).prog (.progState s) =
      compileInstr id .exitHalt p PartialQ.progState s := rfl

@[simp, grind =] lemma toPartialTCMMachine_prog_exitHalt {K : ℕ}
    (p : RegProg K) (outReg : Fin K) :
    (p.toPartialTCMMachine outReg).prog .exitHalt = .halt outReg := rfl

@[simp, grind =] lemma toPartialTCMMachine_prog_loopForever {K : ℕ}
    (p : RegProg K) (outReg : Fin K) :
    (p.toPartialTCMMachine outReg).prog .loopForever = .sweepClear (fun _ ↦ false) := rfl

@[simp, grind =] lemma toPartialTCMMachine_limDispatch {K : ℕ}
    (p : RegProg K) (outReg : Fin K) (flags : Fin 0 → Bool) :
    (p.toPartialTCMMachine outReg).limDispatch flags = .loopForever := rfl

/-- `p` is canonically embedded in `p.toPartialTCMMachine outReg` along `id` and `progState`. -/
theorem embeddedIn_toPartialTCMMachine {K : ℕ} (p : RegProg K) (outReg : Fin K) :
    p.EmbeddedIn (p.toPartialTCMMachine outReg) id .exitHalt PartialQ.progState := fun _ ↦ rfl

section LoopHelpers

private def IsLoopMicro {K : ℕ} (p : RegProg K) : TCMMicroState K 0 (PartialQ p) → Prop
  | .at0 (.ready .loopForever) | .walkR _ (.sweepStep .loopForever _)
  | .act (.sweepStep .loopForever _) => True
  | _ => False

private def IsLoopState {K : ℕ} (p : RegProg K) :
    ITTMState (tcmStateCount K 0 (PartialQ p)) → Prop
  | .halt => False
  | .limit => True
  | .work idx => IsLoopMicro p ((tcmMicroEquiv K 0 (PartialQ p)).symm idx)

private lemma isLoopState_liftNext {K : ℕ} {p : RegProg K} {s : TCMMicroState K 0 (PartialQ p)}
    (hs : IsLoopMicro p s) : IsLoopState p (TCMMachine.liftNextState (some s)) := by
  change IsLoopMicro p ((tcmMicroEquiv K 0 (PartialQ p)).symm (tcmMicroEquiv K 0 (PartialQ p) s))
  rwa [Equiv.symm_apply_apply]

end LoopHelpers

section PartialSemantics
variable {K : ℕ} [NeZero K]

private lemma startup_tracks_eq_initRegs (x : ℕ) (r : Fin K) :
    Function.update (fun (_ : Fin K) (_ : ℕ) ↦ false) (0 : Fin K) (unaryTape x) r =
      unaryTape (initRegs K x r) := by
  rcases eq_or_ne r 0 with rfl | hne
  · simp
  · rw [Function.update_of_ne hne, initRegs_of_ne_zero x hne, unaryTape_zero]

private lemma isLoopMicro_step (p : RegProg K) (outReg : Fin K) (bIn bScr bOut : Bool) :
    ∀ ms : TCMMicroState K 0 (PartialQ p), IsLoopMicro p ms →
      IsLoopState p (TCMMachine.liftNextState
        (tcmMicroTrans (p.toPartialTCMMachine outReg) (some ms) bIn bScr bOut).1)
  | .at0 (.ready .loopForever), _ => isLoopState_liftNext trivial
  | .walkR ⟨0, _⟩ (.sweepStep .loopForever _), _ => isLoopState_liftNext trivial
  | .walkR ⟨_ + 1, _⟩ (.sweepStep .loopForever _), _ => isLoopState_liftNext trivial
  | .act (.sweepStep .loopForever _), _ => isLoopState_liftNext trivial

private lemma isLoopState_step (p : RegProg K) (outReg : Fin K)
    (c : ITTM3Config (ITTMState (tcmStateCount K 0 (PartialQ p)))) (hc : IsLoopState p c.state) :
    IsLoopState p ((p.toPartialTCMMachine outReg).toITTM3.step c).state := by
  rcases c with ⟨st, hd, inT, scrT, outT⟩; cases st with
  | halt => exact False.elim hc
  | limit =>
    rw [ITTM3.step_limit, TCMMachine.toITTM3_def]
    exact isLoopState_liftNext (s := .at0 (.ready .loopForever)) trivial
  | work idx =>
    rw [ITTM3.step_work, TCMMachine.toITTM3_def]
    exact isLoopMicro_step p outReg (inT hd) (scrT hd) (outT hd) _ hc

private lemma isLoopState_omega0_add (p : RegProg K) (outReg : Fin K) (input : ℕ → Bool)
    (γ : Ordinal.{0}) :
    IsLoopState p
      ((p.toPartialTCMMachine outReg).toITTM3.evalConfig input (Ordinal.omega0 + γ)).state := by
  induction γ using Ordinal.limitRecOn with
  | zero =>
    rw [add_zero, ITTM3.evalConfig_state_of_isSuccLimit _ _ Ordinal.isSuccLimit_omega0]; trivial
  | add_one _ ih =>
    rw [← add_assoc, ITTM3.evalConfig_add_one]; exact isLoopState_step p outReg _ ih
  | limit _ hlam _ =>
    rw [ITTM3.evalConfig_state_of_isSuccLimit _ _ (Ordinal.isSuccLimit_add Ordinal.omega0 hlam)]
    trivial

private lemma state_ne_halt_of_omega0_le (p : RegProg K) (outReg : Fin K) (input : ℕ → Bool)
    {β : Ordinal.{0}} (hβ : Ordinal.omega0 ≤ β) :
    ((p.toPartialTCMMachine outReg).toITTM3.evalConfig input β).state ≠ .halt := by
  intro hh; have hloop := isLoopState_omega0_add p outReg input (β - Ordinal.omega0)
  rw [Ordinal.add_sub_cancel_of_le hβ, hh] at hloop; exact hloop

/-- **First-halting and output evaluation for `RegProg.toPartialTCMMachine`**: when
`p.Eval (initRegs K x) regs'`, `(p.toPartialTCMMachine outReg).toITTM3` on `unaryTape x` first
halts at a finite stage `t : ℕ` with `outputTape = unaryTape (regs' outReg)` and `head = 0`. -/
theorem toPartialTCMMachine_firstHaltsAt_of_eval (p : RegProg K) (outReg : Fin K)
    {x : ℕ} {regs' : Fin K → ℕ} (heval : p.Eval (initRegs K x) regs') :
    ∃ t : ℕ,
      (p.toPartialTCMMachine outReg).toITTM3.FirstHaltsAt (unaryTape x) (t : Ordinal.{0}) ∧
      ((p.toPartialTCMMachine outReg).toITTM3.evalConfig (unaryTape x)
        (t : Ordinal.{0})).outputTape = unaryTape (regs' outReg) ∧
      ((p.toPartialTCMMachine outReg).toITTM3.evalConfig (unaryTape x)
        (t : Ordinal.{0})).head = 0 := by
  let M := p.toPartialTCMMachine outReg
  obtain ⟨t₀, _, hpre₀, hM₀⟩ := M.exists_nat_startup x
  obtain ⟨k₁, tracks', hM₁, htr₁, _, hseg₁⟩ :=
    M.run_regProg (unaryTape x) Function.injective_id
      (p.embeddedIn_toPartialTCMMachine outReg) hM₀ (startup_tracks_eq_initRegs x) heval
  obtain ⟨k₂, _, hseg₂, hhalt, hhead, hout⟩ :=
    M.step_halt (unaryTape x) hM₁ (p.toPartialTCMMachine_prog_exitHalt outReg) (htr₁ outReg)
  refine ⟨t₀ + k₁ + k₂, ⟨?_, fun β hβ ↦ ?_⟩, ?_, ?_⟩
  · simpa only [Nat.cast_add, add_assoc] using hhalt
  · rcases lt_or_ge β (t₀ : Ordinal.{0}) with hlt₀ | hge₀
    · exact hpre₀ β hlt₀
    · rcases lt_or_ge β ((t₀ : Ordinal.{0}) + (k₁ : Ordinal.{0})) with hlt₁ | hge₁
      · exact (hseg₁ β hge₀ hlt₁).1
      · refine hseg₂ β hge₁ ?_; simpa only [Nat.cast_add, add_assoc] using hβ
  · simpa only [Nat.cast_add, add_assoc] using hout
  · simpa only [Nat.cast_add, add_assoc] using hhead

/-- **Partial-function output theorem for `RegProg.toPartialTCMMachine`**: if
`p.Eval (initRegs K x) regs'`, then `unaryTape (regs' outReg)` belongs to
`(p.toPartialTCMMachine outReg).toITTM3.evalPartFun (unaryTape x)`. -/
theorem toPartialTCMMachine_evalPartFun (p : RegProg K) (outReg : Fin K)
    {x : ℕ} {regs' : Fin K → ℕ} (heval : p.Eval (initRegs K x) regs') :
    unaryTape (regs' outReg) ∈
      (p.toPartialTCMMachine outReg).toITTM3.evalPartFun (unaryTape x) := by
  obtain ⟨t, hfirst, hout, _⟩ := p.toPartialTCMMachine_firstHaltsAt_of_eval outReg heval
  exact (ITTM3.mem_evalPartFun_iff _ _ _).mpr ⟨t, hfirst, hout⟩

/-- **Exact transfinite halting equivalence for `RegProg.toPartialTCMMachine`**: across all
ordinals `β : Ordinal.{0}`, `(p.toPartialTCMMachine outReg).toITTM3` halts on `unaryTape x` if and
only if `p` terminates in finitely many steps from `initRegs K x`. -/
theorem toPartialTCMMachine_halts_iff (p : RegProg K) (outReg : Fin K) (x : ℕ) :
    (p.toPartialTCMMachine outReg).toITTM3.Halts (unaryTape x) ↔
      ∃ regs' : Fin K → ℕ, p.Eval (initRegs K x) regs' := by
  refine ⟨fun hhalts ↦ ?_, fun ⟨regs', heval⟩ ↦ ?_⟩
  · by_contra hdiv
    obtain ⟨β, hβ⟩ := (ITTM3.halts_iff _ _).mp hhalts
    rcases lt_or_ge β Ordinal.omega0 with hlt | hge
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
      let M := p.toPartialTCMMachine outReg
      obtain ⟨t₀, _, hpre₀, hM₀⟩ := M.exists_nat_startup x
      by_cases hn : n < t₀
      · exact hpre₀ n (Nat.cast_lt.mpr hn) hβ
      · have hrun := (M.run_regProg_of_not_eval (unaryTape x) Function.injective_id
          (p.embeddedIn_toPartialTCMMachine outReg) hdiv (n - t₀) hM₀
          (startup_tracks_eq_initRegs x)).1
        rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)] at hrun; exact hrun hβ
    · exact state_ne_halt_of_omega0_le p outReg (unaryTape x) hge hβ
  · obtain ⟨t, hfirst, _, _⟩ := p.toPartialTCMMachine_firstHaltsAt_of_eval outReg heval
    exact ((p.toPartialTCMMachine outReg).toITTM3.exists_firstHaltsAt_iff_halts _).mp ⟨t, hfirst⟩

/-- Every total function `g : ℕ → ℕ` computed by a `RegProg K` (`K > 0`) on `initRegs K x` in
register `outReg` is $3$-tape ITTM-computable on unary tapes (`IsITTMComputableUnary g`). -/
theorem isITTMComputableUnary_of_eval (p : RegProg K) (outReg : Fin K) {g : ℕ → ℕ}
    (hg : ∀ x : ℕ, ∃ regs' : Fin K → ℕ,
      p.Eval (initRegs K x) regs' ∧ regs' outReg = g x) :
    IsITTMComputableUnary g := by
  refine ⟨tcmStateCount K 0 (PartialQ p), (p.toPartialTCMMachine outReg).toITTM3, fun x ↦ ?_⟩
  obtain ⟨regs', hev, hout⟩ := hg x; rw [← hout]
  exact p.toPartialTCMMachine_evalPartFun outReg hev

/-- Every subset `A : Set ℕ` semi-decided by termination of a `RegProg K` (`K > 0`) on
`initRegs K x` is ITTM-semi-decidable (`IsITTMSemiDecidableNat A`). -/
theorem isITTMSemiDecidableNat_of_eval (p : RegProg K) (outReg : Fin K) {A : Set ℕ}
    (hA : ∀ x : ℕ, x ∈ A ↔ ∃ regs' : Fin K → ℕ, p.Eval (initRegs K x) regs') :
    IsITTMSemiDecidableNat A :=
  ⟨tcmStateCount K 0 (PartialQ p), (p.toPartialTCMMachine outReg).toITTM3,
    fun x ↦ (hA x).trans (p.toPartialTCMMachine_halts_iff outReg x).symm⟩

end PartialSemantics
end RegProg
end StandalonePartialTCM
