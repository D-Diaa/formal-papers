module

public import PaperLib.Computability.Automata.ClockConstraint
public import Mathlib.Logic.Relation

/-!
# Timed Session Process Calculus: Syntax, Well-Formedness, Time Passing, and Reduction

Formalization of the timed session process calculus with timers, receive deadlines, timeouts,
time-sensitive conditionals, non-deterministic delay guards, recursive definitions, session scopes,
and FIFO channel buffers, together with free queues, syntactic well-formedness, receive-urgency
sets, the partial time-passing function $\Phi_t(P)$, simultaneous substitution, structural
congruence, and instantaneous and time-passing reduction semantics.

## Main declarations

- `TimedSession.BoundKind`, `TimedSession.WaitBound`, `TimedSession.WaitBound.Mem`,
  `TimedSession.WaitBound.shift`: deadlines $\diamond n$ and $\infty$, satisfaction, and shifting.
- `TimedSession.Payload`, `TimedSession.BufferMsg`, `TimedSession.ChannelBuffer`,
  `TimedSession.Process`, `TimedSession.RecvBranch`: payloads, buffers, and process syntax.
- `TimedSession.Process.freeQueues`, `TimedSession.RecvBranch.freeQueuesList`,
  `TimedSession.Process.WellFormed`, `TimedSession.Process.waitRoles`,
  `TimedSession.Process.nonEmptyQueueRoles`, `TimedSession.Process.freeRoles`,
  `TimedSession.Process.freeRecVars`: free queues, well-formedness, urgency, and free names.
- `TimedSession.Process.timePass`,
  `TimedSession.Process.disjoint_waitRoles_nonEmptyQueueRoles_of_timePass`: time-passing
  function $\Phi_t(P)$ and its receive-urgency disjointness theorem.
- `TimedSession.Payload.substVal`, `TimedSession.Payload.substRole`,
  `TimedSession.BufferMsg.substVal`, `TimedSession.BufferMsg.substRole`,
  `TimedSession.Process.substMap`, `TimedSession.Process.substVal`,
  `TimedSession.Process.substRole`, `TimedSession.Process.substPayload`,
  `TimedSession.Process.substLists`: value, role, payload, and simultaneous list substitutions.
- `TimedSession.StructCong`, `TimedSession.ProcessConfig`, `TimedSession.InstStep`,
  `TimedSession.DelayStep`, `TimedSession.ProcStep`, `TimedSession.ProcReach`: structural
  congruence, configurations, instantaneous and delay reductions, and reachability.
-/

public section

open scoped NNReal
open TimedAutomata

namespace TimedSession

universe u r v w p

/-! ### Receive Deadlines -/

/-- Bound comparison kind $\diamond \in \{<, \le\}$ for finite receive deadlines. -/
inductive BoundKind : Type
  | lt : BoundKind
  | le : BoundKind
  deriving DecidableEq, Repr, Inhabited

/-- Deadline $e ::= \diamond n \mid \infty$ attached to a receive action. -/
inductive WaitBound : Type
  | finite (kind : BoundKind) (n : ℝ≥0) : WaitBound
  | infty : WaitBound

namespace WaitBound

/-- Satisfaction $t \diamond n$ (or $\mathrm{true}$ for $\infty$) of a deadline by $t$. -/
def Mem (t : ℝ≥0) : WaitBound → Prop
  | .finite .lt n => t < n
  | .finite .le n => t ≤ n
  | .infty => True

@[simp] lemma mem_finite_lt (t n : ℝ≥0) : (WaitBound.finite .lt n).Mem t ↔ t < n := Iff.rfl

@[simp] lemma mem_finite_le (t n : ℝ≥0) : (WaitBound.finite .le n).Mem t ↔ t ≤ n := Iff.rfl

@[simp] lemma mem_infty (t : ℝ≥0) : WaitBound.infty.Mem t ↔ True := Iff.rfl

/-- Zero elapsed time satisfies any non-strict finite deadline $\le n$. -/
lemma mem_zero_le (n : ℝ≥0) : (WaitBound.finite .le n).Mem 0 := zero_le

/-- Shift a deadline forward by $t \in \mathbb{R}_{\ge 0}$: $\diamond n \mapsto \diamond(n - t)$
and $\infty \mapsto \infty$. -/
def shift : WaitBound → ℝ≥0 → WaitBound
  | .finite k n, t => .finite k (n - t)
  | .infty, _ => .infty

@[simp] lemma shift_finite (k : BoundKind) (n t : ℝ≥0) :
    (WaitBound.finite k n).shift t = .finite k (n - t) := by rfl

@[simp] lemma shift_infty (t : ℝ≥0) : WaitBound.infty.shift t = .infty := by rfl

@[simp] theorem shift_zero (e : WaitBound) : e.shift 0 = e := by cases e <;> simp

@[simp] theorem shift_add (e : WaitBound) (t₁ t₂ : ℝ≥0) :
    (e.shift t₁).shift t₂ = e.shift (t₁ + t₂) := by
  cases e with | finite k n => simp [tsub_tsub] | infty => rfl

/-- Additivity of deadline membership under shifting. -/
theorem mem_shift_iff (e : WaitBound) (t₁ t₂ : ℝ≥0) :
    e.Mem (t₁ + t₂) ↔ e.Mem t₁ ∧ (e.shift t₁).Mem t₂ := by
  cases e with
  | infty => simp
  | finite k n =>
    cases k with
    | lt =>
      simp only [mem_finite_lt, shift_finite]
      exact ⟨fun h ↦ ⟨lt_of_le_of_lt le_self_add h, lt_tsub_iff_left.mpr h⟩,
        fun ⟨_, h₂⟩ ↦ lt_tsub_iff_left.mp h₂⟩
    | le =>
      simp only [mem_finite_le, shift_finite]
      refine ⟨fun h ↦ ⟨le_trans le_self_add h, le_tsub_of_add_le_left h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
      have hle : t₁ + t₂ ≤ t₁ + (n - t₁) := add_le_add_right h₂ t₁
      rwa [add_tsub_cancel_of_le h₁] at hle

end WaitBound

/-! ### Payloads and Channel Buffers -/

/-- Message payload carried on a session channel: either a base value or a delegated role. -/
inductive Payload (Val : Type w) (Role : Type r) : Type (max w r)
  | val (v : Val) : Payload Val Role
  | role (q : Role) : Payload Val Role
  deriving DecidableEq, Repr

namespace Payload
variable {V : Type w} {R : Type r}

/-- Free roles occurring in a payload. -/
def freeRoles : Payload V R → Finset R | .val _ => ∅ | .role q => {q}

/-- Substitute value `vNew` for `vOld` in a payload. -/
def substVal [DecidableEq V] (vNew vOld : V) : Payload V R → Payload V R
  | .val v => if v = vOld then .val vNew else .val v
  | .role q => .role q

/-- Substitute role `rNew` for `rOld` in a payload. -/
def substRole [DecidableEq R] (rNew rOld : R) : Payload V R → Payload V R
  | .val v => .val v
  | .role q => if q = rOld then .role rNew else .role q

@[simp] lemma freeRoles_val (v : V) : (val v : Payload V R).freeRoles = ∅ := by rfl

@[simp] lemma freeRoles_role (q : R) : (role q : Payload V R).freeRoles = {q} := by rfl

@[simp] lemma substVal_val [DecidableEq V] (a b v : V) :
    (val v : Payload V R).substVal a b = if v = b then .val a else .val v := by rfl

@[simp] lemma substVal_role [DecidableEq V] (a b : V) (q : R) :
    (role q : Payload V R).substVal a b = .role q := by rfl

@[simp] lemma substRole_val [DecidableEq R] (a b : R) (v : V) :
    (val v : Payload V R).substRole a b = .val v := by rfl

@[simp] lemma substRole_role [DecidableEq R] (a b q : R) :
    (role q : Payload V R).substRole a b = if q = b then .role a else .role q := by rfl

end Payload

/-- A labelled message $l\langle v\rangle$ stored inside a runtime channel buffer. -/
structure BufferMsg (Label : Type v) (Val : Type w) (Role : Type r) : Type (max v w r) where
  /-- Message label $l$. -/
  label : Label
  /-- Message payload $v$. -/
  payload : Payload Val Role
  deriving DecidableEq, Repr

namespace BufferMsg
variable {L : Type v} {V : Type w} {R : Type r}

/-- Substitute value `vNew` for `vOld` in a buffer message. -/
def substVal [DecidableEq V] (vNew vOld : V) (m : BufferMsg L V R) : BufferMsg L V R :=
  ⟨m.label, m.payload.substVal vNew vOld⟩

/-- Substitute role `rNew` for `rOld` in a buffer message. -/
def substRole [DecidableEq R] (rNew rOld : R) (m : BufferMsg L V R) : BufferMsg L V R :=
  ⟨m.label, m.payload.substRole rNew rOld⟩

lemma substVal_def [DecidableEq V] (a b : V) (m : BufferMsg L V R) :
    m.substVal a b = ⟨m.label, m.payload.substVal a b⟩ := by rfl

@[simp] lemma substVal_mk [DecidableEq V] (a b : V) (l : L) (v : Payload V R) :
    (mk l v).substVal a b = ⟨l, v.substVal a b⟩ := by rfl

lemma substRole_def [DecidableEq R] (a b : R) (m : BufferMsg L V R) :
    m.substRole a b = ⟨m.label, m.payload.substRole a b⟩ := by rfl

@[simp] lemma substRole_mk [DecidableEq R] (a b : R) (l : L) (v : Payload V R) :
    (mk l v).substRole a b = ⟨l, v.substRole a b⟩ := by rfl

end BufferMsg

/-- A FIFO channel buffer $h ::= \emptyset \mid h \cdot l\langle v\rangle$ (head = front). -/
abbrev ChannelBuffer (Label : Type v) (Val : Type w) (Role : Type r) : Type (max v w r) :=
  List (BufferMsg Label Val Role)

/-! ### Mutual Inductive Syntax of Timed Session Processes -/

mutual

/-- Syntax of timed session processes with timers, deadlines, timeouts, time-sensitive
conditionals, non-deterministic delay guards, recursion, scopes, and channel buffers. -/
inductive Process (Timer : Type u) (Role : Type r) (Label : Type v) (Val : Type w)
    (RecVar : Type p) : Type (max u r v w p)
  | setTimer (x : Timer) (cont : Process Timer Role Label Val RecVar)
  | send (p : Role) (l : Label) (v : Payload Val Role)
      (cont : Process Timer Role Label Val RecVar)
  | recv (p : Role) (e : WaitBound) (branches : List (RecvBranch Timer Role Label Val RecVar))
  | timeout (p : Role) (kind : BoundKind) (n : ℝ≥0)
      (branches : List (RecvBranch Timer Role Label Val RecVar))
      (fallback : Process Timer Role Label Val RecVar)
  | ite (δ : ClockConstraint Timer) (thenBranch elseBranch : Process Timer Role Label Val RecVar)
  | delayGuard (δ : ClockConstraint Timer) (cont : Process Timer Role Label Val RecVar)
  | delay (t : ℝ≥0) (cont : Process Timer Role Label Val RecVar)
  | recDef (X : RecVar) (vParams : List Val) (rParams : List Role)
      (body cont : Process Timer Role Label Val RecVar)
  | recCall (X : RecVar) (vArgs : List Val) (rArgs : List Role)
  | scope (p q : Role) (body : Process Timer Role Label Val RecVar)
  | par (P Q : Process Timer Role Label Val RecVar)
  | nil
  | queue (src dst : Role) (buf : ChannelBuffer Label Val Role)

/-- A single receive branch $l(v): P$ inside a receive or timeout process. -/
inductive RecvBranch (Timer : Type u) (Role : Type r) (Label : Type v) (Val : Type w)
    (RecVar : Type p) : Type (max u r v w p)
  | mk (label : Label) (binder : Payload Val Role) (cont : Process Timer Role Label Val RecVar)

end

section ProcessTheory
variable {T : Type u} {R : Type r} {L : Type v} {V : Type w} {K : Type p}

namespace RecvBranch
/-- Label matched by a receive branch. -/
def label : RecvBranch T R L V K → L | .mk l _ _ => l

/-- Payload binder of a receive branch. -/
def binder : RecvBranch T R L V K → Payload V R | .mk _ v _ => v

/-- Continuation process of a receive branch. -/
def cont : RecvBranch T R L V K → Process T R L V K | .mk _ _ P => P

@[simp] lemma label_mk (l : L) (v : Payload V R) (P : Process T R L V K) :
    (mk l v P).label = l := by rfl

@[simp] lemma binder_mk (l : L) (v : Payload V R) (P : Process T R L V K) :
    (mk l v P).binder = v := by rfl

@[simp] lemma cont_mk (l : L) (v : Payload V R) (P : Process T R L V K) :
    (mk l v P).cont = P := by rfl

/-- Eta reconstruction of a receive branch from its projections. -/
theorem eta (b : RecvBranch T R L V K) : mk b.label b.binder b.cont = b := by cases b; rfl
end RecvBranch

/-! ### Free Queues, Well-Formedness, Receive-Urgency Sets, and Free Identifiers -/

mutual
/-- Free channel queues $\mathrm{fq}(P)$ appearing outside their enclosing session scope. -/
def Process.freeQueues [DecidableEq R] : Process T R L V K → Finset (R × R)
  | .queue src dst _ => {(src, dst)}
  | .scope p q P => P.freeQueues \ {(p, q), (q, p)}
  | .setTimer _ P | .send _ _ _ P | .recDef _ _ _ _ P | .delayGuard _ P | .delay _ P =>
      P.freeQueues
  | .recv _ _ bs => RecvBranch.freeQueuesList bs
  | .timeout _ _ _ bs Q => RecvBranch.freeQueuesList bs ∪ Q.freeQueues
  | .ite _ P Q | .par P Q => P.freeQueues ∪ Q.freeQueues
  | .nil | .recCall _ _ _ => ∅

/-- Union of free queues over a list of receive branches. -/
def RecvBranch.freeQueuesList [DecidableEq R] : List (RecvBranch T R L V K) → Finset (R × R)
  | [] => ∅
  | .mk _ _ P :: bs => P.freeQueues ∪ RecvBranch.freeQueuesList bs
end

mutual
/-- Syntactic process well-formedness $\mathrm{wf}(P)$. -/
def Process.WellFormed [DecidableEq R] : Process T R L V K → Prop
  | .nil | .recCall _ _ _ | .queue _ _ _ => True
  | .scope p q P => P.WellFormed ∧ P.freeQueues = {(p, q), (q, p)}
  | .send _ _ _ P | .setTimer _ P | .recDef _ _ _ _ P | .delayGuard _ P | .delay _ P =>
      P.WellFormed ∧ P.freeQueues = ∅
  | .recv _ _ bs => wellFormedBranches bs
  | .par P Q | .ite _ P Q => P.WellFormed ∧ Q.WellFormed
  | .timeout _ _ _ bs Q => wellFormedBranches bs ∧ Q.WellFormed

private def wellFormedBranches [DecidableEq R] : List (RecvBranch T R L V K) → Prop
  | [] => True
  | .mk _ _ P :: bs => (P.WellFormed ∧ P.freeQueues = ∅) ∧ wellFormedBranches bs
end

/-- Channels on which `P` is currently waiting to receive a message ($\mathrm{wait}(P)$). -/
def Process.waitRoles [DecidableEq R] : Process T R L V K → Finset R
  | .recv p _ _ | .timeout p _ _ _ _ => {p}
  | .scope p q Q => Q.waitRoles \ {p, q}
  | .recDef _ _ _ _ Q => Q.waitRoles
  | .par P Q => P.waitRoles ∪ Q.waitRoles
  | .setTimer _ _ | .send _ _ _ _ | .ite _ _ _ | .delayGuard _ _ | .delay _ _
  | .recCall _ _ _ | .nil | .queue _ _ _ => ∅

/-- Endpoints possessing a non-empty inbound channel buffer ($\mathrm{neq}(P)$). -/
def Process.nonEmptyQueueRoles [DecidableEq R] : Process T R L V K → Finset R
  | .queue _ dst buf => if buf = [] then ∅ else {dst}
  | .scope p q Q => Q.nonEmptyQueueRoles \ {p, q}
  | .recDef _ _ _ _ Q => Q.nonEmptyQueueRoles
  | .par P Q => P.nonEmptyQueueRoles ∪ Q.nonEmptyQueueRoles
  | .setTimer _ _ | .send _ _ _ _ | .recv _ _ _ | .timeout _ _ _ _ _ | .ite _ _ _
  | .delayGuard _ _ | .delay _ _ | .recCall _ _ _ | .nil => ∅

private def freeRolesBuffer [DecidableEq R] : ChannelBuffer L V R → Finset R
  | [] => ∅
  | m :: ms => m.payload.freeRoles ∪ freeRolesBuffer ms

mutual
/-- Free endpoint roles occurring in a process. -/
def Process.freeRoles [DecidableEq R] : Process T R L V K → Finset R
  | .setTimer _ P | .delayGuard _ P | .delay _ P => P.freeRoles
  | .send p _ v P => {p} ∪ v.freeRoles ∪ P.freeRoles
  | .recv p _ bs => {p} ∪ freeRolesBranches bs
  | .timeout p _ _ bs Q => {p} ∪ freeRolesBranches bs ∪ Q.freeRoles
  | .ite _ P Q | .par P Q => P.freeRoles ∪ Q.freeRoles
  | .recDef _ _ rP body Q => (body.freeRoles \ rP.toFinset) ∪ Q.freeRoles
  | .recCall _ _ rA => rA.toFinset
  | .scope p q P => P.freeRoles \ {p, q}
  | .nil => ∅
  | .queue src dst buf => {src, dst} ∪ freeRolesBuffer buf

private def freeRolesBranches [DecidableEq R] : List (RecvBranch T R L V K) → Finset R
  | [] => ∅
  | .mk _ binder P :: bs => (P.freeRoles \ binder.freeRoles) ∪ freeRolesBranches bs
end

mutual
/-- Free recursion variables occurring in a process. -/
def Process.freeRecVars [DecidableEq K] : Process T R L V K → Finset K
  | .setTimer _ P | .send _ _ _ P | .delayGuard _ P | .delay _ P | .scope _ _ P => P.freeRecVars
  | .recv _ _ bs => freeRecVarsBranches bs
  | .timeout _ _ _ bs Q => freeRecVarsBranches bs ∪ Q.freeRecVars
  | .ite _ P Q | .par P Q => P.freeRecVars ∪ Q.freeRecVars
  | .recDef X _ _ body Q => (body.freeRecVars ∪ Q.freeRecVars).erase X
  | .recCall X _ _ => {X}
  | .nil | .queue _ _ _ => ∅

private def freeRecVarsBranches [DecidableEq K] : List (RecvBranch T R L V K) → Finset K
  | [] => ∅
  | .mk _ _ P :: bs => P.freeRecVars ∪ freeRecVarsBranches bs
end

section PropLemmas
variable (x : T) (r p q s d : R) (l : L) (v : Payload V R) (e : WaitBound) (k : BoundKind)
  (n t : ℝ≥0) (δ : ClockConstraint T) (X : K) (vP vA : List V) (rP rA : List R)
  (h : ChannelBuffer L V R) (bs : List (RecvBranch T R L V K)) (body P Q : Process T R L V K)

private lemma wfBr_iff [DecidableEq R] :
    ∀ bs : List (RecvBranch T R L V K),
      wellFormedBranches bs ↔ ∀ b ∈ bs, b.cont.WellFormed ∧ b.cont.freeQueues = ∅
  | [] => by simp [wellFormedBranches]
  | .mk _ _ _ :: bs => by simp [wellFormedBranches, wfBr_iff bs]

private lemma frBuf_iff [DecidableEq R] (r : R) :
    ∀ h : ChannelBuffer L V R, r ∈ freeRolesBuffer h ↔ ∃ m ∈ h, r ∈ m.payload.freeRoles
  | [] => by simp [freeRolesBuffer]
  | _ :: ms => by simp [freeRolesBuffer, frBuf_iff r ms]

private lemma frBr_iff [DecidableEq R] (r : R) :
    ∀ bs : List (RecvBranch T R L V K),
      r ∈ freeRolesBranches bs ↔ ∃ b ∈ bs, r ∈ b.cont.freeRoles \ b.binder.freeRoles
  | [] => by simp [freeRolesBranches]
  | .mk _ _ _ :: bs => by simp [freeRolesBranches, frBr_iff r bs]

private lemma fvBr_iff [DecidableEq K] (X : K) :
    ∀ bs : List (RecvBranch T R L V K),
      X ∈ freeRecVarsBranches bs ↔ ∃ b ∈ bs, X ∈ b.cont.freeRecVars
  | [] => by simp [freeRecVarsBranches]
  | .mk _ _ _ :: bs => by simp [freeRecVarsBranches, fvBr_iff X bs]

@[simp] lemma RecvBranch.freeQueuesList_nil [DecidableEq R] :
    freeQueuesList ([] : List (RecvBranch T R L V K)) = ∅ := by rfl

@[simp] lemma RecvBranch.freeQueuesList_cons [DecidableEq R] :
    freeQueuesList (.mk l v P :: bs) = P.freeQueues ∪ freeQueuesList bs := by rfl

@[simp] theorem RecvBranch.mem_freeQueuesList_iff [DecidableEq R] (pq : R × R) :
    ∀ bs : List (RecvBranch T R L V K), pq ∈ freeQueuesList bs ↔ ∃ b ∈ bs, pq ∈ b.cont.freeQueues
  | [] => by simp
  | .mk _ _ _ :: bs => by simp [freeQueuesList_cons, mem_freeQueuesList_iff pq bs]

namespace Process
section RoleEq
variable [DecidableEq R]
@[simp] lemma freeQueues_queue : (queue s d h : Process T R L V K).freeQueues = {(s, d)} := by rfl

@[simp] lemma freeQueues_scope : (scope p q P).freeQueues = P.freeQueues \ {(p, q), (q, p)} :=
  by rfl

@[simp] lemma freeQueues_setTimer : (setTimer x P).freeQueues = P.freeQueues := by rfl

@[simp] lemma freeQueues_send : (send p l v P).freeQueues = P.freeQueues := by rfl

@[simp] lemma freeQueues_recDef : (recDef X vP rP body Q).freeQueues = Q.freeQueues := by rfl

@[simp] lemma freeQueues_delayGuard : (delayGuard δ P).freeQueues = P.freeQueues := by rfl

@[simp] lemma freeQueues_delay : (delay t P).freeQueues = P.freeQueues := by rfl

@[simp] lemma freeQueues_recv : (recv p e bs).freeQueues = RecvBranch.freeQueuesList bs := by rfl

@[simp] lemma freeQueues_timeout :
    (timeout p k n bs Q).freeQueues = RecvBranch.freeQueuesList bs ∪ Q.freeQueues := by rfl

@[simp] lemma freeQueues_ite : (ite δ P Q).freeQueues = P.freeQueues ∪ Q.freeQueues := by rfl

@[simp] lemma freeQueues_par : (par P Q).freeQueues = P.freeQueues ∪ Q.freeQueues := by rfl

@[simp] lemma freeQueues_nil : (nil : Process T R L V K).freeQueues = ∅ := by rfl

@[simp] lemma freeQueues_recCall : (recCall X vA rA : Process T R L V K).freeQueues = ∅ := by rfl

@[simp] lemma wellFormed_nil : (nil : Process T R L V K).WellFormed ↔ True := Iff.rfl

@[simp] lemma wellFormed_recCall : (recCall X vA rA : Process T R L V K).WellFormed ↔ True :=
  Iff.rfl

@[simp] lemma wellFormed_queue : (queue s d h : Process T R L V K).WellFormed ↔ True := Iff.rfl

@[simp] lemma wellFormed_scope :
    (scope p q P).WellFormed ↔ P.WellFormed ∧ P.freeQueues = {(p, q), (q, p)} := Iff.rfl

@[simp] lemma wellFormed_send : (send p l v P).WellFormed ↔ P.WellFormed ∧ P.freeQueues = ∅ :=
  Iff.rfl

@[simp] lemma wellFormed_setTimer : (setTimer x P).WellFormed ↔ P.WellFormed ∧ P.freeQueues = ∅ :=
  Iff.rfl

@[simp] lemma wellFormed_recDef :
    (recDef X vP rP body Q).WellFormed ↔ Q.WellFormed ∧ Q.freeQueues = ∅ := Iff.rfl

@[simp] lemma wellFormed_delayGuard :
    (delayGuard δ P).WellFormed ↔ P.WellFormed ∧ P.freeQueues = ∅ := Iff.rfl

@[simp] lemma wellFormed_delay : (delay t P).WellFormed ↔ P.WellFormed ∧ P.freeQueues = ∅ := Iff.rfl

@[simp] lemma wellFormed_par : (par P Q).WellFormed ↔ P.WellFormed ∧ Q.WellFormed := Iff.rfl

@[simp] lemma wellFormed_ite : (ite δ P Q).WellFormed ↔ P.WellFormed ∧ Q.WellFormed := Iff.rfl

@[simp] theorem wellFormed_recv :
    (recv p e bs).WellFormed ↔ ∀ b ∈ bs, b.cont.WellFormed ∧ b.cont.freeQueues = ∅ := wfBr_iff bs

@[simp] theorem wellFormed_timeout :
    (timeout p k n bs Q).WellFormed ↔
      (∀ b ∈ bs, b.cont.WellFormed ∧ b.cont.freeQueues = ∅) ∧ Q.WellFormed := by
  change wellFormedBranches bs ∧ Q.WellFormed ↔ _; rw [wfBr_iff]

@[simp] lemma waitRoles_recv : (recv p e bs).waitRoles = {p} := by rfl

@[simp] lemma waitRoles_timeout : (timeout p k n bs Q).waitRoles = {p} := by rfl

@[simp] lemma waitRoles_scope : (scope p q Q).waitRoles = Q.waitRoles \ {p, q} := by rfl

@[simp] lemma waitRoles_recDef : (recDef X vP rP body Q).waitRoles = Q.waitRoles := by rfl

@[simp] lemma waitRoles_par : (par P Q).waitRoles = P.waitRoles ∪ Q.waitRoles := by rfl

@[simp] lemma waitRoles_setTimer : (setTimer x P).waitRoles = ∅ := by rfl

@[simp] lemma waitRoles_send : (send p l v P).waitRoles = ∅ := by rfl

@[simp] lemma waitRoles_ite : (ite δ P Q).waitRoles = ∅ := by rfl

@[simp] lemma waitRoles_delayGuard : (delayGuard δ P).waitRoles = ∅ := by rfl

@[simp] lemma waitRoles_delay : (delay t P).waitRoles = ∅ := by rfl

@[simp] lemma waitRoles_recCall : (recCall X vA rA : Process T R L V K).waitRoles = ∅ := by rfl

@[simp] lemma waitRoles_nil : (nil : Process T R L V K).waitRoles = ∅ := by rfl

@[simp] lemma waitRoles_queue : (queue s d h : Process T R L V K).waitRoles = ∅ := by rfl

@[simp] lemma nonEmptyQueueRoles_queue :
    (queue s d h : Process T R L V K).nonEmptyQueueRoles = if h = [] then ∅ else {d} := by rfl

@[simp] lemma nonEmptyQueueRoles_scope :
    (scope p q Q).nonEmptyQueueRoles = Q.nonEmptyQueueRoles \ {p, q} := by rfl

@[simp] lemma nonEmptyQueueRoles_recDef :
    (recDef X vP rP body Q).nonEmptyQueueRoles = Q.nonEmptyQueueRoles := by rfl

@[simp] lemma nonEmptyQueueRoles_par :
    (par P Q).nonEmptyQueueRoles = P.nonEmptyQueueRoles ∪ Q.nonEmptyQueueRoles := by rfl

@[simp] lemma nonEmptyQueueRoles_setTimer : (setTimer x P).nonEmptyQueueRoles = ∅ := by rfl

@[simp] lemma nonEmptyQueueRoles_send : (send p l v P).nonEmptyQueueRoles = ∅ := by rfl

@[simp] lemma nonEmptyQueueRoles_recv : (recv p e bs).nonEmptyQueueRoles = ∅ := by rfl

@[simp] lemma nonEmptyQueueRoles_timeout : (timeout p k n bs Q).nonEmptyQueueRoles = ∅ := by rfl

@[simp] lemma nonEmptyQueueRoles_ite : (ite δ P Q).nonEmptyQueueRoles = ∅ := by rfl

@[simp] lemma nonEmptyQueueRoles_delayGuard : (delayGuard δ P).nonEmptyQueueRoles = ∅ := by rfl

@[simp] lemma nonEmptyQueueRoles_delay : (delay t P).nonEmptyQueueRoles = ∅ := by rfl

@[simp] lemma nonEmptyQueueRoles_recCall :
    (recCall X vA rA : Process T R L V K).nonEmptyQueueRoles = ∅ := by rfl

@[simp] lemma nonEmptyQueueRoles_nil : (nil : Process T R L V K).nonEmptyQueueRoles = ∅ := by rfl

@[simp] lemma freeRoles_nil : (nil : Process T R L V K).freeRoles = ∅ := by rfl

@[simp] lemma freeRoles_par : (par P Q).freeRoles = P.freeRoles ∪ Q.freeRoles := by rfl

@[simp] lemma freeRoles_scope : (scope p q P).freeRoles = P.freeRoles \ {p, q} := by rfl

@[simp] lemma freeRoles_setTimer : (setTimer x P).freeRoles = P.freeRoles := by rfl

@[simp] lemma freeRoles_send : (send p l v P).freeRoles = {p} ∪ v.freeRoles ∪ P.freeRoles := by rfl

@[simp] lemma freeRoles_ite : (ite δ P Q).freeRoles = P.freeRoles ∪ Q.freeRoles := by rfl

@[simp] lemma freeRoles_delayGuard : (delayGuard δ P).freeRoles = P.freeRoles := by rfl

@[simp] lemma freeRoles_delay : (delay t P).freeRoles = P.freeRoles := by rfl

@[simp] lemma freeRoles_recDef :
    (recDef X vP rP body Q).freeRoles = (body.freeRoles \ rP.toFinset) ∪ Q.freeRoles := by rfl

@[simp] lemma freeRoles_recCall :
    (recCall X vA rA : Process T R L V K).freeRoles = rA.toFinset := by rfl

@[simp] theorem mem_freeRoles_recv_iff :
    r ∈ (recv p e bs).freeRoles ↔ r = p ∨ ∃ b ∈ bs, r ∈ b.cont.freeRoles \ b.binder.freeRoles := by
  change r ∈ {p} ∪ freeRolesBranches bs ↔ _; simp [frBr_iff]

@[simp] theorem mem_freeRoles_timeout_iff :
    r ∈ (timeout p k n bs Q).freeRoles ↔
      r = p ∨ (∃ b ∈ bs, r ∈ b.cont.freeRoles \ b.binder.freeRoles) ∨ r ∈ Q.freeRoles := by
  change r ∈ {p} ∪ freeRolesBranches bs ∪ Q.freeRoles ↔ _; simp [frBr_iff]

@[simp] theorem mem_freeRoles_queue_iff :
    r ∈ (queue s d h : Process T R L V K).freeRoles ↔
      r = s ∨ r = d ∨ ∃ m ∈ h, r ∈ m.payload.freeRoles := by
  change r ∈ ({s, d} : Finset R) ∪ freeRolesBuffer h ↔ _; simp [frBuf_iff]
end RoleEq

section RecVarEq
variable [DecidableEq K]
@[simp] lemma freeRecVars_nil : (nil : Process T R L V K).freeRecVars = ∅ := by rfl

@[simp] lemma freeRecVars_queue : (queue s d h : Process T R L V K).freeRecVars = ∅ := by rfl

@[simp] lemma freeRecVars_par : (par P Q).freeRecVars = P.freeRecVars ∪ Q.freeRecVars := by rfl

@[simp] lemma freeRecVars_scope : (scope p q P).freeRecVars = P.freeRecVars := by rfl

@[simp] lemma freeRecVars_recDef :
    (recDef X vP rP body Q).freeRecVars = (body.freeRecVars ∪ Q.freeRecVars).erase X := by rfl

@[simp] lemma freeRecVars_recCall : (recCall X vA rA : Process T R L V K).freeRecVars = {X} :=
  by rfl

@[simp] lemma freeRecVars_setTimer : (setTimer x P).freeRecVars = P.freeRecVars := by rfl

@[simp] lemma freeRecVars_send : (send p l v P).freeRecVars = P.freeRecVars := by rfl

@[simp] lemma freeRecVars_ite : (ite δ P Q).freeRecVars = P.freeRecVars ∪ Q.freeRecVars := by rfl

@[simp] lemma freeRecVars_delayGuard : (delayGuard δ P).freeRecVars = P.freeRecVars := by rfl

@[simp] lemma freeRecVars_delay : (delay t P).freeRecVars = P.freeRecVars := by rfl

@[simp] theorem mem_freeRecVars_recv_iff :
    X ∈ (recv p e bs).freeRecVars ↔ ∃ b ∈ bs, X ∈ b.cont.freeRecVars := fvBr_iff X bs

@[simp] theorem mem_freeRecVars_timeout_iff :
    X ∈ (timeout p k n bs Q).freeRecVars ↔
      (∃ b ∈ bs, X ∈ b.cont.freeRecVars) ∨ X ∈ Q.freeRecVars := by
  change X ∈ freeRecVarsBranches bs ∪ Q.freeRecVars ↔ _; simp [fvBr_iff]
end RecVarEq
end Process
end PropLemmas

/-! ### Partial Time-Passing Function $\Phi_t(P)$ -/

section TimePass

/-- Partial time-passing function $\Phi_t(P)$ advancing a process by $t \in \mathbb{R}_{\ge 0}$
while enforcing receive urgency across parallel components. -/
noncomputable def Process.timePass [DecidableEq R] :
    Process T R L V K → ℝ≥0 → Option (Process T R L V K)
  | .timeout p k n bs Q, t =>
      let _ := Classical.propDecidable ((WaitBound.finite k n).Mem t)
      if (WaitBound.finite k n).Mem t then some (.timeout p k (n - t) bs Q) else Q.timePass (t - n)
  | .recv p .infty bs, _ => some (.recv p .infty bs)
  | .recv p (.finite k n) bs, t =>
      let _ := Classical.propDecidable ((WaitBound.finite k n).Mem t)
      if (WaitBound.finite k n).Mem t then some (.recv p (.finite k (n - t)) bs) else none
  | .delay t' P, t => if t ≤ t' then some (.delay (t' - t) P) else P.timePass (t - t')
  | .par P₁ P₂, t =>
      let _ := Classical.propDecidable
        (Disjoint P₁.waitRoles P₂.nonEmptyQueueRoles ∧
          Disjoint P₂.waitRoles P₁.nonEmptyQueueRoles)
      if Disjoint P₁.waitRoles P₂.nonEmptyQueueRoles ∧
          Disjoint P₂.waitRoles P₁.nonEmptyQueueRoles then
        match P₁.timePass t, P₂.timePass t with
        | some P₁', some P₂' => some (.par P₁' P₂')
        | _, _ => none
      else none
  | .nil, _ => some .nil
  | .queue s d h, _ => some (.queue s d h)
  | .scope p q P, t => (P.timePass t).map (.scope p q)
  | .recDef X vP rP body Q, t => (Q.timePass t).map (.recDef X vP rP body)
  | .send _ _ _ _, _ | .setTimer _ _, _ | .ite _ _ _, _ | .delayGuard _ _, _
  | .recCall _ _ _, _ => none

namespace Process
variable [DecidableEq R] (x : T) (p q s d : R) (l : L) (v : Payload V R) (k : BoundKind)
  (n t t' : ℝ≥0) (δ : ClockConstraint T) (X : K) (vP vA : List V) (rP rA : List R)
  (h : ChannelBuffer L V R) (bs : List (RecvBranch T R L V K)) (body P P₁ P₂ Q : Process T R L V K)

@[simp] lemma timePass_nil : (nil : Process T R L V K).timePass t = some .nil := by rfl

@[simp] lemma timePass_queue :
    (queue s d h : Process T R L V K).timePass t = some (.queue s d h) := by rfl

@[simp] lemma timePass_scope : (scope p q P).timePass t = (P.timePass t).map (.scope p q) := by rfl

@[simp] lemma timePass_recDef :
    (recDef X vP rP body Q).timePass t = (Q.timePass t).map (.recDef X vP rP body) := by rfl

@[simp] lemma timePass_recv_infty : (recv p .infty bs).timePass t = some (.recv p .infty bs) :=
  by rfl

@[simp] lemma timePass_send : (send p l v P).timePass t = none := by rfl

@[simp] lemma timePass_setTimer : (setTimer x P).timePass t = none := by rfl

@[simp] lemma timePass_ite : (ite δ P Q).timePass t = none := by rfl

@[simp] lemma timePass_delayGuard : (delayGuard δ P).timePass t = none := by rfl

@[simp] lemma timePass_recCall : (recCall X vA rA : Process T R L V K).timePass t = none := by rfl

lemma timePass_par :
    (par P₁ P₂).timePass t =
      let _ := Classical.propDecidable
        (Disjoint P₁.waitRoles P₂.nonEmptyQueueRoles ∧
          Disjoint P₂.waitRoles P₁.nonEmptyQueueRoles)
      if Disjoint P₁.waitRoles P₂.nonEmptyQueueRoles ∧
          Disjoint P₂.waitRoles P₁.nonEmptyQueueRoles then
        match P₁.timePass t, P₂.timePass t with
        | some P₁', some P₂' => some (.par P₁' P₂') | _, _ => none
      else none := by rfl

@[simp] lemma timePass_delay_le (hle : t ≤ t') :
    (delay t' P).timePass t = some (.delay (t' - t) P) := by classical simp [timePass, hle]

@[simp] lemma timePass_delay_gt (hgt : t' < t) :
    (delay t' P).timePass t = P.timePass (t - t') := by
  classical simp [timePass, not_le.mpr hgt]

@[simp] lemma timePass_recv_finite_mem (hm : (WaitBound.finite k n).Mem t) :
    (recv p (.finite k n) bs).timePass t = some (.recv p (.finite k (n - t)) bs) := by
  classical simp [timePass, hm]

@[simp] lemma timePass_recv_finite_notMem (hm : ¬ (WaitBound.finite k n).Mem t) :
    (recv p (.finite k n) bs).timePass t = none := by classical simp [timePass, hm]

@[simp] lemma timePass_timeout_mem (hm : (WaitBound.finite k n).Mem t) :
    (timeout p k n bs Q).timePass t = some (.timeout p k (n - t) bs Q) := by
  classical simp [timePass, hm]

@[simp] lemma timePass_timeout_notMem (hm : ¬ (WaitBound.finite k n).Mem t) :
    (timeout p k n bs Q).timePass t = Q.timePass (t - n) := by classical simp [timePass, hm]

/-- If $\Phi_t(P)$ is defined, then $\mathrm{wait}(P) \cap \mathrm{neq}(P) = \emptyset$. -/
theorem disjoint_waitRoles_nonEmptyQueueRoles_of_timePass :
    ∀ {P : Process T R L V K} {t : ℝ≥0},
      (P.timePass t).isSome → Disjoint P.waitRoles P.nonEmptyQueueRoles
  | .nil, _, _ | .queue _ _ _, _, _ | .recv _ _ _, _, _
  | .timeout _ _ _ _ _, _, _ | .delay _ _, _, _ => by simp
  | .send _ _ _ _, _, h | .setTimer _ _, _, h | .ite _ _ _, _, h
  | .delayGuard _ _, _, h | .recCall _ _ _, _, h => by simp at h
  | .scope _ _ P, _, h => by
    simp only [timePass_scope, Option.isSome_map] at h
    exact (disjoint_waitRoles_nonEmptyQueueRoles_of_timePass (P := P) h).mono
      Finset.sdiff_subset Finset.sdiff_subset
  | .recDef _ _ _ _ Q, _, h => by
    simp only [timePass_recDef, Option.isSome_map] at h
    simp only [waitRoles_recDef, nonEmptyQueueRoles_recDef]
    exact disjoint_waitRoles_nonEmptyQueueRoles_of_timePass (P := Q) h
  | .par P₁ P₂, t, h => by
    rw [timePass_par] at h
    split_ifs at h with hcross
    · rcases hcross with ⟨h₁₂, h₂₁⟩
      cases h₁ : P₁.timePass t with
      | none => simp [h₁] at h
      | some P₁' =>
        cases h₂ : P₂.timePass t with
        | none => simp [h₁, h₂] at h
        | some P₂' =>
          have h₁₁ := disjoint_waitRoles_nonEmptyQueueRoles_of_timePass (P := P₁) (t := t)
            (by rw [h₁]; rfl)
          have h₂₂ := disjoint_waitRoles_nonEmptyQueueRoles_of_timePass (P := P₂) (t := t)
            (by rw [h₂]; rfl)
          simp only [waitRoles_par, nonEmptyQueueRoles_par,
            Finset.disjoint_union_left, Finset.disjoint_union_right]
          exact ⟨⟨h₁₁, h₂₁⟩, ⟨h₁₂, h₂₂⟩⟩
    · simp at h
end Process
end TimePass

/-! ### Substitution -/

/-- Simultaneous positional lookup replacing `params` with corresponding `args`. -/
def substLookup {α : Type*} [DecidableEq α] : List α → List α → α → α
  | a :: args, param :: params, x => if x = param then a else substLookup args params x
  | _, _, x => x

@[simp] lemma substLookup_nil_left {α : Type*} [DecidableEq α] (params : List α) (x : α) :
    substLookup [] params x = x := by cases params <;> rfl

@[simp] lemma substLookup_nil_right {α : Type*} [DecidableEq α] (args : List α) (x : α) :
    substLookup args [] x = x := by cases args <;> rfl

@[simp] lemma substLookup_cons {α : Type*} [DecidableEq α] (a : α) (args : List α) (param : α)
    (params : List α) (x : α) :
    substLookup (a :: args) (param :: params) x =
      if x = param then a else substLookup args params x := by rfl

private def payloadMap (σV : V → V) (σR : R → R) : Payload V R → Payload V R
  | .val v => .val (σV v)
  | .role q => .role (σR q)

private def msgMap (σV : V → V) (σR : R → R) (m : BufferMsg L V R) : BufferMsg L V R :=
  ⟨m.label, payloadMap σV σR m.payload⟩

mutual
/-- Simultaneous capture-respecting substitution of values (`σV`) and roles (`σR`) in a process. -/
def Process.substMap [DecidableEq V] [DecidableEq R] (σV : V → V) (σR : R → R) :
    Process T R L V K → Process T R L V K
  | .setTimer x P => .setTimer x (P.substMap σV σR)
  | .send p l v P => .send (σR p) l (payloadMap σV σR v) (P.substMap σV σR)
  | .recv p e bs => .recv (σR p) e (substMapBranches σV σR bs)
  | .timeout p k n bs Q => .timeout (σR p) k n (substMapBranches σV σR bs) (Q.substMap σV σR)
  | .ite δ P Q => .ite δ (P.substMap σV σR) (Q.substMap σV σR)
  | .delayGuard δ P => .delayGuard δ (P.substMap σV σR)
  | .delay t P => .delay t (P.substMap σV σR)
  | .recDef X vP rP body Q =>
      .recDef X vP rP (body.substMap (fun v ↦ if v ∈ vP then v else σV v)
        (fun r ↦ if r ∈ rP then r else σR r)) (Q.substMap σV σR)
  | .recCall X vA rA => .recCall X (vA.map σV) (rA.map σR)
  | .scope p q P => .scope p q (P.substMap σV (fun r ↦ if r = p ∨ r = q then r else σR r))
  | .par P Q => .par (P.substMap σV σR) (Q.substMap σV σR)
  | .nil => .nil
  | .queue s d h => .queue (σR s) (σR d) (h.map (msgMap σV σR))

private def substMapBranches [DecidableEq V] [DecidableEq R] (σV : V → V) (σR : R → R) :
    List (RecvBranch T R L V K) → List (RecvBranch T R L V K)
  | [] => []
  | .mk l (.val x) P :: bs =>
      .mk l (.val x) (P.substMap (Function.update σV x x) σR) :: substMapBranches σV σR bs
  | .mk l (.role q) P :: bs =>
      .mk l (.role q) (P.substMap σV (Function.update σR q q)) :: substMapBranches σV σR bs
end

namespace Process
section SubstAPI
variable [DecidableEq V] [DecidableEq R] (σV : V → V) (σR : R → R) (vNew vOld : V) (rNew rOld : R)
  (x : T) (p q s d : R) (t : ℝ≥0) (δ : ClockConstraint T) (X : K) (vP vA : List V)
  (rP rA : List R) (h : ChannelBuffer L V R) (body P Q : Process T R L V K)

@[simp] lemma substMap_nil : (nil : Process T R L V K).substMap σV σR = .nil := by rfl

@[simp] lemma substMap_par :
    (par P Q).substMap σV σR = .par (P.substMap σV σR) (Q.substMap σV σR) := by rfl

@[simp] lemma substMap_delay : (delay t P).substMap σV σR = .delay t (P.substMap σV σR) := by rfl

@[simp] lemma substMap_delayGuard :
    (delayGuard δ P).substMap σV σR = .delayGuard δ (P.substMap σV σR) := by rfl

@[simp] lemma substMap_setTimer :
    (setTimer x P).substMap σV σR = .setTimer x (P.substMap σV σR) := by rfl

@[simp] lemma substMap_ite :
    (ite δ P Q).substMap σV σR = .ite δ (P.substMap σV σR) (Q.substMap σV σR) := by rfl

@[simp] lemma substMap_recCall :
    (recCall X vA rA : Process T R L V K).substMap σV σR = .recCall X (vA.map σV) (rA.map σR) :=
  by rfl

@[simp] lemma substMap_scope :
    (scope p q P).substMap σV σR =
      .scope p q (P.substMap σV (fun r ↦ if r = p ∨ r = q then r else σR r)) := by rfl

@[simp] lemma substMap_recDef :
    (recDef X vP rP body Q).substMap σV σR =
      .recDef X vP rP (body.substMap (fun v ↦ if v ∈ vP then v else σV v)
        (fun r ↦ if r ∈ rP then r else σR r)) (Q.substMap σV σR) := by rfl

/-- Substitute value `vNew` for free occurrences of `vOld` in a process. -/
def substVal (vNew vOld : V) (P : Process T R L V K) : Process T R L V K :=
  P.substMap (Function.update id vOld vNew) id

lemma substVal_def : P.substVal vNew vOld = P.substMap (Function.update id vOld vNew) id := by rfl

@[simp] lemma substVal_nil : (nil : Process T R L V K).substVal vNew vOld = .nil := by rfl

@[simp] lemma substVal_par :
    (par P Q).substVal vNew vOld = .par (P.substVal vNew vOld) (Q.substVal vNew vOld) := by rfl

@[simp] lemma substVal_delay : (delay t P).substVal vNew vOld = .delay t (P.substVal vNew vOld) :=
  by rfl

@[simp] lemma substVal_queue :
    (queue s d h : Process T R L V K).substVal vNew vOld =
      .queue s d (h.map (BufferMsg.substVal vNew vOld)) := by
  change queue s d (h.map (msgMap (Function.update id vOld vNew) id)) = _
  congr 1; refine List.map_congr_left fun ⟨l, pl⟩ _ ↦ ?_
  cases pl with
  | val u => simp [msgMap, payloadMap, Function.update_apply]; split_ifs <;> rfl
  | role r => rfl

/-- Substitute role `rNew` for free occurrences of `rOld` in a process. -/
def substRole (rNew rOld : R) (P : Process T R L V K) : Process T R L V K :=
  P.substMap id (Function.update id rOld rNew)

lemma substRole_def : P.substRole rNew rOld = P.substMap id (Function.update id rOld rNew) := by rfl

@[simp] lemma substRole_nil : (nil : Process T R L V K).substRole rNew rOld = .nil := by rfl

@[simp] lemma substRole_par :
    (par P Q).substRole rNew rOld = .par (P.substRole rNew rOld) (Q.substRole rNew rOld) := by rfl

@[simp] lemma substRole_delay :
    (delay t P).substRole rNew rOld = .delay t (P.substRole rNew rOld) := by rfl

@[simp] lemma substRole_queue :
    (queue s d h : Process T R L V K).substRole rNew rOld =
      .queue (if s = rOld then rNew else s) (if d = rOld then rNew else d)
        (h.map (BufferMsg.substRole rNew rOld)) := by
  change queue (Function.update id rOld rNew s) (Function.update id rOld rNew d)
    (h.map (msgMap id (Function.update id rOld rNew))) = _
  simp only [Function.update_apply, id_eq]; congr 1
  refine List.map_congr_left fun ⟨l, pl⟩ _ ↦ ?_
  cases pl with
  | val u => rfl
  | role r => simp [msgMap, payloadMap, Function.update_apply]; split_ifs <;> rfl

/-- Substitute a received payload `vNew` for a receive-branch `binder` in `P`. -/
def substPayload (vNew binder : Payload V R) (P : Process T R L V K) : Process T R L V K :=
  match vNew, binder with
  | .val v, .val x => P.substVal v x
  | .role r, .role q => P.substRole r q
  | _, _ => P

@[simp] lemma substPayload_val :
    P.substPayload (.val vNew) (.val vOld) = P.substVal vNew vOld := by rfl

@[simp] lemma substPayload_role :
    P.substPayload (.role rNew) (.role rOld) = P.substRole rNew rOld := by rfl

@[simp] lemma substPayload_val_role : P.substPayload (.val vNew) (.role q) = P := by rfl

@[simp] lemma substPayload_role_val : P.substPayload (.role rNew) (.val vOld) = P := by rfl

/-- Simultaneous list substitution $P[\vec{v}; \vec{r} / \vec{v}'; \vec{r}']$. -/
def substLists (vArgs vParams : List V) (rArgs rParams : List R) (P : Process T R L V K) :
    Process T R L V K := P.substMap (substLookup vArgs vParams) (substLookup rArgs rParams)

lemma substLists_def :
    P.substLists vA vP rA rP = P.substMap (substLookup vA vP) (substLookup rA rP) := by rfl

@[simp] lemma substLists_nil :
    (nil : Process T R L V K).substLists vA vP rA rP = .nil := by rfl

@[simp] lemma substLists_par :
    (par P Q).substLists vA vP rA rP =
      .par (P.substLists vA vP rA rP) (Q.substLists vA vP rA rP) := by rfl

@[simp] lemma substLists_delay :
    (delay t P).substLists vA vP rA rP = .delay t (P.substLists vA vP rA rP) := by rfl

@[simp] lemma substLists_queue :
    (queue s d h : Process T R L V K).substLists vA vP rA rP =
      .queue (substLookup rA rP s) (substLookup rA rP d)
        (h.map fun m ↦ ⟨m.label, match m.payload with
          | .val u => .val (substLookup vA vP u)
          | .role r => .role (substLookup rA rP r)⟩) := by
  change queue (substLookup rA rP s) (substLookup rA rP d)
    (h.map (msgMap (substLookup vA vP) (substLookup rA rP))) = _
  refine congrArg _ (List.map_congr_left fun ⟨l, pl⟩ _ ↦ ?_)
  cases pl <;> rfl
end SubstAPI
end Process

/-! ### Structural Congruence and Process Reduction -/

/-- Structural congruence $P \equiv Q$ on timed session processes. -/
inductive StructCong [DecidableEq R] [DecidableEq K] : Process T R L V K → Process T R L V K → Prop
  | refl (P : Process T R L V K) : StructCong P P
  | symm {P Q : Process T R L V K} : StructCong P Q → StructCong Q P
  | trans {P Q R' : Process T R L V K} : StructCong P Q → StructCong Q R' → StructCong P R'
  | par_cong {P₁ P₂ Q₁ Q₂ : Process T R L V K} :
      StructCong P₁ P₂ → StructCong Q₁ Q₂ → StructCong (.par P₁ Q₁) (.par P₂ Q₂)
  | scope_cong {p q : R} {P Q : Process T R L V K} :
      StructCong P Q → StructCong (.scope p q P) (.scope p q Q)
  | recDef_cong {X : K} {vP : List V} {rP : List R} {body Q₁ Q₂ : Process T R L V K} :
      StructCong Q₁ Q₂ → StructCong (.recDef X vP rP body Q₁) (.recDef X vP rP body Q₂)
  | par_comm (P Q : Process T R L V K) : StructCong (.par P Q) (.par Q P)
  | par_assoc (P Q R' : Process T R L V K) : StructCong (.par (.par P Q) R') (.par P (.par Q R'))
  | par_nil (P : Process T R L V K) : StructCong (.par P .nil) P
  | delay_zero (P : Process T R L V K) : StructCong (.delay 0 P) P
  | scope_swap (p q : R) (P : Process T R L V K) : StructCong (.scope p q P) (.scope q p P)
  | scope_nil (p q : R) : StructCong (.scope p q .nil : Process T R L V K) .nil
  | scope_par {p q : R} {P Q : Process T R L V K} :
      p ∉ Q.freeRoles → q ∉ Q.freeRoles → StructCong (.par (.scope p q P) Q) (.scope p q (.par P Q))
  | scope_comm (p₁ q₁ p₂ q₂ : R) (P : Process T R L V K) :
      StructCong (.scope p₁ q₁ (.scope p₂ q₂ P)) (.scope p₂ q₂ (.scope p₁ q₁ P))
  | recDef_nil (X : K) (vP : List V) (rP : List R) (body : Process T R L V K) :
      StructCong (.recDef X vP rP body .nil) .nil
  | recDef_par {X : K} {vP : List V} {rP : List R} {body P Q : Process T R L V K} :
      X ∉ Q.freeRecVars →
      StructCong (.par (.recDef X vP rP body P) Q) (.recDef X vP rP body (.par P Q))
  | recDef_scope (X : K) (vP : List V) (rP : List R) (body : Process T R L V K) (p q : R)
      (Q : Process T R L V K) :
      StructCong (.scope p q (.recDef X vP rP body Q)) (.recDef X vP rP body (.scope p q Q))

end ProcessTheory

/-- A runtime process configuration $(\theta, P)$ pairing a timer environment with a process. -/
structure ProcessConfig (Timer : Type u) (Role : Type r) (Label : Type v) (Val : Type w)
    (RecVar : Type p) : Type (max u r v w p) where
  /-- Active timer environment $\theta$. -/
  timers : TimerEnv Timer
  /-- Running timed session process $P$. -/
  proc : Process Timer Role Label Val RecVar

section Reduction
variable {T : Type u} {R : Type r} {L : Type v} {V : Type w} {K : Type p}

/-- Instantaneous process reduction $(\theta, P) \to (\theta', P')$. -/
inductive InstStep [DecidableEq T] [DecidableEq R] [DecidableEq V] [DecidableEq K] :
    ProcessConfig T R L V K → ProcessConfig T R L V K → Prop
  | setTimer (θ : TimerEnv T) (x : T) (P : Process T R L V K) :
      InstStep ⟨θ, .setTimer x P⟩ ⟨θ.reset x, P⟩
  | ifTrue {θ : TimerEnv T} {δ : ClockConstraint T} {P Q : Process T R L V K} :
      θ.Satisfies δ → InstStep ⟨θ, .ite δ P Q⟩ ⟨θ, P⟩
  | ifFalse {θ : TimerEnv T} {δ : ClockConstraint T} {P Q : Process T R L V K} :
      ¬ θ.Satisfies δ → InstStep ⟨θ, .ite δ P Q⟩ ⟨θ, Q⟩
  | send (θ : TimerEnv T) (p q : R) (l : L) (v : Payload V R) (P : Process T R L V K)
      (h : ChannelBuffer L V R) :
      InstStep ⟨θ, .par (.send p l v P) (.queue p q h)⟩ ⟨θ, .par P (.queue p q (h ++ [⟨l, v⟩]))⟩
  | recv {θ : TimerEnv T} {p q : R} {e : WaitBound} {branches : List (RecvBranch T R L V K)}
      {b : RecvBranch T R L V K} {msg : BufferMsg L V R} {h : ChannelBuffer L V R} :
      b ∈ branches → b.label = msg.label →
      InstStep ⟨θ, .par (.recv p e branches) (.queue q p (msg :: h))⟩
        ⟨θ, .par (b.cont.substPayload msg.payload b.binder) (.queue q p h)⟩
  | recvTimeout {θ : TimerEnv T} {p q : R} {k : BoundKind} {n : ℝ≥0}
      {branches : List (RecvBranch T R L V K)} {b : RecvBranch T R L V K}
      {Q : Process T R L V K} {msg : BufferMsg L V R} {h : ChannelBuffer L V R} :
      b ∈ branches → b.label = msg.label →
      InstStep ⟨θ, .par (.timeout p k n branches Q) (.queue q p (msg :: h))⟩
        ⟨θ, .par (b.cont.substPayload msg.payload b.binder) (.queue q p h)⟩
  | det {θ : TimerEnv T} {δ : ClockConstraint T} {t : ℝ≥0} {P : Process T R L V K} :
      δ.Satisfies (ClockValuation.const t) → InstStep ⟨θ, .delayGuard δ P⟩ ⟨θ, .delay t P⟩
  | scope {θ θ' : TimerEnv T} {p q : R} {P P' : Process T R L V K} :
      InstStep ⟨θ, P⟩ ⟨θ', P'⟩ → InstStep ⟨θ, .scope p q P⟩ ⟨θ', .scope p q P'⟩
  | parL {θ₁ θ₁' θ₂ : TimerEnv T} {P P' Q : Process T R L V K} :
      TimerEnv.Disjoint θ₁ θ₂ → TimerEnv.Disjoint θ₁' θ₂ → InstStep ⟨θ₁, P⟩ ⟨θ₁', P'⟩ →
      InstStep ⟨TimerEnv.union θ₁ θ₂, .par P Q⟩ ⟨TimerEnv.union θ₁' θ₂, .par P' Q⟩
  | parR {θ₁ θ₂ θ₂' : TimerEnv T} {P Q Q' : Process T R L V K} :
      TimerEnv.Disjoint θ₁ θ₂ → TimerEnv.Disjoint θ₁ θ₂' → InstStep ⟨θ₂, Q⟩ ⟨θ₂', Q'⟩ →
      InstStep ⟨TimerEnv.union θ₁ θ₂, .par P Q⟩ ⟨TimerEnv.union θ₁ θ₂', .par P Q'⟩
  | recDef {θ θ' : TimerEnv T} {X : K} {vP : List V} {rP : List R} {body Q Q' : Process T R L V K} :
      InstStep ⟨θ, Q⟩ ⟨θ', Q'⟩ →
      InstStep ⟨θ, .recDef X vP rP body Q⟩ ⟨θ', .recDef X vP rP body Q'⟩
  | call (θ : TimerEnv T) (X : K) (vP vA : List V) (rP rA : List R) (body Q : Process T R L V K) :
      InstStep ⟨θ, .recDef X vP rP body (.par (.recCall X vA rA) Q)⟩
        ⟨θ, .recDef X vP rP body (.par (body.substLists vA vP rA rP) Q)⟩
  | str {θ θ' : TimerEnv T} {P P' Q Q' : Process T R L V K} :
      StructCong P P' → InstStep ⟨θ, P'⟩ ⟨θ', Q'⟩ → StructCong Q Q' → InstStep ⟨θ, P⟩ ⟨θ', Q⟩

/-- Time-passing process reduction $(\theta, P) \rightsquigarrow (\theta', P')$. -/
inductive DelayStep [DecidableEq R] [DecidableEq K] :
    ProcessConfig T R L V K → ProcessConfig T R L V K → Prop
  | delay {θ : TimerEnv T} {P P' : Process T R L V K} {t : ℝ≥0} :
      P.timePass t = some P' → DelayStep ⟨θ, P⟩ ⟨θ.delay t, P'⟩
  | str {θ θ' : TimerEnv T} {P P' Q Q' : Process T R L V K} :
      StructCong P P' → DelayStep ⟨θ, P'⟩ ⟨θ', Q'⟩ → StructCong Q Q' → DelayStep ⟨θ, P⟩ ⟨θ', Q⟩

variable [DecidableEq T] [DecidableEq R] [DecidableEq V] [DecidableEq K]

/-- Combined process reduction: either an instantaneous step or a time-passing step. -/
def ProcStep (c₁ c₂ : ProcessConfig T R L V K) : Prop := InstStep c₁ c₂ ∨ DelayStep c₁ c₂

lemma procStep_def (c₁ c₂ : ProcessConfig T R L V K) :
    ProcStep c₁ c₂ = (InstStep c₁ c₂ ∨ DelayStep c₁ c₂) := by rfl

lemma procStep_iff {c₁ c₂ : ProcessConfig T R L V K} :
    ProcStep c₁ c₂ ↔ InstStep c₁ c₂ ∨ DelayStep c₁ c₂ := Iff.rfl

/-- Multi-step reachability on process configurations. -/
def ProcReach : ProcessConfig T R L V K → ProcessConfig T R L V K → Prop :=
  Relation.ReflTransGen ProcStep

lemma procReach_def :
    (ProcReach : ProcessConfig T R L V K → ProcessConfig T R L V K → Prop) =
      Relation.ReflTransGen ProcStep := by rfl

lemma procReach_refl (c : ProcessConfig T R L V K) : ProcReach c c := Relation.ReflTransGen.refl

lemma procReach_step {c₁ c₂ : ProcessConfig T R L V K} (h : ProcStep c₁ c₂) : ProcReach c₁ c₂ :=
  Relation.ReflTransGen.single h

lemma procReach_trans {c₁ c₂ c₃ : ProcessConfig T R L V K}
    (h₁₂ : ProcReach c₁ c₂) (h₂₃ : ProcReach c₂ c₃) : ProcReach c₁ c₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

end Reduction

end TimedSession
