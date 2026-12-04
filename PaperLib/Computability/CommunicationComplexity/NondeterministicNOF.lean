module

public import PaperLib.Computability.CommunicationComplexity.NumberOnForehead

/-!
# Nondeterministic Number-on-the-Forehead Communication Complexity

This module extends the deterministic $k$-player Number-on-the-Forehead (NOF) communication
model of `PaperLib.Computability.CommunicationComplexity.NumberOnForehead` with
nondeterministic NOF protocols, their cylinder-intersection cover characterization, deterministic
simulation, and the sharp two-player equality lower bound:

1. **Nondeterministic NOF protocols and cylinder-intersection covers**: `NondetNOFProtocol X c`
   models a $c$-bit $k$-player nondeterministic NOF protocol in which all players observe a
   shared $c$-bit guessed transcript $\tau \in \{0, 1\}^c$ and player $i$ accepts or rejects based
   on $((x_j)_{j \ne i}, \tau)$; the input $x$ is accepted iff some $\tau$ is accepted by all $k$
   players. Every transcript acceptance fiber is a cylinder intersection
   (`NondetNOFProtocol.isCylinderIntersection_acceptFiber`), giving an exact characterization of
   $c$-bit nondeterministic NOF complexity as coverability of $f^{-1}(\mathrm{true})$ by $2^c$
   cylinder intersections (`hasNondetNOFComplexity_iff_exists_cylinderIntersections_cover`). For
   $k > 0$, every deterministic NOF protocol embeds into a nondeterministic NOF protocol of the
   same cost (`NOFProtocol.toNondetNOFProtocol`, `nondetNOFComplexity_le_nofComplexity`).
2. **Nondeterministic two-player equality lower bound**: every cylinder intersection contained in
   the diagonal $\{x : \mathrm{Fin}\,2 \to \alpha \mid x_0 = x_1\}$ is a subsingleton, so any
   $c$-bit nondeterministic NOF protocol computing two-player equality on a finite alphabet
   $\alpha$ satisfies $|\alpha| \le 2^c$
   (`card_le_two_pow_of_hasNondetNOFComplexity_two_player_eq`), yielding the exact complexity
   $N_2(\mathrm{EQ}_n) = n$ (`nondetNOFComplexity_two_player_eq_bitstring`).

## Main declarations

- `CommunicationComplexity.NondetNOFProtocol`,
  `CommunicationComplexity.NondetNOFProtocol.AcceptsOn`,
  `CommunicationComplexity.NondetNOFProtocol.Accepts`,
  `CommunicationComplexity.NondetNOFProtocol.Computes`,
  `CommunicationComplexity.NondetNOFProtocol.acceptFiber`,
  `CommunicationComplexity.NondetNOFProtocol.isCylinderIntersection_acceptFiber`,
  `CommunicationComplexity.NondetNOFProtocol.support_eq_iUnion_acceptFiber`,
  `CommunicationComplexity.HasNondetNOFComplexity`,
  `CommunicationComplexity.nondetNOFComplexity`,
  `CommunicationComplexity.exists_cylinderIntersections_cover_of_hasNondetNOFComplexity`,
  `CommunicationComplexity.hasNondetNOFComplexity_iff_exists_cylinderIntersections_cover`,
  `CommunicationComplexity.NOFProtocol.toNondetNOFProtocol`,
  `CommunicationComplexity.NOFProtocol.computes_toNondetNOFProtocol`,
  `CommunicationComplexity.hasNondetNOFComplexity_of_hasNOFComplexity`,
  `CommunicationComplexity.nondetNOFComplexity_le_nofComplexity`: nondeterministic NOF protocols,
  cylinder-intersection cover characterization, and deterministic-to-nondeterministic simulation.
- `CommunicationComplexity.card_le_two_pow_of_hasNondetNOFComplexity_two_player_eq`,
  `CommunicationComplexity.nondetNOFComplexity_two_player_eq_bitstring`: nondeterministic
  two-player equality lower bound and exact complexity on $n$-bit strings.
-/

@[expose] public section

namespace CommunicationComplexity

/-- A $c$-bit nondeterministic $k$-player Number-on-the-Forehead (NOF) protocol on input domains
`X : Fin k → Type*`. Given a guessed $c$-bit transcript `τ : Fin c → Bool`, player `i` evaluates
`accept i (fun j _ ↦ x j) τ : Bool` using all inputs except `x i`; the input profile `x` is
accepted iff every player outputs `true` for some `τ`. -/
@[ext] structure NondetNOFProtocol {k : ℕ} (X : Fin k → Type*) (c : ℕ) where
  /-- Local acceptance predicate of player `i` given `(x j)_{j ≠ i}` and guessed transcript `τ`. -/
  accept : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → (Fin c → Bool) → Bool

end CommunicationComplexity

end

public section

namespace CommunicationComplexity

/-! ### Nondeterministic NOF Protocols and Cylinder-Intersection Covers -/

section NondetNOF

variable {k c : ℕ} {X : Fin k → Type*}

/-- `P.AcceptsOn x τ` holds when every player accepts input profile `x` on transcript `τ`. -/
def NondetNOFProtocol.AcceptsOn (P : NondetNOFProtocol X c) (x : ∀ j : Fin k, X j)
    (τ : Fin c → Bool) : Prop :=
  ∀ i : Fin k, P.accept i (fun j _ ↦ x j) τ = true

/-- Definitional equality unfolding `NondetNOFProtocol.AcceptsOn`. -/
lemma NondetNOFProtocol.acceptsOn_def (P : NondetNOFProtocol X c) (x : ∀ j : Fin k, X j)
    (τ : Fin c → Bool) :
    P.AcceptsOn x τ = ∀ i : Fin k, P.accept i (fun j _ ↦ x j) τ = true := by
  unfold NondetNOFProtocol.AcceptsOn; rfl

/-- Characterization of `NondetNOFProtocol.AcceptsOn` by playerwise acceptance. -/
@[simp, grind =] lemma NondetNOFProtocol.acceptsOn_iff {P : NondetNOFProtocol X c}
    {x : ∀ j : Fin k, X j} {τ : Fin c → Bool} :
    P.AcceptsOn x τ ↔ ∀ i : Fin k, P.accept i (fun j _ ↦ x j) τ = true := by
  rw [NondetNOFProtocol.acceptsOn_def]

/-- `P.Accepts x` holds when there exists a $c$-bit transcript `τ` accepted by all players on
`x`. -/
def NondetNOFProtocol.Accepts (P : NondetNOFProtocol X c) (x : ∀ j : Fin k, X j) : Prop :=
  ∃ τ : Fin c → Bool, P.AcceptsOn x τ

/-- Definitional equality unfolding `NondetNOFProtocol.Accepts`. -/
lemma NondetNOFProtocol.accepts_def (P : NondetNOFProtocol X c) (x : ∀ j : Fin k, X j) :
    P.Accepts x = ∃ τ : Fin c → Bool, P.AcceptsOn x τ := by
  unfold NondetNOFProtocol.Accepts; rfl

/-- Characterization of `NondetNOFProtocol.Accepts` by existence of an accepting transcript. -/
@[simp, grind =] lemma NondetNOFProtocol.accepts_iff {P : NondetNOFProtocol X c}
    {x : ∀ j : Fin k, X j} :
    P.Accepts x ↔ ∃ τ : Fin c → Bool, P.AcceptsOn x τ := by
  rw [NondetNOFProtocol.accepts_def]

/-- A nondeterministic NOF protocol `P` computes `f : (∀ j, X j) → Bool` if `P.Accepts x` holds
if and only if `f x = true` for every input profile `x`. -/
def NondetNOFProtocol.Computes (P : NondetNOFProtocol X c) (f : (∀ j : Fin k, X j) → Bool) :
    Prop :=
  ∀ x, P.Accepts x ↔ f x = true

/-- Definitional equality unfolding `NondetNOFProtocol.Computes`. -/
lemma NondetNOFProtocol.computes_def (P : NondetNOFProtocol X c)
    (f : (∀ j : Fin k, X j) → Bool) :
    P.Computes f = ∀ x, P.Accepts x ↔ f x = true := by
  unfold NondetNOFProtocol.Computes; rfl

/-- Characterization of `NondetNOFProtocol.Computes` by pointwise acceptance equivalence. -/
@[simp, grind =] lemma NondetNOFProtocol.computes_iff {P : NondetNOFProtocol X c}
    {f : (∀ j : Fin k, X j) → Bool} :
    P.Computes f ↔ ∀ x, P.Accepts x ↔ f x = true := by
  rw [NondetNOFProtocol.computes_def]

/-- The acceptance fiber of transcript `τ` in `P`: all input profiles `x` accepted on `τ`. -/
def NondetNOFProtocol.acceptFiber (P : NondetNOFProtocol X c) (τ : Fin c → Bool) :
    Set (∀ j : Fin k, X j) :=
  {x | P.AcceptsOn x τ}

/-- Definitional equality unfolding `NondetNOFProtocol.acceptFiber`. -/
lemma NondetNOFProtocol.acceptFiber_def (P : NondetNOFProtocol X c) (τ : Fin c → Bool) :
    P.acceptFiber τ = {x | P.AcceptsOn x τ} := by
  unfold NondetNOFProtocol.acceptFiber; rfl

/-- Membership characterization for `NondetNOFProtocol.acceptFiber`. -/
@[simp, grind =] lemma NondetNOFProtocol.mem_acceptFiber (P : NondetNOFProtocol X c)
    (τ : Fin c → Bool) (x : ∀ j : Fin k, X j) :
    x ∈ P.acceptFiber τ ↔ P.AcceptsOn x τ := by
  rw [NondetNOFProtocol.acceptFiber_def, Set.mem_ofPred_eq]

/-- Every transcript acceptance fiber of a nondeterministic NOF protocol is a cylinder
intersection. -/
theorem NondetNOFProtocol.isCylinderIntersection_acceptFiber (P : NondetNOFProtocol X c)
    (τ : Fin c → Bool) : IsCylinderIntersection (P.acceptFiber τ) := by
  refine ⟨fun i ↦ {x | P.accept i (fun j _ ↦ x j) τ = true}, fun i x y hxy hx ↦ ?_, ?_⟩
  · have harg : (fun (j : Fin k) (_ : j ≠ i) ↦ x j) = (fun (j : Fin k) (_ : j ≠ i) ↦ y j) := by
      funext j hji
      exact hxy j hji
    simpa only [Set.mem_ofPred_eq, ← harg] using hx
  · ext x
    simp only [NondetNOFProtocol.mem_acceptFiber, NondetNOFProtocol.acceptsOn_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]

/-- If `P` computes `f`, the `true`-support of `f` equals the union of the $2^c$ transcript
acceptance fibers of `P`. -/
theorem NondetNOFProtocol.support_eq_iUnion_acceptFiber {P : NondetNOFProtocol X c}
    {f : (∀ j : Fin k, X j) → Bool} (hP : P.Computes f) :
    {x | f x = true} = ⋃ τ : Fin c → Bool, P.acceptFiber τ := by
  ext x
  simp only [Set.mem_ofPred_eq, ← hP x, NondetNOFProtocol.accepts_iff, Set.mem_iUnion,
    NondetNOFProtocol.mem_acceptFiber]

/-- Predicate asserting that `f` admits a $c$-bit nondeterministic $k$-player NOF protocol. -/
def HasNondetNOFComplexity (f : (∀ j : Fin k, X j) → Bool) (c : ℕ) : Prop :=
  ∃ P : NondetNOFProtocol X c, P.Computes f

/-- Definitional equality unfolding `HasNondetNOFComplexity`. -/
lemma hasNondetNOFComplexity_def (f : (∀ j : Fin k, X j) → Bool) (c : ℕ) :
    HasNondetNOFComplexity f c = ∃ P : NondetNOFProtocol X c, P.Computes f := by
  unfold HasNondetNOFComplexity; rfl

/-- Characterization of `HasNondetNOFComplexity` by existence of a computing protocol. -/
@[simp, grind =] lemma hasNondetNOFComplexity_iff {f : (∀ j : Fin k, X j) → Bool} {c : ℕ} :
    HasNondetNOFComplexity f c ↔ ∃ P : NondetNOFProtocol X c, P.Computes f := by
  rw [hasNondetNOFComplexity_def]

/-- Nondeterministic $k$-player NOF communication complexity $N_k(f)$, defined as the infimum of
bit counts `c` admitting a $c$-bit nondeterministic NOF protocol computing `f`. -/
noncomputable def nondetNOFComplexity (f : (∀ j : Fin k, X j) → Bool) : ℕ :=
  sInf {c : ℕ | HasNondetNOFComplexity f c}

/-- Definitional equality unfolding `nondetNOFComplexity`. -/
lemma nondetNOFComplexity_def (f : (∀ j : Fin k, X j) → Bool) :
    nondetNOFComplexity f = sInf {c : ℕ | HasNondetNOFComplexity f c} := by
  unfold nondetNOFComplexity; rfl

/-- Any $c$-bit nondeterministic NOF protocol computing `f` yields `nondetNOFComplexity f ≤ c`. -/
lemma nondetNOFComplexity_le_of_computes {P : NondetNOFProtocol X c}
    {f : (∀ j : Fin k, X j) → Bool} (hP : P.Computes f) :
    nondetNOFComplexity f ≤ c := by
  rw [nondetNOFComplexity_def]
  exact Nat.sInf_le ⟨P, hP⟩

/-- If `f` admits some nondeterministic NOF protocol and no protocol of cost `< b` computes `f`,
then `b ≤ nondetNOFComplexity f`. -/
lemma le_nondetNOFComplexity_of_forall_not_computes {f : (∀ j : Fin k, X j) → Bool} {b c₀ : ℕ}
    (hEx : HasNondetNOFComplexity f c₀) (hLow : ∀ c < b, ¬ HasNondetNOFComplexity f c) :
    b ≤ nondetNOFComplexity f := by
  rw [nondetNOFComplexity_def]
  refine le_csInf ⟨c₀, hEx⟩ fun c hc ↦ ?_
  by_contra hlt
  exact hLow c (Nat.lt_of_not_ge hlt) hc

/-- Every function with $c$-bit nondeterministic NOF complexity has its `true`-support covered by
$2^c$ cylinder intersections indexed by `Fin c → Bool`. -/
theorem exists_cylinderIntersections_cover_of_hasNondetNOFComplexity
    {f : (∀ j : Fin k, X j) → Bool} {c : ℕ} (hf : HasNondetNOFComplexity f c) :
    ∃ F : (Fin c → Bool) → Set (∀ j : Fin k, X j),
      (∀ τ, IsCylinderIntersection (F τ)) ∧ {x | f x = true} = ⋃ τ, F τ := by
  rcases hf with ⟨P, hP⟩
  exact ⟨P.acceptFiber, P.isCylinderIntersection_acceptFiber, P.support_eq_iUnion_acceptFiber hP⟩

/-- **Cylinder-Intersection Cover Characterization of Nondeterministic NOF Complexity**:
`HasNondetNOFComplexity f c` holds if and only if `{x | f x = true}` is a union of $2^c$ cylinder
intersections indexed by `Fin c → Bool`. -/
theorem hasNondetNOFComplexity_iff_exists_cylinderIntersections_cover
    {f : (∀ j : Fin k, X j) → Bool} {c : ℕ} :
    HasNondetNOFComplexity f c ↔
      ∃ F : (Fin c → Bool) → Set (∀ j : Fin k, X j),
        (∀ τ, IsCylinderIntersection (F τ)) ∧ {x | f x = true} = ⋃ τ, F τ := by
  constructor
  · exact exists_cylinderIntersections_cover_of_hasNondetNOFComplexity
  · rintro ⟨F, hF, hcov⟩
    classical
    choose C hC hFeq using hF
    let P : NondetNOFProtocol X c :=
      { accept := fun i others τ ↦
          decide (∃ x : ∀ j : Fin k, X j, (∀ j (hji : j ≠ i), x j = others j hji) ∧ x ∈ C τ i) }
    refine ⟨P, fun x₀ ↦ ?_⟩
    have hacc : ∀ (τ : Fin c → Bool) (i : Fin k),
        P.accept i (fun j _ ↦ x₀ j) τ = true ↔ x₀ ∈ C τ i := by
      intro τ i
      simp only [P, decide_eq_true_eq]
      constructor
      · rintro ⟨x, hx, hxC⟩
        exact hC τ i hx hxC
      · intro hx₀
        exact ⟨x₀, fun _ _ ↦ rfl, hx₀⟩
    have hfiber : ∀ τ : Fin c → Bool, P.AcceptsOn x₀ τ ↔ x₀ ∈ F τ := by
      intro τ
      rw [NondetNOFProtocol.acceptsOn_iff, hFeq τ, Set.mem_iInter]
      exact forall_congr' (hacc τ)
    have hmem : x₀ ∈ ({x | f x = true} : Set (∀ j : Fin k, X j)) ↔
        x₀ ∈ ⋃ τ : Fin c → Bool, F τ := by
      rw [hcov]
    simpa only [NondetNOFProtocol.accepts_iff, hfiber, Set.mem_ofPred_eq, Set.mem_iUnion] using
      hmem.symm

private lemma partialTranscript_eq_prefixTranscript_transcript (P : NOFProtocol X Bool c)
    (x : ∀ j : Fin k, X j) :
    ∀ (m : ℕ) (hm : m ≤ c),
      P.partialTranscript x m hm = prefixTranscript hm (P.transcript x) := by
  intro m
  induction m with
  | zero =>
    intro hm
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    intro hm
    have hstep : ∀ (r : ℕ) (hr : m + 1 ≤ r) (hrc : r ≤ c),
        P.partialTranscript x r hrc ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) hr⟩ =
          P.stepBit x ⟨m, hm⟩ (P.partialTranscript x m (Nat.le_of_succ_le hm)) := by
      intro r
      induction r with
      | zero =>
        intro hr
        omega
      | succ r ihr =>
        intro hr hrc
        by_cases hmr : m = r
        · subst hmr
          rw [NOFProtocol.partialTranscript_succ_self]
        · have hm_lt : m < r := lt_of_le_of_ne (Nat.le_of_succ_le_succ hr) hmr
          rw [NOFProtocol.partialTranscript_succ_lt P x r hrc hm_lt]
          exact ihr (Nat.succ_le_of_lt hm_lt) (Nat.le_of_succ_le hrc)
    funext i
    rw [prefixTranscript_apply]
    by_cases him : i.1 < m
    · rw [NOFProtocol.partialTranscript_succ_lt P x m hm him, ih (Nat.le_of_succ_le hm),
        prefixTranscript_apply]
    · have him_eq : i = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt him)
      subst him_eq
      rw [NOFProtocol.partialTranscript_succ_self]
      exact (hstep c hm le_rfl).symm

/-- Canonical conversion of a deterministic $c$-bit NOF protocol `P` into a $c$-bit
nondeterministic NOF protocol: on guessed transcript `τ`, each player checks `P.out τ = true` and
verifies consistency of every round `t` at which they are the active speaker. -/
def NOFProtocol.toNondetNOFProtocol (P : NOFProtocol X Bool c) : NondetNOFProtocol X c where
  accept i others τ :=
    P.out τ &&
      decide (∀ t : Fin c,
        let hist := prefixTranscript (Nat.le_of_lt t.2) τ
        if P.speaker t hist = i then
          P.sendBit t i others hist = τ t
        else True)

/-- For `0 < k`, `P.toNondetNOFProtocol` computes the same Boolean function as `P`. -/
theorem NOFProtocol.computes_toNondetNOFProtocol (hk : 0 < k) {P : NOFProtocol X Bool c}
    {f : (∀ j : Fin k, X j) → Bool} (hP : P.Computes f) :
    P.toNondetNOFProtocol.Computes f := by
  classical
  intro x
  rw [← hP x, NondetNOFProtocol.accepts_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    have h0 := hτ ⟨0, hk⟩
    simp only [NOFProtocol.toNondetNOFProtocol, Bool.and_eq_true, decide_eq_true_eq] at h0
    have hpart : ∀ (m : ℕ) (hm : m ≤ c),
        P.partialTranscript x m hm = prefixTranscript hm τ := by
      intro m
      induction m with
      | zero =>
        intro hm
        funext j
        exact Fin.elim0 j
      | succ m ih =>
        intro hm
        let t : Fin c := ⟨m, hm⟩
        let hist := prefixTranscript (Nat.le_of_lt t.2) τ
        let sp := P.speaker t hist
        have hsp_acc := hτ sp
        simp only [NOFProtocol.toNondetNOFProtocol, Bool.and_eq_true,
          decide_eq_true_eq] at hsp_acc
        have hround := hsp_acc.2 t
        have hsp_eq : P.speaker t (prefixTranscript (Nat.le_of_lt t.2) τ) = sp := rfl
        simp only [hsp_eq, ↓reduceIte] at hround
        funext j
        rw [prefixTranscript_apply]
        by_cases hjm : j.1 < m
        · rw [NOFProtocol.partialTranscript_succ_lt P x m hm hjm, ih (Nat.le_of_succ_le hm),
            prefixTranscript_apply]
        · have hjm_eq : j = ⟨m, Nat.lt_succ_self m⟩ :=
            Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.isLt hjm)
          subst hjm_eq
          rw [NOFProtocol.partialTranscript_succ_self, NOFProtocol.stepBit_eq,
            ih (Nat.le_of_succ_le hm)]
          exact hround
    have htr : P.transcript x = τ := by
      rw [NOFProtocol.transcript_eq, hpart c le_rfl]
      funext j
      rw [prefixTranscript_apply]
    rw [NOFProtocol.run_eq, htr]
    exact h0.1
  · intro hrun
    refine ⟨P.transcript x, fun i ↦ ?_⟩
    simp only [NOFProtocol.toNondetNOFProtocol, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, fun t ↦ ?_⟩
    · rw [← NOFProtocol.run_eq]
      exact hrun
    · split_ifs with hsp
      · rw [← partialTranscript_eq_prefixTranscript_transcript P x t.1 (Nat.le_of_lt t.2)]
        have htr : P.transcript x t =
            P.stepBit x t (P.partialTranscript x t.1 (Nat.le_of_lt t.2)) := by
          rw [NOFProtocol.transcript_eq]
          have hstep : ∀ (r : ℕ) (hr : t.1 + 1 ≤ r) (hrc : r ≤ c),
              P.partialTranscript x r hrc ⟨t.1, lt_of_lt_of_le (Nat.lt_succ_self t.1) hr⟩ =
                P.stepBit x t (P.partialTranscript x t.1 (Nat.le_of_lt t.2)) := by
            intro r
            induction r with
            | zero => intro hr; omega
            | succ r ihr =>
              intro hr hrc
              by_cases htr_eq : t.1 = r
              · subst htr_eq
                rw [NOFProtocol.partialTranscript_succ_self]
              · have ht_lt : t.1 < r := lt_of_le_of_ne (Nat.le_of_succ_le_succ hr) htr_eq
                rw [NOFProtocol.partialTranscript_succ_lt P x r hrc ht_lt]
                exact ihr (Nat.succ_le_of_lt ht_lt) (Nat.le_of_succ_le hrc)
          exact hstep c t.2 le_rfl
        rw [htr, NOFProtocol.stepBit_eq]
        have hsp' : P.speaker t (P.partialTranscript x t.1 (Nat.le_of_lt t.2)) = i := by
          rw [partialTranscript_eq_prefixTranscript_transcript P x t.1 (Nat.le_of_lt t.2)]
          exact hsp
        subst hsp'
        rfl

/-- For `0 < k`, any deterministic $c$-bit NOF protocol yields a $c$-bit nondeterministic NOF
protocol. -/
theorem hasNondetNOFComplexity_of_hasNOFComplexity (hk : 0 < k)
    {f : (∀ j : Fin k, X j) → Bool} {c : ℕ} (hf : HasNOFComplexity f c) :
    HasNondetNOFComplexity f c := by
  rcases hf with ⟨P, hP⟩
  exact ⟨P.toNondetNOFProtocol, P.computes_toNondetNOFProtocol hk hP⟩

/-- For `0 < k`, nondeterministic NOF complexity is bounded above by deterministic NOF complexity
whenever `f` admits at least one deterministic NOF protocol. -/
theorem nondetNOFComplexity_le_nofComplexity (hk : 0 < k) {f : (∀ j : Fin k, X j) → Bool}
    {c₀ : ℕ} (hf : HasNOFComplexity f c₀) :
    nondetNOFComplexity f ≤ nofComplexity f := by
  refine le_csInf ⟨c₀, hf⟩ fun c hc ↦ ?_
  rcases hasNondetNOFComplexity_of_hasNOFComplexity hk hc with ⟨P, hP⟩
  exact nondetNOFComplexity_le_of_computes hP

end NondetNOF

/-! ### Nondeterministic Two-Player Equality Lower Bound -/

section EqualityLowerBound

/-- **Nondeterministic NOF Lower Bound for Two-Player Equality**: every cylinder intersection
contained in the diagonal `{x : Fin 2 → α | x 0 = x 1}` is a subsingleton; hence any $c$-bit
nondeterministic NOF protocol computing two-player equality on a finite type `α` satisfies
`Fintype.card α ≤ 2 ^ c`. -/
theorem card_le_two_pow_of_hasNondetNOFComplexity_two_player_eq {α : Type*} [Fintype α]
    [DecidableEq α] {c : ℕ}
    (hf : HasNondetNOFComplexity (fun x : Fin 2 → α ↦ decide (x 0 = x 1)) c) :
    Fintype.card α ≤ 2 ^ c := by
  classical
  rcases exists_cylinderIntersections_cover_of_hasNondetNOFComplexity hf with ⟨F, hF, hcov⟩
  have hsub : ∀ τ : Fin c → Bool, (F τ).Subsingleton := by
    intro τ x hx y hy
    rcases hF τ with ⟨C, hC, hFeq⟩
    have hx_diag : x 0 = x 1 := by
      have hx' : x ∈ ({z : Fin 2 → α | decide (z 0 = z 1) = true} : Set (Fin 2 → α)) := by
        rw [hcov]
        exact Set.mem_iUnion.mpr ⟨τ, hx⟩
      simpa using hx'
    have hy_diag : y 0 = y 1 := by
      have hy' : y ∈ ({z : Fin 2 → α | decide (z 0 = z 1) = true} : Set (Fin 2 → α)) := by
        rw [hcov]
        exact Set.mem_iUnion.mpr ⟨τ, hy⟩
      simpa using hy'
    let z : Fin 2 → α := fun i ↦ if i = 0 then x 0 else y 1
    have hz0 : z ∈ C 0 := by
      refine hC 0 (fun j hj ↦ ?_) (Set.mem_iInter.mp (hFeq ▸ hy) 0)
      fin_cases j
      · exact absurd rfl hj
      · rfl
    have hz1 : z ∈ C 1 := by
      refine hC 1 (fun j hj ↦ ?_) (Set.mem_iInter.mp (hFeq ▸ hx) 1)
      fin_cases j
      · rfl
      · exact absurd rfl hj
    have hz_mem : z ∈ F τ := by
      rw [hFeq, Set.mem_iInter]
      intro i
      fin_cases i
      · exact hz0
      · exact hz1
    have hz_diag : z 0 = z 1 := by
      have hz' : z ∈ ({w : Fin 2 → α | decide (w 0 = w 1) = true} : Set (Fin 2 → α)) := by
        rw [hcov]
        exact Set.mem_iUnion.mpr ⟨τ, hz_mem⟩
      simpa using hz'
    have hxy0 : x 0 = y 0 := by
      calc x 0 = z 0 := rfl
        _ = z 1 := hz_diag
        _ = y 1 := rfl
        _ = y 0 := hy_diag.symm
    funext i
    fin_cases i
    · exact hxy0
    · exact hx_diag.symm.trans (hxy0.trans hy_diag)
  have hchoose : ∀ a : α, ∃ τ : Fin c → Bool, (fun _ : Fin 2 ↦ a) ∈ F τ := by
    intro a
    have ha : (fun _ : Fin 2 ↦ a) ∈ ({z : Fin 2 → α | decide (z 0 = z 1) = true} :
        Set (Fin 2 → α)) := by simp
    rw [hcov, Set.mem_iUnion] at ha
    exact ha
  choose τ_of hτ_of using hchoose
  have hinj : Function.Injective τ_of := by
    intro a b hab
    have heq := hsub (τ_of a) (hτ_of a) (hab ▸ hτ_of b)
    exact congrFun heq 0
  calc Fintype.card α
      ≤ Fintype.card (Fin c → Bool) := Fintype.card_le_of_injective τ_of hinj
    _ = 2 ^ c := by simp

/-- Exact nondeterministic NOF complexity of $n$-bit two-player equality:
$N_2(\mathrm{EQ}_n) = n$. -/
theorem nondetNOFComplexity_two_player_eq_bitstring (n : ℕ) :
    nondetNOFComplexity (fun x : Fin 2 → (Fin n → Bool) ↦ decide (x 0 = x 1)) = n := by
  let P : NondetNOFProtocol (fun _ : Fin 2 ↦ Fin n → Bool) n :=
    { accept := fun i others τ ↦
        match i with
        | ⟨0, _⟩ => decide (others 1 (by simp) = τ)
        | ⟨1, _⟩ => decide (others 0 (by simp) = τ) }
  have hP : P.Computes (fun x : Fin 2 → (Fin n → Bool) ↦ decide (x 0 = x 1)) := by
    intro x
    simp only [NondetNOFProtocol.accepts_iff, NondetNOFProtocol.acceptsOn_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨τ, hτ⟩
      have h0 : x 1 = τ := by simpa [P] using hτ 0
      have h1 : x 0 = τ := by simpa [P] using hτ 1
      exact h1.trans h0.symm
    · intro h01
      refine ⟨x 1, fun i ↦ ?_⟩
      fin_cases i
      · simp [P]
      · simp [P, h01]
  refine le_antisymm (nondetNOFComplexity_le_of_computes hP) ?_
  refine le_nondetNOFComplexity_of_forall_not_computes ⟨P, hP⟩ fun c hc hcc ↦ ?_
  have hle := card_le_two_pow_of_hasNondetNOFComplexity_two_player_eq hcc
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  exact not_lt_of_ge ((Nat.pow_le_pow_iff_right one_lt_two).mp hle) hc

end EqualityLowerBound

end CommunicationComplexity
