module

public import PaperLib.Computability.CommunicationComplexity.NumberOnForehead

/-!
# Number-in-Hand Multiparty Communication Complexity and Promise Protocols

This module develops the deterministic $k$-player Number-in-Hand (NIH) communication complexity
model alongside promise-domain generalizations of both NIH and Number-on-the-Forehead (NOF)
communication complexity (`PaperLib.Computability.CommunicationComplexity.NumberOnForehead`):

1. **Combinatorial boxes and two-player rectangle equivalence**: for a $k$-party input space
   $\prod_{j=0}^{k-1} X_j$, a combinatorial box (`IsCombBox R`) is a Cartesian product
   $\prod_{j=0}^{k-1} S_j$. For $k \ge 2$, every combinatorial box is a cylinder intersection
   (`IsCombBox.isCylinderIntersection`), and at $k = 2$ combinatorial boxes coincide canonically
   with two-player combinatorial rectangles (`isCombBox_iff_isCombRectangle`).
2. **Deterministic NIH protocols and promise complexity**: `NIHProtocol X Z c` models an adaptive
   $c$-bit deterministic blackboard protocol in which the speaker $i$ at round $t$ observes only
   their own input $x_i$. Every complete transcript fiber is a monochromatic combinatorial box
   (`NIHProtocol.isCombBox_transcriptFiber`, `NIHProtocol.isMonochromaticOn_transcriptFiber`).
   `NIHProtocol.ComputesOn`, `HasNIHComplexityOn`, `nihComplexityOn`, together with
   `NOFProtocol.ComputesOn`, `HasNOFComplexityOn`, and `nofComplexityOn`, formalize promise
   communication tasks on arbitrary restricted input domains $D$, and yield two-player fooling-set
   lower bounds for both NIH and NOF promise protocols.
3. **Model bridges and sharpness**: every two-player `InteractiveProtocol` embeds into a
   $2$-player `NIHProtocol` (`InteractiveProtocol.toNIHProtocol`). For every $k \ge 2$, any $c$-bit
   NIH protocol is simulated by a $c$-bit NOF protocol (`NIHProtocol.toNOFProtocol`), whereas for
   $k = 1$ no NOF protocol of any bit length can simulate a $1$-bit NIH protocol
   (`exists_hasNIHComplexity_one_and_forall_not_hasNOFComplexity`).

## Main declarations

- `CommunicationComplexity.IsCombBox`, `CommunicationComplexity.isCombBox_def`,
  `CommunicationComplexity.isCombBox_iff`, `CommunicationComplexity.isCombBox_univ`,
  `CommunicationComplexity.isCombBox_empty`, `CommunicationComplexity.IsCombBox.inter`,
  `CommunicationComplexity.isCombBox_coordSlice`, `CommunicationComplexity.cyclicNext`,
  `CommunicationComplexity.cyclicNext_ne`, `CommunicationComplexity.cyclicNext_surjective`,
  `CommunicationComplexity.IsCombBox.isCylinderIntersection`,
  `CommunicationComplexity.isCombBox_iff_isCombRectangle`: $k$-party combinatorial boxes,
  intersection closure, cylinder-intersection embedding for $k \ge 2$, and two-player rectangle
  equivalence.
- `CommunicationComplexity.NIHProtocol`, `CommunicationComplexity.NIHProtocol.stepBit`,
  `CommunicationComplexity.NIHProtocol.partialTranscript`,
  `CommunicationComplexity.NIHProtocol.transcript`, `CommunicationComplexity.NIHProtocol.run`,
  `CommunicationComplexity.NIHProtocol.Computes`, `CommunicationComplexity.NIHProtocol.ComputesOn`,
  `CommunicationComplexity.NIHProtocol.transcriptFiber`,
  `CommunicationComplexity.NIHProtocol.isCombBox_transcriptFiber`,
  `CommunicationComplexity.NIHProtocol.transcript_diag_eq`,
  `CommunicationComplexity.NIHProtocol.isMonochromatic_transcriptFiber`,
  `CommunicationComplexity.NIHProtocol.isMonochromaticOn_transcriptFiber`: deterministic NIH
  protocols, transcript-box partitions, and promise evaluation.
- `CommunicationComplexity.HasNIHComplexity`, `CommunicationComplexity.nihComplexity`,
  `CommunicationComplexity.HasNIHComplexityOn`, `CommunicationComplexity.nihComplexityOn`,
  `CommunicationComplexity.NOFProtocol.ComputesOn`, `CommunicationComplexity.HasNOFComplexityOn`,
  `CommunicationComplexity.nofComplexityOn`,
  `CommunicationComplexity.NIHProtocol.card_foolingSet_le_two_pow`,
  `CommunicationComplexity.NOFProtocol.card_foolingSet_le_two_pow`: total and promise NIH/NOF
  complexity and two-player fooling-set lower bounds.
- `CommunicationComplexity.InteractiveProtocol.toNIHProtocol`,
  `CommunicationComplexity.NIHProtocol.toNOFProtocol`,
  `CommunicationComplexity.nofComplexityOn_le_nihComplexityOn`,
  `CommunicationComplexity.exists_isCombBox_and_not`,
  `CommunicationComplexity.exists_hasNIHComplexityOn_and_not`,
  `CommunicationComplexity.exists_hasNIHComplexity_one_and_forall_not_hasNOFComplexity`:
  two-player embedding, NOF simulation, non-vacuity witnesses, and $1$-player separation
  sharpness.
-/

@[expose] public section

namespace CommunicationComplexity

/-! ### Combinatorial Boxes and Cylinder-Intersection Embedding -/

section CombinatorialBoxes

variable {k : ℕ} {X : Fin k → Type*}

/-- A subset `R` of the $k$-party input space `∀ j : Fin k, X j` is a *combinatorial box* if it
is a Cartesian product `Set.univ.pi S` of coordinate subsets `S j : Set (X j)`. -/
def IsCombBox (R : Set (∀ j : Fin k, X j)) : Prop :=
  ∃ S : ∀ j : Fin k, Set (X j), R = Set.univ.pi S

/-- Definitional equality unfolding `IsCombBox`. -/
lemma isCombBox_def (R : Set (∀ j : Fin k, X j)) :
    IsCombBox R = ∃ S : ∀ j : Fin k, Set (X j), R = Set.univ.pi S := rfl

/-- Characterization of `IsCombBox` as Cartesian product membership. -/
@[simp, grind =] lemma isCombBox_iff {R : Set (∀ j : Fin k, X j)} :
    IsCombBox R ↔ ∃ S : ∀ j : Fin k, Set (X j), R = Set.univ.pi S := Iff.rfl

/-- The universal input space is a combinatorial box. -/
lemma isCombBox_univ : IsCombBox (Set.univ : Set (∀ j : Fin k, X j)) :=
  ⟨fun _ ↦ Set.univ, by simp⟩

/-- The empty set is a combinatorial box whenever `0 < k`. -/
lemma isCombBox_empty (hk : 0 < k) : IsCombBox (∅ : Set (∀ j : Fin k, X j)) := by
  refine ⟨fun _ ↦ ∅, ?_⟩
  ext x
  simp only [Set.mem_empty_iff_false, Set.mem_pi, Set.mem_univ, forall_true_left, false_iff,
    not_forall]
  exact ⟨⟨0, hk⟩, id⟩

/-- Combinatorial boxes are closed under binary intersection. -/
lemma IsCombBox.inter {R₁ R₂ : Set (∀ j : Fin k, X j)}
    (h₁ : IsCombBox R₁) (h₂ : IsCombBox R₂) : IsCombBox (R₁ ∩ R₂) := by
  rcases h₁ with ⟨S₁, rfl⟩
  rcases h₂ with ⟨S₂, rfl⟩
  refine ⟨fun j ↦ S₁ j ∩ S₂ j, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left, forall_and]

/-- Every single-coordinate constraint `{x | x i ∈ A}` is a combinatorial box. -/
lemma isCombBox_coordSlice (i : Fin k) (A : Set (X i)) :
    IsCombBox {x : ∀ j : Fin k, X j | x i ∈ A} := by
  classical
  refine ⟨fun j ↦ if h : j = i then h ▸ A else Set.univ, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro hx j
    split_ifs with h
    · subst h; exact hx
    · trivial
  · intro h
    simpa only [↓reduceDIte] using h i

/-- Cyclic partner index `(i + 1) mod k`, distinct from `i` whenever `2 ≤ k`. -/
def cyclicNext {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩

/-- Whenever `2 ≤ k`, `cyclicNext hk i` differs from `i`. -/
lemma cyclicNext_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : cyclicNext hk i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  dsimp only [cyclicNext] at hval
  have hi : i.1 < k := i.isLt
  rcases lt_or_ge (i.1 + 1) k with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have : i.1 + 1 = k := by omega
    rw [this, Nat.mod_self] at hval
    omega

/-- Whenever `2 ≤ k`, `cyclicNext hk` is surjective on `Fin k`. -/
lemma cyclicNext_surjective {k : ℕ} (hk : 2 ≤ k) :
    Function.Surjective (cyclicNext hk) := by
  intro j
  refine ⟨⟨(j.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩, ?_⟩
  ext
  dsimp only [cyclicNext]
  have hj : j.1 < k := j.isLt
  rcases eq_or_ne j.1 0 with h0 | hpos
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
      Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self]
  · have h1 : j.1 + k - 1 = k + (j.1 - 1) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j.1 - 1 < k),
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos), Nat.mod_eq_of_lt hj]

/-- For `2 ≤ k`, every combinatorial box is a NOF cylinder intersection. -/
theorem IsCombBox.isCylinderIntersection (hk : 2 ≤ k) {R : Set (∀ j : Fin k, X j)}
    (hR : IsCombBox R) : IsCylinderIntersection R := by
  rcases hR with ⟨S, rfl⟩
  let C : Fin k → Set (∀ j : Fin k, X j) :=
    fun i ↦ {x | x (cyclicNext hk i) ∈ S (cyclicNext hk i)}
  refine ⟨C, fun i ↦ ?_, ?_⟩
  · intro x y hxy hx
    have hpi : x (cyclicNext hk i) = y (cyclicNext hk i) :=
      hxy (cyclicNext hk i) (cyclicNext_ne hk i)
    simpa only [C, Set.mem_ofPred_eq, ← hpi] using hx
  · ext x
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_iInter, C, Set.mem_ofPred_eq]
    constructor
    · intro hx i; exact hx (cyclicNext hk i)
    · intro hx j
      obtain ⟨pre, hpre⟩ := cyclicNext_surjective hk j
      exact hpre ▸ hx pre

/-- **Two-player box-rectangle equivalence**: a subset `R ⊆ X × Y` is a combinatorial rectangle iff
its pullback under `pairDomEquiv X Y` is a $2$-player combinatorial box. -/
theorem isCombBox_iff_isCombRectangle.{u} {X Y : Type u} {R : Set (X × Y)} :
    IsCombBox ((pairDomEquiv X Y) ⁻¹' R) ↔ IsCombRectangle R := by
  constructor
  · rintro ⟨S, hEq⟩
    refine ⟨S 0, S 1, ?_⟩
    ext ⟨a, b⟩
    have hmem : (a, b) ∈ R ↔ (pairDomEquiv X Y).symm (a, b) ∈ Set.univ.pi S := by
      have h1 : (a, b) ∈ R ↔ (pairDomEquiv X Y).symm (a, b) ∈ (pairDomEquiv X Y) ⁻¹' R := by
        simp only [Set.mem_preimage, Equiv.apply_symm_apply]
      rw [h1, hEq]
    rw [hmem]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨ha, hb⟩ i
      fin_cases i
      · exact ha
      · exact hb
  · rintro ⟨A, B, rfl⟩
    let S : ∀ i : Fin 2, Set (pairDom X Y i)
      | ⟨0, _⟩ => A
      | ⟨1, _⟩ => B
    refine ⟨S, ?_⟩
    ext x
    simp only [Set.mem_preimage, pairDomEquiv_apply, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨hx0, hx1⟩ i
      fin_cases i
      · exact hx0
      · exact hx1
    · intro h; exact ⟨h 0, h 1⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsCombBox`. -/
lemma exists_isCombBox_and_not {α : Type*} [Nontrivial α] :
    (∃ B : Set (Fin 2 → α), IsCombBox B ∧ B.Nonempty ∧ B ≠ Set.univ) ∧
      (∃ R : Set (Fin 2 → α), ¬ IsCombBox R) := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne α
  refine ⟨⟨{x | x 0 = u},
    (by simpa only [Set.mem_singleton_iff] using
      isCombBox_coordSlice (X := fun _ : Fin 2 ↦ α) 0 ({u} : Set α)),
    ⟨fun _ ↦ u, rfl⟩, ?_⟩,
    ⟨{x | x 0 = x 1}, ?_⟩⟩
  · intro h
    have hmem : (fun _ : Fin 2 ↦ v) ∈ ({x : Fin 2 → α | x 0 = u} : Set (Fin 2 → α)) := by
      rw [h]; trivial
    exact hne hmem.symm
  · rintro ⟨S, hEq⟩
    have huu : (fun _ : Fin 2 ↦ u) ∈ Set.univ.pi S := by rw [← hEq]; rfl
    have hvv : (fun _ : Fin 2 ↦ v) ∈ Set.univ.pi S := by rw [← hEq]; rfl
    let w : Fin 2 → α := fun i ↦ if i = 0 then u else v
    have hw : w ∈ ({x : Fin 2 → α | x 0 = x 1} : Set (Fin 2 → α)) := by
      rw [hEq, Set.mem_pi]
      intro i _
      fin_cases i
      · exact huu 0 trivial
      · exact hvv 1 trivial
    exact hne hw

end CombinatorialBoxes

/-! ### Deterministic NIH Protocols, Transcript Boxes, and Promise Complexity -/

section NIHProtocols

/-- A $c$-bit deterministic $k$-player Number-in-Hand (NIH) blackboard protocol on input domains
`X : Fin k → Type*` and output codomain `Z`. At each round `t < c`, the active speaker
`speaker t hist : Fin k` is determined by the prior transcript `hist` and broadcasts a single bit
computed from `hist` together with their own private input `X i`. -/
@[ext] structure NIHProtocol {k : ℕ} (X : Fin k → Type*) (Z : Type*) (c : ℕ) where
  /-- Speaker selection at round `t` as a function of the prior transcript `hist`. -/
  speaker : ∀ t : Fin c, (Fin t.1 → Bool) → Fin k
  /-- Next-bit function for player `i` at round `t`, seeing only their own input `X i`. -/
  sendBit : ∀ (t : Fin c) (i : Fin k), X i → (Fin t.1 → Bool) → Bool
  /-- Output decoding map from the complete $c$-bit transcript to `Z`. -/
  out : (Fin c → Bool) → Z

variable {k c : ℕ} {X : Fin k → Type*} {Z : Type*}

/-- Single-round broadcast bit of an NIH protocol `P` at round `t` given full input profile `x`
and prior transcript `hist`. -/
def NIHProtocol.stepBit (P : NIHProtocol X Z c) (x : ∀ j : Fin k, X j)
    (t : Fin c) (hist : Fin t.1 → Bool) : Bool :=
  let i := P.speaker t hist
  P.sendBit t i (x i) hist

/-- Definitional unfolding of `NIHProtocol.stepBit`. -/
@[simp, grind =] lemma NIHProtocol.stepBit_eq (P : NIHProtocol X Z c) (x : ∀ j : Fin k, X j)
    (t : Fin c) (hist : Fin t.1 → Bool) :
    P.stepBit x t hist = P.sendBit t (P.speaker t hist) (x (P.speaker t hist)) hist := rfl

/-- Partial transcript of length `m ≤ c` generated recursively by an NIH protocol `P` on `x`. -/
def NIHProtocol.partialTranscript (P : NIHProtocol X Z c) (x : ∀ j : Fin k, X j) :
    ∀ (m : ℕ), m ≤ c → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
    let prev := P.partialTranscript x m (Nat.le_of_succ_le hm)
    let nextBit := P.stepBit x ⟨m, hm⟩ prev
    fun i ↦ if hi : i.1 < m then prev ⟨i.1, hi⟩ else nextBit

/-- Evaluating the length-`0` partial transcript yields `Fin.elim0`. -/
@[simp] lemma NIHProtocol.partialTranscript_zero (P : NIHProtocol X Z c) (x : ∀ j : Fin k, X j)
    (h0 : 0 ≤ c) : P.partialTranscript x 0 h0 = Fin.elim0 := rfl

/-- Recursive coordinate formula for `NIHProtocol.partialTranscript`. -/
lemma NIHProtocol.partialTranscript_succ (P : NIHProtocol X Z c) (x : ∀ j : Fin k, X j)
    (m : ℕ) (hm : m + 1 ≤ c) (i : Fin (m + 1)) :
    P.partialTranscript x (m + 1) hm i =
      if hi : i.1 < m then P.partialTranscript x m (Nat.le_of_succ_le hm) ⟨i.1, hi⟩
      else P.stepBit x ⟨m, hm⟩ (P.partialTranscript x m (Nat.le_of_succ_le hm)) := rfl

/-- Prefix entries `i < m` of `P.partialTranscript x (m + 1) hm` match `m`. -/
@[simp] lemma NIHProtocol.partialTranscript_succ_lt (P : NIHProtocol X Z c) (x : ∀ j : Fin k, X j)
    (m : ℕ) (hm : m + 1 ≤ c) {i : Fin (m + 1)} (hi : i.1 < m) :
    P.partialTranscript x (m + 1) hm i =
      P.partialTranscript x m (Nat.le_of_succ_le hm) ⟨i.1, hi⟩ := by
  simp [NIHProtocol.partialTranscript_succ, hi]

/-- Final entry `m` of `P.partialTranscript x (m + 1) hm` equals `stepBit` at `m`. -/
@[simp] lemma NIHProtocol.partialTranscript_succ_self (P : NIHProtocol X Z c)
    (x : ∀ j : Fin k, X j) (m : ℕ) (hm : m + 1 ≤ c) :
    P.partialTranscript x (m + 1) hm ⟨m, Nat.lt_succ_self m⟩ =
      P.stepBit x ⟨m, hm⟩ (P.partialTranscript x m (Nat.le_of_succ_le hm)) := by
  simp [NIHProtocol.partialTranscript_succ]

/-- Complete $c$-bit transcript produced by `P` on input profile `x`. -/
def NIHProtocol.transcript (P : NIHProtocol X Z c) (x : ∀ j : Fin k, X j) : Fin c → Bool :=
  P.partialTranscript x c le_rfl

/-- Definitional equality for `NIHProtocol.transcript`. -/
lemma NIHProtocol.transcript_eq (P : NIHProtocol X Z c) (x : ∀ j : Fin k, X j) :
    P.transcript x = P.partialTranscript x c le_rfl := rfl

/-- Output produced by `P` on input profile `x`. -/
def NIHProtocol.run (P : NIHProtocol X Z c) (x : ∀ j : Fin k, X j) : Z :=
  P.out (P.transcript x)

/-- Evaluation formula for `NIHProtocol.run`. -/
@[grind =] lemma NIHProtocol.run_eq (P : NIHProtocol X Z c) (x : ∀ j : Fin k, X j) :
    P.run x = P.out (P.transcript x) := rfl

/-- An NIH protocol `P` computes total function `f` if `P.run x = f x` for all `x`. -/
def NIHProtocol.Computes (P : NIHProtocol X Z c) (f : (∀ j : Fin k, X j) → Z) : Prop :=
  ∀ x, P.run x = f x

/-- Definitional equality unfolding `NIHProtocol.Computes`. -/
lemma NIHProtocol.computes_def (P : NIHProtocol X Z c) (f : (∀ j : Fin k, X j) → Z) :
    P.Computes f = ∀ x, P.run x = f x := rfl

/-- Characterization of `NIHProtocol.Computes`. -/
@[simp, grind =] lemma NIHProtocol.computes_iff {P : NIHProtocol X Z c}
    {f : (∀ j : Fin k, X j) → Z} : P.Computes f ↔ ∀ x, P.run x = f x := Iff.rfl

/-- An NIH protocol `P` computes `f` on promise domain `D` if `P.run x = f x` for all `x ∈ D`. -/
def NIHProtocol.ComputesOn (P : NIHProtocol X Z c) (D : Set (∀ j : Fin k, X j))
    (f : (∀ j : Fin k, X j) → Z) : Prop :=
  ∀ x ∈ D, P.run x = f x

/-- Definitional equality unfolding `NIHProtocol.ComputesOn`. -/
lemma NIHProtocol.computesOn_def (P : NIHProtocol X Z c) (D : Set (∀ j : Fin k, X j))
    (f : (∀ j : Fin k, X j) → Z) :
    P.ComputesOn D f = ∀ x ∈ D, P.run x = f x := rfl

/-- Characterization of `NIHProtocol.ComputesOn`. -/
@[simp, grind =] lemma NIHProtocol.computesOn_iff {P : NIHProtocol X Z c}
    {D : Set (∀ j : Fin k, X j)} {f : (∀ j : Fin k, X j) → Z} :
    P.ComputesOn D f ↔ ∀ x ∈ D, P.run x = f x := Iff.rfl

/-- `P.ComputesOn Set.univ f` is equivalent to `P.Computes f`. -/
lemma NIHProtocol.computesOn_univ_iff {P : NIHProtocol X Z c} {f : (∀ j : Fin k, X j) → Z} :
    P.ComputesOn Set.univ f ↔ P.Computes f := by simp

/-- Monotonicity of `NIHProtocol.ComputesOn` under shrinking the promise domain. -/
lemma NIHProtocol.ComputesOn.mono {P : NIHProtocol X Z c} {D₁ D₂ : Set (∀ j : Fin k, X j)}
    {f : (∀ j : Fin k, X j) → Z} (hsub : D₁ ⊆ D₂) (hP : P.ComputesOn D₂ f) :
    P.ComputesOn D₁ f :=
  fun x hx ↦ hP x (hsub hx)

/-- Congruence of `NIHProtocol.ComputesOn` under functions agreeing on `D`. -/
lemma NIHProtocol.ComputesOn.congr {P : NIHProtocol X Z c} {D : Set (∀ j : Fin k, X j)}
    {f g : (∀ j : Fin k, X j) → Z} (hfg : ∀ x ∈ D, f x = g x) :
    P.ComputesOn D f ↔ P.ComputesOn D g :=
  ⟨fun h x hx ↦ (h x hx).trans (hfg x hx), fun h x hx ↦ (h x hx).trans (hfg x hx).symm⟩

/-- Fiber of inputs producing a given complete transcript `τ : Fin c → Bool`. -/
def NIHProtocol.transcriptFiber (P : NIHProtocol X Z c) (τ : Fin c → Bool) :
    Set (∀ j : Fin k, X j) :=
  {x | P.transcript x = τ}

/-- Definitional equality for `NIHProtocol.transcriptFiber`. -/
lemma NIHProtocol.transcriptFiber_def (P : NIHProtocol X Z c) (τ : Fin c → Bool) :
    P.transcriptFiber τ = {x | P.transcript x = τ} := rfl

/-- Membership characterization for `NIHProtocol.transcriptFiber`. -/
@[simp, grind =] lemma NIHProtocol.mem_transcriptFiber (P : NIHProtocol X Z c)
    (τ : Fin c → Bool) (x : ∀ j : Fin k, X j) :
    x ∈ P.transcriptFiber τ ↔ P.transcript x = τ := Iff.rfl

/-- Every partial-transcript fiber `{x | P.partialTranscript x m hm = τ}` is a combinatorial
box. -/
theorem NIHProtocol.isCombBox_partialTranscript_eq (P : NIHProtocol X Z c) :
    ∀ (m : ℕ) (hm : m ≤ c) (τ : Fin m → Bool),
      IsCombBox {x | P.partialTranscript x m hm = τ} := by
  intro m
  induction m with
  | zero =>
    intro hm τ
    have huniv : {x | P.partialTranscript x 0 hm = τ} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      funext i
      exact Fin.elim0 i
    rw [huniv]
    exact isCombBox_univ
  | succ m ih =>
    intro hm τ
    let τ_prev : Fin m → Bool := prefixTranscript (Nat.le_succ m) τ
    let i₀ : Fin k := P.speaker ⟨m, hm⟩ τ_prev
    let S_prev : Set (∀ j : Fin k, X j) :=
      {x | P.partialTranscript x m (Nat.le_of_succ_le hm) = τ_prev}
    let S_step : Set (∀ j : Fin k, X j) :=
      {x | P.sendBit ⟨m, hm⟩ i₀ (x i₀) τ_prev = τ ⟨m, Nat.lt_succ_self m⟩}
    have heq : {x | P.partialTranscript x (m + 1) hm = τ} = S_prev ∩ S_step := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, S_prev, S_step]
      constructor
      · intro h
        have hprev : P.partialTranscript x m (Nat.le_of_succ_le hm) = τ_prev := by
          funext j
          have hj := congrFun h ⟨j.1, Nat.lt_succ_of_lt j.2⟩
          rw [NIHProtocol.partialTranscript_succ_lt P x m hm (i := ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
            j.2] at hj
          exact hj
        refine ⟨hprev, ?_⟩
        have hlast := congrFun h ⟨m, Nat.lt_succ_self m⟩
        rw [NIHProtocol.partialTranscript_succ_self, NIHProtocol.stepBit_eq, hprev] at hlast
        exact hlast
      · rintro ⟨hprev, hstep⟩
        funext j
        by_cases hj : j.1 < m
        · rw [NIHProtocol.partialTranscript_succ_lt P x m hm hj, hprev]
          rfl
        · have hjm : j = ⟨m, Nat.lt_succ_self m⟩ :=
            Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.isLt hj)
          subst hjm
          rw [NIHProtocol.partialTranscript_succ_self, NIHProtocol.stepBit_eq, hprev]
          exact hstep
    rw [heq]
    have hstep_box : IsCombBox S_step :=
      isCombBox_coordSlice i₀
        {a : X i₀ | P.sendBit ⟨m, hm⟩ i₀ a τ_prev = τ ⟨m, Nat.lt_succ_self m⟩}
    exact (ih (Nat.le_of_succ_le hm) τ_prev).inter hstep_box

/-- **NIH Transcript-Box Theorem**: every complete transcript fiber of a $c$-bit NIH protocol is a
combinatorial box. -/
theorem NIHProtocol.isCombBox_transcriptFiber (P : NIHProtocol X Z c) (τ : Fin c → Bool) :
    IsCombBox (P.transcriptFiber τ) :=
  P.isCombBox_partialTranscript_eq c le_rfl τ

/-- Diagonal mixing on an NIH transcript fiber: if `x_arr : Fin k → (∀ j : Fin k, X j)` is a
family of profiles each producing transcript `τ`, then the diagonal profile `fun j ↦ x_arr j j`
also produces `τ`. -/
theorem NIHProtocol.transcript_diag_eq {P : NIHProtocol X Z c} {τ : Fin c → Bool}
    (x_arr : Fin k → ∀ j : Fin k, X j) (hx : ∀ j : Fin k, P.transcript (x_arr j) = τ) :
    P.transcript (fun j ↦ x_arr j j) = τ := by
  rcases P.isCombBox_transcriptFiber τ with ⟨S, hS⟩
  have hmem : (fun j ↦ x_arr j j) ∈ P.transcriptFiber τ := by
    rw [hS, Set.mem_pi]
    intro j _
    have hj : x_arr j ∈ P.transcriptFiber τ := (P.mem_transcriptFiber τ (x_arr j)).mpr (hx j)
    rw [hS, Set.mem_pi] at hj
    exact hj j (Set.mem_univ j)
  exact (P.mem_transcriptFiber τ _).mp hmem

/-- The complete transcript fibers of an NIH protocol `P` cover the entire input space. -/
lemma NIHProtocol.iUnion_transcriptFiber (P : NIHProtocol X Z c) :
    (⋃ τ : Fin c → Bool, P.transcriptFiber τ) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, NIHProtocol.mem_transcriptFiber, Set.mem_univ, iff_true]
  exact ⟨P.transcript x, rfl⟩

/-- Distinct complete transcript fibers of an NIH protocol are pairwise disjoint. -/
lemma NIHProtocol.pairwise_disjoint_transcriptFiber (P : NIHProtocol X Z c) :
    Pairwise fun τ₁ τ₂ : Fin c → Bool ↦ Disjoint (P.transcriptFiber τ₁) (P.transcriptFiber τ₂) := by
  intro τ₁ τ₂ hne
  rw [Set.disjoint_left]
  intro x h1 h2
  exact hne (h1.symm.trans h2)

/-- Every transcript fiber of an NIH protocol is constant for `P.run`. -/
lemma NIHProtocol.run_eq_out_of_mem_transcriptFiber (P : NIHProtocol X Z c)
    {τ : Fin c → Bool} {x : ∀ j : Fin k, X j} (hx : x ∈ P.transcriptFiber τ) :
    P.run x = P.out τ := by
  rw [NIHProtocol.run_eq, (P.mem_transcriptFiber τ x).mp hx]

/-- If an NIH protocol `P` computes `f`, then every transcript fiber is `f`-monochromatic. -/
theorem NIHProtocol.isMonochromatic_transcriptFiber {P : NIHProtocol X Z c}
    {f : (∀ j : Fin k, X j) → Z} (hP : P.Computes f) (τ : Fin c → Bool) :
    ∀ ⦃x y : ∀ j : Fin k, X j⦄, x ∈ P.transcriptFiber τ → y ∈ P.transcriptFiber τ → f x = f y := by
  intro x y hx hy
  rw [← hP x, ← hP y, P.run_eq_out_of_mem_transcriptFiber hx,
    P.run_eq_out_of_mem_transcriptFiber hy]

/-- If an NIH protocol `P` computes `f` on `D`, then `P.transcriptFiber τ ∩ D` is
`f`-monochromatic. -/
theorem NIHProtocol.isMonochromaticOn_transcriptFiber {P : NIHProtocol X Z c}
    {D : Set (∀ j : Fin k, X j)} {f : (∀ j : Fin k, X j) → Z} (hP : P.ComputesOn D f)
    (τ : Fin c → Bool) :
    ∀ ⦃x y : ∀ j : Fin k, X j⦄, x ∈ D → y ∈ D →
      x ∈ P.transcriptFiber τ → y ∈ P.transcriptFiber τ → f x = f y := by
  intro x y hxD hyD hx hy
  rw [← hP x hxD, ← hP y hyD, P.run_eq_out_of_mem_transcriptFiber hx,
    P.run_eq_out_of_mem_transcriptFiber hy]

/-- A $0$-bit NIH protocol is constant on all inputs. -/
lemma NIHProtocol.eq_of_computes_zero {P : NIHProtocol X Z 0} {f : (∀ j : Fin k, X j) → Z}
    (hP : P.Computes f) (x y : ∀ j : Fin k, X j) : f x = f y := by
  rw [← hP x, ← hP y, NIHProtocol.run_eq, NIHProtocol.run_eq]
  congr 1

/-- A $0$-bit NIH protocol is constant on `D`. -/
lemma NIHProtocol.eq_of_computesOn_zero {P : NIHProtocol X Z 0}
    {D : Set (∀ j : Fin k, X j)} {f : (∀ j : Fin k, X j) → Z}
    (hP : P.ComputesOn D f) {x y : ∀ j : Fin k, X j} (hx : x ∈ D) (hy : y ∈ D) :
    f x = f y := by
  rw [← hP x hx, ← hP y hy, NIHProtocol.run_eq, NIHProtocol.run_eq]
  congr 1

/-- Predicate asserting that `f` admits a $c$-bit deterministic $k$-player NIH protocol. -/
def HasNIHComplexity (f : (∀ j : Fin k, X j) → Z) (c : ℕ) : Prop :=
  ∃ P : NIHProtocol X Z c, P.Computes f

/-- Definitional equality unfolding `HasNIHComplexity`. -/
lemma hasNIHComplexity_def (f : (∀ j : Fin k, X j) → Z) (c : ℕ) :
    HasNIHComplexity f c = ∃ P : NIHProtocol X Z c, P.Computes f := rfl

/-- Characterization of `HasNIHComplexity`. -/
@[simp, grind =] lemma hasNIHComplexity_iff {f : (∀ j : Fin k, X j) → Z} {c : ℕ} :
    HasNIHComplexity f c ↔ ∃ P : NIHProtocol X Z c, P.Computes f := Iff.rfl

/-- Deterministic $k$-player NIH communication complexity of a total function `f`. -/
noncomputable def nihComplexity (f : (∀ j : Fin k, X j) → Z) : ℕ :=
  sInf {c : ℕ | HasNIHComplexity f c}

/-- Definitional equality unfolding `nihComplexity`. -/
lemma nihComplexity_def (f : (∀ j : Fin k, X j) → Z) :
    nihComplexity f = sInf {c : ℕ | HasNIHComplexity f c} := rfl

/-- Any $c$-bit NIH protocol computing `f` yields `nihComplexity f ≤ c`. -/
lemma nihComplexity_le_of_computes {P : NIHProtocol X Z c} {f : (∀ j : Fin k, X j) → Z}
    (hP : P.Computes f) : nihComplexity f ≤ c :=
  Nat.sInf_le ⟨P, hP⟩

/-- If `f` has some NIH protocol and none of cost `< b`, then `b ≤ nihComplexity f`. -/
lemma le_nihComplexity_of_forall_not_computes {f : (∀ j : Fin k, X j) → Z} {b c₀ : ℕ}
    (hEx : HasNIHComplexity f c₀) (hLow : ∀ c < b, ¬ HasNIHComplexity f c) :
    b ≤ nihComplexity f := by
  refine le_csInf ⟨c₀, hEx⟩ fun c hc ↦ ?_
  by_contra hlt
  exact hLow c (Nat.lt_of_not_ge hlt) hc

/-- Predicate asserting that `f` admits a $c$-bit deterministic $k$-player NIH protocol on `D`. -/
def HasNIHComplexityOn (D : Set (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → Z)
    (c : ℕ) : Prop :=
  ∃ P : NIHProtocol X Z c, P.ComputesOn D f

/-- Definitional equality unfolding `HasNIHComplexityOn`. -/
lemma hasNIHComplexityOn_def (D : Set (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → Z)
    (c : ℕ) :
    HasNIHComplexityOn D f c = ∃ P : NIHProtocol X Z c, P.ComputesOn D f := rfl

/-- Characterization of `HasNIHComplexityOn`. -/
@[simp, grind =] lemma hasNIHComplexityOn_iff {D : Set (∀ j : Fin k, X j)}
    {f : (∀ j : Fin k, X j) → Z} {c : ℕ} :
    HasNIHComplexityOn D f c ↔ ∃ P : NIHProtocol X Z c, P.ComputesOn D f := Iff.rfl

/-- `HasNIHComplexityOn Set.univ f c` is equivalent to `HasNIHComplexity f c`. -/
lemma hasNIHComplexityOn_univ_iff {f : (∀ j : Fin k, X j) → Z} {c : ℕ} :
    HasNIHComplexityOn Set.univ f c ↔ HasNIHComplexity f c := by
  simp

/-- Monotonicity of `HasNIHComplexityOn` under shrinking the promise domain. -/
lemma HasNIHComplexityOn.mono {D₁ D₂ : Set (∀ j : Fin k, X j)}
    {f : (∀ j : Fin k, X j) → Z} {c : ℕ} (hsub : D₁ ⊆ D₂)
    (h : HasNIHComplexityOn D₂ f c) : HasNIHComplexityOn D₁ f c :=
  let ⟨P, hP⟩ := h; ⟨P, hP.mono hsub⟩

/-- Deterministic $k$-player NIH communication complexity of `f` on promise domain `D`. -/
noncomputable def nihComplexityOn (D : Set (∀ j : Fin k, X j))
    (f : (∀ j : Fin k, X j) → Z) : ℕ :=
  sInf {c : ℕ | HasNIHComplexityOn D f c}

/-- Definitional equality unfolding `nihComplexityOn`. -/
lemma nihComplexityOn_def (D : Set (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → Z) :
    nihComplexityOn D f = sInf {c : ℕ | HasNIHComplexityOn D f c} := rfl

/-- On `Set.univ`, `nihComplexityOn` equals `nihComplexity`. -/
@[simp] lemma nihComplexityOn_univ (f : (∀ j : Fin k, X j) → Z) :
    nihComplexityOn Set.univ f = nihComplexity f := by
  simp [nihComplexityOn_def, nihComplexity_def]

/-- Any $c$-bit NIH protocol computing `f` on `D` yields `nihComplexityOn D f ≤ c`. -/
lemma nihComplexityOn_le_of_computesOn {P : NIHProtocol X Z c} {D : Set (∀ j : Fin k, X j)}
    {f : (∀ j : Fin k, X j) → Z} (hP : P.ComputesOn D f) : nihComplexityOn D f ≤ c :=
  Nat.sInf_le ⟨P, hP⟩

/-- If `f` has an NIH protocol on `D` and none of cost `< b`, then `b ≤ nihComplexityOn D f`. -/
lemma le_nihComplexityOn_of_forall_not_computesOn {D : Set (∀ j : Fin k, X j)}
    {f : (∀ j : Fin k, X j) → Z} {b c₀ : ℕ} (hEx : HasNIHComplexityOn D f c₀)
    (hLow : ∀ c < b, ¬ HasNIHComplexityOn D f c) : b ≤ nihComplexityOn D f := by
  refine le_csInf ⟨c₀, hEx⟩ fun c hc ↦ ?_
  by_contra hlt
  exact hLow c (Nat.lt_of_not_ge hlt) hc

/-- Shrinking the promise domain cannot increase `nihComplexityOn`. -/
lemma nihComplexityOn_mono {D₁ D₂ : Set (∀ j : Fin k, X j)} {f : (∀ j : Fin k, X j) → Z}
    {c₀ : ℕ} (hsub : D₁ ⊆ D₂) (hEx : HasNIHComplexityOn D₂ f c₀) :
    nihComplexityOn D₁ f ≤ nihComplexityOn D₂ f :=
  le_csInf ⟨c₀, hEx⟩ fun _ hc ↦ nihComplexityOn_le_of_computesOn (hc.choose_spec.mono hsub)

end NIHProtocols

/-! ### Promise NOF Communication Complexity -/

section PromiseNOF

variable {k c : ℕ} {X : Fin k → Type*} {Z : Type*}

/-- A NOF protocol `P` computes `f` on promise domain `D` if `P.run x = f x` for all `x ∈ D`. -/
def NOFProtocol.ComputesOn (P : NOFProtocol X Z c) (D : Set (∀ j : Fin k, X j))
    (f : (∀ j : Fin k, X j) → Z) : Prop :=
  ∀ x ∈ D, P.run x = f x

/-- Definitional equality unfolding `NOFProtocol.ComputesOn`. -/
lemma NOFProtocol.computesOn_def (P : NOFProtocol X Z c) (D : Set (∀ j : Fin k, X j))
    (f : (∀ j : Fin k, X j) → Z) :
    P.ComputesOn D f = ∀ x ∈ D, P.run x = f x := rfl

/-- Characterization of `NOFProtocol.ComputesOn`. -/
@[simp, grind =] lemma NOFProtocol.computesOn_iff {P : NOFProtocol X Z c}
    {D : Set (∀ j : Fin k, X j)} {f : (∀ j : Fin k, X j) → Z} :
    P.ComputesOn D f ↔ ∀ x ∈ D, P.run x = f x := Iff.rfl

/-- `P.ComputesOn Set.univ f` is equivalent to `P.Computes f`. -/
lemma NOFProtocol.computesOn_univ_iff {P : NOFProtocol X Z c} {f : (∀ j : Fin k, X j) → Z} :
    P.ComputesOn Set.univ f ↔ P.Computes f := by simp

/-- Monotonicity of `NOFProtocol.ComputesOn` under shrinking the promise domain. -/
lemma NOFProtocol.ComputesOn.mono {P : NOFProtocol X Z c} {D₁ D₂ : Set (∀ j : Fin k, X j)}
    {f : (∀ j : Fin k, X j) → Z} (hsub : D₁ ⊆ D₂) (hP : P.ComputesOn D₂ f) :
    P.ComputesOn D₁ f :=
  fun x hx ↦ hP x (hsub hx)

/-- Congruence of `NOFProtocol.ComputesOn` under functions agreeing on `D`. -/
lemma NOFProtocol.ComputesOn.congr {P : NOFProtocol X Z c} {D : Set (∀ j : Fin k, X j)}
    {f g : (∀ j : Fin k, X j) → Z} (hfg : ∀ x ∈ D, f x = g x) :
    P.ComputesOn D f ↔ P.ComputesOn D g :=
  ⟨fun h x hx ↦ (h x hx).trans (hfg x hx), fun h x hx ↦ (h x hx).trans (hfg x hx).symm⟩

/-- If a NOF protocol `P` computes `f` on `D`, then `P.transcriptFiber τ ∩ D` is
`f`-monochromatic. -/
theorem NOFProtocol.isMonochromaticOn_transcriptFiber {P : NOFProtocol X Z c}
    {D : Set (∀ j : Fin k, X j)} {f : (∀ j : Fin k, X j) → Z} (hP : P.ComputesOn D f)
    (τ : Fin c → Bool) :
    ∀ ⦃x y : ∀ j : Fin k, X j⦄, x ∈ D → y ∈ D →
      x ∈ P.transcriptFiber τ → y ∈ P.transcriptFiber τ → f x = f y := by
  intro x y hxD hyD hx hy
  rw [← hP x hxD, ← hP y hyD, P.run_eq_out_of_mem_transcriptFiber hx,
    P.run_eq_out_of_mem_transcriptFiber hy]

/-- A $0$-bit NOF protocol is constant on `D`. -/
lemma NOFProtocol.eq_of_computesOn_zero {P : NOFProtocol X Z 0}
    {D : Set (∀ j : Fin k, X j)} {f : (∀ j : Fin k, X j) → Z}
    (hP : P.ComputesOn D f) {x y : ∀ j : Fin k, X j} (hx : x ∈ D) (hy : y ∈ D) :
    f x = f y := by
  rw [← hP x hx, ← hP y hy, NOFProtocol.run_eq, NOFProtocol.run_eq]
  congr 1

/-- Predicate asserting that `f` admits a $c$-bit deterministic $k$-player NOF protocol on `D`. -/
def HasNOFComplexityOn (D : Set (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → Z)
    (c : ℕ) : Prop :=
  ∃ P : NOFProtocol X Z c, P.ComputesOn D f

/-- Definitional equality unfolding `HasNOFComplexityOn`. -/
lemma hasNOFComplexityOn_def (D : Set (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → Z)
    (c : ℕ) :
    HasNOFComplexityOn D f c = ∃ P : NOFProtocol X Z c, P.ComputesOn D f := rfl

/-- Characterization of `HasNOFComplexityOn`. -/
@[simp, grind =] lemma hasNOFComplexityOn_iff {D : Set (∀ j : Fin k, X j)}
    {f : (∀ j : Fin k, X j) → Z} {c : ℕ} :
    HasNOFComplexityOn D f c ↔ ∃ P : NOFProtocol X Z c, P.ComputesOn D f := Iff.rfl

/-- `HasNOFComplexityOn Set.univ f c` is equivalent to `HasNOFComplexity f c`. -/
lemma hasNOFComplexityOn_univ_iff {f : (∀ j : Fin k, X j) → Z} {c : ℕ} :
    HasNOFComplexityOn Set.univ f c ↔ HasNOFComplexity f c := by
  simp

/-- Monotonicity of `HasNOFComplexityOn` under shrinking the promise domain. -/
lemma HasNOFComplexityOn.mono {D₁ D₂ : Set (∀ j : Fin k, X j)}
    {f : (∀ j : Fin k, X j) → Z} {c : ℕ} (hsub : D₁ ⊆ D₂)
    (h : HasNOFComplexityOn D₂ f c) : HasNOFComplexityOn D₁ f c :=
  let ⟨P, hP⟩ := h; ⟨P, hP.mono hsub⟩

/-- Deterministic $k$-player NOF communication complexity of `f` on promise domain `D`. -/
noncomputable def nofComplexityOn (D : Set (∀ j : Fin k, X j))
    (f : (∀ j : Fin k, X j) → Z) : ℕ :=
  sInf {c : ℕ | HasNOFComplexityOn D f c}

/-- Definitional equality unfolding `nofComplexityOn`. -/
lemma nofComplexityOn_def (D : Set (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → Z) :
    nofComplexityOn D f = sInf {c : ℕ | HasNOFComplexityOn D f c} := rfl

/-- On `Set.univ`, `nofComplexityOn` equals `nofComplexity`. -/
@[simp] lemma nofComplexityOn_univ (f : (∀ j : Fin k, X j) → Z) :
    nofComplexityOn Set.univ f = nofComplexity f := by
  simp [nofComplexityOn_def, nofComplexity_def]

/-- Any $c$-bit NOF protocol computing `f` on `D` yields `nofComplexityOn D f ≤ c`. -/
lemma nofComplexityOn_le_of_computesOn {P : NOFProtocol X Z c} {D : Set (∀ j : Fin k, X j)}
    {f : (∀ j : Fin k, X j) → Z} (hP : P.ComputesOn D f) : nofComplexityOn D f ≤ c :=
  Nat.sInf_le ⟨P, hP⟩

/-- If `f` has an NOF protocol on `D` and none of cost `< b`, then `b ≤ nofComplexityOn D f`. -/
lemma le_nofComplexityOn_of_forall_not_computesOn {D : Set (∀ j : Fin k, X j)}
    {f : (∀ j : Fin k, X j) → Z} {b c₀ : ℕ} (hEx : HasNOFComplexityOn D f c₀)
    (hLow : ∀ c < b, ¬ HasNOFComplexityOn D f c) : b ≤ nofComplexityOn D f := by
  refine le_csInf ⟨c₀, hEx⟩ fun c hc ↦ ?_
  by_contra hlt
  exact hLow c (Nat.lt_of_not_ge hlt) hc

/-- Shrinking the promise domain cannot increase `nofComplexityOn`. -/
lemma nofComplexityOn_mono {D₁ D₂ : Set (∀ j : Fin k, X j)} {f : (∀ j : Fin k, X j) → Z}
    {c₀ : ℕ} (hsub : D₁ ⊆ D₂) (hEx : HasNOFComplexityOn D₂ f c₀) :
    nofComplexityOn D₁ f ≤ nofComplexityOn D₂ f :=
  le_csInf ⟨c₀, hEx⟩ fun _ hc ↦ nofComplexityOn_le_of_computesOn (hc.choose_spec.mono hsub)

end PromiseNOF

/-! ### Two-Player Fooling Bounds and Model Bridges -/

section Bridges

/-- **Two-Player NIH Fooling-Set Lower Bound**: if a $c$-bit adaptive $2$-player NIH protocol on
`pairDom X Y` computes `f` on `Set.univ`, then every finite fooling set `F ⊆ X × Y` has
`F.card ≤ 2 ^ c`. -/
theorem NIHProtocol.card_foolingSet_le_two_pow.{u} {X Y Z : Type u} {c : ℕ}
    {P : NIHProtocol (pairDom X Y) Z c} {f : X × Y → Z}
    (hP : P.Computes (f ∘ pairDomEquiv X Y)) {F : Finset (X × Y)}
    (hF : IsFoolingSet f (F : Set (X × Y))) : F.card ≤ 2 ^ c := by
  classical
  have hinj : Set.InjOn (fun p : X × Y ↦ P.transcript ((pairDomEquiv X Y).symm p))
      (F : Set (X × Y)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    let τ := P.transcript ((pairDomEquiv X Y).symm p₁)
    have hrect : IsCombRectangle (pairDomEquiv X Y '' P.transcriptFiber τ) := by
      have himg : pairDomEquiv X Y '' P.transcriptFiber τ =
          (pairDomEquiv X Y).symm ⁻¹' P.transcriptFiber τ := by
        ext p
        rw [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rwa [Equiv.symm_apply_apply]
        · intro hp
          exact ⟨(pairDomEquiv X Y).symm p, hp, Equiv.apply_symm_apply _ _⟩
      rw [himg, ← isCombBox_iff_isCombRectangle]
      have hpre : pairDomEquiv X Y ⁻¹' ((pairDomEquiv X Y).symm ⁻¹' P.transcriptFiber τ) =
          P.transcriptFiber τ := by
        ext x; simp
      rw [hpre]
      exact P.isCombBox_transcriptFiber τ
    have hmono : IsMonochromatic f (pairDomEquiv X Y '' P.transcriptFiber τ) := by
      intro q₁ q₂ hq₁ hq₂
      rcases hq₁ with ⟨x₁, hx₁, rfl⟩
      rcases hq₂ with ⟨x₂, hx₂, rfl⟩
      have h1 : f (pairDomEquiv X Y x₁) = P.run x₁ := (hP x₁).symm
      have h2 : f (pairDomEquiv X Y x₂) = P.run x₂ := (hP x₂).symm
      rw [h1, h2, P.run_eq_out_of_mem_transcriptFiber hx₁,
        P.run_eq_out_of_mem_transcriptFiber hx₂]
    have hmem₁ : p₁ ∈ pairDomEquiv X Y '' P.transcriptFiber τ :=
      ⟨(pairDomEquiv X Y).symm p₁, rfl, Equiv.apply_symm_apply _ _⟩
    have hmem₂ : p₂ ∈ pairDomEquiv X Y '' P.transcriptFiber τ :=
      ⟨(pairDomEquiv X Y).symm p₂, heq.symm, Equiv.apply_symm_apply _ _⟩
    exact subsingleton_inter_of_isCombRectangle_of_isFoolingSet hrect hmono hF
      ⟨hmem₁, hp₁⟩ ⟨hmem₂, hp₂⟩
  calc
    F.card = (F.image (fun p : X × Y ↦ P.transcript ((pairDomEquiv X Y).symm p))).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin c → Bool) := Finset.card_le_univ _
    _ = 2 ^ c := by simp

/-- **Two-Player NOF Fooling-Set Lower Bound**: if a $c$-bit $2$-player NOF protocol on
`pairDom X Y` computes `f` (where `pairDomEquiv X Y ⁻¹' (F : Set _)` is a fooling set), then
`F.card ≤ 2 ^ c`. -/
theorem NOFProtocol.card_foolingSet_le_two_pow.{u} {X Y Z : Type u} {c : ℕ}
    {P : NOFProtocol (pairDom X Y) Z c} {f : X × Y → Z}
    (hP : P.Computes (f ∘ pairDomEquiv X Y)) {F : Finset (X × Y)}
    (hF : IsFoolingSet f (F : Set (X × Y))) : F.card ≤ 2 ^ c := by
  classical
  have hinj : Set.InjOn (fun p : X × Y ↦ P.transcript ((pairDomEquiv X Y).symm p))
      (F : Set (X × Y)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    let τ := P.transcript ((pairDomEquiv X Y).symm p₁)
    have hrect : IsCombRectangle (pairDomEquiv X Y '' P.transcriptFiber τ) := by
      have himg : pairDomEquiv X Y '' P.transcriptFiber τ =
          (pairDomEquiv X Y).symm ⁻¹' P.transcriptFiber τ := by
        ext p
        rw [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rwa [Equiv.symm_apply_apply]
        · intro hp
          exact ⟨(pairDomEquiv X Y).symm p, hp, Equiv.apply_symm_apply _ _⟩
      rw [himg, ← isCylinderIntersection_iff_isCombRectangle]
      have hpre : pairDomEquiv X Y ⁻¹' ((pairDomEquiv X Y).symm ⁻¹' P.transcriptFiber τ) =
          P.transcriptFiber τ := by
        ext x; simp
      rw [hpre]
      exact P.isCylinderIntersection_transcriptFiber τ
    have hmono : IsMonochromatic f (pairDomEquiv X Y '' P.transcriptFiber τ) := by
      intro q₁ q₂ hq₁ hq₂
      rcases hq₁ with ⟨x₁, hx₁, rfl⟩
      rcases hq₂ with ⟨x₂, hx₂, rfl⟩
      have h1 : f (pairDomEquiv X Y x₁) = P.run x₁ := (hP x₁).symm
      have h2 : f (pairDomEquiv X Y x₂) = P.run x₂ := (hP x₂).symm
      rw [h1, h2, P.run_eq_out_of_mem_transcriptFiber hx₁,
        P.run_eq_out_of_mem_transcriptFiber hx₂]
    have hmem₁ : p₁ ∈ pairDomEquiv X Y '' P.transcriptFiber τ :=
      ⟨(pairDomEquiv X Y).symm p₁, rfl, Equiv.apply_symm_apply _ _⟩
    have hmem₂ : p₂ ∈ pairDomEquiv X Y '' P.transcriptFiber τ :=
      ⟨(pairDomEquiv X Y).symm p₂, heq.symm, Equiv.apply_symm_apply _ _⟩
    exact subsingleton_inter_of_isCombRectangle_of_isFoolingSet hrect hmono hF
      ⟨hmem₁, hp₁⟩ ⟨hmem₂, hp₂⟩
  calc
    F.card = (F.image (fun p : X × Y ↦ P.transcript ((pairDomEquiv X Y).symm p))).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin c → Bool) := Finset.card_le_univ _
    _ = 2 ^ c := by simp

/-- Canonical embedding of a $2$-player `InteractiveProtocol X Y Z c` into a $2$-player
`NIHProtocol (pairDom X Y) Z c`. -/
def InteractiveProtocol.toNIHProtocol.{u} {X Y Z : Type u} {c : ℕ}
    (Q : InteractiveProtocol X Y Z c) : NIHProtocol (pairDom X Y) Z c where
  speaker t _ := if Q.aliceSpeaks t then 0 else 1
  sendBit t i xi hist :=
    match i with
    | ⟨0, _⟩ => Q.aliceBit t xi hist
    | ⟨1, _⟩ => Q.bobBit t xi hist
  out := Q.out

/-- Partial transcripts of `Q.toNIHProtocol` match those of `Q`. -/
lemma InteractiveProtocol.partialTranscript_toNIHProtocol.{u} {X Y Z : Type u} {c : ℕ}
    (Q : InteractiveProtocol X Y Z c) (x : ∀ j : Fin 2, pairDom X Y j)
    (m : ℕ) (hm : m ≤ c) :
    Q.toNIHProtocol.partialTranscript x m hm =
      Q.partialTranscript (pairDomEquiv X Y x).1 (pairDomEquiv X Y x).2 m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    by_cases hi : i.1 < m
    · rw [NIHProtocol.partialTranscript_succ_lt _ _ _ hm hi,
        InteractiveProtocol.partialTranscript_succ_lt _ _ _ _ hm hi,
        ih (Nat.le_of_succ_le hm)]
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
      subst him
      rw [NIHProtocol.partialTranscript_succ_self,
        InteractiveProtocol.partialTranscript_succ_self,
        ih (Nat.le_of_succ_le hm), NIHProtocol.stepBit_eq, InteractiveProtocol.stepBit_eq]
      dsimp only [InteractiveProtocol.toNIHProtocol]
      cases Q.aliceSpeaks ⟨m, hm⟩ <;> simp

/-- Running `Q.toNIHProtocol` on `x` yields `Q.run (x 0) (x 1)`. -/
@[simp, grind =] lemma InteractiveProtocol.run_toNIHProtocol.{u} {X Y Z : Type u} {c : ℕ}
    (Q : InteractiveProtocol X Y Z c) (x : ∀ j : Fin 2, pairDom X Y j) :
    Q.toNIHProtocol.run x = Q.run (x 0) (x 1) := by
  change Q.toNIHProtocol.out (Q.toNIHProtocol.transcript x) =
    Q.out (Q.transcript (pairDomEquiv X Y x).1 (pairDomEquiv X Y x).2)
  rw [NIHProtocol.transcript_eq, InteractiveProtocol.transcript_eq,
    Q.partialTranscript_toNIHProtocol x c le_rfl]
  rfl

/-- `Q.toNIHProtocol` computes `f ∘ pairDomEquiv X Y` iff `Q` computes `f`. -/
lemma InteractiveProtocol.computes_toNIHProtocol_iff.{u} {X Y Z : Type u} {c : ℕ}
    (Q : InteractiveProtocol X Y Z c) (f : X × Y → Z) :
    Q.toNIHProtocol.Computes (f ∘ pairDomEquiv X Y) ↔ Q.Computes f := by
  simp only [NIHProtocol.computes_iff, InteractiveProtocol.computes_iff, Function.comp_apply,
    pairDomEquiv_apply, InteractiveProtocol.run_toNIHProtocol]
  constructor
  · intro h a b
    simpa using h ((pairDomEquiv X Y).symm (a, b))
  · intro h x
    exact h (x 0) (x 1)

/-- Simulation of any $k$-player NIH protocol ($k \ge 2$) by a $k$-player NOF protocol of the same
bit cost: NOF player `(i + 1) mod k` observes `x i` and simulates NIH player `i`. -/
def NIHProtocol.toNOFProtocol {k c : ℕ} {X : Fin k → Type*} {Z : Type*}
    (hk : 2 ≤ k) (P : NIHProtocol X Z c) : NOFProtocol X Z c where
  speaker t hist := cyclicNext hk (P.speaker t hist)
  sendBit t j others hist :=
    let i := P.speaker t hist
    if hij : j = cyclicNext hk i then
      P.sendBit t i (others i (hij ▸ (cyclicNext_ne hk i).symm)) hist
    else false
  out := P.out

/-- Partial transcripts of `P.toNOFProtocol hk` agree identically with `P`. -/
lemma NIHProtocol.partialTranscript_toNOFProtocol {k c : ℕ} {X : Fin k → Type*} {Z : Type*}
    (hk : 2 ≤ k) (P : NIHProtocol X Z c) (x : ∀ j : Fin k, X j) (m : ℕ) (hm : m ≤ c) :
    (P.toNOFProtocol hk).partialTranscript x m hm = P.partialTranscript x m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    by_cases hi : i.1 < m
    · rw [NOFProtocol.partialTranscript_succ_lt _ _ _ hm hi,
        NIHProtocol.partialTranscript_succ_lt _ _ _ hm hi, ih (Nat.le_of_succ_le hm)]
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
      subst him
      rw [NOFProtocol.partialTranscript_succ_self, NIHProtocol.partialTranscript_succ_self,
        ih (Nat.le_of_succ_le hm), NOFProtocol.stepBit_eq, NIHProtocol.stepBit_eq]
      dsimp only [NIHProtocol.toNOFProtocol]
      split_ifs with hij
      · rfl
      · exact absurd rfl hij

/-- Running `P.toNOFProtocol hk` yields the exact same output as `P.run`. -/
@[grind =] lemma NIHProtocol.run_toNOFProtocol {k c : ℕ} {X : Fin k → Type*} {Z : Type*}
    (hk : 2 ≤ k) (P : NIHProtocol X Z c) (x : ∀ j : Fin k, X j) :
    (P.toNOFProtocol hk).run x = P.run x := by
  rw [NOFProtocol.run_eq, NIHProtocol.run_eq, NOFProtocol.transcript_eq, NIHProtocol.transcript_eq,
    P.partialTranscript_toNOFProtocol hk x c le_rfl]
  rfl

/-- `P.toNOFProtocol hk` computes `f` on `D` iff `P` computes `f` on `D`. -/
lemma NIHProtocol.computesOn_toNOFProtocol_iff {k c : ℕ} {X : Fin k → Type*} {Z : Type*}
    (hk : 2 ≤ k) (P : NIHProtocol X Z c) (D : Set (∀ j : Fin k, X j))
    (f : (∀ j : Fin k, X j) → Z) :
    (P.toNOFProtocol hk).ComputesOn D f ↔ P.ComputesOn D f := by
  rw [NOFProtocol.computesOn_iff, NIHProtocol.computesOn_iff]
  exact forall₂_congr fun x _ ↦ by rw [P.run_toNOFProtocol hk x]

/-- For `2 ≤ k`, `HasNIHComplexityOn D f c` implies `HasNOFComplexityOn D f c`. -/
lemma HasNIHComplexityOn.toNOF {k c : ℕ} {X : Fin k → Type*} {Z : Type*}
    (hk : 2 ≤ k) {D : Set (∀ j : Fin k, X j)} {f : (∀ j : Fin k, X j) → Z}
    (h : HasNIHComplexityOn D f c) : HasNOFComplexityOn D f c :=
  let ⟨P, hP⟩ := h; ⟨P.toNOFProtocol hk, (P.computesOn_toNOFProtocol_iff hk D f).mpr hP⟩

/-- For `2 ≤ k`, NOF complexity is bounded above by NIH complexity whenever an NIH protocol
exists on `D`. -/
theorem nofComplexityOn_le_nihComplexityOn {k c₀ : ℕ} {X : Fin k → Type*} {Z : Type*}
    (hk : 2 ≤ k) {D : Set (∀ j : Fin k, X j)} {f : (∀ j : Fin k, X j) → Z}
    (hEx : HasNIHComplexityOn D f c₀) : nofComplexityOn D f ≤ nihComplexityOn D f :=
  le_csInf ⟨c₀, hEx⟩ fun _ hc ↦ nofComplexityOn_le_of_computesOn (hc.toNOF hk).choose_spec

end Bridges

/-! ### Non-Vacuity Witnesses and 1-Player Sharpness -/

section Witnesses

/-- Positive and negative `[Nontrivial]` witnesses for `HasNIHComplexityOn`. -/
lemma exists_hasNIHComplexityOn_and_not {α : Type*} [Nontrivial α] :
    (∃ f : (Fin 2 → α) → α, HasNIHComplexityOn Set.univ f 0) ∧
      (∃ f : (Fin 2 → α) → α, ¬ HasNIHComplexityOn Set.univ f 0) := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne α
  refine ⟨⟨fun _ ↦ u, ⟨⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun _ ↦ u⟩,
    fun _ _ ↦ rfl⟩⟩, ⟨fun x ↦ x 0, ?_⟩⟩
  rintro ⟨P, hP⟩
  exact hne (P.eq_of_computesOn_zero hP (Set.mem_univ (fun _ ↦ u)) (Set.mem_univ (fun _ ↦ v)))

/-- **Sharpness of `2 ≤ k` in `NIHProtocol.toNOFProtocol`**: for `k = 1` over any `[Nontrivial α]`,
the indicator `fun x ↦ decide (x 0 = a)` has a $1$-bit NIH protocol, yet no NOF protocol of any
bit cost `c` can compute it (since a $1$-player NOF speaker sees zero inputs). -/
theorem exists_hasNIHComplexity_one_and_forall_not_hasNOFComplexity {α : Type*} [Nontrivial α] :
    ∃ f : (Fin 1 → α) → Bool, HasNIHComplexity f 1 ∧ ∀ c : ℕ, ¬ HasNOFComplexity f c := by
  classical
  obtain ⟨a, b, hne⟩ := exists_pair_ne α
  let f : (Fin 1 → α) → Bool := fun x ↦ decide (x 0 = a)
  let P₁ : NIHProtocol (fun _ : Fin 1 ↦ α) Bool 1 :=
    ⟨fun _ _ ↦ 0, fun _ _ xi _ ↦ decide (xi = a), fun τ ↦ τ 0⟩
  refine ⟨f, ⟨P₁, fun x ↦ ?_⟩, ?_⟩
  · rw [NIHProtocol.run_eq, NIHProtocol.transcript_eq]
    change P₁.partialTranscript x (0 + 1) le_rfl ⟨0, Nat.lt_succ_self 0⟩ = f x
    rw [NIHProtocol.partialTranscript_succ_self]
    rfl
  · intro c ⟨P, hP⟩
    have htr : P.transcript (fun _ : Fin 1 ↦ a) = P.transcript (fun _ : Fin 1 ↦ b) := by
      have hpart : ∀ (m : ℕ) (hm : m ≤ c),
          P.partialTranscript (fun _ : Fin 1 ↦ a) m hm =
            P.partialTranscript (fun _ : Fin 1 ↦ b) m hm := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          funext i
          by_cases hi : i.1 < m
          · rw [NOFProtocol.partialTranscript_succ_lt _ _ _ hm hi,
              NOFProtocol.partialTranscript_succ_lt _ _ _ hm hi, ih (Nat.le_of_succ_le hm)]
          · have him : i = ⟨m, Nat.lt_succ_self m⟩ :=
              Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
            subst him
            rw [NOFProtocol.partialTranscript_succ_self, NOFProtocol.partialTranscript_succ_self,
              NOFProtocol.stepBit_eq, NOFProtocol.stepBit_eq, ih (Nat.le_of_succ_le hm)]
            let σ := P.partialTranscript (fun _ : Fin 1 ↦ b) m (Nat.le_of_succ_le hm)
            have harg : (fun (j : Fin 1) (_ : j ≠ P.speaker ⟨m, hm⟩ σ) ↦ a) =
                (fun (j : Fin 1) (_ : j ≠ P.speaker ⟨m, hm⟩ σ) ↦ b) := by
              funext j hj
              exact absurd (Subsingleton.elim j _) hj
            exact congrArg (fun g ↦ P.sendBit ⟨m, hm⟩ (P.speaker ⟨m, hm⟩ σ) g σ) harg
      exact hpart c le_rfl
    have hrun : P.run (fun _ : Fin 1 ↦ a) = P.run (fun _ : Fin 1 ↦ b) := by
      rw [NOFProtocol.run_eq, NOFProtocol.run_eq, htr]
    rw [hP _, hP _] at hrun
    have ha : f (fun _ : Fin 1 ↦ a) = true := by simp [f]
    have hb : f (fun _ : Fin 1 ↦ b) = false := by simp [f, hne.symm]
    rw [ha, hb] at hrun
    exact Bool.noConfusion hrun

end Witnesses

end CommunicationComplexity
