module

public import PaperLib.Computability.Simple.Hypersimple
public import PaperLib.Computability.TuringDegree.Basic
public import TauCeti.Computability.Hierarchy.Basic

import PaperLib.Computability.TuringDegree.LimitApproximation
import PaperLib.Computability.TuringDegree.DeltaTwo

/-!
# Self-Moduli of Computation, Soare's $\Delta^0_2$ Computation Function Theorem, and Miller–Martin

Whereas computably enumerable sets admit stage approximations whose canonical least modulus is
computable in the set itself, arbitrary $\Delta^0_2$ sets need not admit an $A$-computable modulus
of convergence for any computable approximation. Solovay and Soare observed that every
$\Delta^0_2(Z)$ set $A$ admits a **self-modulus** (or **computation function**) relative to $Z$:
an $(A \oplus Z)$-computable total function $c : \mathbb{N} \to \mathbb{N}$ such that *every*
total function $g : \mathbb{N} \to \mathbb{N}$ eventually dominating $c$ computes $A$ relative to
$Z$.

This module develops self-moduli of computation and proves Soare's $\Delta^0_2$ Computation
Function Theorem and the Miller–Martin hyperimmune-degree theorem under standard Lean axioms:

1. **Self-moduli of computation** (`PaperLib.Set.IsSelfModulusIn`, `PaperLib.Set.IsSelfModulus`):
   relativized and unrelativized self-moduli, equivalence with `(Set.funGraph g).join Z`,
   reduction of `Z = ∅` to `PaperLib.Set.IsSelfModulus`, Turing equivalence
   `PaperLib.Set.IsSelfModulus.turingEquivalent_self`, equivalence of eventual domination
   `c ≤ᶠ[Filter.atTop] g` with global domination `∀ x, c x ≤ g x` via finite prefix patching,
   upward eventual-domination closure, oracle/function congruence, computable zero-modulus
   characterizations, and halting-jump counterexamples.
2. **Soare's $\Delta^0_2$ Computation Function Theorem**
   (`PaperLib.Set.exists_isSelfModulusIn_of_isDelta_two`,
   `PaperLib.Set.exists_isSelfModulus_of_isDelta_two`): for $A \in \Delta^0_2(Z)$ (equivalently
   $A \le_{\mathrm{T}} Z'$), the next-agreement stage
   $c(s) := \min\{t > s \mid \forall y \le s,\, f_t(y) = \chi_A(y)\}$ of a uniformly
   $Z$-computable `{0, 1}`-valued limit approximation to $\chi_A$ is $(A \oplus Z)$-computable,
   and any $g$ dominating $c$ computes $\chi_A(x)$ relative to $Z$ via bounded-interval constancy.
3. **Miller–Martin Theorem (1968)**
   (`PaperLib.Set.IsSelfModulus.not_eventuallyLE_of_not_computablePred`,
   `PaperLib.Set.exists_hyperimmune_turingEquivalent_of_isDelta_two`): every self-modulus of a
   noncomputable set escapes eventual domination by all computable functions, and parity-coding
   $\chi_A$ into a strictly increasing $A$-computable majorant yields a hyperimmune set
   $H \equiv_{\mathrm{T}} A$; thus no noncomputable $\Delta^0_2$ set has hyperimmune-free degree.

## Main declarations

- `PaperLib.Set.IsSelfModulusIn`, `PaperLib.Set.IsSelfModulus`: relativized and unrelativized
  self-moduli.
- `PaperLib.Set.isSelfModulusIn_empty_iff`,
  `PaperLib.Set.isSelfModulusIn_iff_turingReducible_join_funGraph`,
  `PaperLib.Set.isSelfModulusIn_iff_forall_le`, `PaperLib.Set.isSelfModulus_iff_forall_le`:
  empty-oracle reduction, graph-join characterization, and eventual-vs.-global domination
  equivalence.
- `PaperLib.Set.IsSelfModulusIn.of_eventuallyLE`, `PaperLib.Set.IsSelfModulus.of_eventuallyLE`,
  `PaperLib.Set.isSelfModulusIn_congr`, `PaperLib.Set.isSelfModulus_congr`,
  `PaperLib.Set.isSelfModulusIn_congr_eventuallyEq`,
  `PaperLib.Set.isSelfModulus_congr_eventuallyEq`, `PaperLib.Set.isSelfModulusIn_zero_iff`,
  `PaperLib.Set.isSelfModulus_zero_iff`, `PaperLib.Set.not_isSelfModulusIn_jump_zero`,
  `PaperLib.Set.not_isSelfModulus_jump_empty_zero`: closure, congruence, computable zero-modulus
  characterizations, and halting-jump counterexamples.
- `PaperLib.Set.exists_isSelfModulusIn_of_isDelta_two`,
  `PaperLib.Set.exists_isSelfModulusIn_of_turingReducible_jump`,
  `PaperLib.Set.exists_isSelfModulus_of_isDelta_two`,
  `PaperLib.Set.exists_isSelfModulus_of_turingReducible_jump_empty`: Soare's $\Delta^0_2$
  Computation Function Theorem in relativized and unrelativized hierarchy and jump forms.
- `PaperLib.Set.IsSelfModulusIn.frequently_lt_of_not_turingReducible`,
  `PaperLib.Set.IsSelfModulus.not_eventuallyLE_of_not_computablePred`,
  `PaperLib.Set.IsSelfModulus.frequently_lt_of_not_computablePred`,
  `PaperLib.Set.IsSelfModulus.exists_hyperimmune_turingEquivalent`,
  `PaperLib.Set.exists_hyperimmune_turingEquivalent_of_isDelta_two`,
  `PaperLib.Set.exists_hyperimmune_turingEquivalent_of_turingReducible_jump_empty`,
  `PaperLib.Set.exists_hyperimmune_turingReducible_of_isDelta_two`: escape from computable
  domination and the Miller–Martin theorem (1968).
-/

public section

namespace PaperLib.Set

open Encodable Filter PaperLib.Approximation PaperLib.ArithmeticalHierarchy
open scoped Computability

/-! ### Internal oracle-computability and finite-patching helpers -/

private theorem turingReducible_coe_of_eventuallyEq {g₁ g₂ : ℕ → ℕ}
    (h : g₁ =ᶠ[Filter.atTop] g₂) : (g₁ : ℕ →. ℕ) ≤ᵀ (g₂ : ℕ →. ℕ) :=
  computableIn_of_eventuallyEq (RecursiveIn.oracle (g₂ : ℕ →. ℕ) rfl) h.symm

private theorem turingJoin_oracle_empty_turingEquivalent (f : ℕ →. ℕ) :
    f.turingJoin (∅ : Set ℕ).oracle ≡ᵀ f :=
  ⟨PFun.turingJoin_turingReducible .rfl (Set.empty_turingReducible f), .turingJoin_left f _⟩

private theorem oracle_join_empty_turingEquivalent (A : Set ℕ) :
    (A.join ∅).oracle ≡ᵀ A.oracle :=
  ⟨Set.join_turingReducible .rfl (Set.empty_turingReducible A.oracle),
   Set.turingReducible_join_left⟩

private theorem oracle_join_turingEquivalent {A₁ A₂ B₁ B₂ : Set ℕ}
    (hA : A₁.oracle ≡ᵀ A₂.oracle) (hB : B₁.oracle ≡ᵀ B₂.oracle) :
    (A₁.join B₁).oracle ≡ᵀ (A₂.join B₂).oracle :=
  ⟨Set.join_turingReducible (hA.1.trans Set.turingReducible_join_left)
      (hB.1.trans Set.turingReducible_join_right),
   Set.join_turingReducible (hA.2.trans Set.turingReducible_join_left)
      (hB.2.trans Set.turingReducible_join_right)⟩

private theorem turingJoin_coe_turingEquivalent_join_funGraph (g : ℕ → ℕ) (Z : Set ℕ) :
    PFun.turingJoin (g : ℕ →. ℕ) Z.oracle ≡ᵀ ((Set.funGraph g).join Z).oracle := by
  have h1 : PFun.turingJoin (g : ℕ →. ℕ) Z.oracle ≡ᵀ
      PFun.turingJoin (Set.funGraph g).oracle Z.oracle :=
    TuringEquivalent.turingJoin (Set.oracle_funGraph_turingEquivalent g).symm .rfl
  have h2 : PFun.turingJoin (Set.funGraph g).oracle Z.oracle ≡ᵀ
      ((Set.funGraph g).turingJoin Z).oracle :=
    (Set.oracle_turingJoin_turingEquivalent (Set.funGraph g) Z).symm
  rw [Set.turingJoin_eq_join] at h2
  exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

private theorem computableIn_find_bool {O : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {q : α × ℕ → Bool} (hq : ComputableIn O q) (hex : ∀ x, ∃ y, q (x, y) = true) :
    ComputableIn O (fun x ↦ Nat.find (hex x)) := by
  classical
  have hnot : ComputableIn O (fun a : α × ℕ ↦ !q a) := Primrec.not.computableIn.comp hq
  refine (Nat.RecursiveIn.rfind hnot).of_eq fun m ↦ ?_
  cases e : decode (α := α) m with
  | none => simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
  | some x =>
    simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
      Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some,
      encode_nat]
    have hrfind : (Nat.rfind fun y ↦ Part.some (decide (encode (!q (x, y)) = 0))) =
        Nat.rfind fun y ↦ Part.some (q (x, y)) := by
      congr 1; funext y; cases q (x, y) <;> rfl
    rw [hrfind, Part.eq_some_iff]
    exact Nat.mem_rfind.2 ⟨by simp [Nat.find_spec (hex x)],
      fun {y} hy ↦ by simp [Bool.eq_false_iff.2 (Nat.find_min (hex x) hy)]⟩

private theorem computableIn_forall_le_bool {O : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {bound : α → ℕ} {p : α → ℕ → Bool}
    (hb : ComputableIn O bound) (hp : ComputableIn₂ O p) :
    ComputableIn O (fun a ↦ decide (∀ y ≤ bound a, p a y = true)) := by
  have hg : ComputableIn O (fun a ↦ p a 0) :=
    hp.comp (ComputableIn.id.pair (ComputableIn.const 0))
  have hh : ComputableIn₂ O (fun (a : α) (yb : ℕ × Bool) ↦ yb.2 && p a (yb.1 + 1)) :=
    Primrec.and.computableIn.comp ((ComputableIn.snd.comp ComputableIn.snd).pair
      (hp.comp (ComputableIn.fst.pair
        (Primrec.succ.computableIn.comp (ComputableIn.fst.comp ComputableIn.snd)))))
  refine (ComputableIn.nat_rec hb hg hh).of_eq fun a ↦ ?_
  suffices hrec :
      Nat.rec (motive := fun _ ↦ Bool) (p a 0) (fun y acc ↦ acc && p a (y + 1)) (bound a) =
        decide (∀ y ≤ bound a, p a y = true) by dsimp only; rw [hrec]
  generalize bound a = n
  induction n with
  | zero => cases hp0 : p a 0 <;> simp [hp0]
  | succ n ih =>
    change (Nat.rec (motive := fun _ ↦ Bool) (p a 0) (fun y acc ↦ acc && p a (y + 1)) n &&
        p a (n + 1)) = decide (∀ y ≤ n + 1, p a y = true)
    rw [ih, Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨h1, h2⟩ y hy ↦ ?_, fun h ↦ ⟨fun y hy ↦ h y (Nat.le_succ_of_le hy), h _ le_rfl⟩⟩
    rcases Nat.of_le_succ hy with hyn | rfl
    · exact h1 y hyn
    · exact h2

private theorem range_turingReducible_of_strictMono {A : Set ℕ} {h : ℕ → ℕ}
    (hh_mono : StrictMono h) (hh_comp : ComputableIn {A.oracle} h) :
    (Set.range h).oracle ≤ᵀ A.oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hneq : ComputableIn₂ {A.oracle} (fun x k : ℕ ↦ decide (h k ≠ x)) :=
    (Primrec.not.comp Primrec.eq.decide).computableIn.comp
      ((hh_comp.comp ComputableIn.snd).pair ComputableIn.fst)
  have hall : ComputableIn {A.oracle} (fun x : ℕ ↦ decide (∀ k ≤ x, (decide (h k ≠ x)) = true)) :=
    computableIn_forall_le_bool ComputableIn.id hneq
  have hmem : ComputableIn {A.oracle}
      (fun x : ℕ ↦ cond (!decide (∀ k ≤ x, decide (h k ≠ x) = true)) (1 : ℕ) 0) :=
    (Primrec.cond Primrec.not (Primrec.const 1) (Primrec.const 0)).computableIn.comp hall
  refine hmem.of_eq fun x ↦ ?_
  change Part.some (cond (!decide (∀ k ≤ x, decide (h k ≠ x) = true)) 1 0) =
    Part.some ((Set.range h).indicator (1 : ℕ → ℕ) x)
  congr 1
  by_cases hx : x ∈ Set.range h
  · obtain ⟨k, rfl⟩ := hx
    have hdec : decide (∀ j ≤ h k, decide (h j ≠ h k) = true) = false :=
      decide_eq_false_iff_not.2 fun ha ↦ by simpa using ha k (hh_mono.id_le k)
    rw [hdec]; simp
  · have hdec : decide (∀ j ≤ x, decide (h j ≠ x) = true) = true :=
      decide_eq_true_iff.2 fun j _ ↦ decide_eq_true_iff.2 fun hj ↦ hx ⟨j, hj⟩
    rw [hdec]; simp [hx]

private theorem computableIn_oracle_nth {X : Set ℕ} (hX : X.Infinite) :
    ComputableIn {X.oracle} (Nat.nth (· ∈ X)) := by
  classical
  have hX' : (Set.ofPred (· ∈ X)).Infinite := hX
  have hEx0 : ∃ m, m ∈ X := hX.nonempty
  have hExStep : ∀ b : ℕ, ∃ m, (decide (b < m) && (X.indicator (1 : ℕ → ℕ) m == 1)) = true :=
    fun b ↦ let ⟨m, hmX, hbm⟩ := hX.exists_gt b; ⟨m, by simp [hbm, hmX]⟩
  have hPred : ComputableIn {X.oracle}
      (fun p : ℕ × ℕ ↦ decide (p.1 < p.2) && (X.indicator (1 : ℕ → ℕ) p.2 == 1)) := by
    have hmem : ComputableIn {X.oracle} (fun p : ℕ × ℕ ↦ X.indicator (1 : ℕ → ℕ) p.2 == 1) :=
      (Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn.comp
        (X.computableIn_indicator.comp ComputableIn.snd)
    exact Primrec.and.computableIn.comp (Primrec.nat_lt.decide.computableIn.pair hmem)
  let step : ℕ → ℕ := fun b ↦ Nat.find (hExStep b)
  have hStepComp : ComputableIn {X.oracle} step := computableIn_find_bool hPred hExStep
  let g : ℕ → ℕ := fun n ↦ Nat.rec (motive := fun _ ↦ ℕ) (Nat.find hEx0) (fun _ ih ↦ step ih) n
  have hStepRec : ComputableIn₂ {X.oracle} (fun (_ : ℕ) (p : ℕ × ℕ) ↦ step p.2) :=
    hStepComp.comp (ComputableIn.snd.comp ComputableIn.snd)
  have hgComp : ComputableIn {X.oracle} g :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const (Nat.find hEx0)) hStepRec
  refine hgComp.of_eq fun n ↦ ?_
  change Part.some (g n) = Part.some (Nat.nth (· ∈ X) n)
  congr 1
  induction n with
  | zero => simpa [g] using (Nat.nth_zero_of_exists (p := (· ∈ X)) hEx0).symm
  | succ n ih =>
    have hspec_raw := Nat.find_spec (hExStep (g n))
    change (decide (g n < step (g n)) &&
      (X.indicator (1 : ℕ → ℕ) (step (g n)) == 1)) = true at hspec_raw
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hspec_raw
    have hspecX : step (g n) ∈ X := by by_contra hnm; simp [hnm] at hspec_raw
    have hmin : ∀ m, m < step (g n) → ¬ (g n < m ∧ m ∈ X) := fun m hm ⟨hgm, hmX⟩ ↦ by
      have hfalse := Bool.eq_false_iff.2 (Nat.find_min (hExStep (g n)) hm)
      simp [hgm, hmX] at hfalse
    change step (g n) = Nat.nth (· ∈ X) (n + 1)
    apply le_antisymm
    · refine not_lt.1 fun hlt ↦ hmin _ hlt ⟨?_, Nat.nth_mem_of_infinite hX' (n + 1)⟩
      rw [ih]; exact (Nat.nth_lt_nth hX').2 (Nat.lt_succ_self n)
    · rw [Nat.nth_add_one_le_iff hX' hspecX, ← ih]; exact hspec_raw.1

/-! ### Self-moduli of computation relative to a base oracle -/

/-- A function `c : ℕ → ℕ` is a **self-modulus of computation for `A` relative to `Z`** if `c` is
computable in `(A.join Z).oracle` and every total function `g : ℕ → ℕ` eventually dominating `c`
(`c ≤ᶠ[Filter.atTop] g`) computes `A` together with `Z`
(`A.oracle ≤ᵀ PFun.turingJoin (g : ℕ →. ℕ) Z.oracle`). -/
def IsSelfModulusIn (Z A : Set ℕ) (c : ℕ → ℕ) : Prop :=
  ComputableIn {(A.join Z).oracle} c ∧
    ∀ g : ℕ → ℕ, c ≤ᶠ[Filter.atTop] g → A.oracle ≤ᵀ PFun.turingJoin (g : ℕ →. ℕ) Z.oracle

/-- Definitional equality for `PaperLib.Set.IsSelfModulusIn`. -/
theorem isSelfModulusIn_def (Z A : Set ℕ) (c : ℕ → ℕ) :
    IsSelfModulusIn Z A c =
      (ComputableIn {(A.join Z).oracle} c ∧
        ∀ g : ℕ → ℕ, c ≤ᶠ[Filter.atTop] g →
          A.oracle ≤ᵀ PFun.turingJoin (g : ℕ →. ℕ) Z.oracle) := by rfl

/-- Unfolding characterization of `PaperLib.Set.IsSelfModulusIn`. -/
theorem isSelfModulusIn_iff {Z A : Set ℕ} {c : ℕ → ℕ} :
    IsSelfModulusIn Z A c ↔
      ComputableIn {(A.join Z).oracle} c ∧
        ∀ g : ℕ → ℕ, c ≤ᶠ[Filter.atTop] g →
          A.oracle ≤ᵀ PFun.turingJoin (g : ℕ →. ℕ) Z.oracle := by rfl

/-- A function `c : ℕ → ℕ` is a **self-modulus of computation for `A`** if `c` is computable in
`A.oracle` and every total function `g : ℕ → ℕ` eventually dominating `c` (`c ≤ᶠ[Filter.atTop] g`)
computes `A` (`A.oracle ≤ᵀ (g : ℕ →. ℕ)`). -/
def IsSelfModulus (A : Set ℕ) (c : ℕ → ℕ) : Prop :=
  ComputableIn {A.oracle} c ∧ ∀ g : ℕ → ℕ, c ≤ᶠ[Filter.atTop] g → A.oracle ≤ᵀ (g : ℕ →. ℕ)

/-- Definitional equality for `PaperLib.Set.IsSelfModulus`. -/
theorem isSelfModulus_def (A : Set ℕ) (c : ℕ → ℕ) :
    IsSelfModulus A c =
      (ComputableIn {A.oracle} c ∧
        ∀ g : ℕ → ℕ, c ≤ᶠ[Filter.atTop] g → A.oracle ≤ᵀ (g : ℕ →. ℕ)) := by rfl

/-- Unfolding characterization of `PaperLib.Set.IsSelfModulus`. -/
theorem isSelfModulus_iff {A : Set ℕ} {c : ℕ → ℕ} :
    IsSelfModulus A c ↔
      ComputableIn {A.oracle} c ∧
        ∀ g : ℕ → ℕ, c ≤ᶠ[Filter.atTop] g → A.oracle ≤ᵀ (g : ℕ →. ℕ) := by rfl

/-- A self-modulus `c` for `A` relative to `Z` is computable in `(A.join Z).oracle`. -/
theorem IsSelfModulusIn.computableIn {Z A : Set ℕ} {c : ℕ → ℕ}
    (hc : IsSelfModulusIn Z A c) : ComputableIn {(A.join Z).oracle} c := hc.1

/-- Every total `g` eventually dominating a `Z`-relative self-modulus `c` for `A` computes `A`
relative to `Z`. -/
theorem IsSelfModulusIn.turingReducible {Z A : Set ℕ} {c g : ℕ → ℕ}
    (hc : IsSelfModulusIn Z A c) (hg : c ≤ᶠ[Filter.atTop] g) :
    A.oracle ≤ᵀ PFun.turingJoin (g : ℕ →. ℕ) Z.oracle := hc.2 g hg

/-- Every total `g` globally dominating a `Z`-relative self-modulus `c` for `A` computes `A`
relative to `Z`. -/
theorem IsSelfModulusIn.turingReducible_of_forall_le {Z A : Set ℕ} {c g : ℕ → ℕ}
    (hc : IsSelfModulusIn Z A c) (hg : ∀ x, c x ≤ g x) :
    A.oracle ≤ᵀ PFun.turingJoin (g : ℕ →. ℕ) Z.oracle :=
  hc.2 g (Filter.Eventually.of_forall hg)

/-- A `Z`-relative self-modulus `c` for `A` satisfies
`PFun.turingJoin (c : ℕ →. ℕ) Z.oracle ≡ᵀ (A.join Z).oracle`. -/
theorem IsSelfModulusIn.turingEquivalent_self {Z A : Set ℕ} {c : ℕ → ℕ}
    (hc : IsSelfModulusIn Z A c) :
    PFun.turingJoin (c : ℕ →. ℕ) Z.oracle ≡ᵀ (A.join Z).oracle :=
  ⟨PFun.turingJoin_turingReducible hc.computableIn Set.turingReducible_join_right,
   Set.join_turingReducible (hc.turingReducible EventuallyLE.rfl) (.turingJoin_right _ _)⟩

/-- A self-modulus `c` for `A` is computable in `A.oracle`. -/
theorem IsSelfModulus.computableIn {A : Set ℕ} {c : ℕ → ℕ} (hc : IsSelfModulus A c) :
    ComputableIn {A.oracle} c := hc.1

/-- Every total function `g` eventually dominating a self-modulus `c` for `A` computes `A`. -/
theorem IsSelfModulus.turingReducible {A : Set ℕ} {c g : ℕ → ℕ} (hc : IsSelfModulus A c)
    (hg : c ≤ᶠ[Filter.atTop] g) : A.oracle ≤ᵀ (g : ℕ →. ℕ) := hc.2 g hg

/-- Every total function `g` globally dominating a self-modulus `c` for `A` computes `A`. -/
theorem IsSelfModulus.turingReducible_of_forall_le {A : Set ℕ} {c g : ℕ → ℕ}
    (hc : IsSelfModulus A c) (hg : ∀ x, c x ≤ g x) : A.oracle ≤ᵀ (g : ℕ →. ℕ) :=
  hc.2 g (Filter.Eventually.of_forall hg)

/-- Every self-modulus `c` for `A` computes `A` (`A.oracle ≤ᵀ (c : ℕ →. ℕ)`). -/
theorem IsSelfModulus.turingReducible_self {A : Set ℕ} {c : ℕ → ℕ} (hc : IsSelfModulus A c) :
    A.oracle ≤ᵀ (c : ℕ →. ℕ) := hc.turingReducible EventuallyLE.rfl

/-- Every self-modulus `c` for `A` is Turing equivalent to `A`. -/
theorem IsSelfModulus.turingEquivalent_self {A : Set ℕ} {c : ℕ → ℕ} (hc : IsSelfModulus A c) :
    (c : ℕ →. ℕ) ≡ᵀ A.oracle := ⟨hc.computableIn, hc.turingReducible_self⟩

/-- At the empty base oracle `Z = ∅`, `PaperLib.Set.IsSelfModulusIn ∅ A c` coincides with
`PaperLib.Set.IsSelfModulus A c`. -/
@[simp, grind =]
theorem isSelfModulusIn_empty_iff {A : Set ℕ} {c : ℕ → ℕ} :
    IsSelfModulusIn ∅ A c ↔ IsSelfModulus A c := by
  rw [isSelfModulusIn_iff, isSelfModulus_iff]
  have hjoin := oracle_join_empty_turingEquivalent A
  refine ⟨fun ⟨hc, hdom⟩ ↦ ⟨ComputableIn.mono_oracle hjoin.1 hc, fun g hg ↦
      (hdom g hg).trans (turingJoin_oracle_empty_turingEquivalent _).1⟩,
    fun ⟨hc, hdom⟩ ↦ ⟨ComputableIn.mono_oracle hjoin.2 hc, fun g hg ↦
      (hdom g hg).trans (turingJoin_oracle_empty_turingEquivalent _).2⟩⟩

/-- Equivalent formulation of `PaperLib.Set.IsSelfModulusIn` via the set-oracle parity join
`((Set.funGraph g).join Z).oracle`. -/
theorem isSelfModulusIn_iff_turingReducible_join_funGraph {Z A : Set ℕ} {c : ℕ → ℕ} :
    IsSelfModulusIn Z A c ↔
      ComputableIn {(A.join Z).oracle} c ∧
        ∀ g : ℕ → ℕ, c ≤ᶠ[Filter.atTop] g → A.oracle ≤ᵀ ((Set.funGraph g).join Z).oracle := by
  rw [isSelfModulusIn_iff]
  refine and_congr_right' (forall_congr' fun g ↦ imp_congr_right fun _ ↦ ?_)
  have heq := turingJoin_coe_turingEquivalent_join_funGraph g Z
  exact ⟨fun h ↦ h.trans heq.1, fun h ↦ h.trans heq.2⟩

/-- **Equivalence between eventual domination and global domination (`IsSelfModulusIn`).**
Replacing eventual domination `c ≤ᶠ[Filter.atTop] g` by global domination `∀ x, c x ≤ g x` yields
an equivalent self-modulus condition via finite-prefix patching. -/
theorem isSelfModulusIn_iff_forall_le {Z A : Set ℕ} {c : ℕ → ℕ} :
    IsSelfModulusIn Z A c ↔
      ComputableIn {(A.join Z).oracle} c ∧
        ∀ g : ℕ → ℕ, (∀ x, c x ≤ g x) → A.oracle ≤ᵀ PFun.turingJoin (g : ℕ →. ℕ) Z.oracle := by
  rw [isSelfModulusIn_iff]
  refine and_congr_right'
    ⟨fun h g hg ↦ h g (Filter.Eventually.of_forall hg), fun h g₀ hg₀ ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hg₀
  let g : ℕ → ℕ := fun x ↦ if x < x₀ then c x else g₀ x
  have hle : ∀ x, c x ≤ g x := fun x ↦ by
    dsimp only [g]; split_ifs with hx
    · exact le_rfl
    · exact hx₀ x (Nat.le_of_not_lt hx)
  have heq : g =ᶠ[Filter.atTop] g₀ :=
    (eventually_ge_atTop x₀).mono fun x hx ↦ by simp [g, Nat.not_lt_of_ge hx]
  exact (h g hle).trans
    (TuringReducible.turingJoin (turingReducible_coe_of_eventuallyEq heq) .rfl)

/-- **Equivalence between eventual domination and global domination (`IsSelfModulus`).**
Replacing eventual domination `c ≤ᶠ[Filter.atTop] g` by global domination `∀ x, c x ≤ g x` yields
an equivalent unrelativized self-modulus condition. -/
theorem isSelfModulus_iff_forall_le {A : Set ℕ} {c : ℕ → ℕ} :
    IsSelfModulus A c ↔
      ComputableIn {A.oracle} c ∧ ∀ g : ℕ → ℕ, (∀ x, c x ≤ g x) → A.oracle ≤ᵀ (g : ℕ →. ℕ) := by
  rw [← isSelfModulusIn_empty_iff, isSelfModulusIn_iff_forall_le]
  have hjoin := oracle_join_empty_turingEquivalent A
  refine and_congr ⟨ComputableIn.mono_oracle hjoin.1, ComputableIn.mono_oracle hjoin.2⟩
    (forall_congr' fun g ↦ imp_congr_right fun _ ↦ ?_)
  have hemp := turingJoin_oracle_empty_turingEquivalent (g : ℕ →. ℕ)
  exact ⟨fun h ↦ h.trans hemp.1, fun h ↦ h.trans hemp.2⟩

/-- **Upward eventual-domination closure (`IsSelfModulusIn`).** Any `(A ⊕ Z)`-computable `c'`
eventually dominating a `Z`-relative self-modulus `c` for `A` is also one. -/
theorem IsSelfModulusIn.of_eventuallyLE {Z A : Set ℕ} {c c' : ℕ → ℕ}
    (hc : IsSelfModulusIn Z A c) (hc' : ComputableIn {(A.join Z).oracle} c')
    (hle : c ≤ᶠ[Filter.atTop] c') : IsSelfModulusIn Z A c' :=
  ⟨hc', fun _ hg ↦ hc.turingReducible (hle.trans hg)⟩

/-- Any `(A ⊕ Z)`-computable `c'` globally dominating a `Z`-relative self-modulus `c` for `A` is
also a `Z`-relative self-modulus for `A`. -/
theorem IsSelfModulusIn.mono {Z A : Set ℕ} {c c' : ℕ → ℕ}
    (hc : IsSelfModulusIn Z A c) (hc' : ComputableIn {(A.join Z).oracle} c')
    (hle : ∀ x, c x ≤ c' x) : IsSelfModulusIn Z A c' :=
  hc.of_eventuallyLE hc' (Filter.Eventually.of_forall hle)

/-- **Upward eventual-domination closure (`IsSelfModulus`).** Any `A`-computable `c'` eventually
dominating a self-modulus `c` for `A` is also a self-modulus for `A`. -/
theorem IsSelfModulus.of_eventuallyLE {A : Set ℕ} {c c' : ℕ → ℕ}
    (hc : IsSelfModulus A c) (hc' : ComputableIn {A.oracle} c')
    (hle : c ≤ᶠ[Filter.atTop] c') : IsSelfModulus A c' :=
  ⟨hc', fun _ hg ↦ hc.turingReducible (hle.trans hg)⟩

/-- Any `A`-computable `c'` globally dominating a self-modulus `c` for `A` is also one. -/
theorem IsSelfModulus.mono {A : Set ℕ} {c c' : ℕ → ℕ}
    (hc : IsSelfModulus A c) (hc' : ComputableIn {A.oracle} c')
    (hle : ∀ x, c x ≤ c' x) : IsSelfModulus A c' :=
  hc.of_eventuallyLE hc' (Filter.Eventually.of_forall hle)

/-- Transfer of `PaperLib.Set.IsSelfModulusIn` across Turing-equivalent base and target oracles. -/
theorem IsSelfModulusIn.congr_oracle {Z₁ Z₂ A₁ A₂ : Set ℕ} {c : ℕ → ℕ}
    (hZ : Z₁.oracle ≡ᵀ Z₂.oracle) (hA : A₁.oracle ≡ᵀ A₂.oracle)
    (hc : IsSelfModulusIn Z₁ A₁ c) : IsSelfModulusIn Z₂ A₂ c :=
  ⟨ComputableIn.mono_oracle (oracle_join_turingEquivalent hA hZ).1 hc.computableIn,
   fun _ hg ↦ hA.2.trans ((hc.turingReducible hg).trans (TuringReducible.turingJoin .rfl hZ.1))⟩

/-- `PaperLib.Set.IsSelfModulusIn` is invariant under replacing `Z` and `A` by Turing-equivalent
sets. -/
theorem isSelfModulusIn_congr {Z₁ Z₂ A₁ A₂ : Set ℕ} {c : ℕ → ℕ}
    (hZ : Z₁.oracle ≡ᵀ Z₂.oracle) (hA : A₁.oracle ≡ᵀ A₂.oracle) :
    IsSelfModulusIn Z₁ A₁ c ↔ IsSelfModulusIn Z₂ A₂ c :=
  ⟨fun h ↦ h.congr_oracle hZ hA, fun h ↦ h.congr_oracle hZ.symm hA.symm⟩

/-- Transfer of `PaperLib.Set.IsSelfModulus` across Turing-equivalent sets. -/
theorem IsSelfModulus.congr_oracle {A₁ A₂ : Set ℕ} {c : ℕ → ℕ}
    (hA : A₁.oracle ≡ᵀ A₂.oracle) (hc : IsSelfModulus A₁ c) : IsSelfModulus A₂ c :=
  ⟨ComputableIn.mono_oracle hA.1 hc.computableIn, fun _ hg ↦ hA.2.trans (hc.turingReducible hg)⟩

/-- `PaperLib.Set.IsSelfModulus` is invariant under replacing `A` by a Turing-equivalent set. -/
theorem isSelfModulus_congr {A₁ A₂ : Set ℕ} {c : ℕ → ℕ} (hA : A₁.oracle ≡ᵀ A₂.oracle) :
    IsSelfModulus A₁ c ↔ IsSelfModulus A₂ c :=
  ⟨fun h ↦ h.congr_oracle hA, fun h ↦ h.congr_oracle hA.symm⟩

/-- `PaperLib.Set.IsSelfModulusIn` is invariant under finite modifications
`c₁ =ᶠ[Filter.atTop] c₂`. -/
theorem isSelfModulusIn_congr_eventuallyEq {Z A : Set ℕ} {c₁ c₂ : ℕ → ℕ}
    (hc : c₁ =ᶠ[Filter.atTop] c₂) : IsSelfModulusIn Z A c₁ ↔ IsSelfModulusIn Z A c₂ :=
  ⟨fun h ↦ h.of_eventuallyLE (computableIn_of_eventuallyEq h.computableIn hc) hc.le,
   fun h ↦ h.of_eventuallyLE (computableIn_of_eventuallyEq h.computableIn hc.symm) hc.symm.le⟩

/-- `PaperLib.Set.IsSelfModulus` is invariant under finite modifications
`c₁ =ᶠ[Filter.atTop] c₂`. -/
theorem isSelfModulus_congr_eventuallyEq {A : Set ℕ} {c₁ c₂ : ℕ → ℕ}
    (hc : c₁ =ᶠ[Filter.atTop] c₂) : IsSelfModulus A c₁ ↔ IsSelfModulus A c₂ :=
  ⟨fun h ↦ h.of_eventuallyLE (computableIn_of_eventuallyEq h.computableIn hc) hc.le,
   fun h ↦ h.of_eventuallyLE (computableIn_of_eventuallyEq h.computableIn hc.symm) hc.symm.le⟩

/-- Complementation of `A` preserves `PaperLib.Set.IsSelfModulusIn Z A c`. -/
@[grind =]
theorem isSelfModulusIn_compl_iff {Z A : Set ℕ} {c : ℕ → ℕ} :
    IsSelfModulusIn Z Aᶜ c ↔ IsSelfModulusIn Z A c :=
  isSelfModulusIn_congr .rfl (Set.turingEquivalent_compl A)

/-- Complementation of `A` preserves `PaperLib.Set.IsSelfModulus A c`. -/
@[grind =]
theorem isSelfModulus_compl_iff {A : Set ℕ} {c : ℕ → ℕ} :
    IsSelfModulus Aᶜ c ↔ IsSelfModulus A c :=
  isSelfModulus_congr (Set.turingEquivalent_compl A)

/-- If `A.oracle ≤ᵀ Z.oracle`, then `fun _ ↦ 0` is a `Z`-relative self-modulus for `A`. -/
theorem isSelfModulusIn_zero_of_turingReducible {Z A : Set ℕ} (hA : A.oracle ≤ᵀ Z.oracle) :
    IsSelfModulusIn Z A (fun _ ↦ 0) :=
  ⟨ComputableIn.const 0, fun g _ ↦ hA.trans (.turingJoin_right (g : ℕ →. ℕ) Z.oracle)⟩

/-- `fun _ ↦ 0` is a `Z`-relative self-modulus for `A` if and only if `A.oracle ≤ᵀ Z.oracle`. -/
@[grind =]
theorem isSelfModulusIn_zero_iff {Z A : Set ℕ} :
    IsSelfModulusIn Z A (fun _ ↦ 0) ↔ A.oracle ≤ᵀ Z.oracle := by
  refine ⟨fun hc ↦ ?_, isSelfModulusIn_zero_of_turingReducible⟩
  have hred := hc.turingReducible_of_forall_le (g := fun _ ↦ 0) (fun _ ↦ le_rfl)
  have hzero : ((fun _ : ℕ ↦ 0 : ℕ → ℕ) : ℕ →. ℕ) ≤ᵀ Z.oracle :=
    (Computable.const 0).partrec.turingReducible
  exact hred.trans (PFun.turingJoin_turingReducible hzero .rfl)

/-- Every computable set `A : Set ℕ` admits `fun _ ↦ 0` as a self-modulus of computation. -/
theorem isSelfModulus_zero_of_computablePred {A : Set ℕ} (hA : ComputablePred (· ∈ A)) :
    IsSelfModulus A (fun _ ↦ 0) :=
  isSelfModulusIn_empty_iff.1
    (isSelfModulusIn_zero_of_turingReducible ((A.turingReducible_empty_iff).2 hA))

/-- `fun _ ↦ 0` is a self-modulus for `A` if and only if `A` is computable. -/
@[grind =]
theorem isSelfModulus_zero_iff {A : Set ℕ} :
    IsSelfModulus A (fun _ ↦ 0) ↔ ComputablePred (· ∈ A) := by
  rw [← isSelfModulusIn_empty_iff, isSelfModulusIn_zero_iff, A.turingReducible_empty_iff]

/-- The empty set admits `fun _ ↦ 0` as a self-modulus. -/
theorem isSelfModulus_empty : IsSelfModulus (∅ : Set ℕ) (fun _ ↦ 0) :=
  isSelfModulus_zero_of_computablePred ((Set.turingReducible_empty_iff ∅).1 .rfl)

/-- The Turing jump `Z.jump` does not admit `fun _ ↦ 0` as a `Z`-relative self-modulus. -/
theorem not_isSelfModulusIn_jump_zero (Z : Set ℕ) :
    ¬ IsSelfModulusIn Z Z.jump (fun _ ↦ 0) :=
  isSelfModulusIn_zero_iff.not.2 Z.not_jump_turingReducible

/-- The halting jump `(∅ : Set ℕ).jump` does not admit `fun _ ↦ 0` as a self-modulus. -/
theorem not_isSelfModulus_jump_empty_zero : ¬ IsSelfModulus (∅ : Set ℕ).jump (fun _ ↦ 0) :=
  isSelfModulus_zero_iff.not.2 Set.not_computablePred_jump_empty

/-! ### Soare's $\Delta^0_2$ Computation Function Theorem -/

/-- **Soare's $\Delta^0_2$ Computation Function Theorem (relativized hierarchy form).**
Every $\Delta^0_2(Z)$ set `A : Set ℕ` admits a self-modulus of computation `c : ℕ → ℕ` relative to
`Z`. -/
theorem exists_isSelfModulusIn_of_isDelta_two {Z A : Set ℕ}
    (hA : TauCeti.ArithmeticalHierarchy.IsDelta Z 2 (· ∈ A)) :
    ∃ c : ℕ → ℕ, IsSelfModulusIn Z A c := by
  obtain ⟨f₀, hf₀, hconv₀⟩ :=
    isDelta_two_iff_exists_converges_indicator.1 hA
  let f : ℕ → ℕ → ℕ := fun s x ↦ clampBit (f₀ s x)
  have hf : ComputableIn₂ {Z.oracle} f := PaperLib.Approximation.ComputableIn₂.clampBit_comp hf₀
  have hconv : TauCeti.Approximation.Converges f (A.indicator 1) :=
    PaperLib.Approximation.Converges.clampBit_indicator_one hconv₀
  have hex : ∀ s : ℕ, ∃ t : ℕ,
      (decide (s < t) && decide (∀ y ≤ s, (f t y == A.indicator (1 : ℕ → ℕ) y) = true)) = true :=
    fun s ↦ by
      obtain ⟨t, ht_eq, hst⟩ :=
        ((hconv.eventually_forall_mem (Finset.range (s + 1))).and (eventually_gt_atTop s)).exists
      refine ⟨t, ?_⟩; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨hst, fun y hys ↦ ht_eq y (Finset.mem_range.2 (Nat.lt_succ_of_le hys))⟩
  let c : ℕ → ℕ := fun s ↦ Nat.find (hex s)
  have hc_spec : ∀ s, s < c s ∧ ∀ y ≤ s, f (c s) y = A.indicator 1 y := fun s ↦ by
    have hs := Nat.find_spec (hex s)
    change (decide (s < c s) &&
      decide (∀ z ≤ s, (f (c s) z == A.indicator (1 : ℕ → ℕ) z) = true)) = true at hs
    simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hs
  have hc_comp : ComputableIn {(A.join Z).oracle} c := by
    let O : Set (ℕ →. ℕ) := {(A.join Z).oracle}
    have hfO : ComputableIn₂ O f := ComputableIn.mono_oracle Set.turingReducible_join_right hf
    have hAO : ComputableIn O (A.indicator 1 : ℕ → ℕ) :=
      (A.turingReducible_iff_computableIn_indicator _).1 Set.turingReducible_join_left
    have hp : ComputableIn₂ O (fun (st : ℕ × ℕ) (y : ℕ) ↦
        f st.2 y == A.indicator (1 : ℕ → ℕ) y) :=
      Primrec.beq.computableIn.comp
        ((hfO.comp ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd)).pair
          (hAO.comp ComputableIn.snd))
    have hall : ComputableIn O (fun st : ℕ × ℕ ↦
        decide (∀ y ≤ st.1, (f st.2 y == A.indicator (1 : ℕ → ℕ) y) = true)) :=
      computableIn_forall_le_bool ComputableIn.fst hp
    exact computableIn_find_bool
      (Primrec.and.computableIn.comp (Primrec.nat_lt.decide.computableIn.pair hall)) hex
  refine ⟨c, isSelfModulusIn_iff_forall_le.2 ⟨hc_comp, fun g hg ↦ ?_⟩⟩
  rw [A.turingReducible_iff_computableIn_indicator]
  let Og : Set (ℕ →. ℕ) := {PFun.turingJoin (g : ℕ →. ℕ) Z.oracle}
  have hgO : ComputableIn Og g := TuringReducible.turingJoin_left (g : ℕ →. ℕ) Z.oracle
  have hfOg : ComputableIn₂ Og f :=
    ComputableIn.mono_oracle (.turingJoin_right (g : ℕ →. ℕ) Z.oracle) hf
  have hex_k : ∀ x : ℕ, ∃ k : ℕ,
      (decide (x + k < g (x + k)) &&
        decide (∀ m ≤ g (x + k) - (x + k + 1),
          (f (x + k + 1 + m) x == f (g (x + k)) x) = true)) = true := fun x ↦ by
    obtain ⟨tx, htx⟩ := TauCeti.Approximation.converges_iff_forall_exists.1 hconv x
    have hlt : x + tx < g (x + tx) := (hc_spec (x + tx)).1.trans_le (hg (x + tx))
    refine ⟨tx, ?_⟩; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨hlt, fun m _ ↦ ?_⟩
    rw [htx (x + tx + 1 + m) (by omega), htx (g (x + tx)) (by omega)]
  have hp_k : ComputableIn₂ Og (fun (xk : ℕ × ℕ) (m : ℕ) ↦
      f (xk.1 + xk.2 + 1 + m) xk.1 == f (g (xk.1 + xk.2)) xk.1) := by
    have hs : ComputableIn Og (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 + p.1.2) :=
      Primrec.nat_add.computableIn.comp
        ((ComputableIn.fst.comp ComputableIn.fst).pair (ComputableIn.snd.comp ComputableIn.fst))
    have ht1 : ComputableIn Og (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 + p.1.2 + 1 + p.2) :=
      Primrec.nat_add.computableIn.comp
        ((Primrec.succ.computableIn.comp hs).pair ComputableIn.snd)
    have hx : ComputableIn Og (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) :=
      ComputableIn.fst.comp ComputableIn.fst
    exact Primrec.beq.computableIn.comp
      ((hfOg.comp (ht1.pair hx)).pair (hfOg.comp ((hgO.comp hs).pair hx)))
  have hs_pair : ComputableIn Og (fun xk : ℕ × ℕ ↦ xk.1 + xk.2) := Primrec.nat_add.computableIn
  have hbound_k : ComputableIn Og (fun xk : ℕ × ℕ ↦ g (xk.1 + xk.2) - (xk.1 + xk.2 + 1)) :=
    Primrec.nat_sub.computableIn.comp
      ((hgO.comp hs_pair).pair (Primrec.succ.computableIn.comp hs_pair))
  have hall_k : ComputableIn Og (fun xk : ℕ × ℕ ↦
      decide (∀ m ≤ g (xk.1 + xk.2) - (xk.1 + xk.2 + 1),
        (f (xk.1 + xk.2 + 1 + m) xk.1 == f (g (xk.1 + xk.2)) xk.1) = true)) :=
    computableIn_forall_le_bool hbound_k hp_k
  have hlt_k : ComputableIn Og (fun xk : ℕ × ℕ ↦ decide (xk.1 + xk.2 < g (xk.1 + xk.2))) :=
    Primrec.nat_lt.decide.computableIn.comp (hs_pair.pair (hgO.comp hs_pair))
  let k0 : ℕ → ℕ := fun x ↦ Nat.find (hex_k x)
  have hk0_comp : ComputableIn Og k0 :=
    computableIn_find_bool (Primrec.and.computableIn.comp (hlt_k.pair hall_k)) hex_k
  have hout_comp : ComputableIn Og (fun x : ℕ ↦ f (g (x + k0 x)) x) :=
    hfOg.comp ((hgO.comp (Primrec.nat_add.computableIn.comp
      (ComputableIn.id.pair hk0_comp))).pair ComputableIn.id)
  refine hout_comp.of_eq fun x ↦ ?_
  change Part.some (f (g (x + k0 x)) x) = Part.some (A.indicator (1 : ℕ → ℕ) x)
  congr 1
  have hspec := Nat.find_spec (hex_k x)
  change (decide (x + k0 x < g (x + k0 x)) &&
    decide (∀ m ≤ g (x + k0 x) - (x + k0 x + 1),
      (f (x + k0 x + 1 + m) x == f (g (x + k0 x)) x) = true)) = true at hspec
  set s := x + k0 x
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hspec
  have hcs_gt : s < c s := (hc_spec s).1
  have hcs_le : c s ≤ g s := hg s
  have hstep := hspec.2 (c s - (s + 1)) (by omega)
  have hadd : s + 1 + (c s - (s + 1)) = c s := by omega
  rw [hadd] at hstep
  exact hstep.symm.trans ((hc_spec s).2 x (Nat.le_add_right x (k0 x)))

/-- **Soare's $\Delta^0_2$ Computation Function Theorem (relativized jump form).**
Every `A : Set ℕ` with `A.oracle ≤ᵀ Z.jump.oracle` admits a `Z`-relative self-modulus. -/
theorem exists_isSelfModulusIn_of_turingReducible_jump {Z A : Set ℕ}
    (hA : A.oracle ≤ᵀ Z.jump.oracle) : ∃ c : ℕ → ℕ, IsSelfModulusIn Z A c :=
  exists_isSelfModulusIn_of_isDelta_two (isDelta_two_mem_iff_turingReducible_jump.2 hA)

/-- **Soare's $\Delta^0_2$ Computation Function Theorem (unrelativized hierarchy form).**
Every $\Delta^0_2$ set `A : Set ℕ` admits a self-modulus of computation `c : ℕ → ℕ`. -/
theorem exists_isSelfModulus_of_isDelta_two {A : Set ℕ}
    (hA : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ A)) : ∃ c : ℕ → ℕ, IsSelfModulus A c :=
  (exists_isSelfModulusIn_of_isDelta_two hA).imp fun _ ↦ isSelfModulusIn_empty_iff.1

/-- **Soare's $\Delta^0_2$ Computation Function Theorem (unrelativized jump form).**
Every `A : Set ℕ` Turing reducible to `(∅ : Set ℕ).jump` admits a self-modulus `c : ℕ → ℕ`. -/
theorem exists_isSelfModulus_of_turingReducible_jump_empty {A : Set ℕ}
    (hA : A.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle) : ∃ c : ℕ → ℕ, IsSelfModulus A c :=
  (exists_isSelfModulusIn_of_turingReducible_jump hA).imp fun _ ↦ isSelfModulusIn_empty_iff.1

/-! ### Escape from computable domination and the Miller–Martin Theorem (1968) -/

/-- If `A` is not Turing reducible to `Z`, then no `Z`-computable `g : ℕ → ℕ` eventually
dominates any `Z`-relative self-modulus `c` for `A`. -/
theorem IsSelfModulusIn.not_eventuallyLE_of_not_turingReducible {Z A : Set ℕ} {c g : ℕ → ℕ}
    (hc : IsSelfModulusIn Z A c) (hA : ¬ (A.oracle ≤ᵀ Z.oracle))
    (hg : ComputableIn {Z.oracle} g) : ¬ (c ≤ᶠ[Filter.atTop] g) := fun hdom ↦
  hA ((hc.turingReducible hdom).trans (PFun.turingJoin_turingReducible hg .rfl))

/-- If `A` is not Turing reducible to `Z`, then every `Z`-relative self-modulus `c` for `A`
strictly exceeds every `Z`-computable `g` infinitely often. -/
theorem IsSelfModulusIn.frequently_lt_of_not_turingReducible {Z A : Set ℕ} {c g : ℕ → ℕ}
    (hc : IsSelfModulusIn Z A c) (hA : ¬ (A.oracle ≤ᵀ Z.oracle))
    (hg : ComputableIn {Z.oracle} g) : ∃ᶠ x in Filter.atTop, g x < c x := by
  simpa only [Filter.EventuallyLE, Filter.not_eventually, not_le] using
    hc.not_eventuallyLE_of_not_turingReducible hA hg

/-- **Miller–Martin escape from computable domination (eventual form).** Every self-modulus `c`
for a noncomputable set `A` escapes eventual domination by every computable `g : ℕ → ℕ`. -/
theorem IsSelfModulus.not_eventuallyLE_of_not_computablePred {A : Set ℕ} {c g : ℕ → ℕ}
    (hc : IsSelfModulus A c) (hA : ¬ ComputablePred (· ∈ A)) (hg : Computable g) :
    ¬ (c ≤ᶠ[Filter.atTop] g) := fun hdom ↦ by
  have hzero : (g : ℕ →. ℕ) ≤ᵀ (∅ : Set ℕ).oracle := by
    rw [Set.oracle_empty]; exact hg.partrec.turingReducible
  exact hA ((A.turingReducible_empty_iff).1 ((hc.turingReducible hdom).trans hzero))

/-- Every self-modulus `c` for a noncomputable set `A` escapes global domination by every
computable `g : ℕ → ℕ`. -/
theorem IsSelfModulus.not_forall_le_of_not_computablePred {A : Set ℕ} {c g : ℕ → ℕ}
    (hc : IsSelfModulus A c) (hA : ¬ ComputablePred (· ∈ A)) (hg : Computable g) :
    ¬ (∀ x, c x ≤ g x) :=
  fun hle ↦ hc.not_eventuallyLE_of_not_computablePred hA hg (Filter.Eventually.of_forall hle)

/-- **Miller–Martin escape from computable domination (`Frequently` form).** For every
self-modulus `c` of a noncomputable set `A` and computable `g : ℕ → ℕ`, `g x < c x` holds
frequently along `Filter.atTop`. -/
theorem IsSelfModulus.frequently_lt_of_not_computablePred {A : Set ℕ} {c g : ℕ → ℕ}
    (hc : IsSelfModulus A c) (hA : ¬ ComputablePred (· ∈ A)) (hg : Computable g) :
    ∃ᶠ x in Filter.atTop, g x < c x := by
  simpa only [Filter.EventuallyLE, Filter.not_eventually, not_le] using
    hc.not_eventuallyLE_of_not_computablePred hA hg

/-- For every self-modulus `c` of a noncomputable set `A` and computable `g : ℕ → ℕ`, the set
`{x : ℕ | g x < c x}` is infinite. -/
theorem IsSelfModulus.infinite_lt_of_not_computablePred {A : Set ℕ} {c g : ℕ → ℕ}
    (hc : IsSelfModulus A c) (hA : ¬ ComputablePred (· ∈ A)) (hg : Computable g) :
    {x : ℕ | g x < c x}.Infinite :=
  Nat.frequently_atTop_iff_infinite.1 (hc.frequently_lt_of_not_computablePred hA hg)

/-- **Parity-coding hyperimmune set from a self-modulus.** Every noncomputable `A : Set ℕ`
admitting a self-modulus `c` is Turing equivalent to a hyperimmune set `H : Set ℕ`, constructed as
the range of `h(0) := 2 * c(0) + χ_A(0)`,
`h(n + 1) := 2 * max(h(n) + 1, c(n + 1)) + χ_A(n + 1)`. -/
theorem IsSelfModulus.exists_hyperimmune_turingEquivalent {A : Set ℕ} {c : ℕ → ℕ}
    (hc : IsSelfModulus A c) (hnc : ¬ ComputablePred (· ∈ A)) :
    ∃ H : Set ℕ, H.Hyperimmune ∧ H.oracle ≡ᵀ A.oracle := by
  classical
  let χ : ℕ → ℕ := A.indicator 1
  let h : ℕ → ℕ := fun n ↦
    Nat.rec (motive := fun _ ↦ ℕ) (2 * c 0 + χ 0)
      (fun k prev ↦ 2 * max (prev + 1) (c (k + 1)) + χ (k + 1)) n
  have hχ_le : ∀ n, χ n ≤ 1 := fun n ↦ by by_cases hn : n ∈ A <;> simp [χ, hn]
  have hh_zero : h 0 = 2 * c 0 + χ 0 := rfl
  have hh_succ : ∀ n, h (n + 1) = 2 * max (h n + 1) (c (n + 1)) + χ (n + 1) := fun _ ↦ rfl
  have hh_mono : StrictMono h :=
    strictMono_nat_of_lt_succ fun n ↦ by
      have hmax : h n + 1 ≤ max (h n + 1) (c (n + 1)) := le_max_left _ _
      rw [hh_succ]; omega
  have hc_le_h : ∀ n, c n ≤ h n := fun n ↦ by
    cases n with
    | zero => rw [hh_zero]; omega
    | succ n =>
      have hmax : c (n + 1) ≤ max (h n + 1) (c (n + 1)) := le_max_right _ _
      rw [hh_succ]; omega
  have hh_mod : ∀ n, h n % 2 = χ n := fun n ↦ by
    have hle := hχ_le n
    cases n with
    | zero => rw [hh_zero]; omega
    | succ n => rw [hh_succ]; omega
  have hh_comp : ComputableIn {A.oracle} h := by
    have hχ_comp : ComputableIn {A.oracle} χ := A.computableIn_indicator
    have hstep : ComputableIn₂ {A.oracle}
        (fun (_ : ℕ) (kp : ℕ × ℕ) ↦ 2 * max (kp.2 + 1) (c (kp.1 + 1)) + χ (kp.1 + 1)) := by
      have hk1 : ComputableIn {A.oracle} (fun p : ℕ × (ℕ × ℕ) ↦ p.2.1 + 1) :=
        Primrec.succ.computableIn.comp (ComputableIn.fst.comp ComputableIn.snd)
      have hp1 : ComputableIn {A.oracle} (fun p : ℕ × (ℕ × ℕ) ↦ p.2.2 + 1) :=
        Primrec.succ.computableIn.comp (ComputableIn.snd.comp ComputableIn.snd)
      have hmax : ComputableIn {A.oracle}
          (fun p : ℕ × (ℕ × ℕ) ↦ max (p.2.2 + 1) (c (p.2.1 + 1))) :=
        Primrec.nat_max.computableIn.comp (hp1.pair (hc.computableIn.comp hk1))
      have hmul : ComputableIn {A.oracle}
          (fun p : ℕ × (ℕ × ℕ) ↦ 2 * max (p.2.2 + 1) (c (p.2.1 + 1))) :=
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).computableIn.comp hmax
      exact Primrec.nat_add.computableIn.comp (hmul.pair (hχ_comp.comp hk1))
    exact ComputableIn.nat_rec ComputableIn.id (ComputableIn.const (2 * c 0 + χ 0)) hstep
  let H : Set ℕ := Set.range h
  have hH_inf : H.Infinite := Set.infinite_range_of_injective hh_mono.injective
  have hH_nth : Nat.nth (· ∈ H) = h := hh_mono.nth_mem_range
  have hH_hyp : H.Hyperimmune := by
    refine Set.hyperimmune_iff.2 ⟨hH_inf, fun g hg ↦ ?_⟩
    obtain ⟨n, hgn⟩ := (hc.frequently_lt_of_not_computablePred hnc hg).exists
    exact ⟨n, hgn.trans_le ((hc_le_h n).trans_eq (congrFun hH_nth n).symm)⟩
  have hHA : H.oracle ≤ᵀ A.oracle := range_turingReducible_of_strictMono hh_mono hh_comp
  have hAH : A.oracle ≤ᵀ H.oracle := by
    rw [A.turingReducible_iff_computableIn_indicator]
    have hnth_comp : ComputableIn {H.oracle} h := hH_nth ▸ computableIn_oracle_nth hH_inf
    have hmod_comp : ComputableIn {H.oracle} (fun n : ℕ ↦ h n % 2) :=
      (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)).computableIn.comp hnth_comp
    exact hmod_comp.of_eq fun n ↦ congrArg Part.some (hh_mod n)
  exact ⟨H, hH_hyp, hHA, hAH⟩

/-- **Miller–Martin Theorem (1968, hierarchy form).** Every noncomputable $\Delta^0_2$ set
`A : Set ℕ` is Turing equivalent to a hyperimmune set `H : Set ℕ`. -/
theorem exists_hyperimmune_turingEquivalent_of_isDelta_two {A : Set ℕ}
    (hA : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ A)) (hnc : ¬ ComputablePred (· ∈ A)) :
    ∃ H : Set ℕ, H.Hyperimmune ∧ H.oracle ≡ᵀ A.oracle := by
  obtain ⟨_, hc⟩ := exists_isSelfModulus_of_isDelta_two hA
  exact hc.exists_hyperimmune_turingEquivalent hnc

/-- **Miller–Martin Theorem (1968, jump form).** Every noncomputable `A : Set ℕ` Turing reducible
to `(∅ : Set ℕ).jump` is Turing equivalent to a hyperimmune set `H : Set ℕ`. -/
theorem exists_hyperimmune_turingEquivalent_of_turingReducible_jump_empty {A : Set ℕ}
    (hA : A.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle) (hnc : ¬ ComputablePred (· ∈ A)) :
    ∃ H : Set ℕ, H.Hyperimmune ∧ H.oracle ≡ᵀ A.oracle := by
  obtain ⟨_, hc⟩ := exists_isSelfModulus_of_turingReducible_jump_empty hA
  exact hc.exists_hyperimmune_turingEquivalent hnc

/-- No noncomputable $\Delta^0_2$ set `A : Set ℕ` has hyperimmune-free Turing degree: every such
`A` Turing-computes a hyperimmune set `H : Set ℕ`. -/
theorem exists_hyperimmune_turingReducible_of_isDelta_two {A : Set ℕ}
    (hA : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ A)) (hnc : ¬ ComputablePred (· ∈ A)) :
    ∃ H : Set ℕ, H.Hyperimmune ∧ H.oracle ≤ᵀ A.oracle :=
  (exists_hyperimmune_turingEquivalent_of_isDelta_two hA hnc).imp fun _ ⟨hH, heq⟩ ↦ ⟨hH, heq.1⟩

/-- Every noncomputable `A : Set ℕ` with `A.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle` Turing-computes a
hyperimmune set `H : Set ℕ`. -/
theorem exists_hyperimmune_turingReducible_of_turingReducible_jump_empty {A : Set ℕ}
    (hA : A.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle) (hnc : ¬ ComputablePred (· ∈ A)) :
    ∃ H : Set ℕ, H.Hyperimmune ∧ H.oracle ≤ᵀ A.oracle :=
  (exists_hyperimmune_turingEquivalent_of_turingReducible_jump_empty hA hnc).imp
    fun _ ⟨hH, heq⟩ ↦ ⟨hH, heq.1⟩

end PaperLib.Set
