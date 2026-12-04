module

public import PaperLib.Computability.Complexity.DisjointCSPCombination
public import PaperLib.Logic.Temporal.Operations
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Reduction.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# NP-Hardness of Essentially Unary $\omega$-Categorical CSPs

This module proves unconditionally under standard Lean axioms that if $M$ is a countably infinite
$\omega$-categorical relational structure of finite signature without constant endomorphisms whose
every polymorphism of arity $m \ge 1$ is essentially unary, then `StructureCSP L M` is `NPHard`
(Bodirsky Corollary 6.1.23).

## Main results

* `PaperLib.CSP.npHard_structureCSP_of_isEssentiallyUnary`: Bodirsky Corollary 6.1.23, proved via
  the Bodirsky–Nešetřil pp-definability characterization (`bodirsky_nesetril_iff`) and a
  polynomial-time reduction from `NAEEUThreeSAT`.

## References

* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021, Corollary 6.1.23.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra

section EssentiallyUnaryHardness

private def euLitIdx (l : Literal ℕ) : ℕ :=
  if l.2 then 4 * l.1 + 4 else 4 * l.1 + 6

private theorem computableInPolyTime_euLitIdx {α : Type} {encIn : α ↪ List Bool}
    {f : α → Literal ℕ} (hf : ComputableInPolyTime f encIn (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => euLitIdx (f x)) encIn encNat := by
  have hv := (ComputableInPolyTime.fst encNat encBool).comp hf
  have hp := (ComputableInPolyTime.snd encNat encBool).comp hf
  have h4v := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hv
  exact ComputableInPolyTime.ite hp
    (ComputableInPolyTime.binary_add' h4v (ComputableInPolyTime.const 4))
    (ComputableInPolyTime.binary_add' h4v (ComputableInPolyTime.const 6))

private theorem computableInPolyTime_euList5 {α : Type} {encIn : α ↪ List Bool}
    {a b c d e : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat)
    (hd : ComputableInPolyTime d encIn encNat)
    (he : ComputableInPolyTime e encIn encNat) :
    ComputableInPolyTime (fun x => [a x, b x, c x, d x, e x]) encIn (encList encNat) :=
  ComputableInPolyTime.cons' ha
    (ComputableInPolyTime.cons' hb
      (ComputableInPolyTime.cons' hc
        (ComputableInPolyTime.cons' hd
          (ComputableInPolyTime.cons' he
            (ComputableInPolyTime.const (encOut := encList encNat) [])))))

private theorem evalNAE_exactThree_iff_eu (σ : ℕ → Bool) (φ : CNF ℕ)
    (hex : φ.IsExactThreeDistinct) :
    φ.evalNAE σ = true ↔
      ∀ c ∈ φ,
        let l0 := c.getD 0 (0, false)
        let l1 := c.getD 1 (0, false)
        let l2 := c.getD 2 (0, false)
        ¬(l0.eval σ = l1.eval σ ∧ l1.eval σ = l2.eval σ) := by
  simp only [CNF.evalNAE, Bool.and_eq_true, CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩ c hc
    obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex c hc)
    have ha := h1 _ hc
    have hb := h2 _ hc
    simp only [List.getD, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
      Literal.eval_complement] at ha hb ⊢
    cases h0 : a.eval σ <;> cases h1' : b.eval σ <;> cases h2' : d.eval σ <;> simp_all
  · intro hall
    constructor <;> intro c hc
    · obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex c hc)
      have h := hall _ hc
      simp only [List.getD, Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at h ⊢
      cases h0 : a.eval σ <;> cases h1' : b.eval σ <;> cases h2' : d.eval σ <;> simp_all
    · obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex c hc)
      have h := hall _ hc
      simp only [List.getD, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        Literal.eval_complement] at h ⊢
      cases h0 : a.eval σ <;> cases h1' : b.eval σ <;> cases h2' : d.eval σ <;> simp_all

private inductive NAE5Rel : ℕ → Type where
  | nae5 : NAE5Rel 5
  deriving DecidableEq

private abbrev NAE5Lang : Language.{0, 0} :=
  ⟨fun _ => Empty, NAE5Rel⟩

private instance : NAE5Lang.IsRelational := fun _ => Empty.instIsEmpty

private instance : Finite (AtomSym NAE5Lang) := by
  let f : AtomSym NAE5Lang → Fin 3
    | .falsum => 0 | .eq => 1 | .rel _ .nae5 => 2
  refine Finite.of_injective f fun a b h => ?_
  cases a with
  | falsum => cases b with | falsum => rfl | eq => simp [f] at h | rel _ r => cases r; simp [f] at h
  | eq => cases b with | falsum => simp [f] at h | eq => rfl | rel _ r => cases r; simp [f] at h
  | rel _ r1 =>
    cases r1
    cases b with | falsum => simp [f] at h | eq => simp [f] at h | rel _ r2 => cases r2; rfl

private noncomputable def encNAE5Atom : AtomSym NAE5Lang ↪ List Bool :=
  ⟨fun
    | .falsum => [false]
    | .eq => [true]
    | .rel _ .nae5 => [false, false], fun a b h => by
    cases a with
    | falsum => cases b with | falsum => rfl | eq => simp at h | rel _ r => cases r; simp at h
    | eq => cases b with | falsum => simp at h | eq => rfl | rel _ r => cases r; simp at h
    | rel _ r1 =>
      cases r1
      cases b with | falsum => simp at h | eq => simp at h | rel _ r2 => cases r2; rfl⟩

/-- **NP-hardness from essentially unary polymorphism clones (Bodirsky Corollary 6.1.23).**
If `M` is a countably infinite $\omega$-categorical relational structure of finite signature
without constant endomorphisms whose every polymorphism of arity `m ≥ 1` is essentially unary,
then `StructureCSP L M` is `NPHard`. -/
theorem npHard_structureCSP_of_isEssentiallyUnary {L : Language.{0, 0}}
    [L.IsRelational] [Finite (AtomSym L)] {M : Type} [Infinite M] [L.Structure M]
    (enc : AtomSym L ↪ List Bool)
    (hcat : IsOmegaCategorical L M)
    (hconst : ¬HasConstantEndomorphism L M)
    (hunary : ∀ (m : ℕ), 1 ≤ m → ∀ f : (Fin m → M) → M,
      IsStructurePolymorphism L f → IsEssentiallyUnary f) :
    NPHard (encCSP enc encNat) (StructureCSP L M) := by
  classical
  have _ : Countable (Σ l, L.Relations l) := by
    have : Finite (Σ l, L.Relations l) :=
      Finite.of_injective (fun p : Σ l, L.Relations l => AtomSym.rel p.1 p.2) fun a b h => by
        cases a; cases b; simp only [AtomSym.rel.injEq] at h
        rcases h with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
    infer_instance
  let IsEnd (e : M → M) : Prop :=
    IsStructurePolymorphism L (fun u : Fin 1 → M => e (u 0))
  have hEnd_id : IsEnd id := by
    change IsStructurePolymorphism L (fun u : Fin 1 → M => u 0)
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r rows hrows; exact hrows 0
  have hEnd_comp : ∀ {e₁ e₂ : M → M}, IsEnd e₁ → IsEnd e₂ → IsEnd (e₂ ∘ e₁) := by
    intro e₁ e₂ h1 h2
    change IsStructurePolymorphism L _ at h1 h2 ⊢
    rw [isStructurePolymorphism_iff_forall_rel] at h1 h2 ⊢
    intro k r rows hrows
    exact h2 r (fun _ => fun i => e₁ (rows 0 i)) (fun _ => h1 r rows hrows)
  have hex_pair : ∃ a₀ b₀ : M, ∀ e : M → M, IsEnd e → e a₀ ≠ e b₀ := by
    by_contra hall
    push Not at hall
    have hcollapse : ∀ S : Finset M, S.Nonempty →
        ∃ e : M → M, IsEnd e ∧ ∃ c : M, ∀ x ∈ S, e x = c := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert a T ha ih =>
        intro _
        by_cases hT : T.Nonempty
        · obtain ⟨e₁, he₁, c₁, hc₁⟩ := ih hT
          obtain ⟨e₂, he₂, hcol⟩ := hall (e₁ a) c₁
          refine ⟨e₂ ∘ e₁, hEnd_comp he₁ he₂, e₂ c₁, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact hcol
          · exact congrArg e₂ (hc₁ x hxT)
        · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT
          exact ⟨id, hEnd_id, a, fun x hx => by simp [Finset.mem_singleton.mp hx]⟩
    let _ : Fintype (AtomSym L) := Fintype.ofFinite (AtomSym L)
    let tupOf (s : AtomSym L) : Finset M :=
      match s with
      | .falsum => ∅
      | .eq => ∅
      | .rel k r =>
        if h : ∃ x : Fin k → M, Structure.RelMap r x then
          Finset.univ.image h.choose
        else ∅
    let S : Finset M := insert (Classical.arbitrary M) (Finset.univ.biUnion tupOf)
    obtain ⟨e, he, c, hc⟩ := hcollapse S (Finset.insert_nonempty _ _)
    apply hconst
    refine ⟨c, ?_⟩
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r rows hrows
    have hex : ∃ x : Fin k → M, Structure.RelMap r x := ⟨rows 0, hrows 0⟩
    have hrel := (isStructurePolymorphism_iff_forall_rel.mp he) r (fun _ => hex.choose)
      (fun _ => hex.choose_spec)
    have hconst_eq : (fun i : Fin k => e (hex.choose i)) = (fun _ : Fin k => c) := by
      ext i
      apply hc
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.rel k r, Finset.mem_univ _, ?_⟩)
      simp only [tupOf, hex, ↓reduceDIte]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact hconst_eq ▸ hrel
  obtain ⟨a₀, b₀, hab_ne⟩ := hex_pair
  let R_nae5 : Set (Fin 5 → M) :=
    {w | ∃ e : M → M, IsEnd e ∧ ∃ p q r : Bool, ¬(p = q ∧ q = r) ∧
      w = fun i => e (![if p then b₀ else a₀, if q then b₀ else a₀,
        if r then b₀ else a₀, a₀, b₀] i)}
  have hR_pp : IsPPDefinable L M R_nae5 := by
    rw [bodirsky_nesetril_iff hcat]
    intro m hm f hf rows hrows
    obtain ⟨j₀, g, hfg⟩ := (isEssentiallyUnary_iff_exists_coord hm).mp (hunary m hm f hf)
    have hg_end : IsEnd g := by
      change IsStructurePolymorphism L _
      rw [isStructurePolymorphism_iff_forall_rel] at hf ⊢
      intro k r rs hrs
      have h := hf r (fun _ => rs 0) (fun _ => hrs 0)
      have heq : (fun i : Fin k => f (fun _ => rs 0 i)) = (fun i : Fin k => g (rs 0 i)) :=
        funext fun i => hfg _
      exact heq ▸ h
    obtain ⟨e, he, p, q, r, hnae, hw⟩ := hrows j₀
    refine ⟨g ∘ e, hEnd_comp he hg_end, p, q, r, hnae, ?_⟩
    ext i
    rw [hfg, hw]
    rfl
  let _ : NAE5Lang.Structure M :=
    { funMap := fun fn => isEmptyElim fn
      RelMap := fun | .nae5, x => x ∈ R_nae5 }
  have hpp_red : PolyTimeReducible (encCSP encNAE5Atom encNat) (encCSP enc encNat)
      (StructureCSP NAE5Lang M) (StructureCSP L M) :=
    polyTimeReducible_of_ppDef encNAE5Atom enc fun k r => by
      cases r
      obtain ⟨φ, hφ⟩ := hR_pp
      exact ⟨φ, fun x => by change x ∈ R_nae5 ↔ _; rw [hφ]; rfl⟩
  let compile (φ : CNF ℕ) : CSP (AtomSym NAE5Lang) ℕ :=
    (φ.vars.map fun v => ⟨.rel 5 .nae5, [4 * v + 4, 4 * v + 6, 4 * v + 6, 0, 1]⟩) ++
    (φ.map fun c => ⟨.rel 5 .nae5,
      [euLitIdx (c.getD 0 (0, false)), euLitIdx (c.getD 1 (0, false)),
        euLitIdx (c.getD 2 (0, false)), 0, 1]⟩)
  have hcomp_poly : ComputableInPolyTime compile encCNF (encCSP encNAE5Atom encNat) := by
    unfold encCSP
    have hvars_part : ComputableInPolyTime
        (fun φ : CNF ℕ =>
          φ.vars.map fun v => (⟨.rel 5 .nae5, [4 * v + 4, 4 * v + 6, 4 * v + 6, 0, 1]⟩ :
            Constraint (AtomSym NAE5Lang) ℕ))
        encCNF (encList (encConstraint encNAE5Atom encNat)) := by
      refine ComputableInPolyTime.mapWithInput SAT.computableInPolyTime_vars ?_
      have hv := ComputableInPolyTime.snd encCNF encNat
      have h4v := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hv
      have hp := ComputableInPolyTime.binary_add' h4v (ComputableInPolyTime.const 4)
      have hn := ComputableInPolyTime.binary_add' h4v (ComputableInPolyTime.const 6)
      exact encConstraint_mk_polyTime
        (ComputableInPolyTime.const (encOut := encNAE5Atom) (.rel 5 .nae5))
        (computableInPolyTime_euList5 hp hn hn (ComputableInPolyTime.const 0)
          (ComputableInPolyTime.const 1))
    have hcls_part : ComputableInPolyTime
        (fun φ : CNF ℕ =>
          φ.map fun c => (⟨.rel 5 .nae5,
            [euLitIdx (c.getD 0 (0, false)), euLitIdx (c.getD 1 (0, false)),
              euLitIdx (c.getD 2 (0, false)), 0, 1]⟩ :
            Constraint (AtomSym NAE5Lang) ℕ))
        encCNF (encList (encConstraint encNAE5Atom encNat)) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.id' (encIn := encCNF)) ?_
      have hc := ComputableInPolyTime.snd encCNF (encList (encPair encNat encBool))
      have hl (i : ℕ) := computableInPolyTime_euLitIdx
        ((EUThreeSAT.computableInPolyTime_literalAt i).comp hc)
      exact encConstraint_mk_polyTime
        (ComputableInPolyTime.const (encOut := encNAE5Atom) (.rel 5 .nae5))
        (computableInPolyTime_euList5 (hl 0) (hl 1) (hl 2) (ComputableInPolyTime.const 0)
          (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.listAppend' hvars_part hcls_part
  let reject : CSP (AtomSym NAE5Lang) ℕ := [⟨.falsum, []⟩]
  have hrej : reject ∉ StructureCSP NAE5Lang M := fun ⟨_, _, hσ⟩ =>
    hσ ⟨.falsum, []⟩ List.mem_cons_self
  have hnae_red : PolyTimeReducible encCNF (encCSP encNAE5Atom encNat)
      NAEEUThreeSAT (StructureCSP NAE5Lang M) := by
    refine PolyTimeReducible.of_guard reject EUThreeSAT.computableInPolyTime_syntaxCheck
      hcomp_poly hrej fun φ => ?_
    rw [EUThreeSAT.syntaxCheck_iff]
    constructor
    · rintro ⟨hex, τ, hτ⟩
      refine ⟨hex, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
      · let σ : ℕ → M := fun n =>
          if n = 0 then a₀
          else if n = 1 then b₀
          else if n % 4 = 0 then (if τ ((n - 4) / 4) then b₀ else a₀)
          else (if τ ((n - 6) / 4) then a₀ else b₀)
        have hσ0 : σ 0 = a₀ := rfl
        have hσ1 : σ 1 = b₀ := rfl
        have hσpos : ∀ v, σ (4 * v + 4) = if τ v then b₀ else a₀ := fun v => by
          have hne1 : 4 * v + 4 ≠ 1 := by omega
          have hmod : (4 * v + 4) % 4 = 0 := by omega
          simp [σ, hne1, hmod]
        have hσneg : ∀ v, σ (4 * v + 6) = if τ v then a₀ else b₀ := fun v => by
          have hne1 : 4 * v + 6 ≠ 1 := by omega
          simp [σ, hne1]
        have hσlit : ∀ l : Literal ℕ, σ (euLitIdx l) = if l.eval τ then b₀ else a₀ :=
          fun ⟨v, b⟩ => by
            cases b <;> cases htv : τ v <;> simp [euLitIdx, Literal.eval, hσpos, hσneg, htv]
        refine ⟨σ, fun c hc => ?_⟩
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
          refine ⟨rfl, id, hEnd_id, τ v, !τ v, !τ v, by cases τ v <;> simp, ?_⟩
          ext i; fin_cases i <;>
            simp [hσ0, hσ1, hσpos, hσneg] <;> cases τ v <;> rfl
        · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp h2
          have hnae := (evalNAE_exactThree_iff_eu τ φ hex).mp hτ cl hcl
          let l0 := cl.getD 0 (0, false)
          let l1 := cl.getD 1 (0, false)
          let l2 := cl.getD 2 (0, false)
          refine ⟨rfl, id, hEnd_id, l0.eval τ, l1.eval τ, l2.eval τ, hnae, ?_⟩
          ext i; fin_cases i <;> simp [hσ0, hσ1, hσlit, l0, l1, l2]
    · rintro ⟨hex, _, σ, hσ⟩
      refine ⟨hex, ?_⟩
      let τ : ℕ → Bool := fun v => decide (σ (4 * v + 4) = σ 1)
      have hσ_var : ∀ v ∈ φ.vars,
          (σ (4 * v + 4) = σ 1 ∧ σ (4 * v + 6) = σ 0) ∨
          (σ (4 * v + 4) = σ 0 ∧ σ (4 * v + 6) = σ 1) := by
        intro v hv
        have hc := hσ ⟨.rel 5 .nae5, [4 * v + 4, 4 * v + 6, 4 * v + 6, 0, 1]⟩
          (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
        obtain ⟨_, e, he, p, q, r, hnae, hw⟩ := hc
        have h0 : σ (4 * v + 4) = e (if p then b₀ else a₀) := congrFun hw 0
        have h1 : σ (4 * v + 6) = e (if q then b₀ else a₀) := congrFun hw 1
        have h2 : σ (4 * v + 6) = e (if r then b₀ else a₀) := congrFun hw 2
        have h3 : σ 0 = e a₀ := congrFun hw 3
        have h4 : σ 1 = e b₀ := congrFun hw 4
        have hne : e a₀ ≠ e b₀ := hab_ne e he
        have hqr : q = r := by
          cases q <;> cases r <;>
            first | rfl | exact absurd (h1.symm.trans h2) (by simp [hne, hne.symm])
        subst hqr
        cases p <;> cases q
        · exact absurd ⟨rfl, rfl⟩ hnae
        · right; exact ⟨h0.trans h3.symm, h1.trans h4.symm⟩
        · left; exact ⟨h0.trans h4.symm, h1.trans h3.symm⟩
        · exact absurd ⟨rfl, rfl⟩ hnae
      refine ⟨τ, (evalNAE_exactThree_iff_eu τ φ hex).mpr fun cl hcl => ?_⟩
      have hc := hσ ⟨.rel 5 .nae5,
        [euLitIdx (cl.getD 0 (0, false)), euLitIdx (cl.getD 1 (0, false)),
          euLitIdx (cl.getD 2 (0, false)), 0, 1]⟩
        (List.mem_append_right _ (List.mem_map.mpr ⟨cl, hcl, rfl⟩))
      obtain ⟨_, e, he, p, q, r, hnae, hw⟩ := hc
      have h3 : σ 0 = e a₀ := congrFun hw 3
      have h4 : σ 1 = e b₀ := congrFun hw 4
      have hne : σ 0 ≠ σ 1 := by rw [h3, h4]; exact hab_ne e he
      have hlit_eq : ∀ (l : Literal ℕ) (b : Bool), l.1 ∈ φ.vars →
          σ (euLitIdx l) = e (if b then b₀ else a₀) → l.eval τ = b := by
        intro ⟨v, pol⟩ b hv heq
        have hval : σ (euLitIdx (v, pol)) = if b then σ 1 else σ 0 := by
          rw [heq]; cases b <;> simp [h3, h4]
        rcases hσ_var v hv with ⟨hp1, hn0⟩ | ⟨hp0, hn1⟩
        · have htv : τ v = true := by simp [τ, hp1]
          cases pol <;> cases b <;>
            simp only [euLitIdx, Literal.eval, htv, hp1, hn0, Bool.false_eq_true,
              ↓reduceIte] at hval ⊢
          · rfl
          · exact absurd hval hne
          · exact absurd hval.symm hne
          · rfl
        · have htv : τ v = false := by simp [τ, hp0, hne]
          cases pol <;> cases b <;>
            simp only [euLitIdx, Literal.eval, htv, hp0, hn1, Bool.false_eq_true,
              ↓reduceIte] at hval ⊢
          · exact absurd hval.symm hne
          · rfl
          · rfl
          · exact absurd hval hne
      obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex cl hcl)
      have haV : a.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[a, b, d], hcl, a.2, by simp⟩
      have hbV : b.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[a, b, d], hcl, b.2, by simp⟩
      have hdV : d.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[a, b, d], hcl, d.2, by simp⟩
      have hp' := hlit_eq a p haV (congrFun hw 0)
      have hq' := hlit_eq b q hbV (congrFun hw 1)
      have hr' := hlit_eq d r hdV (congrFun hw 2)
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        hp', hq', hr']
      exact hnae
  exact NAEEUThreeSAT_npHard.trans (hnae_red.trans hpp_red)

end EssentiallyUnaryHardness

end PaperLib.CSP
