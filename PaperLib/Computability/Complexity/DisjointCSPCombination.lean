module

public import PaperLib.Computability.Complexity.ConstraintSatisfaction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Complexity.Reduction.Guard
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Reductions and Disjoint Theory Combinations for CSPs

This module establishes polynomial-time tractability and reduction theorems for infinite-domain
constraint satisfaction problems (`PaperLib.CSP.StructureCSP` and `PaperLib.CSP.TheoryCSP`) in
`Cslib.Complexity.P`:

1. **Primitive-positive reductions** (`polyTimeReducible_of_ppDef`): if every relation symbol of a
   finite relational signature `L₁` is primitively positively definable in `(L₂, M)`, then
   `StructureCSP L₁ M` reduces in polynomial time to `StructureCSP L₂ M`.
2. **Constant endomorphisms** (`structureCSP_mem_P_of_hasConstantEndomorphism`): any
   finite-signature structure admitting a constant endomorphism has `StructureCSP` in
   `Cslib.Complexity.P`.
3. **Disjoint theory combinations** (`theoryCSP_union_mem_P`): a strengthened Nelson–Oppen
   combination algorithm showing that if two cardinality-compatible theories over finite, disjoint
   relational signatures have CSPs in `Cslib.Complexity.P`, disequality independence, and
   existential positive definitions of `≠`, then the CSP of their disjoint union lies in
   `Cslib.Complexity.P`.

## Main results

* `PaperLib.CSP.polyTimeReducible_of_ppDef`: primitive-positive definitions yield native
  polynomial-time reductions between `StructureCSP`s.
* `PaperLib.CSP.structureCSP_mem_P_of_hasConstantEndomorphism`: a constant endomorphism puts
  `StructureCSP` in `Cslib.Complexity.P`.
* `PaperLib.CSP.theoryCSP_union_mem_P`: polynomial-time tractability of `TheoryCSP` for disjoint
  cardinality-compatible theory combinations via variable-identification fixed-point iteration.

## References

* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021.
* G. Nelson and D. C. Oppen, "Simplification by cooperating decision procedures", *ACM Transactions
  on Programming Languages and Systems* 1(2):245–257, 1979.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra

universe w

section PPCompilationAndTractability

private theorem computableInPolyTime_singletonConstraint {α Rel : Type}
    {encIn : α ↪ List Bool} (encRel : Rel ↪ List Bool) (r : Rel)
    {scope : α → List ℕ} (hscope : ComputableInPolyTime scope encIn (encList encNat)) :
    ComputableInPolyTime (fun x => ([⟨r, scope x⟩] : CSP Rel ℕ)) encIn (encCSP encRel encNat) := by
  unfold encCSP
  exact ComputableInPolyTime.cons'
    (encConstraint_mk_polyTime (ComputableInPolyTime.const (encOut := encRel) r) hscope)
    (ComputableInPolyTime.const (encOut := encList (encConstraint encRel encNat)) [])

/-- **Primitive-positive reductions between `StructureCSP`s.** If `L₁` has finite relational
signature and every relation symbol of `L₁` has a primitive positive definition in `(L₂, M)`, then
`StructureCSP L₁ M` is polynomial-time reducible to `StructureCSP L₂ M`. -/
theorem polyTimeReducible_of_ppDef {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] (enc₁ : AtomSym L₁ ↪ List Bool) (enc₂ : AtomSym L₂ ↪ List Bool)
    {M : Type w} [Nonempty M] [Language.Structure L₁ M] [Language.Structure L₂ M]
    (hdef : ∀ (k : ℕ) (r : L₁.Relations k),
      ∃ φ : PPFormula L₂ (Fin k), ∀ x : Fin k → M, Structure.RelMap r x ↔ φ.Realize M x) :
    PolyTimeReducible (encCSP enc₁ encNat) (encCSP enc₂ encNat)
      (StructureCSP L₁ M) (StructureCSP L₂ M) := by
  classical
  let _ : Fintype (AtomSym L₁) := Fintype.ofFinite (AtomSym L₁)
  choose ppDef hppDef using hdef
  let stepSize : ℕ := 1 + Finset.univ.sup fun s : AtomSym L₁ =>
    match s with
    | .falsum => 0
    | .eq => 0
    | .rel k r => (ppDef k r).numQuant
  have hstep_ge : ∀ (k : ℕ) (r : L₁.Relations k), (ppDef k r).numQuant < stepSize := by
    intro k r
    have hle : (ppDef k r).numQuant ≤ Finset.univ.sup fun s : AtomSym L₁ =>
        match s with
        | .falsum => 0
        | .eq => 0
        | .rel k r => (ppDef k r).numQuant :=
      Finset.le_sup (f := fun s : AtomSym L₁ =>
        match s with
        | .falsum => 0
        | .eq => 0
        | .rel k r => (ppDef k r).numQuant) (Finset.mem_univ (.rel k r))
    omega
  let compileOne (base : ℕ) (c : Constraint (AtomSym L₁) ℕ) : CSP (AtomSym L₂) ℕ :=
    match c.rel with
    | .falsum => [⟨.falsum, []⟩]
    | .eq => [⟨.eq, c.scope⟩]
    | .rel k r => instPPFormula (ppDef k r) c.scope base
  let compile (F : CSP (AtomSym L₁) ℕ) : CSP (AtomSym L₂) ℕ :=
    let B := maxVar F + 1
    F.zipIdx.flatMap fun ci => compileOne (B + ci.2 * stepSize) ci.1
  let reject : CSP (AtomSym L₂) ℕ := [⟨.falsum, []⟩]
  have hreject : reject ∉ StructureCSP L₂ M := fun ⟨_, σ, hσ⟩ =>
    hσ ⟨.falsum, []⟩ List.mem_cons_self
  have hcompile_poly : ComputableInPolyTime compile (encCSP enc₁ encNat) (encCSP enc₂ encNat) := by
    have hB : ComputableInPolyTime (fun F : CSP (AtomSym L₁) ℕ => maxVar F + 1)
        (encCSP enc₁ encNat) encNat :=
      ComputableInPolyTime.binary_add' (computableInPolyTime_maxVar enc₁)
        (ComputableInPolyTime.const 1)
    have hzip : ComputableInPolyTime (fun F : CSP (AtomSym L₁) ℕ => F.zipIdx)
        (encCSP enc₁ encNat) (encList (encPair (encConstraint enc₁ encNat) encUnary)) :=
      ComputableInPolyTime.zipIdx (encConstraint enc₁ encNat)
    have hbody : ComputableInPolyTime
        (fun p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ) =>
          compileOne ((maxVar p.1 + 1) + p.2.2 * stepSize) p.2.1)
        (encPair (encCSP enc₁ encNat) (encPair (encConstraint enc₁ encNat) encUnary))
        (encCSP enc₂ encNat) := by
      let encP := encPair (encCSP enc₁ encNat) (encPair (encConstraint enc₁ encNat) encUnary)
      have htag : ComputableInPolyTime
          (fun p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ) => p.2.1.rel)
          encP enc₁ :=
        encConstraint_rel_polyTime
          ((ComputableInPolyTime.fst (encConstraint enc₁ encNat) encUnary).comp
            (ComputableInPolyTime.snd (encCSP enc₁ encNat) _))
      have hscope : ComputableInPolyTime
          (fun p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ) => p.2.1.scope)
          encP (encList encNat) :=
        encConstraint_scope_polyTime
          ((ComputableInPolyTime.fst (encConstraint enc₁ encNat) encUnary).comp
            (ComputableInPolyTime.snd (encCSP enc₁ encNat) _))
      have hidx_bin : ComputableInPolyTime
          (fun p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ) => p.2.2)
          encP encNat := by
        have hidx_u : ComputableInPolyTime
            (fun p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ) => p.2.2)
            encP encUnary :=
          (ComputableInPolyTime.snd (encConstraint enc₁ encNat) encUnary).comp
            (ComputableInPolyTime.snd (encCSP enc₁ encNat) _)
        exact (ComputableInPolyTime.unary_to_binary).comp hidx_u
      have hbase : ComputableInPolyTime
          (fun p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ) =>
            (maxVar p.1 + 1) + p.2.2 * stepSize)
          encP encNat :=
        ComputableInPolyTime.binary_add'
          (hB.comp (ComputableInPolyTime.fst (encCSP enc₁ encNat) _))
          (ComputableInPolyTime.binary_mul' hidx_bin (ComputableInPolyTime.const stepSize))
      have hfin := ComputableInPolyTime.finite_cases (output := encCSP enc₂ encNat) htag
        (branch := fun (s : AtomSym L₁)
          (p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ)) =>
          (match s with
          | .falsum => [⟨.falsum, []⟩]
          | .eq => [⟨.eq, p.2.1.scope⟩]
          | .rel k r => instPPFormula (ppDef k r) p.2.1.scope
              ((maxVar p.1 + 1) + p.2.2 * stepSize) : CSP (AtomSym L₂) ℕ))
        (fun s => by
          cases s with
          | falsum =>
            exact ComputableInPolyTime.const (encOut := encCSP enc₂ encNat)
              ([⟨.falsum, []⟩] : CSP (AtomSym L₂) ℕ)
          | eq =>
            exact computableInPolyTime_singletonConstraint enc₂ .eq hscope
          | rel k r =>
            exact computableInPolyTime_instPPFormula enc₂ (ppDef k r) hscope hbase)
      exact hfin.of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.flatMapWithInput hzip hbody
  refine PolyTimeReducible.of_guard reject
    (CSP.computableInPolyTime_validArity enc₁ atomArity) hcompile_poly hreject fun F => ?_
  rw [CSP.validArity_eq_true_iff]
  constructor
  · rintro ⟨hWF, σ, hσ⟩
    refine ⟨hWF, ?_, ?_⟩
    · intro c hc
      obtain ⟨⟨c₁, idx⟩, hci, hc_in⟩ := List.mem_flatMap.mp hc
      have hc₁ : c₁ ∈ F := List.mem_of_getElem? ((List.mem_zipIdx_iff_getElem? (l := F)).mp hci)
      dsimp only [compileOne] at hc_in
      cases hr : c₁.rel with
      | falsum => simp only [hr, List.mem_singleton] at hc_in; subst hc_in; rfl
      | eq =>
        simp only [hr, List.mem_singleton] at hc_in; subst hc_in
        simpa [hr] using hWF c₁ hc₁
      | rel k r =>
        simp only [hr] at hc_in
        exact wellFormed_instPPFormula (ppDef k r) c₁.scope _ c hc_in
    · have hex_wit : ∀ idx : Fin F.length,
          ∃ w : ℕ → M,
            ∀ c ∈ compileOne ((maxVar F + 1) + idx.1 * stepSize) F[idx.1],
              ConstraintHolds (fun v => if v < maxVar F + 1 then σ v
                else w (v - (maxVar F + 1) - idx.1 * stepSize)) c := by
        intro idx
        have hcF : F[idx.1] ∈ F := List.getElem_mem idx.2
        have hsat := hσ F[idx.1] hcF
        cases hr : F[idx.1].rel with
        | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
        | eq =>
          obtain ⟨hlen, heq⟩ := (constraintHolds_of_rel_eq hr).mp hsat
          refine ⟨fun _ => Classical.arbitrary M, fun c hc => ?_⟩
          simp only [compileOne, hr, List.mem_singleton] at hc; subst hc
          refine ⟨hlen, ?_⟩
          have h0 : F[idx.1].scope[0]'(by omega) < maxVar F + 1 :=
            lt_maxVar_add_one hcF (List.getElem_mem _)
          have h1 : F[idx.1].scope[1]'(by omega) < maxVar F + 1 :=
            lt_maxVar_add_one hcF (List.getElem_mem _)
          simp only [h0, h1, ↓reduceIte]; exact heq
        | rel k r =>
          obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
          obtain ⟨ys, hys⟩ := (hppDef k r _).mp hrel
          let w : ℕ → M := fun j => if hj : j < (ppDef k r).numQuant then ys ⟨j, hj⟩ else
            Classical.arbitrary M
          refine ⟨w, ?_⟩
          simp only [compileOne, hr]
          let τ : ℕ → M := fun v => if v < maxVar F + 1 then σ v else
            w (v - (maxVar F + 1) - idx.1 * stepSize)
          change InstanceSatisfied τ (instPPFormula (ppDef k r) F[idx.1].scope
            ((maxVar F + 1) + idx.1 * stepSize))
          rw [instanceSatisfied_instPPFormula_iff (ppDef k r) F[idx.1].scope hlen]
          refine (forall₂_congr fun at_ _ => iff_of_eq (congrArg (PPAtom.Realize M at_) ?_)).mpr hys
          ext x
          cases x with
          | inl i =>
            dsimp only [Sum.elim_inl]
            have hi : i.1 < F[idx.1].scope.length := by omega
            have hlt : F[idx.1].scope[i.1]'hi < maxVar F + 1 :=
              lt_maxVar_add_one hcF (List.getElem_mem hi)
            simp only [τ, hlt, ↓reduceIte]
          | inr j =>
            dsimp only [Sum.elim_inr]
            have hge : ¬((maxVar F + 1) + idx.1 * stepSize + j.1 < maxVar F + 1) := by omega
            have hsub : (maxVar F + 1) + idx.1 * stepSize + j.1 - (maxVar F + 1) -
                idx.1 * stepSize = j.1 := by omega
            simp only [τ, hge, ↓reduceIte, hsub, w, j.2, ↓reduceDIte]
      choose wit hwit using hex_wit
      let B := maxVar F + 1
      let τ : ℕ → M := fun v =>
        if v < B then σ v
        else
          let idx := (v - B) / stepSize
          if hidx : idx < F.length then wit ⟨idx, hidx⟩ ((v - B) % stepSize)
          else Classical.arbitrary M
      refine ⟨τ, fun c hc => ?_⟩
      obtain ⟨⟨c₁, idx⟩, hci, hc_in⟩ := List.mem_flatMap.mp hc
      have hget := (List.mem_zipIdx_iff_getElem? (l := F)).mp hci
      have hidx_lt : idx < F.length := by
        rcases hq : F[idx]? with _ | val
        · simp [hq] at hget
        · exact (List.getElem?_eq_some_iff.mp hq).1
      have hc₁_eq : F[idx] = c₁ := Option.some.inj
        (by simpa [List.getElem?_eq_getElem hidx_lt] using hget)
      subst hc₁_eq
      have hhold := hwit ⟨idx, hidx_lt⟩ c hc_in
      refine (ConstraintHolds.congr ?_).mp hhold
      intro v hv
      by_cases hvB : v < B
      · simp only [τ, B, hvB, ↓reduceIte]
      · simp only [τ, B, hvB, ↓reduceIte]
        have hcF : F[idx] ∈ F := List.getElem_mem hidx_lt
        cases hr : F[idx].rel with
        | falsum =>
          simp only [compileOne, hr, List.mem_singleton] at hc_in; subst hc_in
          simp at hv
        | eq =>
          simp only [compileOne, hr, List.mem_singleton] at hc_in; subst hc_in
          exact absurd (lt_maxVar_add_one hcF hv) hvB
        | rel k r =>
          simp only [compileOne, hr] at hc_in
          have hmem_v : v ∈ (instPPFormula (ppDef k r) F[idx].scope (B + idx * stepSize)).vars :=
            List.mem_flatMap.mpr ⟨c, hc_in, hv⟩
          rcases mem_vars_instPPFormula_lt (ppDef k r) F[idx].scope
            (B + idx * stepSize) v hmem_v with (hva | hv0) | ⟨hlo, hhi⟩
          · exact absurd (lt_maxVar_add_one hcF hva) hvB
          · exact absurd (by omega : v < B) hvB
          · have hstep_pos : 0 < stepSize := by omega
            have hrem_lt : v - B - idx * stepSize < stepSize := by
              have := hstep_ge k r; omega
            have hmul : idx * stepSize = stepSize * idx := Nat.mul_comm _ _
            have hv_eq : v - B = (v - B - idx * stepSize) + stepSize * idx := by omega
            have hdiv : (v - B) / stepSize = idx := by
              rw [hv_eq, Nat.add_mul_div_left _ _ hstep_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
            have hmod : (v - B) % stepSize = v - B - idx * stepSize :=
              calc (v - B) % stepSize
                  = (v - B - idx * stepSize + stepSize * idx) % stepSize :=
                      congrArg (· % stepSize) hv_eq
                _ = (v - B - idx * stepSize) % stepSize := Nat.add_mul_mod_self_left _ _ _
                _ = v - B - idx * stepSize := Nat.mod_eq_of_lt hrem_lt
            change wit ⟨idx, hidx_lt⟩ (v - B - idx * stepSize) =
              if h : (v - B) / stepSize < F.length then
                wit ⟨(v - B) / stepSize, h⟩ ((v - B) % stepSize)
              else Classical.arbitrary M
            rw [dite_eq_left_of_eq_true (eq_true (hdiv.symm ▸ hidx_lt))]
            congr 1
            · exact Fin.ext hdiv.symm
            · exact hmod.symm
  · rintro ⟨hWF, _, τ, hτ⟩
    refine ⟨hWF, τ, fun c hc => ?_⟩
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hc
    have hzip_mem : (F[idx], idx) ∈ F.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hidx_lt]
    have hpart : InstanceSatisfied τ (compileOne ((maxVar F + 1) + idx * stepSize) F[idx]) :=
      fun c' hc' => hτ c' (List.mem_flatMap.mpr ⟨(F[idx], idx), hzip_mem, hc'⟩)
    cases hr : F[idx].rel with
    | falsum =>
      exact False.elim (hpart ⟨.falsum, []⟩ (by simp [compileOne, hr]))
    | eq =>
      have h1 := hpart ⟨.eq, F[idx].scope⟩ (by simp [compileOne, hr])
      rw [constraintHolds_eq_iff] at h1
      exact (constraintHolds_of_rel_eq hr).mpr h1
    | rel k r =>
      have hlen : F[idx].scope.length = k := by
        simpa [hr] using hWF F[idx] (List.getElem_mem hidx_lt)
      rw [constraintHolds_of_rel_rel hr]
      refine ⟨hlen, (hppDef k r _).mpr ?_⟩
      simp only [compileOne, hr] at hpart
      have hall := (instanceSatisfied_instPPFormula_iff (ppDef k r) F[idx].scope hlen
        ((maxVar F + 1) + idx * stepSize) τ).mp hpart
      exact ⟨fun j => τ ((maxVar F + 1) + idx * stepSize + j.1), hall⟩

/-- Every finite-signature relational structure with a constant endomorphism has `StructureCSP` in
`Cslib.Complexity.P`. -/
theorem structureCSP_mem_P_of_hasConstantEndomorphism {L : Language.{0, 0}}
    [Finite (AtomSym L)] (enc : AtomSym L ↪ List Bool)
    {M : Type w} [L.Structure M] (hconst : HasConstantEndomorphism L M) :
    StructureCSP L M ∈ P (encCSP enc encNat) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hconst
  let okSym : AtomSym L → Bool
    | .falsum => false
    | .eq => true
    | .rel k r => decide (Structure.RelMap r (fun _ : Fin k => c₀))
  let dec (F : CSP (AtomSym L) ℕ) : Bool :=
    CSP.validArity atomArity F && F.all fun c => okSym c.rel
  refine ⟨dec, ?_, fun F => ?_⟩
  · have hok : ComputableInPolyTime okSym enc encBool := ComputableInPolyTime.of_finite _
    have hall : ComputableInPolyTime (fun F : CSP (AtomSym L) ℕ => F.all fun c => okSym c.rel)
        (encCSP enc encNat) encBool :=
      ComputableInPolyTime.allWithInput ComputableInPolyTime.id'
        (hok.comp (encConstraint_rel_polyTime
          (ComputableInPolyTime.snd (encCSP enc encNat) (encConstraint enc encNat))))
    exact (CSP.computableInPolyTime_validArity enc atomArity).bool_and' hall
  · rw [mem_structureCSP_iff]
    simp only [dec, Bool.and_eq_true, CSP.validArity_eq_true_iff, List.all_eq_true]
    refine and_congr_right fun hWF => ⟨?_, ?_⟩
    · rintro ⟨σ, hσ⟩ c hc
      cases hr : c.rel with
      | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp (hσ c hc))
      | eq => rfl
      | rel k r =>
        obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp (hσ c hc)
        have hconst_rel : Structure.RelMap r (fun _ : Fin k => c₀) :=
          hc₀.2 r (fun _ => fun i => σ (c.scope[i.1]'(hlen ▸ i.2))) (fun _ => hrel)
        simp only [okSym, decide_eq_true_eq]
        exact hconst_rel
    · intro hall
      refine ⟨fun _ => c₀, fun c hc => ?_⟩
      have hlen := hWF c hc
      have hcok := hall c hc
      cases hr : c.rel with
      | falsum => simp [okSym, hr] at hcok
      | eq =>
        rw [constraintHolds_of_rel_eq hr]; exact ⟨by simpa [hr] using hlen, rfl⟩
      | rel k r =>
        simp only [okSym, hr, decide_eq_true_eq] at hcok
        rw [constraintHolds_of_rel_rel hr]
        exact ⟨by simpa [hr] using hlen, hcok⟩

/-- Helper: given a finite set `V` and two maps `g, h : ℕ → M` that are both injective on `V`,
there is a permutation `π : Equiv.Perm M` satisfying `∀ v ∈ V, π (g v) = h v`. -/
theorem exists_perm_agree_on_finset {M : Type*} (V : Finset ℕ) (g h : ℕ → M)
    (hg : Set.InjOn g V) (hh : Set.InjOn h V) :
    ∃ π : Equiv.Perm M, ∀ v ∈ V, π (g v) = h v := by
  classical
  induction V using Finset.induction with
  | empty => exact ⟨Equiv.refl M, fun _ h => nomatch h⟩
  | insert a V ha ih =>
    have hsub : (V : Set ℕ) ⊆ (insert a V : Finset ℕ) := by simp
    obtain ⟨π, hπ⟩ := ih (hg.mono hsub) (hh.mono hsub)
    let x := π (g a)
    let y := h a
    refine ⟨π.trans (Equiv.swap x y), fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · simp [x, y]
    · have hne_x : π (g v) ≠ x := fun heq => by
        have hga : g v = g a := π.injective heq
        exact ha (hg (Finset.mem_insert_of_mem hv') (Finset.mem_insert_self a V) hga ▸ hv')
      have hne_y : π (g v) ≠ y := fun heq => by
        have hhv : h v = h a := (hπ v hv').symm.trans heq
        exact ha (hh (Finset.mem_insert_of_mem hv') (Finset.mem_insert_self a V) hhv ▸ hv')
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hne_x hne_y, hπ v hv']

/-- Helper: substituting `v ↦ u` with `u ≤ v` does not increase the binary framed encoding length
of a CSP instance. -/
private theorem length_encCSP_relabel_le {Rel : Type} (encRel : Rel ↪ List Bool)
    (F : CSP Rel ℕ) (f : ℕ → ℕ) (hf : ∀ v, f v ≤ v) :
    (encCSP encRel encNat (F.relabel f)).length ≤ (encCSP encRel encNat F).length := by
  unfold CSP.relabel encCSP
  refine length_encList_map_le (encConstraint encRel encNat) (encConstraint encRel encNat)
    fun c _ => ?_
  simp only [encConstraint_apply, Constraint.relabel, length_encPair]
  refine Nat.add_le_add_left ?_ _
  refine length_encList_map_le encNat encNat fun v _ => ?_
  simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hf v)

/-- Helper: compiling an ep-definition of `≠` for all pairs in `plist` into an atomic CSP
extension of `projG` preserves satisfiability and enforces injectivity on `V`. -/
private theorem ep_diseq_extension {L : Language.{0, 0}} {T : L.Theory}
    {ds : List (PPFormula L (Fin 2))}
    (hds : ∀ (M : Type) [Nonempty M] [L.Structure M],
      M ⊨ T → ∀ a b : M, a ≠ b ↔ ∃ φ ∈ ds, φ.Realize M ![a, b])
    {projG : CSP (AtomSym L) ℕ} (hWF : projG.WellFormed (atomArity (L := L)))
    (V : Finset ℕ) (BG : ℕ)
    (hBG_proj : ∀ v ∈ projG.vars, v < BG) (hBG_V : ∀ v ∈ V, v < BG)
    (A : Type) [Nonempty A] [L.Structure A] (hTA : A ⊨ T)
    (σA : ℕ → A) (hσA_sat : InstanceSatisfied σA projG)
    (hσA_inj : Set.InjOn σA V) :
    ∃ G' : CSP (AtomSym L) ℕ,
      G' ∈ TheoryCSP L T ∧
      ∀ (M : Type) [Nonempty M] [L.Structure M], M ⊨ T →
        ∀ s : ℕ → M, InstanceSatisfied s G' →
          InstanceSatisfied s projG ∧ Set.InjOn s V := by
  classical
  let P : Finset (ℕ × ℕ) := (V ×ˢ V).filter fun p => p.1 < p.2
  let plist : List (ℕ × ℕ) := P.val.toList
  have hex_disj : ∀ p ∈ plist, ∃ φ ∈ ds, φ.Realize A ![σA p.1, σA p.2] := by
    intro p hp
    obtain ⟨hVV, hlt⟩ := Finset.mem_filter.mp (Multiset.mem_toList.mp hp)
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hVV
    exact (hds A hTA (σA p.1) (σA p.2)).mp fun heq => hlt.ne (hσA_inj h1 h2 heq)
  let pick (p : ℕ × ℕ) : PPFormula L (Fin 2) :=
    if h : p ∈ plist then (hex_disj p h).choose else ⟨0, []⟩
  have hstep_le : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a (pick x).numQuant) acc ∧
      ∀ x ∈ l, (pick x).numQuant ≤ l.foldl (fun a x => max a (pick x).numQuant) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons a l ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc (pick a).numQuant)
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  let step : ℕ := 1 + plist.foldl (fun acc p => max acc (pick p).numQuant) 0
  let G' : CSP (AtomSym L) ℕ :=
    projG ++ plist.zipIdx.flatMap fun pi =>
      instPPFormula (pick pi.1) [pi.1.1, pi.1.2] (BG + pi.2 * step)
  refine ⟨G', ?_, ?_⟩
  · have hWF' : G'.WellFormed atomArity := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hWF c h1
      · obtain ⟨⟨p, idx⟩, _, hc_in⟩ := List.mem_flatMap.mp h2
        exact wellFormed_instPPFormula (pick p) [p.1, p.2] _ c hc_in
    have hex_y : ∀ idx : Fin plist.length, ∃ ys : Fin (pick plist[idx.1]).numQuant → A,
        ∀ at_ : PPAtom L (Fin 2 ⊕ Fin (pick plist[idx.1]).numQuant),
          at_ ∈ (pick plist[idx.1]).atoms →
          at_.Realize A (Sum.elim ![σA plist[idx.1].1, σA plist[idx.1].2] ys) := by
      intro idx
      have hmem : plist[idx.1] ∈ plist := List.getElem_mem idx.2
      have hpick : pick plist[idx.1] = (hex_disj plist[idx.1] hmem).choose :=
        dite_eq_left_of_eq_true (eq_true hmem)
      rw [hpick]
      exact (hex_disj plist[idx.1] hmem).choose_spec.2
    choose y hy using hex_y
    let τ : ℕ → A := fun w =>
      if w < BG then σA w
      else
        let idx := (w - BG) / step
        if hidx : idx < plist.length then
          let r := (w - BG) % step
          if hr : r < (pick plist[idx]).numQuant then y ⟨idx, hidx⟩ ⟨r, hr⟩ else σA w
        else σA w
    refine mem_theoryCSP_of_model hWF' τ ?_
    rw [InstanceSatisfied.append_iff]
    refine ⟨(InstanceSatisfied.congr fun w hw => by simp [τ, hBG_proj w hw]).mpr hσA_sat, ?_⟩
    intro c hc
    obtain ⟨⟨p, idx⟩, hpi, hc_in⟩ := List.mem_flatMap.mp hc
    have hget := (List.mem_zipIdx_iff_getElem? (l := plist)).mp hpi
    have hidx_lt : idx < plist.length := by
      rcases hq : plist[idx]? with _ | val
      · simp [hq] at hget
      · exact (List.getElem?_eq_some_iff.mp hq).1
    have hp_eq : plist[idx] = p :=
      Option.some.inj (by simpa [List.getElem?_eq_getElem hidx_lt] using hget)
    subst hp_eq
    have hp_inP : plist[idx] ∈ P := Multiset.mem_toList.mp (List.getElem_mem hidx_lt)
    obtain ⟨hVV, _⟩ := Finset.mem_filter.mp hp_inP
    obtain ⟨h1V, h2V⟩ := Finset.mem_product.mp hVV
    have hlt1 : plist[idx].1 < BG := hBG_V _ h1V
    have hlt2 : plist[idx].2 < BG := hBG_V _ h2V
    have hstep_pos : 0 < step := by omega
    have hbound_ev : (pick plist[idx]).numQuant < step := by
      have := (hstep_le plist 0).2 plist[idx] (List.getElem_mem hidx_lt)
      omega
    have hall : InstanceSatisfied τ (instPPFormula (pick plist[idx]) [plist[idx].1, plist[idx].2]
        (BG + idx * step)) := by
      have hlen2 : [plist[idx].1, plist[idx].2].length = 2 := rfl
      rw [instanceSatisfied_instPPFormula_iff (pick plist[idx]) [plist[idx].1, plist[idx].2] hlen2]
      refine (forall₂_congr fun at_ _ => iff_of_eq (congrArg (PPAtom.Realize A at_) ?_)).mpr
        (hy ⟨idx, hidx_lt⟩)
      ext x
      cases x with
      | inl i => fin_cases i <;> simp [τ, hlt1, hlt2]
      | inr j =>
        dsimp only [Sum.elim_inr]
        have hge : ¬(BG + idx * step + j.1 < BG) := by omega
        have hmul : idx * step = step * idx := Nat.mul_comm _ _
        have hsub : BG + idx * step + j.1 - BG = j.1 + step * idx := by omega
        have hj_lt : j.1 < step := lt_trans j.2 hbound_ev
        have hdiv : (BG + idx * step + j.1 - BG) / step = idx :=
          calc (BG + idx * step + j.1 - BG) / step
              = (j.1 + step * idx) / step := by rw [hsub]
            _ = j.1 / step + idx := Nat.add_mul_div_left _ _ hstep_pos
            _ = idx := by rw [Nat.div_eq_of_lt hj_lt, zero_add]
        have hmod : (BG + idx * step + j.1 - BG) % step = j.1 :=
          calc (BG + idx * step + j.1 - BG) % step
              = (j.1 + step * idx) % step := by rw [hsub]
            _ = j.1 % step := Nat.add_mul_mod_self_left _ _ _
            _ = j.1 := Nat.mod_eq_of_lt hj_lt
        simp only [τ, hge, ↓reduceIte]
        have hdiv_lt : (BG + idx * step + j.1 - BG) / step < plist.length := hdiv.symm ▸ hidx_lt
        rw [dite_eq_left_of_eq_true (eq_true hdiv_lt)]
        have hget_eq : plist[(BG + idx * step + j.1 - BG) / step]'hdiv_lt = plist[idx]'hidx_lt := by
          congr 1
        have hr_lt : (BG + idx * step + j.1 - BG) % step <
            (pick (plist[(BG + idx * step + j.1 - BG) / step]'hdiv_lt)).numQuant := by
          rw [hget_eq, hmod]; exact j.2
        rw [dite_eq_left_of_eq_true (eq_true hr_lt)]
        have hcast : ∀ (k : ℕ) (hk : k < plist.length) (r : ℕ)
            (hr : r < (pick plist[k]).numQuant),
            k = idx → r = j.1 → y ⟨k, hk⟩ ⟨r, hr⟩ = y ⟨idx, hidx_lt⟩ j := by
          intro k hk r hr rfl rfl; rfl
        exact hcast _ _ _ _ hdiv hmod
    exact hall c hc_in
  · intro M _ _ hMT s hs
    rw [InstanceSatisfied.append_iff] at hs
    refine ⟨hs.1, fun x hx y hy hxy => ?_⟩
    have hpair_ne : ∀ a b, a ∈ V → b ∈ V → a < b → s a ≠ s b := by
      intro a b ha hb hlt
      have hp_inP : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩
      have hp_inL : (a, b) ∈ plist := Multiset.mem_toList.mpr hp_inP
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hp_inL
      have hzip_mem : ((a, b), idx) ∈ plist.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [List.getElem?_eq_getElem hidx_lt, hidx_eq]
      have hpart : InstanceSatisfied s (instPPFormula (pick (a, b)) [a, b] (BG + idx * step)) :=
        fun c hc => hs.2 c (List.mem_flatMap.mpr ⟨((a, b), idx), hzip_mem, hc⟩)
      have hlen2 : [a, b].length = 2 := rfl
      have hall := (instanceSatisfied_instPPFormula_iff _ _ hlen2 _ s).mp hpart
      apply (hds M hMT (s a) (s b)).mpr
      refine ⟨pick (a, b), by simpa [pick, hp_inL] using (hex_disj (a, b) hp_inL).choose_spec.1,
        fun j => s (BG + idx * step + j.1), ?_⟩
      refine (forall₂_congr fun at_ _ => iff_of_eq (congrArg (PPAtom.Realize M at_) ?_)).mpr hall
      ext w
      cases w with
      | inl i => fin_cases i <;> rfl
      | inr j => rfl
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact absurd hxy (hpair_ne x y hx hy hlt)
    · exact heq
    · exact absurd hxy.symm (hpair_ne y x hy hx hgt)

private theorem finite_atomSym_sum {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)] : Finite (AtomSym (L₁.sum L₂)) := by
  let f : AtomSym (L₁.sum L₂) → AtomSym L₁ ⊕ AtomSym L₂ := fun s =>
    match s with
    | .falsum => Sum.inl .falsum
    | .eq => Sum.inl .eq
    | .rel k (Sum.inl r) => Sum.inl (.rel k r)
    | .rel k (Sum.inr r) => Sum.inr (.rel k r)
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | falsum =>
      cases b with
      | falsum => rfl
      | eq => simp [f] at hab
      | rel k r => rcases r with r | r <;> simp [f] at hab
    | eq =>
      cases b with
      | falsum => simp [f] at hab
      | eq => rfl
      | rel k r => rcases r with r | r <;> simp [f] at hab
    | rel k1 r1 =>
      cases r1 with
      | inl r1 =>
        cases b with
        | falsum => simp [f] at hab
        | eq => simp [f] at hab
        | rel k2 r2 =>
          cases r2 with
          | inl r2 =>
            simp only [f, Sum.inl.injEq, AtomSym.rel.injEq] at hab
            rcases hab with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
          | inr r2 => simp [f] at hab
      | inr r1 =>
        cases b with
        | falsum => simp [f] at hab
        | eq => simp [f] at hab
        | rel k2 r2 =>
          cases r2 with
          | inl r2 => simp [f] at hab
          | inr r2 =>
            simp only [f, Sum.inr.injEq, AtomSym.rel.injEq] at hab
            rcases hab with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
  exact Finite.of_injective f hf

private theorem computableInPolyTime_projectLeft {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (enc₁ : AtomSym L₁ ↪ List Bool) (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool) :
    ComputableInPolyTime (projectLeft (L₁ := L₁) (L₂ := L₂))
      (encCSP enc₁₂ encNat) (encCSP enc₁ encNat) := by
  let _ : Finite (AtomSym (L₁.sum L₂)) := finite_atomSym_sum
  let projOne (c : Constraint (AtomSym (L₁.sum L₂)) ℕ) : CSP (AtomSym L₁) ℕ :=
    match c.rel with
    | .falsum => [⟨.falsum, c.scope⟩]
    | .eq => [⟨.eq, c.scope⟩]
    | .rel k (Sum.inl r) => [⟨.rel k r, c.scope⟩]
    | .rel _ (Sum.inr _) => []
  have hbody : ComputableInPolyTime
      (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × Constraint (AtomSym (L₁.sum L₂)) ℕ =>
        projOne p.2)
      (encPair (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat))
      (encCSP enc₁ encNat) := by
    have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd
      (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat))
    have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd
      (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat))
    have hfin := ComputableInPolyTime.finite_cases (output := encCSP enc₁ encNat) htag
      (branch := fun (s : AtomSym (L₁.sum L₂))
        (p : CSP (AtomSym (L₁.sum L₂)) ℕ × Constraint (AtomSym (L₁.sum L₂)) ℕ) =>
        (match s with
        | .falsum => [⟨.falsum, p.2.scope⟩]
        | .eq => [⟨.eq, p.2.scope⟩]
        | .rel k (Sum.inl r) => [⟨.rel k r, p.2.scope⟩]
        | .rel _ (Sum.inr _) => [] : CSP (AtomSym L₁) ℕ))
      (fun s => by
        cases s with
        | falsum => exact computableInPolyTime_singletonConstraint enc₁ .falsum hsc
        | eq => exact computableInPolyTime_singletonConstraint enc₁ .eq hsc
        | rel k r =>
          rcases r with r | r
          · exact computableInPolyTime_singletonConstraint enc₁ (.rel k r) hsc
          · exact ComputableInPolyTime.const (encOut := encCSP enc₁ encNat) [])
    exact hfin.of_enc_eq fun p => rfl
  have hflat : ComputableInPolyTime
      (fun F : CSP (AtomSym (L₁.sum L₂)) ℕ => F.flatMap projOne)
      (encCSP enc₁₂ encNat) (encCSP enc₁ encNat) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' hbody
  refine hflat.of_enc_eq fun F => ?_
  congr 1
  induction F with
  | nil => rfl
  | cons c F ih =>
    rw [projectLeft_cons, List.flatMap_cons]
    cases hr : c.rel with
    | falsum => simpa [projOne, hr] using ih
    | eq => simpa [projOne, hr] using ih
    | rel k r => rcases r with r | r <;> simpa [projOne, hr] using ih

private theorem computableInPolyTime_projectRight {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (enc₂ : AtomSym L₂ ↪ List Bool) (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool) :
    ComputableInPolyTime (projectRight (L₁ := L₁) (L₂ := L₂))
      (encCSP enc₁₂ encNat) (encCSP enc₂ encNat) := by
  let _ : Finite (AtomSym (L₁.sum L₂)) := finite_atomSym_sum
  let projOne (c : Constraint (AtomSym (L₁.sum L₂)) ℕ) : CSP (AtomSym L₂) ℕ :=
    match c.rel with
    | .falsum => [⟨.falsum, c.scope⟩]
    | .eq => [⟨.eq, c.scope⟩]
    | .rel _ (Sum.inl _) => []
    | .rel k (Sum.inr r) => [⟨.rel k r, c.scope⟩]
  have hbody : ComputableInPolyTime
      (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × Constraint (AtomSym (L₁.sum L₂)) ℕ =>
        projOne p.2)
      (encPair (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat))
      (encCSP enc₂ encNat) := by
    have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd
      (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat))
    have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd
      (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat))
    have hfin := ComputableInPolyTime.finite_cases (output := encCSP enc₂ encNat) htag
      (branch := fun (s : AtomSym (L₁.sum L₂))
        (p : CSP (AtomSym (L₁.sum L₂)) ℕ × Constraint (AtomSym (L₁.sum L₂)) ℕ) =>
        (match s with
        | .falsum => [⟨.falsum, p.2.scope⟩]
        | .eq => [⟨.eq, p.2.scope⟩]
        | .rel _ (Sum.inl _) => []
        | .rel k (Sum.inr r) => [⟨.rel k r, p.2.scope⟩] : CSP (AtomSym L₂) ℕ))
      (fun s => by
        cases s with
        | falsum => exact computableInPolyTime_singletonConstraint enc₂ .falsum hsc
        | eq => exact computableInPolyTime_singletonConstraint enc₂ .eq hsc
        | rel k r =>
          rcases r with r | r
          · exact ComputableInPolyTime.const (encOut := encCSP enc₂ encNat) []
          · exact computableInPolyTime_singletonConstraint enc₂ (.rel k r) hsc)
    exact hfin.of_enc_eq fun p => rfl
  have hflat : ComputableInPolyTime
      (fun F : CSP (AtomSym (L₁.sum L₂)) ℕ => F.flatMap projOne)
      (encCSP enc₁₂ encNat) (encCSP enc₂ encNat) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' hbody
  refine hflat.of_enc_eq fun F => ?_
  congr 1
  induction F with
  | nil => rfl
  | cons c F ih =>
    rw [projectRight_cons, List.flatMap_cons]
    cases hr : c.rel with
    | falsum => simpa [projOne, hr] using ih
    | eq => simpa [projOne, hr] using ih
    | rel k r => rcases r with r | r <;> simpa [projOne, hr] using ih

/-- **Polynomial-time tractability of disjoint theory combinations (weakened Nelson–Oppen).**
Let `T₁` and `T₂` be cardinality-compatible theories over finite, disjoint relational signatures
`L₁` and `L₂` whose CSPs lie in `Cslib.Complexity.P`. If `≠` is independent from both `T₁` and `T₂`
and has an existential positive definition in both `T₁` and `T₂`, then `TheoryCSP (L₁.sum L₂)
(unionOfTheories T₁ T₂)` lies in `Cslib.Complexity.P`. -/
theorem theoryCSP_union_mem_P {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (enc₁ : AtomSym L₁ ↪ List Bool) (enc₂ : AtomSym L₂ ↪ List Bool)
    (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool)
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (hcompat : AreCardinalityCompatible T₁ T₂)
    (hP₁ : TheoryCSP L₁ T₁ ∈ P (encCSP enc₁ encNat))
    (hP₂ : TheoryCSP L₂ T₂ ∈ P (encCSP enc₂ encNat))
    (hind₁ : IsDiseqIndependent L₁ T₁) (hind₂ : IsDiseqIndependent L₂ T₂)
    (hep₁ : HasEPDefOfNe L₁ T₁) (hep₂ : HasEPDefOfNe L₂ T₂) :
    TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂) ∈ P (encCSP enc₁₂ encNat) := by
  classical
  let _ : Finite (AtomSym (L₁.sum L₂)) := finite_atomSym_sum
  obtain ⟨dec₁, hdec₁_poly, hdec₁_spec⟩ := hP₁
  obtain ⟨dec₂, hdec₂_poly, hdec₂_spec⟩ := hP₂
  obtain ⟨ds₁, hds₁⟩ := hep₁
  obtain ⟨ds₂, hds₂⟩ := hep₂
  let canBeNeq₁ (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (u v : ℕ) : Bool :=
    ds₁.any fun φ => dec₁ (projectLeft F ++ instPPFormula φ [u, v] (maxVar F + 1))
  let canBeNeq₂ (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (u v : ℕ) : Bool :=
    ds₂.any fun φ => dec₂ (projectRight F ++ instPPFormula φ [u, v] (maxVar F + 1))
  let mustMerge (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (p : ℕ × ℕ) : Bool :=
    decide (p.1 < p.2) && (!canBeNeq₁ F p.1 p.2 || !canBeNeq₂ F p.1 p.2)
  let varPairs (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : List (ℕ × ℕ) :=
    F.vars.flatMap fun u => F.vars.map fun v => (u, v)
  let findMerge (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : Option (ℕ × ℕ) :=
    (varPairs F).find? (mustMerge F)
  let mergeStep (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : CSP (AtomSym (L₁.sum L₂)) ℕ :=
    match findMerge F with
    | none => F
    | some (u, v) => F.relabel fun w => if w == v then u else w
  let dec (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : Bool :=
    CSP.validArity atomArity F &&
      let G := mergeStep^[F.vars.length] F
      dec₁ (projectLeft G) && dec₂ (projectRight G)
  have hprojL := computableInPolyTime_projectLeft (L₁ := L₁) (L₂ := L₂) enc₁ enc₁₂
  have hprojR := computableInPolyTime_projectRight (L₁ := L₁) (L₂ := L₂) enc₂ enc₁₂
  have hmerge_poly :
      ComputableInPolyTime mergeStep (encCSP enc₁₂ encNat) (encCSP enc₁₂ encNat) := by
    let encF := encCSP enc₁₂ encNat
    let encFP := encPair encF (encPair encNat encNat)
    have hvarsF := computableInPolyTime_cspVars enc₁₂
    have hmaxF := computableInPolyTime_maxVar enc₁₂
    have hpairList : ComputableInPolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => [p.2.1, p.2.2])
        encFP (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        (((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)).prod
          ((ComputableInPolyTime.cons encNat).comp
            (((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)).prod
              (ComputableInPolyTime.const []))))
    have hbaseP : ComputableInPolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => maxVar p.1 + 1) encFP encNat :=
      ComputableInPolyTime.binary_add' (hmaxF.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.const 1)
    have hcan1 : ComputableInPolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => canBeNeq₁ p.1 p.2.1 p.2.2)
        encFP encBool := by
      refine ComputableInPolyTime.anyConst ds₁ fun φ _ => ?_
      have happ : ComputableInPolyTime
          (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) =>
            projectLeft p.1 ++ instPPFormula φ [p.2.1, p.2.2] (maxVar p.1 + 1))
          encFP (encCSP enc₁ encNat) :=
        (ComputableInPolyTime.listAppend (encConstraint enc₁ encNat)).comp
          ((hprojL.comp (ComputableInPolyTime.fst _ _)).prod
            (computableInPolyTime_instPPFormula enc₁ φ hpairList hbaseP))
      exact hdec₁_poly.comp happ
    have hcan2 : ComputableInPolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => canBeNeq₂ p.1 p.2.1 p.2.2)
        encFP encBool := by
      refine ComputableInPolyTime.anyConst ds₂ fun φ _ => ?_
      have happ : ComputableInPolyTime
          (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) =>
            projectRight p.1 ++ instPPFormula φ [p.2.1, p.2.2] (maxVar p.1 + 1))
          encFP (encCSP enc₂ encNat) :=
        (ComputableInPolyTime.listAppend (encConstraint enc₂ encNat)).comp
          ((hprojR.comp (ComputableInPolyTime.fst _ _)).prod
            (computableInPolyTime_instPPFormula enc₂ φ hpairList hbaseP))
      exact hdec₂_poly.comp happ
    have hmust : ComputableInPolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => mustMerge p.1 p.2) encFP encBool := by
      have hlt : ComputableInPolyTime
          (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => decide (p.2.1 < p.2.2))
          encFP encBool :=
        ComputableInPolyTime.binary_lt'
          ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
          ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))
      exact hlt.bool_and' ((ComputableInPolyTime.bool_not.comp hcan1).bool_or'
        (ComputableInPolyTime.bool_not.comp hcan2))
    have hpairs : ComputableInPolyTime varPairs encF (encList (encPair encNat encNat)) := by
      unfold varPairs
      refine ComputableInPolyTime.flatMapWithInput hvarsF ?_
      refine ComputableInPolyTime.mapWith
        (par := fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × ℕ => p.2)
        (list := fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × ℕ => p.1.vars)
        (f := fun q : ℕ × ℕ => (q.1, q.2)) ComputableInPolyTime.id'
        (ComputableInPolyTime.snd encF encNat)
        (hvarsF.comp (ComputableInPolyTime.fst encF encNat))
    have hfind : ComputableInPolyTime findMerge encF (encOption (encPair encNat encNat)) :=
      ComputableInPolyTime.findWithInput hpairs hmust
    have hrelabel : ComputableInPolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) =>
          p.1.relabel fun w => if w == p.2.2 then p.2.1 else w)
        (encPair encF (encPair encNat encNat)) encF := by
      have hmap : ComputableInPolyTime
          (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) =>
            p.1.map fun c => (⟨c.rel, c.scope.map fun w => if w == p.2.2 then p.2.1 else w⟩ :
              Constraint (AtomSym (L₁.sum L₂)) ℕ))
          (encPair encF (encPair encNat encNat)) encF := by
        refine ComputableInPolyTime.mapWith
          (par := fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => p.2)
          (list := fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => p.1)
          (f := fun q : (ℕ × ℕ) × Constraint (AtomSym (L₁.sum L₂)) ℕ =>
            (⟨q.2.rel, q.2.scope.map fun w => if w == q.1.2 then q.1.1 else w⟩ :
              Constraint (AtomSym (L₁.sum L₂)) ℕ))
          ?_ (ComputableInPolyTime.snd encF (encPair encNat encNat))
          (ComputableInPolyTime.fst encF (encPair encNat encNat))
        refine encConstraint_mk_polyTime
          (encConstraint_rel_polyTime (ComputableInPolyTime.snd _ _)) ?_
        refine ComputableInPolyTime.mapWith
          (par := fun q : (ℕ × ℕ) × Constraint (AtomSym (L₁.sum L₂)) ℕ => q.1)
          (list := fun q : (ℕ × ℕ) × Constraint (AtomSym (L₁.sum L₂)) ℕ => q.2.scope)
          (f := fun r : (ℕ × ℕ) × ℕ => if r.2 == r.1.2 then r.1.1 else r.2)
          ?_ (ComputableInPolyTime.fst _ _)
          (encConstraint_scope_polyTime (ComputableInPolyTime.snd _ _))
        have hbeq : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => r.2 == r.1.2)
            (encPair (encPair encNat encNat) encNat) encBool :=
          ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
            ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst _ _))
        exact hbeq.ite
          ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
      exact hmap.of_enc_eq fun _ => rfl
    refine (hfind.optionElimWithInput
      (body := fun F uv => F.relabel fun w => if w == uv.2 then uv.1 else w)
      ComputableInPolyTime.id' hrelabel).of_enc_eq fun F => ?_
    dsimp only [mergeStep]; cases findMerge F <;> rfl
  have hmerge_len : ∀ F, (encCSP enc₁₂ encNat (mergeStep F)).length ≤
      (encCSP enc₁₂ encNat F).length := by
    intro F
    dsimp only [mergeStep]
    cases hf : findMerge F with
    | none => exact le_rfl
    | some uv =>
      rcases uv with ⟨u, v⟩
      have hmust_uv : mustMerge F (u, v) = true := List.find?_some hf
      have huv_lt : u < v := by
        simp only [mustMerge, Bool.and_eq_true, decide_eq_true_eq] at hmust_uv
        exact hmust_uv.1
      refine length_encCSP_relabel_le enc₁₂ F _ fun w => ?_
      by_cases hw : w = v
      · subst hw; simp [huv_lt.le]
      · simp [hw]
  have hiter_len : ∀ F i, (encCSP enc₁₂ encNat (mergeStep^[i] F)).length ≤
      (encCSP enc₁₂ encNat F).length := by
    intro F i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hmerge_len _).trans ih
  have hloop_poly : ComputableInPolyTime
      (fun F : CSP (AtomSym (L₁.sum L₂)) ℕ => mergeStep^[F.vars.length] F)
      (encCSP enc₁₂ encNat) (encCSP enc₁₂ encNat) := by
    have hcount : ComputableInPolyTime (fun F : CSP (AtomSym (L₁.sum L₂)) ℕ => F.vars.length)
        (encCSP enc₁₂ encNat) encUnary :=
      (ComputableInPolyTime.length_list encNat).comp (computableInPolyTime_cspVars enc₁₂)
    exact ComputableInPolyTime.iterate hcount ComputableInPolyTime.id' hmerge_poly
      (bound := fun F => (encCSP enc₁₂ encNat F).length) .self (fun F i _ => hiter_len F i)
  refine ⟨dec, ?_, ?_⟩
  · exact (CSP.computableInPolyTime_validArity enc₁₂ atomArity).bool_and'
      ((hdec₁_poly.comp (hprojL.comp hloop_poly)).bool_and'
        (hdec₂_poly.comp (hprojR.comp hloop_poly)))
  have hcan_iff : ∀ {L : Language.{0, 0}} {T : L.Theory} {decL : CSP (AtomSym L) ℕ → Bool}
      {ds : List (PPFormula L (Fin 2))},
      (∀ G, G ∈ TheoryCSP L T ↔ decL G = true) →
      (∀ (M : Type) [Nonempty M] [L.Structure M],
        M ⊨ T → ∀ a b : M, a ≠ b ↔ ∃ φ ∈ ds, φ.Realize M ![a, b]) →
      ∀ (projG : CSP (AtomSym L) ℕ) (B u v : ℕ),
        projG.WellFormed atomArity → (∀ w ∈ projG.vars, w < B) → u < B → v < B →
        ((ds.any fun φ => decL (projG ++ instPPFormula φ [u, v] B)) = true ↔
          ∃ (M : Type) (_ : Nonempty M) (_ : L.Structure M),
            M ⊨ T ∧ ∃ σ : ℕ → M, InstanceSatisfied σ projG ∧ σ u ≠ σ v) := by
    intro L T decL ds hdec_spec hds_spec projG B u v hWF hB_proj huB hvB
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨φ, hφ, ht⟩
      obtain ⟨M, hne, hst, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP ((hdec_spec _).mpr ht)
      rw [InstanceSatisfied.append_iff] at hσ
      refine ⟨M, hne, hst, hMT, σ, hσ.1, ?_⟩
      apply (hds_spec M hMT (σ u) (σ v)).mpr
      refine ⟨φ, hφ, fun j => σ (B + j.1), ?_⟩
      have hall := (instanceSatisfied_instPPFormula_iff φ [u, v] rfl B σ).mp hσ.2
      have heq_vec : (fun i : Fin 2 => σ ([u, v][i.1]'i.2)) = ![σ u, σ v] := by
        ext i; fin_cases i <;> rfl
      rwa [← heq_vec]
    · rintro ⟨M, hne, hst, hMT, σ, hσ_proj, huv_ne⟩
      obtain ⟨φ, hφ, ys, hys⟩ := (hds_spec M hMT (σ u) (σ v)).mp huv_ne
      refine ⟨φ, hφ, (hdec_spec _).mp ?_⟩
      let σ' : ℕ → M := fun w =>
        if w < B then σ w else if h : w - B < φ.numQuant then ys ⟨w - B, h⟩ else σ w
      have hWF' : (projG ++ instPPFormula φ [u, v] B).WellFormed atomArity := by
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hWF c h1
        · exact wellFormed_instPPFormula φ [u, v] B c h2
      refine mem_theoryCSP_of_model hWF' σ' ?_
      rw [InstanceSatisfied.append_iff]
      refine ⟨(InstanceSatisfied.congr fun w hw => by simp [σ', hB_proj w hw]).mpr hσ_proj, ?_⟩
      have hlen2 : [u, v].length = 2 := rfl
      rw [instanceSatisfied_instPPFormula_iff φ [u, v] hlen2 B σ']
      refine (forall₂_congr fun at_ _ => iff_of_eq (congrArg (PPAtom.Realize M at_) ?_)).mpr hys
      ext x
      cases x with
      | inl i => fin_cases i <;> simp [σ', huB, hvB]
      | inr j => simp [σ']
  have hstep_wf : ∀ F, F.WellFormed atomArity → (mergeStep F).WellFormed atomArity := by
    intro F hWF; dsimp only [mergeStep]
    cases findMerge F with
    | none => exact hWF
    | some uv =>
      intro c hc; obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      simpa [Constraint.relabel] using hWF c₀ hc₀
  have hstep_sat : ∀ F, F.WellFormed atomArity →
      (F ∈ TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂) ↔
        mergeStep F ∈ TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂)) := by
    intro F hWF; dsimp only [mergeStep]
    cases hf : findMerge F with
    | none => rfl
    | some uv =>
      rcases uv with ⟨u, v⟩
      have hmem_uv : (u, v) ∈ varPairs F := List.mem_of_find?_eq_some hf
      obtain ⟨u', hu', hmap⟩ := List.mem_flatMap.mp hmem_uv
      obtain ⟨v', hv', heq_uv⟩ := List.mem_map.mp hmap
      have hu : u ∈ F.vars := (Prod.mk.inj heq_uv).1 ▸ hu'
      have hv : v ∈ F.vars := (Prod.mk.inj heq_uv).2 ▸ hv'
      have hmust_uv : mustMerge F (u, v) = true := List.find?_some hf
      simp only [mustMerge, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hmust_uv
      constructor
      · intro hFmem
        obtain ⟨M, hne, hst, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hFmem
        have hM1 : @Theory.Model L₁ M (leftReduct L₁ L₂ M) T₁ := by
          have : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M (leftReduct L₁ L₂ M) _ :=
            LHom.isExpansionOn_reduct LHom.sumInl M
          exact (@LHom.onTheory_model L₁ (L₁.sum L₂) M (leftReduct L₁ L₂ M) _ LHom.sumInl _
            T₁).mp (Theory.model_union_iff.mp hMT).1
        have hM2 : @Theory.Model L₂ M (rightReduct L₁ L₂ M) T₂ := by
          have : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M (rightReduct L₁ L₂ M) _ :=
            LHom.isExpansionOn_reduct LHom.sumInr M
          exact (@LHom.onTheory_model L₂ (L₁.sum L₂) M (rightReduct L₁ L₂ M) _ LHom.sumInr _
            T₂).mp (Theory.model_union_iff.mp hMT).2
        rcases (instanceSatisfied_sum_iff σ F).mp hσ with ⟨hsat1, hsat2⟩
        have hσ_eq : σ u = σ v := by
          by_contra hne_uv
          rcases hmust_uv.2 with h1 | h2
          · have ht := (hcan_iff hdec₁_spec hds₁ (projectLeft F) (maxVar F + 1) u v
              (wellFormed_projectLeft hWF)
              (fun w hw =>
                Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectLeft hw)))
              (Nat.lt_succ_of_le (le_maxVar_of_mem_vars hu))
              (Nat.lt_succ_of_le (le_maxVar_of_mem_vars hv))).mpr
                ⟨M, hne, leftReduct L₁ L₂ M, hM1, σ, hsat1, hne_uv⟩
            have hc1 :
                (ds₁.any fun φ =>
                  dec₁ (projectLeft F ++ instPPFormula φ [u, v] (maxVar F + 1))) =
                canBeNeq₁ F u v := rfl
            rw [hc1, h1] at ht
            exact Bool.false_ne_true ht
          · have ht := (hcan_iff hdec₂_spec hds₂ (projectRight F) (maxVar F + 1) u v
              (wellFormed_projectRight hWF)
              (fun w hw =>
                Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectRight hw)))
              (Nat.lt_succ_of_le (le_maxVar_of_mem_vars hu))
              (Nat.lt_succ_of_le (le_maxVar_of_mem_vars hv))).mpr
                ⟨M, hne, rightReduct L₁ L₂ M, hM2, σ, hsat2, hne_uv⟩
            have hc2 :
                (ds₂.any fun φ =>
                  dec₂ (projectRight F ++ instPPFormula φ [u, v] (maxVar F + 1))) =
                canBeNeq₂ F u v := rfl
            rw [hc2, h2] at ht
            exact Bool.false_ne_true ht
        have hWF' : (F.relabel fun w => if w == v then u else w).WellFormed atomArity := by
          intro c hc; obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          simpa [Constraint.relabel] using hWF c₀ hc₀
        refine mem_theoryCSP_of_model hWF' σ ?_
        rw [InstanceSatisfied.relabel_iff]
        refine (InstanceSatisfied.congr fun w _ => ?_).mpr hσ
        by_cases hw : w = v
        · subst hw; simp [hσ_eq]
        · simp [hw]
      · intro hGmem
        obtain ⟨M, _, _, _, σ, hσ⟩ := exists_model_of_mem_theoryCSP hGmem
        rw [InstanceSatisfied.relabel_iff] at hσ
        exact mem_theoryCSP_of_model hWF _ hσ
  have hstep_card : ∀ F, (findMerge F).isSome →
      (mergeStep F).vars.toFinset.card < F.vars.toFinset.card := by
    intro F hsome; dsimp only [mergeStep]
    cases hf : findMerge F with
    | none => simp [hf] at hsome
    | some uv =>
      rcases uv with ⟨u, v⟩
      have hmem_uv : (u, v) ∈ varPairs F := List.mem_of_find?_eq_some hf
      obtain ⟨u', hu', hmap⟩ := List.mem_flatMap.mp hmem_uv
      obtain ⟨v', hv', heq_uv⟩ := List.mem_map.mp hmap
      have hu : u ∈ F.vars := (Prod.mk.inj heq_uv).1 ▸ hu'
      have hv : v ∈ F.vars := (Prod.mk.inj heq_uv).2 ▸ hv'
      have hmust_uv : mustMerge F (u, v) = true := List.find?_some hf
      have huv_ne : u ≠ v := by
        simp only [mustMerge, Bool.and_eq_true, decide_eq_true_eq] at hmust_uv
        exact hmust_uv.1.ne
      have hsub : (F.relabel fun w => if w == v then u else w).vars.toFinset ⊂ F.vars.toFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => ?_, fun heq => ?_⟩
        · have hw' : w ∈ (F.relabel fun x => if x == v then u else x).vars :=
            List.mem_toFinset.mp hw
          obtain ⟨c, hc, hwc⟩ := List.mem_flatMap.mp hw'
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hwc
          by_cases h0 : w₀ = v
          · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact List.mem_toFinset.mpr hu
          · simp only [beq_iff_eq, h0, ↓reduceIte]
            exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c₀, hc₀, hw₀⟩)
        · have hv_in : v ∈ (F.relabel fun x => if x == v then u else x).vars :=
            List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr hv)
          obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv_in
          obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
          obtain ⟨w₀, _, hw₀⟩ := List.mem_map.mp hvc
          by_cases h0 : w₀ = v
          · simp only [h0, beq_self_eq_true, ↓reduceIte] at hw₀; exact huv_ne hw₀
          · simp only [beq_iff_eq, h0, ↓reduceIte] at hw₀
      exact Finset.card_lt_card hsub
  have hfix : ∀ (k : ℕ) (G : CSP (AtomSym (L₁.sum L₂)) ℕ), G.vars.toFinset.card ≤ k →
      findMerge (mergeStep^[k] G) = none := by
    intro k
    induction k with
    | zero =>
      intro G hk
      have hemp : G.vars.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      have hvars_nil : G.vars = [] := by
        cases hv : G.vars with
        | nil => rfl
        | cons x _ =>
          exact absurd (List.mem_toFinset.mpr (hv ▸ List.mem_cons_self))
            (hemp ▸ Finset.notMem_empty x)
      simp [findMerge, varPairs, hvars_nil]
    | succ k ih =>
      intro G hk
      rw [Function.iterate_succ_apply]
      cases hf : findMerge G with
      | none =>
        have hm : mergeStep G = G := by simp [mergeStep, hf]
        have hfix_all : ∀ n, mergeStep^[n] G = G := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply', ihn, hm]
        rw [hm, hfix_all k, hf]
      | some uv =>
        have hlt := hstep_card G (by simp [hf])
        exact ih (mergeStep G) (by omega)
  intro F
  simp only [dec, Bool.and_eq_true, CSP.validArity_eq_true_iff]
  have hiter_wf_sat : ∀ n, F.WellFormed atomArity →
      (mergeStep^[n] F).WellFormed atomArity ∧
        (F ∈ TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂) ↔
          mergeStep^[n] F ∈ TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂)) := by
    intro n hWF
    induction n with
    | zero => exact ⟨hWF, Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hstep_wf _ ih.1, ih.2.trans (hstep_sat _ ih.1)⟩
  constructor
  · intro hFmem
    have hWF := hFmem.1
    have hGmem := (hiter_wf_sat F.vars.length hWF).2.mp hFmem
    obtain ⟨M, hne, hst, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hGmem
    have hM1 : @Theory.Model L₁ M (leftReduct L₁ L₂ M) T₁ := by
      have : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M (leftReduct L₁ L₂ M) _ :=
        LHom.isExpansionOn_reduct LHom.sumInl M
      exact (@LHom.onTheory_model L₁ (L₁.sum L₂) M (leftReduct L₁ L₂ M) _ LHom.sumInl _ T₁).mp
        (Theory.model_union_iff.mp hMT).1
    have hM2 : @Theory.Model L₂ M (rightReduct L₁ L₂ M) T₂ := by
      have : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M (rightReduct L₁ L₂ M) _ :=
        LHom.isExpansionOn_reduct LHom.sumInr M
      exact (@LHom.onTheory_model L₂ (L₁.sum L₂) M (rightReduct L₁ L₂ M) _ LHom.sumInr _ T₂).mp
        (Theory.model_union_iff.mp hMT).2
    rcases (instanceSatisfied_sum_iff σ _).mp hσ with ⟨hsat1, hsat2⟩
    exact ⟨hWF,
      (hdec₁_spec _).mp (@mem_theoryCSP_of_model L₁ T₁ M hne (leftReduct L₁ L₂ M) hM1 _
        (wellFormed_projectLeft hGmem.1) σ hsat1),
      (hdec₂_spec _).mp (@mem_theoryCSP_of_model L₂ T₂ M hne (rightReduct L₁ L₂ M) hM2 _
        (wellFormed_projectRight hGmem.1) σ hsat2)⟩
  · rintro ⟨hWF, h1_t, h2_t⟩
    obtain ⟨hG_WF, hFG_iff⟩ := hiter_wf_sat F.vars.length hWF
    rw [hFG_iff]
    let G := mergeStep^[F.vars.length] F
    have hG_fix : findMerge G = none := hfix F.vars.length F (List.toFinset_card_le F.vars)
    have hG1_mem : projectLeft G ∈ TheoryCSP L₁ T₁ := (hdec₁_spec _).mpr h1_t
    have hG2_mem : projectRight G ∈ TheoryCSP L₂ T₂ := (hdec₂_spec _).mpr h2_t
    let V : Finset ℕ := G.vars.toFinset
    let P : Finset (ℕ × ℕ) := (V ×ˢ V).filter fun p => p.1 < p.2
    have hpair_ok : ∀ p ∈ P, canBeNeq₁ G p.1 p.2 = true ∧ canBeNeq₂ G p.1 p.2 = true := by
      intro p hp
      obtain ⟨hVV, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hVV
      have hp_mem : p ∈ varPairs G :=
        List.mem_flatMap.mpr ⟨p.1, List.mem_toFinset.mp hp1,
          List.mem_map.mpr ⟨p.2, List.mem_toFinset.mp hp2, rfl⟩⟩
      have hfalse : mustMerge G p = false :=
        Bool.eq_false_iff.mpr (List.find?_eq_none.mp hG_fix p hp_mem)
      simp only [mustMerge, hlt, decide_true, Bool.true_and, Bool.or_eq_false_iff,
        Bool.not_eq_false'] at hfalse
      exact hfalse
    obtain ⟨A₁, hneA₁, hstA₁, hTA₁, σA₁, hσA₁_sat, hσA₁_ne⟩ := hind₁ (projectLeft G) hG1_mem P
      fun p hp => by
        obtain ⟨hVV, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hVV
        exact (hcan_iff hdec₁_spec hds₁ (projectLeft G) (maxVar G + 1) p.1 p.2
          (wellFormed_projectLeft hG_WF)
          (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectLeft hw)))
          (Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hp1)))
          (Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hp2)))).mp
            (hpair_ok p hp).1
    obtain ⟨A₂, hneA₂, hstA₂, hTA₂, σA₂, hσA₂_sat, hσA₂_ne⟩ := hind₂ (projectRight G) hG2_mem P
      fun p hp => by
        obtain ⟨hVV, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hVV
        exact (hcan_iff hdec₂_spec hds₂ (projectRight G) (maxVar G + 1) p.1 p.2
          (wellFormed_projectRight hG_WF)
          (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectRight hw)))
          (Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hp1)))
          (Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hp2)))).mp
            (hpair_ok p hp).2
    have hσA₁_inj : Set.InjOn σA₁ V := fun x hx y hy hxy => by
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact absurd hxy
          (hσA₁_ne (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩))
      · exact heq
      · exact absurd hxy.symm
          (hσA₁_ne (y, x) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hgt⟩))
    have hσA₂_inj : Set.InjOn σA₂ V := fun x hx y hy hxy => by
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact absurd hxy
          (hσA₂_ne (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩))
      · exact heq
      · exact absurd hxy.symm
          (hσA₂_ne (y, x) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hgt⟩))
    obtain ⟨G₁', hG₁'_mem, hG₁'_spec⟩ := ep_diseq_extension hds₁ (wellFormed_projectLeft hG_WF)
      V (maxVar G + 1)
      (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectLeft hw)))
      (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hw)))
      A₁ hTA₁ σA₁ hσA₁_sat hσA₁_inj
    obtain ⟨G₂', hG₂'_mem, hG₂'_spec⟩ := ep_diseq_extension hds₂ (wellFormed_projectRight hG_WF)
      V (maxVar G + 1)
      (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectRight hw)))
      (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hw)))
      A₂ hTA₂ σA₂ hσA₂_sat hσA₂_inj
    obtain ⟨M₁, M₂, hne1, hne2, hst1, hst2, ⟨e⟩, hM1, hM2, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ :=
      hcompat G₁' G₂' hG₁'_mem hG₂'_mem
    obtain ⟨hs₁_sat, hs₁_inj⟩ := hG₁'_spec M₁ hM1 s₁ hs₁
    obtain ⟨hs₂_sat, hs₂_inj⟩ := hG₂'_spec M₂ hM2 s₂ hs₂
    obtain ⟨π, hπ⟩ := exists_perm_agree_on_finset V (e ∘ s₁) s₂
      (fun x hx y hy hxy => hs₁_inj hx hy (e.injective hxy)) hs₂_inj
    let f : M₁ ≃ M₂ := e.trans π
    let st2On1 : L₂.Structure M₁ :=
      { funMap := fun {n} fn xs => f.symm (Structure.funMap fn (f ∘ xs))
        RelMap := fun {n} r xs => Structure.RelMap r (f ∘ xs) }
    let e2 : @FirstOrder.Language.Equiv L₂ M₁ M₂ st2On1 hst2 :=
      { toEquiv := f
        map_fun' := fun fn xs => by simp [st2On1]
        map_rel' := fun r xs => Iff.rfl }
    let stSum : (L₁.sum L₂).Structure M₁ := @PaperLib.ModelTheory.sumStructure L₁ L₂ M₁ hst1 st2On1
    have hM1_T1 : @Theory.Model (L₁.sum L₂) M₁ stSum
        ((LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onTheory T₁) := by
      have : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M₁ hst1 stSum :=
        { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
      exact (@LHom.onTheory_model L₁ (L₁.sum L₂) M₁ hst1 stSum LHom.sumInl this T₁).mpr hM1
    have hM1_T2 : @Theory.Model (L₁.sum L₂) M₁ stSum
        ((LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onTheory T₂) := by
      have : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M₁ st2On1 stSum :=
        { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
      exact (@LHom.onTheory_model L₂ (L₁.sum L₂) M₁ st2On1 stSum LHom.sumInr this T₂).mpr
        ((e2.toElementaryEmbedding.elementarilyEquivalent.theory_model_iff).mpr hM2)
    have hM1_union : @Theory.Model (L₁.sum L₂) M₁ stSum (unionOfTheories T₁ T₂) :=
      model_unionOfTheories_iff.mpr ⟨hM1_T1, hM1_T2⟩
    refine @mem_theoryCSP_of_model (L₁.sum L₂) (unionOfTheories T₁ T₂) M₁ hne1 stSum hM1_union
      G hG_WF s₁ ?_
    rw [instanceSatisfied_sum_iff]
    refine ⟨hs₁_sat, ?_⟩
    change @InstanceSatisfied L₂ M₁ st2On1 s₁ (projectRight G)
    rw [← @InstanceSatisfied.map_equiv L₂ M₁ M₂ st2On1 hst2 e2 s₁ (projectRight G)]
    refine (InstanceSatisfied.congr ?_).mpr hs₂_sat
    intro v hv
    exact hπ v (List.mem_toFinset.mpr (mem_vars_of_mem_projectRight hv))

end PPCompilationAndTractability

end PaperLib.CSP
