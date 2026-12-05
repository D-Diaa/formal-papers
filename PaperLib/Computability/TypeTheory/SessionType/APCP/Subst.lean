module

public import PaperLib.Computability.TypeTheory.SessionType.APCP.Syntax

import Mathlib.Data.Nat.Notation

/-!
# $\alpha$-Equivalence, Substitution, Recursion Unfolding, and Prefix Sugar in APCP

This module develops cofinite $\alpha$-equivalence, canonical fresh-name selection, simultaneous
and single capture-avoiding channel-name substitution, guarded recursion unfolding, sugared
sequential prefix combinators, and a binder-coincidence refutation witness for APCP process terms.

## Main declarations

- `PaperLib.APCP.AlphaEq`, `PaperLib.APCP.AlphaEqBranches`, `PaperLib.APCP.AlphaEq.refl`,
  `PaperLib.APCP.AlphaEq.symm`, `PaperLib.APCP.AlphaEq.trans`,
  `PaperLib.APCP.AlphaEq.equivalence`, `PaperLib.APCP.AlphaEq.permName`,
  `PaperLib.APCP.AlphaEq.size_eq`, `PaperLib.APCP.AlphaEq.fn_eq`: cofinite $\alpha$-equivalence
  and equivariance.
- `PaperLib.APCP.freshName`, `PaperLib.APCP.freshName_notMem`: canonical fresh-name choice.
- `PaperLib.APCP.Proc.substSim`, `PaperLib.APCP.Proc.substSim_def`,
  `PaperLib.APCP.Proc.fn_substSim`, `PaperLib.APCP.Proc.substSim_id`,
  `PaperLib.APCP.Proc.substSim_eq_of_eqOn`: simultaneous capture-avoiding channel substitution.
- `PaperLib.APCP.Proc.substListFn`, `PaperLib.APCP.Proc.substName`,
  `PaperLib.APCP.Proc.substNames`: single and parallel list-based channel substitutions.
- `PaperLib.APCP.Proc.unfoldRec`, `PaperLib.APCP.Proc.unfoldRec_def`,
  `PaperLib.APCP.Proc.fn_unfoldRec_subset`, `PaperLib.APCP.Proc.fn_unfoldRec_subset_of_subset`:
  capture-avoiding recursion unfolding.
- `PaperLib.APCP.boundOutputWith`, `PaperLib.APCP.boundOutput`,
  `PaperLib.APCP.boundSelectWith`, `PaperLib.APCP.boundSelect`,
  `PaperLib.APCP.sugaredInputWith`, `PaperLib.APCP.sugaredInput`,
  `PaperLib.APCP.sugaredBranchWith`, `PaperLib.APCP.sugaredBranch`:
  derived sequential prefix combinators.
- `PaperLib.APCP.exists_not_alphaEq_distinct_vs_collided`: binder-coincidence refutation witness.
-/

public section

namespace PaperLib.APCP

open _root_.APCP (Proc)

universe u v w

section AlphaEquiv

mutual
  /-- Cofinite $\alpha$-equivalence on APCP process terms. Bound channel names in `input`,
  `branch`, and `res` are equated by cofinite quantification over fresh swap renamings (preserving
  binder equality/distinctness on pairs), while parameter lists in `recDef` and `recCall` are free
  context names compared syntactically. -/
  inductive AlphaEq {Name : Type u} {Label : Type v} {RecVar : Type w}
      [DecidableEq Name] [Infinite Name] :
      Proc Name Label RecVar → Proc Name Label RecVar → Prop
    | output (x y z : Name) : AlphaEq (.output x y z) (.output x y z)
    | input {x y₁ z₁ y₂ z₂ : Name} {P₁ P₂ : Proc Name Label RecVar} (L : Finset Name) :
        (y₁ = z₁ ↔ y₂ = z₂) →
        (∀ v ∉ L, ∀ w ∉ L, v ≠ w →
          AlphaEq ((P₁.permName (Equiv.swap y₁ v)).permName (Equiv.swap z₁ w))
            ((P₂.permName (Equiv.swap y₂ v)).permName (Equiv.swap z₂ w))) →
        AlphaEq (.input x y₁ z₁ P₁) (.input x y₂ z₂ P₂)
    | select (x z : Name) (l : Label) : AlphaEq (.select x z l) (.select x z l)
    | branch {x z₁ z₂ : Name} {bs₁ bs₂ : List (Label × Proc Name Label RecVar)}
        (L : Finset Name) :
        (∀ v ∉ L,
          AlphaEqBranches
            (bs₁.map (Prod.map id (Proc.permName (Equiv.swap z₁ v))))
            (bs₂.map (Prod.map id (Proc.permName (Equiv.swap z₂ v))))) →
        AlphaEq (.branch x z₁ bs₁) (.branch x z₂ bs₂)
    | res {fwdEn : Bool} {x₁ y₁ x₂ y₂ : Name} {P₁ P₂ : Proc Name Label RecVar}
        (L : Finset Name) :
        (x₁ = y₁ ↔ x₂ = y₂) →
        (∀ v ∉ L, ∀ w ∉ L, v ≠ w →
          AlphaEq ((P₁.permName (Equiv.swap x₁ v)).permName (Equiv.swap y₁ w))
            ((P₂.permName (Equiv.swap x₂ v)).permName (Equiv.swap y₂ w))) →
        AlphaEq (.res fwdEn x₁ y₁ P₁) (.res fwdEn x₂ y₂ P₂)
    | par {P₁ P₂ Q₁ Q₂ : Proc Name Label RecVar} :
        AlphaEq P₁ P₂ → AlphaEq Q₁ Q₂ → AlphaEq (.par P₁ Q₁) (.par P₂ Q₂)
    | nil : AlphaEq .nil .nil
    | fwd (x y : Name) : AlphaEq (.fwd x y) (.fwd x y)
    | recDef (X : RecVar) (zs : List Name) {P₁ P₂ : Proc Name Label RecVar} :
        AlphaEq P₁ P₂ → AlphaEq (.recDef X zs P₁) (.recDef X zs P₂)
    | recCall (X : RecVar) (args : List Name) :
        AlphaEq (.recCall X args) (.recCall X args)

  /-- Pointwise $\alpha$-equivalence on labelled branch lists, matching labels syntactically. -/
  inductive AlphaEqBranches {Name : Type u} {Label : Type v} {RecVar : Type w}
      [DecidableEq Name] [Infinite Name] :
      List (Label × Proc Name Label RecVar) → List (Label × Proc Name Label RecVar) → Prop
    | nil : AlphaEqBranches [] []
    | cons {ℓ : Label} {P₁ P₂ : Proc Name Label RecVar}
        {bs₁ bs₂ : List (Label × Proc Name Label RecVar)} :
        AlphaEq P₁ P₂ → AlphaEqBranches bs₁ bs₂ →
        AlphaEqBranches ((ℓ, P₁) :: bs₁) ((ℓ, P₂) :: bs₂)
end

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

private lemma size_permName_lt_branch {x z : Name} {π : Equiv.Perm Name}
    {q : Label × Proc Name Label RecVar} {bs : List (Label × Proc Name Label RecVar)}
    (hq : q ∈ bs) : (q.2.permName π).size < (Proc.branch x z bs).size := by
  rw [Proc.size_permName]; exact Proc.size_lt_branch_of_mem hq

variable [DecidableEq Name] [Infinite Name]

private lemma alphaEqBranches_refl_of {bs : List (Label × Proc Name Label RecVar)}
    (h : ∀ p ∈ bs, AlphaEq p.2 p.2) : AlphaEqBranches bs bs := by
  induction bs with | nil => exact .nil | cons p _ ih =>
    exact .cons (h p (by simp)) (ih fun q hq ↦ h q (by simp [hq]))

/-- Reflexivity of cofinite $\alpha$-equivalence. -/
@[refl] theorem AlphaEq.refl (P : Proc Name Label RecVar) : AlphaEq P P := by
  induction P using Proc.size_rec with
  | step P ih =>
    cases P with
    | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => constructor
    | input _ _ _ _ => exact .input ∅ Iff.rfl fun _ _ _ _ _ ↦ ih _ (by simp)
    | branch _ _ _ =>
      refine .branch ∅ fun _ _ ↦ alphaEqBranches_refl_of fun p hp ↦ ?_
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact ih _ (size_permName_lt_branch hq)
    | res _ _ _ _ => exact .res ∅ Iff.rfl fun _ _ _ _ _ ↦ ih _ (by simp)
    | par _ _ => exact .par (ih _ (by simp; omega)) (ih _ (by simp; omega))
    | recDef X zs _ => exact .recDef X zs (ih _ (by simp))

/-- Reflexivity of pointwise branch $\alpha$-equivalence. -/
@[refl] theorem AlphaEqBranches.refl (bs : List (Label × Proc Name Label RecVar)) :
    AlphaEqBranches bs bs := alphaEqBranches_refl_of fun p _ ↦ AlphaEq.refl p.2

private lemma alphaEqBranches_symm_of {bs₁ bs₂ : List (Label × Proc Name Label RecVar)}
    (h : AlphaEqBranches bs₁ bs₂) (ih : ∀ p ∈ bs₁, ∀ Q, AlphaEq p.2 Q → AlphaEq Q p.2) :
    AlphaEqBranches bs₂ bs₁ := by
  cases h with
  | nil => exact .nil
  | cons hP hbs =>
    exact .cons (ih _ List.mem_cons_self _ hP)
      (alphaEqBranches_symm_of hbs fun q hq ↦ ih q (List.mem_cons_of_mem _ hq))

/-- Symmetry of cofinite $\alpha$-equivalence. -/
@[symm] theorem AlphaEq.symm {P₁ P₂ : Proc Name Label RecVar} (h : AlphaEq P₁ P₂) :
    AlphaEq P₂ P₁ := by
  induction P₁ using Proc.size_rec generalizing P₂ with
  | step P₁ ih =>
    cases h with
    | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => constructor
    | input L heq hb =>
      exact .input L heq.symm fun v hv w hw hvw ↦ ih _ (by simp) (hb v hv w hw hvw)
    | branch L hbs =>
      refine .branch L fun v hv ↦ alphaEqBranches_symm_of (hbs v hv) fun p hp Q hQ ↦ ?_
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact ih _ (size_permName_lt_branch hq) hQ
    | res L heq hb =>
      exact .res L heq.symm fun v hv w hw hvw ↦ ih _ (by simp) (hb v hv w hw hvw)
    | par hP hQ => exact .par (ih _ (by simp; omega) hP) (ih _ (by simp; omega) hQ)
    | recDef X zs hP => exact .recDef X zs (ih _ (by simp) hP)

/-- Symmetry of pointwise branch $\alpha$-equivalence. -/
@[symm] theorem AlphaEqBranches.symm {bs₁ bs₂ : List (Label × Proc Name Label RecVar)}
    (h : AlphaEqBranches bs₁ bs₂) : AlphaEqBranches bs₂ bs₁ :=
  alphaEqBranches_symm_of h fun _ _ _ hP ↦ hP.symm

private lemma alphaEqBranches_trans_of {bs₁ bs₂ bs₃ : List (Label × Proc Name Label RecVar)}
    (h₁₂ : AlphaEqBranches bs₁ bs₂) (h₂₃ : AlphaEqBranches bs₂ bs₃)
    (ih : ∀ p ∈ bs₁, ∀ Q R, AlphaEq p.2 Q → AlphaEq Q R → AlphaEq p.2 R) :
    AlphaEqBranches bs₁ bs₃ := by
  cases h₁₂ with
  | nil => cases h₂₃; exact .nil
  | cons hP hbs => cases h₂₃ with | cons hP' hbs' =>
    exact .cons (ih _ List.mem_cons_self _ _ hP hP')
      (alphaEqBranches_trans_of hbs hbs' fun q hq ↦ ih q (List.mem_cons_of_mem _ hq))

/-- Transitivity of cofinite $\alpha$-equivalence. -/
@[trans] theorem AlphaEq.trans {P₁ P₂ P₃ : Proc Name Label RecVar}
    (h₁₂ : AlphaEq P₁ P₂) (h₂₃ : AlphaEq P₂ P₃) : AlphaEq P₁ P₃ := by
  induction P₁ using Proc.size_rec generalizing P₂ P₃ with
  | step P₁ ih =>
    cases h₁₂ with
    | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => cases h₂₃; constructor
    | input L₁ heq₁ hb₁ => cases h₂₃ with | input L₂ heq₂ hb₂ =>
      refine .input (L₁ ∪ L₂) (heq₁.trans heq₂) fun v hv w hw hvw ↦ ?_
      simp only [Finset.mem_union, not_or] at hv hw
      exact ih _ (by simp) (hb₁ v hv.1 w hw.1 hvw) (hb₂ v hv.2 w hw.2 hvw)
    | branch L₁ hbs₁ => cases h₂₃ with | branch L₂ hbs₂ =>
      refine .branch (L₁ ∪ L₂) fun v hv ↦ ?_
      simp only [Finset.mem_union, not_or] at hv
      refine alphaEqBranches_trans_of (hbs₁ v hv.1) (hbs₂ v hv.2) fun p hp Q R hQ hR ↦ ?_
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact ih _ (size_permName_lt_branch hq) hQ hR
    | res L₁ heq₁ hb₁ => cases h₂₃ with | res L₂ heq₂ hb₂ =>
      refine .res (L₁ ∪ L₂) (heq₁.trans heq₂) fun v hv w hw hvw ↦ ?_
      simp only [Finset.mem_union, not_or] at hv hw
      exact ih _ (by simp) (hb₁ v hv.1 w hw.1 hvw) (hb₂ v hv.2 w hw.2 hvw)
    | par hP₁ hQ₁ => cases h₂₃ with | par hP₂ hQ₂ =>
      exact .par (ih _ (by simp; omega) hP₁ hP₂) (ih _ (by simp; omega) hQ₁ hQ₂)
    | recDef X zs hP₁ => cases h₂₃ with | recDef _ _ hP₂ =>
      exact .recDef X zs (ih _ (by simp) hP₁ hP₂)

/-- Transitivity of pointwise branch $\alpha$-equivalence. -/
@[trans] theorem AlphaEqBranches.trans {bs₁ bs₂ bs₃ : List (Label × Proc Name Label RecVar)}
    (h₁₂ : AlphaEqBranches bs₁ bs₂) (h₂₃ : AlphaEqBranches bs₂ bs₃) :
    AlphaEqBranches bs₁ bs₃ := alphaEqBranches_trans_of h₁₂ h₂₃ fun _ _ _ _ h1 h2 ↦ h1.trans h2

/-- Cofinite $\alpha$-equivalence is an equivalence relation on `Proc`. -/
theorem AlphaEq.equivalence :
    Equivalence (AlphaEq (Name := Name) (Label := Label) (RecVar := RecVar)) where
  refl := AlphaEq.refl; symm := AlphaEq.symm; trans := AlphaEq.trans

private lemma alphaEqBranches_map_permName (π : Equiv.Perm Name)
    {bs₁ bs₂ : List (Label × Proc Name Label RecVar)} (h : AlphaEqBranches bs₁ bs₂)
    (ih : ∀ p ∈ bs₁, ∀ Q, AlphaEq p.2 Q → AlphaEq (p.2.permName π) (Q.permName π)) :
    AlphaEqBranches (bs₁.map (Prod.map id (Proc.permName π)))
      (bs₂.map (Prod.map id (Proc.permName π))) := by
  cases h with
  | nil => exact .nil
  | cons hP hbs =>
    exact .cons (ih _ List.mem_cons_self _ hP)
      (alphaEqBranches_map_permName π hbs fun q hq ↦ ih q (List.mem_cons_of_mem _ hq))

omit [Infinite Name] in
private lemma map_permName_swap_conj (π : Equiv.Perm Name) (z v' : Name)
    (bs : List (Label × Proc Name Label RecVar)) :
    (bs.map (Prod.map id (Proc.permName (Equiv.swap z (π⁻¹ v'))))).map
        (Prod.map id (Proc.permName π)) =
      (bs.map (Prod.map id (Proc.permName π))).map
        (Prod.map id (Proc.permName (Equiv.swap (π z) v'))) := by
  simp only [List.map_map]
  exact List.map_congr_left fun _ _ ↦ Prod.ext rfl (by simp [Proc.permName_swap_conj])

private lemma alphaEq_pair_permName_step (π : Equiv.Perm Name) (L : Finset Name)
    {a₁ b₁ a₂ b₂ : Name} {body₁ body₂ : Proc Name Label RecVar}
    (ih : ∀ v ∉ L, ∀ w ∉ L, v ≠ w →
      AlphaEq (((body₁.permName (Equiv.swap a₁ v)).permName (Equiv.swap b₁ w)).permName π)
        (((body₂.permName (Equiv.swap a₂ v)).permName (Equiv.swap b₂ w)).permName π)) :
    ∀ v' ∉ L.image π, ∀ w' ∉ L.image π, v' ≠ w' → AlphaEq
      (((body₁.permName π).permName (Equiv.swap (π a₁) v')).permName (Equiv.swap (π b₁) w'))
      (((body₂.permName π).permName (Equiv.swap (π a₂) v')).permName (Equiv.swap (π b₂) w')) := by
  intro v' hv' w' hw' hvw'
  have step (body : Proc Name Label RecVar) (a b : Name) :
      ((body.permName (Equiv.swap a (π⁻¹ v'))).permName (Equiv.swap b (π⁻¹ w'))).permName π =
        ((body.permName π).permName (Equiv.swap (π a) v')).permName (Equiv.swap (π b) w') := by
    rw [Proc.permName_swap_conj, Proc.permName_swap_conj, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hsub := ih (π⁻¹ v') (fun hm ↦ hv' (Finset.mem_image.mpr ⟨_, hm, by simp⟩))
    (π⁻¹ w') (fun hm ↦ hw' (Finset.mem_image.mpr ⟨_, hm, by simp⟩)) (π⁻¹.injective.ne hvw')
  rw [step body₁, step body₂] at hsub; exact hsub

/-- Cofinite $\alpha$-equivalence is equivariant under bijective channel-name permutations. -/
theorem AlphaEq.permName (π : Equiv.Perm Name) {P₁ P₂ : Proc Name Label RecVar}
    (h : AlphaEq P₁ P₂) : AlphaEq (P₁.permName π) (P₂.permName π) := by
  induction P₁ using Proc.size_rec generalizing P₂ with
  | step P₁ ih =>
    cases h with
    | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => simp; constructor
    | input L heq hb =>
      simp only [Proc.permName_input]
      exact .input (L.image π) (by simpa [π.injective.eq_iff] using heq)
        (alphaEq_pair_permName_step π L fun v hv w hw hvw ↦ ih _ (by simp) (hb v hv w hw hvw))
    | branch L hbs =>
      rename_i _ z₁ z₂ bs₁ bs₂; simp only [Proc.permName_branch]
      refine .branch (L.image π) fun v' hv' ↦ ?_
      have hbr := alphaEqBranches_map_permName π
        (hbs (π⁻¹ v') (fun hm ↦ hv' (Finset.mem_image.mpr ⟨_, hm, by simp⟩)))
        fun p hp Q hQ ↦ ?_
      · rw [map_permName_swap_conj π z₁ v' bs₁, map_permName_swap_conj π z₂ v' bs₂] at hbr
        exact hbr
      · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact ih _ (size_permName_lt_branch hq) hQ
    | res L heq hb =>
      simp only [Proc.permName_res]
      exact .res (L.image π) (by simpa [π.injective.eq_iff] using heq)
        (alphaEq_pair_permName_step π L fun v hv w hw hvw ↦ ih _ (by simp) (hb v hv w hw hvw))
    | par hP hQ =>
      simp only [Proc.permName_par]
      exact .par (ih _ (by simp; omega) hP) (ih _ (by simp; omega) hQ)
    | recDef X zs hP =>
      simp only [Proc.permName_recDef]; exact .recDef X (zs.map π) (ih _ (by simp) hP)

/-- Pointwise branch $\alpha$-equivalence is equivariant under channel-name permutations. -/
theorem AlphaEqBranches.permName (π : Equiv.Perm Name)
    {bs₁ bs₂ : List (Label × Proc Name Label RecVar)} (h : AlphaEqBranches bs₁ bs₂) :
    AlphaEqBranches (bs₁.map (Prod.map id (Proc.permName π)))
      (bs₂.map (Prod.map id (Proc.permName π))) :=
  alphaEqBranches_map_permName π h fun _ _ _ hP ↦ hP.permName π

end AlphaEquiv

section FreshName

/-- Canonical choice of a channel name outside a finite set `s`, assuming `[Infinite Name]`. -/
noncomputable def freshName {Name : Type u} [Infinite Name] (s : Finset Name) : Name :=
  Classical.choose (Infinite.exists_notMem_finset s)

/-- `freshName s` does not lie in `s`. -/
theorem freshName_notMem {Name : Type u} [Infinite Name] (s : Finset Name) :
    freshName s ∉ s := Classical.choose_spec (Infinite.exists_notMem_finset s)

end FreshName

section AlphaProperties

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

private lemma foldr_size_map_permName (π : Equiv.Perm Name)
    (bs : List (Label × Proc Name Label RecVar)) :
    (bs.map (Prod.map id (Proc.permName π))).foldr (fun p acc ↦ p.2.size + acc) 0 =
      bs.foldr (fun p acc ↦ p.2.size + acc) 0 := by
  induction bs with | nil => rfl | cons _ _ ih => simp [ih]

private lemma freshPair_exists {Name : Type u} [Infinite Name] (L : Finset Name) :
    ∃ v w : Name, v ∉ L ∧ w ∉ L ∧ v ≠ w := by
  classical
  let v := freshName L; let w := freshName (insert v L)
  have hw := freshName_notMem (insert v L); simp only [Finset.mem_insert, not_or] at hw
  exact ⟨v, w, freshName_notMem L, hw.2, Ne.symm hw.1⟩

variable [DecidableEq Name]

private lemma mem_erase_erase_iff_mem_fn_swap_swap {P : Proc Name Label RecVar}
    {x y v w u : Name} (hvP : v ∉ P.fn) (hwP : w ∉ P.fn) (hvx : v ≠ x) (hvy : v ≠ y)
    (hwx : w ≠ x) (hwy : w ≠ y) (hvw : v ≠ w) : u ∈ (P.fn.erase x).erase y ↔
      u ≠ v ∧ u ≠ w ∧ u ∈ ((P.permName (Equiv.swap x v)).permName (Equiv.swap y w)).fn := by
  simp only [Proc.mem_fn_permName, Equiv.swap_inv]
  by_cases huv : u = v <;> by_cases huw : u = w <;> by_cases huy : u = y <;>
    by_cases hux : u = x <;>
    simp_all [Equiv.swap_apply_def, hvw.symm, hvx.symm, hvy.symm, hwx.symm, hwy.symm]

private lemma mem_erase_foldr_iff_mem_fn_swap
    {bs : List (Label × Proc Name Label RecVar)} {z v u : Name}
    (hvbs : ∀ p ∈ bs, v ∉ p.2.fn) (hvz : v ≠ z) :
    u ∈ (bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅).erase z ↔
      u ≠ v ∧ u ∈ (bs.map (Prod.map id (Proc.permName (Equiv.swap z v)))).foldr
        (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅ := by
  simp only [Finset.mem_erase, Proc.mem_foldr_fn_iff, List.mem_map]; constructor
  · rintro ⟨huz, p, hp, hup⟩; have huv : u ≠ v := fun h ↦ hvbs p hp (h ▸ hup)
    refine ⟨huv, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [Prod.map_snd, Proc.mem_fn_permName, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne huz huv]
    exact hup
  · rintro ⟨huv, _, ⟨p, hp, rfl⟩, hu⟩
    rw [Prod.map_snd, Proc.mem_fn_permName, Equiv.swap_inv] at hu
    have huz : u ≠ z := fun h ↦ by subst h; rw [Equiv.swap_apply_left] at hu; exact hvbs p hp hu
    rw [Equiv.swap_apply_of_ne_of_ne huz huv] at hu; exact ⟨huz, p, hp, hu⟩

private lemma alphaEqBranches_foldr_eq_of [Infinite Name] {α : Type*}
    (f : Proc Name Label RecVar → α) (op : α → α → α) (z₀ : α)
    {as₁ as₂ : List (Label × Proc Name Label RecVar)} (h : AlphaEqBranches as₁ as₂)
    (ih : ∀ p ∈ as₁, ∀ Q, AlphaEq p.2 Q → f p.2 = f Q) :
    as₁.foldr (fun p acc ↦ op (f p.2) acc) z₀ =
      as₂.foldr (fun p acc ↦ op (f p.2) acc) z₀ := by
  cases h with | nil => rfl | cons hP hbs => simp only [List.foldr_cons]; rw [
    ih _ List.mem_cons_self _ hP,
    alphaEqBranches_foldr_eq_of f op z₀ hbs fun q hq ↦ ih q (List.mem_cons_of_mem _ hq)]

/-- Alpha-equivalent processes have equal structural size. -/
theorem AlphaEq.size_eq [Infinite Name] {P₁ P₂ : Proc Name Label RecVar} (h : AlphaEq P₁ P₂) :
    P₁.size = P₂.size := by
  induction P₁ using Proc.size_rec generalizing P₂ with
  | step P₁ ih =>
    cases h with
    | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => rfl
    | input L _ hb | res L _ hb =>
      obtain ⟨v, w, hv, hw, hvw⟩ := freshPair_exists L
      simpa [Proc.size_permName] using ih _ (by simp) (hb v hv w hw hvw)
    | branch L hbs =>
      have hfold := alphaEqBranches_foldr_eq_of Proc.size (· + ·) 0
        (hbs (freshName L) (freshName_notMem L)) fun p hp Q hQ ↦ ?_
      · simp only [Proc.size_branch]
        rw [foldr_size_map_permName, foldr_size_map_permName] at hfold; omega
      · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact ih _ (size_permName_lt_branch hq) hQ
    | par hP hQ => simp [ih _ (by simp; omega) hP, ih _ (by simp; omega) hQ]
    | recDef _ _ hP => simp [ih _ (by simp) hP]

private lemma fn_erase_pair_eq_of_alpha [Infinite Name] (L : Finset Name) {a₁ b₁ a₂ b₂ : Name}
    {body₁ body₂ : Proc Name Label RecVar} (ih : ∀ v ∉ L, ∀ w ∉ L, v ≠ w →
      ((body₁.permName (Equiv.swap a₁ v)).permName (Equiv.swap b₁ w)).fn =
        ((body₂.permName (Equiv.swap a₂ v)).permName (Equiv.swap b₂ w)).fn) :
    (body₁.fn.erase a₁).erase b₁ = (body₂.fn.erase a₂).erase b₂ := by
  let avoid := L ∪ {a₁, b₁, a₂, b₂} ∪ body₁.fn ∪ body₂.fn
  let v := freshName avoid; let w := freshName (insert v avoid)
  have hv := freshName_notMem avoid; have hw := freshName_notMem (insert v avoid)
  simp only [avoid, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv hw
  obtain ⟨⟨⟨hvL, hva1, hvb1, hva2, hvb2⟩, hv1⟩, hv2⟩ := hv
  obtain ⟨hvw, ⟨⟨hwL, hwa1, hwb1, hwa2, hwb2⟩, hw1⟩, hw2⟩ := hw
  ext u; rw [mem_erase_erase_iff_mem_fn_swap_swap hv1 hw1 hva1 hvb1 hwa1 hwb1 (Ne.symm hvw),
    mem_erase_erase_iff_mem_fn_swap_swap hv2 hw2 hva2 hvb2 hwa2 hwb2 (Ne.symm hvw),
    ih v hvL w hwL (Ne.symm hvw)]

/-- Alpha-equivalent processes have identical free channel names. -/
theorem AlphaEq.fn_eq [Infinite Name] {P₁ P₂ : Proc Name Label RecVar} (h : AlphaEq P₁ P₂) :
    P₁.fn = P₂.fn := by
  induction P₁ using Proc.size_rec generalizing P₂ with
  | step P₁ ih =>
    cases h with
    | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => rfl
    | input L _ hb => simp only [Proc.fn_input]; congr 1
                      exact fn_erase_pair_eq_of_alpha L fun v hv w hw hvw ↦
                        ih _ (by simp) (hb v hv w hw hvw)
    | branch L hbs =>
      rename_i _ z₁ z₂ bs₁ bs₂
      let fn₁ := bs₁.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
      let fn₂ := bs₂.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
      let v := freshName (L ∪ {z₁, z₂} ∪ fn₁ ∪ fn₂)
      have hv := freshName_notMem (L ∪ {z₁, z₂} ∪ fn₁ ∪ fn₂)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      have hfn := alphaEqBranches_foldr_eq_of Proc.fn (· ∪ ·) ∅
        (hbs v hv.1.1.1) fun p hp Q hQ ↦ ?_
      · simp only [Proc.fn_branch]; congr 1; ext u
        rw [mem_erase_foldr_iff_mem_fn_swap
            (fun p hp hm ↦ hv.1.2 (Proc.mem_foldr_fn_iff.mpr ⟨p, hp, hm⟩)) hv.1.1.2.1,
          mem_erase_foldr_iff_mem_fn_swap
            (fun p hp hm ↦ hv.2 (Proc.mem_foldr_fn_iff.mpr ⟨p, hp, hm⟩)) hv.1.1.2.2, hfn]
      · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact ih _ (size_permName_lt_branch hq) hQ
    | res L _ hb => simp only [Proc.fn_res]
                    exact fn_erase_pair_eq_of_alpha L fun v hv w hw hvw ↦
                      ih _ (by simp) (hb v hv w hw hvw)
    | par hP hQ => simp [ih _ (by simp; omega) hP, ih _ (by simp; omega) hQ]
    | recDef _ _ hP => simp [ih _ (by simp) hP]

/-- Pointwise $\alpha$-equivalent branch lists have identical folded free-name sets. -/
theorem AlphaEqBranches.fn_eq [Infinite Name] {bs₁ bs₂ : List (Label × Proc Name Label RecVar)}
    (h : AlphaEqBranches bs₁ bs₂) :
    bs₁.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅ =
      bs₂.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅ :=
  alphaEqBranches_foldr_eq_of Proc.fn (· ∪ ·) ∅ h fun _ _ _ hP ↦ hP.fn_eq

end AlphaProperties

namespace Proc

section Subst

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

private lemma size_lt_branch_foldr {p : Label × Proc Name Label RecVar}
    {bs : List (Label × Proc Name Label RecVar)} (hp : p ∈ bs) :
    p.2.size < 1 + bs.foldr (fun q acc ↦ q.2.size + acc) 0 := by
  induction bs with
  | nil => cases hp
  | cons _ _ ih =>
    simp only [List.mem_cons, List.foldr_cons] at hp ⊢
    rcases hp with rfl | hm <;> [omega; exact Nat.lt_of_lt_of_le (ih hm) (by omega)]

private lemma map_attach_snd_congr {α β γ : Type*} (bs : List (α × β))
    (g : {x : α × β // x ∈ bs} → α × γ) (f : α × β → α × γ) (h : ∀ p, g p = f p.1) :
    bs.attach.map g = bs.map f := by
  have hg : g = fun p ↦ f p.1 := funext h
  rw [hg]; induction bs with | nil => rfl | cons _ _ => simp [List.attach_cons, Function.comp_def]

private lemma freshName_notMem_of {Name : Type u} [Infinite Name] {s t : Finset Name}
    (h : s ⊆ t) : freshName t ∉ s := fun hm ↦ freshName_notMem t (h hm)

private lemma freshName_ne_of_mem {Name : Type u} [Infinite Name] {x : Name} {t : Finset Name}
    (h : x ∈ t) : freshName t ≠ x := fun heq ↦ freshName_notMem t (heq ▸ h)

variable [DecidableEq Name]

private def applyPairPerm (y z y' z' : Name) (P : Proc Name Label RecVar) :
    Proc Name Label RecVar :=
  if z = y then P.permName (Equiv.swap y y')
  else (P.permName (Equiv.swap y y')).permName (Equiv.swap z z')

@[simp] private lemma size_applyPairPerm (y z y' z' : Name) (P : Proc Name Label RecVar) :
    (applyPairPerm y z y' z' P).size = P.size := by rw [applyPairPerm]; split_ifs <;> simp

private lemma mem_fn_swap_single {y y' u : Name} {P : Proc Name Label RecVar}
    (hy'P : y' ≠ y → y' ∉ P.fn) : u ∈ (P.permName (Equiv.swap y y')).fn ↔
      (u = y' ∧ y ∈ P.fn) ∨ (u ≠ y' ∧ u ∈ P.fn.erase y) := by
  rw [_root_.APCP.Proc.mem_fn_permName, Equiv.swap_inv]
  by_cases hyy' : y' = y <;> by_cases huy' : u = y' <;> by_cases huy : u = y <;>
    simp_all [Equiv.swap_apply_def]

private lemma mem_fn_swap_pair_diff {y z y' z' u : Name} {P : Proc Name Label RecVar}
    (hzy : z ≠ y) (hy'z : y' ≠ z) (hz'y : z' ≠ y) (hz'y' : z' ≠ y')
    (hy'P : y' ≠ y → y' ∉ P.fn) (hz'P : z' ≠ z → z' ∉ P.fn) :
    u ∈ ((P.permName (Equiv.swap y y')).permName (Equiv.swap z z')).fn ↔
      (u = y' ∧ y ∈ P.fn) ∨ (u = z' ∧ z ∈ P.fn) ∨
        (u ≠ y' ∧ u ≠ z' ∧ u ∈ (P.fn.erase y).erase z) := by
  rw [mem_fn_swap_single]
  · simp only [Finset.mem_erase, mem_fn_swap_single hy'P, ne_eq]
    rcases eq_or_ne u y' with rfl | _ <;> [simp [hz'y'.symm, hy'z];
      rcases eq_or_ne u z' with rfl | _ <;> [simp [*, hy'z.symm];
        rcases eq_or_ne u y with rfl | _ <;> [simp [*, hzy.symm, hy'z.symm];
          rcases eq_or_ne u z with rfl | _ <;> simp [*]]]]
  · intro hz'ne; rw [mem_fn_swap_single hy'P]; rintro (⟨heq, _⟩ | ⟨_, hm⟩)
    · exact hz'y' heq
    · exact hz'P hz'ne (Finset.mem_of_mem_erase hm)

private lemma mem_foldr_fn_attach_map {bs : List (Label × Proc Name Label RecVar)}
    (g : {p : Label × Proc Name Label RecVar // p ∈ bs} → Label × Proc Name Label RecVar)
    (u : Name) : u ∈ (bs.attach.map g).foldr
      (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅ ↔
      ∃ p : {p // p ∈ bs}, u ∈ (g p).2.fn := by
  simp only [_root_.APCP.Proc.mem_foldr_fn_iff, List.mem_map]
  exact ⟨fun ⟨_, ⟨p, _, rfl⟩, h⟩ ↦ ⟨p, h⟩, fun ⟨p, h⟩ ↦ ⟨g p, ⟨p, List.mem_attach _ _, rfl⟩, h⟩⟩

private lemma mem_fn_swap_of_notMem_foldr {bs : List (Label × Proc Name Label RecVar)}
    {z z' u : Name} {p : Label × Proc Name Label RecVar} (hp : p ∈ bs)
    (hz' : z' ∉ bs.foldr (fun (q : Label × Proc Name Label RecVar) acc ↦ q.2.fn ∪ acc) ∅) :
    u ∈ (p.2.permName (Equiv.swap z z')).fn ↔
      (u = z' ∧ z ∈ p.2.fn) ∨ (u ≠ z' ∧ u ∈ p.2.fn.erase z) :=
  mem_fn_swap_single fun _ hm ↦ hz' (_root_.APCP.Proc.mem_foldr_fn_iff.mpr ⟨p, hp, hm⟩)

private lemma image_pair_erase_no_capture (S : Finset Name) (y z : Name) (σ : Name → Name)
    (hy : y ∉ ((S.erase y).erase z).image σ) (hz : z ∉ ((S.erase y).erase z).image σ) :
    ((S.image fun u ↦ if u = y then y else if u = z then z else σ u).erase y).erase z =
      ((S.erase y).erase z).image σ := by
  ext w; simp only [Finset.mem_erase, Finset.mem_image]; constructor
  · rintro ⟨hwz, hwy, u, hu, rfl⟩; split_ifs at hwz hwy with huy huz
    · exact (hwy rfl).elim
    · exact (hwz rfl).elim
    · exact ⟨u, ⟨huz, huy, hu⟩, by simp [huy, huz]⟩
  · rintro ⟨u, ⟨huz, huy, hu⟩, rfl⟩
    exact ⟨fun h ↦ hz (Finset.mem_image.mpr ⟨u, by simp [huz, huy, hu], h⟩),
      fun h ↦ hy (Finset.mem_image.mpr ⟨u, by simp [huz, huy, hu], h⟩),
      u, hu, by simp [huy, huz]⟩

private lemma foldr_fn_attach_map_eq_image {bs : List (Label × Proc Name Label RecVar)}
    (F : {p : Label × Proc Name Label RecVar // p ∈ bs} → Proc Name Label RecVar)
    (g : Name → Name) (hF : ∀ p, (F p).fn = p.1.2.fn.image g) :
    (bs.attach.map fun p ↦ (p.1.1, F p)).foldr
        (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅ =
      (bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅).image g := by
  ext w; rw [mem_foldr_fn_attach_map]
  simp only [Finset.mem_image, _root_.APCP.Proc.mem_foldr_fn_iff]
  exact ⟨fun ⟨p, hw⟩ ↦ let ⟨u, hu, h⟩ := Finset.mem_image.mp (hF p ▸ hw); ⟨u, ⟨p.1, p.2, hu⟩, h⟩,
    fun ⟨u, ⟨p, hp, hu⟩, h⟩ ↦ ⟨⟨p, hp⟩,
      by rw [hF ⟨p, hp⟩]; exact Finset.mem_image.mpr ⟨u, hu, h⟩⟩⟩

private lemma eqOn_pair_binder {σ₁ σ₂ : Name → Name} {S Pfn : Finset Name} {y' z' : Name}
    (heq : ∀ u ∈ S, σ₁ u = σ₂ u) (hmem : ∀ u ∈ Pfn, u ≠ y' → u ≠ z' → u ∈ S) :
    ∀ u ∈ Pfn, (if u = y' then y' else if u = z' then z' else σ₁ u) =
      (if u = y' then y' else if u = z' then z' else σ₂ u) := by
  intro u hu; split_ifs with hu1 hu2 <;> [rfl; rfl; exact heq u (hmem u hu hu1 hu2)]

variable [Infinite Name]

private noncomputable def freshenPair (y z : Name) (Pfn avoid : Finset Name) : Name × Name :=
  let y' := if y ∈ avoid then freshName (Pfn ∪ avoid ∪ {y, z}) else y
  (y', if z = y then y' else if z ∈ avoid then freshName (Pfn ∪ avoid ∪ {y, z, y'}) else z)

private lemma freshenPair_eq_of_eq (y : Name) (Pfn avoid : Finset Name) :
    (freshenPair y y Pfn avoid).2 = (freshenPair y y Pfn avoid).1 := by simp [freshenPair]

private lemma freshenPair_fst_notMem {y z : Name} {Pfn avoid : Finset Name} :
    (freshenPair y z Pfn avoid).1 ∉ avoid := by
  rw [freshenPair]; dsimp only; split_ifs <;> first | assumption |
    exact freshName_notMem_of (Finset.subset_union_right.trans Finset.subset_union_left)

private lemma freshenPair_snd_notMem {y z : Name} {Pfn avoid : Finset Name} :
    (freshenPair y z Pfn avoid).2 ∉ avoid := by
  rw [freshenPair]; dsimp only; split_ifs <;> first | assumption |
    exact freshName_notMem_of (Finset.subset_union_right.trans Finset.subset_union_left)

private lemma freshenPair_fst_props {y z : Name} {Pfn avoid : Finset Name} :
    ((freshenPair y z Pfn avoid).1 ≠ y → (freshenPair y z Pfn avoid).1 ∉ Pfn) ∧
    (z ≠ y → (freshenPair y z Pfn avoid).1 ≠ z) := by
  rw [freshenPair]; dsimp only; split_ifs with hy
  · exact ⟨fun _ ↦ freshName_notMem_of (Finset.subset_union_left.trans Finset.subset_union_left),
      fun _ ↦ freshName_ne_of_mem (by simp)⟩
  · exact ⟨fun h ↦ (h rfl).elim, Ne.symm⟩

private lemma freshenPair_snd_props {y z : Name} {Pfn avoid : Finset Name} (hzy : z ≠ y) :
    ((freshenPair y z Pfn avoid).2 ≠ z → (freshenPair y z Pfn avoid).2 ∉ Pfn) ∧
    (freshenPair y z Pfn avoid).2 ≠ y ∧
    (freshenPair y z Pfn avoid).2 ≠ (freshenPair y z Pfn avoid).1 := by
  have h1 := (freshenPair_fst_props (y := y) (z := z) (Pfn := Pfn) (avoid := avoid)).2 hzy
  rw [freshenPair]; simp only [ite_eq_right_iff.mpr fun h ↦ (hzy h).elim]
  by_cases hz : z ∈ avoid
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
    exact ⟨fun _ ↦ freshName_notMem_of (Finset.subset_union_left.trans Finset.subset_union_left),
      freshName_ne_of_mem (by simp), freshName_ne_of_mem (by simp)⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim]; exact ⟨fun h ↦ (h rfl).elim, hzy, h1.symm⟩

private lemma applyPairPerm_mem_fn {y z : Name} {P : Proc Name Label RecVar}
    {avoid : Finset Name} {u : Name} : let pair := freshenPair y z P.fn avoid
    u ∈ (applyPairPerm y z pair.1 pair.2 P).fn ↔ (u = pair.1 ∧ y ∈ P.fn) ∨
      (u = pair.2 ∧ z ∈ P.fn) ∨ (u ≠ pair.1 ∧ u ≠ pair.2 ∧ u ∈ (P.fn.erase y).erase z) := by
  dsimp only; by_cases hzy : z = y
  · rw [hzy, applyPairPerm]; simp only [ite_true, freshenPair_eq_of_eq]
    rw [mem_fn_swap_single freshenPair_fst_props.1, Finset.erase_idem]
    simp only [Finset.mem_erase, ne_eq]; tauto
  · rw [applyPairPerm, ite_eq_right_iff.mpr fun h ↦ (hzy h).elim]
    have hp1 := freshenPair_fst_props (y := y) (z := z) (Pfn := P.fn) (avoid := avoid)
    have hp2 := freshenPair_snd_props (Pfn := P.fn) (avoid := avoid) hzy
    exact mem_fn_swap_pair_diff hzy (hp1.2 hzy) hp2.2.1 hp2.2.2 hp1.1 hp2.1

/-- Simultaneous capture-avoiding channel-name substitution on APCP processes.
In `recDef X zs P`, `zs` are free context endpoints, so `σ` is mapped across `zs`. -/
noncomputable def substSim (σ : Name → Name) (P : Proc Name Label RecVar) :
    Proc Name Label RecVar :=
  match P with
  | .output x y z => .output (σ x) (σ y) (σ z)
  | .input x y z Q =>
    let imgFree := ((Q.fn.erase y).erase z).image σ
    if y ∈ imgFree ∨ z ∈ imgFree then
      let pair := freshenPair y z Q.fn imgFree
      .input (σ x) pair.1 pair.2 (substSim (fun u ↦
        if u = pair.1 then pair.1 else if u = pair.2 then pair.2 else σ u)
        (applyPairPerm y z pair.1 pair.2 Q))
    else .input (σ x) y z (substSim (fun u ↦ if u = y then y else if u = z then z else σ u) Q)
  | .select x z l => .select (σ x) (σ z) l
  | .branch x z bs =>
    let bodyFn := bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
    let imgFree := (bodyFn.erase z).image σ
    if z ∈ imgFree then
      let z' := freshName (insert z (bodyFn ∪ imgFree))
      .branch (σ x) z' (bs.attach.map fun p ↦ (p.1.1,
        substSim (fun u ↦ if u = z' then z' else σ u) (p.1.2.permName (Equiv.swap z z'))))
    else .branch (σ x) z
      (bs.attach.map fun p ↦ (p.1.1, substSim (fun u ↦ if u = z then z else σ u) p.1.2))
  | .res fwdEn x y Q =>
    let imgFree := ((Q.fn.erase x).erase y).image σ
    if x ∈ imgFree ∨ y ∈ imgFree then
      let pair := freshenPair x y Q.fn imgFree
      .res fwdEn pair.1 pair.2 (substSim (fun u ↦
        if u = pair.1 then pair.1 else if u = pair.2 then pair.2 else σ u)
        (applyPairPerm x y pair.1 pair.2 Q))
    else .res fwdEn x y (substSim (fun u ↦ if u = x then x else if u = y then y else σ u) Q)
  | .par P₁ P₂ => .par (substSim σ P₁) (substSim σ P₂)
  | .nil => .nil
  | .fwd x y => .fwd (σ x) (σ y)
  | .recDef X zs Q => .recDef X (zs.map σ) (substSim σ Q)
  | .recCall X args => .recCall X (args.map σ)
termination_by P.size
decreasing_by
  all_goals simp_wf
  all_goals first | exact size_lt_branch_foldr p.2 | omega

@[simp] theorem substSim_output (σ : Name → Name) (x y z : Name) :
    substSim σ (_root_.APCP.Proc.output x y z : Proc Name Label RecVar) =
      .output (σ x) (σ y) (σ z) := by rw [substSim]

@[simp] theorem substSim_select (σ : Name → Name) (x z : Name) (l : Label) :
    substSim σ (_root_.APCP.Proc.select x z l : Proc Name Label RecVar) =
      .select (σ x) (σ z) l := by rw [substSim]

@[simp] theorem substSim_par (σ : Name → Name) (P Q : Proc Name Label RecVar) :
    substSim σ (.par P Q) = .par (substSim σ P) (substSim σ Q) := by rw [substSim]

@[simp] theorem substSim_nil (σ : Name → Name) :
    substSim σ (_root_.APCP.Proc.nil : Proc Name Label RecVar) = .nil := by rw [substSim]

@[simp] theorem substSim_fwd (σ : Name → Name) (x y : Name) :
    substSim σ (_root_.APCP.Proc.fwd x y : Proc Name Label RecVar) =
      .fwd (σ x) (σ y) := by rw [substSim]

@[simp] theorem substSim_recDef (σ : Name → Name) (X : RecVar) (zs : List Name)
    (P : Proc Name Label RecVar) :
    substSim σ (.recDef X zs P) = .recDef X (zs.map σ) (substSim σ P) := by rw [substSim]

@[simp] theorem substSim_recCall (σ : Name → Name) (X : RecVar) (args : List Name) :
    substSim σ (_root_.APCP.Proc.recCall X args : Proc Name Label RecVar) =
      .recCall X (args.map σ) := by rw [substSim]

theorem substSim_input_of_notMem {σ : Name → Name} {x y z : Name} {Q : Proc Name Label RecVar}
    (hy : y ∉ ((Q.fn.erase y).erase z).image σ)
    (hz : z ∉ ((Q.fn.erase y).erase z).image σ) :
    substSim σ (.input x y z Q) = .input (σ x) y z
      (substSim (fun u ↦ if u = y then y else if u = z then z else σ u) Q) := by
  rw [substSim]; simp only [hy, hz, or_self, ↓reduceIte]

theorem substSim_branch_of_notMem {σ : Name → Name} {x z : Name}
    {bs : List (Label × Proc Name Label RecVar)}
    (hz : z ∉ ((bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc)
      ∅).erase z).image σ) : substSim σ (.branch x z bs) = .branch (σ x) z
      (bs.map fun p ↦ (p.1, substSim (fun u ↦ if u = z then z else σ u) p.2)) := by
  rw [substSim]; simp only [hz, ↓reduceIte]; congr 1
  exact map_attach_snd_congr bs _ _ fun _ ↦ rfl

theorem substSim_res_of_notMem {σ : Name → Name} {fwdEn : Bool} {x y : Name}
    {Q : Proc Name Label RecVar} (hx : x ∉ ((Q.fn.erase x).erase y).image σ)
    (hy : y ∉ ((Q.fn.erase x).erase y).image σ) :
    substSim σ (.res fwdEn x y Q) = .res fwdEn x y
      (substSim (fun u ↦ if u = x then x else if u = y then y else σ u) Q) := by
  rw [substSim]; simp only [hx, hy, or_self, ↓reduceIte]

/-- Definitional unfolding of `PaperLib.APCP.Proc.substSim`. -/
theorem substSim_def (σ : Name → Name) (P : Proc Name Label RecVar) :
    substSim σ P = match P with
      | .output x y z => .output (σ x) (σ y) (σ z)
      | .input x y z Q =>
        let imgFree := ((Q.fn.erase y).erase z).image σ
        if y ∈ imgFree ∨ z ∈ imgFree then
          let y' := if y ∈ imgFree then freshName (Q.fn ∪ imgFree ∪ {y, z}) else y
          let z' := if z = y then y'
            else if z ∈ imgFree then freshName (Q.fn ∪ imgFree ∪ {y, z, y'}) else z
          let Q₁ := if z = y then Q.permName (Equiv.swap y y')
            else (Q.permName (Equiv.swap y y')).permName (Equiv.swap z z')
          .input (σ x) y' z'
            (substSim (fun u ↦ if u = y' then y' else if u = z' then z' else σ u) Q₁)
        else .input (σ x) y z
          (substSim (fun u ↦ if u = y then y else if u = z then z else σ u) Q)
      | .select x z l => .select (σ x) (σ z) l
      | .branch x z bs =>
        let bodyFn := bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
        let imgFree := (bodyFn.erase z).image σ
        if z ∈ imgFree then
          let z' := freshName (insert z (bodyFn ∪ imgFree))
          .branch (σ x) z' (bs.map fun p ↦ (p.1,
            substSim (fun u ↦ if u = z' then z' else σ u) (p.2.permName (Equiv.swap z z'))))
        else .branch (σ x) z
          (bs.map fun p ↦ (p.1, substSim (fun u ↦ if u = z then z else σ u) p.2))
      | .res fwdEn x y Q =>
        let imgFree := ((Q.fn.erase x).erase y).image σ
        if x ∈ imgFree ∨ y ∈ imgFree then
          let x' := if x ∈ imgFree then freshName (Q.fn ∪ imgFree ∪ {x, y}) else x
          let y' := if y = x then x'
            else if y ∈ imgFree then freshName (Q.fn ∪ imgFree ∪ {x, y, x'}) else y
          let Q₁ := if y = x then Q.permName (Equiv.swap x x')
            else (Q.permName (Equiv.swap x x')).permName (Equiv.swap y y')
          .res fwdEn x' y'
            (substSim (fun u ↦ if u = x' then x' else if u = y' then y' else σ u) Q₁)
        else .res fwdEn x y
          (substSim (fun u ↦ if u = x then x else if u = y then y else σ u) Q)
      | .par P₁ P₂ => .par (substSim σ P₁) (substSim σ P₂)
      | .nil => .nil
      | .fwd x y => .fwd (σ x) (σ y)
      | .recDef X zs Q => .recDef X (zs.map σ) (substSim σ Q)
      | .recCall X args => .recCall X (args.map σ) := by
  cases P with
  | branch _ _ bs =>
    (conv_lhs => rw [substSim]); dsimp only
    split_ifs <;> · congr 1; exact map_attach_snd_congr bs _ _ fun _ ↦ rfl
  | input _ _ _ _ | res _ _ _ _ =>
    (conv_lhs => rw [substSim]); dsimp only [freshenPair, applyPairPerm]
  | _ => simp

private lemma image_pair_erase_capture (Q : Proc Name Label RecVar) (y z : Name)
    (σ : Name → Name) : let imgFree := ((Q.fn.erase y).erase z).image σ
    let pair := freshenPair y z Q.fn imgFree
    let Q₁ := applyPairPerm y z pair.1 pair.2 Q
    ((Q₁.fn.image fun u ↦ if u = pair.1 then pair.1 else if u = pair.2 then pair.2 else σ u).erase
      pair.1).erase pair.2 = imgFree := by
  intro imgFree pair Q₁; ext w; simp only [Finset.mem_erase, Finset.mem_image]; constructor
  · rintro ⟨hw2, hw1, u, hu, rfl⟩; split_ifs at hw2 hw1 with h1 h2
    · exact (hw1 rfl).elim
    · exact (hw2 rfl).elim
    · rcases applyPairPerm_mem_fn.mp hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, hm⟩
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · exact Finset.mem_image.mpr ⟨u, hm, by simp [h1, h2]⟩
  · intro hw; simp only [imgFree, Finset.mem_image] at hw; rcases hw with ⟨u, hu, rfl⟩
    rcases Finset.mem_erase.mp hu with ⟨huz, hu'⟩; rcases Finset.mem_erase.mp hu' with ⟨huy, huQ⟩
    have hne1 : u ≠ pair.1 := fun h ↦ freshenPair_fst_props.1 (h ▸ huy) (h ▸ huQ)
    have hne2 : u ≠ pair.2 := fun h ↦ if hzy : z = y then
      hne1 (h.trans (by dsimp only [pair]; rw [hzy, freshenPair_eq_of_eq]))
      else (freshenPair_snd_props hzy).1 (h ▸ huz) (h ▸ huQ)
    exact ⟨fun h ↦ freshenPair_snd_notMem (Finset.mem_image.mpr ⟨u, hu, h⟩),
      fun h ↦ freshenPair_fst_notMem (Finset.mem_image.mpr ⟨u, hu, h⟩),
      u, applyPairPerm_mem_fn.mpr (Or.inr (Or.inr ⟨hne1, hne2, hu⟩)), by simp [hne1, hne2]⟩

/-- Simultaneous capture-avoiding substitution maps `σ` over `fn`. -/
theorem fn_substSim (P : Proc Name Label RecVar) (σ : Name → Name) :
    (substSim σ P).fn = P.fn.image σ := by
  induction P using _root_.APCP.Proc.size_rec generalizing σ with
  | step P ih =>
    cases P with
    | output _ _ _ | select _ _ _ | fwd _ _ => simp [Finset.image_insert, Finset.image_singleton]
    | nil => simp
    | par P₁ P₂ =>
      simp only [substSim_par, _root_.APCP.Proc.fn_par, Finset.image_union]
      rw [ih P₁ (by simp; omega), ih P₂ (by simp; omega)]
    | recDef _ _ Q =>
      simp only [substSim_recDef, _root_.APCP.Proc.fn_recDef, Finset.image_union]
      rw [ih Q (by simp)]; ext; simp
    | recCall _ _ => simp only [substSim_recCall, _root_.APCP.Proc.fn_recCall]; ext; simp
    | input _ y z Q =>
      (conv_lhs => rw [substSim]); dsimp only
      split_ifs with hcap <;> simp only [_root_.APCP.Proc.fn_input, Finset.image_insert] <;>
        congr 1
      · rw [ih _ (by simp [size_applyPairPerm])]; exact image_pair_erase_capture Q y z σ
      · push Not at hcap; rw [ih Q (by simp)]
        exact image_pair_erase_no_capture Q.fn y z σ hcap.1 hcap.2
    | res _ x y Q =>
      (conv_lhs => rw [substSim]); dsimp only
      split_ifs with hcap <;> simp only [_root_.APCP.Proc.fn_res]
      · rw [ih _ (by simp [size_applyPairPerm])]; exact image_pair_erase_capture Q x y σ
      · push Not at hcap; rw [ih Q (by simp)]
        exact image_pair_erase_no_capture Q.fn x y σ hcap.1 hcap.2
    | branch x z bs =>
      (conv_lhs => rw [substSim]); dsimp only
      set bodyFn := bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
      split_ifs with hz <;> simp only [_root_.APCP.Proc.fn_branch, Finset.image_insert] <;>
        congr 1
      · set z' := freshName (insert z (bodyFn ∪ (bodyFn.erase z).image σ))
        have hz' := freshName_notMem (insert z (bodyFn ∪ (bodyFn.erase z).image σ))
        simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz'
        ext w; rw [Finset.mem_erase, mem_foldr_fn_attach_map]
        simp only [Finset.mem_image, Finset.mem_erase, _root_.APCP.Proc.mem_foldr_fn_iff]
        constructor
        · rintro ⟨hwz', ⟨p, hp⟩, hu⟩
          rw [ih _ (size_permName_lt_branch hp), Finset.mem_image] at hu
          rcases hu with ⟨u, hu, rfl⟩; split_ifs at hwz' with huz'; · exact (hwz' rfl).elim
          rcases (mem_fn_swap_of_notMem_foldr hp hz'.2.1).mp hu with ⟨rfl, _⟩ | ⟨_, hm⟩
          · exact (huz' rfl).elim
          · exact ⟨u, ⟨(Finset.mem_erase.mp hm).1, p, hp, Finset.mem_of_mem_erase hm⟩,
              by simp [huz']⟩
        · rintro ⟨u, ⟨huz, p, hp, hup⟩, rfl⟩
          have hm : u ∈ bodyFn := _root_.APCP.Proc.mem_foldr_fn_iff.mpr ⟨p, hp, hup⟩
          have huz' : u ≠ z' := fun heq ↦ by subst heq; exact hz'.2.1 hm
          refine ⟨fun heq ↦ hz'.2.2 (Finset.mem_image.mpr ⟨u, by simp [huz, hm], heq⟩),
            ⟨p, hp⟩, ?_⟩
          rw [ih _ (size_permName_lt_branch hp), Finset.mem_image]
          exact ⟨u, (mem_fn_swap_of_notMem_foldr hp hz'.2.1).mpr
            (Or.inr ⟨huz', by simp [huz, hup]⟩), by simp [huz']⟩
      · rw [foldr_fn_attach_map_eq_image _ _ fun p ↦
          ih p.1.2 (_root_.APCP.Proc.size_lt_branch_of_mem p.2) _]
        have hz' : z ∉ ((bodyFn.erase z).erase z).image σ := by simpa [Finset.erase_idem] using hz
        have hfn : (fun u ↦ if u = z then z else if u = z then z else σ u) =
            fun u ↦ if u = z then z else σ u := funext fun u ↦ by by_cases h : u = z <;> simp [h]
        simpa [Finset.erase_idem, hfn] using image_pair_erase_no_capture bodyFn z z σ hz' hz'

private lemma eqOn_applyPairPerm {σ₁ σ₂ : Name → Name} {a b : Name} {Q : Proc Name Label RecVar}
    (heq : ∀ u ∈ (Q.fn.erase a).erase b, σ₁ u = σ₂ u) :
    let pair := freshenPair a b Q.fn (((Q.fn.erase a).erase b).image σ₂)
    ∀ u ∈ (applyPairPerm a b pair.1 pair.2 Q).fn,
      (if u = pair.1 then pair.1 else if u = pair.2 then pair.2 else σ₁ u) =
        (if u = pair.1 then pair.1 else if u = pair.2 then pair.2 else σ₂ u) := by
  refine eqOn_pair_binder heq fun u hu hu1 hu2 ↦ ?_
  rcases applyPairPerm_mem_fn.mp hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, hm⟩ <;>
    first | exact (hu1 rfl).elim | exact (hu2 rfl).elim | exact hm

/-- Simultaneous substitution depends only on the values of `σ` on free names. -/
theorem substSim_eq_of_eqOn {σ₁ σ₂ : Name → Name} (P : Proc Name Label RecVar)
    (h : ∀ u ∈ P.fn, σ₁ u = σ₂ u) : substSim σ₁ P = substSim σ₂ P := by
  induction P using _root_.APCP.Proc.size_rec generalizing σ₁ σ₂ with
  | step P ih =>
    cases P with
    | output x y z => simp [h x (by simp), h y (by simp), h z (by simp)]
    | select x z _ | fwd x z => simp [h x (by simp), h z (by simp)]
    | nil => simp
    | par P₁ P₂ => simp [ih P₁ (by simp; omega) (fun u hu ↦ h u (by simp [hu])),
        ih P₂ (by simp; omega) (fun u hu ↦ h u (by simp [hu]))]
    | recDef X zs Q =>
      simp only [substSim_recDef]; rw [List.map_congr_left fun u hu ↦ h u (by simp [hu]),
        ih Q (by simp) fun u hu ↦ h u (by simp [hu])]
    | recCall X args =>
      simp only [substSim_recCall]; rw [List.map_congr_left fun u hu ↦ h u (by simp [hu])]
    | input x y z Q =>
      have heq : ∀ u ∈ (Q.fn.erase y).erase z, σ₁ u = σ₂ u := fun u hu ↦ h u (by simp [hu])
      (conv_lhs => rw [substSim]); (conv_rhs => rw [substSim]); dsimp only
      rw [Finset.image_congr heq, h x (by simp)]; split_ifs <;> congr 1
      · exact ih _ (by simp [size_applyPairPerm]) (eqOn_applyPairPerm heq)
      · exact ih Q (by simp) (eqOn_pair_binder heq fun _ hu _ _ ↦ by simp_all)
    | res fwdEn x y Q =>
      have heq : ∀ u ∈ (Q.fn.erase x).erase y, σ₁ u = σ₂ u := fun u hu ↦ h u (by simp [hu])
      (conv_lhs => rw [substSim]); (conv_rhs => rw [substSim]); dsimp only
      rw [Finset.image_congr heq]; split_ifs <;> congr 1
      · exact ih _ (by simp [size_applyPairPerm]) (eqOn_applyPairPerm heq)
      · exact ih Q (by simp) (eqOn_pair_binder heq fun _ hu _ _ ↦ by simp_all)
    | branch x z bs =>
      (conv_lhs => rw [substSim]); (conv_rhs => rw [substSim]); dsimp only
      set bodyFn := bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
      have heq : ∀ u ∈ bodyFn.erase z, σ₁ u = σ₂ u := fun u hu ↦ h u (by simp [bodyFn, hu])
      rw [Finset.image_congr heq, h x (by simp)]; split_ifs
      · set z' := freshName (insert z (bodyFn ∪ (bodyFn.erase z).image σ₂))
        have hz' : z' ∉ bodyFn :=
          fun hm ↦ freshName_notMem _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))
        refine congrArg (_root_.APCP.Proc.branch (σ₂ x) z')
          (congrArg bs.attach.map (funext fun p ↦ Prod.ext rfl
            (ih _ (size_permName_lt_branch p.2) fun u hu ↦ ?_)))
        split_ifs with huz'; · rfl
        rcases (mem_fn_swap_of_notMem_foldr p.2 hz').mp hu with ⟨rfl, _⟩ | ⟨_, hm⟩
        · exact (huz' rfl).elim
        · exact heq u (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1,
            _root_.APCP.Proc.mem_foldr_fn_iff.mpr ⟨p.1, p.2, Finset.mem_of_mem_erase hm⟩⟩)
      · refine congrArg (_root_.APCP.Proc.branch (σ₂ x) z)
          (congrArg bs.attach.map (funext fun p ↦ Prod.ext rfl
            (ih p.1.2 (_root_.APCP.Proc.size_lt_branch_of_mem p.2) fun u hu ↦ ?_)))
        split_ifs with huz; · rfl
        exact heq u (Finset.mem_erase.mpr ⟨huz,
          _root_.APCP.Proc.mem_foldr_fn_iff.mpr ⟨p.1, p.2, hu⟩⟩)

/-- Simultaneous substitution with `id` is the identity on processes. -/
@[simp] theorem substSim_id (P : Proc Name Label RecVar) : substSim id P = P := by
  have hid (a b : Name) : (fun u ↦ if u = a then a else if u = b then b else id u) = id :=
    funext fun _ ↦ by split_ifs <;> simp_all
  have hid1 (a : Name) : (fun u ↦ if u = a then a else id u) = id :=
    funext fun _ ↦ by split_ifs <;> simp_all
  induction P using _root_.APCP.Proc.size_rec with
  | step P ih =>
    cases P with
    | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => simp
    | par P₁ P₂ => simp [ih P₁ (by simp; omega), ih P₂ (by simp; omega)]
    | recDef _ _ Q => simp [ih Q (by simp)]
    | input x y z Q => rw [substSim_input_of_notMem (by simp) (by simp), hid, ih Q (by simp)]; rfl
    | res fwdEn x y Q => rw [substSim_res_of_notMem (by simp) (by simp), hid, ih Q (by simp)]
    | branch x z bs =>
      rw [substSim_branch_of_notMem (by simp), hid1 z]; congr 1
      exact (List.map_congr_left fun p hp ↦ show (p.1, substSim id p.2) = id p from
        Prod.ext rfl (ih p.2 (_root_.APCP.Proc.size_lt_branch_of_mem hp))).trans (List.map_id _)

/-- If `σ` fixes all free names of `P`, then `substSim σ P = P`. -/
theorem substSim_of_eqOn_id {σ : Name → Name} (P : Proc Name Label RecVar)
    (h : ∀ u ∈ P.fn, σ u = u) : substSim σ P = P :=
  (substSim_eq_of_eqOn P h).trans (substSim_id P)

end Subst

section SubstList

variable {Name : Type u} [DecidableEq Name]

/-- Simultaneous pointwise substitution function induced by parallel lists `news` and `olds`. -/
def substListFn : List Name → List Name → Name → Name
  | [], _, z => z
  | _, [], z => z
  | n :: ns, o :: os, z => if z = o then n else substListFn ns os z

/-- Definitional unfolding of `PaperLib.APCP.Proc.substListFn`. -/
theorem substListFn_def (news olds : List Name) (z : Name) :
    substListFn news olds z = match news, olds with
      | [], _ => z | _, [] => z
      | n :: ns, o :: os => if z = o then n else substListFn ns os z := by
  cases news <;> cases olds <;> simp [substListFn]

@[simp] theorem substListFn_nil_left (olds : List Name) (z : Name) :
    substListFn [] olds z = z := by rw [substListFn]

@[simp] theorem substListFn_nil_right (news : List Name) (z : Name) :
    substListFn news [] z = z := by cases news <;> simp [substListFn]

@[simp] theorem substListFn_cons (n : Name) (ns : List Name) (o : Name) (os : List Name)
    (z : Name) : substListFn (n :: ns) (o :: os) z =
      if z = o then n else substListFn ns os z := by rw [substListFn]

/-- Singleton list substitution agrees with single-name conditional replacement. -/
theorem substListFn_singleton (new old z : Name) :
    substListFn [new] [old] z = if z = old then new else z := by simp

/-- `substListFn` fixes every channel name absent from `olds`. -/
theorem substListFn_eq_self_of_notMem {news olds : List Name} {z : Name} (hz : z ∉ olds) :
    substListFn news olds z = z := by
  induction news generalizing olds with | nil => simp | cons _ _ ih => cases olds with
    | nil => simp
    | cons _ _ => simp only [List.mem_cons, not_or] at hz; simp [hz.1, ih hz.2]

/-- Every name in `olds` is mapped into `news` when `news.length = olds.length`. -/
theorem substListFn_mem_of_length_eq {news olds : List Name} (hlen : news.length = olds.length)
    {z : Name} (hz : z ∈ olds) : substListFn news olds z ∈ news := by
  induction news generalizing olds with
  | nil => cases olds <;> simp at hlen hz
  | cons n ns ih => cases olds with
    | nil => simp at hlen
    | cons o os =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.mem_cons] at hz; simp only [substListFn_cons]
      by_cases hzo : z = o
      · simp only [hzo, ↓reduceIte, List.mem_cons, true_or]
      · simp only [hzo, ↓reduceIte, List.mem_cons]; exact Or.inr (ih hlen (hz.resolve_left hzo))

end SubstList

section SubstOps

variable {Name : Type u} {Label : Type v} {RecVar : Type w} [DecidableEq Name] [Infinite Name]

/-- Capture-avoiding single channel-name substitution `P{new / old}`. -/
noncomputable def substName (new old : Name) (P : Proc Name Label RecVar) :
    Proc Name Label RecVar := substSim (fun z ↦ if z = old then new else z) P

/-- Definitional characterization of `PaperLib.APCP.Proc.substName`. -/
theorem substName_def (new old : Name) (P : Proc Name Label RecVar) :
    substName new old P = substSim (fun z ↦ if z = old then new else z) P := by rw [substName]

@[simp] theorem substName_output (new old x y z : Name) :
    substName new old (_root_.APCP.Proc.output x y z : Proc Name Label RecVar) =
      .output (if x = old then new else x) (if y = old then new else y)
        (if z = old then new else z) := by simp [substName]

@[simp] theorem substName_select (new old x z : Name) (l : Label) :
    substName new old (_root_.APCP.Proc.select x z l : Proc Name Label RecVar) =
      .select (if x = old then new else x) (if z = old then new else z) l := by
  simp [substName]

@[simp] theorem substName_par (new old : Name) (P Q : Proc Name Label RecVar) :
    substName new old (.par P Q) =
      .par (substName new old P) (substName new old Q) := by simp [substName]

@[simp] theorem substName_nil (new old : Name) :
    substName new old (_root_.APCP.Proc.nil : Proc Name Label RecVar) = .nil := by
  simp [substName]

@[simp] theorem substName_fwd (new old x y : Name) :
    substName new old (_root_.APCP.Proc.fwd x y : Proc Name Label RecVar) =
      .fwd (if x = old then new else x) (if y = old then new else y) := by simp [substName]

@[simp] theorem substName_recDef (new old : Name) (X : RecVar) (zs : List Name)
    (P : Proc Name Label RecVar) :
    substName new old (.recDef X zs P) = .recDef X
      (zs.map fun z ↦ if z = old then new else z) (substName new old P) := by simp [substName]

@[simp] theorem substName_recCall (new old : Name) (X : RecVar) (args : List Name) :
    substName new old (_root_.APCP.Proc.recCall X args : Proc Name Label RecVar) =
      .recCall X (args.map fun z ↦ if z = old then new else z) := by simp [substName]

/-- Free-name effect of single channel-name substitution. -/
theorem fn_substName (new old : Name) (P : Proc Name Label RecVar) :
    (substName new old P).fn = if old ∈ P.fn then insert new (P.fn.erase old) else P.fn := by
  rw [substName, fn_substSim]; ext u; split_ifs with hold
  · simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]; constructor
    · rintro ⟨v, hv, rfl⟩; by_cases hvo : v = old <;> [left; right] <;> simp [hvo, hv]
    · rintro (rfl | ⟨huo, hu⟩) <;> [exact ⟨old, hold, by simp⟩; exact ⟨u, hu, by simp [huo]⟩]
  · simp only [Finset.mem_image]; constructor
    · rintro ⟨v, hv, rfl⟩; have hvo : v ≠ old := fun h ↦ hold (h ▸ hv); simpa [hvo] using hv
    · intro hu; exact ⟨u, hu, by simp [show u ≠ old from fun h ↦ hold (h ▸ hu)]⟩

/-- Substituting a channel name for itself leaves the process unchanged. -/
@[simp] theorem substName_self (x : Name) (P : Proc Name Label RecVar) : substName x x P = P :=
  substSim_of_eqOn_id P fun _ _ ↦ by split_ifs with h <;> [exact h.symm; rfl]

/-- Substituting for a name not free in `P` leaves `P` unchanged. -/
theorem substName_notMem {new old : Name} {P : Proc Name Label RecVar} (hold : old ∉ P.fn) :
    substName new old P = P :=
  substSim_of_eqOn_id P fun _ hu ↦ ite_eq_right_iff.mpr fun heq ↦ (hold (heq ▸ hu)).elim

/-- Simultaneous capture-avoiding parallel list channel-name substitution `P{news / olds}`. -/
noncomputable def substNames (news olds : List Name) (P : Proc Name Label RecVar) :
    Proc Name Label RecVar := substSim (substListFn news olds) P

/-- Definitional characterization of `PaperLib.APCP.Proc.substNames`. -/
theorem substNames_def (news olds : List Name) (P : Proc Name Label RecVar) :
    substNames news olds P = substSim (substListFn news olds) P := by rw [substNames]

@[simp] theorem substNames_nil_left (olds : List Name) (P : Proc Name Label RecVar) :
    substNames [] olds P = P := substSim_of_eqOn_id P fun u _ ↦ substListFn_nil_left olds u

@[simp] theorem substNames_nil_right (news : List Name) (P : Proc Name Label RecVar) :
    substNames news [] P = P := substSim_of_eqOn_id P fun u _ ↦ substListFn_nil_right news u

/-- Singleton list substitution reduces to single-name substitution. -/
theorem substNames_eq_substName (new old : Name) (P : Proc Name Label RecVar) :
    substNames [new] [old] P = substName new old P :=
  substSim_eq_of_eqOn P fun u _ ↦ substListFn_singleton new old u

/-- Free-name effect of parallel list substitution. -/
theorem fn_substNames (news olds : List Name) (P : Proc Name Label RecVar) :
    (substNames news olds P).fn = P.fn.image (substListFn news olds) :=
  fn_substSim P (substListFn news olds)

end SubstOps

section Unfolding

variable {Name : Type u} {Label : Type v} {RecVar : Type w} [DecidableEq Name]

private lemma erase_erase_subset_union {A B C : Finset Name} {x y : Name} (h : A ⊆ B ∪ C) :
    (A.erase x).erase y ⊆ (B.erase x).erase y ∪ C :=
  (Finset.erase_subset_erase y (Finset.erase_subset_erase x h)).trans fun _ hu ↦ by
    simp only [Finset.mem_erase, Finset.mem_union] at hu ⊢; tauto

variable [Infinite Name]

private lemma applyPairPerm_erase_subset {y z : Name} {Q : Proc Name Label RecVar}
    {avoid : Finset Name} (f : Proc Name Label RecVar → Proc Name Label RecVar)
    (hf : ∀ R : Proc Name Label RecVar, R.size = Q.size → (f R).fn ⊆ R.fn ∪ avoid) :
    let pair := freshenPair y z Q.fn avoid
    ((f (applyPairPerm y z pair.1 pair.2 Q)).fn.erase pair.1).erase pair.2 ⊆
      (Q.fn.erase y).erase z ∪ avoid := by
  intro pair u hu; simp only [Finset.mem_erase, Finset.mem_union] at hu ⊢
  rcases Finset.mem_union.mp (hf _ (size_applyPairPerm y z pair.1 pair.2 Q) hu.2.2) with hQ | hA
  · rcases applyPairPerm_mem_fn.mp hQ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, hm⟩ <;>
      first | exact (hu.2.1 rfl).elim | exact (hu.1 rfl).elim |
        (simp only [Finset.mem_erase] at hm; exact Or.inl hm)
  · exact Or.inr hA

variable [DecidableEq RecVar]

/-- Capture-avoiding unfolding of recursive calls `X⟨args⟩` in `P` to
`μX(args). body{args / params}`, renaming bound names that clash with
`body.fn \ params.toFinset`. -/
noncomputable def unfoldRec (P : Proc Name Label RecVar) (X : RecVar) (params : List Name)
    (body : Proc Name Label RecVar) : Proc Name Label RecVar :=
  let extraFree := body.fn \ params.toFinset
  match P with
  | .output x y z => .output x y z
  | .input x y z Q =>
    if y ∈ extraFree ∨ z ∈ extraFree then
      let pair := freshenPair y z Q.fn extraFree
      .input x pair.1 pair.2 (unfoldRec (applyPairPerm y z pair.1 pair.2 Q) X params body)
    else .input x y z (unfoldRec Q X params body)
  | .select x z l => .select x z l
  | .branch x z bs =>
    let bodyFn := bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
    if z ∈ extraFree then
      let z' := freshName (insert z (bodyFn ∪ extraFree))
      .branch x z' (bs.attach.map fun p ↦
        (p.1.1, unfoldRec (p.1.2.permName (Equiv.swap z z')) X params body))
    else .branch x z (bs.attach.map fun p ↦ (p.1.1, unfoldRec p.1.2 X params body))
  | .res fwdEn x y Q =>
    if x ∈ extraFree ∨ y ∈ extraFree then
      let pair := freshenPair x y Q.fn extraFree
      .res fwdEn pair.1 pair.2 (unfoldRec (applyPairPerm x y pair.1 pair.2 Q) X params body)
    else .res fwdEn x y (unfoldRec Q X params body)
  | .par P₁ P₂ => .par (unfoldRec P₁ X params body) (unfoldRec P₂ X params body)
  | .nil => .nil
  | .fwd x y => .fwd x y
  | .recDef Y zs Q =>
    if Y = X then .recDef Y zs Q else .recDef Y zs (unfoldRec Q X params body)
  | .recCall Y args =>
    if Y = X ∧ args.length = params.length then .recDef X args (substNames args params body)
    else .recCall Y args
termination_by P.size
decreasing_by
  all_goals simp_wf
  all_goals first | exact size_lt_branch_foldr p.2 | omega

@[simp] theorem unfoldRec_output (X : RecVar) (params : List Name)
    (body : Proc Name Label RecVar) (x y z : Name) :
    unfoldRec (_root_.APCP.Proc.output x y z : Proc Name Label RecVar) X params body =
      .output x y z := by rw [unfoldRec]

@[simp] theorem unfoldRec_select (X : RecVar) (params : List Name)
    (body : Proc Name Label RecVar) (x z : Name) (l : Label) :
    unfoldRec (_root_.APCP.Proc.select x z l : Proc Name Label RecVar) X params body =
      .select x z l := by rw [unfoldRec]

@[simp] theorem unfoldRec_par (X : RecVar) (params : List Name) (body : Proc Name Label RecVar)
    (P Q : Proc Name Label RecVar) : unfoldRec (.par P Q) X params body =
      .par (unfoldRec P X params body) (unfoldRec Q X params body) := by rw [unfoldRec]

@[simp] theorem unfoldRec_nil (X : RecVar) (params : List Name) (body : Proc Name Label RecVar) :
    unfoldRec (_root_.APCP.Proc.nil : Proc Name Label RecVar) X params body = .nil := by
  rw [unfoldRec]

@[simp] theorem unfoldRec_fwd (X : RecVar) (params : List Name) (body : Proc Name Label RecVar)
    (x y : Name) : unfoldRec (_root_.APCP.Proc.fwd x y : Proc Name Label RecVar) X params body =
      .fwd x y := by rw [unfoldRec]

@[simp] theorem unfoldRec_recDef (X : RecVar) (params : List Name) (body : Proc Name Label RecVar)
    (Y : RecVar) (zs : List Name) (Q : Proc Name Label RecVar) :
    unfoldRec (.recDef Y zs Q) X params body = if Y = X then .recDef Y zs Q
      else .recDef Y zs (unfoldRec Q X params body) := by rw [unfoldRec]

@[simp] theorem unfoldRec_recCall (X : RecVar) (params : List Name)
    (body : Proc Name Label RecVar) (Y : RecVar) (args : List Name) :
    unfoldRec (_root_.APCP.Proc.recCall Y args : Proc Name Label RecVar) X params body =
      if Y = X ∧ args.length = params.length then .recDef X args (substNames args params body)
      else .recCall Y args := by rw [unfoldRec]

theorem unfoldRec_input_of_notMem {X : RecVar} {params : List Name}
    {body : Proc Name Label RecVar} {x y z : Name} {Q : Proc Name Label RecVar}
    (hy : y ∉ body.fn \ params.toFinset) (hz : z ∉ body.fn \ params.toFinset) :
    unfoldRec (.input x y z Q) X params body =
      .input x y z (unfoldRec Q X params body) := by
  rw [unfoldRec]; simp only [hy, hz, or_self, ↓reduceIte]

theorem unfoldRec_branch_of_notMem {X : RecVar} {params : List Name}
    {body : Proc Name Label RecVar} {x z : Name} {bs : List (Label × Proc Name Label RecVar)}
    (hz : z ∉ body.fn \ params.toFinset) : unfoldRec (.branch x z bs) X params body =
      .branch x z (bs.map fun p ↦ (p.1, unfoldRec p.2 X params body)) := by
  rw [unfoldRec]; simp only [hz, ↓reduceIte]; congr 1
  exact map_attach_snd_congr bs _ _ fun _ ↦ rfl

theorem unfoldRec_res_of_notMem {X : RecVar} {params : List Name}
    {body : Proc Name Label RecVar} {fwdEn : Bool} {x y : Name} {Q : Proc Name Label RecVar}
    (hx : x ∉ body.fn \ params.toFinset) (hy : y ∉ body.fn \ params.toFinset) :
    unfoldRec (.res fwdEn x y Q) X params body =
      .res fwdEn x y (unfoldRec Q X params body) := by
  rw [unfoldRec]; simp only [hx, hy, or_self, ↓reduceIte]

/-- Definitional unfolding of `PaperLib.APCP.Proc.unfoldRec`. -/
theorem unfoldRec_def (P : Proc Name Label RecVar) (X : RecVar) (params : List Name)
    (body : Proc Name Label RecVar) :
    unfoldRec P X params body =
      let extraFree := body.fn \ params.toFinset
      match P with
      | .output x y z => .output x y z
      | .input x y z Q =>
        if y ∈ extraFree ∨ z ∈ extraFree then
          let y' := if y ∈ extraFree then freshName (Q.fn ∪ extraFree ∪ {y, z}) else y
          let z' := if z = y then y'
            else if z ∈ extraFree then freshName (Q.fn ∪ extraFree ∪ {y, z, y'}) else z
          let Q₁ := if z = y then Q.permName (Equiv.swap y y')
            else (Q.permName (Equiv.swap y y')).permName (Equiv.swap z z')
          .input x y' z' (unfoldRec Q₁ X params body)
        else .input x y z (unfoldRec Q X params body)
      | .select x z l => .select x z l
      | .branch x z bs =>
        let bodyFn := bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
        if z ∈ extraFree then
          let z' := freshName (insert z (bodyFn ∪ extraFree))
          .branch x z'
            (bs.map fun p ↦ (p.1, unfoldRec (p.2.permName (Equiv.swap z z')) X params body))
        else .branch x z (bs.map fun p ↦ (p.1, unfoldRec p.2 X params body))
      | .res fwdEn x y Q =>
        if x ∈ extraFree ∨ y ∈ extraFree then
          let x' := if x ∈ extraFree then freshName (Q.fn ∪ extraFree ∪ {x, y}) else x
          let y' := if y = x then x'
            else if y ∈ extraFree then freshName (Q.fn ∪ extraFree ∪ {x, y, x'}) else y
          let Q₁ := if y = x then Q.permName (Equiv.swap x x')
            else (Q.permName (Equiv.swap x x')).permName (Equiv.swap y y')
          .res fwdEn x' y' (unfoldRec Q₁ X params body)
        else .res fwdEn x y (unfoldRec Q X params body)
      | .par P₁ P₂ => .par (unfoldRec P₁ X params body) (unfoldRec P₂ X params body)
      | .nil => .nil
      | .fwd x y => .fwd x y
      | .recDef Y zs Q =>
        if Y = X then .recDef Y zs Q else .recDef Y zs (unfoldRec Q X params body)
      | .recCall Y args =>
        if Y = X ∧ args.length = params.length then .recDef X args (substNames args params body)
        else .recCall Y args := by
  cases P with
  | branch _ _ bs =>
    (conv_lhs => rw [unfoldRec]); dsimp only
    split_ifs <;> · congr 1; exact map_attach_snd_congr bs _ _ fun _ ↦ rfl
  | input _ _ _ _ | res _ _ _ _ =>
    (conv_lhs => rw [unfoldRec]); dsimp only [freshenPair, applyPairPerm]
  | _ => simp

/-- Recursion unfolding introduces at most the free names of `body` not bound in `params`. -/
theorem fn_unfoldRec_subset (P : Proc Name Label RecVar) (X : RecVar) (params : List Name)
    (body : Proc Name Label RecVar) :
    (unfoldRec P X params body).fn ⊆ P.fn ∪ (body.fn \ params.toFinset) := by
  induction P using _root_.APCP.Proc.size_rec with
  | step P ih =>
    cases P with
    | output _ _ _ | select _ _ _ | nil | fwd _ _ => simp
    | par P₁ P₂ =>
      simp only [unfoldRec_par, _root_.APCP.Proc.fn_par]; exact Finset.union_subset
        ((ih P₁ (by simp; omega)).trans (Finset.union_subset_union_left Finset.subset_union_left))
        ((ih P₂ (by simp; omega)).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | recDef Y zs Q =>
      simp only [unfoldRec_recDef]; split_ifs; · exact Finset.subset_union_left
      simp only [_root_.APCP.Proc.fn_recDef]; exact Finset.union_subset
        ((ih Q (by simp)).trans (Finset.union_subset_union_left Finset.subset_union_left))
        (Finset.subset_union_right.trans Finset.subset_union_left)
    | recCall Y args =>
      simp only [unfoldRec_recCall]; split_ifs with hcond
      · intro u hu
        simp only [_root_.APCP.Proc.fn_recDef, fn_substNames, _root_.APCP.Proc.fn_recCall,
          Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, List.mem_toFinset] at hu ⊢
        rcases hu with ⟨v, hv, rfl⟩ | harg
        · by_cases hvp : v ∈ params
          · exact Or.inl (substListFn_mem_of_length_eq hcond.2 hvp)
          · right; rw [substListFn_eq_self_of_notMem hvp]; exact ⟨hv, hvp⟩
        · exact Or.inl harg
      · exact Finset.subset_union_left
    | input x y z Q =>
      (conv_lhs => rw [unfoldRec]); dsimp only; split_ifs <;>
        simp only [_root_.APCP.Proc.fn_input] <;>
        refine Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) ?_
      · exact (applyPairPerm_erase_subset _ fun R hR ↦ ih R (by simp [hR])).trans
          (Finset.union_subset_union_left (Finset.subset_insert _ _))
      · exact (erase_erase_subset_union (ih Q (by simp))).trans
          (Finset.union_subset_union_left (Finset.subset_insert _ _))
    | res fwdEn x y Q =>
      (conv_lhs => rw [unfoldRec]); dsimp only; split_ifs <;>
        simp only [_root_.APCP.Proc.fn_res]
      · exact applyPairPerm_erase_subset _ fun R hR ↦ ih R (by simp [hR])
      · exact erase_erase_subset_union (ih Q (by simp))
    | branch x z bs =>
      (conv_lhs => rw [unfoldRec]); dsimp only
      let bodyFn := bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
      split_ifs with hz <;> simp only [_root_.APCP.Proc.fn_branch] <;> intro u hu <;>
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hu ⊢
      · rcases hu with rfl | ⟨huz', hu'⟩; · exact Or.inl (Or.inl rfl)
        have hz' := freshName_notMem (insert z (bodyFn ∪ (body.fn \ params.toFinset)))
        simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz'
        rw [mem_foldr_fn_attach_map] at hu'; rcases hu' with ⟨⟨p, hp⟩, hum⟩
        rcases Finset.mem_union.mp (ih _ (size_permName_lt_branch hp) hum) with hsw | hEx
        · rcases (mem_fn_swap_of_notMem_foldr hp hz'.2.1).mp hsw with ⟨rfl, _⟩ | ⟨_, hm⟩
          · exact (huz' rfl).elim
          · simp only [Finset.mem_erase] at hm
            exact Or.inl (Or.inr ⟨hm.1, _root_.APCP.Proc.mem_foldr_fn_iff.mpr ⟨p, hp, hm.2⟩⟩)
        · exact Or.inr hEx
      · rcases hu with rfl | ⟨huz, hu'⟩; · exact Or.inl (Or.inl rfl)
        rw [mem_foldr_fn_attach_map] at hu'; rcases hu' with ⟨⟨p, hp⟩, hum⟩
        rcases Finset.mem_union.mp
            (ih p.2 (_root_.APCP.Proc.size_lt_branch_of_mem hp) hum) with hB | hEx
        · exact Or.inl (Or.inr ⟨huz, _root_.APCP.Proc.mem_foldr_fn_iff.mpr ⟨p, hp, hB⟩⟩)
        · exact Or.inr hEx

/-- When all free names of `body` outside `params` are already free in `P`,
unfolding recursion preserves `P.fn` up to inclusion. -/
theorem fn_unfoldRec_subset_of_subset {P body : Proc Name Label RecVar} {X : RecVar}
    {params : List Name} (h : body.fn \ params.toFinset ⊆ P.fn) :
    (unfoldRec P X params body).fn ⊆ P.fn :=
  (fn_unfoldRec_subset P X params body).trans (Finset.union_subset Finset.Subset.rfl h)

end Unfolding

end Proc

section SugaredPrefixes

variable {Name : Type u} {Label : Type v} {RecVar : Type w} [DecidableEq Name] [Infinite Name]

/-- Bound output prefix with explicit auxiliary channels `a, z, b`:
`ν(y a) ν(z b) (x⟨a, b⟩ | P{z / x})`. -/
noncomputable def boundOutputWith (x y a z b : Name) (P : Proc Name Label RecVar) :
    Proc Name Label RecVar :=
  _root_.APCP.Proc.stdRes y a (_root_.APCP.Proc.stdRes z b
    (_root_.APCP.Proc.par (.output x a b) (Proc.substName z x P)))

/-- Definitional unfolding of `PaperLib.APCP.boundOutputWith`. -/
theorem boundOutputWith_def (x y a z b : Name) (P : Proc Name Label RecVar) :
    boundOutputWith x y a z b P = _root_.APCP.Proc.stdRes y a (_root_.APCP.Proc.stdRes z b
      (_root_.APCP.Proc.par (.output x a b) (Proc.substName z x P))) := by rw [boundOutputWith]

/-- Derived bound output `x(y).P`, picking canonical fresh auxiliary names `a, z, b`. -/
noncomputable def boundOutput (x y : Name) (P : Proc Name Label RecVar) :
    Proc Name Label RecVar :=
  let base := {x, y} ∪ P.fn; let a := freshName base; let z := freshName (insert a base)
  boundOutputWith x y a z (freshName (insert z (insert a base))) P

/-- Definitional unfolding of `PaperLib.APCP.boundOutput`. -/
theorem boundOutput_def (x y : Name) (P : Proc Name Label RecVar) : boundOutput x y P =
    let base := {x, y} ∪ P.fn; let a := freshName base; let z := freshName (insert a base)
    boundOutputWith x y a z (freshName (insert z (insert a base))) P := by rw [boundOutput]

/-- Bound selection prefix with explicit auxiliary channels `z, b`:
`ν(z b) (x[b] ◁ l | P{z / x})`. -/
noncomputable def boundSelectWith (x z b : Name) (l : Label) (P : Proc Name Label RecVar) :
    Proc Name Label RecVar :=
  _root_.APCP.Proc.stdRes z b (_root_.APCP.Proc.par (.select x b l) (Proc.substName z x P))

/-- Definitional unfolding of `PaperLib.APCP.boundSelectWith`. -/
theorem boundSelectWith_def (x z b : Name) (l : Label) (P : Proc Name Label RecVar) :
    boundSelectWith x z b l P =
      _root_.APCP.Proc.stdRes z b
        (_root_.APCP.Proc.par (.select x b l) (Proc.substName z x P)) := by rw [boundSelectWith]

/-- Derived bound selection `x ◁ l. P`, picking canonical fresh auxiliary names `z, b`. -/
noncomputable def boundSelect (x : Name) (l : Label) (P : Proc Name Label RecVar) :
    Proc Name Label RecVar :=
  let base := insert x P.fn; let z := freshName base
  boundSelectWith x z (freshName (insert z base)) l P

/-- Definitional unfolding of `PaperLib.APCP.boundSelect`. -/
theorem boundSelect_def (x : Name) (l : Label) (P : Proc Name Label RecVar) : boundSelect x l P =
    let base := insert x P.fn; let z := freshName base
    boundSelectWith x z (freshName (insert z base)) l P := by rw [boundSelect]

/-- Sugared input prefix with explicit continuation channel `z`: `x(y, z). P{z / x}`. -/
noncomputable def sugaredInputWith (x y z : Name) (P : Proc Name Label RecVar) :
    Proc Name Label RecVar := _root_.APCP.Proc.input x y z (Proc.substName z x P)

/-- Definitional unfolding of `PaperLib.APCP.sugaredInputWith`. -/
theorem sugaredInputWith_def (x y z : Name) (P : Proc Name Label RecVar) :
    sugaredInputWith x y z P =
      _root_.APCP.Proc.input x y z (Proc.substName z x P) := by rw [sugaredInputWith]

/-- Derived input prefix `x(y). P`, picking a canonical fresh continuation channel `z`. -/
noncomputable def sugaredInput (x y : Name) (P : Proc Name Label RecVar) :
    Proc Name Label RecVar := sugaredInputWith x y (freshName ({x, y} ∪ P.fn)) P

/-- Definitional unfolding of `PaperLib.APCP.sugaredInput`. -/
theorem sugaredInput_def (x y : Name) (P : Proc Name Label RecVar) : sugaredInput x y P =
    sugaredInputWith x y (freshName ({x, y} ∪ P.fn)) P := by rw [sugaredInput]

/-- Sugared branching prefix with explicit continuation channel `z`:
`x[z] ▷ {(ℓ_k, P_k{z / x})}`. -/
noncomputable def sugaredBranchWith (x z : Name) (bs : List (Label × Proc Name Label RecVar)) :
    Proc Name Label RecVar :=
  _root_.APCP.Proc.branch x z (bs.map (Prod.map id (Proc.substName z x)))

/-- Definitional unfolding of `PaperLib.APCP.sugaredBranchWith`. -/
theorem sugaredBranchWith_def (x z : Name) (bs : List (Label × Proc Name Label RecVar)) :
    sugaredBranchWith x z bs =
      _root_.APCP.Proc.branch x z (bs.map (Prod.map id (Proc.substName z x))) := by
  rw [sugaredBranchWith]

/-- Derived branching prefix `x ▷ {(ℓ_k, P_k)}`, picking canonical fresh channel `z`. -/
noncomputable def sugaredBranch (x : Name) (bs : List (Label × Proc Name Label RecVar)) :
    Proc Name Label RecVar :=
  let bodyFn := bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
  sugaredBranchWith x (freshName (insert x bodyFn)) bs

/-- Definitional unfolding of `PaperLib.APCP.sugaredBranch`. -/
theorem sugaredBranch_def (x : Name) (bs : List (Label × Proc Name Label RecVar)) :
    sugaredBranch x bs =
      let bodyFn := bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
      sugaredBranchWith x (freshName (insert x bodyFn)) bs := by rw [sugaredBranch]

private lemma mem_fn_substName_iff {new old u : Name} {P : Proc Name Label RecVar} :
    u ∈ (Proc.substName new old P).fn ↔
      (u = new ∧ old ∈ P.fn) ∨ (u ≠ old ∧ u ∈ P.fn) := by
  rw [Proc.fn_substName]; split_ifs with hold
  · simp only [Finset.mem_insert, Finset.mem_erase, ne_eq]; tauto
  · exact ⟨fun hu ↦ Or.inr ⟨fun h ↦ hold (h ▸ hu), hu⟩,
      fun | Or.inl ⟨_, h⟩ => (hold h).elim | Or.inr ⟨_, hu⟩ => hu⟩

/-- Free channel names of `boundOutput x y P`. -/
theorem fn_boundOutput (x y : Name) (P : Proc Name Label RecVar) :
    (boundOutput x y P).fn = (insert x P.fn).erase y := by
  rw [boundOutput_def, boundOutputWith_def]
  let base := {x, y} ∪ P.fn; let a := freshName base; let z := freshName (insert a base)
  let b := freshName (insert z (insert a base))
  have ha : a ≠ x ∧ a ≠ y ∧ a ∉ P.fn := by simpa [a, base] using freshName_notMem base
  have hz : z ≠ a ∧ z ≠ x ∧ z ≠ y ∧ z ∉ P.fn := by
    simpa [z, base] using freshName_notMem (insert a base)
  have hb : b ≠ z ∧ b ≠ a ∧ b ≠ x ∧ b ≠ y ∧ b ∉ P.fn := by
    simpa [b, base] using freshName_notMem (insert z (insert a base))
  dsimp only [a, z, b, base] at ha hz hb; ext u
  simp only [_root_.APCP.Proc.stdRes_apply, _root_.APCP.Proc.fn_res, _root_.APCP.Proc.fn_par,
    _root_.APCP.Proc.fn_output, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_fn_substName_iff]
  constructor
  · rintro ⟨hua, huy, hub, huz, (rfl | rfl | rfl) | (⟨rfl, _⟩ | ⟨_, huP⟩)⟩ <;>
      first | exact ⟨huy, Or.inl rfl⟩ | exact (hua rfl).elim | exact (hub rfl).elim |
        exact (huz rfl).elim | exact ⟨huy, Or.inr huP⟩
  · rintro ⟨huy, rfl | huP⟩
    · exact ⟨ha.1.symm, huy, hb.2.2.1.symm, hz.2.1.symm, Or.inl (Or.inl rfl)⟩
    · exact ⟨fun h ↦ ha.2.2 (h ▸ huP), huy, fun h ↦ hb.2.2.2.2 (h ▸ huP),
        fun h ↦ hz.2.2.2 (h ▸ huP), by by_cases hux : u = x <;> simp [hux, huP]⟩

/-- Free channel names of `boundOutput x y P` when `x ≠ y`. -/
theorem fn_boundOutput_of_ne {x y : Name} (hxy : x ≠ y) (P : Proc Name Label RecVar) :
    (boundOutput x y P).fn = insert x (P.fn.erase y) := by
  rw [fn_boundOutput]; ext u; simp only [Finset.mem_erase, Finset.mem_insert]
  exact ⟨fun | ⟨h, Or.inl rfl⟩ => Or.inl rfl | ⟨h, Or.inr hu⟩ => Or.inr ⟨h, hu⟩,
    fun | Or.inl rfl => ⟨hxy, Or.inl rfl⟩ | Or.inr ⟨h, hu⟩ => ⟨h, Or.inr hu⟩⟩

/-- Free channel names of `boundSelect x l P`. -/
theorem fn_boundSelect (x : Name) (l : Label) (P : Proc Name Label RecVar) :
    (boundSelect x l P).fn = insert x P.fn := by
  rw [boundSelect_def, boundSelectWith_def]
  let base := insert x P.fn; let z := freshName base; let b := freshName (insert z base)
  have hz : z ≠ x ∧ z ∉ P.fn := by simpa [z, base] using freshName_notMem base
  have hb : b ≠ z ∧ b ≠ x ∧ b ∉ P.fn := by simpa [b, base] using freshName_notMem (insert z base)
  dsimp only [z, b, base] at hz hb; ext u
  simp only [_root_.APCP.Proc.stdRes_apply, _root_.APCP.Proc.fn_res, _root_.APCP.Proc.fn_par,
    _root_.APCP.Proc.fn_select, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_fn_substName_iff]
  constructor
  · rintro ⟨hub, huz, (rfl | rfl) | (⟨rfl, _⟩ | ⟨_, huP⟩)⟩ <;>
      first | exact Or.inl rfl | exact (hub rfl).elim | exact (huz rfl).elim | exact Or.inr huP
  · rintro (rfl | huP); · exact ⟨hb.2.1.symm, hz.1.symm, Or.inl (Or.inl rfl)⟩
    · exact ⟨fun h ↦ hb.2.2 (h ▸ huP), fun h ↦ hz.2 (h ▸ huP),
        by by_cases hux : u = x <;> simp [hux, huP]⟩

/-- Free channel names of `sugaredInput x y P`. -/
theorem fn_sugaredInput (x y : Name) (P : Proc Name Label RecVar) :
    (sugaredInput x y P).fn = insert x (P.fn.erase y) := by
  rw [sugaredInput_def, sugaredInputWith_def]
  have hz : freshName ({x, y} ∪ P.fn) ≠ x ∧ freshName ({x, y} ∪ P.fn) ≠ y ∧
      freshName ({x, y} ∪ P.fn) ∉ P.fn := by simpa using freshName_notMem ({x, y} ∪ P.fn)
  ext u
  simp only [_root_.APCP.Proc.fn_input, Finset.mem_insert, Finset.mem_erase, mem_fn_substName_iff]
  constructor
  · rintro (rfl | ⟨huz, huy, ⟨rfl, _⟩ | ⟨_, huP⟩⟩) <;>
      first | exact Or.inl rfl | exact (huz rfl).elim | exact Or.inr ⟨huy, huP⟩
  · rintro (rfl | ⟨huy, huP⟩); · exact Or.inl rfl
    · by_cases hux : u = x <;>
        [exact Or.inl hux; exact Or.inr ⟨fun h ↦ hz.2.2 (h ▸ huP), huy, Or.inr ⟨hux, huP⟩⟩]

/-- Free channel names of `sugaredBranch x bs`. -/
theorem fn_sugaredBranch (x : Name) (bs : List (Label × Proc Name Label RecVar)) :
    (sugaredBranch x bs).fn =
      insert x (bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅) := by
  rw [sugaredBranch_def, sugaredBranchWith_def]
  let bodyFn := bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
  let z := freshName (insert x bodyFn)
  have hz : z ≠ x ∧ z ∉ bodyFn := by simpa [z, bodyFn] using freshName_notMem (insert x bodyFn)
  dsimp only [z, bodyFn] at hz; ext u
  simp only [_root_.APCP.Proc.fn_branch, Finset.mem_insert, Finset.mem_erase,
    _root_.APCP.Proc.mem_foldr_fn_iff, List.mem_map]
  constructor
  · rintro (rfl | ⟨huz, _, ⟨p, hp, rfl⟩, hu⟩); · exact Or.inl rfl
    · rw [Prod.map_snd, mem_fn_substName_iff] at hu
      rcases hu with ⟨rfl, _⟩ | ⟨_, hup⟩ <;> [exact (huz rfl).elim; exact Or.inr ⟨p, hp, hup⟩]
  · rintro (rfl | ⟨p, hp, huP⟩); · exact Or.inl rfl
    · by_cases hux : u = x; · exact Or.inl hux
      · exact Or.inr ⟨fun h ↦ hz.2 (_root_.APCP.Proc.mem_foldr_fn_iff.mpr ⟨p, hp, h ▸ huP⟩),
          _, ⟨p, hp, rfl⟩, mem_fn_substName_iff.mpr (Or.inr ⟨hux, huP⟩)⟩

end SugaredPrefixes

section NonVacuity

example : ∃ P Q R : Proc ℕ Unit ℕ, P ≠ Q ∧ AlphaEq P Q ∧ ¬ AlphaEq P R := by
  refine ⟨.input 0 1 2 (.fwd 1 2), .input 0 3 4 (.fwd 3 4), .nil,
    (fun h ↦ by cases h), ?_, (fun h ↦ by cases h)⟩
  refine .input ({0, 1, 2, 3, 4} : Finset ℕ) (by decide) fun v hv w hw hvw ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv hw
  simp only [_root_.APCP.Proc.permName_fwd, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (by omega : (2 : ℕ) ≠ 1) (Ne.symm hv.2.2.1),
    Equiv.swap_apply_of_ne_of_ne hv.2.2.1 hvw,
    Equiv.swap_apply_of_ne_of_ne (by omega : (4 : ℕ) ≠ 3) (Ne.symm hv.2.2.2.2),
    Equiv.swap_apply_of_ne_of_ne hv.2.2.2.2 hvw]
  exact .fwd v w

/-- Refutation witness: distinct-binder and collided-binder terms are not $\alpha$-equivalent. -/
theorem exists_not_alphaEq_distinct_vs_collided :
    ¬ AlphaEq (.res false 0 1 .nil : Proc ℕ Unit ℕ) (.res false 0 0 .nil) ∧
      ¬ AlphaEq (.input 0 1 2 .nil : Proc ℕ Unit ℕ) (.input 0 1 1 .nil) :=
  ⟨fun h ↦ by cases h with | res _ heq _ => simp at heq,
    fun h ↦ by cases h with | input _ heq _ => simp at heq⟩

end NonVacuity

end PaperLib.APCP
