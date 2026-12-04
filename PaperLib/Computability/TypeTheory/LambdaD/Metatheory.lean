/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.LambdaD.FullTyping

import Mathlib.Data.Nat.Notation

/-!
# Metatheory of Full $\lambda D$: Weakening, Transport, Arrow Rules, and Consistency

This module develops the structural metatheory of full $\lambda D$ (`FullDerivable`,
`IsLegalCtx`, `IsLegalEnv`): general permutation-compatible context transport, context weakening,
context $\alpha$-congruence, bijective variable-permutation equivariance, environment subset and
append weakening, invariance under parameter-renaming $\alpha$-equivalence of environments
(`EnvAlphaEquiv`), derived non-dependent arrow rules, nontrivial parameterized environment
inhabitants, and syntactic consistency ($* : *$ non-derivability). All results are proved
unconditionally under standard Lean axioms.

## Main results

- `PaperLib.LambdaD.FullDerivable.transport_ctx`,
  `PaperLib.LambdaD.FullDerivable.weaken_ctx_subset`,
  `PaperLib.LambdaD.FullDerivable.weaken_ctx`, `PaperLib.LambdaD.IsLegalCtx.alpha_ctx`,
  `PaperLib.LambdaD.FullDerivable.alpha_ctx`: general context transport, context weakening, and
  pointwise $\alpha$-equivalence of context types.
- `PaperLib.LambdaD.IsLegalCtx.perm`, `PaperLib.LambdaD.FullDerivable.perm`: bijective
  variable-permutation equivariance of context legality and full $\lambda D$ derivability.
- `PaperLib.LambdaD.FullDerivable.weaken_env_subset`,
  `PaperLib.LambdaD.IsLegalCtx.weaken_env_subset`, `PaperLib.LambdaD.FullDerivable.weaken_env`,
  `PaperLib.LambdaD.IsLegalCtx.weaken_env`, `PaperLib.LambdaD.FullDerivable.weaken_env_append`,
  `PaperLib.LambdaD.IsLegalCtx.weaken_env_append`: environment subset, single-entry, and iterated
  weakening.
- `PaperLib.LambdaD.FullDerivable.of_envAlphaEquiv`,
  `PaperLib.LambdaD.IsLegalCtx.of_envAlphaEquiv`, `PaperLib.LambdaD.IsLegalEnv.of_envAlphaEquiv`:
  invariance under parameter-renaming $\alpha$-equivalence of environments.
- `PaperLib.LambdaD.FullDerivable.arrow_intro`,
  `PaperLib.LambdaD.FullDerivable.lam_arrow_intro`, `PaperLib.LambdaD.FullDerivable.arrow_elim`,
  `PaperLib.LambdaD.FullDerivable.polyId`, `PaperLib.LambdaD.exists_fullDerivable_nontrivial`,
  `PaperLib.LambdaD.not_fullDerivable_star_star`,
  `PaperLib.LambdaD.not_fullDerivable_var_of_not_mem`: derived non-dependent arrow rules,
  polymorphic identity, nontrivial environment witness, and syntactic consistency.

## References

* Rob Nederpelt and Herman Geuvers, *Type Theory and Formal Proof: An Introduction*,
  Cambridge University Press, 2014, doi:10.1017/cbo9781139567725, ISBN 978-1-107-03650-5,
  Zbl 1317.03001.
* Morten Heine Sørensen and Paweł Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
  Elsevier, 2006, ISBN 978-0-444-52077-7, Zbl 1183.03004.
-/

public section

namespace PaperLib.LambdaD

section WeakeningAndTransport

private lemma exists_fresh_var_ft (L : List ℕ) : ∃ z : ℕ, z ∉ L := by
  have hle : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ≤ xs.foldr max 0 := by
    intro xs
    induction xs with
    | nil => intro _ hx; cases hx
    | cons y ys ih =>
      intro x hx
      simp only [List.mem_cons] at hx
      simp only [List.foldr_cons]
      rcases hx with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih x hmem) (Nat.le_max_right _ _)
  exact ⟨L.foldr max 0 + 1, fun hmem ↦ by have := hle L _ hmem; omega⟩

private lemma isSort_perm_eq {s : Expr} (hs : IsSort s) (π : Equiv.Perm ℕ) : s.perm π = s := by
  rcases hs with rfl | rfl <;> simp

private lemma nodup_take_map_var {params : List Decl}
    (hnd : (params.map Decl.var).Nodup) (i : ℕ) :
    ((params.take i).map Decl.var).Nodup := by
  rw [List.map_take]
  exact hnd.sublist (List.take_sublist i (params.map Decl.var))

private lemma alphaEq_substEnv_take_perm {params : List Decl} {args : List Expr}
    (hnd : (params.map Decl.var).Nodup)
    (hpp : ParamsPrefixClosed params)
    (hlen : params.length = args.length)
    (π : Equiv.Perm ℕ) (i : Fin params.length) :
    AlphaEq
      ((substEnv (((params.take i).map Decl.var).zip (args.take i)) (params[i].ty)).perm π)
      (substEnv (((params.take i).map Decl.var).zip ((args.map (Expr.perm π)).take i))
        (params[i].ty)) := by
  have h1 := alphaEq_perm_substEnv π (((params.take i).map Decl.var).zip (args.take i))
    (params[i].ty)
  rw [permMap_zip] at h1
  have h2 := alphaEq_substEnv_perm_of_subset
    (xs := (params.take i).map Decl.var) (args := (args.take i).map (Expr.perm π))
    π (nodup_take_map_var hnd i) (by simp [hlen]) (hpp i i.isLt)
  rw [← List.map_take (f := Expr.perm π)]
  exact AlphaEq.trans h1 h2

private lemma alphaEq_substEnv_full_perm {params : List Decl} {args : List Expr} {ty : Expr}
    (hnd : (params.map Decl.var).Nodup)
    (hty : ∀ z ∈ ty.freeVars, z ∈ params.map Decl.var)
    (hlen : params.length = args.length)
    (π : Equiv.Perm ℕ) :
    AlphaEq
      ((substEnv ((params.map Decl.var).zip args) ty).perm π)
      (substEnv ((params.map Decl.var).zip (args.map (Expr.perm π))) ty) := by
  have h1 := alphaEq_perm_substEnv π ((params.map Decl.var).zip args) ty
  rw [permMap_zip] at h1
  have h2 := alphaEq_substEnv_perm_of_subset
    (xs := params.map Decl.var) (args := args.map (Expr.perm π))
    π hnd (by simp [hlen]) hty
  exact AlphaEq.trans h1 h2

private lemma transport_ctx_ext_map {Δ : List Def} {Γ Γ' : List Decl} {x z : ℕ}
    {A s₁ : Expr} {π : Equiv.Perm ℕ}
    (hA : FullDerivable Δ Γ A s₁) (hA' : FullDerivable Δ Γ' (A.perm π) s₁)
    (hctx' : IsLegalCtx Δ Γ') (hx_fresh : x ∉ Γ.map Decl.var) (hz_Γ' : z ∉ Γ'.map Decl.var)
    (hmap : ∀ d ∈ Γ, ∃ d' ∈ Γ', d'.var = π d.var ∧ AlphaEq (d.ty.perm π) d'.ty) :
    ∀ d ∈ (⟨x, A⟩ :: Γ), ∃ d' ∈ (⟨z, A.perm π⟩ :: Γ'),
      d'.var = (Equiv.swap (π x) z * π) d.var ∧
      AlphaEq (d.ty.perm (Equiv.swap (π x) z * π)) d'.ty := by
  have hA_fv : ∀ u ∈ A.freeVars, u ∈ Γ.map Decl.var := (FullDerivable.freeVars_subset hA).1
  have hΓ_fv : ∀ d ∈ Γ, ∀ u ∈ d.ty.freeVars, u ∈ Γ.map Decl.var :=
    (FullDerivable.isLegalCtx hA).freeVars_subset
  have hA'_fv : ∀ u ∈ (A.perm π).freeVars, u ∈ Γ'.map Decl.var :=
    (FullDerivable.freeVars_subset hA').1
  have hΓ'_fv : ∀ d' ∈ Γ', ∀ u ∈ d'.ty.freeVars, u ∈ Γ'.map Decl.var := hctx'.freeVars_subset
  intro d hd
  simp only [List.mem_cons] at hd
  rcases hd with rfl | hdΓ
  · refine ⟨⟨z, A.perm π⟩, List.mem_cons_self, by simp, ?_⟩
    rw [Expr.perm_mul]
    refine alphaEq_perm_of_idOn_freeVars fun u hu ↦ ?_
    have hu_Γ' : u ∈ Γ'.map Decl.var := hA'_fv u hu
    have hu_z : u ≠ z := fun heq ↦ hz_Γ' (heq ▸ hu_Γ')
    have hu_fvA : π⁻¹ u ∈ A.freeVars := Expr.freeVar_perm_iff.mp (by simpa using hu)
    have hu_πx : u ≠ π x := fun heq ↦ hx_fresh (by simpa [heq] using hA_fv (π⁻¹ u) hu_fvA)
    exact Equiv.swap_apply_of_ne_of_ne hu_πx hu_z
  · obtain ⟨d', hd', hd'_var, hd'_ty⟩ := hmap d hdΓ
    refine ⟨d', List.mem_cons_of_mem _ hd', ?_, ?_⟩
    · have hd_x : d.var ≠ x := fun heq ↦ hx_fresh (List.mem_map.mpr ⟨d, hdΓ, heq⟩)
      have hd'_z : d'.var ≠ z := fun heq ↦ hz_Γ' (List.mem_map.mpr ⟨d', hd', heq⟩)
      have hπd_πx : π d.var ≠ π x := π.injective.ne hd_x
      have hπd_z : π d.var ≠ z := hd'_var ▸ hd'_z
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hπd_πx hπd_z, hd'_var]
    · rw [Expr.perm_mul]
      refine AlphaEq.trans (alphaEq_perm_of_idOn_freeVars fun u hu ↦ ?_) hd'_ty
      have hu_d' : u ∈ d'.ty.freeVars := (hd'_ty.freeVar_iff u).mp hu
      have hu_Γ' : u ∈ Γ'.map Decl.var := hΓ'_fv d' hd' u hu_d'
      have hu_z : u ≠ z := fun heq ↦ hz_Γ' (heq ▸ hu_Γ')
      have hu_fv : π⁻¹ u ∈ d.ty.freeVars := Expr.freeVar_perm_iff.mp (by simpa using hu)
      have hu_πx : u ≠ π x := fun heq ↦ hx_fresh (by simpa [heq] using hΓ_fv d hdΓ (π⁻¹ u) hu_fv)
      exact Equiv.swap_apply_of_ne_of_ne hu_πx hu_z

private lemma transport_ctx_aux :
    ∀ {k : JudgKind}, FullDeriv k →
      (match k with
      | .term Δ Γ M A =>
        ∀ (π : Equiv.Perm ℕ) (Γ' : List Decl),
          IsLegalCtx Δ Γ' →
          (∀ d ∈ Γ, ∃ d' ∈ Γ', d'.var = π d.var ∧ AlphaEq (d.ty.perm π) d'.ty) →
          FullDeriv (.term Δ Γ' (M.perm π) (A.perm π))
      | .ctx _ _ => True
      | .env _ => True) := by
  intro k h
  induction h with
  | sort _ _ =>
    intro π Γ' hctx' _
    simpa [Expr.perm_star, Expr.perm_box] using FullDeriv.sort hctx'
  | @var Δ Γ x A _ hmem _ =>
    intro π Γ' hctx' hmap
    obtain ⟨d', hd', hd'_var, hd'_ty⟩ := hmap ⟨x, A⟩ hmem
    rcases d' with ⟨y, A'⟩
    simp only at hd'_var hd'_ty
    subst hd'_var
    simpa [Expr.perm_var] using
      FullDeriv.alpha (FullDeriv.var hctx' hd') (AlphaEq.refl _) hd'_ty.symm
  | @form Δ Γ x A B s₁ s₂ hs₁ hs₂ hA hB ihA ihB =>
    intro π Γ' hctx' hmap
    have hA' : FullDerivable Δ Γ' (A.perm π) s₁ := by
      simpa [isSort_perm_eq hs₁ π] using ihA π Γ' hctx' hmap
    obtain ⟨z, hz⟩ := exists_fresh_var_ft
      (π x :: (Γ'.map Decl.var ++ (B.perm π).freeVars))
    have hz_Γ' : z ∉ Γ'.map Decl.var := fun hm ↦ hz (by simp [hm])
    have hz_Bπ : ¬ (B.perm π).FreeVar z := fun hm ↦
      hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
    have hctx_ext : IsLegalCtx Δ (⟨z, A.perm π⟩ :: Γ') :=
      IsLegalCtx.cons hs₁ hA' hz_Γ'
    have hx_fresh : x ∉ Γ.map Decl.var := (FullDerivable.isLegalCtx hB).cons_inv.2.2
    have hmap_ext := transport_ctx_ext_map hA hA' hctx' hx_fresh hz_Γ' hmap
    have hB' : FullDeriv (.term Δ (⟨z, A.perm π⟩ :: Γ')
        (swapVar (π x) z (B.perm π)) s₂) := by
      simpa [swapVar_def, Expr.perm_mul, isSort_perm_eq hs₂ (Equiv.swap (π x) z * π)] using
        ihB (Equiv.swap (π x) z * π) (⟨z, A.perm π⟩ :: Γ') hctx_ext hmap_ext
    have hform := FullDeriv.form hs₁ hs₂ hA' hB'
    have hα : AlphaEq (.pi z (A.perm π) (swapVar (π x) z (B.perm π)))
        (.pi (π x) (A.perm π) (B.perm π)) :=
      (AlphaEq.pi_swap (π x) z (A.perm π) (B.perm π) (Or.inr hz_Bπ)).symm
    simpa [Expr.perm_pi, isSort_perm_eq hs₂ π] using
      FullDeriv.alpha hform hα (AlphaEq.refl _)
  | @abst Δ Γ x A M B s₁ s₂ hs₁ hs₂ hA hB _ ihA ihB ihM =>
    intro π Γ' hctx' hmap
    have hA' : FullDerivable Δ Γ' (A.perm π) s₁ := by
      simpa [isSort_perm_eq hs₁ π] using ihA π Γ' hctx' hmap
    obtain ⟨z, hz⟩ := exists_fresh_var_ft
      (π x :: (Γ'.map Decl.var ++ (B.perm π).freeVars ++ (M.perm π).freeVars))
    have hz_Γ' : z ∉ Γ'.map Decl.var := fun hm ↦ hz (by simp [hm])
    have hz_Bπ : ¬ (B.perm π).FreeVar z := fun hm ↦
      hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
    have hz_Mπ : ¬ (M.perm π).FreeVar z := fun hm ↦
      hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
    have hctx_ext : IsLegalCtx Δ (⟨z, A.perm π⟩ :: Γ') :=
      IsLegalCtx.cons hs₁ hA' hz_Γ'
    have hx_fresh : x ∉ Γ.map Decl.var := (FullDerivable.isLegalCtx hB).cons_inv.2.2
    have hmap_ext := transport_ctx_ext_map hA hA' hctx' hx_fresh hz_Γ' hmap
    have hB' : FullDeriv (.term Δ (⟨z, A.perm π⟩ :: Γ')
        (swapVar (π x) z (B.perm π)) s₂) := by
      simpa [swapVar_def, Expr.perm_mul, isSort_perm_eq hs₂ (Equiv.swap (π x) z * π)] using
        ihB (Equiv.swap (π x) z * π) (⟨z, A.perm π⟩ :: Γ') hctx_ext hmap_ext
    have hM' : FullDeriv (.term Δ (⟨z, A.perm π⟩ :: Γ')
        (swapVar (π x) z (M.perm π)) (swapVar (π x) z (B.perm π))) := by
      simpa [swapVar_def, Expr.perm_mul] using
        ihM (Equiv.swap (π x) z * π) (⟨z, A.perm π⟩ :: Γ') hctx_ext hmap_ext
    have habst := FullDeriv.abst hs₁ hs₂ hA' hB' hM'
    have hαM : AlphaEq (.lam z (A.perm π) (swapVar (π x) z (M.perm π)))
        (.lam (π x) (A.perm π) (M.perm π)) :=
      (AlphaEq.lam_swap (π x) z (A.perm π) (M.perm π) (Or.inr hz_Mπ)).symm
    have hαB : AlphaEq (.pi z (A.perm π) (swapVar (π x) z (B.perm π)))
        (.pi (π x) (A.perm π) (B.perm π)) :=
      (AlphaEq.pi_swap (π x) z (A.perm π) (B.perm π) (Or.inr hz_Bπ)).symm
    simpa [Expr.perm_lam, Expr.perm_pi] using FullDeriv.alpha habst hαM hαB
  | @appl Δ Γ x M N A B _ _ ihM ihN =>
    intro π Γ' hctx' hmap
    have hM' : FullDeriv (.term Δ Γ' (M.perm π) (.pi (π x) (A.perm π) (B.perm π))) := by
      simpa [Expr.perm_pi] using ihM π Γ' hctx' hmap
    have hN' := ihN π Γ' hctx' hmap
    simpa [Expr.perm_app] using
      FullDeriv.alpha (FullDeriv.appl hM' hN') (AlphaEq.refl _)
        (alphaEq_perm_subst π x N B).symm
  | @conv Δ Γ M A B s hs hM _ hconv ihM ihB =>
    intro π Γ' hctx' hmap
    have hcl : EnvIsClosedParams Δ :=
      (FullDerivable.isLegalCtx hM).isLegalEnv.isClosedParams
    have hB' : FullDeriv (.term Δ Γ' (B.perm π) s) := by
      simpa [isSort_perm_eq hs π] using ihB π Γ' hctx' hmap
    exact FullDeriv.conv hs (ihM π Γ' hctx' hmap) hB' (BetaDeltaConv.perm hcl π hconv)
  | @defInst Δ Γ d args _ hmem hlen _ _ ihargs =>
    intro π Γ' hctx' hmap
    have henv : IsLegalEnv Δ := hctx'.isLegalEnv
    have hd_cl := henv.isClosedParams (.descriptive d) hmem
    simp only [Def.isClosedParams_descriptive, DescriptiveDef.isClosedParams_iff] at hd_cl
    have hd_pp : ParamsPrefixClosed d.params := by
      simpa using henv.paramsPrefixClosed (.descriptive d) hmem
    have hinst := FullDeriv.defInst hctx' hmem (args := args.map (Expr.perm π))
      (by simp [hlen]) fun i ↦ by
      have ha_i := ihargs i π Γ' hctx' hmap
      have hα := alphaEq_substEnv_take_perm hd_cl.1 hd_pp hlen π i
      simpa [List.getElem_map] using FullDeriv.alpha ha_i (AlphaEq.refl _) hα
    have hα_ty := alphaEq_substEnv_full_perm hd_cl.1 hd_cl.2.2 hlen π
    simpa [Expr.perm_constApp] using FullDeriv.alpha hinst (AlphaEq.refl _) hα_ty.symm
  | @primInst Δ Γ p args _ hmem hlen _ _ ihargs =>
    intro π Γ' hctx' hmap
    have henv : IsLegalEnv Δ := hctx'.isLegalEnv
    have hp_cl := henv.isClosedParams (.primitive p) hmem
    simp only [Def.isClosedParams_primitive, PrimitiveDef.isClosedParams_iff] at hp_cl
    have hp_pp : ParamsPrefixClosed p.params := by
      simpa using henv.paramsPrefixClosed (.primitive p) hmem
    have hinst := FullDeriv.primInst hctx' hmem (args := args.map (Expr.perm π))
      (by simp [hlen]) fun i ↦ by
      have ha_i := ihargs i π Γ' hctx' hmap
      have hα := alphaEq_substEnv_take_perm hp_cl.1 hp_pp hlen π i
      simpa [List.getElem_map] using FullDeriv.alpha ha_i (AlphaEq.refl _) hα
    have hα_ty := alphaEq_substEnv_full_perm hp_cl.1 hp_cl.2 hlen π
    simpa [Expr.perm_constApp] using FullDeriv.alpha hinst (AlphaEq.refl _) hα_ty.symm
  | alpha _ hM hA ih =>
    intro π Γ' hctx' hmap
    exact FullDeriv.alpha (ih π Γ' hctx' hmap) (AlphaEq.perm π hM) (AlphaEq.perm π hA)
  | ctxNil _ => trivial
  | ctxCons _ _ _ => trivial
  | envNil => trivial
  | envDesc _ _ _ _ => trivial
  | envPrim _ _ _ _ _ => trivial

/-- General context transport for full $\lambda D$ derivations: any permutation-compatible mapping
from `Γ` into another legal context `Γ'` preserves derivability. -/
theorem FullDerivable.transport_ctx {Δ : List Def} {Γ Γ' : List Decl} {M A : Expr}
    (π : Equiv.Perm ℕ) (h : FullDerivable Δ Γ M A) (hctx' : IsLegalCtx Δ Γ')
    (hmap : ∀ d ∈ Γ, ∃ d' ∈ Γ', d'.var = π d.var ∧ AlphaEq (d.ty.perm π) d'.ty) :
    FullDerivable Δ Γ' (M.perm π) (A.perm π) :=
  transport_ctx_aux h π Γ' hctx' hmap

/-- Context weakening to any legal super-context `Γ'` containing every declaration of `Γ`. -/
theorem FullDerivable.weaken_ctx_subset {Δ : List Def} {Γ Γ' : List Decl} {M A : Expr}
    (h : FullDerivable Δ Γ M A) (hctx' : IsLegalCtx Δ Γ') (hsub : ∀ d ∈ Γ, d ∈ Γ') :
    FullDerivable Δ Γ' M A := by
  simpa using h.transport_ctx 1 hctx' fun d hd ↦
    ⟨d, hsub d hd, rfl, by simp [AlphaEq.refl]⟩

/-- Single-declaration context weakening: prepending a fresh well-sorted declaration `x : A`
preserves derivability. -/
theorem FullDerivable.weaken_ctx {Δ : List Def} {Γ : List Decl} {x : ℕ} {A M N s : Expr}
    (hs : IsSort s) (hM : FullDerivable Δ Γ M N) (hA : FullDerivable Δ Γ A s)
    (hfresh : x ∉ Γ.map Decl.var) :
    FullDerivable Δ (⟨x, A⟩ :: Γ) M N :=
  hM.weaken_ctx_subset (.cons hs hA hfresh) fun _ hd ↦ List.mem_cons_of_mem _ hd

/-- Pointwise $\alpha$-equivalence on context declaration types preserves context legality. -/
theorem IsLegalCtx.alpha_ctx {Δ : List Def} {Γ₁ Γ₂ : List Decl}
    (h : IsLegalCtx Δ Γ₁) (hlen : Γ₁.length = Γ₂.length)
    (heqv : ∀ (i : ℕ) (h₁ : i < Γ₁.length) (h₂ : i < Γ₂.length),
      (Γ₁[i]'h₁).var = (Γ₂[i]'h₂).var ∧ AlphaEq (Γ₁[i]'h₁).ty (Γ₂[i]'h₂).ty) :
    IsLegalCtx Δ Γ₂ := by
  induction Γ₁ generalizing Γ₂ with
  | nil =>
    cases Γ₂ with
    | nil => exact h
    | cons => simp at hlen
  | cons d₁ ds₁ ih =>
    cases Γ₂ with
    | nil => simp at hlen
    | cons d₂ ds₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases d₁ with ⟨x₁, A₁⟩
      rcases d₂ with ⟨x₂, A₂⟩
      have h0 := heqv 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      rcases h0 with ⟨rfl, hα⟩
      rcases h.cons_inv with ⟨hds₁, ⟨s, hs, hA₁⟩, hfresh₁⟩
      have hds₂ : IsLegalCtx Δ ds₂ :=
        ih hds₁ hlen fun i hi₁ _ ↦
          heqv (i + 1) (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega)
      have hmap_sub : ∀ d ∈ ds₁, ∃ d' ∈ ds₂, d'.var = (1 : Equiv.Perm ℕ) d.var ∧
          AlphaEq (d.ty.perm 1) d'.ty := by
        intro d hd
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
        have hi₂ : i < ds₂.length := hlen ▸ hi
        have hi' := heqv (i + 1) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_succ] at hi'
        exact ⟨ds₂[i]'hi₂, List.getElem_mem hi₂, hi'.1.symm, by simpa using hi'.2⟩
      have hA₂ : FullDerivable Δ ds₂ A₂ s := by
        have htr : FullDerivable Δ ds₂ A₁ s := by
          simpa [isSort_perm_eq hs 1] using hA₁.transport_ctx 1 hds₂ hmap_sub
        exact htr.alpha hα (AlphaEq.refl s)
      have hvars : ds₁.map Decl.var = ds₂.map Decl.var := by
        refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
        have hi' := heqv (i + 1)
          (by simp only [List.length_cons, List.length_map] at hi₁ ⊢; omega)
          (by simp only [List.length_cons, List.length_map] at hi₂ ⊢; omega)
        simpa using hi'.1
      exact .cons hs hA₂ (hvars ▸ hfresh₁)

/-- Bijective variable permutation equivariance for context legality. -/
theorem IsLegalCtx.perm {Δ : List Def} {Γ : List Decl} (π : Equiv.Perm ℕ)
    (h : IsLegalCtx Δ Γ) : IsLegalCtx Δ (Γ.map (Decl.perm π)) := by
  induction Γ with
  | nil => simpa using h
  | cons d ds ih =>
    rcases d with ⟨x, A⟩
    rcases h.cons_inv with ⟨hds, ⟨s, hs, hA⟩, hfresh⟩
    have hds' := ih hds
    have hA' : FullDerivable Δ (ds.map (Decl.perm π)) (A.perm π) s := by
      have htr := hA.transport_ctx π hds' fun e he ↦
        ⟨e.perm π, List.mem_map.mpr ⟨e, he, rfl⟩, rfl, by simp [AlphaEq.refl]⟩
      simpa [isSort_perm_eq hs π] using htr
    have hfresh' : π x ∉ (ds.map (Decl.perm π)).map Decl.var := by
      simp only [List.map_map, List.mem_map, Function.comp_def, Decl.perm_var]
      rintro ⟨e, he, heq⟩
      exact hfresh (List.mem_map.mpr ⟨e, he, π.injective heq⟩)
    exact .cons hs hA' hfresh'

/-- Bijective variable permutation equivariance for full $\lambda D$ derivability. -/
theorem FullDerivable.perm {Δ : List Def} {Γ : List Decl} {M A : Expr} (π : Equiv.Perm ℕ)
    (h : FullDerivable Δ Γ M A) :
    FullDerivable Δ (Γ.map (Decl.perm π)) (M.perm π) (A.perm π) :=
  h.transport_ctx π (h.isLegalCtx.perm π) fun d hd ↦
    ⟨d.perm π, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl, by simp [AlphaEq.refl]⟩

/-- Pointwise $\alpha$-equivalence on context declaration types preserves full derivability. -/
theorem FullDerivable.alpha_ctx {Δ : List Def} {Γ₁ Γ₂ : List Decl} {M A : Expr}
    (h : FullDerivable Δ Γ₁ M A) (hlen : Γ₁.length = Γ₂.length)
    (heqv : ∀ (i : ℕ) (h₁ : i < Γ₁.length) (h₂ : i < Γ₂.length),
      (Γ₁[i]'h₁).var = (Γ₂[i]'h₂).var ∧ AlphaEq (Γ₁[i]'h₁).ty (Γ₂[i]'h₂).ty) :
    FullDerivable Δ Γ₂ M A := by
  have hctx₂ := h.isLegalCtx.alpha_ctx hlen heqv
  simpa using h.transport_ctx 1 hctx₂ fun d hd ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hi₂ : i < Γ₂.length := hlen ▸ hi
    exact ⟨Γ₂[i]'hi₂, List.getElem_mem hi₂, (heqv i hi hi₂).1.symm,
      by simpa using (heqv i hi hi₂).2⟩

private lemma weaken_env_subset_aux {Δ₂ : List Def} (hΔ₂ : IsLegalEnv Δ₂) :
    ∀ {k : JudgKind}, FullDeriv k →
      (match k with
      | .term Δ₁ Γ M A => (∀ d ∈ Δ₁, d ∈ Δ₂) → FullDeriv (.term Δ₂ Γ M A)
      | .ctx Δ₁ Γ => (∀ d ∈ Δ₁, d ∈ Δ₂) → FullDeriv (.ctx Δ₂ Γ)
      | .env _ => True) := by
  intro k h
  induction h with
  | sort _ ih => intro hsub; exact .sort (ih hsub)
  | var _ hmem ih => intro hsub; exact .var (ih hsub) hmem
  | form hs₁ hs₂ _ _ ihA ihB => intro hsub; exact .form hs₁ hs₂ (ihA hsub) (ihB hsub)
  | abst hs₁ hs₂ _ _ _ ihA ihB ihM =>
    intro hsub; exact .abst hs₁ hs₂ (ihA hsub) (ihB hsub) (ihM hsub)
  | appl _ _ ihM ihN => intro hsub; exact .appl (ihM hsub) (ihN hsub)
  | conv hs _ _ hconv ihM ihB =>
    intro hsub; exact .conv hs (ihM hsub) (ihB hsub) (hconv.mono hsub)
  | defInst _ hmem hlen _ ihctx ihargs =>
    intro hsub; exact .defInst (ihctx hsub) (hsub _ hmem) hlen fun i ↦ ihargs i hsub
  | primInst _ hmem hlen _ ihctx ihargs =>
    intro hsub; exact .primInst (ihctx hsub) (hsub _ hmem) hlen fun i ↦ ihargs i hsub
  | alpha _ hM hA ih => intro hsub; exact .alpha (ih hsub) hM hA
  | ctxNil _ => intro _; exact .ctxNil hΔ₂
  | ctxCons hs _ hfresh ihA => intro hsub; exact .ctxCons hs (ihA hsub) hfresh
  | envNil => trivial
  | envDesc _ _ _ _ => trivial
  | envPrim _ _ _ _ _ => trivial

/-- Environment subset weakening for full $\lambda D$ derivability into any legal super-environment
`Δ₂`. -/
theorem FullDerivable.weaken_env_subset {Δ₁ Δ₂ : List Def} {Γ : List Decl} {M A : Expr}
    (h : FullDerivable Δ₁ Γ M A) (hΔ₂ : IsLegalEnv Δ₂) (hsub : ∀ d ∈ Δ₁, d ∈ Δ₂) :
    FullDerivable Δ₂ Γ M A :=
  weaken_env_subset_aux hΔ₂ h hsub

/-- Environment subset weakening for legal contexts into any legal super-environment `Δ₂`. -/
theorem IsLegalCtx.weaken_env_subset {Δ₁ Δ₂ : List Def} {Γ : List Decl}
    (h : IsLegalCtx Δ₁ Γ) (hΔ₂ : IsLegalEnv Δ₂) (hsub : ∀ d ∈ Δ₁, d ∈ Δ₂) :
    IsLegalCtx Δ₂ Γ :=
  weaken_env_subset_aux hΔ₂ h hsub

/-- Single-entry environment weakening for full $\lambda D$ derivability. -/
theorem FullDerivable.weaken_env {Δ : List Def} {Γ : List Decl} {d : Def} {M A : Expr}
    (h : FullDerivable Δ Γ M A) (hΔ : IsLegalEnv (d :: Δ)) :
    FullDerivable (d :: Δ) Γ M A :=
  h.weaken_env_subset hΔ fun _ hm ↦ List.mem_cons_of_mem _ hm

/-- Single-entry environment weakening for legal contexts. -/
theorem IsLegalCtx.weaken_env {Δ : List Def} {Γ : List Decl} {d : Def}
    (h : IsLegalCtx Δ Γ) (hΔ : IsLegalEnv (d :: Δ)) :
    IsLegalCtx (d :: Δ) Γ :=
  h.weaken_env_subset hΔ fun _ hm ↦ List.mem_cons_of_mem _ hm

/-- Iterated environment weakening for full $\lambda D$ derivability. -/
theorem FullDerivable.weaken_env_append {Δ' Δ : List Def} {Γ : List Decl} {M A : Expr}
    (h : FullDerivable Δ Γ M A) (hΔ : IsLegalEnv (Δ' ++ Δ)) :
    FullDerivable (Δ' ++ Δ) Γ M A :=
  h.weaken_env_subset hΔ fun _ hm ↦ List.mem_append_right Δ' hm

/-- Iterated environment weakening for legal contexts. -/
theorem IsLegalCtx.weaken_env_append {Δ' Δ : List Def} {Γ : List Decl}
    (h : IsLegalCtx Δ Γ) (hΔ : IsLegalEnv (Δ' ++ Δ)) :
    IsLegalCtx (Δ' ++ Δ) Γ :=
  h.weaken_env_subset hΔ fun _ hm ↦ List.mem_append_right Δ' hm

private lemma forall₂_mem_left_ft {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hrel⟩ := ih hmem
      exact ⟨b, List.mem_cons_of_mem _ hb, hrel⟩

private lemma alphaEq_substEnv_take_envAlpha {params₁ params₂ : List Decl} {args : List Expr}
    {π : Equiv.Perm ℕ} (hnd₁ : (params₁.map Decl.var).Nodup)
    (hpp₁ : ParamsPrefixClosed params₁) (hlen : params₁.length = args.length)
    (hlen' : params₁.length = params₂.length)
    (hvars : params₂.map Decl.var = (params₁.map Decl.var).map π)
    (hps : ∀ (i : ℕ) (h₁ : i < params₁.length) (h₂ : i < params₂.length),
      AlphaEq ((params₁[i]'h₁).ty.perm π) (params₂[i]'h₂).ty)
    (i : Fin params₂.length) :
    AlphaEq
      (substEnv (((params₁.take i).map Decl.var).zip (args.take i))
        (params₁[i]'(hlen'.symm ▸ i.isLt)).ty)
      (substEnv (((params₂.take i).map Decl.var).zip (args.take i)) (params₂[i].ty)) := by
  have hi₁ : (i : ℕ) < params₁.length := hlen'.symm ▸ i.isLt
  have hperm := alphaEq_substEnv_perm_of_subset
    (xs := (params₁.take i).map Decl.var) (args := args.take i)
    π (nodup_take_map_var hnd₁ i) (by simp [hlen]) (hpp₁ i hi₁)
  have htake_vars : ((params₁.take i).map Decl.var).map π = (params₂.take i).map Decl.var := by
    simp only [List.map_take, hvars]
  have hcongr : AlphaEq
      (substEnv ((((params₁.take i).map Decl.var).map π).zip (args.take i))
        ((params₁[i]'hi₁).ty.perm π))
      (substEnv ((params₂.take i).map Decl.var |>.zip (args.take i)) (params₂[i].ty)) := by
    rw [htake_vars]
    exact alphaEq_substEnv_congr (hps i hi₁ i.isLt) fun _ _ ↦ AlphaEq.refl _
  exact AlphaEq.trans hperm.symm hcongr

private lemma alphaEq_substEnv_full_envAlpha {params₁ params₂ : List Decl} {args : List Expr}
    {ty₁ ty₂ : Expr} {π : Equiv.Perm ℕ} (hnd₁ : (params₁.map Decl.var).Nodup)
    (hty₁ : ∀ z ∈ ty₁.freeVars, z ∈ params₁.map Decl.var) (hlen : params₁.length = args.length)
    (hvars : params₂.map Decl.var = (params₁.map Decl.var).map π) (hty : AlphaEq (ty₁.perm π) ty₂) :
    AlphaEq
      (substEnv ((params₂.map Decl.var).zip args) ty₂)
      (substEnv ((params₁.map Decl.var).zip args) ty₁) := by
  have hperm_ty := alphaEq_substEnv_perm_of_subset
    (xs := params₁.map Decl.var) (args := args) π hnd₁ (by simp [hlen]) hty₁
  have hcongr_ty : AlphaEq
      (substEnv (((params₁.map Decl.var).map π).zip args) (ty₁.perm π))
      (substEnv ((params₂.map Decl.var).zip args) ty₂) := by
    rw [hvars]
    exact alphaEq_substEnv_congr hty fun _ _ ↦ AlphaEq.refl _
  exact AlphaEq.trans hcongr_ty.symm hperm_ty

private lemma params_reverse_perm_alpha {params₁ params₂ : List Decl} {π : Equiv.Perm ℕ}
    (hlen : params₁.length = params₂.length)
    (hvars : params₂.map Decl.var = (params₁.map Decl.var).map π)
    (hps : ∀ (i : ℕ) (h₁ : i < params₁.length) (h₂ : i < params₂.length),
      AlphaEq ((params₁[i]'h₁).ty.perm π) (params₂[i]'h₂).ty) :
    (params₁.reverse.map (Decl.perm π)).length = params₂.reverse.length ∧
    ∀ (i : ℕ) (h₁ : i < (params₁.reverse.map (Decl.perm π)).length)
      (h₂ : i < params₂.reverse.length),
      ((params₁.reverse.map (Decl.perm π))[i]'h₁).var = (params₂.reverse[i]'h₂).var ∧
      AlphaEq ((params₁.reverse.map (Decl.perm π))[i]'h₁).ty (params₂.reverse[i]'h₂).ty := by
  refine ⟨by simp [hlen], fun i hi₁ _ ↦ ?_⟩
  have hi₁' : i < params₁.length := by simpa using hi₁
  set j := params₁.length - 1 - i
  have hj₁ : j < params₁.length := by omega
  have hj₂ : j < params₂.length := hlen ▸ hj₁
  have hv_eq : π (params₁[j]'hj₁).var = (params₂[j]'hj₂).var := by
    have := congrArg (fun l ↦ l[j]?) hvars
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂,
      Option.map_some, Option.some.injEq] at this
    exact this.symm
  have hps_j := hps j hj₁ hj₂
  simp only [List.getElem_map, List.getElem_reverse, Decl.perm_var, Decl.perm_ty]
  have hidx : params₂.length - 1 - i = j := by omega
  simp only [j, hidx] at hv_eq hps_j ⊢
  exact ⟨hv_eq, hps_j⟩

private lemma envAlphaEquiv_aux :
    ∀ {k : JudgKind}, FullDeriv k →
      (match k with
      | .term Δ₁ Γ M A => ∀ Δ₂, EnvAlphaEquiv Δ₁ Δ₂ → FullDeriv (.term Δ₂ Γ M A)
      | .ctx Δ₁ Γ => ∀ Δ₂, EnvAlphaEquiv Δ₁ Δ₂ → FullDeriv (.ctx Δ₂ Γ)
      | .env Δ₁ => ∀ Δ₂, EnvAlphaEquiv Δ₁ Δ₂ → FullDeriv (.env Δ₂)) := by
  intro k h
  induction h with
  | sort _ ih => intro Δ₂ heqv; exact .sort (ih Δ₂ heqv)
  | var _ hmem ih => intro Δ₂ heqv; exact .var (ih Δ₂ heqv) hmem
  | form hs₁ hs₂ _ _ ihA ihB => intro Δ₂ heqv; exact .form hs₁ hs₂ (ihA Δ₂ heqv) (ihB Δ₂ heqv)
  | abst hs₁ hs₂ _ _ _ ihA ihB ihM =>
    intro Δ₂ heqv; exact .abst hs₁ hs₂ (ihA Δ₂ heqv) (ihB Δ₂ heqv) (ihM Δ₂ heqv)
  | appl _ _ ihM ihN => intro Δ₂ heqv; exact .appl (ihM Δ₂ heqv) (ihN Δ₂ heqv)
  | conv hs hM _ hconv ihM ihB =>
    intro Δ₂ heqv
    exact .conv hs (ihM Δ₂ heqv) (ihB Δ₂ heqv)
      (BetaDeltaConv.of_envAlphaEquiv
        (FullDerivable.isLegalCtx hM).isLegalEnv.isClosedParams heqv hconv)
  | @defInst Δ₁ Γ d₁ args hctx hmem hlen _ ihctx ihargs =>
    intro Δ₂ heqv
    obtain ⟨e₂, he₂_mem, he₂_eqv⟩ := forall₂_mem_left_ft heqv hmem
    cases e₂ with
    | primitive => cases he₂_eqv
    | descriptive d₂ =>
      rcases he₂_eqv with ⟨π, hc, hlen', hvars, hps, _, hty⟩
      have henv₁ : IsLegalEnv Δ₁ := IsLegalCtx.isLegalEnv hctx
      have hd₁_cl := henv₁.isClosedParams (.descriptive d₁) hmem
      simp only [Def.isClosedParams_descriptive, DescriptiveDef.isClosedParams_iff] at hd₁_cl
      have hd₁_pp : ParamsPrefixClosed d₁.params := by
        simpa using henv₁.paramsPrefixClosed (.descriptive d₁) hmem
      have hinst := FullDeriv.defInst (ihctx Δ₂ heqv) he₂_mem (hlen'.symm.trans hlen) fun i ↦
        FullDeriv.alpha (ihargs ⟨i, hlen'.symm ▸ i.isLt⟩ Δ₂ heqv) (AlphaEq.refl _)
          (alphaEq_substEnv_take_envAlpha hd₁_cl.1 hd₁_pp hlen hlen' hvars hps i)
      rw [hc]
      exact FullDeriv.alpha hinst (AlphaEq.refl _)
        (alphaEq_substEnv_full_envAlpha hd₁_cl.1 hd₁_cl.2.2 hlen hvars hty)
  | @primInst Δ₁ Γ p₁ args hctx hmem hlen _ ihctx ihargs =>
    intro Δ₂ heqv
    obtain ⟨e₂, he₂_mem, he₂_eqv⟩ := forall₂_mem_left_ft heqv hmem
    cases e₂ with
    | descriptive => cases he₂_eqv
    | primitive p₂ =>
      rcases he₂_eqv with ⟨π, hc, hlen', hvars, hps, hty⟩
      have henv₁ : IsLegalEnv Δ₁ := IsLegalCtx.isLegalEnv hctx
      have hp₁_cl := henv₁.isClosedParams (.primitive p₁) hmem
      simp only [Def.isClosedParams_primitive, PrimitiveDef.isClosedParams_iff] at hp₁_cl
      have hp₁_pp : ParamsPrefixClosed p₁.params := by
        simpa using henv₁.paramsPrefixClosed (.primitive p₁) hmem
      have hinst := FullDeriv.primInst (ihctx Δ₂ heqv) he₂_mem (hlen'.symm.trans hlen) fun i ↦
        FullDeriv.alpha (ihargs ⟨i, hlen'.symm ▸ i.isLt⟩ Δ₂ heqv) (AlphaEq.refl _)
          (alphaEq_substEnv_take_envAlpha hp₁_cl.1 hp₁_pp hlen hlen' hvars hps i)
      rw [hc]
      exact FullDeriv.alpha hinst (AlphaEq.refl _)
        (alphaEq_substEnv_full_envAlpha hp₁_cl.1 hp₁_cl.2 hlen hvars hty)
  | alpha _ hM hA ih => intro Δ₂ heqv; exact .alpha (ih Δ₂ heqv) hM hA
  | ctxNil _ ih => intro Δ₂ heqv; exact .ctxNil (ih Δ₂ heqv)
  | ctxCons hs _ hfresh ihA => intro Δ₂ heqv; exact .ctxCons hs (ihA Δ₂ heqv) hfresh
  | envNil =>
    intro Δ₂ heqv
    cases heqv
    exact .envNil
  | @envDesc Δ₁ d₁ _ hc _ _ ihΔ ihctx ihbody =>
    intro Δ₂ heqv
    cases heqv with
    | cons hd htail =>
      rename_i e₂ Δ₂'
      cases e₂ with
      | primitive => cases hd
      | descriptive d₂ =>
        rcases hd with ⟨π, hconst, hlen, hvars, hps, hdef, hty⟩
        have hΔ₂' := ihΔ Δ₂' htail
        have hctx' : IsLegalCtx Δ₂' (d₁.params.reverse.map (Decl.perm π)) :=
          IsLegalCtx.perm π (ihctx Δ₂' htail)
        have hbody' : FullDerivable Δ₂' (d₁.params.reverse.map (Decl.perm π))
            (d₁.definiens.perm π) (d₁.ty.perm π) :=
          FullDerivable.perm π (ihbody Δ₂' htail)
        obtain ⟨hlen_rev, hrev_eqv⟩ := params_reverse_perm_alpha hlen hvars hps
        have hctx₂ := hctx'.alpha_ctx hlen_rev hrev_eqv
        have hbody₂ := (hbody'.alpha_ctx hlen_rev hrev_eqv).alpha hdef hty
        have hfresh₂ : d₂.const ∉ Δ₂'.map Def.const := by
          rw [← EnvAlphaEquiv.const_map htail, ← hconst]
          exact hc
        exact .envDesc hΔ₂' hfresh₂ hctx₂ hbody₂
  | @envPrim Δ₁ p₁ s _ hc _ hs _ ihΔ ihctx ihty =>
    intro Δ₂ heqv
    cases heqv with
    | cons hp htail =>
      rename_i e₂ Δ₂'
      cases e₂ with
      | descriptive => cases hp
      | primitive p₂ =>
        rcases hp with ⟨π, hconst, hlen, hvars, hps, hty_eq⟩
        have hΔ₂' := ihΔ Δ₂' htail
        have hctx' : IsLegalCtx Δ₂' (p₁.params.reverse.map (Decl.perm π)) :=
          IsLegalCtx.perm π (ihctx Δ₂' htail)
        have hty' : FullDerivable Δ₂' (p₁.params.reverse.map (Decl.perm π)) (p₁.ty.perm π) s := by
          simpa [isSort_perm_eq hs π] using FullDerivable.perm π (ihty Δ₂' htail)
        obtain ⟨hlen_rev, hrev_eqv⟩ := params_reverse_perm_alpha hlen hvars hps
        have hctx₂ := hctx'.alpha_ctx hlen_rev hrev_eqv
        have hty₂ := (hty'.alpha_ctx hlen_rev hrev_eqv).alpha hty_eq (AlphaEq.refl s)
        have hfresh₂ : p₂.const ∉ Δ₂'.map Def.const := by
          rw [← EnvAlphaEquiv.const_map htail, ← hconst]
          exact hc
        exact .envPrim hΔ₂' hfresh₂ hctx₂ hs hty₂

/-- Environment $\alpha$-invariance for full $\lambda D$ derivability. -/
theorem FullDerivable.of_envAlphaEquiv {Δ₁ Δ₂ : List Def} {Γ : List Decl} {M A : Expr}
    (h : FullDerivable Δ₁ Γ M A) (heqv : EnvAlphaEquiv Δ₁ Δ₂) :
    FullDerivable Δ₂ Γ M A :=
  envAlphaEquiv_aux h Δ₂ heqv

/-- Environment $\alpha$-invariance for context legality. -/
theorem IsLegalCtx.of_envAlphaEquiv {Δ₁ Δ₂ : List Def} {Γ : List Decl}
    (h : IsLegalCtx Δ₁ Γ) (heqv : EnvAlphaEquiv Δ₁ Δ₂) :
    IsLegalCtx Δ₂ Γ :=
  envAlphaEquiv_aux h Δ₂ heqv

/-- Environment $\alpha$-invariance for environment legality. -/
theorem IsLegalEnv.of_envAlphaEquiv {Δ₁ Δ₂ : List Def}
    (h : IsLegalEnv Δ₁) (heqv : EnvAlphaEquiv Δ₁ Δ₂) :
    IsLegalEnv Δ₂ :=
  envAlphaEquiv_aux h Δ₂ heqv

end WeakeningAndTransport

section DerivedRulesAndWitnesses

/-- Non-dependent arrow formation in full $\lambda D$. -/
theorem FullDerivable.arrow_intro {Δ : List Def} {Γ : List Decl} {A B s₁ s₂ : Expr}
    (hs₁ : IsSort s₁) (hs₂ : IsSort s₂)
    (hA : FullDerivable Δ Γ A s₁) (hB : FullDerivable Δ Γ B s₂) :
    FullDerivable Δ Γ (A.arrow B) s₂ := by
  obtain ⟨z, hz⟩ := exists_fresh_var_ft (Γ.map Decl.var ++ B.freeVars)
  have hz_Γ : z ∉ Γ.map Decl.var := fun hm ↦ hz (List.mem_append_left _ hm)
  have hz_B : ¬ B.FreeVar z := fun hm ↦ hz (List.mem_append_right _ hm)
  have hform : FullDerivable Δ Γ (.pi z A B) s₂ :=
    .form hs₁ hs₂ hA (hB.weaken_ctx hs₁ hA hz_Γ)
  have hα : AlphaEq (.pi z A B) (A.arrow B) := by
    rw [Expr.arrow_def]
    obtain ⟨w, hw⟩ := exists_fresh_var_ft (z :: B.freshVar :: B.freeVars)
    have hw_B : w ∉ B.freeVars := fun hm ↦ hw (by simp [hm])
    have hw_not_mem : w ∉ z :: B.freshVar :: (B.freeVars ++ B.freeVars) := by
      intro hm
      simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with rfl | rfl | hm | hm
      · exact hw (by simp)
      · exact hw (by simp)
      · exact hw_B hm
      · exact hw_B hm
    refine alphaEq_pi_of_fresh (AlphaEq.refl A) hw_not_mem ?_
    have hL : AlphaEq (swapVar z w B) B := by
      refine alphaEq_perm_of_idOn_freeVars fun u hu ↦ ?_
      have huz : u ≠ z := fun heq ↦ hz_B (heq ▸ hu)
      have huw : u ≠ w := fun heq ↦ hw_B (heq ▸ hu)
      exact Equiv.swap_apply_of_ne_of_ne huz huw
    have hR : AlphaEq (swapVar B.freshVar w B) B := by
      refine alphaEq_perm_of_idOn_freeVars fun u hu ↦ ?_
      have huf : u ≠ B.freshVar := fun heq ↦ B.not_mem_freeVars_freshVar (heq ▸ hu)
      have huw : u ≠ w := fun heq ↦ hw_B (heq ▸ hu)
      exact Equiv.swap_apply_of_ne_of_ne huf huw
    exact AlphaEq.trans hL hR.symm
  exact .alpha hform hα (AlphaEq.refl s₂)

/-- Non-dependent arrow abstraction in full $\lambda D$. -/
theorem FullDerivable.lam_arrow_intro {Δ : List Def} {Γ : List Decl} {A M B s₁ s₂ : Expr}
    (hs₁ : IsSort s₁) (hs₂ : IsSort s₂)
    (hA : FullDerivable Δ Γ A s₁) (hB : FullDerivable Δ Γ B s₂)
    (hM : FullDerivable Δ (⟨B.freshVar, A⟩ :: Γ) M B) :
    FullDerivable Δ Γ (.lam B.freshVar A M) (A.arrow B) := by
  have hfresh := hM.isLegalCtx.cons_inv.2.2
  exact .abst hs₁ hs₂ hA (.weaken_ctx hs₁ hB hA hfresh) hM

/-- Non-dependent arrow elimination (modus ponens) in full $\lambda D$. -/
theorem FullDerivable.arrow_elim {Δ : List Def} {Γ : List Decl} {M N A B : Expr}
    (hM : FullDerivable Δ Γ M (A.arrow B)) (hN : FullDerivable Δ Γ N A) :
    FullDerivable Δ Γ (.app M N) B :=
  .alpha (.appl hM hN) (AlphaEq.refl _) (subst_of_not_freeVar B.not_freeVar_freshVar)

/-- Derivability of the polymorphic identity in full $\lambda D$ under empty environment and
context. -/
theorem FullDerivable.polyId (x₀ : ℕ) :
    FullDerivable [] []
      (.lam x₀ .star (.lam (x₀ + 1) (.var x₀) (.var (x₀ + 1))))
      (.pi x₀ .star ((Expr.var x₀).arrow (.var x₀))) := by
  have hfresh : (Expr.var x₀).freshVar = x₀ + 1 := by simp [Expr.freshVar_def]
  rw [← hfresh]
  have hstar : FullDerivable [] [] .star .box := .sort (.nil .nil)
  have hx₀ : FullDerivable [] [⟨x₀, .star⟩] (.var x₀) .star :=
    .var (.cons isSort_box hstar (by simp)) List.mem_cons_self
  have hne : (Expr.var x₀).freshVar ≠ x₀ := by simp [hfresh]
  have hx₁ : FullDerivable [] [⟨(Expr.var x₀).freshVar, .var x₀⟩, ⟨x₀, .star⟩]
      (.var (Expr.var x₀).freshVar) (.var x₀) :=
    .var (.cons isSort_star hx₀ (by simp [hne])) List.mem_cons_self
  exact .abst isSort_box isSort_star hstar
    (.arrow_intro isSort_star isSort_star hx₀ hx₀)
    (.lam_arrow_intro isSort_star isSort_star hx₀ hx₀ hx₁)

/-- Positive non-vacuity witness for `FullDerivable` and `IsLegalEnv` with a nontrivial
parameterized environment. -/
lemma exists_fullDerivable_nontrivial :
    ∃ (Δ : List Def) (Γ : List Decl) (M A : Expr),
      Δ ≠ [] ∧ Γ ≠ [] ∧ IsLegalEnv Δ ∧ FullDerivable Δ Γ M A := by
  let p : PrimitiveDef := ⟨[], 0, .star⟩
  let d : DescriptiveDef := ⟨[⟨0, .constApp 0 []⟩], 1, .var 0, .constApp 0 []⟩
  let Δ : List Def := [.descriptive d, .primitive p]
  have hp_env : IsLegalEnv [.primitive p] :=
    .cons_prim .nil (by simp) (.nil .nil) isSort_box (.sort (.nil .nil))
  have hprim : FullDerivable [.primitive p] [] (.constApp 0 []) .star := by
    simpa [substEnv_star] using
      FullDerivable.primInst (.nil hp_env) (p := p) (args := []) List.mem_cons_self rfl
        fun i ↦ Fin.elim0 i
  have hd_ctx : IsLegalCtx [.primitive p] [⟨0, .constApp 0 []⟩] :=
    .cons isSort_star hprim (by simp)
  have hd_env : IsLegalEnv Δ :=
    .cons_desc hp_env (by simp [p, d]) hd_ctx (.var hd_ctx List.mem_cons_self)
  have hinst : FullDerivable Δ [⟨0, .constApp 0 []⟩] (.constApp 1 [.var 0])
      (substEnv [(0, .var 0)] (.constApp 0 [])) := by
    refine .defInst (hd_ctx.weaken_env hd_env) (d := d) (args := [.var 0])
      (by simp [Δ]) rfl fun i ↦ ?_
    have hi0 : (i : ℕ) = 0 := by
      have hi_lt : (i : ℕ) < 1 := i.isLt
      omega
    obtain rfl : i = ⟨0, by decide⟩ := Fin.ext hi0
    simpa [d, substEnv_constApp] using
      FullDerivable.var (hd_ctx.weaken_env hd_env) List.mem_cons_self
  refine ⟨Δ, [⟨0, .constApp 0 []⟩], .constApp 1 [.var 0], .constApp 0 [],
    by simp [Δ], by simp, hd_env, ?_⟩
  simpa [substEnv_constApp] using hinst

private lemma betaDeltaConv_star_of_nil_star_aux {k : JudgKind} (h : FullDeriv k) :
    match k with
    | .term Δ _ M A => Δ = [] → AlphaEq M .star → BetaDeltaConv [] .box A
    | .ctx _ _ => True
    | .env _ => True := by
  induction h with
  | sort _ => intro _ _; exact .refl [] .box
  | var _ _ => intro _ hM; cases hM
  | form _ _ _ _ _ _ => intro _ hM; cases hM
  | abst _ _ _ _ _ _ _ _ => intro _ hM; cases hM
  | appl _ _ _ _ => intro _ hM; cases hM
  | conv _ _ _ hconv ihM _ =>
    intro hΔ hM
    exact .trans (ihM hΔ hM) (hΔ ▸ hconv)
  | defInst _ hmem _ _ => intro hΔ _; subst hΔ; cases hmem
  | primInst _ hmem _ _ => intro hΔ _; subst hΔ; cases hmem
  | alpha _ hM' hA ih =>
    intro hΔ hM
    exact .trans (ih hΔ (hM'.trans hM)) (.of_alphaEq hA)
  | ctxNil _ => trivial
  | ctxCons _ _ _ => trivial
  | envNil => trivial
  | envDesc _ _ _ _ => trivial
  | envPrim _ _ _ _ _ => trivial

/-- Syntactic consistency of full $\lambda D$ in the empty environment: `* : *` is never
derivable. -/
theorem not_fullDerivable_star_star (Γ : List Decl) : ¬ FullDerivable [] Γ .star .star := by
  intro h
  have hconv : BetaDeltaConv [] .box .star :=
    betaDeltaConv_star_of_nil_star_aux h rfl (AlphaEq.refl .star)
  exact not_betaDeltaConv_nil_star_box hconv.symm

/-- No undeclared variable is derivable in full $\lambda D$. -/
theorem not_fullDerivable_var_of_not_mem {Δ : List Def} {Γ : List Decl} {x : ℕ} {A : Expr}
    (hx : x ∉ Γ.map Decl.var) : ¬ FullDerivable Δ Γ (.var x) A := by
  intro h
  exact hx ((FullDerivable.freeVars_subset h).1 x (by simp))

end DerivedRulesAndWitnesses

end PaperLib.LambdaD
