/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Combinatorics.GraphMinor.HalinTreeModel

/-!
# Greatest Lower Halin S-Functions, Lattice Meets, and Threshold Invariants

This module constructs the greatest lower Halin S-function below any minor-monotone apex-compatible
seed invariant on `SimpleGraph (Fin n)`, characterizes binary meets in Halin's complete lattice of
graph S-functions, and establishes unbreakable lower bounds for apex-minor threshold S-functions
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Greatest lower S-function and binary meets (`PaperLib.SimpleGraph.halinClosureOnFin`,
   `PaperLib.SimpleGraph.halinClosure`,
   `PaperLib.SimpleGraph.HalinSFunction.inf_eq_halinClosure`)**: infimum over `BoundedAchievable`,
   verification of Halin's axioms **H1**–**H4** including the apex lower bound via clique-adhesion
   splitting of apex minor models, universal greatest-lower-bound property, characterization of
   `(f₁ ⊓ f₂).eval G ≤ m`, and preservation of lower bound `k + 1` on `(k - 1)`-unbreakable
   graphs of order `> k` (`PaperLib.SimpleGraph.HalinSFunction.add_one_le_inf_eval_of_unbreakable`).
2. **Threshold Halin S-functions (`PaperLib.SimpleGraph.ThresholdPred`,
   `PaperLib.SimpleGraph.thresholdSeed`, `PaperLib.SimpleGraph.thresholdSFunction`)**: apex-minor
   threshold invariants associated to any finite graph `Q` with `Q.hadwigerNum ≤ k`,
   self-evaluation bound `(thresholdSFunction Q k hQ).eval Q ≤ k`, characterization at threshold
   `k`, exclusion of $K_{k+1}$-minors, and the lower bound
   `k + 1 ≤ (thresholdSFunction Q k hQ).eval H` on `(k - 1)`-unbreakable graphs of order `> k`
   avoiding all apex joins `Q ⋆ K_t` (`PaperLib.SimpleGraph.add_one_le_eval_thresholdSFunction`).

## References

* R. Halin, "S-functions for graphs", *Journal of Geometry* 8(1–2) (1976), 171–186.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  §§12.3–12.4.

## Main declarations

* `PaperLib.SimpleGraph.halinClosureOnFin`,
  `PaperLib.SimpleGraph.boundedAchievable_halinClosureOnFin`,
  `PaperLib.SimpleGraph.halinClosureOnFin_le_iff`, `PaperLib.SimpleGraph.halinClosure`,
  `PaperLib.SimpleGraph.halinClosure_onFin`, `PaperLib.SimpleGraph.le_halinClosure_iff`,
  `PaperLib.SimpleGraph.HalinSFunction.inf_eq_halinClosure`,
  `PaperLib.SimpleGraph.HalinSFunction.inf_onFin_le_iff`,
  `PaperLib.SimpleGraph.HalinSFunction.inf_eval_le_iff`,
  `PaperLib.SimpleGraph.HalinSFunction.add_one_le_inf_eval_of_unbreakable`.
* `PaperLib.SimpleGraph.ThresholdPred`, `PaperLib.SimpleGraph.thresholdPred_iff`,
  `PaperLib.SimpleGraph.thresholdSeed`, `PaperLib.SimpleGraph.thresholdPred_thresholdSeed`,
  `PaperLib.SimpleGraph.thresholdSeed_le_iff`,
  `PaperLib.SimpleGraph.thresholdSFunction`, `PaperLib.SimpleGraph.thresholdSFunction_onFin`,
  `PaperLib.SimpleGraph.thresholdSFunction_eval_self_le`,
  `PaperLib.SimpleGraph.thresholdSeed_le_self_iff`,
  `PaperLib.SimpleGraph.not_hasCliqueMinor_add_one_of_thresholdSeed_le`,
  `PaperLib.SimpleGraph.add_one_le_eval_thresholdSFunction`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Greatest lower S-function `halinClosure` and binary lattice meets -/

section HalinClosure

/-- Canonical `Fin n` evaluation of the greatest lower S-function below `P`. -/
noncomputable def halinClosureOnFin (P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ)
    (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {m : ℕ | BoundedAchievable P n G m}

/-- `PaperLib.SimpleGraph.halinClosureOnFin` attains its infimum inside
`PaperLib.SimpleGraph.BoundedAchievable`. -/
theorem boundedAchievable_halinClosureOnFin (P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ)
    (n : ℕ) (G : SimpleGraph (Fin n)) :
    BoundedAchievable P n G (halinClosureOnFin P n G) :=
  Nat.sInf_mem (s := {m : ℕ | BoundedAchievable P n G m})
    ⟨P n G, BoundedAchievable.base le_rfl⟩

/-- `halinClosureOnFin P n G ≤ m` holds if and only if `BoundedAchievable P n G m`. -/
@[simp]
theorem halinClosureOnFin_le_iff {P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ}
    {n m : ℕ} {G : SimpleGraph (Fin n)} :
    halinClosureOnFin P n G ≤ m ↔ BoundedAchievable P n G m :=
  ⟨fun h ↦ (boundedAchievable_halinClosureOnFin P n G).mono_bound h,
    fun h ↦ Nat.sInf_le h⟩

private lemma isMinor_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsMinor G H :=
  IsMinor.of_injective_of_adj e.injective fun _ _ h ↦ e.map_adj_iff.mpr h

private def completeOnSet {V : Type*} (S : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma isMinorModel_sup_completeOnSet {U V₁ V₂ W : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {M : SimpleGraph W}
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂)
    {B : W → Set (Quotient (amalgSetoid g₁ g₂))}
    (hB : IsMinorModel M (_root_.SimpleGraph.cliqueSum g₁ g₂) B) :
    let WS : Set W := {w | (B w ∩ Set.range (cliqueSumInlEmbedding g₁ g₂)).Nonempty ∧
      (B w ∩ Set.range (cliqueSumInrEmbedding g₁ g₂)).Nonempty}
    IsMinorModel (M ⊔ completeOnSet WS) (_root_.SimpleGraph.cliqueSum g₁ g₂) B := by
  intro WS
  rw [isMinorModel_iff]
  refine ⟨hB.nonempty, hB.connected, fun _ _ hne ↦ hB.disjoint hne, fun u v hadj ↦ ?_⟩
  rcases hadj with hadjM | ⟨hne, hu, hv⟩
  · exact hB.exists_adj hadjM
  · obtain ⟨x, hxB, hxS⟩ := cliqueSum_branch_inter_sep_nonempty g₁ g₂ hB hu.1 hu.2
    obtain ⟨y, hyB, hyS⟩ := cliqueSum_branch_inter_sep_nonempty g₁ g₂ hB hv.1 hv.2
    exact ⟨x, hxB, y, hyB, isClique_hSumSep_cliqueSum g₁ g₂ hxS hyS
      fun h ↦ (hB.disjoint hne).le_bot ⟨hxB, h ▸ hyB⟩⟩

private lemma isMinorModel_induce_left {W V : Type*} {M : SimpleGraph W} {K : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel M K B) (S : Set W) :
    IsMinorModel (M.induce S) K (fun w : S ↦ B w.1) := by
  rw [isMinorModel_iff]
  exact ⟨fun w ↦ hB.nonempty w.1, fun w ↦ hB.connected w.1,
    fun w₁ w₂ hne ↦ hB.disjoint (Subtype.coe_ne_coe.mpr hne),
    fun _ _ hadj ↦ hB.exists_adj hadj⟩

private def isoCompleteGraphFinSuccJoin (n : ℕ) :
    completeGraph (Fin (n + 1)) ≃g (completeGraph (Fin n)).join (completeGraph (Fin 1)) where
  toEquiv := finSumFinEquiv.symm
  map_rel_iff' {a b} :=
    ⟨fun h hab ↦ h.ne (congrArg finSumFinEquiv.symm hab), fun h ↦ by
      cases ha : finSumFinEquiv.symm a with
      | inl u =>
        cases hb : finSumFinEquiv.symm b with
        | inl v =>
          exact join_adj_inl.mpr fun huv ↦
            h (finSumFinEquiv.symm.injective (by rw [ha, hb, huv]))
        | inr w => exact join_adj_inl_inr u w
      | inr w =>
        cases hb : finSumFinEquiv.symm b with
        | inl u => exact join_adj_inr_inl w u
        | inr z =>
          exact (h (finSumFinEquiv.symm.injective
            (by rw [ha, hb, Subsingleton.elim w z]))).elim⟩

private def copyApexClique {k : ℕ} {V : Type*} {G : SimpleGraph V}
    (g : Copy (completeGraph (Fin k)) G) :
    Copy (completeGraph (Fin (k + 1))) (G.join (completeGraph (Fin 1))) where
  toHom :=
    { toFun := fun i ↦ Sum.map g id (isoCompleteGraphFinSuccJoin k i)
      map_rel' := fun {a b} hab ↦ by
        have h := (isoCompleteGraphFinSuccJoin k).map_adj_iff.mpr hab
        rcases ha : isoCompleteGraphFinSuccJoin k a with u₁ | w₁
        · rcases hb : isoCompleteGraphFinSuccJoin k b with u₂ | w₂
          · rw [ha, hb] at h
            exact join_adj_inl.mpr (g.toHom.map_adj (join_adj_inl.mp h))
          · exact join_adj_inl_inr (g u₁) w₂
        · rcases hb : isoCompleteGraphFinSuccJoin k b with u₂ | w₂
          · exact join_adj_inr_inl w₁ (g u₂)
          · rw [ha, hb] at h
            exact join_adj_inr.mpr (join_adj_inr.mp h) }
  injective' := (Sum.map_injective.mpr ⟨g.injective, Function.injective_id⟩).comp
    (isoCompleteGraphFinSuccJoin k).injective

private noncomputable def isoCliqueSumJoinApex {k : ℕ} {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph (Fin k)) G₁) (g₂ : Copy (completeGraph (Fin k)) G₂) :
    (_root_.SimpleGraph.cliqueSum g₁ g₂).join (completeGraph (Fin 1)) ≃g
      _root_.SimpleGraph.cliqueSum (copyApexClique g₁) (copyApexClique g₂) := by
  let eK := isoCompleteGraphFinSuccJoin k
  let g₁' := copyApexClique g₁
  let g₂' := copyApexClique g₂
  let K := _root_.SimpleGraph.cliqueSum g₁ g₂
  have hg₁'_inr : g₁' (eK.symm (Sum.inr 0)) = Sum.inr 0 := by
    change Sum.map g₁ id (eK (eK.symm (Sum.inr 0))) = Sum.inr 0
    rw [eK.apply_symm_apply]
    rfl
  have hg₂'_inr : g₂' (eK.symm (Sum.inr 0)) = Sum.inr 0 := by
    change Sum.map g₂ id (eK (eK.symm (Sum.inr 0))) = Sum.inr 0
    rw [eK.apply_symm_apply]
    rfl
  have hApexEq : amalgInl g₁' g₂' (Sum.inr 0) = amalgInr g₁' g₂' (Sum.inr 0) :=
    (amalgInl_eq_amalgInr_iff g₁'.injective g₂'.injective).mpr
      ⟨eK.symm (Sum.inr 0), hg₁'_inr, hg₂'_inr⟩
  have hInlEq : ∀ u : Fin k,
      amalgInl g₁' g₂' (Sum.inl (g₁ u)) = amalgInr g₁' g₂' (Sum.inl (g₂ u)) := fun u ↦ by
    have h₁ : g₁' (eK.symm (Sum.inl u)) = Sum.inl (g₁ u) := by
      change Sum.map g₁ id (eK (eK.symm (Sum.inl u))) = Sum.inl (g₁ u)
      rw [eK.apply_symm_apply]
      rfl
    have h₂ : g₂' (eK.symm (Sum.inl u)) = Sum.inl (g₂ u) := by
      change Sum.map g₂ id (eK (eK.symm (Sum.inl u))) = Sum.inl (g₂ u)
      rw [eK.apply_symm_apply]
      rfl
    exact (amalgInl_eq_amalgInr_iff g₁'.injective g₂'.injective).mpr
      ⟨eK.symm (Sum.inl u), h₁, h₂⟩
  let fL : G₁ →g _root_.SimpleGraph.cliqueSum g₁' g₂' :=
    { toFun := fun x ↦ amalgInl g₁' g₂' (Sum.inl x)
      map_rel' := fun hx ↦ by
        rw [← cliqueSumInlEmbedding_apply, ← cliqueSumInlEmbedding_apply]
        exact (cliqueSumInlEmbedding g₁' g₂').map_adj_iff.mpr (join_adj_inl.mpr hx) }
  let fR : G₂ →g _root_.SimpleGraph.cliqueSum g₁' g₂' :=
    { toFun := fun y ↦ amalgInr g₁' g₂' (Sum.inl y)
      map_rel' := fun hy ↦ by
        rw [← cliqueSumInrEmbedding_apply, ← cliqueSumInrEmbedding_apply]
        exact (cliqueSumInrEmbedding g₁' g₂').map_adj_iff.mpr (join_adj_inl.mpr hy) }
  have hcommK : fL.comp g₁.toHom = fR.comp g₂.toHom := DFunLike.ext _ _ hInlEq
  let fwdK : K →g _root_.SimpleGraph.cliqueSum g₁' g₂' := hSumDesc g₁ g₂ fL fR hcommK
  have hfwdK_L (x) : fwdK (amalgInl g₁ g₂ x) = amalgInl g₁' g₂' (Sum.inl x) :=
    hSumDesc_apply_amalgInl g₁ g₂ fL fR hcommK x
  have hfwdK_R (y) : fwdK (amalgInr g₁ g₂ y) = amalgInr g₁' g₂' (Sum.inl y) :=
    hSumDesc_apply_amalgInr g₁ g₂ fL fR hcommK y
  have hadj_apex (q : Quotient (amalgSetoid g₁ g₂)) (w : Fin 1) :
      (_root_.SimpleGraph.cliqueSum g₁' g₂').Adj (fwdK q)
        (amalgInl g₁' g₂' (Sum.inr w)) := by
    rw [Subsingleton.elim w 0]
    rcases exists_amalgInl_or_amalgInr q with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hfwdK_L, ← cliqueSumInlEmbedding_apply, ← cliqueSumInlEmbedding_apply]
      exact (cliqueSumInlEmbedding g₁' g₂').map_adj_iff.mpr (join_adj_inl_inr x 0)
    · rw [hfwdK_R, hApexEq, ← cliqueSumInrEmbedding_apply, ← cliqueSumInrEmbedding_apply]
      exact (cliqueSumInrEmbedding g₁' g₂').map_adj_iff.mpr (join_adj_inl_inr y 0)
  let fwd : K.join (completeGraph (Fin 1)) →g _root_.SimpleGraph.cliqueSum g₁' g₂' :=
    { toFun := Sum.elim fwdK (fun w ↦ amalgInl g₁' g₂' (Sum.inr w))
      map_rel' := fun {a b} hab ↦ by
        rcases a with q₁ | w₁
        · rcases b with q₂ | w₂
          · exact fwdK.map_adj (join_adj_inl.mp hab)
          · exact hadj_apex q₁ w₂
        · rcases b with q₂ | w₂
          · exact (hadj_apex q₂ w₁).symm
          · exact (hab.ne (congrArg Sum.inr (Subsingleton.elim w₁ w₂))).elim }
  let z₁ : G₁.join (completeGraph (Fin 1)) →g K.join (completeGraph (Fin 1)) :=
    { toFun := Sum.map (cliqueSumInlEmbedding g₁ g₂) id
      map_rel' := fun {a b} hab ↦ by
        rcases a with x₁ | w₁
        · rcases b with x₂ | w₂
          · exact join_adj_inl.mpr
              ((cliqueSumInlEmbedding g₁ g₂).map_adj_iff.mpr (join_adj_inl.mp hab))
          · exact join_adj_inl_inr _ w₂
        · rcases b with x₂ | w₂
          · exact join_adj_inr_inl w₁ _
          · exact join_adj_inr.mpr (join_adj_inr.mp hab) }
  let z₂ : G₂.join (completeGraph (Fin 1)) →g K.join (completeGraph (Fin 1)) :=
    { toFun := Sum.map (cliqueSumInrEmbedding g₁ g₂) id
      map_rel' := fun {a b} hab ↦ by
        rcases a with y₁ | w₁
        · rcases b with y₂ | w₂
          · exact join_adj_inl.mpr
              ((cliqueSumInrEmbedding g₁ g₂).map_adj_iff.mpr (join_adj_inl.mp hab))
          · exact join_adj_inl_inr _ w₂
        · rcases b with y₂ | w₂
          · exact join_adj_inr_inl w₁ _
          · exact join_adj_inr.mpr (join_adj_inr.mp hab) }
  have hcomm : z₁.comp g₁'.toHom = z₂.comp g₂'.toHom := by
    ext i
    change Sum.map (cliqueSumInlEmbedding g₁ g₂) id (Sum.map g₁ id (eK i)) =
      Sum.map (cliqueSumInrEmbedding g₁ g₂) id (Sum.map g₂ id (eK i))
    rcases eK i with u | w
    · simp [amalgInl_apply_f₁_eq_amalgInr]
    · rfl
  let bwd : _root_.SimpleGraph.cliqueSum g₁' g₂' →g K.join (completeGraph (Fin 1)) :=
    hSumDesc g₁' g₂' z₁ z₂ hcomm
  have hbwdL (s) : bwd (amalgInl g₁' g₂' s) = z₁ s :=
    hSumDesc_apply_amalgInl g₁' g₂' z₁ z₂ hcomm s
  have hbwdR (s) : bwd (amalgInr g₁' g₂' s) = z₂ s :=
    hSumDesc_apply_amalgInr g₁' g₂' z₁ z₂ hcomm s
  have hlinv : ∀ v, bwd (fwd v) = v := by
    rintro (q | w)
    · rcases exists_amalgInl_or_amalgInr q with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · change bwd (fwdK (amalgInl g₁ g₂ x)) = Sum.inl (amalgInl g₁ g₂ x)
        rw [hfwdK_L, hbwdL]
        simp [z₁]
      · change bwd (fwdK (amalgInr g₁ g₂ y)) = Sum.inl (amalgInr g₁ g₂ y)
        rw [hfwdK_R, hbwdR]
        simp [z₂]
    · change bwd (amalgInl g₁' g₂' (Sum.inr w)) = Sum.inr w
      rw [hbwdL]
      rfl
  have hrinv : ∀ q, fwd (bwd q) = q := fun q ↦ by
    rcases exists_amalgInl_or_amalgInr q with ⟨x | w, rfl⟩ | ⟨y | w, rfl⟩
    · rw [hbwdL]
      change fwdK (cliqueSumInlEmbedding g₁ g₂ x) = amalgInl g₁' g₂' (Sum.inl x)
      rw [cliqueSumInlEmbedding_apply, hfwdK_L]
    · rw [hbwdL]
      rfl
    · rw [hbwdR]
      change fwdK (cliqueSumInrEmbedding g₁ g₂ y) = amalgInr g₁' g₂' (Sum.inl y)
      rw [cliqueSumInrEmbedding_apply, hfwdK_R]
    · rw [Subsingleton.elim w 0, hbwdR]
      exact hApexEq
  exact
    { toEquiv := { toFun := fwd, invFun := bwd, left_inv := hlinv, right_inv := hrinv }
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ by
          have hb : (K.join (completeGraph (Fin 1))).Adj (bwd (fwd a)) (bwd (fwd b)) :=
            bwd.map_rel h
          rwa [hlinv a, hlinv b] at hb, fwd.map_rel⟩ }

private noncomputable def hSumIsoCongr {U V₁ V₁' V₂ V₂' : Type*}
    {H : SimpleGraph U} {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}
    (g₁ : Copy H G₁) (g₂ : Copy H G₂) (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') :
    hSum g₁ g₂ ≃g hSum (e₁.toCopy.comp g₁) (e₂.toCopy.comp g₂) := by
  let g₁' := e₁.toCopy.comp g₁
  let g₂' := e₂.toCopy.comp g₂
  have hcomm₁ : ((hSumInl g₁' g₂').toHom.comp e₁.toHom).comp g₁.toHom =
      ((hSumInr g₁' g₂').toHom.comp e₂.toHom).comp g₂.toHom := by
    ext u
    change hSumInl g₁' g₂' (e₁ (g₁ u)) = hSumInr g₁' g₂' (e₂ (g₂ u))
    rw [hSumInl_apply, hSumInr_apply]
    exact amalgInl_apply_f₁_eq_amalgInr g₁' g₂' u
  have hcomm₂ : ((hSumInl g₁ g₂).toHom.comp e₁.symm.toHom).comp g₁'.toHom =
      ((hSumInr g₁ g₂).toHom.comp e₂.symm.toHom).comp g₂'.toHom := by
    ext u
    change hSumInl g₁ g₂ (e₁.symm (e₁ (g₁ u))) = hSumInr g₁ g₂ (e₂.symm (e₂ (g₂ u)))
    rw [hSumInl_apply, hSumInr_apply, e₁.symm_apply_apply, e₂.symm_apply_apply,
      amalgInl_apply_f₁_eq_amalgInr]
  let fwd := hSumDesc g₁ g₂ ((hSumInl g₁' g₂').toHom.comp e₁.toHom)
    ((hSumInr g₁' g₂').toHom.comp e₂.toHom) hcomm₁
  let bwd := hSumDesc g₁' g₂' ((hSumInl g₁ g₂).toHom.comp e₁.symm.toHom)
    ((hSumInr g₁ g₂).toHom.comp e₂.symm.toHom) hcomm₂
  have hlinv : ∀ q, bwd (fwd q) = q := fun q ↦ by
    rcases exists_amalgInl_or_amalgInr q with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simp [fwd, bwd]
    · simp [fwd, bwd]
  have hrinv : ∀ q, fwd (bwd q) = q := fun q ↦ by
    rcases exists_amalgInl_or_amalgInr q with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simp [fwd, bwd]
    · simp [fwd, bwd]
  exact
    { toEquiv := { toFun := fwd, invFun := bwd, left_inv := hlinv, right_inv := hrinv }
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ by
          have hb : (hSum g₁ g₂).Adj (bwd (fwd a)) (bwd (fwd b)) := bwd.map_rel h
          rwa [hlinv a, hlinv b] at hb, fwd.map_rel⟩ }

private lemma boundedAchievable_apex_upper {P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ}
    (hapex : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) {G' : SimpleGraph (Fin (n + 1))},
      (G' ≃g G.join (completeGraph (Fin 1))) → P (n + 1) G' = 1 + P n G)
    {n m : ℕ} {G : SimpleGraph (Fin n)} (hG : BoundedAchievable P n G m) :
    ∀ {G' : SimpleGraph (Fin (n + 1))},
      (G' ≃g G.join (completeGraph (Fin 1))) → BoundedAchievable P (n + 1) G' (1 + m) := by
  induction hG with
  | @base n₀ G₀ m₀ hPm =>
    intro G' he
    exact .base ((hapex G₀ he).trans_le (Nat.add_le_add_left hPm 1))
  | @mono_le n₀ G₀ G₁ m₀ hle _ ih =>
    intro G' he
    let G₁' : SimpleGraph (Fin (n₀ + 1)) :=
      (G₁.join (completeGraph (Fin 1))).comap he.toEquiv
    have he₁ : G₁' ≃g G₁.join (completeGraph (Fin 1)) :=
      { toEquiv := he.toEquiv, map_rel_iff' := Iff.rfl }
    have hle' : G' ≤ G₁' := fun x y hxy ↦ by
      have hjoin : (G₀.join (completeGraph (Fin 1))).Adj (he x) (he y) := he.map_adj_iff.mpr hxy
      change (G₁.join (completeGraph (Fin 1))).Adj (he x) (he y)
      rcases hx : he x with u₁ | w₁
      · rcases hy : he y with u₂ | w₂
        · rw [hx, hy] at hjoin
          exact join_adj_inl.mpr (hle (join_adj_inl.mp hjoin))
        · exact join_adj_inl_inr u₁ w₂
      · rcases hy : he y with u₂ | w₂
        · exact join_adj_inr_inl w₁ u₂
        · rw [hx, hy] at hjoin
          exact join_adj_inr.mpr (join_adj_inr.mp hjoin)
    exact .mono_le hle' (ih he₁)
  | @cliqueSum k n₁ n₂ n₀ G₁ G₂ g₁ g₂ G₀ m₀ heG _ _ ih₁ ih₂ =>
    intro G' he
    let e₁ := Iso.map finSumFinEquiv (G₁.join (completeGraph (Fin 1)))
    let e₂ := Iso.map finSumFinEquiv (G₂.join (completeGraph (Fin 1)))
    have heSum : G' ≃g _ :=
      (he.trans (Iso.joinCongr heG Iso.refl)).trans
        ((isoCliqueSumJoinApex g₁ g₂).trans (hSumIsoCongr _ _ e₁ e₂))
    exact .cliqueSum _ _ heSum (ih₁ e₁.symm) (ih₂ e₂.symm)

private lemma isMinor_join_apex_of_induce {l m : ℕ} {V K_V : Type*}
    {G₀plus : SimpleGraph (Fin l)} {G_side : SimpleGraph V} {K : SimpleGraph K_V}
    (embSide : G_side ↪g K) {S : Set K_V} (hS_cl : K.IsClique S)
    (hbnd : ∀ ⦃c₁ c₂ : K_V⦄,
      c₁ ∈ Set.range embSide → c₂ ∉ Set.range embSide → K.Adj c₁ c₂ → c₁ ∈ S)
    {B : Fin l ⊕ Fin 1 → Set K_V}
    (hBplus : IsMinorModel (G₀plus.join (completeGraph (Fin 1))) K B)
    (hApex : (B (Sum.inr 0) ∩ Set.range embSide).Nonempty)
    {U : Set (Fin l)} (hU : U = {j : Fin l | (B (Sum.inl j) ∩ Set.range embSide).Nonempty})
    (e : U ≃ Fin m) :
    IsMinor (((G₀plus.induce U).map e).join (completeGraph (Fin 1))) G_side := by
  let W : Set (Fin l ⊕ Fin 1) := {w | (B w ∩ Set.range embSide).Nonempty}
  let H : SimpleGraph (Fin m) := (G₀plus.induce U).map e
  let emb : H.join (completeGraph (Fin 1)) →g
      (G₀plus.join (completeGraph (Fin 1))).induce W :=
    { toFun := fun
        | .inl x => ⟨Sum.inl (e.symm x).1, hU ▸ (e.symm x).2⟩
        | .inr _ => ⟨Sum.inr 0, hApex⟩
      map_rel' := fun {a b} hadj ↦ by
        rcases a with x₁ | w₁
        · rcases b with x₂ | w₂
          · have hx : G₀plus.Adj (e.symm x₁).1 (e.symm x₂).1 := by
              have h := join_adj_inl.mp hadj
              rw [← e.apply_symm_apply x₁, ← e.apply_symm_apply x₂] at h
              exact (Iso.map e (G₀plus.induce U)).map_adj_iff.mp h
            change (G₀plus.join (completeGraph (Fin 1))).Adj
              (Sum.inl (e.symm x₁).1) (Sum.inl (e.symm x₂).1)
            exact join_adj_inl.mpr hx
          · change (G₀plus.join (completeGraph (Fin 1))).Adj (Sum.inl (e.symm x₁).1) (Sum.inr 0)
            exact join_adj_inl_inr _ 0
        · rcases b with x₂ | w₂
          · change (G₀plus.join (completeGraph (Fin 1))).Adj (Sum.inr 0) (Sum.inl (e.symm x₂).1)
            exact join_adj_inr_inl 0 _
          · exact (hadj.ne (congrArg Sum.inr (Subsingleton.elim w₁ w₂))).elim }
  have hinj : Function.Injective emb := by
    rintro (x₁ | w₁) (x₂ | w₂) h
    · exact congrArg Sum.inl
        (e.symm.injective (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))))
    · cases congrArg Subtype.val h
    · cases congrArg Subtype.val h
    · exact congrArg Sum.inr (Subsingleton.elim w₁ w₂)
  have hmod := IsMinorModel.preimage_of_clique_boundary embSide hS_cl hbnd
    (isMinorModel_induce_left hBplus W) fun w ↦ w.2
  exact (IsMinor.of_injective_of_adj hinj fun _ _ h ↦ emb.map_adj h).trans
    ((isMinor_iff _ _).mpr ⟨_, hmod⟩)

private lemma halinClosureOnFin_apex_lower_aux {P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ}
    (hmono : ∀ {a b : ℕ} {H : SimpleGraph (Fin a)} {G : SimpleGraph (Fin b)},
      IsMinor H G → P a H ≤ P b G)
    (hapex : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) {G' : SimpleGraph (Fin (n + 1))},
      (G' ≃g G.join (completeGraph (Fin 1))) → P (n + 1) G' = 1 + P n G)
    {N M : ℕ} {H : SimpleGraph (Fin N)} (hH : BoundedAchievable P N H M) :
    ∀ {l : ℕ} {G₀ : SimpleGraph (Fin l)},
      IsMinor (G₀.join (completeGraph (Fin 1))) H → 1 + halinClosureOnFin P l G₀ ≤ M := by
  induction hH with
  | @base N₀ H₀ M₀ hPM =>
    intro l G₀ hmin
    let e₀ := (Iso.map finSumFinEquiv (G₀.join (completeGraph (Fin 1)))).symm
    have hmin' : IsMinor _ H₀ := (e₀.isMinor_congr_left).mpr hmin
    have hq_le : halinClosureOnFin P l G₀ ≤ P l G₀ := halinClosureOnFin_le_iff.mpr (.base le_rfl)
    have hP_le : 1 + P l G₀ ≤ M₀ := (hapex G₀ e₀).symm.trans_le ((hmono hmin').trans hPM)
    omega
  | mono_le hle _ ih =>
    intro l G₀ hmin
    exact ih (hmin.trans (IsMinor.of_le hle))
  | @cliqueSum k n₁ n₂ n₀ G₁ G₂ g₁ g₂ G₀ m₀ he _ _ ih₁ ih₂ =>
    intro l G₀' hmin
    obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp ((he.isMinor_congr_right).mp hmin)
    let L := Set.range (cliqueSumInlEmbedding g₁ g₂)
    let R := Set.range (cliqueSumInrEmbedding g₁ g₂)
    by_cases hApexR : (B (Sum.inr 0) ∩ R).Nonempty
    · by_cases hApexL : (B (Sum.inr 0) ∩ L).Nonempty
      · let U₁ : Set (Fin l) := {j | (B (Sum.inl j) ∩ L).Nonempty}
        let U₂ : Set (Fin l) := {j | (B (Sum.inl j) ∩ R).Nonempty}
        let G₀plus : SimpleGraph (Fin l) := G₀' ⊔ completeOnSet (U₁ ∩ U₂)
        let WS : Set (Fin l ⊕ Fin 1) := {w | (B w ∩ L).Nonempty ∧ (B w ∩ R).Nonempty}
        have hMplus_le : G₀plus.join (completeGraph (Fin 1)) ≤
            (G₀'.join (completeGraph (Fin 1))) ⊔ completeOnSet WS := by
          rintro (i₁ | w₁) (i₂ | w₂) hadj
          · rcases join_adj_inl.mp hadj with hadj₀ | ⟨hne, hi₁, hi₂⟩
            · exact Or.inl (join_adj_inl.mpr hadj₀)
            · exact Or.inr ⟨Sum.inl_injective.ne hne, hi₁, hi₂⟩
          · exact Or.inl (join_adj_inl_inr i₁ w₂)
          · exact Or.inl (join_adj_inr_inl w₁ i₂)
          · exact Or.inl hadj
        have hBplus : IsMinorModel (G₀plus.join (completeGraph (Fin 1)))
            (_root_.SimpleGraph.cliqueSum g₁ g₂) B := by
          have hBsup := isMinorModel_sup_completeOnSet g₁ g₂ hB
          rw [isMinorModel_iff]
          exact ⟨hBsup.nonempty, hBsup.connected, fun _ _ hne ↦ hBsup.disjoint hne,
            fun _ _ hadj ↦ hBsup.exists_adj (hMplus_le hadj)⟩
        have hcov : U₁ ∪ U₂ = Set.univ := Set.eq_univ_of_forall fun j ↦ by
          obtain ⟨c, hc⟩ := hB.nonempty (Sum.inl j)
          rcases exists_amalgInl_or_amalgInr c with ⟨x, rfl⟩ | ⟨y, rfl⟩
          · exact Or.inl ⟨amalgInl g₁ g₂ x, hc, x, cliqueSumInlEmbedding_apply g₁ g₂ x⟩
          · exact Or.inr ⟨amalgInr g₁ g₂ y, hc, y, cliqueSumInrEmbedding_apply g₁ g₂ y⟩
        have hcl : G₀plus.IsClique (U₁ ∩ U₂) := fun _ hi _ hj hne ↦ Or.inr ⟨hne, hi, hj⟩
        have hedges : ∀ ⦃i j : Fin l⦄, G₀plus.Adj i j →
            (i ∈ U₁ ∧ j ∈ U₁) ∨ (i ∈ U₂ ∧ j ∈ U₂) := fun _ _ hadj ↦
          cliqueSum_minor_edge_sides g₁ g₂ hBplus (join_adj_inl.mpr hadj)
        let e₁ : U₁ ≃ Fin (Nat.card U₁) := Finite.equivFin U₁
        let e₂ : U₂ ≃ Fin (Nat.card U₂) := Finite.equivFin U₂
        have hle₁ : 1 + halinClosureOnFin P (Nat.card U₁) ((G₀plus.induce U₁).map e₁) ≤ m₀ :=
          ih₁ (isMinor_join_apex_of_induce (U := U₁) (cliqueSumInlEmbedding g₁ g₂)
            (isClique_hSumSep_cliqueSum g₁ g₂) (cliqueSum_bnd_left g₁ g₂) hBplus hApexL rfl e₁)
        have hle₂ : 1 + halinClosureOnFin P (Nat.card U₂) ((G₀plus.induce U₂).map e₂) ≤ m₀ :=
          ih₂ (isMinor_join_apex_of_induce (U := U₂) (cliqueSumInrEmbedding g₁ g₂)
            (isClique_hSumSep_cliqueSum g₁ g₂) (cliqueSum_bnd_right g₁ g₂) hBplus hApexR rfl e₂)
        have hG₀_le : halinClosureOnFin P l G₀' ≤
            max (halinClosureOnFin P (Nat.card U₁) ((G₀plus.induce U₁).map e₁))
              (halinClosureOnFin P (Nat.card U₂) ((G₀plus.induce U₂).map e₂)) :=
          halinClosureOnFin_le_iff.mpr (.mono_le le_sup_left
            (BoundedAchievable.of_clique_cover hcov hcl hedges e₁ e₂
              (halinClosureOnFin_le_iff.mp (le_max_left _ _))
              (halinClosureOnFin_le_iff.mp (le_max_right _ _))))
        omega
      · have hallR : ∀ w : Fin l ⊕ Fin 1, (B w ∩ R).Nonempty := by
          rintro (j | w)
          · rcases cliqueSum_minor_edge_sides g₁ g₂ hB (join_adj_inl_inr j (0 : Fin 1)) with
              ⟨_, hApL⟩ | ⟨hjR, _⟩
            · exact (hApexL hApL).elim
            · exact hjR
          · rwa [Subsingleton.elim w 0]
        exact ih₂ ((isMinor_iff _ _).mpr ⟨_,
          IsMinorModel.preimage_of_clique_boundary (cliqueSumInrEmbedding g₁ g₂)
            (isClique_hSumSep_cliqueSum g₁ g₂) (cliqueSum_bnd_right g₁ g₂) hB hallR⟩)
    · have hallL : ∀ w : Fin l ⊕ Fin 1, (B w ∩ L).Nonempty := by
        rintro (j | w)
        · rcases cliqueSum_minor_edge_sides g₁ g₂ hB (join_adj_inl_inr j (0 : Fin 1)) with
            ⟨hjL, _⟩ | ⟨_, hApR⟩
          · exact hjL
          · exact (hApexR hApR).elim
        · rw [Subsingleton.elim w 0]
          obtain ⟨c, hc⟩ := hB.nonempty (Sum.inr 0)
          rcases exists_amalgInl_or_amalgInr c with ⟨x, rfl⟩ | ⟨y, rfl⟩
          · exact ⟨amalgInl g₁ g₂ x, hc, x, cliqueSumInlEmbedding_apply g₁ g₂ x⟩
          · exact (hApexR ⟨amalgInr g₁ g₂ y, hc, y, cliqueSumInrEmbedding_apply g₁ g₂ y⟩).elim
      exact ih₁ ((isMinor_iff _ _).mpr ⟨_,
        IsMinorModel.preimage_of_clique_boundary (cliqueSumInlEmbedding g₁ g₂)
          (isClique_hSumSep_cliqueSum g₁ g₂) (cliqueSum_bnd_left g₁ g₂) hB hallL⟩)

/-- **Greatest lower Halin S-function** (`halinClosure`) below any graph invariant `P` on `Fin n`
satisfying vanishing on `Fin 0`, minor isotonicity, and unit apex increment. -/
noncomputable def halinClosure (P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ)
    (h0 : ∀ G : SimpleGraph (Fin 0), P 0 G = 0)
    (hmono : ∀ {a b : ℕ} {H : SimpleGraph (Fin a)} {G : SimpleGraph (Fin b)},
      IsMinor H G → P a H ≤ P b G)
    (hapex : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) {G' : SimpleGraph (Fin (n + 1))},
      (G' ≃g G.join (completeGraph (Fin 1))) → P (n + 1) G' = 1 + P n G) :
    HalinSFunction where
  onFin := halinClosureOnFin P
  onFin_zero G :=
    Nat.eq_zero_of_le_zero (halinClosureOnFin_le_iff.mpr (.base (h0 G).le))
  mono_isMinor h :=
    halinClosureOnFin_le_iff.mpr
      ((boundedAchievable_halinClosureOnFin P _ _).of_isMinor hmono h)
  onFin_apex {n} G {G'} he :=
    le_antisymm
      (halinClosureOnFin_le_iff.mpr
        (boundedAchievable_apex_upper hapex (boundedAchievable_halinClosureOnFin P n G) he))
      (halinClosureOnFin_apex_lower_aux hmono hapex
        (boundedAchievable_halinClosureOnFin P (n + 1) G') (isMinor_of_iso he.symm))
  onFin_cliqueSum {k n₁ n₂ m G₁ G₂} g₁ g₂ {G} he := by
    refine le_antisymm ?_ (max_le ?_ ?_)
    · exact halinClosureOnFin_le_iff.mpr (.cliqueSum g₁ g₂ he
        (halinClosureOnFin_le_iff.mp (le_max_left _ _))
        (halinClosureOnFin_le_iff.mp (le_max_right _ _)))
    · have hmin₁ : IsMinor G₁ G := (isMinor_left_cliqueSum g₁ g₂).trans (isMinor_of_iso he.symm)
      exact halinClosureOnFin_le_iff.mpr
        ((boundedAchievable_halinClosureOnFin P m G).of_isMinor hmono hmin₁)
    · have hmin₂ : IsMinor G₂ G := (isMinor_right_cliqueSum g₁ g₂).trans (isMinor_of_iso he.symm)
      exact halinClosureOnFin_le_iff.mpr
        ((boundedAchievable_halinClosureOnFin P m G).of_isMinor hmono hmin₂)

@[simp]
theorem halinClosure_onFin (P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ)
    (h0 hmono hapex) (n : ℕ) (G : SimpleGraph (Fin n)) :
    (halinClosure P h0 hmono hapex).onFin n G = halinClosureOnFin P n G := by rfl

/-- Universal greatest-lower-bound property of `PaperLib.SimpleGraph.halinClosure`: a Halin
S-function `f` is bounded above by `halinClosure P h0 hmono hapex` if and only if
`f.onFin n G ≤ P n G` for all `n` and `G`. -/
theorem le_halinClosure_iff {P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ}
    {h0 : ∀ G : SimpleGraph (Fin 0), P 0 G = 0}
    {hmono : ∀ {a b : ℕ} {H : SimpleGraph (Fin a)} {G : SimpleGraph (Fin b)},
      IsMinor H G → P a H ≤ P b G}
    {hapex : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) {G' : SimpleGraph (Fin (n + 1))},
      (G' ≃g G.join (completeGraph (Fin 1))) → P (n + 1) G' = 1 + P n G}
    {f : HalinSFunction} :
    f ≤ halinClosure P h0 hmono hapex ↔ ∀ n (G : SimpleGraph (Fin n)), f.onFin n G ≤ P n G := by
  refine ⟨fun h n G ↦ (h n G).trans (halinClosureOnFin_le_iff.mpr (.base le_rfl)),
    fun hf ↦ ?_⟩
  have haux : ∀ {n m : ℕ} {G : SimpleGraph (Fin n)},
      BoundedAchievable P n G m → f.onFin n G ≤ m := by
    intro n m G hBA
    induction hBA with
    | base hPm => exact (hf _ _).trans hPm
    | mono_le hle _ ih => exact (f.mono_isMinor (IsMinor.of_le hle)).trans ih
    | cliqueSum g₁ g₂ he _ _ ih₁ ih₂ => exact (f.onFin_cliqueSum g₁ g₂ he).trans_le (max_le ih₁ ih₂)
  exact fun n G ↦ haux (boundedAchievable_halinClosureOnFin P n G)

/-- The binary meet `f₁ ⊓ f₂` of any two Halin S-functions equals the `halinClosure` of their
pointwise `min` on `Fin n`. -/
theorem HalinSFunction.inf_eq_halinClosure (f₁ f₂ : HalinSFunction) :
    f₁ ⊓ f₂ = halinClosure (fun k H ↦ min (f₁.onFin k H) (f₂.onFin k H))
      (fun G ↦ by rw [f₁.onFin_zero, f₂.onFin_zero, min_self])
      (fun h ↦ min_le_min (f₁.mono_isMinor h) (f₂.mono_isMinor h))
      (fun {_} G {_} he ↦ by
        rw [f₁.onFin_apex G he, f₂.onFin_apex G he]
        omega) := by
  refine le_antisymm ?_ ?_
  · rw [le_halinClosure_iff]
    exact fun k H ↦ le_min (inf_le_left (a := f₁) (b := f₂) k H)
      (inf_le_right (a := f₁) (b := f₂) k H)
  · refine le_inf (fun k H ↦ ?_) (fun k H ↦ ?_)
    · exact (halinClosureOnFin_le_iff.mpr (.base le_rfl)).trans (min_le_left _ _)
    · exact (halinClosureOnFin_le_iff.mpr (.base le_rfl)).trans (min_le_right _ _)

/-- Constructive characterization of `(f₁ ⊓ f₂).onFin n G ≤ m` via `BoundedAchievable`. -/
theorem HalinSFunction.inf_onFin_le_iff {f₁ f₂ : HalinSFunction}
    {n m : ℕ} {G : SimpleGraph (Fin n)} :
    (f₁ ⊓ f₂).onFin n G ≤ m ↔
      BoundedAchievable (fun k H ↦ min (f₁.onFin k H) (f₂.onFin k H)) n G m := by
  rw [inf_eq_halinClosure f₁ f₂, halinClosure_onFin, halinClosureOnFin_le_iff]

/-- Constructive characterization of `(f₁ ⊓ f₂).eval G ≤ m` on any finite graph `G`. -/
theorem HalinSFunction.inf_eval_le_iff {f₁ f₂ : HalinSFunction} {V : Type*} [Finite V]
    {G : SimpleGraph V} {m : ℕ} :
    (f₁ ⊓ f₂).eval G ≤ m ↔
      BoundedAchievable (fun k H ↦ min (f₁.onFin k H) (f₂.onFin k H))
        (Nat.card V) (G.map (Finite.equivFin V)) m := by
  rw [HalinSFunction.eval_def, inf_onFin_le_iff]

/-- On any `(k - 1)`-unbreakable finite graph `H` of order `> k`, `k + 1 ≤ f₁.eval H` and
`k + 1 ≤ f₂.eval H` imply `k + 1 ≤ (f₁ ⊓ f₂).eval H`. -/
theorem HalinSFunction.add_one_le_inf_eval_of_unbreakable {f₁ f₂ : HalinSFunction}
    {V : Type*} [Finite V] {H : SimpleGraph V} {k : ℕ} (hcard : k < Nat.card V)
    (hunb : ∀ A : Set V, A.ncard ≤ k - 1 →
      ∀ u (hu : u ∈ Aᶜ) v (hv : v ∈ Aᶜ),
        (H.induce Aᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
    (hf₁ : k + 1 ≤ f₁.eval H) (hf₂ : k + 1 ≤ f₂.eval H) :
    k + 1 ≤ (f₁ ⊓ f₂).eval H := by
  by_contra! hlt
  have hBA : BoundedAchievable (fun n B ↦ min (f₁.onFin n B) (f₂.onFin n B))
      (Nat.card V) (H.map (Finite.equivFin V)) k :=
    HalinSFunction.inf_eval_le_iff.mp (by omega)
  refine not_boundedAchievable_of_unbreakable
    (fun h ↦ min_le_min (f₁.mono_isMinor h) (f₂.mono_isMinor h))
    (fun n B hmin hK ↦ ?_) hcard hunb (fun m B hmin hHB ↦ ?_) hBA
  · have hhad : k + 1 ≤ B.hadwigerNum := le_hadwigerNum_iff.mpr hK
    have h1 : B.hadwigerNum ≤ f₁.onFin n B := by
      rw [← f₁.eval_fin]
      exact hadwigerNum_le_eval f₁ B
    have h2 : B.hadwigerNum ≤ f₂.onFin n B := by
      rw [← f₂.eval_fin]
      exact hadwigerNum_le_eval f₂ B
    omega
  · have h1 : f₁.eval H ≤ f₁.onFin m B := by
      rw [← f₁.eval_fin]
      exact f₁.eval_mono_isMinor hHB
    have h2 : f₂.eval H ≤ f₂.onFin m B := by
      rw [← f₂.eval_fin]
      exact f₂.eval_mono_isMinor hHB
    omega

end HalinClosure

/-! ### 2. Threshold Halin S-functions and unbreakable evaluation bounds -/

section ThresholdSFunction

/-- Threshold predicate `ThresholdPred Q k n H m`: either `n ≤ m`, or for some `t : ℕ` with
`k ≤ m + t` the apex join `H ⋆ K_t` is a minor of `Q ⋆ K_{m + t - k}`. -/
def ThresholdPred {W : Type*} (Q : SimpleGraph W) (k n : ℕ)
    (H : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  n ≤ m ∨ ∃ t : ℕ, k ≤ m + t ∧
    IsMinor (H.join (completeGraph (Fin t))) (Q.join (completeGraph (Fin (m + t - k))))

/-- Semantic characterization of `PaperLib.SimpleGraph.ThresholdPred`. -/
theorem thresholdPred_iff {W : Type*} {Q : SimpleGraph W} {k n m : ℕ}
    {H : SimpleGraph (Fin n)} :
    ThresholdPred Q k n H m ↔
      n ≤ m ∨ ∃ t : ℕ, k ≤ m + t ∧
        IsMinor (H.join (completeGraph (Fin t))) (Q.join (completeGraph (Fin (m + t - k)))) :=
  Iff.rfl

/-- Canonical `Fin n` seed invariant `thresholdSeed Q k n H` defined as the least `m` satisfying
`ThresholdPred Q k n H m`. -/
noncomputable def thresholdSeed {W : Type*} (Q : SimpleGraph W) (k n : ℕ)
    (H : SimpleGraph (Fin n)) : ℕ :=
  sInf {m : ℕ | ThresholdPred Q k n H m}

private lemma connected_singleton {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected :=
  { preconnected := fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a
    nonempty := ⟨⟨x, rfl⟩⟩ }

private lemma isMinor_join_right {V₁ V₂ U : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (hmin : IsMinor H₁ H₂) (K : SimpleGraph U) : IsMinor (H₁.join K) (H₂.join K) := by
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
  let B' : V₁ ⊕ U → Set (V₂ ⊕ U) :=
    Sum.elim (fun v ↦ Sum.inl '' B v) (fun u ↦ {Sum.inr u})
  refine (isMinor_iff _ _).mpr ⟨B', (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (v | u)
    · exact (hB.nonempty v).image Sum.inl
    · exact Set.singleton_nonempty _
  · rintro (v | u)
    · let emb := (Embedding.joinInl (G := H₂) (H := K)).comp (Embedding.induce (B v))
      have heq : Set.range emb = B' (Sum.inl v) := by
        ext x
        simp [emb, B']
      rw [← heq]
      exact emb.isoInduceRange.symm.connected_iff.mpr (hB.connected v)
    · exact connected_singleton _ (Sum.inr u)
  · rintro (v₁ | u₁) (v₂ | u₂) hne
    · exact Set.disjoint_image_of_injective Sum.inl_injective
        (hB.disjoint fun h ↦ hne (congrArg Sum.inl h))
    · simp [B']
    · simp [B']
    · exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg Sum.inr (Sum.inr.inj h))
  · rintro (v₁ | u₁) (v₂ | u₂) hadj
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (join_adj_inl.mp hadj)
      exact ⟨Sum.inl x, ⟨x, hx, rfl⟩, Sum.inl y, ⟨y, hy, rfl⟩, join_adj_inl.mpr hxy⟩
    · obtain ⟨x, hx⟩ := hB.nonempty v₁
      exact ⟨Sum.inl x, ⟨x, hx, rfl⟩, Sum.inr u₂, rfl, join_adj_inl_inr x u₂⟩
    · obtain ⟨x, hx⟩ := hB.nonempty v₂
      exact ⟨Sum.inr u₁, rfl, Sum.inl x, ⟨x, hx, rfl⟩, join_adj_inr_inl u₁ x⟩
    · exact ⟨Sum.inr u₁, rfl, Sum.inr u₂, rfl, join_adj_inr.mpr (join_adj_inr.mp hadj)⟩

private lemma isMinor_join_left {V U₁ U₂ : Type*} (G : SimpleGraph V)
    {K₁ : SimpleGraph U₁} {K₂ : SimpleGraph U₂} (hmin : IsMinor K₁ K₂) :
    IsMinor (G.join K₁) (G.join K₂) :=
  ((Iso.joinComm : G.join K₁ ≃g K₁.join G).isMinor_congr_left).mpr
    (((Iso.joinComm : G.join K₂ ≃g K₂.join G).isMinor_congr_right).mpr
      (isMinor_join_right hmin G))

private lemma hadwigerNum_join_completeGraph_fin {V : Type*} [Finite V]
    (G : SimpleGraph V) (t : ℕ) :
    (G.join (completeGraph (Fin t))).hadwigerNum = t + G.hadwigerNum := by
  induction t with
  | zero =>
    have e0 : G.join (completeGraph (Fin 0)) ≃g G :=
      { toEquiv :=
          { toFun := fun | .inl u => u | .inr w => w.elim0
            invFun := Sum.inl
            left_inv := fun | .inl _ => rfl | .inr w => w.elim0
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := fun {a b} ↦ match a, b with
          | .inl _, .inl _ => by simp
          | .inl _, .inr z => z.elim0
          | .inr w, _ => w.elim0 }
    simpa using e0.hadwigerNum_eq
  | succ t ih =>
    have eAss : G.join (completeGraph (Fin (t + 1))) ≃g
        (G.join (completeGraph (Fin t))).join (completeGraph (Fin 1)) :=
      (Iso.joinCongr Iso.refl (isoCompleteGraphFinSuccJoin t)).trans Iso.joinAssoc.symm
    rw [eAss.hadwigerNum_eq, hadwigerNum_apex, ih]
    omega

private lemma ThresholdPred.mono_bound {W : Type*} {Q : SimpleGraph W} {k n m m' : ℕ}
    {H : SimpleGraph (Fin n)} (hm : m ≤ m') (h : ThresholdPred Q k n H m) :
    ThresholdPred Q k n H m' := by
  rcases h with hnm | ⟨t, hk, hmin⟩
  · exact Or.inl (hnm.trans hm)
  · have hcast : IsMinor (completeGraph (Fin (m + t - k)))
        (completeGraph (Fin (m' + t - k))) :=
      IsMinor.of_injective_of_adj (Fin.castLE_injective (by omega))
        fun _ _ hadj ↦ (Fin.castLE_injective (by omega)).ne hadj
    exact Or.inr ⟨t, by omega, hmin.trans (isMinor_join_left Q hcast)⟩

/-- `PaperLib.SimpleGraph.thresholdSeed` attains its infimum inside
`PaperLib.SimpleGraph.ThresholdPred`. -/
theorem thresholdPred_thresholdSeed {W : Type*} (Q : SimpleGraph W) (k n : ℕ)
    (H : SimpleGraph (Fin n)) :
    ThresholdPred Q k n H (thresholdSeed Q k n H) :=
  Nat.sInf_mem (s := {m : ℕ | ThresholdPred Q k n H m}) ⟨n, Or.inl le_rfl⟩

/-- `thresholdSeed Q k n H ≤ m` holds if and only if `ThresholdPred Q k n H m`. -/
@[simp]
theorem thresholdSeed_le_iff {W : Type*} {Q : SimpleGraph W} {k n m : ℕ}
    {H : SimpleGraph (Fin n)} :
    thresholdSeed Q k n H ≤ m ↔ ThresholdPred Q k n H m :=
  ⟨fun h ↦ (thresholdPred_thresholdSeed Q k n H).mono_bound h, fun h ↦ Nat.sInf_le h⟩

private lemma thresholdSeed_zero {W : Type*} (Q : SimpleGraph W) (k : ℕ)
    (G : SimpleGraph (Fin 0)) : thresholdSeed Q k 0 G = 0 :=
  Nat.eq_zero_of_le_zero (thresholdSeed_le_iff.mpr (Or.inl le_rfl))

private lemma thresholdSeed_mono_isMinor {W : Type*} (Q : SimpleGraph W) (k : ℕ)
    {a b : ℕ} {H₁ : SimpleGraph (Fin a)} {H₂ : SimpleGraph (Fin b)} (hmin : IsMinor H₁ H₂) :
    thresholdSeed Q k a H₁ ≤ thresholdSeed Q k b H₂ := by
  rw [thresholdSeed_le_iff]
  rcases thresholdPred_thresholdSeed Q k b H₂ with hbm | ⟨t, hk, hjoin⟩
  · have hab : a ≤ b := by simpa using hmin.card_le
    exact Or.inl (hab.trans hbm)
  · exact Or.inr ⟨t, hk, (isMinor_join_right hmin _).trans hjoin⟩

private lemma thresholdSeed_apex {W : Type*} [Finite W] {Q : SimpleGraph W} {k : ℕ}
    (hQ : Q.hadwigerNum ≤ k) {n : ℕ} (G : SimpleGraph (Fin n))
    {G' : SimpleGraph (Fin (n + 1))} (he : G' ≃g G.join (completeGraph (Fin 1))) :
    thresholdSeed Q k (n + 1) G' = 1 + thresholdSeed Q k n G := by
  refine le_antisymm ?_ ?_
  · rw [thresholdSeed_le_iff]
    rcases thresholdPred_thresholdSeed Q k n G with hnm | ⟨t, hk, hjoin⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨t, by omega, ?_⟩
      have eL : G'.join (completeGraph (Fin t)) ≃g
          (G.join (completeGraph (Fin t))).join (completeGraph (Fin 1)) :=
        (Iso.joinCongr he Iso.refl).trans
          (Iso.joinAssoc.trans ((Iso.joinCongr Iso.refl Iso.joinComm).trans Iso.joinAssoc.symm))
      have heq_idx : (1 + thresholdSeed Q k n G) + t - k =
          (thresholdSeed Q k n G + t - k) + 1 := by omega
      have eR : (Q.join (completeGraph (Fin (thresholdSeed Q k n G + t - k)))).join
          (completeGraph (Fin 1)) ≃g
          Q.join (completeGraph (Fin ((1 + thresholdSeed Q k n G) + t - k))) :=
        Iso.joinAssoc.trans (Iso.joinCongr Iso.refl
          ((isoCompleteGraphFinSuccJoin _).symm.trans (Iso.completeGraph (finCongr heq_idx.symm))))
      exact (eL.isMinor_congr_left).mpr
        ((eR.isMinor_congr_right).mp (isMinor_join_right hjoin (completeGraph (Fin 1))))
  · cases hM : thresholdSeed Q k (n + 1) G' with
    | zero =>
      have hpred := hM ▸ thresholdPred_thresholdSeed Q k (n + 1) G'
      rcases hpred with h0 | ⟨t, hk, hjoin⟩
      · omega
      · have hG'1 : 1 ≤ G'.hadwigerNum := le_hadwigerNum_iff.mpr
          ((hasCliqueMinor_iff _ _).mpr
            (IsMinor.of_injective_of_adj (f := fun _ : Fin 1 ↦ (0 : Fin (n + 1)))
              (fun a b _ ↦ Subsingleton.elim a b)
              fun a b h ↦ (h (Subsingleton.elim a b)).elim))
        have hle := hjoin.hadwigerNum_le
        rw [hadwigerNum_join_completeGraph_fin, hadwigerNum_join_completeGraph_fin] at hle
        omega
    | succ m =>
      suffices thresholdSeed Q k n G ≤ m by omega
      rw [thresholdSeed_le_iff]
      have hpred := hM ▸ thresholdPred_thresholdSeed Q k (n + 1) G'
      rcases hpred with hm | ⟨t, hk, hjoin⟩
      · exact Or.inl (by omega)
      · refine Or.inr ⟨t + 1, by omega, ?_⟩
        have eL : G.join (completeGraph (Fin (t + 1))) ≃g G'.join (completeGraph (Fin t)) :=
          (Iso.joinCongr Iso.refl
            ((isoCompleteGraphFinSuccJoin t).trans Iso.joinComm)).trans
            (Iso.joinAssoc.symm.trans (Iso.joinCongr he.symm Iso.refl))
        have heq_idx : m + (t + 1) - k = (m + 1) + t - k := by omega
        have eR : Q.join (completeGraph (Fin ((m + 1) + t - k))) ≃g
            Q.join (completeGraph (Fin (m + (t + 1) - k))) :=
          Iso.joinCongr Iso.refl (Iso.completeGraph (finCongr heq_idx.symm))
        exact (eL.isMinor_congr_left).mpr ((eR.isMinor_congr_right).mp hjoin)

/-- **Threshold Halin S-function** associated to a finite graph `Q` with `Q.hadwigerNum ≤ k`. -/
noncomputable def thresholdSFunction {W : Type*} [Finite W] (Q : SimpleGraph W) (k : ℕ)
    (hQ : Q.hadwigerNum ≤ k) : HalinSFunction :=
  halinClosure (thresholdSeed Q k) (thresholdSeed_zero Q k)
    (fun h ↦ thresholdSeed_mono_isMinor Q k h)
    (fun {_} G {_} he ↦ thresholdSeed_apex hQ G he)

@[simp]
theorem thresholdSFunction_onFin {W : Type*} [Finite W] (Q : SimpleGraph W) (k : ℕ)
    (hQ : Q.hadwigerNum ≤ k) (n : ℕ) (G : SimpleGraph (Fin n)) :
    (thresholdSFunction Q k hQ).onFin n G = halinClosureOnFin (thresholdSeed Q k) n G := by rfl

/-- Evaluating `thresholdSFunction Q k hQ` on `Q` itself yields at most `k`. -/
theorem thresholdSFunction_eval_self_le {W : Type*} [Finite W] (Q : SimpleGraph W) (k : ℕ)
    (hQ : Q.hadwigerNum ≤ k) :
    (thresholdSFunction Q k hQ).eval Q ≤ k := by
  rw [HalinSFunction.eval_def, thresholdSFunction_onFin, halinClosureOnFin_le_iff]
  refine BoundedAchievable.base (thresholdSeed_le_iff.mpr (Or.inr ⟨0, by omega, ?_⟩))
  have heq : k + 0 - k = 0 := by omega
  have eIso : (Q.map (Finite.equivFin W)).join (completeGraph (Fin 0)) ≃g
      Q.join (completeGraph (Fin (k + 0 - k))) :=
    Iso.joinCongr (Iso.map (Finite.equivFin W) Q).symm
      (Iso.completeGraph (finCongr heq.symm))
  exact isMinor_of_iso eIso

/-- Specialization of `thresholdSeed Q k m B ≤ k`: either `m ≤ k` or `B ⋆ K_t ≼ Q ⋆ K_t` for some
`t : ℕ`. -/
theorem thresholdSeed_le_self_iff {W : Type*} (Q : SimpleGraph W)
    {k m : ℕ} {B : SimpleGraph (Fin m)} :
    thresholdSeed Q k m B ≤ k ↔
      m ≤ k ∨ ∃ t : ℕ,
        IsMinor (B.join (completeGraph (Fin t))) (Q.join (completeGraph (Fin t))) := by
  rw [thresholdSeed_le_iff, ThresholdPred]
  refine or_congr_right ⟨fun ⟨t, _, hmin⟩ ↦ ⟨t, ?_⟩, fun ⟨t, hmin⟩ ↦ ⟨t, by omega, ?_⟩⟩
  · have heq : k + t - k = t := by omega
    exact ((Iso.joinCongr Iso.refl (Iso.completeGraph (finCongr heq))).isMinor_congr_right).mp hmin
  · have heq : t = k + t - k := by omega
    exact ((Iso.joinCongr Iso.refl (Iso.completeGraph (finCongr heq))).isMinor_congr_right).mp hmin

/-- When `Q.hadwigerNum ≤ k`, no graph `B` with `thresholdSeed Q k m B ≤ k` has a
$K_{k+1}$-minor. -/
theorem not_hasCliqueMinor_add_one_of_thresholdSeed_le {W : Type*} [Finite W]
    {Q : SimpleGraph W} {k : ℕ} (hQ : Q.hadwigerNum ≤ k)
    {m : ℕ} {B : SimpleGraph (Fin m)} (hB : thresholdSeed Q k m B ≤ k) :
    ¬ B.HasCliqueMinor (k + 1) := by
  intro hK
  rcases (thresholdSeed_le_self_iff Q).mp hB with hm | ⟨t, hmin⟩
  · have hle := hK.le_card
    rw [Fintype.card_fin] at hle
    omega
  · have hk1 : k + 1 ≤ B.hadwigerNum := le_hadwigerNum_iff.mpr hK
    have hle := hmin.hadwigerNum_le
    rw [hadwigerNum_join_completeGraph_fin, hadwigerNum_join_completeGraph_fin] at hle
    omega

/-- Any `(k - 1)`-unbreakable finite graph `H` of order `> k` such that `H ⋆ K_t` is never a minor
of `Q ⋆ K_t` satisfies `k + 1 ≤ (thresholdSFunction Q k hQ).eval H`. -/
theorem add_one_le_eval_thresholdSFunction {W V : Type*} [Finite W] [Finite V]
    {Q : SimpleGraph W} {k : ℕ} (hQ : Q.hadwigerNum ≤ k) {H : SimpleGraph V}
    (hcard : k < Nat.card V)
    (hunb : ∀ A : Set V, A.ncard ≤ k - 1 →
      ∀ u (hu : u ∈ Aᶜ) v (hv : v ∈ Aᶜ),
        (H.induce Aᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
    (hnoJoin : ∀ t : ℕ, ¬ IsMinor (H.join (completeGraph (Fin t)))
      (Q.join (completeGraph (Fin t)))) :
    k + 1 ≤ (thresholdSFunction Q k hQ).eval H := by
  by_contra! hlt
  have hBA : BoundedAchievable (thresholdSeed Q k)
      (Nat.card V) (H.map (Finite.equivFin V)) k := by
    rw [← halinClosureOnFin_le_iff, ← thresholdSFunction_onFin Q k hQ, ← HalinSFunction.eval_def]
    omega
  refine not_boundedAchievable_of_unbreakable
    (fun h ↦ thresholdSeed_mono_isMinor Q k h)
    (fun m B hPB ↦ not_hasCliqueMinor_add_one_of_thresholdSeed_le hQ hPB)
    hcard hunb (fun m B hPB hHB ↦ ?_) hBA
  rcases (thresholdSeed_le_self_iff Q).mp hPB with hm | ⟨t, hmin⟩
  · let _ : Fintype V := Fintype.ofFinite V
    have hle := hHB.card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle
    omega
  · exact hnoJoin t ((isMinor_join_right hHB _).trans hmin)

end ThresholdSFunction

end PaperLib.SimpleGraph
