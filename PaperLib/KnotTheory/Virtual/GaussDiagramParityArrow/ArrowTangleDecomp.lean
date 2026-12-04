module

public import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowPolynomialTangle
public import PaperLib.KnotTheory.Virtual.GaussParity.ArrowAlgebra
public import PaperLib.KnotTheory.Virtual.GaussParity.Reidemeister

import PaperLib.KnotTheory.Virtual.GaussParity.Linking
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Sort
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Computable Bipartite Evaluators and Diagram State-Sum Invariance

This module provides computable `List`-based bipartite loop and boundary evaluators
(`evalLoopSpec`, `evalIntSpec`, `retBdry_bdryWeight_of_spec`) proved equivalent to `loopTerm`,
`closedPart`, `retBdry`, and `bdryWeight`, along with the canonical `1`-component Gauss diagram
state-sum terms `arrowStateTerm` and their invariance under order-preserving reparametrization
and cyclic basepoint shift.

## Main declarations

* `KnotTheory.Virtual.orbitNodes`,
  `KnotTheory.Virtual.compNodes`,
  `KnotTheory.Virtual.canonReps`,
  `KnotTheory.Virtual.evalLoopSpec`,
  `KnotTheory.Virtual.evalIntSpec`.
* `KnotTheory.Virtual.loopTerm_eq_of_evalLoopSpec`,
  `KnotTheory.Virtual.closedPart_eq_of_evalIntSpec`,
  `KnotTheory.Virtual.retBdry_bdryWeight_of_spec`.
* `KnotTheory.Virtual.cycNext`,
  `KnotTheory.Virtual.cycNext_def`,
  `KnotTheory.Virtual.cycPrev`,
  `KnotTheory.Virtual.cycPrev_def`,
  `KnotTheory.Virtual.arrowAInv`,
  `KnotTheory.Virtual.diagramWrithe`,
  `KnotTheory.Virtual.endptPos`,
  `KnotTheory.Virtual.posEquiv`,
  `KnotTheory.Virtual.diagramBeta`,
  `KnotTheory.Virtual.diagramAlpha`,
  `KnotTheory.Virtual.diagramWeight`,
  `KnotTheory.Virtual.arrowStateTerm`.
* `KnotTheory.Virtual.reparamMemEquiv`,
  `KnotTheory.Virtual.reparamMemEquiv_coe_apply`,
  `KnotTheory.Virtual.arrowStateTerm_reparamDiagram`,
  `KnotTheory.Virtual.cyclicShiftMemEquiv`,
  `KnotTheory.Virtual.cyclicShiftMemEquiv_coe_apply`,
  `KnotTheory.Virtual.arrowStateTerm_cyclicBasepointShift`.

## Formalization notes

None.
-/

public section

namespace KnotTheory.Virtual

open PaperLib.KnotTheory.Virtual

/-! ### Part 1: Computable `Fin`-Based Loop and Boundary Evaluators -/

section ComputableEval

/-- Forward orbit list of `x : Fin n` under `φ`, deduplicated. -/
@[expose] def orbitNodes {n : ℕ} (φ : Fin n → Fin n) (x : Fin n) : List (Fin n) :=
  ((List.range n).map fun k ↦ φ^[k] x).dedup

/-- Connected component list of `x : Fin n` under bipartite maps `(fα, fβ)`. -/
@[expose] def compNodes {n : ℕ} (fα fβ : Fin n → Fin n) (x : Fin n) : List (Fin n) :=
  (orbitNodes (fα ∘ fβ) x ++ orbitNodes (fα ∘ fβ) (fβ x)).dedup

/-- Canonical minimum representatives of connected components of `(fα, fβ)` on `Fin n`. -/
@[expose] def canonReps {n : ℕ} (fα fβ : Fin n → Fin n) : List (Fin n) :=
  (List.finRange n).filter fun x ↦ (compNodes fα fβ x).all fun y ↦ x ≤ y

/-- Computable list of half-cusp indices `c(K) / 2` across all components of `(fα, fβ, w)`. -/
@[expose] def evalLoopSpec {n : ℕ} (fα fβ : Fin n → Fin n) (w : Fin n → ℤ) : List ℕ :=
  (canonReps fα fβ).map fun x ↦ ((orbitNodes (fα ∘ fβ) x).map w).sum.natAbs / 2

/-- Computable list of half-cusp indices `c(K) / 2` across interior components disjoint from
`isBdry`. -/
@[expose] def evalIntSpec {n : ℕ} (fα fβ : Fin n → Fin n) (isBdry : Fin n → Bool)
    (w : Fin n → ℤ) : List ℕ :=
  ((canonReps fα fβ).filter fun x ↦ (compNodes fα fβ x).all fun y ↦ !isBdry y).map fun x ↦
    ((orbitNodes (fα ∘ fβ) x).map w).sum.natAbs / 2

private lemma toFinset_orbitNodes {n : ℕ} (α β : Equiv.Perm (Fin n)) (fα fβ : Fin n → Fin n)
    (hα_fun : ∀ x, α x = fα x) (hβ_fun : ∀ x, β x = fβ x) (x : Fin n) :
    (orbitNodes (fα ∘ fβ) x).toFinset = permOrbit (α * β) x := by
  have hcomp : ∀ k : ℕ, (fα ∘ fβ)^[k] x = ((α * β) ^ k) x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.comp_apply, ← hβ_fun, ← hα_fun, pow_succ',
        Equiv.Perm.mul_apply]; rfl
  unfold orbitNodes
  rw [List.toFinset_dedup, permOrbit_def, Fintype.card_fin]
  ext u
  simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨k, hk, hku⟩ ↦ ⟨k, hk, hcomp k ▸ hku⟩, fun ⟨k, hk, hku⟩ ↦ ⟨k, hk,
    (hcomp k).symm ▸ hku⟩⟩

private lemma toFinset_compNodes {n : ℕ} (α β : Equiv.Perm (Fin n)) (fα fβ : Fin n → Fin n)
    (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    (hα_fun : ∀ x, α x = fα x) (hβ_fun : ∀ x, β x = fβ x) (x : Fin n) :
    (compNodes fα fβ x).toFinset = compSet α β x := by
  unfold compNodes
  rw [List.toFinset_dedup, List.toFinset_append, toFinset_orbitNodes α β fα fβ hα_fun hβ_fun,
    toFinset_orbitNodes α β fα fβ hα_fun hβ_fun, ← hβ_fun]
  ext y
  rw [Finset.mem_union, ← mem_compSet_iff hα hβ]

private lemma mem_canonReps_iff {n : ℕ} (α β : Equiv.Perm (Fin n)) (fα fβ : Fin n → Fin n)
    (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    (hα_fun : ∀ x, α x = fα x) (hβ_fun : ∀ x, β x = fβ x) (x : Fin n) :
    x ∈ canonReps fα fβ ↔ ∀ y ∈ compSet α β x, x ≤ y := by
  unfold canonReps
  rw [List.mem_filter, List.all_eq_true]
  simp only [List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · intro h y hy
    rw [← toFinset_compNodes α β fα fβ hα hβ hα_fun hβ_fun, List.mem_toFinset] at hy
    exact h y hy
  · intro h y hy
    apply h
    rw [← toFinset_compNodes α β fα fβ hα hβ hα_fun hβ_fun, List.mem_toFinset]
    exact hy

private lemma nodup_canonReps {n : ℕ} (fα fβ : Fin n → Fin n) :
    (canonReps fα fβ).Nodup :=
  (List.nodup_finRange n).filter _

private lemma compSet_injOn_canonReps {n : ℕ} (α β : Equiv.Perm (Fin n)) (fα fβ : Fin n → Fin n)
    (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    (hα_fun : ∀ x, α x = fα x) (hβ_fun : ∀ x, β x = fβ x) :
    Set.InjOn (compSet α β) (canonReps fα fβ).toFinset := by
  intro x hx y hy heq
  rw [Finset.mem_coe, List.mem_toFinset, mem_canonReps_iff α β fα fβ hα hβ hα_fun hβ_fun] at hx hy
  have hyx : y ≤ x := hy x (heq ▸ mem_compSet_self α β x)
  have hxy : x ≤ y := hx y (heq.symm ▸ mem_compSet_self α β y)
  exact le_antisymm hxy hyx

private lemma image_canonReps_eq_loopComps {n : ℕ} (α β : Equiv.Perm (Fin n))
    (fα fβ : Fin n → Fin n) (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    (hα_fun : ∀ x, α x = fα x) (hβ_fun : ∀ x, β x = fβ x) :
    (canonReps fα fβ).toFinset.image (compSet α β) = loopComps α β := by
  rw [loopComps_def]
  ext K
  simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨u, rfl⟩
    have hne : (compSet α β u).Nonempty := ⟨u, mem_compSet_self α β u⟩
    let m := (compSet α β u).min' hne
    have hm_mem : m ∈ compSet α β u := Finset.min'_mem _ hne
    have hcomp_eq : compSet α β m = compSet α β u := compSet_eq_of_mem hα hβ hm_mem
    refine ⟨m, (mem_canonReps_iff α β fα fβ hα hβ hα_fun hβ_fun m).mpr ?_, hcomp_eq⟩
    intro y hy
    rw [hcomp_eq] at hy
    exact Finset.min'_le _ y hy

/-- Evaluates `loopTerm α β w` via the computable list specification `evalLoopSpec fα fβ w`. -/
lemma loopTerm_eq_of_evalLoopSpec {n : ℕ} {α β : Equiv.Perm (Fin n)} {fα fβ : Fin n → Fin n}
    (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    (hα_fun : ∀ x, α x = fα x) (hβ_fun : ∀ x, β x = fβ x)
    {w : Fin n → ℤ} (hw : ∀ x, w (α x) = -w x) :
    loopTerm α β w =
      MvPolynomial.C (arrowLoopVal ^ ((evalLoopSpec fα fβ w).length - 1)) *
        ((evalLoopSpec fα fβ w).map arrowVar).prod := by
  have himg := image_canonReps_eq_loopComps α β fα fβ hα hβ hα_fun hβ_fun
  have hinj := compSet_injOn_canonReps α β fα fβ hα hβ hα_fun hβ_fun
  have hnodup := nodup_canonReps fα fβ
  have hcard : (loopComps α β).card = (evalLoopSpec fα fβ w).length := by
    rw [← himg, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup]
    simp [evalLoopSpec]
  have hprod : (∏ K ∈ loopComps α β, arrowVar (loopCuspAbs α β w K / 2)) =
      ((evalLoopSpec fα fβ w).map arrowVar).prod := by
    rw [← himg, Finset.prod_image (fun a ha b hb h ↦ hinj ha hb h)]
    rw [List.prod_toFinset _ hnodup]
    simp only [evalLoopSpec, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ ↦ ?_
    rw [loopCuspAbs_compSet hα hβ hw x,
      ← toFinset_orbitNodes α β fα fβ hα_fun hβ_fun x]
    change arrowVar (((orbitNodes (fα ∘ fβ) x).toFinset.sum w).natAbs / 2) = _
    unfold orbitNodes
    rw [List.sum_toFinset w (List.nodup_dedup _)]
    rfl
  rw [loopTerm_def, hcard, hprod]

/-- Evaluates `closedPart α β w` across `e : V ⊕ B ≃ Fin n` via `evalIntSpec`. -/
lemma closedPart_eq_of_evalIntSpec {V B : Type*} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] {n : ℕ} (e : V ⊕ B ≃ Fin n)
    {α : Equiv.Perm (V ⊕ B)} {β : Equiv.Perm V}
    (hα : ∀ z, α (α z) = z) (hβ : ∀ v, β (β v) = v)
    {w : V → ℤ} (hw : ∀ z, Sum.elim w (0 : B → ℤ) (α z) = -Sum.elim w (0 : B → ℤ) z)
    {fα fβ : Fin n → Fin n} {isBdry : Fin n → Bool} {wf : Fin n → ℤ}
    (hα_fun : ∀ x, e (α (e.symm x)) = fα x)
    (hβ_fun : ∀ x, e (Equiv.sumCongr β 1 (e.symm x)) = fβ x)
    (hisBdry : ∀ x, isBdry x = true ↔ ∃ b : B, e.symm x = Sum.inr b)
    (hwf : ∀ x, wf x = Sum.elim w (0 : B → ℤ) (e.symm x)) :
    closedPart α β w =
      MvPolynomial.C (arrowLoopVal ^ (evalIntSpec fα fβ isBdry wf).length) *
        ((evalIntSpec fα fβ isBdry wf).map arrowVar).prod := by
  let β_ext : Equiv.Perm (V ⊕ B) := Equiv.sumCongr β 1
  have hβ_ext : ∀ z, β_ext (β_ext z) = z := by rintro (v | b) <;> simp [β_ext, hβ]
  let αF : Equiv.Perm (Fin n) := e.symm.trans (α.trans e)
  let βF : Equiv.Perm (Fin n) := e.symm.trans (β_ext.trans e)
  have hαF : ∀ x, αF (αF x) = x := fun x ↦ by simp [αF, hα]
  have hβF : ∀ x, βF (βF x) = x := fun x ↦ by
    simp only [βF, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [hβ_ext, e.apply_symm_apply]
  have hαF_fun : ∀ x, αF x = fα x := fun x ↦ hα_fun x
  have hβF_fun : ∀ x, βF x = fβ x := fun x ↦ hβ_fun x
  have hwf_inv : ∀ x, wf (αF x) = -wf x := fun x ↦ by
    simp only [αF, Equiv.trans_apply, Equiv.symm_apply_apply, hwf]
    exact hw (e.symm x)
  have he_orb (z : V ⊕ B) :
      permOrbit (αF * βF) (e z) = (permOrbit (α * β_ext) z).image e := by
    have hpow : ∀ k : ℕ, ((αF * βF) ^ k) (e z) = e (((α * β_ext) ^ k) z) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        simp [αF, βF]
    ext y
    simp only [permOrbit_def, Fintype.card_fin, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [hpow k]
      refine ⟨((α * β_ext) ^ k) z, ⟨k, ?_, rfl⟩, rfl⟩
      simpa [Fintype.card_congr e] using hk
    · rintro ⟨w', ⟨k, hk, hkw⟩, rfl⟩
      refine ⟨k, ?_, by rw [hpow k, hkw]⟩
      simpa [Fintype.card_congr e] using hk
  have he_comp (z : V ⊕ B) : compSet αF βF (e z) = (compSet α β_ext z).image e := by
    rw [compSet_def, compSet_def, he_orb, Finset.image_union, Finset.image_image,
      Finset.image_image]
    congr 1
    have hβ_im : (permOrbit (α * β_ext) z).image (⇑βF ∘ ⇑e) =
        (permOrbit (α * β_ext) z).image (⇑e ∘ ⇑β_ext) :=
      Finset.image_congr fun u _ ↦ by simp [βF]
    rw [hβ_im, ← Finset.image_image]
  let reps := (canonReps fα fβ).filter fun x ↦ (compNodes fα fβ x).all fun y ↦ !isBdry y
  have hreps_nodup : reps.Nodup := (nodup_canonReps fα fβ).filter _
  have himg_int : reps.toFinset.image (fun x ↦ (compSet αF βF x).image e.symm) = intComps α β := by
    rw [intComps_def, loopComps_def]
    ext K
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      List.mem_toFinset, reps, List.mem_filter, List.all_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨x, ⟨_, hx_bdry⟩, rfl⟩
      refine ⟨⟨e.symm x, ?_⟩, fun b hb ↦ ?_⟩
      · rw [show compSet αF βF x = compSet αF βF (e (e.symm x)) by rw [e.apply_symm_apply],
          he_comp, Finset.image_image]
        simp [β_ext]
      · rw [Finset.mem_image] at hb
        rcases hb with ⟨y, hy, hy_eq⟩
        rw [← toFinset_compNodes αF βF fα fβ hαF hβF hαF_fun hβF_fun, List.mem_toFinset] at hy
        have hfalse := hx_bdry y hy
        have htrue : isBdry y = true := (hisBdry y).mpr ⟨b, hy_eq⟩
        rw [htrue] at hfalse
        cases hfalse
    · rintro ⟨⟨z, rfl⟩, hno⟩
      have hne : (compSet αF βF (e z)).Nonempty := ⟨e z, mem_compSet_self αF βF (e z)⟩
      let m := (compSet αF βF (e z)).min' hne
      have hm_mem : m ∈ compSet αF βF (e z) := Finset.min'_mem _ hne
      have hm_eq : compSet αF βF m = compSet αF βF (e z) := compSet_eq_of_mem hαF hβF hm_mem
      refine ⟨m, ⟨(mem_canonReps_iff αF βF fα fβ hαF hβF hαF_fun hβF_fun m).mpr ?_,
          fun y hy ↦ ?_⟩, ?_⟩
      · intro y hy
        rw [hm_eq] at hy
        exact Finset.min'_le _ y hy
      · rw [← List.mem_toFinset, toFinset_compNodes αF βF fα fβ hαF hβF hαF_fun hβF_fun,
          hm_eq, he_comp z, Finset.mem_image] at hy
        rcases hy with ⟨z', hz', rfl⟩
        by_contra hb
        have hbt : isBdry (e z') = true := by cases h : isBdry (e z') <;> simp_all
        rcases (hisBdry (e z')).mp hbt with ⟨b, hb'⟩
        rw [e.symm_apply_apply] at hb'
        exact hno b (hb' ▸ hz')
      · rw [hm_eq, he_comp z, Finset.image_image]
        simp [β_ext]
  have hinj_int : Set.InjOn (fun x ↦ (compSet αF βF x).image e.symm) reps.toFinset := by
    intro x hx y hy heq
    have hinj_c := compSet_injOn_canonReps αF βF fα fβ hαF hβF hαF_fun hβF_fun
    rw [Finset.mem_coe, List.mem_toFinset] at hx hy
    have hx' : x ∈ (canonReps fα fβ).toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hx).1
    have hy' : y ∈ (canonReps fα fβ).toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hy).1
    exact hinj_c hx' hy' (Finset.image_injective e.symm.injective heq)
  have hcard : (intComps α β).card = (evalIntSpec fα fβ isBdry wf).length := by
    rw [← himg_int, Finset.card_image_of_injOn hinj_int, List.toFinset_card_of_nodup hreps_nodup]
    dsimp [evalIntSpec, reps]
    simp
  have hcusp : ∀ x ∈ reps,
      loopCuspAbs α β_ext (Sum.elim w 0) ((compSet αF βF x).image e.symm) =
        ((orbitNodes (fα ∘ fβ) x).map wf).sum.natAbs := by
    intro x _
    have hcomp_eq : (compSet αF βF x).image e.symm = compSet α β_ext (e.symm x) := by
      rw [show compSet αF βF x = compSet αF βF (e (e.symm x)) by rw [e.apply_symm_apply],
        he_comp, Finset.image_image]
      simp
    rw [hcomp_eq, loopCuspAbs_compSet hα hβ_ext hw (e.symm x)]
    have hsum_eq : ∑ y ∈ permOrbit (α * β_ext) (e.symm x), Sum.elim w (0 : B → ℤ) y =
        ∑ y ∈ permOrbit (αF * βF) x, wf y := by
      have horb_img : permOrbit (αF * βF) x =
          (permOrbit (α * β_ext) (e.symm x)).image e := by
        rw [← he_orb (e.symm x), e.apply_symm_apply]
      rw [horb_img, Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [hwf (e y), e.symm_apply_apply]
    rw [hsum_eq, ← toFinset_orbitNodes αF βF fα fβ hαF_fun hβF_fun x]
    change ((orbitNodes (fα ∘ fβ) x).toFinset.sum wf).natAbs = _
    unfold orbitNodes
    rw [List.sum_toFinset wf (List.nodup_dedup _)]
  rw [closedPart_def, hcard]
  congr 1
  rw [← himg_int, Finset.prod_image (fun a ha b hb h ↦ hinj_int ha hb h)]
  rw [List.prod_toFinset _ hreps_nodup]
  simp only [evalIntSpec, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x hx ↦ by rw [hcusp x hx]; rfl)

private lemma retStep_pow_eq_iterate {V B : Type*} (α : Equiv.Perm (V ⊕ B))
    (β : Equiv.Perm V) {step : V ⊕ B → V ⊕ B} (hstep : ∀ z, retStep α β z = step z) :
    ∀ (j : ℕ) (z : V ⊕ B), ((retStep α β) ^ j) z = step^[j] z := by
  intro j z
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply', hstep]

/-- Identifies `retBdry` and `bdryWeight` from an explicit return specification on `step`. -/
lemma retBdry_bdryWeight_of_spec {V B : Type*} [Fintype V] [Fintype B]
    {α : Equiv.Perm (V ⊕ B)} {β : Equiv.Perm V}
    (hα : ∀ z, α (α z) = z) (hβ : ∀ v, β (β v) = v)
    (w : V → ℤ) {step : V ⊕ B → V ⊕ B} (hstep : ∀ z, retStep α β z = step z)
    (b b' : B) {k : ℕ} (hk1 : 1 ≤ k)
    (hlt : (((List.range (k - 1)).map (· + 1)).all fun j ↦ (step^[j] (Sum.inr b)).isLeft) = true)
    (hspec : step^[k] (Sum.inr b) = Sum.inr b') :
    retBdry α β hα hβ b = b' ∧
      bdryWeight α β w b =
        (((List.range (k - 1)).map (· + 1)).map fun j ↦
          match step^[j] (Sum.inr b) with | Sum.inl v => w v | Sum.inr _ => 0).sum := by
  have hlt' : ∀ j, 1 ≤ j → j < k → ∃ v : V, ((retStep α β) ^ j) (Sum.inr b) = Sum.inl v := by
    intro j hj1 hj2
    rw [List.all_eq_true] at hlt
    have hmem : j ∈ (List.range (k - 1)).map (· + 1) :=
      List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), by omega⟩
    have hisL := hlt j hmem
    rw [retStep_pow_eq_iterate α β hstep]
    cases hcur : step^[j] (Sum.inr b) with
    | inl v => exact ⟨v, rfl⟩
    | inr _ => rw [hcur] at hisL; cases hisL
  have hrt : retTime α β b = k :=
    retTime_eq_of_spec α β b hk1 hlt' ⟨b', by rw [retStep_pow_eq_iterate α β hstep, hspec]⟩
  refine ⟨?_, ?_⟩
  · rw [retBdry_apply, retBdryFun_def, hrt, retStep_pow_eq_iterate α β hstep, hspec]
  · rw [bdryWeight_def, hrt]
    have hico : Finset.Ico 1 k = ((List.range (k - 1)).map (· + 1)).toFinset := by
      ext j; simp only [Finset.mem_Ico, List.mem_toFinset, List.mem_map, List.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨_, hm, hm_eq⟩ ↦ by omega⟩
    have hnd : ((List.range (k - 1)).map (· + 1)).Nodup :=
      List.nodup_range.map fun a b h ↦ by omega
    rw [hico, List.sum_toFinset _ hnd]
    refine congrArg List.sum (List.map_congr_left fun j _ ↦ ?_)
    rw [retStep_pow_eq_iterate α β hstep]; rfl

end ComputableEval

/-! ### Part 2: Cyclic Adjacency, State-Sum Terms, and Cyclic/Reparam Invariance -/

section DiagramStateSum

/-- Cyclic successor along a list `L : List ℕ` via `L.zip (L.rotate 1)`. -/
@[expose] def cycNext (L : List ℕ) (p : ℕ) : ℕ :=
  ((L.zip (L.rotate 1)).find? fun pr ↦ pr.1 == p).elim p Prod.snd

/-- Definitional formula for `cycNext`. -/
lemma cycNext_def (L : List ℕ) (p : ℕ) :
    cycNext L p = ((L.zip (L.rotate 1)).find? fun pr ↦ pr.1 == p).elim p Prod.snd := rfl

/-- Cyclic predecessor along a list `L : List ℕ` via `L.zip (L.rotate 1)`. -/
@[expose] def cycPrev (L : List ℕ) (p : ℕ) : ℕ :=
  ((L.zip (L.rotate 1)).find? fun pr ↦ pr.2 == p).elim p Prod.fst

/-- Definitional formula for `cycPrev`. -/
lemma cycPrev_def (L : List ℕ) (p : ℕ) :
    cycPrev L p = ((L.zip (L.rotate 1)).find? fun pr ↦ pr.2 == p).elim p Prod.fst := rfl

private lemma nodup_map_fst_unique {α β : Type*} (l : List (α × β))
    (hnd : (l.map Prod.fst).Nodup) {a : α} {b₁ b₂ : β}
    (h₁ : (a, b₁) ∈ l) (h₂ : (a, b₂) ∈ l) : b₁ = b₂ := by
  induction l with
  | nil => cases h₁
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with h₁' | h₁' <;> rcases List.mem_cons.mp h₂ with h₂' | h₂'
    · rw [← h₁'] at h₂'; exact (Prod.mk.inj h₂').2.symm
    · exact (hnd.1 (h₁' ▸ List.mem_map.mpr ⟨(a, b₂), h₂', rfl⟩)).elim
    · exact (hnd.1 (h₂' ▸ List.mem_map.mpr ⟨(a, b₁), h₁', rfl⟩)).elim
    · exact ih hnd.2 h₁' h₂'

private lemma nodup_map_snd_unique {α β : Type*} (l : List (α × β))
    (hnd : (l.map Prod.snd).Nodup) {a₁ a₂ : α} {b : β}
    (h₁ : (a₁, b) ∈ l) (h₂ : (a₂, b) ∈ l) : a₁ = a₂ := by
  induction l with
  | nil => cases h₁
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with h₁' | h₁' <;> rcases List.mem_cons.mp h₂ with h₂' | h₂'
    · rw [← h₁'] at h₂'; exact (Prod.mk.inj h₂').1.symm
    · exact (hnd.1 (h₁' ▸ List.mem_map.mpr ⟨(a₂, b), h₂', rfl⟩)).elim
    · exact (hnd.1 (h₂' ▸ List.mem_map.mpr ⟨(a₁, b), h₁', rfl⟩)).elim
    · exact ih hnd.2 h₁' h₂'

private lemma map_fst_zip_rotate (L : List ℕ) : (L.zip (L.rotate 1)).map Prod.fst = L :=
  List.map_fst_zip (by simp [List.length_rotate])

private lemma map_snd_zip_rotate (L : List ℕ) : (L.zip (L.rotate 1)).map Prod.snd = L.rotate 1 :=
  List.map_snd_zip (by simp [List.length_rotate])

/-- Every `p ∈ L` pairs with `cycNext L p` in `L.zip (L.rotate 1)`. -/
lemma mem_zip_rotate_cycNext {L : List ℕ} (p : ℕ) (hp : p ∈ L) :
    (p, cycNext L p) ∈ L.zip (L.rotate 1) := by
  have hex : ∃ b, (p, b) ∈ L.zip (L.rotate 1) := by
    have hmem : p ∈ (L.zip (L.rotate 1)).map Prod.fst := by rw [map_fst_zip_rotate]; exact hp
    rcases List.mem_map.mp hmem with ⟨pr, hpr, rfl⟩
    exact ⟨pr.2, hpr⟩
  rcases hex with ⟨b, hb⟩
  unfold cycNext
  cases h : (L.zip (L.rotate 1)).find? fun pr ↦ pr.1 == p with
  | none =>
    have hno := (List.find?_eq_none.mp h) (p, b) hb
    simp at hno
  | some pr =>
    rcases pr with ⟨a', b'⟩
    have h1 := List.find?_some h
    have h2 := List.mem_of_find?_eq_some h
    simp only [beq_iff_eq] at h1
    subst h1
    exact h2

/-- Every `p ∈ L` pairs with `cycPrev L p` in `L.zip (L.rotate 1)`. -/
lemma mem_zip_rotate_cycPrev {L : List ℕ} (p : ℕ) (hp : p ∈ L) :
    (cycPrev L p, p) ∈ L.zip (L.rotate 1) := by
  have hex : ∃ a, (a, p) ∈ L.zip (L.rotate 1) := by
    have hmem : p ∈ (L.zip (L.rotate 1)).map Prod.snd := by
      rw [map_snd_zip_rotate, List.mem_rotate]; exact hp
    rcases List.mem_map.mp hmem with ⟨pr, hpr, rfl⟩
    exact ⟨pr.1, hpr⟩
  rcases hex with ⟨a, ha⟩
  unfold cycPrev
  cases h : (L.zip (L.rotate 1)).find? fun pr ↦ pr.2 == p with
  | none =>
    have hno := (List.find?_eq_none.mp h) (a, p) ha
    simp at hno
  | some pr =>
    rcases pr with ⟨a', b'⟩
    have h1 := List.find?_some h
    have h2 := List.mem_of_find?_eq_some h
    simp only [beq_iff_eq] at h1
    subst h1
    exact h2

/-- When `L.Nodup`, `(a, b) ∈ L.zip (L.rotate 1)` determines `cycNext L a = b`. -/
lemma cycNext_eq_of_mem_zip {L : List ℕ} (hL : L.Nodup) {a b : ℕ}
    (h : (a, b) ∈ L.zip (L.rotate 1)) : cycNext L a = b := by
  have ha : a ∈ L := by
    rw [← map_fst_zip_rotate L]
    exact List.mem_map.mpr ⟨(a, b), h, rfl⟩
  have h1 := mem_zip_rotate_cycNext a ha
  exact nodup_map_fst_unique _ (by rw [map_fst_zip_rotate]; exact hL) h1 h

/-- When `L.Nodup`, `(a, b) ∈ L.zip (L.rotate 1)` determines `cycPrev L b = a`. -/
lemma cycPrev_eq_of_mem_zip {L : List ℕ} (hL : L.Nodup) {a b : ℕ}
    (h : (a, b) ∈ L.zip (L.rotate 1)) : cycPrev L b = a := by
  have hb : b ∈ L := by
    rw [← List.mem_rotate (n := 1), ← map_snd_zip_rotate L]
    exact List.mem_map.mpr ⟨(a, b), h, rfl⟩
  have h1 := mem_zip_rotate_cycPrev b hb
  exact nodup_map_snd_unique _ (by rw [map_snd_zip_rotate, List.nodup_rotate]; exact hL) h1 h

/-- If `p ∈ L`, then `cycNext L p ∈ L`. -/
lemma cycNext_mem {L : List ℕ} {p : ℕ} (hp : p ∈ L) : cycNext L p ∈ L := by
  have hmem := mem_zip_rotate_cycNext p hp
  have h2 : cycNext L p ∈ (L.zip (L.rotate 1)).map Prod.snd :=
    List.mem_map.mpr ⟨(p, cycNext L p), hmem, rfl⟩
  rw [map_snd_zip_rotate, List.mem_rotate] at h2
  exact h2

/-- If `p ∈ L`, then `cycPrev L p ∈ L`. -/
lemma cycPrev_mem {L : List ℕ} {p : ℕ} (hp : p ∈ L) : cycPrev L p ∈ L := by
  have hmem := mem_zip_rotate_cycPrev p hp
  have h1 : cycPrev L p ∈ (L.zip (L.rotate 1)).map Prod.fst :=
    List.mem_map.mpr ⟨(cycPrev L p, p), hmem, rfl⟩
  rw [map_fst_zip_rotate] at h1
  exact h1

/-- `cycPrev L` is a left inverse to `cycNext L` on members of a duplicate-free list `L`. -/
lemma cycPrev_cycNext {L : List ℕ} (hL : L.Nodup) {p : ℕ} (hp : p ∈ L) :
    cycPrev L (cycNext L p) = p :=
  cycPrev_eq_of_mem_zip hL (mem_zip_rotate_cycNext p hp)

/-- `cycNext L` is a left inverse to `cycPrev L` on members of a duplicate-free list `L`. -/
lemma cycNext_cycPrev {L : List ℕ} (hL : L.Nodup) {p : ℕ} (hp : p ∈ L) :
    cycNext L (cycPrev L p) = p :=
  cycNext_eq_of_mem_zip hL (mem_zip_rotate_cycPrev p hp)

/-- `cycNext` commutes with mapping a function injective on `L`. -/
lemma cycNext_map {L : List ℕ} (hL : L.Nodup) {f : ℕ → ℕ}
    (hf : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) {p : ℕ} (hp : p ∈ L) :
    cycNext (L.map f) (f p) = f (cycNext L p) := by
  have hnd : (L.map f).Nodup := List.Nodup.map_on hf hL
  have hmem : (f p, f (cycNext L p)) ∈ (L.map f).zip ((L.map f).rotate 1) := by
    rw [← List.map_rotate, List.zip_map]
    exact List.mem_map.mpr ⟨(p, cycNext L p), mem_zip_rotate_cycNext p hp, rfl⟩
  exact cycNext_eq_of_mem_zip hnd hmem

/-- Single left rotation distributes across `List.zip` for equal-length lists. -/
lemma zip_rotate_one_rotate {α : Type*} (l₁ l₂ : List α) (hlen : l₁.length = l₂.length) :
    (l₁.zip l₂).rotate 1 = (l₁.rotate 1).zip (l₂.rotate 1) := by
  cases l₁ with
  | nil => cases l₂ <;> simp_all
  | cons a t₁ =>
    cases l₂ with
    | nil => simp at hlen
    | cons b t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.zip_cons_cons, List.rotate_cons_succ, List.rotate_zero,
        List.rotate_cons_succ, List.rotate_zero, List.rotate_cons_succ, List.rotate_zero,
        List.zip_append hlen]
      rfl

/-- Rotating a duplicate-free list `L` leaves `cycNext` unchanged on `p ∈ L`. -/
lemma cycNext_rotate {L : List ℕ} (hL : L.Nodup) {p : ℕ} (hp : p ∈ L) :
    cycNext (L.rotate 1) p = cycNext L p := by
  have hmem : (p, cycNext L p) ∈ (L.rotate 1).zip ((L.rotate 1).rotate 1) := by
    rw [← zip_rotate_one_rotate L (L.rotate 1) (by simp [List.length_rotate]), List.mem_rotate]
    exact mem_zip_rotate_cycNext p hp
  exact cycNext_eq_of_mem_zip (List.nodup_rotate.mpr hL) hmem

/-- Sorting the image of `s : Finset ℕ` under strictly monotone `f` maps `f` along `s.sort`. -/
lemma sort_image_of_strictMono (s : Finset ℕ) {f : ℕ → ℕ} (hf : StrictMono f) :
    (s.image f).sort (· ≤ ·) = (s.sort (· ≤ ·)).map f := by
  apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h1 h2)
  · exact (s.image f).pairwise_sort (· ≤ ·)
  · exact (s.pairwise_sort (· ≤ ·)).map f fun _ _ h ↦ hf.monotone h
  · refine (List.perm_ext_iff_of_nodup ((s.image f).sort_nodup (· ≤ ·))
        ((s.sort_nodup (· ≤ ·)).map hf.injective)).mpr fun x ↦ ?_
    simp only [Finset.mem_sort, Finset.mem_image, List.mem_map]

/-- Inverse `A⁻¹ = T (-1)` of `arrowA` in `ℤ[A, A⁻¹]`. -/
noncomputable def arrowAInv : LaurentPolynomial ℤ := LaurentPolynomial.T (-1)

/-- Definitional formula for `arrowAInv`. -/
lemma arrowAInv_def : arrowAInv = LaurentPolynomial.T (-1) := by rfl

/-- `arrowAInv` is a right inverse to `arrowA`. -/
lemma arrowA_mul_arrowAInv : arrowA * arrowAInv = 1 := by
  rw [arrowA_def, arrowAInv_def, ← LaurentPolynomial.T_add]
  simp [LaurentPolynomial.T_zero]

/-- Writhe of a `1`-component Gauss diagram: sum of crossing signs. -/
def diagramWrithe (D : GaussDiagram 1) : ℤ :=
  ∑ a ∈ D, a.signInt

/-- Definitional formula for `diagramWrithe`. -/
lemma diagramWrithe_def (D : GaussDiagram 1) :
    diagramWrithe D = ∑ a ∈ D, a.signInt := by rfl

/-- The empty Gauss diagram has writhe `0`. -/
@[simp]
lemma diagramWrithe_empty : diagramWrithe ∅ = 0 := by simp [diagramWrithe]

/-- Strictly monotone reparametrization preserves `diagramWrithe`. -/
lemma diagramWrithe_reparamDiagram {f : Fin 1 → ℕ → ℕ} (hf : ∀ i, StrictMono (f i))
    (D : GaussDiagram 1) :
    diagramWrithe (reparamDiagram f D) = diagramWrithe D := by
  rw [diagramWrithe_def, diagramWrithe_def, reparamDiagram_def]
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun a _ ↦ by
      rw [GaussArrow.signInt_def, GaussArrow.signInt_def, GaussArrow.isPositive_reparam]
  · intro a _ b _ hab
    exact GaussArrow.reparam_injective (fun i ↦ (hf i).injective) hab

/-- Endpoint position of `(a, isHead)` in `GaussArrow 1 × Bool`. -/
def endptPos (p : GaussArrow 1 × Bool) : ℕ :=
  if p.2 then p.1.headPos else p.1.tailPos

/-- Definitional formula for `endptPos`. -/
@[simp]
lemma endptPos_def (p : GaussArrow 1 × Bool) :
    endptPos p = if p.2 then p.1.headPos else p.1.tailPos := by rfl

/-- Reparametrizing a crossing maps its endpoint position via `f 0`. -/
lemma endptPos_reparam (f : Fin 1 → ℕ → ℕ) (a : GaussArrow 1) (ih : Bool) :
    endptPos (a.reparam f, ih) = f 0 (endptPos (a, ih)) := by
  cases ih <;> simp [endptPos, GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam,
    Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0]

/-- Every crossing half-endpoint position belongs to `componentPositions D 0`. -/
lemma endptPos_mem_componentPositions {D : GaussDiagram 1} (a : ↥D) (ih : Bool) :
    endptPos (a.1, ih) ∈ componentPositions D 0 := by
  cases ih
  · simpa [endptPos, Subsingleton.elim a.1.tailComp 0] using
      tailPos_mem_componentPositions a.2
  · simpa [endptPos, Subsingleton.elim a.1.headComp 0] using
      headPos_mem_componentPositions a.2

/-- Bijection between crossing half-endpoints `↥D × Bool` and sorted component positions for a
well-formed `1`-component Gauss diagram `D`. -/
noncomputable def posEquiv {D : GaussDiagram 1} (hD : D.IsWellFormed) :
    (↥D × Bool) ≃ ↥(componentPositions D 0) :=
  Equiv.ofBijective
    (fun p ↦ ⟨endptPos (p.1.1, p.2), endptPos_mem_componentPositions p.1 p.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨⟨a, ha⟩, iha⟩ ⟨⟨b, hb⟩, ihb⟩ h
      have hpos : endptPos (a, iha) = endptPos (b, ihb) := congrArg Subtype.val h
      by_cases hab : a = b
      · subst hab
        have hnd := (GaussArrow.isNonDegenerate_iff a).mp (hD.isNonDegenerate ha)
        cases iha <;> cases ihb <;> simp only [endptPos] at hpos
        · rfl
        · exact (hnd (Prod.ext (Subsingleton.elim _ _) hpos)).elim
        · exact (hnd (Prod.ext (Subsingleton.elim _ _) hpos.symm)).elim
        · rfl
      · have hdisj := (GaussArrow.disjointEndpoints_iff a b).mp (hD.2 a ha b hb hab)
        simp only [GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def] at hdisj
        cases iha <;> cases ihb <;> simp only [endptPos] at hpos
        · exact (hdisj.1 (Prod.ext (Subsingleton.elim _ _) hpos)).elim
        · exact (hdisj.2.1 (Prod.ext (Subsingleton.elim _ _) hpos)).elim
        · exact (hdisj.2.2.1 (Prod.ext (Subsingleton.elim _ _) hpos)).elim
        · exact (hdisj.2.2.2 (Prod.ext (Subsingleton.elim _ _) hpos)).elim,
      by
        rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe,
          card_componentPositions_one_eq_two_mul_card hD, mul_comm]⟩)

private lemma posEquiv_apply {D : GaussDiagram 1} (hD : D.IsWellFormed) (p : ↥D × Bool) :
    ((posEquiv hD p) : ℕ) = endptPos (p.1.1, p.2) := by
  unfold posEquiv; rfl

/-- Coercion of `posEquiv hD p` to `ℕ` equals `endptPos (p.1.1, p.2)`. -/
@[simp]
lemma posEquiv_coe_apply {D : GaussDiagram 1} (hD : D.IsWellFormed) (p : ↥D × Bool) :
    ((posEquiv hD p) : ℕ) = endptPos (p.1.1, p.2) := posEquiv_apply hD p

/-- Inverse characterization `(posEquiv hD).symm q = p` via `endptPos (p.1.1, p.2) = q.1`. -/
lemma posEquiv_symm_eq_iff {D : GaussDiagram 1} (hD : D.IsWellFormed)
    (q : ↥(componentPositions D 0)) (p : ↥D × Bool) :
    (posEquiv hD).symm q = p ↔ endptPos (p.1.1, p.2) = q.1 := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, posEquiv_apply, eq_comm]

/-- `endptPos` applied to `(posEquiv hD).symm q` recovers `q.1`. -/
lemma endptPos_posEquiv_symm {D : GaussDiagram 1} (hD : D.IsWellFormed)
    (q : ↥(componentPositions D 0)) :
    endptPos (((posEquiv hD).symm q).1.1, ((posEquiv hD).symm q).2) = q.1 := by
  rw [← posEquiv_apply hD]
  exact congrArg Subtype.val ((posEquiv hD).apply_symm_apply q)

private lemma diagramBeta_step_cancel {D : GaussDiagram 1} (hD : D.IsWellFormed)
    (f₁ f₂ : List ℕ → ℕ → ℕ)
    (hf : ∀ (L : List ℕ), L.Nodup → ∀ {p : ℕ}, p ∈ L → f₂ L (f₁ L p) = p)
    (hf_mem : ∀ (L : List ℕ) {p : ℕ}, p ∈ L → f₁ L p ∈ L)
    (a : ↥D) (ih : Bool) :
    let L := (componentPositions D 0).sort (· ≤ ·)
    let q : ↥(componentPositions D 0) :=
      ⟨f₁ L (endptPos (a.1, ih)), (Finset.mem_sort (· ≤ ·)).mp (hf_mem L
        ((Finset.mem_sort (· ≤ ·)).mpr (endptPos_mem_componentPositions a ih)))⟩
    ((posEquiv hD).symm ⟨f₂ L (endptPos (((posEquiv hD).symm q).1.1, ((posEquiv hD).symm q).2)),
      (Finset.mem_sort (· ≤ ·)).mp (by
        rw [endptPos_posEquiv_symm, hf L ((componentPositions D 0).sort_nodup (· ≤ ·))
          ((Finset.mem_sort (· ≤ ·)).mpr (endptPos_mem_componentPositions a ih))]
        exact (Finset.mem_sort (· ≤ ·)).mpr (endptPos_mem_componentPositions a ih))⟩) =
          (a, ih) := by
  intro L q
  apply (posEquiv hD).injective
  apply Subtype.ext
  rw [posEquiv_apply, posEquiv_apply, endptPos_posEquiv_symm]
  dsimp only
  rw [endptPos_posEquiv_symm]
  exact hf L ((componentPositions D 0).sort_nodup (· ≤ ·))
    ((Finset.mem_sort (· ≤ ·)).mpr (endptPos_mem_componentPositions a ih))

/-- Arc involution `β` on `↥D × Bool × Bool` pairing `(p, true) ↔ (cycNext L p, false)` along
the sorted position list `L = (componentPositions D 0).sort (· ≤ ·)`. -/
noncomputable def diagramBeta {D : GaussDiagram 1} (hD : D.IsWellFormed) :
    Equiv.Perm (↥D × Bool × Bool) where
  toFun z :=
    let L := (componentPositions D 0).sort (· ≤ ·)
    let p := endptPos (z.1.1, z.2.1)
    if z.2.2 then
      let q := (posEquiv hD).symm ⟨cycNext L p,
        (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
          (endptPos_mem_componentPositions z.1 z.2.1)))⟩
      (q.1, (q.2, false))
    else
      let q := (posEquiv hD).symm ⟨cycPrev L p,
        (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
          (endptPos_mem_componentPositions z.1 z.2.1)))⟩
      (q.1, (q.2, true))
  invFun z :=
    let L := (componentPositions D 0).sort (· ≤ ·)
    let p := endptPos (z.1.1, z.2.1)
    if z.2.2 then
      let q := (posEquiv hD).symm ⟨cycNext L p,
        (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
          (endptPos_mem_componentPositions z.1 z.2.1)))⟩
      (q.1, (q.2, false))
    else
      let q := (posEquiv hD).symm ⟨cycPrev L p,
        (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
          (endptPos_mem_componentPositions z.1 z.2.1)))⟩
      (q.1, (q.2, true))
  left_inv z := by
    rcases z with ⟨a, ih, d⟩
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hq := diagramBeta_step_cancel hD cycPrev cycNext
        (fun _ hL _ hp ↦ cycNext_cycPrev hL hp) (fun _ _ hp ↦ cycPrev_mem hp) a ih
      have h1 := congrArg Prod.fst hq
      have h2 := congrArg Prod.snd hq
      exact Prod.ext h1 (Prod.ext h2 rfl)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hq := diagramBeta_step_cancel hD cycNext cycPrev
        (fun _ hL _ hp ↦ cycPrev_cycNext hL hp) (fun _ _ hp ↦ cycNext_mem hp) a ih
      have h1 := congrArg Prod.fst hq
      have h2 := congrArg Prod.snd hq
      exact Prod.ext h1 (Prod.ext h2 rfl)
  right_inv z := by
    rcases z with ⟨a, ih, d⟩
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hq := diagramBeta_step_cancel hD cycPrev cycNext
        (fun _ hL _ hp ↦ cycNext_cycPrev hL hp) (fun _ _ hp ↦ cycPrev_mem hp) a ih
      have h1 := congrArg Prod.fst hq
      have h2 := congrArg Prod.snd hq
      exact Prod.ext h1 (Prod.ext h2 rfl)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hq := diagramBeta_step_cancel hD cycNext cycPrev
        (fun _ hL _ hp ↦ cycPrev_cycNext hL hp) (fun _ _ hp ↦ cycNext_mem hp) a ih
      have h1 := congrArg Prod.fst hq
      have h2 := congrArg Prod.snd hq
      exact Prod.ext h1 (Prod.ext h2 rfl)

/-- Outgoing branch of `diagramBeta hD` advances along `cycNext`. -/
lemma diagramBeta_true {D : GaussDiagram 1} (hD : D.IsWellFormed) (a : ↥D) (ih : Bool) :
    diagramBeta hD (a, ih, true) =
      let q := (posEquiv hD).symm ⟨cycNext ((componentPositions D 0).sort (· ≤ ·))
        (endptPos (a.1, ih)), (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem
          ((Finset.mem_sort (· ≤ ·)).mpr (endptPos_mem_componentPositions a ih)))⟩
      (q.1, (q.2, false)) := by
  unfold diagramBeta; rfl

/-- Incoming branch of `diagramBeta hD` steps backward along `cycPrev`. -/
lemma diagramBeta_false {D : GaussDiagram 1} (hD : D.IsWellFormed) (a : ↥D) (ih : Bool) :
    diagramBeta hD (a, ih, false) =
      let q := (posEquiv hD).symm ⟨cycPrev ((componentPositions D 0).sort (· ≤ ·))
        (endptPos (a.1, ih)), (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem
          ((Finset.mem_sort (· ≤ ·)).mpr (endptPos_mem_componentPositions a ih)))⟩
      (q.1, (q.2, true)) := by
  unfold diagramBeta; rfl

/-- `diagramBeta hD` is an involution. -/
lemma diagramBeta_involutive {D : GaussDiagram 1} (hD : D.IsWellFormed)
    (z : ↥D × Bool × Bool) :
    diagramBeta hD (diagramBeta hD z) = z :=
  (diagramBeta hD).left_inv z

/-- Crossing smoothing involution `α_σ` on `↥D × Bool × Bool`. -/
def diagramAlpha (D : GaussDiagram 1) (σ : D → Bool) :
    Equiv.Perm (↥D × Bool × Bool) where
  toFun z := (z.1, !z.2.1, if σ z.1 == z.1.1.isPositive then !z.2.2 else z.2.2)
  invFun z := (z.1, !z.2.1, if σ z.1 == z.1.1.isPositive then !z.2.2 else z.2.2)
  left_inv := by
    rintro ⟨a, ih, d⟩; dsimp only
    cases σ a <;> cases a.1.isPositive <;> cases ih <;> cases d <;> rfl
  right_inv := by
    rintro ⟨a, ih, d⟩; dsimp only
    cases σ a <;> cases a.1.isPositive <;> cases ih <;> cases d <;> rfl

/-- Evaluation formula for `diagramAlpha D σ`. -/
@[simp]
lemma diagramAlpha_apply (D : GaussDiagram 1) (σ : D → Bool) (z : ↥D × Bool × Bool) :
    diagramAlpha D σ z =
      (z.1, !z.2.1, if σ z.1 == z.1.1.isPositive then !z.2.2 else z.2.2) := by
  unfold diagramAlpha; rfl

/-- `diagramAlpha D σ` is an involution. -/
lemma diagramAlpha_involutive (D : GaussDiagram 1) (σ : D → Bool)
    (z : ↥D × Bool × Bool) :
    diagramAlpha D σ (diagramAlpha D σ z) = z :=
  (diagramAlpha D σ).left_inv z

/-- Cusp weight on `↥D × Bool × Bool` for smoothing state `σ : D → Bool`. -/
def diagramWeight (D : GaussDiagram 1) (σ : D → Bool) (z : ↥D × Bool × Bool) : ℤ :=
  if σ z.1 == z.1.1.isPositive then 0
  else (if z.2.1 then 1 else -1) * z.1.1.signInt * (if z.2.2 then -1 else 1)

/-- Evaluation formula for `diagramWeight D σ`. -/
@[simp]
lemma diagramWeight_apply (D : GaussDiagram 1) (σ : D → Bool) (z : ↥D × Bool × Bool) :
    diagramWeight D σ z =
      if σ z.1 == z.1.1.isPositive then 0
      else (if z.2.1 then 1 else -1) * z.1.1.signInt * (if z.2.2 then -1 else 1) := by rfl

/-- `diagramWeight D σ` negates under `diagramAlpha D σ`. -/
lemma diagramWeight_alpha (D : GaussDiagram 1) (σ : D → Bool) (z : ↥D × Bool × Bool) :
    diagramWeight D σ (diagramAlpha D σ z) = -diagramWeight D σ z := by
  rcases z with ⟨a, ih, d⟩
  simp only [diagramWeight, diagramAlpha, Equiv.coe_fn_mk]
  cases σ a <;> cases a.1.isPositive <;> cases ih <;> cases d <;> simp

/-- State-sum contribution `A^{#A - #B} * loopTerm` of smoothing state `σ : D → Bool`. -/
noncomputable def arrowStateTerm {D : GaussDiagram 1} (hD : D.IsWellFormed)
    (σ : D → Bool) : ArrowPolyRing :=
  MvPolynomial.C (∏ a : D, if σ a then arrowA else arrowAInv) *
    loopTerm (diagramAlpha D σ) (diagramBeta hD) (diagramWeight D σ)

/-- Definitional formula for `arrowStateTerm`. -/
lemma arrowStateTerm_def {D : GaussDiagram 1} (hD : D.IsWellFormed) (σ : D → Bool) :
    arrowStateTerm hD σ =
      MvPolynomial.C (∏ a : D, if σ a then arrowA else arrowAInv) *
        loopTerm (diagramAlpha D σ) (diagramBeta hD) (diagramWeight D σ) := by rfl

/-- Equivalence between `↥D` and `↥(reparamDiagram f D)` for strictly monotone `f`. -/
noncomputable def reparamMemEquiv {f : Fin 1 → ℕ → ℕ} (hf : ∀ i, StrictMono (f i))
    (D : GaussDiagram 1) : ↥D ≃ ↥(reparamDiagram f D) where
  toFun a := ⟨a.1.reparam f, by rw [reparamDiagram_def]; exact Finset.mem_image_of_mem _ a.2⟩
  invFun b :=
    have hex : ∃ a ∈ D, a.reparam f = b.1 := by
      let x := b.1
      have hx : x ∈ reparamDiagram f D := b.2
      rw [reparamDiagram_def] at hx
      exact Finset.mem_image.mp hx
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  left_inv a := by
    apply Subtype.ext
    have hex : ∃ x ∈ D, x.reparam f = a.1.reparam f := ⟨a.1, a.2, rfl⟩
    exact GaussArrow.reparam_injective (fun i ↦ (hf i).injective) (Classical.choose_spec hex).2
  right_inv b := by
    apply Subtype.ext
    have hex : ∃ a ∈ D, a.reparam f = b.1 := by
      let x := b.1
      have hx : x ∈ reparamDiagram f D := b.2
      rw [reparamDiagram_def] at hx
      exact Finset.mem_image.mp hx
    exact (Classical.choose_spec hex).2

/-- Coercion of `reparamMemEquiv hf D a` to `GaussArrow 1` equals `a.1.reparam f`. -/
@[simp]
lemma reparamMemEquiv_coe_apply {f : Fin 1 → ℕ → ℕ} (hf : ∀ i, StrictMono (f i))
    (D : GaussDiagram 1) (a : ↥D) : (reparamMemEquiv hf D a).1 = a.1.reparam f := by
  unfold reparamMemEquiv; rfl

private lemma prod_map_eq_of_endptPos {D D' : GaussDiagram 1} (hD : D.IsWellFormed)
    (hD' : D'.IsWellFormed) (eD : ↥D ≃ ↥D') (g : ℕ → ℕ)
    (hpos : ∀ a ih, endptPos ((eD a).1, ih) = g (endptPos (a.1, ih)))
    {p : ℕ} (hp : p ∈ componentPositions D 0) {p' : ℕ} (hp' : p' ∈ componentPositions D' 0)
    (hq : g p = p') :
    let q := (posEquiv hD).symm ⟨p, hp⟩
    let q' := (posEquiv hD').symm ⟨p', hp'⟩
    (eD q.1, q.2) = q' := by
  intro q q'
  apply (posEquiv hD').injective
  apply Subtype.ext
  dsimp only [q']
  rw [posEquiv_apply, congrArg Subtype.val ((posEquiv hD').apply_symm_apply ⟨p', hp'⟩)]
  have hqs : endptPos (q.1.1, q.2) = p := endptPos_posEquiv_symm hD ⟨p, hp⟩
  exact (hpos _ _).trans (hqs.symm ▸ hq)

/-- Strictly monotone reparametrization preserves `arrowStateTerm` up to induced crossing
bijection. -/
lemma arrowStateTerm_reparamDiagram {f : Fin 1 → ℕ → ℕ} (hf : ∀ i, StrictMono (f i))
    {D : GaussDiagram 1} (hD : D.IsWellFormed)
    (hD' : (reparamDiagram f D).IsWellFormed) (σ' : reparamDiagram f D → Bool) :
    arrowStateTerm hD' σ' =
      arrowStateTerm hD (fun a ↦ σ' (reparamMemEquiv hf D a)) := by
  let eD := reparamMemEquiv hf D
  let σ : D → Bool := fun a ↦ σ' (eD a)
  let eV : (↥D × Bool × Bool) ≃ (↥(reparamDiagram f D) × Bool × Bool) :=
    Equiv.prodCongr eD (Equiv.refl _)
  have hL : (componentPositions (reparamDiagram f D) 0).sort (· ≤ ·) =
      ((componentPositions D 0).sort (· ≤ ·)).map (f 0) := by
    rw [componentPositions_reparamDiagram, sort_image_of_strictMono _ (hf 0)]
  have hprod : (∏ b : reparamDiagram f D, if σ' b then arrowA else arrowAInv) =
      ∏ a : D, if σ a then arrowA else arrowAInv := by
    symm
    exact Fintype.prod_equiv eD _ _ fun _ ↦ rfl
  have hloop : loopTerm (diagramAlpha D σ) (diagramBeta hD) (diagramWeight D σ) =
      loopTerm (diagramAlpha (reparamDiagram f D) σ') (diagramBeta hD')
        (diagramWeight (reparamDiagram f D) σ') := by
    refine loopTerm_congr_equiv eV ?_ ?_ ?_
    · rintro ⟨a, ih, d⟩
      simp only [eV, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, diagramAlpha,
        Equiv.coe_fn_mk, eD, reparamMemEquiv_coe_apply, GaussArrow.isPositive_reparam, σ]
    · rintro ⟨a, ih, d⟩
      have hpos : ∀ (b : ↥D) (ihb : Bool),
          endptPos ((eD b).1, ihb) = f 0 (endptPos (b.1, ihb)) := fun b ihb ↦ by
        rw [reparamMemEquiv_coe_apply, endptPos_reparam]
      have hp_mem : endptPos (a.1, ih) ∈ (componentPositions D 0).sort (· ≤ ·) :=
        (Finset.mem_sort (· ≤ ·)).mpr (endptPos_mem_componentPositions a ih)
      have hnd := (componentPositions D 0).sort_nodup (· ≤ ·)
      have hinj : ∀ x ∈ (componentPositions D 0).sort (· ≤ ·),
          ∀ y ∈ (componentPositions D 0).sort (· ≤ ·), f 0 x = f 0 y → x = y :=
        fun _ _ _ _ h ↦ (hf 0).injective h
      cases d
      · have hprev : f 0 (cycPrev ((componentPositions D 0).sort (· ≤ ·)) (endptPos (a.1, ih))) =
            cycPrev ((componentPositions (reparamDiagram f D) 0).sort (· ≤ ·))
              (endptPos ((eD a).1, ih)) := by
          have hmem_zip : (f 0 (cycPrev ((componentPositions D 0).sort (· ≤ ·))
                (endptPos (a.1, ih))), f 0 (endptPos (a.1, ih))) ∈
              (((componentPositions D 0).sort (· ≤ ·)).map (f 0)).zip
                ((((componentPositions D 0).sort (· ≤ ·)).map (f 0)).rotate 1) := by
            rw [← List.map_rotate, List.zip_map]
            exact List.mem_map.mpr ⟨(_, _), mem_zip_rotate_cycPrev _ hp_mem, rfl⟩
          rw [hpos a ih, hL]
          exact (cycPrev_eq_of_mem_zip (hnd.map (hf 0).injective) hmem_zip).symm
        change eV (diagramBeta hD (a, ih, false)) = diagramBeta hD' (eV (a, ih, false))
        have hev : eV (a, ih, false) = (eD a, ih, false) := rfl
        rw [hev, diagramBeta_false hD a ih, diagramBeta_false hD' (eD a) ih]
        dsimp only [eV, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
        have hq := prod_map_eq_of_endptPos hD hD' eD (f 0) hpos
          ((Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem hp_mem))
          ((Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions (eD a) ih)))) hprev
        have h1 := congrArg Prod.fst hq
        have h2 := congrArg Prod.snd hq
        exact Prod.ext h1 (Prod.ext h2 rfl)
      · have hnext : f 0 (cycNext ((componentPositions D 0).sort (· ≤ ·)) (endptPos (a.1, ih))) =
            cycNext ((componentPositions (reparamDiagram f D) 0).sort (· ≤ ·))
              (endptPos ((eD a).1, ih)) := by
          rw [hpos a ih, hL, cycNext_map hnd hinj hp_mem]
        change eV (diagramBeta hD (a, ih, true)) = diagramBeta hD' (eV (a, ih, true))
        have hev : eV (a, ih, true) = (eD a, ih, true) := rfl
        rw [hev, diagramBeta_true hD a ih, diagramBeta_true hD' (eD a) ih]
        dsimp only [eV, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
        have hq := prod_map_eq_of_endptPos hD hD' eD (f 0) hpos
          ((Finset.mem_sort (· ≤ ·)).mp (cycNext_mem hp_mem))
          ((Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions (eD a) ih)))) hnext
        have h1 := congrArg Prod.fst hq
        have h2 := congrArg Prod.snd hq
        exact Prod.ext h1 (Prod.ext h2 rfl)
    · rintro ⟨a, ih, d⟩
      simp only [eV, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, diagramWeight,
        eD, reparamMemEquiv_coe_apply, GaussArrow.isPositive_reparam, GaussArrow.signInt_def, σ]
      rfl
  rw [arrowStateTerm, arrowStateTerm, hprod, hloop]

/-- Equivalence between `↥D` and `↥(cyclicBasepointShift 0 pMin pMax D)` under
`AdmitsCyclicShift`. -/
noncomputable def cyclicShiftMemEquiv {pMin pMax : ℕ} {D : GaussDiagram 1}
    (hsh : AdmitsCyclicShift 0 pMin pMax D) :
    ↥D ≃ ↥(cyclicBasepointShift 0 pMin pMax D) :=
  let g := cyclicShiftCoord (0 : Fin 1) pMin pMax
  have hinj_pos : ∀ {x y : ℕ}, pMin ≤ x → x < pMax → pMin ≤ y → y < pMax →
      g 0 x = g 0 y → x = y := by
    intro x y _ _ _ _ h
    simp only [g, cyclicShiftCoord_def, true_and] at h
    split_ifs at h <;> omega
  have hinj_D : ∀ a ∈ D, ∀ b ∈ D, a.reparam g = b.reparam g → a = b := by
    intro a ha b hb hab
    have h1 := hsh.2.2 a ha; have h2 := hsh.2.2 b hb
    have ha1 := h1.1 (Subsingleton.elim _ _); have ha2 := h1.2 (Subsingleton.elim _ _)
    have hb1 := h2.1 (Subsingleton.elim _ _); have hb2 := h2.2 (Subsingleton.elim _ _)
    have ht := congrArg GaussArrow.tailPos hab
    have hh := congrArg GaussArrow.headPos hab
    simp only [GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam,
      Subsingleton.elim a.tailComp 0, Subsingleton.elim a.headComp 0,
      Subsingleton.elim b.tailComp 0, Subsingleton.elim b.headComp 0] at ht hh
    have hpos : a.isPositive = b.isPositive := by
      have hp := congrArg GaussArrow.isPositive hab
      simpa [GaussArrow.isPositive_reparam] using hp
    exact GaussArrow.ext (Subsingleton.elim _ _) (hinj_pos ha1.1 ha1.2 hb1.1 hb1.2 ht)
      (Subsingleton.elim _ _) (hinj_pos ha2.1 ha2.2 hb2.1 hb2.2 hh) hpos
  { toFun := fun a ↦ ⟨a.1.reparam g, by
      rw [cyclicBasepointShift_def, reparamDiagram_def]; exact Finset.mem_image_of_mem _ a.2⟩
    invFun := fun b ↦
      have hex : ∃ a ∈ D, a.reparam g = b.1 := by
        let x := b.1
        have hx : x ∈ cyclicBasepointShift 0 pMin pMax D := b.2
        rw [cyclicBasepointShift_def, reparamDiagram_def] at hx
        exact Finset.mem_image.mp hx
      ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
    left_inv := fun a ↦ Subtype.ext <| by
      have hex : ∃ x ∈ D, x.reparam g = a.1.reparam g := ⟨a.1, a.2, rfl⟩
      exact hinj_D _ (Classical.choose_spec hex).1 _ a.2 (Classical.choose_spec hex).2
    right_inv := fun b ↦ Subtype.ext <| by
      have hex : ∃ a ∈ D, a.reparam g = b.1 := by
        let x := b.1
        have hx : x ∈ cyclicBasepointShift 0 pMin pMax D := b.2
        rw [cyclicBasepointShift_def, reparamDiagram_def] at hx
        exact Finset.mem_image.mp hx
      exact (Classical.choose_spec hex).2 }

/-- Coercion of `cyclicShiftMemEquiv hsh a` to `GaussArrow 1` equals cyclic coordinate
reparametrization. -/
@[simp]
lemma cyclicShiftMemEquiv_coe_apply {pMin pMax : ℕ} {D : GaussDiagram 1}
    (hsh : AdmitsCyclicShift 0 pMin pMax D) (a : ↥D) :
    (cyclicShiftMemEquiv hsh a).1 = a.1.reparam (cyclicShiftCoord (0 : Fin 1) pMin pMax) := by
  unfold cyclicShiftMemEquiv; rfl

/-- Every admissible cyclic basepoint shift preserves `arrowStateTerm` up to induced crossing
bijection. -/
lemma arrowStateTerm_cyclicBasepointShift {pMin pMax : ℕ} {D : GaussDiagram 1}
    (hsh : AdmitsCyclicShift 0 pMin pMax D)
    (hD' : (cyclicBasepointShift 0 pMin pMax D).IsWellFormed)
    (σ' : cyclicBasepointShift 0 pMin pMax D → Bool) :
    arrowStateTerm hD' σ' =
      arrowStateTerm hsh.1 (fun a ↦ σ' (cyclicShiftMemEquiv hsh a)) := by
  let g := cyclicShiftCoord (0 : Fin 1) pMin pMax
  let eD := cyclicShiftMemEquiv hsh
  let σ : D → Bool := fun a ↦ σ' (eD a)
  let eV : (↥D × Bool × Bool) ≃ (↥(cyclicBasepointShift 0 pMin pMax D) × Bool × Bool) :=
    Equiv.prodCongr eD (Equiv.refl _)
  have hprod : (∏ b : cyclicBasepointShift 0 pMin pMax D, if σ' b then arrowA else arrowAInv) =
      ∏ a : D, if σ a then arrowA else arrowAInv := by
    symm
    exact Fintype.prod_equiv eD _ _ fun _ ↦ rfl
  have hpos_mem_bounds : ∀ p ∈ componentPositions D 0, pMin ≤ p ∧ p < pMax := by
    intro p hp
    rcases mem_componentPositions.mp hp with ⟨a, ha, _, rfl⟩ | ⟨a, ha, _, rfl⟩
    · exact (hsh.2.2 a ha).1 (Subsingleton.elim _ _)
    · exact (hsh.2.2 a ha).2 (Subsingleton.elim _ _)
  have hginj : ∀ x ∈ componentPositions D 0, ∀ y ∈ componentPositions D 0,
      g 0 x = g 0 y → x = y := by
    intro x hx y hy hxy
    have bx := hpos_mem_bounds x hx; have by' := hpos_mem_bounds y hy
    simp only [g, cyclicShiftCoord_def, true_and] at hxy
    split_ifs at hxy <;> omega
  let L := (componentPositions D 0).sort (· ≤ ·)
  let L' := (componentPositions (cyclicBasepointShift 0 pMin pMax D) 0).sort (· ≤ ·)
  have hnd : L.Nodup := (componentPositions D 0).sort_nodup (· ≤ ·)
  have hL'_eq : L' = (L.map (g 0)) ∨ L' = (L.map (g 0)).rotate 1 := by
    by_cases hpmin : pMin ∈ componentPositions D 0
    · right
      have hL_ne : L ≠ [] := by
        intro h
        have hp_L : pMin ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hpmin
        rw [h] at hp_L; cases hp_L
      cases hL_cons : L with
      | nil => exact (hL_ne hL_cons).elim
      | cons hd tl =>
        have hsort := (componentPositions D 0).pairwise_sort (· ≤ ·)
        have hL_eq : (componentPositions D 0).sort (· ≤ ·) = hd :: tl := hL_cons
        rw [hL_eq, List.pairwise_cons] at hsort
        have hhd_mem : hd ∈ componentPositions D 0 :=
          (Finset.mem_sort (· ≤ ·)).mp (hL_eq ▸ List.mem_cons_self)
        have hhd_le : hd ≤ pMin := by
          have hpmin_L : pMin ∈ hd :: tl := hL_eq ▸ (Finset.mem_sort (· ≤ ·)).mpr hpmin
          rcases List.mem_cons.mp hpmin_L with rfl | htl
          · exact le_rfl
          · exact hsort.1 pMin htl
        have hpmin_le := (hpos_mem_bounds hd hhd_mem).1
        have hhd_eq : hd = pMin := le_antisymm hhd_le hpmin_le
        have hg_hd : g 0 hd = pMax := by
          rw [hhd_eq]
          dsimp only [g]
          simp only [cyclicShiftCoord_def, and_self, ↓reduceIte]
        have hg_tl : ∀ x ∈ tl, g 0 x = x := fun x hx ↦ by
          have hnd' := hnd
          rw [hL_cons, List.nodup_cons] at hnd'
          have hne : x ≠ pMin := fun heq ↦ hnd'.1 (hhd_eq.symm ▸ heq ▸ hx)
          dsimp only [g]
          simp only [cyclicShiftCoord_def, true_and, hne, ↓reduceIte]
        have hmap : L.map (g 0) = pMax :: tl := by
          change ((componentPositions D 0).sort (· ≤ ·)).map (g 0) = pMax :: tl
          rw [hL_eq, List.map_cons, hg_hd, List.map_congr_left hg_tl, List.map_id']
        rw [← hL_cons, hmap, List.rotate_cons_succ, List.rotate_zero]
        apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h1 h2)
        · exact (componentPositions _ 0).pairwise_sort (· ≤ ·)
        · rw [List.pairwise_append]
          refine ⟨hsort.2, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
          rw [List.mem_singleton] at hy; subst hy
          have hx_mem : x ∈ componentPositions D 0 :=
            (Finset.mem_sort (· ≤ ·)).mp (hL_eq ▸ List.mem_cons_of_mem _ hx)
          exact (hpos_mem_bounds x hx_mem).2.le
        · have hnd_tl : (tl ++ [pMax]).Nodup := by
            have hnd' := hnd; rw [hL_cons, List.nodup_cons] at hnd'
            refine List.nodup_append.mpr ⟨hnd'.2, List.nodup_singleton _, fun x hx y hy heq ↦ ?_⟩
            rw [List.mem_singleton] at hy; subst hy
            have hx_mem : x ∈ componentPositions D 0 :=
              (Finset.mem_sort (· ≤ ·)).mp (hL_eq ▸ List.mem_cons_of_mem _ hx)
            exact absurd heq (hpos_mem_bounds x hx_mem).2.ne
          refine (List.perm_ext_iff_of_nodup
              ((componentPositions _ 0).sort_nodup (· ≤ ·)) hnd_tl).mpr fun x ↦ ?_
          rw [Finset.mem_sort, cyclicBasepointShift_def, componentPositions_reparamDiagram,
            Finset.mem_image, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨a, ha, rfl⟩
            have ha' : a ∈ hd :: tl := hL_eq ▸ (Finset.mem_sort (· ≤ ·)).mpr ha
            have hg_a : cyclicShiftCoord (0 : Fin 1) pMin pMax 0 a = g 0 a := rfl
            rw [hg_a]
            rcases List.mem_cons.mp ha' with rfl | hatl
            · exact Or.inr hg_hd
            · rw [hg_tl a hatl]; exact Or.inl hatl
          · rintro (hxtl | rfl)
            · have hx_mem : x ∈ componentPositions D 0 :=
                (Finset.mem_sort (· ≤ ·)).mp (hL_eq ▸ List.mem_cons_of_mem _ hxtl)
              exact ⟨x, hx_mem, hg_tl x hxtl⟩
            · exact ⟨hd, hhd_mem, hg_hd⟩
    · left
      have hmap_id : L.map (g 0) = L := by
        rw [List.map_congr_left (f := g 0) (g := id) fun x hx ↦ by
            have hne : x ≠ pMin := fun heq ↦ hpmin (heq ▸ (Finset.mem_sort (· ≤ ·)).mp hx)
            dsimp only [g]
            simp only [cyclicShiftCoord_def, true_and, hne, ↓reduceIte, id_eq]]
        exact List.map_id' L
      rw [hmap_id]
      have hcomp_eq : componentPositions (cyclicBasepointShift 0 pMin pMax D) 0 =
          componentPositions D 0 := by
        rw [cyclicBasepointShift_def, componentPositions_reparamDiagram]
        ext x; simp only [Finset.mem_image]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have hne : a ≠ pMin := fun heq ↦ hpmin (heq ▸ ha)
          simp only [cyclicShiftCoord_def, true_and, hne, ↓reduceIte]
          exact ha
        · intro hx
          have hne : x ≠ pMin := fun heq ↦ hpmin (heq ▸ hx)
          exact ⟨x, hx, by simp only [cyclicShiftCoord_def, true_and, hne, ↓reduceIte]⟩
      dsimp only [L', L]; rw [hcomp_eq]
  have hloop : loopTerm (diagramAlpha D σ) (diagramBeta hsh.1) (diagramWeight D σ) =
      loopTerm (diagramAlpha (cyclicBasepointShift 0 pMin pMax D) σ') (diagramBeta hD')
        (diagramWeight (cyclicBasepointShift 0 pMin pMax D) σ') := by
    refine loopTerm_congr_equiv eV ?_ ?_ ?_
    · rintro ⟨a, ih, d⟩
      simp only [eV, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, diagramAlpha,
        Equiv.coe_fn_mk, eD, cyclicShiftMemEquiv_coe_apply, GaussArrow.isPositive_reparam, σ]
    · rintro ⟨a, ih, d⟩
      have hpos : ∀ (b : ↥D) (ihb : Bool),
          endptPos ((eD b).1, ihb) = g 0 (endptPos (b.1, ihb)) := fun b ihb ↦ by
        rw [cyclicShiftMemEquiv_coe_apply, endptPos_reparam]
      have hp_mem : endptPos (a.1, ih) ∈ L :=
        (Finset.mem_sort (· ≤ ·)).mpr (endptPos_mem_componentPositions a ih)
      have hinj_L : ∀ x ∈ L, ∀ y ∈ L, g 0 x = g 0 y → x = y := fun x hx y hy ↦
        hginj x ((Finset.mem_sort (· ≤ ·)).mp hx) y ((Finset.mem_sort (· ≤ ·)).mp hy)
      have hnd_map : (L.map (g 0)).Nodup := List.Nodup.map_on hinj_L hnd
      cases d
      · have hprev : g 0 (cycPrev L (endptPos (a.1, ih))) =
            cycPrev L' (endptPos ((eD a).1, ih)) := by
          have hmem_zip : (g 0 (cycPrev L (endptPos (a.1, ih))), g 0 (endptPos (a.1, ih))) ∈
              (L.map (g 0)).zip ((L.map (g 0)).rotate 1) := by
            rw [← List.map_rotate, List.zip_map]
            exact List.mem_map.mpr ⟨(_, _), mem_zip_rotate_cycPrev _ hp_mem, rfl⟩
          rw [hpos a ih]
          rcases hL'_eq with h | h <;> rw [h]
          · exact (cycPrev_eq_of_mem_zip hnd_map hmem_zip).symm
          · have hmem_rot : (g 0 (cycPrev L (endptPos (a.1, ih))), g 0 (endptPos (a.1, ih))) ∈
                ((L.map (g 0)).rotate 1).zip (((L.map (g 0)).rotate 1).rotate 1) := by
              rw [← zip_rotate_one_rotate _ _ (by simp [List.length_rotate]), List.mem_rotate]
              exact hmem_zip
            exact (cycPrev_eq_of_mem_zip (List.nodup_rotate.mpr hnd_map) hmem_rot).symm
        change eV (diagramBeta hsh.1 (a, ih, false)) = diagramBeta hD' (eV (a, ih, false))
        have hev : eV (a, ih, false) = (eD a, ih, false) := rfl
        rw [hev, diagramBeta_false hsh.1 a ih, diagramBeta_false hD' (eD a) ih]
        dsimp only [eV, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
        have hq := prod_map_eq_of_endptPos hsh.1 hD' eD (g 0) hpos
          ((Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem hp_mem))
          ((Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions (eD a) ih)))) hprev
        have h1 := congrArg Prod.fst hq
        have h2 := congrArg Prod.snd hq
        exact Prod.ext h1 (Prod.ext h2 rfl)
      · have hnext : g 0 (cycNext L (endptPos (a.1, ih))) =
            cycNext L' (endptPos ((eD a).1, ih)) := by
          rw [hpos a ih]
          rcases hL'_eq with h | h <;> rw [h]
          · rw [cycNext_map hnd hinj_L hp_mem]
          · rw [cycNext_rotate hnd_map (List.mem_map_of_mem hp_mem), cycNext_map hnd hinj_L hp_mem]
        change eV (diagramBeta hsh.1 (a, ih, true)) = diagramBeta hD' (eV (a, ih, true))
        have hev : eV (a, ih, true) = (eD a, ih, true) := rfl
        rw [hev, diagramBeta_true hsh.1 a ih, diagramBeta_true hD' (eD a) ih]
        dsimp only [eV, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
        have hq := prod_map_eq_of_endptPos hsh.1 hD' eD (g 0) hpos
          ((Finset.mem_sort (· ≤ ·)).mp (cycNext_mem hp_mem))
          ((Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
            (endptPos_mem_componentPositions (eD a) ih)))) hnext
        have h1 := congrArg Prod.fst hq
        have h2 := congrArg Prod.snd hq
        exact Prod.ext h1 (Prod.ext h2 rfl)
    · rintro ⟨a, ih, d⟩
      simp only [eV, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, diagramWeight,
        eD, cyclicShiftMemEquiv_coe_apply, GaussArrow.isPositive_reparam, GaussArrow.signInt_def, σ]
      rfl
  rw [arrowStateTerm, arrowStateTerm, hprod, hloop]

end DiagramStateSum

end KnotTheory.Virtual
