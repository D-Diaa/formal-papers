/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Symmetric Multilinear Jet Relations and Damiano's Combinatorial Bound

Combinatorial identities for Damiano's bound together with the characteristic-zero polarization
principle and double-induction dimension bound for symmetric multilinear jet relations associated to
vectors in general position in a finite-dimensional vector space.

## Main declarations

* `CurvilinearWeb.damianoBound`: Damiano's combinatorial rank bound
  `∑ σ ∈ Finset.range (d - n), Nat.choose (n - 2 + σ) σ * (d - n - σ)`, together with
  `CurvilinearWeb.damianoBound_of_le`, `CurvilinearWeb.damianoBound_succ_self`,
  `CurvilinearWeb.damianoBound_eq_choose`, `CurvilinearWeb.damianoBound_two`, and
  `CurvilinearWeb.damianoBound_add_three`.
* `CurvilinearWeb.symmMultilinearSubmodule`, `CurvilinearWeb.IsKernelDirectional`,
  `CurvilinearWeb.IsGeneralPositionVec`, `CurvilinearWeb.jetRelationSubmodule`: symmetric `σ`-jet
  relation spaces associated to vectors in general position, bounded in
  `CurvilinearWeb.finrank_jetRelationSubmodule_le`.
* `CurvilinearWeb.symmMultilinear_eq_zero_of_diag_eq_zero`,
  `CurvilinearWeb.symmJetOfMultilinear`, `CurvilinearWeb.symmJetOfMultilinear_diag`:
  characteristic-zero polarization and diagonal-preserving symmetrization of continuous multilinear
  forms.
-/

public section

noncomputable section

open scoped BigOperators

namespace CurvilinearWeb

/-! ### Section 1: Combinatorics of Damiano's Bound -/

/-- Damiano's upper bound `∑_{σ = 0}^{d - n - 1} C(n - 2 + σ, σ) * (d - n - σ)` on the top-degree
abelian relation rank of a curvilinear `d`-web in dimension `n`. -/
def damianoBound (n d : ℕ) : ℕ :=
  ∑ σ ∈ Finset.range (d - n), Nat.choose (n - 2 + σ) σ * (d - n - σ)

theorem damianoBound_def (n d : ℕ) :
    damianoBound n d = ∑ σ ∈ Finset.range (d - n), Nat.choose (n - 2 + σ) σ * (d - n - σ) := by
  rfl

/-- Damiano's bound vanishes whenever `d ≤ n`. -/
@[simp, grind =]
theorem damianoBound_of_le {n d : ℕ} (h : d ≤ n) : damianoBound n d = 0 := by
  simp [damianoBound, Nat.sub_eq_zero_of_le h]

/-- For an `(n + 1)`-web in dimension `n`, Damiano's bound equals `1`. -/
@[simp, grind =]
theorem damianoBound_succ_self (n : ℕ) : damianoBound n (n + 1) = 1 := by
  simp [damianoBound]

private lemma sum_choose_hockey_stick {k : ℕ} :
    ∀ m : ℕ, ∑ σ ∈ Finset.range (m + 1), Nat.choose (k + σ) σ = Nat.choose (k + 1 + m) m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_choose_hockey_stick m]
    have h1 : k + (m + 1) = k + 1 + m := by omega
    have h2 : k + 1 + (m + 1) = (k + 1 + m) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

/-- Closed-form binomial evaluation `damianoBound n d = Nat.choose (d - 1) n` for `2 ≤ n` and
`1 ≤ d`. -/
theorem damianoBound_eq_choose {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    damianoBound n d = Nat.choose (d - 1) n := by
  by_cases hle : d ≤ n
  · rw [damianoBound_of_le hle, Nat.choose_eq_zero_of_lt (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = n + m := ⟨d - n, by omega⟩
    clear hd hle
    induction m with
    | zero =>
      rw [Nat.add_zero, damianoBound_of_le le_rfl, Nat.choose_eq_zero_of_lt (by omega)]
    | succ m ih =>
      have hsub1 : n + (m + 1) - n = m + 1 := by omega
      have hsub2 : n + m - n = m := by omega
      have hstep : damianoBound n (n + (m + 1)) =
          damianoBound n (n + m) + ∑ σ ∈ Finset.range (m + 1), Nat.choose (n - 2 + σ) σ := by
        rw [damianoBound_def, damianoBound_def, hsub1, hsub2, Finset.sum_range_succ]
        have hlast : Nat.choose (n - 2 + m) m * (m + 1 - m) = Nat.choose (n - 2 + m) m := by
          have : m + 1 - m = 1 := by omega
          rw [this, mul_one]
        rw [hlast, Finset.sum_range_succ (fun σ ↦ Nat.choose (n - 2 + σ) σ) m, ← add_assoc,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have hlt : σ < m := Finset.mem_range.mp hσ
        have hm : m + 1 - σ = (m - σ) + 1 := by omega
        rw [hm, mul_add, mul_one]
      rw [hstep, ih, sum_choose_hockey_stick]
      have hk1 : n - 2 + 1 + m = n + m - 1 := by omega
      have hsymm : Nat.choose (n + m - 1) m = Nat.choose (n + m - 1) (n - 1) := by
        rw [← Nat.choose_symm (by omega : m ≤ n + m - 1)]
        congr 1
        omega
      rw [hk1, hsymm]
      obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = q + 1 := ⟨n - 1, by omega⟩
      have hqm1 : q + 1 + m - 1 = q + m := by omega
      have hqm2 : q + 1 + (m + 1) - 1 = (q + m) + 1 := by omega
      rw [hqm1, hqm2, Nat.add_sub_cancel, add_comm, Nat.choose_succ_succ]

/-- Planar specialization `damianoBound 2 d = (d - 1) * (d - 2) / 2` for `1 ≤ d`. -/
theorem damianoBound_two {d : ℕ} (hd : 1 ≤ d) :
    damianoBound 2 d = (d - 1) * (d - 2) / 2 := by
  rw [damianoBound_eq_choose le_rfl hd, Nat.choose_two_right, show d - 1 - 1 = d - 2 by omega]

/-- Specialization `damianoBound n (n + 3) = (n + 1) * (n + 2) / 2` for `(n + 3)`-webs in
dimension `2 ≤ n`. -/
theorem damianoBound_add_three {n : ℕ} (hn : 2 ≤ n) :
    damianoBound n (n + 3) = (n + 1) * (n + 2) / 2 := by
  rw [damianoBound_eq_choose hn (by omega)]
  have hsub : n + 3 - 1 = n + 2 := rfl
  have hsymm : Nat.choose (n + 2) n = Nat.choose (n + 2) 2 := by
    nth_rw 2 [← Nat.add_sub_cancel n 2]
    exact Nat.choose_symm (by omega : 2 ≤ n + 2)
  rw [hsub, hsymm, Nat.choose_two_right, show n + 2 - 1 = n + 1 from rfl, mul_comm]

/-! ### Section 2: Symmetric Multilinear Jet Relations and Double Induction -/

/-- The `K`-submodule of symmetric `σ`-multilinear forms `E^σ → K`. -/
def symmMultilinearSubmodule (K E : Type*) [CommSemiring K] [AddCommMonoid E] [Module K E]
    (σ : ℕ) : Submodule K (MultilinearMap (RingHom.id K) (fun _ : Fin σ ↦ E) K) where
  carrier := { m | ∀ (π : Equiv.Perm (Fin σ)) (w : Fin σ → E), m (w ∘ π) = m w }
  zero_mem' _ _ := rfl
  add_mem' hm₁ hm₂ π w := by simp [hm₁ π w, hm₂ π w]
  smul_mem' c {_} hm π w := by simp [hm π w]

theorem mem_symmMultilinearSubmodule_iff {K E : Type*} [CommSemiring K] [AddCommMonoid E]
    [Module K E] {σ : ℕ} {m : MultilinearMap (RingHom.id K) (fun _ : Fin σ ↦ E) K} :
    m ∈ symmMultilinearSubmodule K E σ ↔
      ∀ (π : Equiv.Perm (Fin σ)) (w : Fin σ → E), m (w ∘ π) = m w := by
  rfl

/-- Predicate that a symmetric `σ`-multilinear form `m` vanishes whenever any slot equals `u`. -/
def IsKernelDirectional {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E] {σ : ℕ}
    (u : E) (m : symmMultilinearSubmodule K E σ) : Prop :=
  ∀ (w : Fin σ → E) (j : Fin σ), w j = u → m.1 w = 0

theorem isKernelDirectional_iff {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E]
    {σ : ℕ} {u : E} {m : symmMultilinearSubmodule K E σ} :
    IsKernelDirectional u m ↔ ∀ (w : Fin σ → E) (j : Fin σ), w j = u → m.1 w = 0 := by
  rfl

/-- General-position predicate for a `d`-tuple of vectors `v : Fin d → E`: every vector is nonzero
and any `m ≤ finrank K E` vectors with distinct indices are linearly independent over `K`. -/
def IsGeneralPositionVec (K : Type*) [Field K] {E : Type*} [AddCommGroup E] [Module K E]
    {d : ℕ} (v : Fin d → E) : Prop :=
  (∀ i : Fin d, v i ≠ 0) ∧
    ∀ {m : ℕ}, m ≤ Module.finrank K E → ∀ (e : Fin m ↪ Fin d), LinearIndependent K (v ∘ e)

theorem isGeneralPositionVec_iff {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {d : ℕ} {v : Fin d → E} :
    IsGeneralPositionVec K v ↔
      (∀ i : Fin d, v i ≠ 0) ∧
        ∀ {m : ℕ}, m ≤ Module.finrank K E →
          ∀ (e : Fin m ↪ Fin d), LinearIndependent K (v ∘ e) := by
  rfl

/-- The `K`-submodule of symmetric `σ`-jet relations associated to `v : Fin d → E`. -/
def jetRelationSubmodule (K E : Type*) [CommRing K] [AddCommGroup E] [Module K E]
    {d : ℕ} (σ : ℕ) (v : Fin d → E) :
    Submodule K (Fin d → symmMultilinearSubmodule K E σ) where
  carrier :=
    { M | (∀ i : Fin d, IsKernelDirectional (v i) (M i)) ∧
      ∀ w : Fin σ → E, ∑ i : Fin d, (M i).1 w • v i = 0 }
  zero_mem' := ⟨fun _ _ _ _ ↦ rfl, fun _ ↦ by simp⟩
  add_mem' {M₁ M₂} h₁ h₂ := by
    refine ⟨fun i w j hw ↦ ?_, fun w ↦ ?_⟩
    · change (M₁ i).1 w + (M₂ i).1 w = 0
      rw [h₁.1 i w j hw, h₂.1 i w j hw, add_zero]
    · simp_rw [Pi.add_apply, Submodule.coe_add, _root_.add_apply, add_smul,
        Finset.sum_add_distrib, h₁.2 w, h₂.2 w, add_zero]
  smul_mem' c {M} h := by
    refine ⟨fun i w j hw ↦ ?_, fun w ↦ ?_⟩
    · change c * (M i).1 w = 0
      rw [h.1 i w j hw, mul_zero]
    · simp_rw [Pi.smul_apply, Submodule.coe_smul_of_tower, _root_.smul_apply, smul_assoc,
        ← Finset.smul_sum, h.2 w, smul_zero]

theorem mem_jetRelationSubmodule_iff {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    {d σ : ℕ} {v : Fin d → E} {M : Fin d → symmMultilinearSubmodule K E σ} :
    M ∈ jetRelationSubmodule K E σ v ↔
      (∀ i : Fin d, IsKernelDirectional (v i) (M i)) ∧
        ∀ w : Fin σ → E, ∑ i : Fin d, (M i).1 w • v i = 0 := by
  rfl

private def liftSuccPerm {τ : ℕ} (π : Equiv.Perm (Fin τ)) : Equiv.Perm (Fin (τ + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (π j).succ)
  invFun := Fin.cases 0 (fun j ↦ (π.symm j).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

private def curryLeftSymm {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E] {τ : ℕ}
    (u : E) : symmMultilinearSubmodule K E (τ + 1) →ₗ[K] symmMultilinearSubmodule K E τ where
  toFun m :=
    ⟨m.1.curryLeft u, fun π w' ↦ by
      have hcomp : Fin.cons u (w' ∘ π) = (Fin.cons u w') ∘ liftSuccPerm π := by
        funext i
        cases i using Fin.cases <;> rfl
      change m.1 (Fin.cons u (w' ∘ π)) = m.1 (Fin.cons u w')
      rw [hcomp, m.2 (liftSuccPerm π) (Fin.cons u w')]⟩
  map_add' _ _ := by ext w'; rfl
  map_smul' _ _ := by ext w'; rfl

private lemma isKernelDirectional_succ_iff {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    {τ : ℕ} {u : E} {m : symmMultilinearSubmodule K E (τ + 1)} :
    IsKernelDirectional u m ↔ curryLeftSymm u m = 0 := by
  classical
  constructor
  · intro h
    ext w'
    exact h (Fin.cons u w') 0 rfl
  · intro h w j hw
    let π : Equiv.Perm (Fin (τ + 1)) := Equiv.swap 0 j
    have h0 : (w ∘ π) 0 = u := by simp [π, hw]
    have hcons : w ∘ π = Fin.cons u (Fin.tail (w ∘ π)) := by
      rw [← h0]
      exact (Fin.cons_self_tail (w ∘ π)).symm
    rw [← m.2 π w, hcons]
    exact DFunLike.congr_fun (congrArg Subtype.val h) (Fin.tail (w ∘ π))

private lemma isKernelDirectional_update_add_smul {K E : Type*} [CommRing K] [AddCommGroup E]
    [Module K E] {σ : ℕ} {u : E} {m : symmMultilinearSubmodule K E σ}
    (hm : IsKernelDirectional u m) (w : Fin σ → E) (j : Fin σ) (x : E) (c : K) :
    m.1 (Function.update w j (x + c • u)) = m.1 (Function.update w j x) := by
  classical
  rw [m.1.map_update_add, m.1.map_update_smul, hm (Function.update w j u) j (by simp),
    smul_eq_mul, mul_zero, add_zero]

private lemma symm_eq_of_sub_mem_span_singleton {K E : Type*} [CommRing K] [AddCommGroup E]
    [Module K E] {σ : ℕ} {u : E} {m : symmMultilinearSubmodule K E σ}
    (hm : IsKernelDirectional u m) {w₁ w₂ : Fin σ → E}
    (hdiff : ∀ j : Fin σ, w₁ j - w₂ j ∈ Submodule.span K ({u} : Set E)) :
    m.1 w₁ = m.1 w₂ := by
  classical
  suffices ∀ k : ℕ, k ≤ σ →
      m.1 (fun j : Fin σ ↦ if j.1 < k then w₂ j else w₁ j) = m.1 w₁ by
    have hlast := this σ le_rfl
    have heq : (fun j : Fin σ ↦ if j.1 < σ then w₂ j else w₁ j) = w₂ := by
      funext j
      simp [j.2]
    rw [heq] at hlast
    exact hlast.symm
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < σ := Nat.lt_of_succ_le hk
    let jk : Fin σ := ⟨k, hk_lt⟩
    let wk : Fin σ → E := fun j ↦ if j.1 < k then w₂ j else w₁ j
    have hstep_fn : (fun j : Fin σ ↦ if j.1 < k + 1 then w₂ j else w₁ j) =
        Function.update wk jk (w₂ jk) := by
      funext j
      by_cases hj : j = jk
      · subst hj
        simp [jk]
      · have hjv : j.1 ≠ k := fun hv ↦ hj (Fin.ext hv)
        rw [Function.update_of_ne hj]
        by_cases hlt : j.1 < k
        · have hlt' : j.1 < k + 1 := by omega
          simp [wk, hlt, hlt']
        · have hlt' : ¬j.1 < k + 1 := by omega
          simp [wk, hlt, hlt']
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hdiff jk)
    have hw₁_eq : w₁ jk = w₂ jk + c • u := eq_add_of_sub_eq' hc.symm
    have hupd_w₁ : wk = Function.update wk jk (w₁ jk) := by
      funext j
      by_cases hj : j = jk
      · subst hj
        simp [wk, jk]
      · simp [hj]
    have hstep_eq : m.1 (Function.update wk jk (w₂ jk)) = m.1 wk := by
      conv_rhs => rw [hupd_w₁, hw₁_eq, isKernelDirectional_update_add_smul hm]
    rw [hstep_fn, hstep_eq, ih (Nat.le_of_lt hk_lt)]

private lemma finrank_jetRelation_zero {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {d : ℕ} {v : Fin d → E} (hv : IsGeneralPositionVec K v) :
    Module.finrank K (jetRelationSubmodule K E 0 v) ≤ d - Module.finrank K E := by
  let L : (Fin d → K) →ₗ[K] E := Fintype.linearCombination K v
  let eval0 : jetRelationSubmodule K E 0 v →ₗ[K] LinearMap.ker L :=
    { toFun := fun M ↦ ⟨fun i ↦ (M.1 i).1 0, by
        change ∑ i : Fin d, (M.1 i).1 0 • v i = 0
        exact M.2.2 0⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective eval0 := by
    intro M₁ M₂ h
    ext i w
    have hw : w = 0 := Subsingleton.elim w 0
    rw [hw]
    exact congrFun (congrArg Subtype.val h) i
  have hle_ker : Module.finrank K (jetRelationSubmodule K E 0 v) ≤
      Module.finrank K (LinearMap.ker L) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  by_cases hd : d ≤ Module.finrank K E
  · have hli : LinearIndependent K v := hv.2 hd (Function.Embedding.refl (Fin d))
    have hker_bot : LinearMap.ker L = ⊥ := by
      ext c
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      exact ⟨fun hc ↦ funext (Fintype.linearIndependent_iff.mp hli c hc), fun hc ↦ by simp [hc]⟩
    rw [hker_bot, finrank_bot] at hle_ker
    rw [Nat.sub_eq_zero_of_le hd]
    exact hle_ker
  · push Not at hd
    let e : Fin (Module.finrank K E) ↪ Fin d :=
      ⟨fun j ↦ ⟨j.1, Nat.lt_trans j.2 hd⟩, fun a b hab ↦ Fin.ext (by simpa using hab)⟩
    have hli : LinearIndependent K (v ∘ e) := hv.2 le_rfl e
    have hspan_top : Submodule.span K (Set.range (v ∘ e)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hrange_top : LinearMap.range L = ⊤ := by
      rw [eq_top_iff, ← hspan_top, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      classical
      refine ⟨Pi.single (e j) 1, ?_⟩
      simp [L, Fintype.linearCombination_apply]
    have hsum := LinearMap.finrank_range_add_finrank_ker L
    rw [hrange_top, finrank_top, Module.finrank_fin_fun] at hsum
    omega

private lemma isGeneralPositionVec_castSucc {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {d' : ℕ} {v : Fin (d' + 1) → E} (hv : IsGeneralPositionVec K v) :
    IsGeneralPositionVec K (fun j : Fin d' ↦ v j.castSucc) :=
  ⟨fun j ↦ hv.1 j.castSucc, fun hm e ↦ hv.2 hm (e.trans Fin.castSuccEmb)⟩

private lemma two_vec_span_top {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (hn : Module.finrank K E = 2) {d' : ℕ} {v : Fin (d' + 1) → E}
    (hv : IsGeneralPositionVec K v) (j : Fin d') :
    Submodule.span K (Set.range ![v j.castSucc, v (Fin.last d')]) = ⊤ := by
  let e : Fin 2 ↪ Fin (d' + 1) :=
    ⟨![j.castSucc, Fin.last d'], fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab (Fin.castSucc_ne_last j)
      · exact absurd hab.symm (Fin.castSucc_ne_last j)
      · rfl⟩
  have hli : LinearIndependent K (v ∘ e) := hv.2 (by omega) e
  have heq : (v ∘ e) = ![v j.castSucc, v (Fin.last d')] := by
    funext k
    fin_cases k <;> rfl
  rw [heq] at hli
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, Fintype.card_fin, hn]

private lemma isGeneralPositionVec_quotient {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {m' d' : ℕ} (hn : Module.finrank K E = m' + 3)
    {v : Fin (d' + 1) → E} (hv : IsGeneralPositionVec K v) :
    let S := Submodule.span K ({v (Fin.last d')} : Set E)
    Module.finrank K (E ⧸ S) = m' + 2 ∧
      IsGeneralPositionVec K (fun j : Fin d' ↦ S.mkQ (v j.castSucc)) := by
  intro S
  have hu : v (Fin.last d') ≠ 0 := hv.1 (Fin.last d')
  have hfinS : Module.finrank K S = 1 := finrank_span_singleton hu
  have hfinQ : Module.finrank K (E ⧸ S) = m' + 2 := by
    have hq := Submodule.finrank_quotient_add_finrank S
    omega
  refine ⟨hfinQ, ⟨fun j hj0 ↦ ?_, fun {k} hk e ↦ ?_⟩⟩
  · dsimp only at hj0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hj0
    obtain ⟨c, hc⟩ := hj0
    let emb2 : Fin 2 ↪ Fin (d' + 1) :=
      ⟨![j.castSucc, Fin.last d'], fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab (Fin.castSucc_ne_last j)
        · exact absurd hab.symm (Fin.castSucc_ne_last j)
        · rfl⟩
    have hli2 : LinearIndependent K (v ∘ emb2) := hv.2 (by omega) emb2
    have hrel : (1 : K) • (v ∘ emb2) 0 + (-c) • (v ∘ emb2) 1 = 0 := by
      change (1 : K) • v j.castSucc + (-c) • v (Fin.last d') = 0
      rw [one_smul, neg_smul, ← hc, add_neg_cancel]
    have hsum2 : ∑ t : Fin 2, (![(1 : K), -c] t) • (v ∘ emb2) t = 0 := by
      rw [Fin.sum_univ_two]
      exact hrel
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli2 ![1, -c] hsum2 0)
  · rw [hfinQ] at hk
    let embSucc : Fin (k + 1) ↪ Fin (d' + 1) :=
      ⟨Fin.lastCases (Fin.last d') (fun t ↦ (e t).castSucc), fun a b hab ↦ by
        cases a using Fin.lastCases with
        | last =>
          cases b using Fin.lastCases with
          | last => rfl
          | cast tb =>
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
            exact absurd hab.symm (Fin.castSucc_ne_last _)
        | cast ta =>
          cases b using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
            exact absurd hab (Fin.castSucc_ne_last _)
          | cast tb =>
            simp only [Fin.lastCases_castSucc, Fin.castSucc_inj] at hab
            exact congrArg Fin.castSucc (e.injective hab)⟩
    have hli : LinearIndependent K (v ∘ embSucc) := hv.2 (by omega) embSucc
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have hmemS : ∑ s : Fin k, g s • v (e s).castSucc ∈ S := by
      rw [← Submodule.ker_mkQ S, LinearMap.mem_ker, map_sum]
      simpa [Function.comp_apply, map_smul] using hg
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmemS
    let g' : Fin (k + 1) → K := Fin.lastCases (-c) g
    have hemb_cast (x : Fin k) : embSucc x.castSucc = (e x).castSucc := by
      change Fin.lastCases (Fin.last d') (fun t ↦ (e t).castSucc) x.castSucc = (e x).castSucc
      exact Fin.lastCases_castSucc x
    have hemb_last : embSucc (Fin.last k) = Fin.last d' := by
      change Fin.lastCases (Fin.last d') (fun t ↦ (e t).castSucc) (Fin.last k) = Fin.last d'
      exact Fin.lastCases_last
    have hsum : ∑ s : Fin (k + 1), g' s • (v ∘ embSucc) s = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [g', Function.comp_apply, hemb_cast, hemb_last, Fin.lastCases_castSucc,
        Fin.lastCases_last, neg_smul]
      rw [← hc, add_neg_cancel]
    simpa [g'] using Fintype.linearIndependent_iff.mp hli g' hsum t.castSucc

private lemma finrank_jetRelation_aux {K : Type*} [Field K] :
    ∀ (m σ : ℕ) {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E],
      Module.finrank K E = m + 2 →
      ∀ {d : ℕ} {v : Fin d → E}, IsGeneralPositionVec K v →
        Module.finrank K (jetRelationSubmodule K E σ v) ≤
          Nat.choose (m + σ) σ * (d - (m + 2) - σ)
  | m, 0, E, _, _, _, hn, d, v, hv => by
    rw [Nat.add_zero, Nat.choose_zero_right, one_mul, Nat.sub_zero, ← hn]
    exact finrank_jetRelation_zero hv
  | m, τ + 1, E, _, _, _, _, 0, v, _ => by
    have hsub : Subsingleton (jetRelationSubmodule K E (τ + 1) v) :=
      ⟨fun a b ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  | 0, τ + 1, E, _, _, _, hn, d' + 1, v, hv => by
    let u : E := v (Fin.last d')
    let v' : Fin d' → E := fun j ↦ v j.castSucc
    have hv' : IsGeneralPositionVec K v' := isGeneralPositionVec_castSucc hv
    let Φ : jetRelationSubmodule K E (τ + 1) v →ₗ[K] jetRelationSubmodule K E τ v' :=
      { toFun := fun M ↦ ⟨fun j ↦ curryLeftSymm u (M.1 j.castSucc), by
          refine ⟨fun j w' k hwk ↦ ?_, fun w' ↦ ?_⟩
          · exact M.2.1 j.castSucc (Fin.cons u w') k.succ (by simpa using hwk)
          · have hrel := M.2.2 (Fin.cons u w')
            rw [Fin.sum_univ_castSucc] at hrel
            have hlast : (M.1 (Fin.last d')).1 (Fin.cons u w') = 0 :=
              M.2.1 (Fin.last d') (Fin.cons u w') 0 rfl
            rw [hlast, zero_smul, add_zero] at hrel
            exact hrel⟩
        map_add' := fun _ _ ↦ by ext j w'; rfl
        map_smul' := fun _ _ ↦ by ext j w'; rfl }
    have hker : LinearMap.ker Φ = ⊥ := by
      ext M
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      refine ⟨fun hM ↦ ?_, fun hM ↦ by simp [hM]⟩
      have hj_zero : ∀ j : Fin d', M.1 j.castSucc = 0 := by
        intro j
        have hku : IsKernelDirectional u (M.1 j.castSucc) :=
          isKernelDirectional_succ_iff.mpr (congrFun (congrArg Subtype.val hM) j)
        have hkv : IsKernelDirectional (v j.castSucc) (M.1 j.castSucc) := M.2.1 j.castSucc
        have hspan := two_vec_span_top hn hv j
        ext w
        have hmem_top : w 0 ∈ Submodule.span K ({v j.castSucc, u} : Set E) := by
          have hpair : (Set.range ![v j.castSucc, u]) = ({v j.castSucc, u} : Set E) := by
            ext z
            simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨t, rfl⟩
              fin_cases t <;> simp
            · rintro (rfl | rfl)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
          rw [← hpair, hspan]
          exact Submodule.mem_top
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem_top
        have hw_cons : w = Fin.cons (a • v j.castSucc + b • u) (Fin.tail w) := by
          rw [hab]
          exact (Fin.cons_self_tail w).symm
        change (M.1 j.castSucc).1 w = 0
        rw [hw_cons, MultilinearMap.cons_add, MultilinearMap.cons_smul, MultilinearMap.cons_smul,
          hkv (Fin.cons (v j.castSucc) (Fin.tail w)) 0 rfl,
          hku (Fin.cons u (Fin.tail w)) 0 rfl, smul_zero, smul_zero, add_zero]
      have hlast_zero : M.1 (Fin.last d') = 0 := by
        ext w
        have hrel := M.2.2 w
        rw [Fin.sum_univ_castSucc] at hrel
        have hsum0 : ∑ j : Fin d', (M.1 j.castSucc).1 w • v j.castSucc = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [hj_zero j]
          simp
        rw [hsum0, zero_add, smul_eq_zero] at hrel
        exact hrel.resolve_right (hv.1 (Fin.last d'))
      ext i w
      cases i using Fin.lastCases with
      | last => simp [hlast_zero]
      | cast j => simp [hj_zero j]
    have hsum := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hker, finrank_bot, add_zero] at hsum
    have hih := finrank_jetRelation_aux 0 τ hn hv'
    have hle : Module.finrank K (jetRelationSubmodule K E (τ + 1) v) ≤
        Nat.choose (0 + τ) τ * (d' - (0 + 2) - τ) :=
      hsum ▸ (Submodule.finrank_le (LinearMap.range Φ)).trans hih
    have hchoose : Nat.choose (0 + τ) τ * (d' - (0 + 2) - τ) =
        Nat.choose (0 + (τ + 1)) (τ + 1) * (d' + 1 - (0 + 2) - (τ + 1)) := by
      simp only [Nat.zero_add, Nat.choose_self, one_mul]
      omega
    rwa [← hchoose]
  | m' + 1, τ + 1, E, _, _, _, hn, d' + 1, v, hv => by
    let u : E := v (Fin.last d')
    let v' : Fin d' → E := fun j ↦ v j.castSucc
    have hv' : IsGeneralPositionVec K v' := isGeneralPositionVec_castSucc hv
    let Φ : jetRelationSubmodule K E (τ + 1) v →ₗ[K] jetRelationSubmodule K E τ v' :=
      { toFun := fun M ↦ ⟨fun j ↦ curryLeftSymm u (M.1 j.castSucc), by
          refine ⟨fun j w' k hwk ↦ ?_, fun w' ↦ ?_⟩
          · exact M.2.1 j.castSucc (Fin.cons u w') k.succ (by simpa using hwk)
          · have hrel := M.2.2 (Fin.cons u w')
            rw [Fin.sum_univ_castSucc] at hrel
            have hlast : (M.1 (Fin.last d')).1 (Fin.cons u w') = 0 :=
              M.2.1 (Fin.last d') (Fin.cons u w') 0 rfl
            rw [hlast, zero_smul, add_zero] at hrel
            exact hrel⟩
        map_add' := fun _ _ ↦ by ext j w'; rfl
        map_smul' := fun _ _ ↦ by ext j w'; rfl }
    let S := Submodule.span K ({u} : Set E)
    have hQ := isGeneralPositionVec_quotient (m' := m') (by omega : Module.finrank K E = m' + 3) hv
    let vQ : Fin d' → E ⧸ S := fun j ↦ S.mkQ (v j.castSucc)
    obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective S.mkQ S.range_mkQ
    have hsec_eq : ∀ q : E ⧸ S, S.mkQ (sec q) = q := fun q ↦ LinearMap.congr_fun hsec q
    have hsec_sub : ∀ x : E, x - sec (S.mkQ x) ∈ S := by
      intro x
      have hkx : S.mkQ (x - sec (S.mkQ x)) = 0 := by
        rw [map_sub, hsec_eq (S.mkQ x), sub_self]
      have hmem : x - sec (S.mkQ x) ∈ LinearMap.ker S.mkQ := hkx
      rwa [Submodule.ker_mkQ] at hmem
    let descend (m : symmMultilinearSubmodule K E (τ + 1)) :
        symmMultilinearSubmodule K (E ⧸ S) (τ + 1) :=
      ⟨m.1.compLinearMap fun _ ↦ sec, fun π q ↦ m.2 π (sec ∘ q)⟩
    have hdesc_apply {m : symmMultilinearSubmodule K E (τ + 1)}
        (hmu : IsKernelDirectional u m) (w : Fin (τ + 1) → E) :
        (descend m).1 (S.mkQ ∘ w) = m.1 w := by
      symm
      exact symm_eq_of_sub_mem_span_singleton hmu fun r ↦ hsec_sub (w r)
    let Ψker : LinearMap.ker Φ →ₗ[K] jetRelationSubmodule K (E ⧸ S) (τ + 1) vQ :=
      { toFun := fun M ↦ ⟨fun j ↦ descend (M.1.1 j.castSucc), by
          have hku : ∀ j : Fin d', IsKernelDirectional u (M.1.1 j.castSucc) := fun j ↦
            isKernelDirectional_succ_iff.mpr (congrFun (congrArg Subtype.val M.2) j)
          refine ⟨fun j q r hqr ↦ ?_, fun q ↦ ?_⟩
          · classical
            let w : Fin (τ + 1) → E := Function.update (sec ∘ q) r (v j.castSucc)
            have hqw : S.mkQ ∘ w = q := by
              funext s
              by_cases hs : s = r
              · subst hs
                simpa [w, vQ] using hqr.symm
              · simpa [w, hs] using LinearMap.congr_fun hsec (q s)
            rw [← hqw, hdesc_apply (hku j) w]
            exact M.1.2.1 j.castSucc w r (by simp [w])
          · let w : Fin (τ + 1) → E := sec ∘ q
            have hrel := congrArg S.mkQ (M.1.2.2 w)
            rw [Fin.sum_univ_castSucc, map_add, map_sum, map_zero] at hrel
            have hlast0 : S.mkQ ((M.1.1 (Fin.last d')).1 w • u) = 0 := by
              have hu_ker : u ∈ LinearMap.ker S.mkQ := by
                rw [Submodule.ker_mkQ]
                exact Submodule.subset_span (Set.mem_singleton u)
              have huS : S.mkQ u = 0 := hu_ker
              rw [map_smul, huS, smul_zero]
            rw [hlast0, add_zero] at hrel
            simp_rw [map_smul] at hrel
            exact hrel⟩
        map_add' := fun _ _ ↦ by ext j q; rfl
        map_smul' := fun _ _ ↦ by ext j q; rfl }
    have hΨinj : Function.Injective Ψker := by
      intro M₁ M₂ hEq
      have hj_eq : ∀ j : Fin d', M₁.1.1 j.castSucc = M₂.1.1 j.castSucc := by
        intro j
        have hku₁ : IsKernelDirectional u (M₁.1.1 j.castSucc) :=
          isKernelDirectional_succ_iff.mpr (congrFun (congrArg Subtype.val M₁.2) j)
        have hku₂ : IsKernelDirectional u (M₂.1.1 j.castSucc) :=
          isKernelDirectional_succ_iff.mpr (congrFun (congrArg Subtype.val M₂.2) j)
        ext w
        rw [← hdesc_apply hku₁ w, ← hdesc_apply hku₂ w]
        exact DFunLike.congr_fun (congrArg Subtype.val (congrFun (congrArg Subtype.val hEq) j))
          (S.mkQ ∘ w)
      have hlast_eq : M₁.1.1 (Fin.last d') = M₂.1.1 (Fin.last d') := by
        ext w
        have hrel₁ := M₁.1.2.2 w
        have hrel₂ := M₂.1.2.2 w
        rw [Fin.sum_univ_castSucc] at hrel₁ hrel₂
        have hsum_eq : ∑ j : Fin d', (M₁.1.1 j.castSucc).1 w • v j.castSucc =
            ∑ j : Fin d', (M₂.1.1 j.castSucc).1 w • v j.castSucc :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hj_eq j]
        rw [hsum_eq] at hrel₁
        have hdiff : ((M₁.1.1 (Fin.last d')).1 w - (M₂.1.1 (Fin.last d')).1 w) • u = 0 := by
          rw [sub_smul]
          exact sub_eq_zero.mpr (add_left_cancel (hrel₁.trans hrel₂.symm))
        exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (hv.1 (Fin.last d')))
      apply Subtype.ext
      apply Subtype.ext
      funext i
      cases i using Fin.lastCases with
      | last => exact hlast_eq
      | cast j => exact hj_eq j
    have hsum := LinearMap.finrank_range_add_finrank_ker Φ
    have h_range_le : Module.finrank K (LinearMap.range Φ) ≤
        Nat.choose (m' + 1 + τ) τ * (d' - (m' + 1 + 2) - τ) :=
      (Submodule.finrank_le (LinearMap.range Φ)).trans (finrank_jetRelation_aux (m' + 1) τ hn hv')
    have h_ker_le : Module.finrank K (LinearMap.ker Φ) ≤
        Nat.choose (m' + (τ + 1)) (τ + 1) * (d' - (m' + 2) - (τ + 1)) :=
      (LinearMap.finrank_le_finrank_of_injective hΨinj).trans
        (finrank_jetRelation_aux m' (τ + 1) hQ.1 hQ.2)
    have hsub1 : d' - (m' + 1 + 2) - τ = d' + 1 - (m' + 1 + 2) - (τ + 1) := by omega
    have hsub2 : d' - (m' + 2) - (τ + 1) = d' + 1 - (m' + 1 + 2) - (τ + 1) := by omega
    have hpascal : Nat.choose (m' + 1 + τ) τ + Nat.choose (m' + (τ + 1)) (τ + 1) =
        Nat.choose (m' + 1 + (τ + 1)) (τ + 1) := by
      have ha : m' + 1 + τ = (m' + τ) + 1 := by omega
      have hb : m' + (τ + 1) = (m' + τ) + 1 := by omega
      have hc : m' + 1 + (τ + 1) = ((m' + τ) + 1) + 1 := by omega
      rw [ha, hb, hc, ← Nat.choose_succ_succ]
    calc
      Module.finrank K (jetRelationSubmodule K E (τ + 1) v)
        = Module.finrank K (LinearMap.range Φ) + Module.finrank K (LinearMap.ker Φ) := hsum.symm
      _ ≤ Nat.choose (m' + 1 + τ) τ * (d' - (m' + 1 + 2) - τ) +
            Nat.choose (m' + (τ + 1)) (τ + 1) * (d' - (m' + 2) - (τ + 1)) :=
          Nat.add_le_add h_range_le h_ker_le
      _ = (Nat.choose (m' + 1 + τ) τ + Nat.choose (m' + (τ + 1)) (τ + 1)) *
            (d' + 1 - (m' + 1 + 2) - (τ + 1)) := by
          rw [hsub1, hsub2, add_mul]
      _ = Nat.choose (m' + 1 + (τ + 1)) (τ + 1) * (d' + 1 - (m' + 1 + 2) - (τ + 1)) := by
          rw [hpascal]

/-- Over a finite-dimensional vector space `E`, the symmetric `σ`-jet relation space
`jetRelationSubmodule K E σ v` is finite-dimensional. -/
instance instFiniteDimensionalJetRelationSubmodule {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {d : ℕ} (σ : ℕ) (v : Fin d → E) :
    FiniteDimensional K (jetRelationSubmodule K E σ v) :=
  inferInstance

/-- Double-induction bound on the dimension of symmetric `σ`-jet relations for vectors in general
position in a space of dimension `n = finrank K E ≥ 2`. -/
theorem finrank_jetRelationSubmodule_le {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (hn : 2 ≤ Module.finrank K E) {d : ℕ} (σ : ℕ) {v : Fin d → E}
    (hv : IsGeneralPositionVec K v) :
    Module.finrank K (jetRelationSubmodule K E σ v) ≤
      Nat.choose (Module.finrank K E - 2 + σ) σ * (d - Module.finrank K E - σ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank K E = m + 2 := ⟨Module.finrank K E - 2, by omega⟩
  have hsub : Module.finrank K E - 2 = m := by omega
  rw [hsub, hm]
  exact finrank_jetRelation_aux m σ hm hv

/-! ### Section 3: Characteristic-Zero Polarization and Symmetric Taylor Jets -/

private lemma poly_eq_zero_of_eval_eq_zero {K : Type*} [Field K] [CharZero K]
    (P : Polynomial K) (h : ∀ t : K, P.eval t = 0) : P = 0 := by
  classical
  by_contra hne
  let S : Finset K := (Finset.range (P.natDegree + 1)).image Nat.cast
  have hcard : S.card = P.natDegree + 1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub : S ⊆ P.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    exact h t
  have hle1 : S.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le P.roots
  have hle3 : Multiset.card P.roots ≤ P.natDegree := Polynomial.card_roots' P
  omega

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has _ => simp [Finset.sum_insert has]

/-- Over a field `K` of characteristic `0`, any symmetric `σ`-multilinear form `m` vanishing on all
diagonal tuples `(z, ..., z)` vanishes identically on `E^σ`. -/
theorem symmMultilinear_eq_zero_of_diag_eq_zero {K E : Type*} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] :
    ∀ {σ : ℕ} (m : symmMultilinearSubmodule K E σ),
      (∀ z : E, m.1 (fun _ : Fin σ ↦ z) = 0) → m = 0
  | 0, m, h => by
    ext w
    have hw : w = fun _ ↦ 0 := Subsingleton.elim _ _
    rw [hw]
    exact h 0
  | τ + 1, m, h => by
    classical
    have hcurry : ∀ y : E, curryLeftSymm y m = 0 := by
      intro y
      refine symmMultilinear_eq_zero_of_diag_eq_zero (curryLeftSymm y m) fun x ↦ ?_
      let P : Polynomial K :=
        ∑ s : Finset (Fin (τ + 1)),
          Polynomial.monomial s.card (m.1 (s.piecewise (fun _ ↦ y) (fun _ ↦ x)))
      have heval : ∀ t : K, P.eval t = 0 := by
        intro t
        have hexp := m.1.map_add_univ (fun _ : Fin (τ + 1) ↦ t • y) (fun _ : Fin (τ + 1) ↦ x)
        have hsum : (fun _ : Fin (τ + 1) ↦ t • y) + (fun _ : Fin (τ + 1) ↦ x) =
            fun _ : Fin (τ + 1) ↦ t • y + x := rfl
        rw [hsum, h (t • y + x)] at hexp
        change Polynomial.evalRingHom t P = 0
        rw [map_sum]
        have hterms : ∀ s : Finset (Fin (τ + 1)),
            Polynomial.evalRingHom t
              (Polynomial.monomial s.card (m.1 (s.piecewise (fun _ ↦ y) (fun _ ↦ x)))) =
              m.1 (s.piecewise (fun _ ↦ t • y) (fun _ ↦ x)) := by
          intro s
          change (Polynomial.monomial s.card (m.1 (s.piecewise (fun _ ↦ y) (fun _ ↦ x)))).eval t = _
          rw [Polynomial.eval_monomial]
          have hpw : s.piecewise (fun _ : Fin (τ + 1) ↦ t • y) (fun _ ↦ x) =
              fun i ↦ (if i ∈ s then t else 1) •
                (s.piecewise (fun _ : Fin (τ + 1) ↦ y) (fun _ ↦ x) i) := by
            funext i
            by_cases hi : i ∈ s <;> simp [hi]
          have hprod : (∏ i : Fin (τ + 1), if i ∈ s then t else 1) = t ^ s.card := by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Finset.prod_const]
          rw [hpw, m.1.map_smul_univ]
          simp only [RingHom.id_apply]
          rw [hprod, smul_eq_mul, mul_comm]
        simp_rw [hterms]
        exact hexp.symm
      have hP0 : P = 0 := poly_eq_zero_of_eval_eq_zero P heval
      have hcoeff1 : P.coeff 1 = 0 := by rw [hP0, Polynomial.coeff_zero]
      dsimp only [P] at hcoeff1
      rw [coeff_finset_sum] at hcoeff1
      simp only [Polynomial.coeff_monomial_apply] at hcoeff1
      rw [← Finset.sum_filter] at hcoeff1
      have hfilter : (Finset.univ.filter fun s : Finset (Fin (τ + 1)) ↦ s.card = 1) =
          Finset.univ.image (fun k : Fin (τ + 1) ↦ ({k} : Finset (Fin (τ + 1)))) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one,
          Finset.mem_image]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
      rw [hfilter, Finset.sum_image (fun a _ b _ hab ↦ Finset.singleton_injective hab)] at hcoeff1
      have hswap : ∀ k : Fin (τ + 1),
          m.1 (({k} : Finset (Fin (τ + 1))).piecewise (fun _ ↦ y) (fun _ ↦ x)) =
            m.1 (Fin.cons y (fun _ ↦ x)) := by
        intro k
        let π := Equiv.swap (0 : Fin (τ + 1)) k
        have hcomp : (({k} : Finset (Fin (τ + 1))).piecewise (fun _ ↦ y) (fun _ ↦ x)) ∘ π =
            Fin.cons y (fun _ ↦ x) := by
          funext j
          cases j using Fin.cases with
          | zero => simp [π]
          | succ r =>
            have hne : π r.succ ≠ k := by
              intro heq
              have h0 : π 0 = k := Equiv.swap_apply_left 0 k
              exact Fin.succ_ne_zero r (π.injective (heq.trans h0.symm))
            simp [π, hne]
        rw [← m.2 π _, hcomp]
      simp_rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcoeff1
      have hcast_ne : ((τ + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero τ)
      exact (mul_eq_zero.mp hcoeff1).resolve_left hcast_ne
    ext w
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [hw]
    exact DFunLike.congr_fun (congrArg Subtype.val (hcurry (w 0))) (Fin.tail w)

/-- Normalized symmetrization `(σ!)⁻¹ • ∑_{π ∈ Perm(Fin σ)} P ∘ π` of a continuous `σ`-multilinear
form `P`. -/
def symmJetOfMultilinear {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {σ : ℕ} (P : E [×σ]→L[𝕜] 𝕜) : symmMultilinearSubmodule 𝕜 E σ :=
  ⟨(Nat.factorial σ : 𝕜)⁻¹ • ∑ π : Equiv.Perm (Fin σ), P.toMultilinearMap.domDomCongr π,
    fun τ w ↦ by
      simp only [_root_.smul_apply, _root_.sum_apply, MultilinearMap.domDomCongr_apply]
      congr 1
      rw [← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      congr 1
      funext i
      simp⟩

@[simp, grind =]
theorem symmJetOfMultilinear_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {σ : ℕ} (P : E [×σ]→L[𝕜] 𝕜) (w : Fin σ → E) :
    (symmJetOfMultilinear P).1 w =
      (Nat.factorial σ : 𝕜)⁻¹ * ∑ π : Equiv.Perm (Fin σ), P (w ∘ π) := by
  simp only [symmJetOfMultilinear, _root_.smul_apply, _root_.sum_apply,
    MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe, smul_eq_mul]
  rfl

/-- Evaluating `symmJetOfMultilinear P` on a diagonal `(y, ..., y)` recovers `P (y, ..., y)`. -/
theorem symmJetOfMultilinear_diag {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {σ : ℕ} (P : E [×σ]→L[𝕜] 𝕜) (y : E) :
    (symmJetOfMultilinear P).1 (fun _ : Fin σ ↦ y) = P (fun _ : Fin σ ↦ y) := by
  rw [symmJetOfMultilinear_apply]
  have hsum : (∑ π : Equiv.Perm (Fin σ), P ((fun _ : Fin σ ↦ y) ∘ π)) =
      (Nat.factorial σ : 𝕜) * P (fun _ : Fin σ ↦ y) := by
    have hconst : ∀ π : Equiv.Perm (Fin σ), P ((fun _ : Fin σ ↦ y) ∘ π) = P (fun _ : Fin σ ↦ y) :=
      fun _ ↦ rfl
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hne : (Nat.factorial σ : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero σ)
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end CurvilinearWeb
