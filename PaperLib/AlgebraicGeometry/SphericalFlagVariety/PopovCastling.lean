/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Quiver Dual Injectivity and Castling Strong Induction

This module proves the pure linear-algebraic Castling theorem needed for Type $A_l$ generic
multi-transitivity: whenever `1 ≤ p < N`, `3 ≤ n`, and `n * p * (N - p) < N ^ 2`, there exist
`n` subspaces `U_0, ..., U_{n-1} ≤ K^N` of dimension `p` such that the only `n`-tuple of
endomorphisms `F_k : K^N →ₗ[K] K^N` satisfying `range (F k) ≤ U k ≤ ker (F k)` and
`∑ k, F k = 0` is `F = 0`.

## Main declarations

- `TauCeti.PopovProof.exists_dual_vanish_of_not_mem`: separation of a vector from a subspace by
  a linear functional.
- `TauCeti.PopovProof.mem_of_forall_dual_vanish` and
  `TauCeti.PopovProof.mem_iff_forall_dual_vanish`: subspace membership (and biconditional
  characterization) via vanishing of annihilating linear functionals.
- `TauCeti.PopovProof.exists_quiverDualInj_of_ineq`: Castling quiver-vanishing theorem.
- `TauCeti.PopovProof.not_exists_quiverDualInj_two_one_four`: universal boundary obstruction at
  `(N, p, n) = (2, 1, 4)` over any field `K`.
- `TauCeti.PopovProof.exists_quiverDualInj_rat_two_one_three` and
  `TauCeti.PopovProof.not_exists_quiverDualInj_rat_two_one_four`: `ℚ` non-vacuity witness at
  `(2, 1, 3)` and boundary sharpness witness at `(2, 1, 4)`.
-/

public section

namespace TauCeti.PopovProof

universe u

section QuiverCastling

variable (K : Type u) [Field K]

private def IsQuiverDualInjV (V : Type u) [AddCommGroup V] [Module K V] (p n : ℕ) : Prop :=
  ∃ U : Fin n → Submodule K V,
    (∀ k, Module.finrank K (U k) = p) ∧
    ∀ F : Fin n → (V →ₗ[K] V),
      (∀ k, LinearMap.range (F k) ≤ U k) →
      (∀ k, U k ≤ LinearMap.ker (F k)) →
      (∑ k, F k = 0) →
      ∀ k, F k = 0

private def IsQuiverDualInj (N p n : ℕ) : Prop :=
  IsQuiverDualInjV K (Fin N → K) p n

/-- For any vector `v ∉ W` in a `K`-vector space `V`, there exists a linear functional
`α : Module.Dual K V` vanishing on `W` with `α v ≠ 0`. -/
theorem exists_dual_vanish_of_not_mem {V : Type u} [AddCommGroup V] [Module K V]
    (W : Submodule K V) {v : V} (hv : v ∉ W) :
    ∃ α : Module.Dual K V, (∀ w ∈ W, α w = 0) ∧ α v ≠ 0 := by
  let q := Submodule.mkQ W
  have hqv : q v ≠ 0 := by rwa [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let b := Module.Basis.ofVectorSpace K (V ⧸ W)
  have hrep : b.repr (q v) ≠ 0 := fun h ↦ hqv (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrep
  refine ⟨(b.coord idx).comp q, fun w hw ↦ ?_, hidx⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]

/-- A vector `v` lies in a subspace `W ≤ V` if every linear functional on `V` vanishing on `W`
also vanishes at `v`. -/
theorem mem_of_forall_dual_vanish {V : Type u} [AddCommGroup V] [Module K V]
    (W : Submodule K V) (v : V)
    (h : ∀ α : Module.Dual K V, (∀ w ∈ W, α w = 0) → α v = 0) : v ∈ W := by
  by_contra hv
  obtain ⟨α, hW, hne⟩ := exists_dual_vanish_of_not_mem K W hv
  exact hne (h α hW)

/-- A vector `v` lies in a subspace `W ≤ V` if and only if every linear functional on `V` vanishing
on `W` also vanishes at `v`. -/
theorem mem_iff_forall_dual_vanish {V : Type u} [AddCommGroup V] [Module K V]
    (W : Submodule K V) (v : V) :
    v ∈ W ↔ ∀ α : Module.Dual K V, (∀ w ∈ W, α w = 0) → α v = 0 :=
  ⟨fun hv _ hW ↦ hW v hv, mem_of_forall_dual_vanish K W v⟩

private lemma exists_comp_eq_of_ker_le {V U W : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (p : V →ₗ[K] U) (hp : Function.Surjective p)
    (f : V →ₗ[K] W) (hker : LinearMap.ker p ≤ LinearMap.ker f) :
    ∃ g : U →ₗ[K] W, ∀ v : V, g (p v) = f v := by
  let e : (V ⧸ LinearMap.ker p) ≃ₗ[K] U :=
    (p.quotKerEquivRange).trans (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hp))
  refine ⟨(Submodule.liftQ (LinearMap.ker p) f hker).comp e.symm.toLinearMap, fun v ↦ ?_⟩
  have he : e.symm (p v) = Submodule.Quotient.mk v := by
    apply e.injective
    simp [e]
  simp [he]

private lemma isQuiverDualInjV_of_equiv {V W : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) {p n : ℕ}
    (h : IsQuiverDualInjV K V p n) :
    IsQuiverDualInjV K W p n := by
  obtain ⟨U, hdim, hinj⟩ := h
  refine ⟨fun k ↦ (U k).map e.toLinearMap, fun k ↦ ?_, fun F hrange hker hsum k ↦ ?_⟩
  · rw [← hdim k]
    exact LinearEquiv.finrank_map_eq e (U k)
  · let F' : Fin n → (V →ₗ[K] V) :=
      fun j ↦ e.symm.toLinearMap.comp ((F j).comp e.toLinearMap)
    have hrange' : ∀ j, LinearMap.range (F' j) ≤ U j := by
      intro j
      rintro _ ⟨v, rfl⟩
      obtain ⟨u, hu, heu⟩ := hrange j ⟨e v, rfl⟩
      have : e.symm (F j (e v)) = u := by rw [← heu]; exact e.symm_apply_apply u
      simpa [F', this] using hu
    have hker' : ∀ j, U j ≤ LinearMap.ker (F' j) := by
      intro j u hu
      have h0 : F j (e u) = 0 := hker j ⟨u, hu, rfl⟩
      simp [F', h0]
    have hsum' : ∑ j, F' j = 0 := by
      ext v
      have hv := congrArg (fun T : W →ₗ[K] W ↦ e.symm (T (e v))) hsum
      simpa [F', LinearMap.sum_apply, map_sum] using hv
    have hFk' := hinj F' hrange' hker' hsum' k
    ext w
    have hw := congrArg (fun T : V →ₗ[K] V ↦ e (T (e.symm w))) hFk'
    simpa [F'] using hw

private lemma isQuiverDualInj_dual {N p n : ℕ}
    (h : IsQuiverDualInj K N p n) :
    IsQuiverDualInj K N (N - p) n := by
  let V := Fin N → K
  obtain ⟨U, hdim, hinj⟩ := h
  have hdual : IsQuiverDualInjV K (Module.Dual K V) (N - p) n := by
    refine ⟨fun k ↦ (U k).dualAnnihilator, fun k ↦ ?_, fun G hrange hker hsum k ↦ ?_⟩
    · have hadd := Subspace.finrank_add_finrank_dualAnnihilator_eq (U k)
      rw [hdim k, Module.finrank_fin_fun] at hadd
      exact Nat.eq_sub_of_add_eq' hadd
    · let ev := Module.evalEquiv K V
      let F : Fin n → (V →ₗ[K] V) :=
        fun j ↦ ev.symm.toLinearMap.comp ((G j).dualMap.comp ev.toLinearMap)
      have hpair (j : Fin n) (α : Module.Dual K V) (v : V) : α (F j v) = G j α v := by
        have h1 : ev (F j v) = (G j).dualMap (ev v) := by
          simp [F]
        exact congrArg (fun φ : Module.Dual K (Module.Dual K V) ↦ φ α) h1
      have hrange' : ∀ j, LinearMap.range (F j) ≤ U j := by
        intro j
        rintro _ ⟨v, rfl⟩
        refine mem_of_forall_dual_vanish K (U j) (F j v) fun α hα ↦ ?_
        rw [hpair j α v]
        have hGα : G j α = 0 := hker j ((Submodule.mem_dualAnnihilator α).mpr hα)
        simp [hGα]
      have hker' : ∀ j, U j ≤ LinearMap.ker (F j) := by
        intro j u hu
        rw [LinearMap.mem_ker]
        ext a
        have h0 := hpair j (LinearMap.proj a) u
        have hmem : G j (LinearMap.proj a) ∈ (U j).dualAnnihilator :=
          hrange j ⟨LinearMap.proj a, rfl⟩
        have hgu : G j (LinearMap.proj a) u = 0 :=
          (Submodule.mem_dualAnnihilator _).mp hmem u hu
        rw [hgu, LinearMap.proj_apply] at h0
        exact h0
      have hsum' : ∑ j, F j = 0 := by
        apply LinearMap.ext; intro v; ext a
        have h0 : (LinearMap.proj a : Module.Dual K V) ((∑ j, F j) v) = 0 := by
          rw [LinearMap.sum_apply, map_sum]
          simp_rw [hpair]
          have hs := congrArg (fun T : Module.Dual K V →ₗ[K] Module.Dual K V ↦
            T (LinearMap.proj a) v) hsum
          simpa [LinearMap.sum_apply] using hs
        rw [LinearMap.proj_apply] at h0
        exact h0
      have hFk := hinj F hrange' hker' hsum' k
      apply LinearMap.ext; intro α; apply LinearMap.ext; intro v
      rw [← hpair k α v, hFk]
      simp
  let eDual : Module.Dual K V ≃ₗ[K] V :=
    (Pi.basisFun K (Fin N)).dualBasis.equiv (Pi.basisFun K (Fin N)) (Equiv.refl _)
  exact isQuiverDualInjV_of_equiv K eDual hdual

private lemma isQuiverDualInj_base {N p n : ℕ} (hp1 : 1 ≤ p) (hn3 : 3 ≤ n)
    (hle : (n - 1) * p ≤ N) :
    IsQuiverDualInj K N p n := by
  let e : Fin N → (Fin N → K) := fun a ↦ Pi.single a 1
  let block (k : Fin (n - 1)) : Submodule K (Fin N → K) :=
    Submodule.span K (Set.range fun s : Fin p ↦ e ⟨k.1 * p + s.1, by
      have : (k.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
      nlinarith [s.2]⟩)
  have hmem_block (k : Fin (n - 1)) (v : Fin N → K) :
      v ∈ block k ↔
        ∀ a : Fin N, ¬ (k.1 * p ≤ a.1 ∧ a.1 < (k.1 + 1) * p) → v a = 0 := by
    constructor
    · intro hv
      refine Submodule.span_induction
        (p := fun w _ ↦ ∀ a : Fin N, ¬ (k.1 * p ≤ a.1 ∧ a.1 < (k.1 + 1) * p) → w a = 0)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨s, rfl⟩ a ha
        simp only [e, Pi.single_apply]
        split_ifs with heq
        · exfalso; apply ha; subst heq; exact ⟨Nat.le_add_right _ _, by nlinarith [s.2]⟩
        · rfl
      · intro _ _; rfl
      · intro x y _ _ hx hy a ha; simp [hx a ha, hy a ha]
      · intro c x _ hx a ha; simp [hx a ha]
    · intro hv
      have hsum : v = ∑ s : Fin p,
          v ⟨k.1 * p + s.1, by
            have : (k.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
            nlinarith [s.2]⟩ •
          e ⟨k.1 * p + s.1, by
            have : (k.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
            nlinarith [s.2]⟩ := by
        ext a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
        by_cases ha : k.1 * p ≤ a.1 ∧ a.1 < (k.1 + 1) * p
        · let s₀ : Fin p := ⟨a.1 - k.1 * p, by
            have : (k.1 + 1) * p = k.1 * p + p := by ring
            omega⟩
          rw [Finset.sum_eq_single s₀]
          · have hidx : (⟨k.1 * p + s₀.1, by
                have : (k.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
                nlinarith [s₀.2]⟩ : Fin N) = a := Fin.ext (Nat.add_sub_of_le ha.1)
            simp [hidx]
          · intro s _ hs
            have hne : a ≠ ⟨k.1 * p + s.1, by
                have : (k.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
                nlinarith [s.2]⟩ := by
              intro h; apply hs; apply Fin.ext
              have := congrArg Fin.val h; simp [s₀] at this ⊢; omega
            simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
        · rw [hv a ha]
          symm
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hne : a ≠ ⟨k.1 * p + s.1, by
              have : (k.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
              nlinarith [s.2]⟩ := by
            intro h; apply ha; have := congrArg Fin.val h; simp at this
            exact ⟨by omega, by nlinarith [s.2]⟩
          simp [hne]
      rw [hsum]
      exact Submodule.sum_mem _ fun s _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hfin_block (k : Fin (n - 1)) : Module.finrank K (block k) = p := by
    let v : Fin p → (Fin N → K) := fun s ↦ e ⟨k.1 * p + s.1, by
      have : (k.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
      nlinarith [s.2]⟩
    have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc s
      have hs := congrFun hc ⟨k.1 * p + s.1, by
        have : (k.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
        nlinarith [s.2]⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, e,
        Pi.single_apply] at hs
      rw [Finset.sum_eq_single s] at hs
      · simpa using hs
      · intro s' _ hne
        rw [ite_eq_right, mul_zero]
        intro h; apply hne; apply Fin.ext
        have := congrArg Fin.val h; simp at this; omega
      · intro hnot; exact absurd (Finset.mem_univ s) hnot
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin p)
  by_cases hnp : n * p ≤ N
  · -- Case A: `n * p ≤ N`, all `n` blocks are pairwise disjoint
    let U : Fin n → Submodule K (Fin N → K) := fun k ↦
      Submodule.span K (Set.range fun s : Fin p ↦ e ⟨k.1 * p + s.1, by
        have : (k.1 + 1) * p ≤ n * p := Nat.mul_le_mul_right p (by omega)
        nlinarith [s.2]⟩)
    have hmemU (k : Fin n) (v : Fin N → K) (hv : v ∈ U k) (a : Fin N)
        (ha : ¬ (k.1 * p ≤ a.1 ∧ a.1 < (k.1 + 1) * p)) : v a = 0 := by
      refine Submodule.span_induction
        (p := fun w _ ↦ w a = 0) ?_ rfl (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
        (fun c _ _ hx ↦ by simp [hx]) hv
      rintro _ ⟨s, rfl⟩
      simp only [e, Pi.single_apply]
      split_ifs with heq
      · exfalso; apply ha; subst heq; exact ⟨Nat.le_add_right _ _, by nlinarith [s.2]⟩
      · rfl
    refine ⟨U, fun k ↦ ?_, fun F hrange _ hsum k ↦ ?_⟩
    · let v : Fin p → (Fin N → K) := fun s ↦ e ⟨k.1 * p + s.1, by
        have : (k.1 + 1) * p ≤ n * p := Nat.mul_le_mul_right p (by omega)
        nlinarith [s.2]⟩
      have hli : LinearIndependent K v := by
        rw [Fintype.linearIndependent_iff]
        intro c hc s
        have hs := congrFun hc ⟨k.1 * p + s.1, by
          have : (k.1 + 1) * p ≤ n * p := Nat.mul_le_mul_right p (by omega)
          nlinarith [s.2]⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, e,
          Pi.single_apply] at hs
        rw [Finset.sum_eq_single s] at hs
        · simpa using hs
        · intro s' _ hne
          rw [ite_eq_right, mul_zero]
          intro h; apply hne; apply Fin.ext
          have := congrArg Fin.val h; simp at this; omega
        · intro hnot; exact absurd (Finset.mem_univ s) hnot
      exact (finrank_span_eq_card hli).trans (Fintype.card_fin p)
    · apply LinearMap.ext; intro v; ext a
      by_cases ha : k.1 * p ≤ a.1 ∧ a.1 < (k.1 + 1) * p
      · have h0 := congrArg (fun T : (Fin N → K) →ₗ[K] (Fin N → K) ↦ T v a) hsum
        simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.zero_apply, Pi.zero_apply] at h0
        rw [Finset.sum_eq_single k] at h0
        · exact h0
        · intro j _ hjk
          refine hmemU j (F j v) (hrange j ⟨v, rfl⟩) a ?_
          intro hja
          have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (j.1 + 1) * p ≤ k.1 * p := Nat.mul_le_mul_right p (by omega)
            omega
          · have : (k.1 + 1) * p ≤ j.1 * p := Nat.mul_le_mul_right p (by omega)
            omega
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      · exact hmemU k (F k v) (hrange k ⟨v, rfl⟩) a ha
  · -- Case B: `(n - 1) * p ≤ N < n * p`
    let m := N - (n - 1) * p
    have hm_lt : m < p := by
      have : (n - 1) * p + p = n * p := by
        have hn1 : n - 1 + 1 = n := by omega
        calc (n - 1) * p + p = (n - 1 + 1) * p := by ring
          _ = n * p := by rw [hn1]
      omega
    let r := p - m
    have hmr : m + r = p := by omega
    let w : Fin m → (Fin N → K) := fun t ↦ e ⟨(n - 1) * p + t.1, by omega⟩
    let d : Fin r → (Fin N → K) := fun s ↦
      ∑ j : Fin (n - 1), e ⟨j.1 * p + s.1, by
        have : (j.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
        nlinarith [s.2]⟩
    let wd : Fin m ⊕ Fin r → (Fin N → K) := Sum.elim w d
    let Ulast : Submodule K (Fin N → K) := Submodule.span K (Set.range wd)
    have hwd_li : LinearIndependent K wd := by
      rw [Fintype.linearIndependent_iff]
      intro c hc idx
      cases idx with
      | inl t =>
        have ht := congrFun hc ⟨(n - 1) * p + t.1, by omega⟩
        simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, wd, Sum.elim_inl, Sum.elim_inr] at ht
        have hd0 : (∑ s : Fin r, c (.inr s) * d s ⟨(n - 1) * p + t.1, by omega⟩) = 0 := by
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have : d s ⟨(n - 1) * p + t.1, by omega⟩ = 0 := by
            simp only [d, Finset.sum_apply, e, Pi.single_apply]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hne : (⟨(n - 1) * p + t.1, by omega⟩ : Fin N) ≠
                ⟨j.1 * p + s.1, by
                  have : (j.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
                  nlinarith [s.2]⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this
              have : (j.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
              nlinarith [s.2]
            simp [hne]
          rw [this, mul_zero]
        rw [hd0, add_zero, Finset.sum_eq_single t] at ht
        · simpa [w, e] using ht
        · intro t' _ hne
          have : (⟨(n - 1) * p + t.1, by omega⟩ : Fin N) ≠
              ⟨(n - 1) * p + t'.1, by omega⟩ := by
            intro h; apply hne; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
          simp [w, e, this]
        · intro hnot; exact absurd (Finset.mem_univ t) hnot
      | inr s =>
        have hpos : 0 < n - 1 := by omega
        have hs := congrFun hc ⟨s.1, by
          have : p ≤ (n - 1) * p := Nat.le_mul_of_pos_left p hpos
          omega⟩
        simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, wd, Sum.elim_inl, Sum.elim_inr] at hs
        have hw0 : (∑ t : Fin m, c (.inl t) * w t ⟨s.1, by
            have : p ≤ (n - 1) * p := Nat.le_mul_of_pos_left p hpos; omega⟩) = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          have hne : (⟨s.1, by
              have : p ≤ (n - 1) * p := Nat.le_mul_of_pos_left p hpos; omega⟩ : Fin N) ≠
              ⟨(n - 1) * p + t.1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this
            have : p ≤ (n - 1) * p := Nat.le_mul_of_pos_left p hpos
            omega
          simp [w, e, hne]
        rw [hw0, zero_add, Finset.sum_eq_single s] at hs
        · have hd1 : d s ⟨s.1, by
              have : p ≤ (n - 1) * p := Nat.le_mul_of_pos_left p hpos; omega⟩ = 1 := by
            simp only [d, Finset.sum_apply, e, Pi.single_apply]
            rw [Finset.sum_eq_single (⟨0, hpos⟩ : Fin (n - 1))]
            · simp
            · intro j _ hj0
              have hjpos : 1 ≤ j.1 := by
                have : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
                omega
              rw [ite_eq_right]
              intro h; have := congrArg Fin.val h; simp at this
              omega
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          simpa [hd1] using hs
        · intro s' _ hne
          have hd0 : d s' ⟨s.1, by
              have : p ≤ (n - 1) * p := Nat.le_mul_of_pos_left p hpos; omega⟩ = 0 := by
            simp only [d, Finset.sum_apply, e, Pi.single_apply]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [ite_eq_right]
            intro h; have := congrArg Fin.val h; dsimp only at this
            by_cases hj : j.1 = 0
            · rw [hj, zero_mul, zero_add] at this
              exact hne (Fin.ext this.symm)
            · have : p ≤ j.1 * p := Nat.le_mul_of_pos_left p (by omega)
              omega
          rw [hd0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ s) hnot
    let U : Fin n → Submodule K (Fin N → K) := fun k ↦
      if hk : k.1 < n - 1 then block ⟨k.1, hk⟩ else Ulast
    let klast : Fin n := ⟨n - 1, by omega⟩
    have hU_last : U klast = Ulast := by simp [U, klast]
    refine ⟨U, fun k ↦ ?_, fun F hrange hker hsum ↦ ?_⟩
    · by_cases hk : k.1 < n - 1
      · have hUk : U k = block ⟨k.1, hk⟩ := by simp [U, hk]
        rw [hUk]
        exact hfin_block ⟨k.1, hk⟩
      · have hUk : U k = Ulast := by simp [U, hk]
        rw [hUk]
        dsimp only [Ulast]
        rw [finrank_span_eq_card hwd_li, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_fin, hmr]
    · -- Step B1: `F klast = 0`
      have hFlast_eq (v : Fin N → K) :
          F klast v = -∑ j : Fin (n - 1), F ⟨j.1, by omega⟩ v := by
        have h0 := congrArg (fun T : (Fin N → K) →ₗ[K] (Fin N → K) ↦ T v) hsum
        rw [LinearMap.sum_apply, LinearMap.zero_apply] at h0
        have hsplit : ∑ k : Fin n, F k v =
            (∑ j : Fin (n - 1), F ⟨j.1, by omega⟩ v) + F klast v := by
          have hfin : (Finset.univ : Finset (Fin n)).sum (fun k ↦ F k v) =
              (Finset.univ.erase klast).sum (fun k ↦ F k v) + F klast v :=
            (Finset.sum_erase_add _ _ (Finset.mem_univ klast)).symm
          rw [hfin]
          congr 1
          refine (Finset.sum_nbij (fun j : Fin (n - 1) ↦ (⟨j.1, by omega⟩ : Fin n))
            (fun j _ ↦ Finset.mem_erase.mpr ⟨by
              intro h; have := congrArg Fin.val h; simp [klast] at this; omega,
              Finset.mem_univ _⟩)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun k hk ↦ by
              have hne : k ≠ klast := (Finset.mem_erase.mp hk).1
              have hlt : k.1 < n - 1 := by
                have : k.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
                omega
              exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ ↦ rfl)).symm
        rw [hsplit] at h0
        exact eq_neg_of_add_eq_zero_right h0
      -- Express any `u ∈ Ulast` vanishing on `≥ (n - 1) * p` in the `d` basis
      have hUlast_coord (u : Fin N → K) (hu : u ∈ Ulast)
          (htail : ∀ t : Fin m, u ⟨(n - 1) * p + t.1, by omega⟩ = 0) :
          ∃ c : Fin r → K, u = ∑ s : Fin r, c s • d s := by
        let bU := Module.Basis.span hwd_li
        let cfull := bU.repr ⟨u, hu⟩
        have hu_eq : u = ∑ idx : Fin m ⊕ Fin r, cfull idx • wd idx := by
          have hrep := congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩)
          simpa [bU, Module.Basis.span_apply] using hrep.symm
        have hc_inl : ∀ t : Fin m, cfull (.inl t) = 0 := by
          intro t
          have ht := htail t
          rw [hu_eq, Finset.sum_apply, Fintype.sum_sum_type] at ht
          have hd0 : (∑ s : Fin r, (cfull (.inr s) • wd (.inr s))
              ⟨(n - 1) * p + t.1, by omega⟩) = 0 := by
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul, wd, Sum.elim_inr, d, Finset.sum_apply, e,
              Pi.single_apply]
            have : (∑ j : Fin (n - 1), if (⟨(n - 1) * p + t.1, by omega⟩ : Fin N) =
                ⟨j.1 * p + s.1, by
                  have : (j.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
                  nlinarith [s.2]⟩ then (1 : K) else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [ite_eq_right]
              intro h; have := congrArg Fin.val h; dsimp only at this
              have : (j.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
              nlinarith [s.2]
            rw [this, mul_zero]
          rw [hd0, add_zero, Finset.sum_eq_single t] at ht
          · simpa [wd, w, e] using ht
          · intro t' _ hne
            have : (⟨(n - 1) * p + t.1, by omega⟩ : Fin N) ≠
                ⟨(n - 1) * p + t'.1, by omega⟩ := by
              intro h; apply hne; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
            simp [wd, w, e, this]
          · intro hnot; exact absurd (Finset.mem_univ t) hnot
        refine ⟨fun s ↦ cfull (.inr s), ?_⟩
        rw [hu_eq, Fintype.sum_sum_type]
        have h0 : (∑ t : Fin m, cfull (.inl t) • wd (.inl t)) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by rw [hc_inl t, zero_smul]
        rw [h0, zero_add]
        rfl
      have hFlast_zero : F klast = 0 := by
        apply LinearMap.ext
        intro v
        -- Show `F klast` vanishes on every standard basis vector `e a`
        have hv_span : v = ∑ a : Fin N, v a • e a := by
          ext b; simp [e, Pi.single_apply]
        rw [hv_span, map_sum]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [map_smul]
        suffices h0 : F klast (e a) = 0 by rw [h0, smul_zero]
        by_cases ha : a.1 < (n - 1) * p
        · -- `e a ∈ block j₀` for `j₀ = a / p`
          let j₀ : Fin (n - 1) := ⟨a.1 / p, by
            have := Nat.div_lt_iff_lt_mul (by omega : 0 < p) |>.mpr ha
            exact this⟩
          have hea_mem : e a ∈ block j₀ := by
            rw [hmem_block]
            intro b hb
            simp only [e, Pi.single_apply]
            split_ifs with heq
            · rw [heq] at hb; exfalso; apply hb
              have hdiv := Nat.div_add_mod a.1 p
              have hmod := Nat.mod_lt a.1 (by omega : 0 < p)
              have hmul : j₀.1 * p = p * (a.1 / p) := by simp [j₀, mul_comm]
              exact ⟨by omega, by nlinarith⟩
            · rfl
          have hFj0 : F ⟨j₀.1, by omega⟩ (e a) = 0 := by
            have hmem : e a ∈ U ⟨j₀.1, by omega⟩ := by simp [U, j₀.2, hea_mem]
            exact hker ⟨j₀.1, by omega⟩ hmem
          have htail : ∀ t : Fin m, F klast (e a) ⟨(n - 1) * p + t.1, by omega⟩ = 0 := by
            intro t
            rw [hFlast_eq, Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hmem : F ⟨j.1, by omega⟩ (e a) ∈ block j := by
              have := hrange ⟨j.1, by omega⟩ ⟨e a, rfl⟩
              simpa [U, j.2] using this
            refine (hmem_block j _).mp hmem _ ?_
            intro hbad
            have : (j.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
            dsimp only at hbad
            omega
          have hUmem : F klast (e a) ∈ Ulast := by
            rw [← hU_last]; exact hrange klast ⟨e a, rfl⟩
          obtain ⟨c, hc⟩ := hUlast_coord (F klast (e a)) hUmem htail
          have hc0 : ∀ s : Fin r, c s = 0 := by
            intro s
            let idx : Fin N := ⟨j₀.1 * p + s.1, by
              have : (j₀.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
              nlinarith [s.2]⟩
            have hLHS : F klast (e a) idx = c s := by
              rw [hc, Finset.sum_apply, Finset.sum_eq_single s]
              · simp only [Pi.smul_apply, smul_eq_mul, d, Finset.sum_apply, e, Pi.single_apply]
                rw [Finset.sum_eq_single j₀]
                · simp [idx]
                · intro j _ hne
                  rw [ite_eq_right]
                  intro h; apply hne; apply Fin.ext
                  have := congrArg Fin.val h; dsimp only [idx] at this
                  have : j₀.1 * p = j.1 * p := by omega
                  exact Nat.eq_of_mul_eq_mul_right (by omega) this.symm
                · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
              · intro s' _ hne
                simp only [Pi.smul_apply, smul_eq_mul, d, Finset.sum_apply, e, Pi.single_apply]
                have hzero_sum : (∑ j : Fin (n - 1),
                    if idx = ⟨j.1 * p + s'.1, by
                      have : (j.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p (by omega)
                      nlinarith [s'.2]⟩ then (1 : K) else 0) = 0 := by
                  refine Finset.sum_eq_zero fun j _ ↦ ?_
                  rw [ite_eq_right]
                  intro h; have := congrArg Fin.val h; dsimp only [idx] at this
                  by_cases hj : j.1 = j₀.1
                  · rw [hj] at this; exact hne (Fin.ext (by omega))
                  · rcases lt_or_gt_of_ne hj with hlt | hgt
                    · have : (j.1 + 1) * p ≤ j₀.1 * p := Nat.mul_le_mul_right p (by omega)
                      nlinarith [s'.2]
                    · have : (j₀.1 + 1) * p ≤ j.1 * p := Nat.mul_le_mul_right p (by omega)
                      nlinarith [s.2]
                rw [hzero_sum, mul_zero]
              · intro hnot; exact absurd (Finset.mem_univ s) hnot
            have hRHS : F klast (e a) idx = 0 := by
              rw [hFlast_eq, Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              by_cases hj : j = j₀
              · subst hj; simp [hFj0]
              · have hmem : F ⟨j.1, by omega⟩ (e a) ∈ block j := by
                  have := hrange ⟨j.1, by omega⟩ ⟨e a, rfl⟩
                  simpa [U, j.2] using this
                refine (hmem_block j _).mp hmem idx ?_
                intro hbad
                have hne : j.1 ≠ j₀.1 := fun h ↦ hj (Fin.ext h)
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have : (j.1 + 1) * p ≤ j₀.1 * p := Nat.mul_le_mul_right p (by omega)
                  simp [idx] at hbad; omega
                · have : (j₀.1 + 1) * p ≤ j.1 * p := Nat.mul_le_mul_right p (by omega)
                  simp [idx] at hbad; nlinarith [s.2]
            exact hLHS.symm.trans hRHS
          rw [hc]
          exact Finset.sum_eq_zero fun s _ ↦ by rw [hc0 s, zero_smul]
        · -- `a ≥ (n - 1) * p`, so `e a = w t ∈ Ulast = U klast`
          let t : Fin m := ⟨a.1 - (n - 1) * p, by omega⟩
          have hea : e a = wd (.inl t) := by
            dsimp only [wd, Sum.elim_inl, w]
            congr 1; exact Fin.ext (by simp [t]; omega)
          have hmem : e a ∈ U klast := by
            rw [hU_last, hea]; exact Submodule.subset_span ⟨.inl t, rfl⟩
          exact hker klast hmem
      -- Step B2: `F k = 0` for all `k`
      intro k
      by_cases hk : k = klast
      · subst hk; exact hFlast_zero
      · have hlt : k.1 < n - 1 := by
          have : k.1 ≠ n - 1 := fun h ↦ hk (Fin.ext h)
          omega
        let k' : Fin (n - 1) := ⟨k.1, hlt⟩
        apply LinearMap.ext; intro v; ext a
        have hmem_k : F k v ∈ block k' := by
          have := hrange k ⟨v, rfl⟩
          simpa [U, hlt, k'] using this
        by_cases ha : k'.1 * p ≤ a.1 ∧ a.1 < (k'.1 + 1) * p
        · have h0 := congrArg (fun T : (Fin N → K) →ₗ[K] (Fin N → K) ↦ T v a) hsum
          simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.zero_apply,
            Pi.zero_apply] at h0
          rw [Finset.sum_eq_single k] at h0
          · exact h0
          · intro j _ hjk
            by_cases hj : j = klast
            · subst hj; simp [hFlast_zero]
            · have hjlt : j.1 < n - 1 := by
                have : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h)
                omega
              have hmem_j : F j v ∈ block ⟨j.1, hjlt⟩ := by
                have := hrange j ⟨v, rfl⟩
                simpa [U, hjlt] using this
              refine (hmem_block ⟨j.1, hjlt⟩ _).mp hmem_j a ?_
              intro hja
              have hne : j.1 ≠ k'.1 := fun h ↦ hjk (Fin.ext (by simpa [k'] using h))
              rcases lt_or_gt_of_ne hne with h1 | h2
              · have : (j.1 + 1) * p ≤ k'.1 * p := Nat.mul_le_mul_right p (by omega)
                dsimp only at hja
                omega
              · have : (k'.1 + 1) * p ≤ j.1 * p := Nat.mul_le_mul_right p (by omega)
                dsimp only at hja
                omega
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        · exact (hmem_block k' _).mp hmem_k a ha

private lemma isQuiverDualInj_castling {N p n : ℕ} (hp1 : 1 ≤ p) (hn3 : 3 ≤ n)
    (h2p : 2 * p ≤ N) (hlt : N < (n - 1) * p)
    (hIH : IsQuiverDualInj K (n * p - N) p n) :
    IsQuiverDualInj K N p n := by
  let N' := n * p - N
  have hN'_add : N' + N = n * p := by
    have : (n - 1) * p ≤ n * p := Nat.mul_le_mul_right p (Nat.sub_le n 1)
    omega
  have hN'_lt : N' < (n - 1) * p := by
    have h1 : (n - 1) * p + p = n * p := by
      have : n - 1 + 1 = n := by omega
      calc (n - 1) * p + p = (n - 1 + 1) * p := by ring
        _ = n * p := by rw [this]
    omega
  let W := Fin N' → K
  obtain ⟨U', hdim', hinj'⟩ := hIH
  -- Key surjectivity lemma: for every `k : Fin n`, `⨆ j ≠ k, U' j = ⊤`
  have hsup_top : ∀ k : Fin n, (⨆ (j : Fin n) (_ : j ≠ k), U' j) = ⊤ := by
    intro k
    by_contra hne_top
    let H : Submodule K W := ⨆ (j : Fin n) (_ : j ≠ k), U' j
    have hfinH : Module.finrank K H < N' := by
      have hlt' := Submodule.finrank_lt hne_top
      simpa [W, Module.finrank_fin_fun] using hlt'
    let Dom := ∀ j : {j : Fin n // j ≠ k}, U' j.1
    let S : Dom →ₗ[K] H :=
      { toFun := fun u ↦ ⟨∑ j : {j : Fin n // j ≠ k}, (u j).1,
          Submodule.sum_mem _ fun j _ ↦
            (le_iSup₂ (f := fun (j : Fin n) (_ : j ≠ k) ↦ U' j) j.1 j.2) (u j).2⟩
        map_add' := fun u₁ u₂ ↦ Subtype.ext (by
          change (∑ j, ((u₁ + u₂) j).1) = (∑ j, (u₁ j).1) + (∑ j, (u₂ j).1)
          rw [← Finset.sum_add_distrib]; rfl)
        map_smul' := fun c u ↦ Subtype.ext (by
          change (∑ j, ((c • u) j).1) = c • (∑ j, (u j).1)
          rw [Finset.smul_sum]; rfl) }
    have hfinDom : Module.finrank K Dom = (n - 1) * p := by
      rw [Module.finrank_pi_fintype]
      simp only [hdim', Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hcard : Fintype.card {j : Fin n // j ≠ k} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      rw [hcard]
    have hnot_inj : ¬ Function.Injective S := by
      intro hinjS
      have hle := LinearMap.finrank_le_finrank_of_injective hinjS
      omega
    obtain ⟨u, hu0, hSu0⟩ : ∃ u : Dom, u ≠ 0 ∧ S u = 0 := by
      by_contra hker
      push Not at hker
      apply hnot_inj
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      by_contra hu0
      exact hker u hu0 hu
    have hex_not : ∃ w₀ : W, w₀ ∉ H := by
      by_contra hall
      push Not at hall
      exact hne_top (eq_top_iff.mpr fun w _ ↦ hall w)
    obtain ⟨w₀, hw₀⟩ := hex_not
    obtain ⟨α, hαH, hαw₀⟩ := exists_dual_vanish_of_not_mem K H hw₀
    let F : Fin n → (W →ₗ[K] W) := fun j ↦
      if hjk : j ≠ k then
        { toFun := fun w ↦ α w • (u ⟨j, hjk⟩).1
          map_add' := fun w₁ w₂ ↦ by simp [add_smul]
          map_smul' := fun c w ↦ by simp [mul_smul] }
      else 0
    have hrangeF : ∀ j, LinearMap.range (F j) ≤ U' j := by
      intro j
      rintro _ ⟨w, rfl⟩
      dsimp only [F]
      split_ifs with hjk
      · exact (U' j).smul_mem _ (u ⟨j, hjk⟩).2
      · exact (U' j).zero_mem
    have hkerF : ∀ j, U' j ≤ LinearMap.ker (F j) := by
      intro j v hv
      rw [LinearMap.mem_ker]
      dsimp only [F]
      split_ifs with hjk
      · have hvH : v ∈ H := (le_iSup₂ (f := fun (j : Fin n) (_ : j ≠ k) ↦ U' j) j hjk) hv
        simp [hαH v hvH]
      · rfl
    have hsumF : ∑ j : Fin n, F j = 0 := by
      apply LinearMap.ext; intro w
      have hsum_u : (∑ j : {j : Fin n // j ≠ k}, (u j).1) = 0 := congrArg Subtype.val hSu0
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      have hsplit : (∑ j : Fin n, F j w) =
          ∑ j : {j : Fin n // j ≠ k}, α w • (u j).1 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
        have hFk : F k w = 0 := by simp [F]
        rw [hFk, add_zero]
        refine Finset.sum_bij
          (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : Fin n // j ≠ k}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj ↦ by
            have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
            simp [F, hjk])
      rw [hsplit, ← Finset.smul_sum, hsum_u, smul_zero]
    have hF0 := hinj' F hrangeF hkerF hsumF
    have hex_j : ∃ j : {j : Fin n // j ≠ k}, (u j).1 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu0 (funext fun j ↦ Subtype.ext (hall j))
    obtain ⟨⟨j₀, hj₀⟩, hu_ne⟩ := hex_j
    have h0 := congrArg (fun T : W →ₗ[K] W ↦ T w₀) (hF0 j₀)
    have h0' : α w₀ • (u ⟨j₀, hj₀⟩).1 = 0 := by
      have hFj : F j₀ w₀ = α w₀ • (u ⟨j₀, hj₀⟩).1 := by simp [F, hj₀]
      rw [← hFj, h0]; rfl
    exact (smul_eq_zero.mp h0').elim hαw₀ hu_ne
  -- Define `π : (Π k, U' k) →ₗ[K] W` and `V := ker π`
  let ProdU := ∀ k : Fin n, U' k
  let π : ProdU →ₗ[K] W :=
    { toFun := fun u ↦ ∑ k : Fin n, (u k).1
      map_add' := fun u₁ u₂ ↦ by rw [← Finset.sum_add_distrib]; rfl
      map_smul' := fun c u ↦ by rw [RingHom.id_apply, Finset.smul_sum]; rfl }
  let k0 : Fin n := ⟨0, by omega⟩
  have hπ_surj : Function.Surjective π := by
    have hrange : LinearMap.range π = ⊤ := by
      rw [eq_top_iff, ← hsup_top k0]
      refine iSup₂_le fun j _ w hw ↦ ?_
      classical
      refine ⟨Pi.single (M := fun k ↦ U' k) j ⟨w, hw⟩, ?_⟩
      change ∑ k : Fin n, (Pi.single (M := fun k ↦ U' k) j ⟨w, hw⟩ k).1 = w
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    exact LinearMap.range_eq_top.mp hrange
  let V := LinearMap.ker π
  have hfinProd : Module.finrank K ProdU = n * p := by
    rw [Module.finrank_pi_fintype]
    simp [hdim']
  have hfinV : Module.finrank K V = N := by
    have hrk := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, hfinProd,
      Module.finrank_fin_fun] at hrk
    dsimp only [V]
    omega
  let pr (k : Fin n) : V →ₗ[K] U' k :=
    { toFun := fun v ↦ v.1 k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpr_surj : ∀ k : Fin n, Function.Surjective (pr k) := by
    intro k y
    -- Write `-y.1 ∈ W = ⨆ j ≠ k, U' j` as a sum over `j ≠ k`
    let πk : (∀ j : {j : Fin n // j ≠ k}, U' j.1) →ₗ[K] W :=
      { toFun := fun u ↦ ∑ j : {j : Fin n // j ≠ k}, (u j).1
        map_add' := fun u₁ u₂ ↦ by rw [← Finset.sum_add_distrib]; rfl
        map_smul' := fun c u ↦ by rw [RingHom.id_apply, Finset.smul_sum]; rfl }
    have hπk_surj : Function.Surjective πk := by
      have hr : LinearMap.range πk = ⊤ := by
        rw [eq_top_iff, ← hsup_top k]
        refine iSup₂_le fun j hjk w hw ↦ ?_
        classical
        refine ⟨Pi.single (M := fun r : {r : Fin n // r ≠ k} ↦ U' r.1)
          ⟨j, hjk⟩ ⟨w, hw⟩, ?_⟩
        change ∑ r : {r : Fin n // r ≠ k},
          (Pi.single (M := fun r : {r : Fin n // r ≠ k} ↦ U' r.1)
            ⟨j, hjk⟩ ⟨w, hw⟩ r).1 = w
        rw [Finset.sum_eq_single (⟨j, hjk⟩ : {j : Fin n // j ≠ k})]
        · simp
        · intro r _ hrj; simp [Pi.single_eq_of_ne hrj]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      exact LinearMap.range_eq_top.mp hr
    obtain ⟨u_rest, hu_rest⟩ := hπk_surj (-y.1)
    let u : ProdU := fun j ↦ if hjk : j = k then hjk ▸ y else u_rest ⟨j, hjk⟩
    have hu_ker : u ∈ V := by
      rw [LinearMap.mem_ker]
      change ∑ j : Fin n, (u j).1 = 0
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
      have huk : (u k).1 = y.1 := by simp [u]
      have hrest : (∑ j ∈ Finset.univ.erase k, (u j).1) = -y.1 := by
        rw [← hu_rest]
        change (∑ j ∈ Finset.univ.erase k, (u j).1) =
          ∑ j : {j : Fin n // j ≠ k}, (u_rest j).1
        refine Finset.sum_bij
          (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : Fin n // j ≠ k}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj ↦ by
            have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
            simp [u, hjk])
      rw [hrest, huk, neg_add_cancel]
    exact ⟨⟨u, hu_ker⟩, by simp [pr, u]⟩
  -- Prove `IsQuiverDualInjV K V (N - p) n`
  have hV_inj : IsQuiverDualInjV K V (N - p) n := by
    refine ⟨fun k ↦ LinearMap.ker (pr k), fun k ↦ ?_, fun F hrange hker hsum ↦ ?_⟩
    · have hrk := LinearMap.finrank_range_add_finrank_ker (pr k)
      rw [LinearMap.range_eq_top.mpr (hpr_surj k), finrank_top, hdim' k, hfinV] at hrk
      dsimp only
      omega
    · have hΦ_ex : ∀ k : Fin n, ∃ Φ : U' k →ₗ[K] V, ∀ v : V, Φ (pr k v) = F k v :=
        fun k ↦ exists_comp_eq_of_ker_le K (pr k) (hpr_surj k) (F k) (hker k)
      choose Φ hΦ using hΦ_ex
      have hΦ_diag : ∀ (k : Fin n) (y : U' k), (Φ k y).1 k = 0 := by
        intro k y
        obtain ⟨v, rfl⟩ := hpr_surj k y
        rw [hΦ k v]
        exact LinearMap.mem_ker.mp (hrange k ⟨v, rfl⟩)
      have hG_ex : ∀ j : Fin n, ∃ G : W →ₗ[K] W,
          ∀ u : ProdU, G (π u) = ∑ k : Fin n, ((Φ k (u k)).1 j).1 := by
        intro j
        let T : ProdU →ₗ[K] W :=
          { toFun := fun u ↦ ∑ k : Fin n, ((Φ k (u k)).1 j).1
            map_add' := fun u₁ u₂ ↦ by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              change ((Φ k (u₁ k + u₂ k)).1 j).1 =
                ((Φ k (u₁ k)).1 j).1 + ((Φ k (u₂ k)).1 j).1
              rw [map_add]; rfl
            map_smul' := fun c u ↦ by
              rw [RingHom.id_apply, Finset.smul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              change ((Φ k (c • u k)).1 j).1 = c • ((Φ k (u k)).1 j).1
              rw [map_smul]; rfl }
        refine exists_comp_eq_of_ker_le K π hπ_surj T ?_
        intro u hu
        rw [LinearMap.mem_ker]
        change ∑ k : Fin n, ((Φ k (u k)).1 j).1 = 0
        have hsum_v : pr j ((∑ k : Fin n, F k) ⟨u, hu⟩) = 0 := by
          rw [hsum, LinearMap.zero_apply, map_zero]
        rw [LinearMap.sum_apply, map_sum] at hsum_v
        have hsum_v' : (∑ k : Fin n, ((F k ⟨u, hu⟩).1 j).1) = 0 := by
          have h3 := congrArg Subtype.val hsum_v
          simpa [Submodule.coe_sum, pr] using h3
        rw [← hsum_v']
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hΦ k ⟨u, hu⟩]
        rfl
      choose G hG using hG_ex
      have hG_single (j k : Fin n) (y : U' k) : G j y.1 = ((Φ k y).1 j).1 := by
        classical
        let s : ProdU := Pi.single (M := fun r ↦ U' r) k y
        have hu := hG j s
        have hπs : π s = y.1 := by
          change ∑ r : Fin n, (s r).1 = y.1
          rw [Finset.sum_eq_single k]
          · simp [s]
          · intro r _ hrk; simp [s, Pi.single_eq_of_ne hrk]
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        have hsum_s : (∑ r : Fin n, ((Φ r (s r)).1 j).1) = ((Φ k y).1 j).1 := by
          rw [Finset.sum_eq_single k]
          · simp [s]
          · intro r _ hrk
            dsimp only [s]
            rw [Pi.single_eq_of_ne hrk, map_zero]
            rfl
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        rwa [hπs, hsum_s] at hu
      have hGrange : ∀ j, LinearMap.range (G j) ≤ U' j := by
        intro j
        rintro _ ⟨w, rfl⟩
        obtain ⟨u, rfl⟩ := hπ_surj w
        rw [hG j u]
        exact Submodule.sum_mem _ fun k _ ↦ ((Φ k (u k)).1 j).2
      have hGker : ∀ j, U' j ≤ LinearMap.ker (G j) := by
        intro j y hy
        rw [LinearMap.mem_ker]
        have h1 := hG_single j j ⟨y, hy⟩
        simpa [hΦ_diag j ⟨y, hy⟩] using h1
      have hGsum : ∑ j : Fin n, G j = 0 := by
        apply LinearMap.ext; intro w
        obtain ⟨u, rfl⟩ := hπ_surj w
        rw [LinearMap.sum_apply, LinearMap.zero_apply]
        simp_rw [hG _ u]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        exact LinearMap.mem_ker.mp (Φ k (u k)).2
      have hG0 := hinj' G hGrange hGker hGsum
      intro k
      apply LinearMap.ext; intro v
      have hΦ0 : Φ k (pr k v) = 0 := by
        apply Subtype.ext; funext j
        apply Subtype.ext
        change ((Φ k (pr k v)).1 j).1 = 0
        have := congrArg (fun T : W →ₗ[K] W ↦ T (pr k v).1) (hG0 j)
        rw [hG_single j k (pr k v)] at this
        simpa using this
      rw [← hΦ k v, hΦ0, LinearMap.zero_apply]
  have heV : V ≃ₗ[K] (Fin N → K) :=
    LinearEquiv.ofFinrankEq V (Fin N → K) (by rw [hfinV, Module.finrank_fin_fun])
  have hNmp : IsQuiverDualInj K N (N - p) n := isQuiverDualInjV_of_equiv K heV hV_inj
  have hpp : N - (N - p) = p := by omega
  rw [← hpp]
  exact isQuiverDualInj_dual K hNmp

private theorem isQuiverDualInj_of_ineq :
    ∀ N : ℕ, ∀ p n : ℕ, 1 ≤ p → p < N → 3 ≤ n →
      n * p * (N - p) < N ^ 2 → IsQuiverDualInj K N p n := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p n hp1 hpN hn3 hineq
    by_cases h2p : 2 * p ≤ N
    · by_cases hbase : (n - 1) * p ≤ N
      · exact isQuiverDualInj_base K hp1 hn3 hbase
      · push Not at hbase
        let N' := n * p - N
        have h2N : n * p < 2 * N := by
          by_contra hge
          push Not at hge
          have h1 : N ≤ 2 * (N - p) := by omega
          have h2 : 2 * N ^ 2 ≤ n * p * (2 * (N - p)) := by nlinarith
          have h3 : n * p * (2 * (N - p)) = 2 * (n * p * (N - p)) := by ring
          omega
        have hN'_lt : N' < N := by omega
        have hp_lt_N' : p < N' := by
          have : (n - 1) * p + p = n * p := by
            have : n - 1 + 1 = n := by omega
            calc (n - 1) * p + p = (n - 1 + 1) * p := by ring
              _ = n * p := by rw [this]
          omega
        have hineq' : n * p * (N' - p) < N' ^ 2 := by
          have hZ : ((N' : ℤ) ^ 2 - (n : ℤ) * p * ((N' : ℤ) - p)) =
              ((N : ℤ) ^ 2 - (n : ℤ) * p * ((N : ℤ) - p)) := by
            have hN'Z : (N' : ℤ) = (n : ℤ) * p - N := by
              have : N ≤ n * p := by
                have : (n - 1) * p ≤ n * p := Nat.mul_le_mul_right p (Nat.sub_le n 1)
                omega
              omega
            rw [hN'Z]; ring
          have hposZ : (0 : ℤ) < (N : ℤ) ^ 2 - (n : ℤ) * p * ((N : ℤ) - p) := by
            have h1 : ((n * p * (N - p) : ℕ) : ℤ) < ((N ^ 2 : ℕ) : ℤ) := by
              exact_mod_cast hineq
            have h2 : ((N - p : ℕ) : ℤ) = (N : ℤ) - p := by omega
            push_cast [h2] at h1
            linarith
          have hposZ' : (0 : ℤ) < (N' : ℤ) ^ 2 - (n : ℤ) * p * ((N' : ℤ) - p) :=
            hZ ▸ hposZ
          have h3 : ((N' - p : ℕ) : ℤ) = (N' : ℤ) - p := by omega
          have h4 : ((n * p * (N' - p) : ℕ) : ℤ) < ((N' ^ 2 : ℕ) : ℤ) := by
            push_cast [h3]; linarith
          exact_mod_cast h4
        exact isQuiverDualInj_castling K hp1 hn3 h2p hbase
          (ih N' hN'_lt p n hp1 hp_lt_N' hn3 hineq')
    · -- `N < 2 * p`, reduce by duality to `q = N - p`
      push Not at h2p
      let q := N - p
      have hq1 : 1 ≤ q := by omega
      have h2q : 2 * q ≤ N := by omega
      have hqN : q < N := by omega
      have hNmq : N - q = p := by omega
      have hineq_q : n * q * (N - q) < N ^ 2 := by
        rw [hNmq]
        have : n * q * p = n * p * (N - p) := by ring
        rwa [this]
      have hq_inj : IsQuiverDualInj K N q n := by
        by_cases hbase : (n - 1) * q ≤ N
        · exact isQuiverDualInj_base K hq1 hn3 hbase
        · push Not at hbase
          let N' := n * q - N
          have h2N : n * q < 2 * N := by
            by_contra hge
            push Not at hge
            have h1 : N ≤ 2 * (N - q) := by omega
            have h2 : 2 * N ^ 2 ≤ n * q * (2 * (N - q)) := by nlinarith
            have h3 : n * q * (2 * (N - q)) = 2 * (n * q * (N - q)) := by ring
            omega
          have hN'_lt : N' < N := by omega
          have hq_lt_N' : q < N' := by
            have : (n - 1) * q + q = n * q := by
              have : n - 1 + 1 = n := by omega
              calc (n - 1) * q + q = (n - 1 + 1) * q := by ring
                _ = n * q := by rw [this]
            omega
          have hineq' : n * q * (N' - q) < N' ^ 2 := by
            have hZ : ((N' : ℤ) ^ 2 - (n : ℤ) * q * ((N' : ℤ) - q)) =
                ((N : ℤ) ^ 2 - (n : ℤ) * q * ((N : ℤ) - q)) := by
              have hN'Z : (N' : ℤ) = (n : ℤ) * q - N := by
                have : N ≤ n * q := by
                  have : (n - 1) * q ≤ n * q := Nat.mul_le_mul_right q (Nat.sub_le n 1)
                  omega
                omega
              rw [hN'Z]; ring
            have hposZ : (0 : ℤ) < (N : ℤ) ^ 2 - (n : ℤ) * q * ((N : ℤ) - q) := by
              have h1 : ((n * q * (N - q) : ℕ) : ℤ) < ((N ^ 2 : ℕ) : ℤ) := by
                exact_mod_cast hineq_q
              have h2 : ((N - q : ℕ) : ℤ) = (N : ℤ) - q := by omega
              push_cast [h2] at h1
              linarith
            have hposZ' : (0 : ℤ) < (N' : ℤ) ^ 2 - (n : ℤ) * q * ((N' : ℤ) - q) :=
              hZ ▸ hposZ
            have h3 : ((N' - q : ℕ) : ℤ) = (N' : ℤ) - q := by omega
            have h4 : ((n * q * (N' - q) : ℕ) : ℤ) < ((N' ^ 2 : ℕ) : ℤ) := by
              push_cast [h3]; linarith
            exact_mod_cast h4
          exact isQuiverDualInj_castling K hq1 hn3 h2q hbase
            (ih N' hN'_lt q n hq1 hq_lt_N' hn3 hineq')
      rw [← hNmq]
      exact isQuiverDualInj_dual K hq_inj

/-- **Castling Quiver-Vanishing Theorem**: for any `1 ≤ p < N`, `3 ≤ n`, and
`n * p * (N - p) < N ^ 2`, there exist `n` subspaces `U k ≤ (Fin N → K)` of dimension `p` with
no nonzero tuple `F k` with `range (F k) ≤ U k ≤ ker (F k)` and `∑ k, F k = 0`. -/
theorem exists_quiverDualInj_of_ineq {N p n : ℕ} (hp1 : 1 ≤ p) (hpN : p < N) (hn3 : 3 ≤ n)
    (hineq : n * p * (N - p) < N ^ 2) :
    ∃ U : Fin n → Submodule K (Fin N → K),
      (∀ k, Module.finrank K (U k) = p) ∧
      ∀ F : Fin n → ((Fin N → K) →ₗ[K] (Fin N → K)),
        (∀ k, LinearMap.range (F k) ≤ U k) →
        (∀ k, U k ≤ LinearMap.ker (F k)) →
        (∑ k, F k = 0) →
        ∀ k, F k = 0 :=
  isQuiverDualInj_of_ineq K N p n hp1 hpN hn3 hineq

/-- Boundary obstruction for `exists_quiverDualInj_of_ineq` at `(N, p, n) = (2, 1, 4)`:
since `4 * 1 * (2 - 1) = 4 = 2 ^ 2`, no quadruple of lines in `K ^ 2` satisfies quiver dual
injectivity (each admissible endomorphism is traceless, and `sl₂(K)` has dimension `3 < 4`). -/
theorem not_exists_quiverDualInj_two_one_four :
    ¬ ∃ U : Fin 4 → Submodule K (Fin 2 → K),
      (∀ k, Module.finrank K (U k) = 1) ∧
      ∀ F : Fin 4 → ((Fin 2 → K) →ₗ[K] (Fin 2 → K)),
        (∀ k, LinearMap.range (F k) ≤ U k) →
        (∀ k, U k ≤ LinearMap.ker (F k)) →
        (∑ k, F k = 0) →
        ∀ k, F k = 0 := by
  rintro ⟨U, hdim, hinj⟩
  have hex (k : Fin 4) : ∃ u : Fin 2 → K, u ∈ U k ∧ u ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : U k = ⊥ := eq_bot_iff.mpr fun v hv ↦ h v hv
    have h0 := hdim k
    rw [hbot, finrank_bot] at h0
    exact Nat.zero_ne_one h0
  choose u hu_mem hu_ne using hex
  have hspan (k : Fin 4) : Submodule.span K {u k} = U k := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hu_mem k))) ?_
    rw [finrank_span_singleton (hu_ne k), hdim k]
  let T (k : Fin 4) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v ↦ (u k 1 * v 0 - u k 0 * v 1) • u k
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply]; rw [← add_smul]; congr 1; ring
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]; congr 1; ring }
  have hT_ne (k : Fin 4) : T k ≠ 0 := by
    intro h0
    have hne : u k 0 ≠ 0 ∨ u k 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hu_ne k (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with ha | hb
    · have hv := congrArg (fun f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ↦ f (Pi.single 1 1) 0) h0
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hv
      have : -(u k 0 * u k 0) = 0 := by simpa using hv
      exact mul_ne_zero ha ha (neg_eq_zero.mp this)
    · have hv := congrArg (fun f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ↦ f (Pi.single 0 1) 1) h0
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hv
      exact mul_ne_zero hb hb (by simpa using hv)
  let toSl : (Fin 4 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun c i ↦ match i with
        | 0 => ∑ k, c k * (T k (Pi.single 0 1) 0)
        | 1 => ∑ k, c k * (T k (Pi.single 0 1) 1)
        | 2 => ∑ k, c k * (T k (Pi.single 1 1) 0)
      map_add' := fun c₁ c₂ ↦ by
        ext i; fin_cases i <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext i; fin_cases i <;> simp [mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective toSl := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨c, hc_ne, hc_ker⟩ : ∃ c : Fin 4 → K, c ≠ 0 ∧ toSl c = 0 := by
    by_contra h
    push Not at h
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    by_contra hc_ne
    exact h c hc_ne hc
  let F : Fin 4 → ((Fin 2 → K) →ₗ[K] (Fin 2 → K)) := fun k ↦ c k • T k
  have hrange : ∀ k, LinearMap.range (F k) ≤ U k := by
    intro k; rintro _ ⟨v, rfl⟩
    exact (U k).smul_mem _ ((U k).smul_mem _ (hu_mem k))
  have hker : ∀ k, U k ≤ LinearMap.ker (F k) := by
    intro k w hw
    rw [← hspan k, Submodule.mem_span_singleton] at hw
    obtain ⟨r, rfl⟩ := hw
    rw [LinearMap.mem_ker]
    ext i
    simp only [F, T, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    ring
  have hsum : ∑ k, F k = 0 := by
    have h00 : ∑ k, c k * (u k 1 * u k 0) = 0 := by
      simpa [toSl, T, Pi.single_apply] using congrFun hc_ker 0
    have h01 : ∑ k, c k * (u k 1 * u k 1) = 0 := by
      simpa [toSl, T, Pi.single_apply] using congrFun hc_ker 1
    have h10 : ∑ k, c k * (-(u k 0 * u k 0)) = 0 := by
      simpa [toSl, T, Pi.single_apply] using congrFun hc_ker 2
    apply LinearMap.ext; intro v; ext i
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.zero_apply, Pi.zero_apply,
      F, T, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · calc ∑ k, c k * ((u k 1 * v 0 - u k 0 * v 1) * u k 0)
          = v 0 * (∑ k, c k * (u k 1 * u k 0)) + v 1 * (∑ k, c k * (-(u k 0 * u k 0))) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 0 := by rw [h00, h10]; ring
    · calc ∑ k, c k * ((u k 1 * v 0 - u k 0 * v 1) * u k 1)
          = v 0 * (∑ k, c k * (u k 1 * u k 1)) - v 1 * (∑ k, c k * (u k 1 * u k 0)) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 0 := by rw [h01, h00]; ring
  have hF0 := hinj F hrange hker hsum
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 4, c k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hc_ne (funext h)
  exact (smul_eq_zero.mp (hF0 k₀)).elim hk₀ (hT_ne k₀)

end QuiverCastling

/-- Non-vacuity witness for `exists_quiverDualInj_of_ineq` over `ℚ` at `(N, p, n) = (2, 1, 3)`,
where `3 * 1 * (2 - 1) = 3 < 4 = 2 ^ 2`. -/
theorem exists_quiverDualInj_rat_two_one_three :
    ∃ U : Fin 3 → Submodule ℚ (Fin 2 → ℚ),
      (∀ k, Module.finrank ℚ (U k) = 1) ∧
      ∀ F : Fin 3 → ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)),
        (∀ k, LinearMap.range (F k) ≤ U k) →
        (∀ k, U k ≤ LinearMap.ker (F k)) →
        (∑ k, F k = 0) →
        ∀ k, F k = 0 :=
  exists_quiverDualInj_of_ineq ℚ (by decide) (by decide) (by decide) (by decide)

/-- Sharpness witness over `ℚ` at the boundary `(N, p, n) = (2, 1, 4)`, where
`4 * 1 * (2 - 1) = 4 = 2 ^ 2` and no quadruple of lines in `ℚ ^ 2` satisfies quiver dual
injectivity. -/
theorem not_exists_quiverDualInj_rat_two_one_four :
    ¬ ∃ U : Fin 4 → Submodule ℚ (Fin 2 → ℚ),
      (∀ k, Module.finrank ℚ (U k) = 1) ∧
      ∀ F : Fin 4 → ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)),
        (∀ k, LinearMap.range (F k) ≤ U k) →
        (∀ k, U k ≤ LinearMap.ker (F k)) →
        (∑ k, F k = 0) →
        ∀ k, F k = 0 :=
  not_exists_quiverDualInj_two_one_four ℚ

end TauCeti.PopovProof
