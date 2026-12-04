/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.Disintegrated

import PaperLib.Dynamics.Polynomial.LaurentIntertwiner
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Ramification Rigidity and Ritt's Multiplicative-Dependence Theorem for Commuting Polynomials

This module proves Ritt's multiplicative-dependence theorem for commuting polynomials over
algebraically closed fields of characteristic zero via algebraic local degrees, post-critical orbit
growth, Böttcher Laurent factorizations of fiber-product curves, formal-power-series smooth fiber
injectivity, and Chebyshev differential equations.

## Main declarations
- `PaperLib.Polynomial.localDegree_comp`, `PaperLib.Polynomial.localDegree_polyIterate`: chain
  rule for local degrees.
- `PaperLib.Polynomial.isPostcriticallyFinite_of_comm_of_pow_ne`: post-critical finiteness and
  shared post-critical locus of commuting polynomials with multiplicatively independent degrees.
- `PaperLib.Polynomial.not_isDisintegrated_of_comm_of_pow_ne`,
  `PaperLib.Polynomial.exists_pow_natDegree_eq_of_comm_of_isDisintegrated`: Ritt's theorem that
  commuting polynomials with multiplicatively independent degrees cannot be disintegrated.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section LocalDegreeChainRule

variable {K : Type*} [Field K]

/-- Chain rule for `Polynomial.localDegree` under composition over a field: for $A, B \in K[X]$
of degree $\ge 1$ and $x \in K$,
$\mathrm{ord}_{A \circ B}(x) = \mathrm{ord}_A(B(x)) \cdot \mathrm{ord}_B(x)$. -/
theorem localDegree_comp {A B : K[X]} (hA : 1 ≤ A.natDegree) (hB : 1 ≤ B.natDegree) (x : K) :
    (A.comp B).localDegree x = A.localDegree (B.eval x) * B.localDegree x := by
  set y := B.eval x
  set k := B.localDegree x
  set m := A.localDegree y
  have hB_ne : B - C y ≠ 0 := sub_C_ne_zero_of_one_le_natDegree hB y
  have hA_ne : A - C (A.eval y) ≠ 0 := sub_C_ne_zero_of_one_le_natDegree hA (A.eval y)
  obtain ⟨U, hBU, hU_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (B - C y) hB_ne x
  obtain ⟨V, hAV, hV_ndvd⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd (A - C (A.eval y)) hA_ne y
  have hUx : U.eval x ≠ 0 := fun h0 ↦ hU_ndvd (dvd_iff_isRoot.mpr h0)
  have hVy : V.eval y ≠ 0 := fun h0 ↦ hV_ndvd (dvd_iff_isRoot.mpr h0)
  have hk_eq : (B - C y).rootMultiplicity x = k := (localDegree_def B x).symm
  have hm_eq : (A - C (A.eval y)).rootMultiplicity y = m := (localDegree_def A y).symm
  have hcomp : A.comp B - C ((A.comp B).eval x) =
      (X - C x) ^ (m * k) * (U ^ m * V.comp B) := by
    have h1 := congr_arg (fun P : K[X] ↦ P.comp B) hAV
    simp only [sub_comp, C_comp, mul_comp, pow_comp, X_comp] at h1
    rw [eval_comp, show B.eval x = y from rfl, h1, hBU, hk_eq, hm_eq, mul_pow, ← pow_mul,
      mul_comm k m, mul_assoc]
  let W : K[X] := U ^ m * V.comp B
  have hWx : W.eval x ≠ 0 := by
    simp only [W, eval_mul, eval_pow, eval_comp]
    exact mul_ne_zero (pow_ne_zero m hUx) hVy
  have hW_ne : W ≠ 0 := fun h0 ↦ hWx (by simp [h0])
  have hX_ne : (X - C x : K[X]) ^ (m * k) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero x)
  rw [localDegree_def, hcomp, rootMultiplicity_mul (mul_ne_zero hX_ne hW_ne),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hWx, add_zero]

/-- Multiplicativity of `Polynomial.localDegree` along polynomial iterates $F^{[u]}$. -/
theorem localDegree_polyIterate {F : K[X]} (hF : 1 ≤ F.natDegree) (u : ℕ) (x : K) :
    (F.polyIterate u).localDegree x =
      ∏ i ∈ Finset.range u, F.localDegree ((F.polyIterate i).eval x) := by
  induction u with
  | zero => simp [polyIterate_zero]
  | succ u ih =>
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [polyIterate_one]
    · have hu_deg : 1 ≤ (F.polyIterate u).natDegree := by
        rw [natDegree_polyIterate]; exact one_le_pow₀ hF
      rw [polyIterate_succ, localDegree_comp hF hu_deg x, ih, Finset.prod_range_succ, mul_comm]

private noncomputable def critValFinset [DecidableEq K] (P : K[X]) : Finset K :=
  P.criticalPointsFinset.image P.eval

private lemma mem_critValFinset_iff [CharZero K] [DecidableEq K] {P : K[X]}
    (hP : 1 ≤ P.natDegree) {z : K} :
    z ∈ critValFinset P ↔ ∃ y ∈ P.criticalPoints, P.eval y = z := by
  have hPd : P.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  simp [critValFinset, mem_criticalPointsFinset hPd]

end LocalDegreeChainRule

section PostcriticalGrowth

variable {K : Type*} [Field K] [IsAlgClosed K]

private lemma exists_eval_eq_of_pos_natDegree {P : K[X]} (hP : 1 ≤ P.natDegree) (z : K) :
    ∃ x : K, P.eval x = z := by
  have hdeg : (P - C z).degree ≠ 0 := by
    rw [degree_eq_natDegree (sub_C_ne_zero_of_one_le_natDegree hP z), natDegree_sub_C]
    exact_mod_cast (show P.natDegree ≠ 0 by omega)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P - C z) hdeg
  exact ⟨x, sub_eq_zero.mp (by simpa [IsRoot.def] using hx)⟩

private lemma critValFinset_subset_of_comm [CharZero K] [DecidableEq K] {A B : K[X]}
    (hcomm : A.comp B = B.comp A) (hA : 1 ≤ A.natDegree) (hle : A.natDegree ≤ B.natDegree) :
    critValFinset A ⊆ critValFinset B := by
  have hB : 1 ≤ B.natDegree := hA.trans hle
  intro z hz
  obtain ⟨y, hy_crit, rfl⟩ := (mem_critValFinset_iff hA).mp hz
  by_contra hzB
  have hy_ord : 2 ≤ A.localDegree y := (one_lt_localDegree_iff_mem_criticalPoints hA y).mpr hy_crit
  have hchain : ∀ x ∈ B.preimageFinset y, A.localDegree y * B.localDegree x = A.localDegree x :=
    fun x hx ↦ by
      have hBx : B.eval x = y := (mem_preimageFinset hB).mp hx
      have hBAx : B.eval (A.eval x) = A.eval y := by rw [← eval_comp, ← hcomm, eval_comp, hBx]
      have hAx_not : A.eval x ∉ B.criticalPoints := fun hc ↦
        hzB ((mem_critValFinset_iff hB).mpr ⟨A.eval x, hc, hBAx⟩)
      have hB_ord1 : B.localDegree (A.eval x) = 1 :=
        (localDegree_eq_one_iff_notMem_criticalPoints hB _).mpr hAx_not
      have h := congr_arg (fun P : K[X] ↦ P.localDegree x) hcomm
      rwa [localDegree_comp hA hB, localDegree_comp hB hA, hBx, hB_ord1, one_mul] at h
  have hfib_sub : B.preimageFinset y ⊆ A.criticalPointsFinset := fun x hx ↦ by
    have hmul := Nat.mul_le_mul_right (B.localDegree x) hy_ord
    have hBx_ge1 := one_le_localDegree hB x
    rw [hchain x hx] at hmul
    exact (mem_criticalPointsFinset (derivative_ne_zero.mpr (by omega))).mpr
      ((one_lt_localDegree_iff_mem_criticalPoints hA x).mp (by omega))
  have hpointwise : ∀ x ∈ B.preimageFinset y, B.localDegree x ≤ A.localDegree x - 1 := fun x hx ↦ by
    have hmul := Nat.mul_le_mul_right (B.localDegree x) hy_ord
    have hBx_ge1 := one_le_localDegree hB x
    rw [hchain x hx] at hmul
    omega
  have hsum_ineq : B.natDegree ≤ A.natDegree - 1 := calc
    B.natDegree = ∑ x ∈ B.preimageFinset y, B.localDegree x :=
      (sum_localDegree_preimage_eq_natDegree hB y).symm
    _ ≤ ∑ x ∈ B.preimageFinset y, (A.localDegree x - 1) := Finset.sum_le_sum hpointwise
    _ ≤ ∑ c ∈ A.criticalPointsFinset, (A.localDegree c - 1) := Finset.sum_le_sum_of_subset hfib_sub
    _ = A.natDegree - 1 := sum_localDegree_sub_one_criticalPoints_eq_natDegree_sub_one hA
  omega

private lemma critValFinset_polyIterate_succ [CharZero K] [DecidableEq K] {F : K[X]}
    (hF : 2 ≤ F.natDegree) {u : ℕ} (hu : 1 ≤ u) :
    critValFinset (F.polyIterate (u + 1)) =
      critValFinset (F.polyIterate u) ∪ (critValFinset (F.polyIterate u)).image F.eval := by
  have hF1 : 1 ≤ F.natDegree := by omega
  have hu_deg : 1 ≤ (F.polyIterate u).natDegree := by
    rw [natDegree_polyIterate]; exact one_le_pow₀ hF1
  have hu1_deg : 1 ≤ (F.polyIterate (u + 1)).natDegree := by
    rw [natDegree_polyIterate]; exact one_le_pow₀ hF1
  have hsub1 : critValFinset F ⊆ critValFinset (F.polyIterate u) := by
    simpa only [polyIterate_one] using critValFinset_subset_of_comm
      (polyIterate_comp_comm rfl u).symm hF1
      (by rw [natDegree_polyIterate]; exact Nat.le_self_pow (by omega) _)
  ext z
  rw [Finset.mem_union, Finset.mem_image, mem_critValFinset_iff hu1_deg]
  constructor
  · rintro ⟨x, hx_crit, rfl⟩
    have hx_ord : 1 < (F.polyIterate (u + 1)).localDegree x :=
      (one_lt_localDegree_iff_mem_criticalPoints hu1_deg x).mpr hx_crit
    rw [polyIterate_succ, localDegree_comp hF1 hu_deg] at hx_ord
    by_cases hxu : x ∈ (F.polyIterate u).criticalPoints
    · exact Or.inr ⟨(F.polyIterate u).eval x,
        (mem_critValFinset_iff hu_deg).mpr ⟨x, hxu, rfl⟩, by rw [polyIterate_succ, eval_comp]⟩
    · have h1 : (F.polyIterate u).localDegree x = 1 :=
        (localDegree_eq_one_iff_notMem_criticalPoints hu_deg x).mpr hxu
      rw [h1, mul_one] at hx_ord
      have hFc : (F.polyIterate u).eval x ∈ F.criticalPoints :=
        (one_lt_localDegree_iff_mem_criticalPoints hF1 _).mp hx_ord
      exact Or.inl (hsub1 ((mem_critValFinset_iff hF1).mpr
        ⟨(F.polyIterate u).eval x, hFc, by rw [polyIterate_succ, eval_comp]⟩))
  · rintro (hz_u | ⟨w, hw, rfl⟩)
    · have hsub_next : critValFinset (F.polyIterate u) ⊆ critValFinset (F.polyIterate (u + 1)) :=
        critValFinset_subset_of_comm
          (by rw [← polyIterate_add, ← polyIterate_add, add_comm]) hu_deg
          (by rw [natDegree_polyIterate, natDegree_polyIterate]
              exact Nat.pow_le_pow_right hF1 (Nat.le_succ u))
      exact (mem_critValFinset_iff hu1_deg).mp (hsub_next hz_u)
    · obtain ⟨x, hx_crit, rfl⟩ := (mem_critValFinset_iff hu_deg).mp hw
      have hx_ord := (one_lt_localDegree_iff_mem_criticalPoints hu_deg x).mpr hx_crit
      have hF_ord := one_le_localDegree hF1 ((F.polyIterate u).eval x)
      refine ⟨x, (one_lt_localDegree_iff_mem_criticalPoints hu1_deg x).mp ?_,
        by rw [polyIterate_succ, eval_comp]⟩
      rw [polyIterate_succ, localDegree_comp hF1 hu_deg]
      nlinarith

private lemma postCriticalSet_eq_iUnion_critValFinset [CharZero K] [DecidableEq K] {F : K[X]}
    (hF : 2 ≤ F.natDegree) :
    F.postCriticalSet = ⋃ u : {u : ℕ // 1 ≤ u}, (critValFinset (F.polyIterate u.1) : Set K) := by
  have hF1 : 1 ≤ F.natDegree := by omega
  have hstep : ∀ u : ℕ, 1 ≤ u →
      (critValFinset (F.polyIterate u) : Set K) =
        ⋃ n ∈ Finset.Icc 1 u, (F.polyIterate n).eval '' F.criticalPoints := by
    intro u hu
    induction u with
    | zero => omega
    | succ u ih =>
      rcases eq_or_ne u 0 with rfl | hu0
      · ext z; simp [polyIterate_one, mem_critValFinset_iff hF1]
      · have hu1 : 1 ≤ u := by omega
        rw [critValFinset_polyIterate_succ hF hu1, Finset.coe_union, Finset.coe_image, ih hu1]
        ext z
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_Icc, Set.mem_image]
        constructor
        · rintro (⟨n, ⟨hn1, hnu⟩, c, hc, rfl⟩ | ⟨w, ⟨n, ⟨hn1, hnu⟩, c, hc, rfl⟩, rfl⟩)
          · exact ⟨n, ⟨hn1, by omega⟩, c, hc, rfl⟩
          · exact ⟨n + 1, ⟨by omega, by omega⟩, c, hc, by rw [polyIterate_succ, eval_comp]⟩
        · rintro ⟨n, ⟨hn1, hnu1⟩, c, hc, rfl⟩
          rcases eq_or_lt_of_le hnu1 with rfl | hlt
          · exact Or.inr ⟨(F.polyIterate u).eval c,
              ⟨u, ⟨hu1, le_rfl⟩, c, hc, rfl⟩, by rw [polyIterate_succ, eval_comp]⟩
          · exact Or.inl ⟨n, ⟨hn1, by omega⟩, c, hc, rfl⟩
  ext z
  rw [mem_postCriticalSet_iff_exists_polyIterate, Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn, c, hc, rfl⟩
    refine ⟨⟨n, hn⟩, ?_⟩
    rw [hstep n hn]
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) ⟨c, hc, rfl⟩
  · rintro ⟨⟨u, hu⟩, hz⟩
    rw [hstep u hu, Set.mem_iUnion₂] at hz
    rcases hz with ⟨n, hn, c, hc, rfl⟩
    exact ⟨n, (Finset.mem_Icc.mp hn).1, c, hc, rfl⟩

private lemma add_one_pow_ge_add_mul (A : ℕ) :
    ∀ u : ℕ, 1 ≤ u → A ^ u + u * A ^ (u - 1) ≤ (A + 1) ^ u := by
  intro u hu
  induction u with
  | zero => omega
  | succ u ih =>
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have h1 := ih (by omega)
      have h2 : (A ^ u + u * A ^ (u - 1)) * A + A ^ u ≤ (A + 1) ^ u * (A + 1) := by
        calc (A ^ u + u * A ^ (u - 1)) * A + A ^ u
            ≤ (A + 1) ^ u * A + (A + 1) ^ u :=
              Nat.add_le_add (Nat.mul_le_mul_right A h1) (Nat.pow_le_pow_left (Nat.le_succ A) u)
          _ = (A + 1) ^ u * (A + 1) := by ring
      have h3 : A ^ (u - 1) * A = A ^ u := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h4 : A ^ (u + 1) + (u + 1) * A ^ u = (A ^ u + u * A ^ (u - 1)) * A + A ^ u := by
        calc A ^ (u + 1) + (u + 1) * A ^ u
            = A ^ u * A + u * A ^ u + A ^ u := by rw [pow_succ]; ring
          _ = A ^ u * A + u * (A ^ (u - 1) * A) + A ^ u := by rw [h3]
          _ = (A ^ u + u * A ^ (u - 1)) * A + A ^ u := by ring
      simpa only [pow_succ, Nat.add_sub_cancel, ← h4] using h2

private lemma pow_le_of_eventually_pow_le_mul_pow {A B C U₀ : ℕ} (hA : 1 ≤ A)
    (hle : ∀ u : ℕ, U₀ ≤ u → B ^ u ≤ C * A ^ u) : B ≤ A := by
  by_contra! hAB
  let u : ℕ := max U₀ (C * A + 1)
  have hu0 : U₀ ≤ u := le_max_left _ _
  have huC : C * A + 1 ≤ u := le_max_right _ _
  have hu1 : 1 ≤ u := by omega
  have hbound := hle u hu0
  have hAu_pos : 1 ≤ A ^ (u - 1) := one_le_pow₀ hA
  have hmul : C * A ^ u + A ^ (u - 1) ≤ u * A ^ (u - 1) := by
    calc C * A ^ u + A ^ (u - 1)
        = C * (A * A ^ (u - 1)) + A ^ (u - 1) := by rw [← pow_succ', Nat.sub_add_cancel hu1]
      _ = (C * A + 1) * A ^ (u - 1) := by ring
      _ ≤ u * A ^ (u - 1) := Nat.mul_le_mul_right _ huC
  have hgrow : C * A ^ u < B ^ u := calc
    C * A ^ u < A ^ u + u * A ^ (u - 1) := by omega
    _ ≤ (A + 1) ^ u := add_one_pow_ge_add_mul A u hu1
    _ ≤ B ^ u := Nat.pow_le_pow_left hAB u
  omega

private lemma pow_eq_of_pow_le_mul_pow {X Y C U₀ : ℕ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hle : ∀ u : ℕ, U₀ ≤ u → X ^ u ≤ C * Y ^ u ∧ Y ^ u ≤ C * X ^ u) : X = Y :=
  le_antisymm
    (pow_le_of_eventually_pow_le_mul_pow hY fun u hu ↦ (hle u hu).1)
    (pow_le_of_eventually_pow_le_mul_pow hX fun u hu ↦ (hle u hu).2)

private lemma eventually_const_of_antitone_from_one (a : ℕ → ℕ)
    (hant : ∀ u : ℕ, 1 ≤ u → a (u + 1) ≤ a u) :
    ∃ U₀ : ℕ, 1 ≤ U₀ ∧ ∀ u : ℕ, U₀ ≤ u → a u = a U₀ := by
  have hle : ∀ u v : ℕ, 1 ≤ u → u ≤ v → a v ≤ a u := fun u v hu huv ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le huv
    induction k with
    | zero => simp
    | succ k ih => exact (hant (u + k) (by omega)).trans (ih (by omega))
  suffices h : ∀ B : ℕ, ∀ u₀ : ℕ, 1 ≤ u₀ → a u₀ ≤ B →
      ∃ U₀ : ℕ, u₀ ≤ U₀ ∧ ∀ u : ℕ, U₀ ≤ u → a u = a U₀ by
    obtain ⟨U₀, h1, h2⟩ := h (a 1) 1 le_rfl le_rfl
    exact ⟨U₀, h1, h2⟩
  intro B
  induction B with
  | zero =>
    intro u₀ hu₀ h0
    exact ⟨u₀, le_rfl, fun u hu ↦ by have := hle u₀ u hu₀ hu; omega⟩
  | succ B ih =>
    intro u₀ hu₀ hB
    by_cases hall : ∀ u : ℕ, u₀ ≤ u → a u = a u₀
    · exact ⟨u₀, le_rfl, hall⟩
    · push Not at hall
      obtain ⟨u₁, hu₁, hne⟩ := hall
      have hlt : a u₁ ≤ B := by have := hle u₀ u₁ hu₀ hu₁; omega
      obtain ⟨U₀, hU₀, heq⟩ := ih u₁ (hu₀.trans hu₁) hlt
      exact ⟨U₀, hu₁.trans hU₀, heq⟩

/-- **Post-Critical Finiteness of Multiplicatively Independent Commuting Polynomials**: over an
algebraically closed field $K$ of characteristic zero, if $F, Q \in K[X]$ have degrees $\ge 2$,
satisfy $F \circ Q = Q \circ F$, and satisfy $(\deg F)^u \ne (\deg Q)^v$ for all $u, v \ge 1$, then
$F$ is post-critically finite and $P_F = P_Q$. -/
theorem isPostcriticallyFinite_of_comm_of_pow_ne [CharZero K] {F Q : K[X]}
    (hF : 2 ≤ F.natDegree) (hQ : 2 ≤ Q.natDegree) (hcomm : F.comp Q = Q.comp F)
    (hpow : ∀ u v : ℕ, 0 < u → 0 < v → F.natDegree ^ u ≠ Q.natDegree ^ v) :
    F.IsPostcriticallyFinite ∧ F.postCriticalSet = Q.postCriticalSet := by
  classical
  set d := F.natDegree
  set e := Q.natDegree
  have hcomm_iter : ∀ u v : ℕ,
      (F.polyIterate u).comp (Q.polyIterate v) = (Q.polyIterate v).comp (F.polyIterate u) :=
    fun u v ↦ polyIterate_comp_comm (polyIterate_comp_comm hcomm.symm v).symm u
  let S : ℕ → Finset K := fun u ↦ critValFinset (F.polyIterate u)
  let T : ℕ → Finset K := fun v ↦ critValFinset (Q.polyIterate v)
  have hPF_eq_PQ : F.postCriticalSet = Q.postCriticalSet := by
    rw [postCriticalSet_eq_iUnion_critValFinset hF, postCriticalSet_eq_iUnion_critValFinset hQ]
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨⟨u, hu⟩, hz⟩ := Set.mem_iUnion.mp hz
      let v : ℕ := d ^ u
      have hv1 : 1 ≤ v := one_le_pow₀ (by omega)
      have hdeg_le : (F.polyIterate u).natDegree ≤ (Q.polyIterate v).natDegree := by
        rw [natDegree_polyIterate, natDegree_polyIterate]
        exact (Nat.lt_pow_self (by omega : 1 < 2)).le.trans (Nat.pow_le_pow_left hQ v)
      have hsub := critValFinset_subset_of_comm (hcomm_iter u v)
        (by rw [natDegree_polyIterate]; exact one_le_pow₀ (by omega)) hdeg_le
      exact Set.mem_iUnion.mpr ⟨⟨v, hv1⟩, hsub hz⟩
    · intro z hz
      obtain ⟨⟨v, hv⟩, hz⟩ := Set.mem_iUnion.mp hz
      let u : ℕ := e ^ v
      have hu1 : 1 ≤ u := one_le_pow₀ (by omega)
      have hdeg_le : (Q.polyIterate v).natDegree ≤ (F.polyIterate u).natDegree := by
        rw [natDegree_polyIterate, natDegree_polyIterate]
        exact (Nat.lt_pow_self (by omega : 1 < 2)).le.trans (Nat.pow_le_pow_left hF u)
      have hsub := critValFinset_subset_of_comm (hcomm_iter u v).symm
        (by rw [natDegree_polyIterate]; exact one_le_pow₀ (by omega)) hdeg_le
      exact Set.mem_iUnion.mpr ⟨⟨u, hu1⟩, hsub hz⟩
  refine ⟨?_, hPF_eq_PQ⟩
  rw [isPostcriticallyFinite_iff]
  by_contra hinfF
  have hinfQ : ¬ Q.postCriticalSet.Finite := hPF_eq_PQ ▸ hinfF
  have hlin_growth : ∀ (G : K[X]), 2 ≤ G.natDegree → ¬ G.postCriticalSet.Finite →
      ∃ U₀ r : ℕ, 1 ≤ U₀ ∧ 1 ≤ r ∧ ∀ u : ℕ, U₀ ≤ u →
        (critValFinset (G.polyIterate u)).card =
          (critValFinset (G.polyIterate U₀)).card + r * (u - U₀) := by
    intro G hG2 hGinf
    let SG : ℕ → Finset K := fun u ↦ critValFinset (G.polyIterate u)
    have hSG_succ : ∀ u, 1 ≤ u → SG (u + 1) = SG u ∪ (SG u).image G.eval :=
      fun u hu ↦ critValFinset_polyIterate_succ hG2 hu
    have hSG_sub : ∀ u, 1 ≤ u → SG u ⊆ SG (u + 1) := fun u hu ↦ by
      rw [hSG_succ u hu]; exact Finset.subset_union_left
    let diffCard : ℕ → ℕ := fun u ↦ (SG (u + 1) \ SG u).card
    have hdiff_ant : ∀ u, 1 ≤ u → diffCard (u + 1) ≤ diffCard u := fun u hu ↦ by
      have hsub_img : SG (u + 2) \ SG (u + 1) ⊆ (SG (u + 1) \ SG u).image G.eval := by
        intro w hw
        rw [Finset.mem_sdiff, show u + 2 = (u + 1) + 1 by rfl, hSG_succ (u + 1) (by omega),
          Finset.mem_union] at hw
        rcases hw.1 with hw1 | hw2
        · exact absurd hw1 hw.2
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw2
          refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun hxu ↦ hw.2 ?_⟩, rfl⟩
          rw [hSG_succ u hu]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxu)
      exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
    obtain ⟨U₀, hU₀, hconst⟩ := eventually_const_of_antitone_from_one diffCard hdiff_ant
    set r := diffCard U₀
    have hcard_form : ∀ u, U₀ ≤ u → (SG u).card = (SG U₀).card + r * (u - U₀) := by
      intro u hu
      induction u with
      | zero => omega
      | succ u ih =>
        rcases eq_or_lt_of_le hu with heq | hlt
        · subst heq; simp
        · have hu' : U₀ ≤ u := by omega
          have hsdiff : (SG (u + 1)).card = (SG u).card + diffCard u := by
            have := Finset.card_sdiff_add_card_eq_card (hSG_sub u (by omega))
            dsimp [diffCard]; omega
          rw [hsdiff, hconst u hu', ih hu', show u + 1 - U₀ = (u - U₀) + 1 by omega]
          ring
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · exfalso
      apply hGinf
      have hSG_mono : ∀ a b, 1 ≤ a → a ≤ b → SG a ⊆ SG b := fun a b ha hab ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction k with
        | zero => simp
        | succ k ihk => exact (ihk (by omega)).trans (hSG_sub (a + k) (by omega))
      have hSG_le_U₀ : ∀ u, 1 ≤ u → SG u ⊆ SG U₀ := fun u hu ↦ by
        rcases le_or_gt u U₀ with hle | hgt
        · exact hSG_mono u U₀ hu hle
        · have hcard_eq : (SG u).card = (SG U₀).card := by
            rw [hcard_form u hgt.le, hr0, zero_mul, add_zero]
          exact (Finset.eq_of_subset_of_card_le (hSG_mono U₀ u hU₀ hgt.le) hcard_eq.le).symm.subset
      refine ((SG U₀).finite_toSet).subset ?_
      rw [postCriticalSet_eq_iUnion_critValFinset hG2]
      intro z hz
      obtain ⟨⟨u, hu⟩, hz⟩ := Set.mem_iUnion.mp hz
      exact hSG_le_U₀ u hu hz
    · exact ⟨U₀, r, hU₀, by omega, hcard_form⟩
  obtain ⟨U₀, rF, hU₀, hrF, hSF⟩ := hlin_growth F hF hinfF
  obtain ⟨V₀, rQ, hV₀, hrQ, hTQ⟩ := hlin_growth Q hQ hinfQ
  let B : ℕ := (S U₀).card + (T V₀).card + rF * U₀ + rQ * (V₀ + 1) + 1
  let U₁ : ℕ := max U₀ (e ^ V₀ + 1)
  have hpow_bounds : ∀ u : ℕ, U₁ ≤ u →
      (d ^ rQ) ^ u ≤ e ^ B * (e ^ rF) ^ u ∧ (e ^ rF) ^ u ≤ e ^ B * (d ^ rQ) ^ u := by
    intro u hu
    have huU₀ : U₀ ≤ u := (le_max_left _ _).trans hu
    have hueV : e ^ V₀ + 1 ≤ u := (le_max_right _ _).trans hu
    have hdu_gt : e ^ V₀ < d ^ u := calc
      e ^ V₀ < u := by omega
      _ < 2 ^ u := Nat.lt_pow_self (by decide)
      _ ≤ d ^ u := Nat.pow_le_pow_left hF u
    have hex_v : ∃ v : ℕ, d ^ u < e ^ v :=
      ⟨d ^ u, (Nat.lt_pow_self (by decide : 1 < 2)).trans_le (Nat.pow_le_pow_left hQ _)⟩
    classical
    let v : ℕ := Nat.find hex_v
    have hv_spec : d ^ u < e ^ v := Nat.find_spec hex_v
    have hv_gt_V₀ : V₀ < v := by
      by_contra! hle
      have : e ^ v ≤ e ^ V₀ := Nat.pow_le_pow_right (by omega) hle
      omega
    have hv1_ge_V₀ : V₀ ≤ v - 1 := by omega
    have hv_min : e ^ (v - 1) ≤ d ^ u := by
      by_contra! hgt
      exact Nat.find_min hex_v (by omega : v - 1 < v) hgt
    have hc_lo : (T (v - 1)).card ≤ (S u).card := Finset.card_le_card
      (critValFinset_subset_of_comm (hcomm_iter u (v - 1)).symm
        (by rw [natDegree_polyIterate]; exact one_le_pow₀ (by omega))
        (by rw [natDegree_polyIterate, natDegree_polyIterate]; exact hv_min))
    have hc_hi : (S u).card ≤ (T v).card := Finset.card_le_card
      (critValFinset_subset_of_comm (hcomm_iter u v)
        (by rw [natDegree_polyIterate]; exact one_le_pow₀ (by omega))
        (by rw [natDegree_polyIterate, natDegree_polyIterate]; exact hv_spec.le))
    change (critValFinset (Q.polyIterate (v - 1))).card ≤
      (critValFinset (F.polyIterate u)).card at hc_lo
    change (critValFinset (F.polyIterate u)).card ≤
      (critValFinset (Q.polyIterate v)).card at hc_hi
    rw [hTQ (v - 1) hv1_ge_V₀, hSF u huU₀] at hc_lo
    rw [hSF u huU₀, hTQ v (by omega)] at hc_hi
    have hineq1 : rQ * v ≤ B + rF * u := by
      dsimp [B, S, T] at *
      have h1 : rQ * v ≤ rQ * (v - 1 - V₀) + rQ * (V₀ + 1) := by
        have : v ≤ (v - 1 - V₀) + (V₀ + 1) := by omega
        calc rQ * v ≤ rQ * ((v - 1 - V₀) + (V₀ + 1)) := Nat.mul_le_mul_left _ this
          _ = rQ * (v - 1 - V₀) + rQ * (V₀ + 1) := by ring
      have h2 : rF * (u - U₀) ≤ rF * u := Nat.mul_le_mul_left _ (Nat.sub_le u U₀)
      omega
    have hineq2 : rF * u ≤ B + rQ * (v - 1) := by
      dsimp [B, S, T] at *
      have h1 : rF * u = rF * (u - U₀) + rF * U₀ := by rw [← mul_add, Nat.sub_add_cancel huU₀]
      have h2 : rQ * (v - V₀) ≤ rQ * (v - 1) + rQ := by
        have : v - V₀ ≤ (v - 1) + 1 := by omega
        calc rQ * (v - V₀) ≤ rQ * ((v - 1) + 1) := Nat.mul_le_mul_left _ this
          _ = rQ * (v - 1) + rQ := by ring
      have h3 : rQ ≤ rQ * (V₀ + 1) := le_mul_of_one_le_right (Nat.zero_le _) (by omega)
      omega
    constructor
    · calc (d ^ rQ) ^ u = (d ^ u) ^ rQ := by rw [← pow_mul, ← pow_mul, mul_comm rQ u]
        _ ≤ (e ^ v) ^ rQ := Nat.pow_le_pow_left hv_spec.le rQ
        _ = e ^ (rQ * v) := by rw [← pow_mul, mul_comm v rQ]
        _ ≤ e ^ (B + rF * u) := Nat.pow_le_pow_right (by omega) hineq1
        _ = e ^ B * (e ^ rF) ^ u := by rw [pow_add, pow_mul]
    · calc (e ^ rF) ^ u = e ^ (rF * u) := (pow_mul e rF u).symm
        _ ≤ e ^ (B + rQ * (v - 1)) := Nat.pow_le_pow_right (by omega) hineq2
        _ = e ^ B * (e ^ (v - 1)) ^ rQ := by rw [pow_add, mul_comm rQ, pow_mul]
        _ ≤ e ^ B * (d ^ u) ^ rQ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv_min rQ)
        _ = e ^ B * (d ^ rQ) ^ u := by rw [← pow_mul, ← pow_mul, mul_comm u rQ]
  exact hpow rQ rF hrQ hrF
    (pow_eq_of_pow_le_mul_pow (one_le_pow₀ (by omega)) (one_le_pow₀ (by omega)) hpow_bounds)

end PostcriticalGrowth

section SubhyperbolicOrbifoldChebyshev

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
private lemma dvd_of_forall_rootMultiplicity_le {P R : K[X]} (hP : P ≠ 0)
    (hle : ∀ x : K, P.rootMultiplicity x ≤ R.rootMultiplicity x) : P ∣ R := by
  suffices h : ∀ n : ℕ, ∀ P R : K[X], P.natDegree = n → P ≠ 0 →
      (∀ x : K, P.rootMultiplicity x ≤ R.rootMultiplicity x) → P ∣ R from
    h P.natDegree P R rfl hP hle
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P R hn hP0 hrm
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [eq_C_of_natDegree_eq_zero hn] at hP0 ⊢
      exact ((C_ne_zero.mp hP0).isUnit.map C).dvd
    · rcases eq_or_ne R 0 with rfl | hR0
      · exact dvd_zero P
      · have hdegP : P.degree ≠ 0 := by
          rw [degree_eq_natDegree hP0, hn]; exact_mod_cast hn0
        obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hdegP
        set k := P.rootMultiplicity a
        set r := R.rootMultiplicity a
        have hk_pos : 0 < k := (rootMultiplicity_pos hP0).mpr ha
        have hkr : k ≤ r := hrm a
        obtain ⟨P₁, hP_eq, hP₁_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 a
        obtain ⟨R₁, hR_eq, hR₁_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR0 a
        have hP₁0 : P₁ ≠ 0 := right_ne_zero_of_mul (hP_eq ▸ hP0)
        have hR₁0 : R₁ ≠ 0 := right_ne_zero_of_mul (hR_eq ▸ hR0)
        have hP₁_lt : P₁.natDegree < n := by
          have hd := congr_arg natDegree hP_eq
          rw [hn, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hP₁0,
            natDegree_pow, natDegree_X_sub_C, mul_one] at hd
          omega
        have hrm₁ : ∀ x : K, P₁.rootMultiplicity x ≤ R₁.rootMultiplicity x := fun x ↦ by
          rcases eq_or_ne x a with rfl | hxa
          · rw [rootMultiplicity_eq_zero (fun h ↦ hP₁_ndvd (dvd_iff_isRoot.mpr h))]
            exact Nat.zero_le _
          · have hnot_pow : ∀ m : ℕ, ¬ ((X - C a : K[X]) ^ m).IsRoot x ∨ m = 0 := fun m ↦ by
              rcases eq_or_ne m 0 with rfl | hm0
              · exact Or.inr rfl
              · refine Or.inl fun h ↦ hxa (sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := m) ?_))
                simpa [IsRoot.def, eval_pow] using h
            have hrmP := congr_arg (fun Q : K[X] ↦ Q.rootMultiplicity x) hP_eq
            have hrmR := congr_arg (fun Q : K[X] ↦ Q.rootMultiplicity x) hR_eq
            rw [rootMultiplicity_mul (hP_eq ▸ hP0),
              rootMultiplicity_eq_zero ((hnot_pow k).resolve_right (by omega)), zero_add] at hrmP
            rcases eq_or_ne r 0 with hr0 | hr_ne
            · omega
            · rw [rootMultiplicity_mul (hR_eq ▸ hR0),
                rootMultiplicity_eq_zero ((hnot_pow r).resolve_right hr_ne), zero_add] at hrmR
              have := hrm x
              omega
        rw [hP_eq, hR_eq]
        exact mul_dvd_mul (pow_dvd_pow _ hkr) (ih P₁.natDegree hP₁_lt P₁ R₁ rfl hP₁0 hrm₁)

omit [IsAlgClosed K] in
private lemma natDegree_chebyshev_T_nat {d : ℕ} (hd : 1 ≤ d) :
    (Chebyshev.T K d).natDegree = d := by
  have h := congr_arg natDegree (Chebyshev.C_comp_two_mul_X K d)
  have h2X : (2 * X : K[X]).natDegree = 1 := by
    rw [← C_ofNat 2, natDegree_C_mul_X _ two_ne_zero]
  have h2T : (2 * Chebyshev.T K d).natDegree = (Chebyshev.T K d).natDegree := by
    rw [← C_ofNat 2, natDegree_C_mul two_ne_zero]
  rw [natDegree_comp, natDegree_chebyshev_C hd, h2X, mul_one, h2T] at h
  exact h.symm

private lemma eq_T_or_neg_T_of_ramification_neg_one_one {f : K[X]} (hf : 2 ≤ f.natDegree)
    (hpre_crit : ∀ x : K, (f.eval x = 1 ∨ f.eval x = -1) → x ≠ 1 → x ≠ -1 →
      x ∈ f.criticalPoints) :
    f = Chebyshev.T K f.natDegree ∨ f = -Chebyshev.T K f.natDegree := by
  set d := f.natDegree
  have hf1 : 1 ≤ d := by omega
  let P : K[X] := 1 - f ^ 2
  let R : K[X] := (1 - X ^ 2) * f.derivative ^ 2
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hP_deg : P.natDegree = 2 * d := by
    have h1 : P = -(f ^ 2 - C 1) := by dsimp [P]; rw [map_one]; ring
    rw [h1, natDegree_neg, natDegree_sub_C, natDegree_pow]
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hR_deg : R.natDegree = 2 * d := natDegree_one_sub_X_sq_mul_derivative_sq f
  have hR0 : R ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have h1X2_ne : (1 - X ^ 2 : K[X]) ≠ 0 := fun h0 ↦ by
    have := congr_arg (eval 0) h0; norm_num at this
  have hfd_ne : f.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hrm_le : ∀ x : K, P.rootMultiplicity x ≤ R.rootMultiplicity x := fun x ↦ by
    by_cases hfx : f.eval x = 1 ∨ f.eval x = -1
    · have hrmP : P.rootMultiplicity x = f.localDegree x :=
        rootMultiplicity_one_sub_sq_eq_localDegree hf1 hfx
      have hR_prod : R = (1 - X ^ 2) * (f.derivative * f.derivative) :=
        congr_arg ((1 - X ^ 2) * ·) (sq f.derivative)
      have hrmR : R.rootMultiplicity x =
          (1 - X ^ 2 : K[X]).rootMultiplicity x + 2 * (f.localDegree x - 1) := by
        rw [hR_prod, rootMultiplicity_mul (hR_prod ▸ hR0),
          rootMultiplicity_mul (mul_ne_zero hfd_ne hfd_ne),
          rootMultiplicity_derivative_eq_localDegree_sub_one hf1 x]
        omega
      rw [hrmP, hrmR]
      by_cases hx1 : x = 1 ∨ x = -1
      · have hx_root : (1 - X ^ 2 : K[X]).IsRoot x := by
          rcases hx1 with rfl | rfl <;> simp [IsRoot.def]
        have hpos1 := (rootMultiplicity_pos h1X2_ne).mpr hx_root
        have hposf := one_le_localDegree hf1 x
        omega
      · have hx_crit := hpre_crit x hfx (fun h ↦ hx1 (Or.inl h)) (fun h ↦ hx1 (Or.inr h))
        have h2f := (one_lt_localDegree_iff_mem_criticalPoints hf1 x).mpr hx_crit
        omega
    · have hnotP : ¬ P.IsRoot x := by
        dsimp [P]
        rw [IsRoot.def, eval_sub, eval_one, eval_pow, sub_eq_zero, eq_comm, sq_eq_one_iff]
        exact hfx
      rw [rootMultiplicity_eq_zero hnotP]; exact Nat.zero_le _
  obtain ⟨Q, hRQ⟩ := dvd_of_forall_rootMultiplicity_le hP0 hrm_le
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hRQ ▸ hR0)
  have hQ_deg0 : Q.natDegree = 0 := by
    have hd := congr_arg natDegree hRQ
    rw [hR_deg, natDegree_mul hP0 hQ0, hP_deg] at hd; omega
  have hP_lc : P.leadingCoeff = -f.leadingCoeff ^ 2 := by
    have h1 : P = -(f ^ 2 - C 1) := by dsimp [P]; rw [map_one]; ring
    have hdeg_f2 : (f ^ 2).natDegree = 2 * d := natDegree_pow f 2
    rw [h1, leadingCoeff_neg, leadingCoeff, natDegree_sub_C, coeff_sub, ← leadingCoeff,
      leadingCoeff_pow, coeff_C_of_ne_zero (by omega), sub_zero]
  have hR_lc : R.leadingCoeff = -(d : K) ^ 2 * f.leadingCoeff ^ 2 :=
    leadingCoeff_one_sub_X_sq_mul_derivative_sq f
  have hQ_eq : Q = (d : K[X]) ^ 2 := by
    rw [eq_C_of_natDegree_eq_zero hQ_deg0] at hRQ ⊢
    have hlc := congr_arg leadingCoeff hRQ
    rw [hR_lc, leadingCoeff_mul, hP_lc, leadingCoeff_C] at hlc
    have hflc0 : -f.leadingCoeff ^ 2 ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hf0))
    have hq_val : Q.coeff 0 = (d : K) ^ 2 := mul_left_cancel₀ hflc0 (by linear_combination hlc.symm)
    rw [hq_val, map_pow, map_natCast]
  have hdiff_eq : (1 - X ^ 2) * f.derivative ^ 2 = (d : K[X]) ^ 2 * (1 - f ^ 2) := by
    calc (1 - X ^ 2) * f.derivative ^ 2 = P * Q := hRQ
      _ = (d : K[X]) ^ 2 * (1 - f ^ 2) := by rw [hQ_eq, mul_comm]
  have hode_f := second_order_ode_of_differential_eq hf1 hdiff_eq
  set Td : K[X] := Chebyshev.T K d
  have hTd_deg : Td.natDegree = d := natDegree_chebyshev_T_nat hf1
  have hode_T : (1 - X ^ 2) * Td.derivative.derivative =
      X * Td.derivative - (d : K[X]) ^ 2 * Td := by
    have hT_diff : (1 - X ^ 2) * Td.derivative ^ 2 = (Td.natDegree : K[X]) ^ 2 * (1 - Td ^ 2) := by
      rw [hTd_deg]
      simpa using (Chebyshev.sq_mul_one_sub_T_sq_eq (R := K) d).symm
    simpa only [hTd_deg] using second_order_ode_of_differential_eq (by omega : 1 ≤ Td.natDegree)
      hT_diff
  have hTd0 : Td ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  let c : K := f.leadingCoeff / Td.leadingCoeff
  let H : K[X] := f - C c * Td
  have hH_ode : (1 - X ^ 2) * H.derivative.derivative =
      X * H.derivative - (d : K[X]) ^ 2 * H := by
    dsimp [H]
    simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
    linear_combination hode_f - C c * hode_T
  have hH_zero : H = 0 := by
    by_cases hH0 : H = 0
    · exact hH0
    · refine eq_zero_of_chebyshev_ode_of_natDegree_lt hH_ode ?_
      have hH_le : H.natDegree ≤ d :=
        (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le c Td).trans hTd_deg.le))
      refine lt_of_le_of_ne hH_le fun heq ↦ ?_
      have hlcH : H.coeff d ≠ 0 := heq ▸ leadingCoeff_ne_zero.mpr hH0
      dsimp [H, c] at hlcH
      rw [coeff_C_mul, ← hTd_deg, coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hTd0), hTd_deg, coeff_natDegree,
        sub_self] at hlcH
      exact hlcH rfl
  have hf_eq_cT : f = C c * Td := sub_eq_zero.mp hH_zero
  have hc_sq : c ^ 2 = 1 := by
    have hev := congr_arg (eval 1) hdiff_eq
    rw [hf_eq_cT] at hev
    dsimp [Td] at hev
    simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_natCast, eval_C,
      Chebyshev.T_eval_one, mul_one, one_pow, sub_self, zero_mul] at hev
    have hd0 : (d : K) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    have h1 : 1 - c ^ 2 = 0 := (mul_eq_zero.mp hev.symm).resolve_left hd0
    linear_combination -h1
  rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
  · rw [hc1, map_one, one_mul] at hf_eq_cT; exact Or.inl hf_eq_cT
  · rw [hcm1, map_neg, map_one, neg_one_mul] at hf_eq_cT; exact Or.inr hf_eq_cT

omit [CharZero K] in
private lemma isLinearlyConjugate_C_mul_X_sub_pow {d : ℕ} (hd : 2 ≤ d) {c z₀ : K} (hc : c ≠ 0) :
    (C c * (X - C z₀) ^ d + C z₀).IsLinearlyConjugate (X ^ d) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < d - 1)
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at ha; exact hc ha.symm
  refine isLinearlyConjugate_iff_exists.mpr ⟨a, -(a * z₀), ha0.isUnit, ?_⟩
  simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
  have hlin : C a * X + C (-(a * z₀)) = C a * (X - C z₀) := by rw [map_neg, map_mul]; ring
  rw [hlin, mul_pow, ← C_pow]
  have hac : C a * C c = C (a ^ d) := by
    rw [← C_mul, ← ha, ← pow_succ', show d - 1 + 1 = d by omega]
  calc C a * (C c * (X - C z₀) ^ d + C z₀) + C (-(a * z₀))
      = (C a * C c) * (X - C z₀) ^ d + (C a * C z₀ + C (-(a * z₀))) := by ring
    _ = C (a ^ d) * (X - C z₀) ^ d := by rw [hac, ← map_mul, ← map_add]; simp

end SubhyperbolicOrbifoldChebyshev

section SmoothFiberInjectivity

private lemma hasSubst_of_eval_zero {K : Type*} [Field K] {P : K[X]} (h0 : P.eval 0 = 0) :
    PowerSeries.HasSubst (P : PowerSeries K) :=
  PowerSeries.HasSubst.of_constantCoeff_zero
    (by change PowerSeries.constantCoeff (P : PowerSeries K) = 0
        rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, h0])

private lemma powerSeries_subst_comp {K : Type*} [Field K] {A B : PowerSeries K}
    (hA : PowerSeries.HasSubst A) (hB : PowerSeries.HasSubst B) (F : PowerSeries K) :
    PowerSeries.subst B (PowerSeries.subst A F) = PowerSeries.subst (PowerSeries.subst B A) F :=
  PowerSeries.subst_comp_subst_apply (R := K) (S := K) (T := K) (υ := Unit) hA hB F

private lemma coe_aeval_powerSeries_comp {K : Type*} [Field K] (p q : K[X]) :
    ↑(Polynomial.aeval (↑q : PowerSeries K) p) = (↑(p.comp q) : PowerSeries K) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [add_comp, ih₁, ih₂]
  | monomial k c =>
    simp only [monomial_comp, aeval_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow]
    rfl

private lemma eq_of_eval_eq_of_localDegree_eq_one {K : Type*} [Field K] [CharZero K]
    {A₁ B₁ A₂ B₂ : K[X]} (hA₁ : 1 ≤ A₁.natDegree) (hA₂ : 1 ≤ A₂.natDegree)
    (hcomm : A₁.comp B₂ = B₁.comp A₂)
    {P₁ P₂ : MvPolynomial (Fin 2) K} (hP₂_ne : MvPolynomial.aeval ![B₂, A₂] P₂ ≠ 0)
    (hrat : X * MvPolynomial.aeval ![B₂, A₂] P₂ = MvPolynomial.aeval ![B₂, A₂] P₁)
    {x₀ w₁ w₂ : K} (hloc : A₁.localDegree x₀ = 1)
    (hB₂_1 : B₂.eval w₁ = x₀) (hB₂_2 : B₂.eval w₂ = x₀)
    (hA₂_eq : A₂.eval w₁ = A₂.eval w₂) : w₁ = w₂ := by
  set y₀ := A₂.eval w₁
  set z := A₁.eval x₀
  have hB₁_y₀ : B₁.eval y₀ = z := by
    have := congr_arg (eval w₁) hcomm
    rwa [eval_comp, eval_comp, hB₂_1, eq_comm] at this
  let g_poly : K[X] := A₁.comp (X + C x₀) - C z
  let h_poly : K[X] := B₁.comp (X + C y₀) - C z
  let G : PowerSeries K := ↑g_poly
  let H : PowerSeries K := ↑h_poly
  have hg_ev0 : g_poly.eval 0 = 0 := by simp [g_poly, z]
  have hh_ev0 : h_poly.eval 0 = 0 := by simp [h_poly, hB₁_y₀]
  have hG_cc : G.constantCoeff = 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, hg_ev0]
  have hG_sub : PowerSeries.HasSubst G := hasSubst_of_eval_zero hg_ev0
  have hH_sub : PowerSeries.HasSubst H := hasSubst_of_eval_zero hh_ev0
  have hG_c1_ne : PowerSeries.coeff 1 G ≠ 0 := by
    have hnot_crit : x₀ ∉ A₁.criticalPoints :=
      (localDegree_eq_one_iff_notMem_criticalPoints hA₁ x₀).mp hloc
    have hd1 : g_poly.derivative.eval 0 = A₁.derivative.eval x₀ := by simp [g_poly, derivative_comp]
    have hc1 : g_poly.coeff 1 = g_poly.derivative.eval 0 := by
      rw [← coeff_zero_eq_eval_zero]; simp [coeff_derivative]
    simpa [G, Polynomial.coeff_coe, hc1, hd1, mem_criticalPoints] using hnot_crit
  have hG_unit : IsUnit (PowerSeries.coeff 1 G) := hG_c1_ne.isUnit
  obtain ⟨G_inv, hG_inv⟩ : ∃ G_inv : PowerSeries K, PowerSeries.subst G G_inv = PowerSeries.X :=
    ⟨G.substInvOfIsUnit hG_unit, G.subst_substInvOfIsUnit_left hG_cc hG_unit⟩
  obtain ⟨ξ, hξ_eq⟩ : ∃ ξ : PowerSeries K, ξ = PowerSeries.subst H G_inv :=
    ⟨PowerSeries.subst H G_inv, rfl⟩
  obtain ⟨F₁, hF₁_eq⟩ : ∃ F₁ : PowerSeries K,
      F₁ = MvPolynomial.aeval ![ξ + PowerSeries.C x₀, PowerSeries.X + PowerSeries.C y₀] P₁ :=
    ⟨_, rfl⟩
  obtain ⟨F₂, hF₂_eq⟩ : ∃ F₂ : PowerSeries K,
      F₂ = MvPolynomial.aeval ![ξ + PowerSeries.C x₀, PowerSeries.X + PowerSeries.C y₀] P₂ :=
    ⟨_, rfl⟩
  have hbranch : ∀ (w : K), B₂.eval w = x₀ → A₂.eval w = y₀ →
      ∃ V : PowerSeries K, V ≠ 0 ∧ V.constantCoeff = 0 ∧
        ∃ hV_sub : PowerSeries.HasSubst V,
          (PowerSeries.substAlgHom hV_sub F₂) * ↑(X + C w : K[X]) =
            PowerSeries.substAlgHom hV_sub F₁ ∧
          PowerSeries.substAlgHom hV_sub F₂ =
            ↑((MvPolynomial.aeval ![B₂, A₂] P₂).comp (X + C w)) := by
    intro w hBw hAw
    let u_poly : K[X] := B₂.comp (X + C w) - C x₀
    let v_poly : K[X] := A₂.comp (X + C w) - C y₀
    have hu0 : u_poly.eval 0 = 0 := by simp [u_poly, hBw]
    have hv0 : v_poly.eval 0 = 0 := by simp [v_poly, hAw]
    have hU_sub : PowerSeries.HasSubst (↑u_poly : PowerSeries K) := hasSubst_of_eval_zero hu0
    have hV_sub : PowerSeries.HasSubst (↑v_poly : PowerSeries K) := hasSubst_of_eval_zero hv0
    have hv_ne : v_poly ≠ 0 := by
      have hd : v_poly.natDegree = A₂.natDegree := by
        dsimp [v_poly]; rw [natDegree_sub_C, natDegree_comp, natDegree_add_C, natDegree_X, mul_one]
      exact ne_zero_of_natDegree_gt (n := 0) (by omega)
    have hV_ne : (↑v_poly : PowerSeries K) ≠ 0 := by rwa [ne_eq, Polynomial.coe_eq_zero_iff]
    have hV_cc : (↑v_poly : PowerSeries K).constantCoeff = 0 := by
      rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, hv0]
    have hgu_hv : g_poly.comp u_poly = h_poly.comp v_poly := by
      have h1 : (X + C x₀).comp u_poly = B₂.comp (X + C w) := by
        dsimp [u_poly]; simp only [add_comp, X_comp, C_comp]; ring
      have h2 : (X + C y₀).comp v_poly = A₂.comp (X + C w) := by
        dsimp [v_poly]; simp only [add_comp, X_comp, C_comp]; ring
      dsimp [g_poly, h_poly]
      rw [sub_comp, C_comp, comp_assoc, h1, sub_comp, C_comp, comp_assoc, h2,
        ← comp_assoc A₁ B₂, hcomm, comp_assoc]
    have hGU_HV : PowerSeries.subst (↑u_poly : PowerSeries K) G =
        PowerSeries.subst (↑v_poly : PowerSeries K) H := by
      rw [← PowerSeries.coe_substAlgHom hU_sub, ← PowerSeries.coe_substAlgHom hV_sub]
      dsimp [G, H]
      rw [PowerSeries.substAlgHom_coe, PowerSeries.substAlgHom_coe, coe_aeval_powerSeries_comp,
        coe_aeval_powerSeries_comp, hgu_hv]
    have hU_eq_ξV : (↑u_poly : PowerSeries K) = PowerSeries.substAlgHom hV_sub ξ := by
      rw [PowerSeries.coe_substAlgHom, hξ_eq]
      calc (↑u_poly : PowerSeries K)
          = PowerSeries.subst (↑u_poly : PowerSeries K) PowerSeries.X :=
              (PowerSeries.subst_X hU_sub).symm
        _ = PowerSeries.subst (↑u_poly : PowerSeries K) (PowerSeries.subst G G_inv) := by
              rw [hG_inv]
        _ = PowerSeries.subst (PowerSeries.subst (↑u_poly : PowerSeries K) G) G_inv :=
              powerSeries_subst_comp hG_sub hU_sub G_inv
        _ = PowerSeries.subst (PowerSeries.subst (↑v_poly : PowerSeries K) H) G_inv := by
              rw [hGU_HV]
        _ = PowerSeries.subst (↑v_poly : PowerSeries K) (PowerSeries.subst H G_inv) :=
              (powerSeries_subst_comp hH_sub hV_sub G_inv).symm
    have haeval_subst : ∀ Q_mv : MvPolynomial (Fin 2) K,
        PowerSeries.substAlgHom hV_sub
          (MvPolynomial.aeval ![ξ + PowerSeries.C x₀, PowerSeries.X + PowerSeries.C y₀] Q_mv) =
          ↑((MvPolynomial.aeval ![B₂, A₂] Q_mv).comp (X + C w)) := fun Q_mv ↦ by
      induction Q_mv using MvPolynomial.induction_on with
      | C c =>
        have h1 : MvPolynomial.aeval ![ξ + PowerSeries.C x₀, PowerSeries.X + PowerSeries.C y₀]
            (MvPolynomial.C c) = ↑(C c : K[X]) := by simp
        have h2 : MvPolynomial.aeval ![B₂, A₂] (MvPolynomial.C c) = C c := by simp
        rw [h1, h2, PowerSeries.substAlgHom_coe, aeval_C, C_comp]; simp
      | add p q ihp ihq =>
        rw [map_add, map_add, ihp, ihq, map_add, add_comp, Polynomial.coe_add]
      | mul_X p i ihp =>
        rw [map_mul, map_mul, ihp, map_mul, mul_comp, Polynomial.coe_mul]
        congr 1
        fin_cases i
        · simp only [MvPolynomial.aeval_X, Fin.zero_eta, Matrix.cons_val_zero, map_add,
            ← Polynomial.coe_C]
          rw [PowerSeries.substAlgHom_coe hV_sub (C x₀), aeval_C, ← hU_eq_ξV]
          dsimp [u_poly]; simp [sub_add_cancel]
        · simp only [MvPolynomial.aeval_X, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            map_add, PowerSeries.substAlgHom_X, ← Polynomial.coe_C]
          rw [PowerSeries.substAlgHom_coe hV_sub (C y₀), aeval_C]
          dsimp [v_poly]; simp [sub_add_cancel]
    have hmul_id : (PowerSeries.substAlgHom hV_sub F₂) * ↑(X + C w : K[X]) =
        PowerSeries.substAlgHom hV_sub F₁ := by
      rw [hF₂_eq, hF₁_eq, haeval_subst P₂, haeval_subst P₁, ← Polynomial.coe_mul]
      congr 1
      have hc := congr_arg (fun M : K[X] ↦ M.comp (X + C w)) hrat
      rwa [mul_comp, X_comp, mul_comm] at hc
    exact ⟨↑v_poly, hV_ne, hV_cc, hV_sub, hmul_id, hF₂_eq ▸ haeval_subst P₂⟩
  obtain ⟨V₁, hV₁_ne, hV₁_cc, hV₁_sub, hrel₁, hF₂_1⟩ := hbranch w₁ hB₂_1 rfl
  obtain ⟨V₂, hV₂_ne, hV₂_cc, hV₂_sub, hrel₂, _⟩ := hbranch w₂ hB₂_2 hA₂_eq.symm
  have hF₂_ne : F₂ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hF₂_1
    have hp_ne : (MvPolynomial.aeval ![B₂, A₂] P₂).comp (X + C w₁) ≠ 0 := fun hp0 ↦ by
      have hc := congr_arg (fun M : K[X] ↦ M.comp (X - C w₁)) hp0
      exact hP₂_ne (by simpa [comp_assoc] using hc)
    exact hp_ne (Polynomial.coe_eq_zero_iff.mp hF₂_1.symm)
  set r := F₂.order.toNat
  set U := F₂.divXPowOrder
  have hF₂_fac : PowerSeries.X ^ r * U = F₂ := PowerSeries.X_pow_order_mul_divXPowOrder
  have hU_cc_ne : U.constantCoeff ≠ 0 :=
    PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hF₂_ne
  have hV₁_ord_ne_top : V₁.order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hV₁_ne
  have hV₁_ord_pos : 1 ≤ V₁.order := PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hV₁_cc
  obtain ⟨G₁, hF₁_fac⟩ : ∃ G₁ : PowerSeries K, F₁ = PowerSeries.X ^ r * G₁ := by
    rcases eq_or_ne F₁ 0 with rfl | hF₁_ne
    · exact ⟨0, by simp⟩
    · set s := F₁.order.toNat
      set W₁ := F₁.divXPowOrder
      have hW₁_fac : PowerSeries.X ^ s * W₁ = F₁ := PowerSeries.X_pow_order_mul_divXPowOrder
      have hW₁_cc : W₁.constantCoeff ≠ 0 :=
        PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hF₁_ne
      have hsub_W₁_cc : (PowerSeries.substAlgHom hV₁_sub W₁ : PowerSeries K).constantCoeff ≠ 0 := by
        rw [PowerSeries.coe_substAlgHom,
          PowerSeries.constantCoeff_subst_of_constantCoeff_zero hV₁_cc]
        simpa using hW₁_cc
      have hord_W₁ :
          PowerSeries.order (PowerSeries.substAlgHom hV₁_sub W₁ : PowerSeries K) = 0 := by
        by_contra h0
        exact hsub_W₁_cc (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h0)
      have hrel_s : V₁ ^ s * (PowerSeries.substAlgHom hV₁_sub W₁ : PowerSeries K) =
          V₁ ^ r * ((PowerSeries.substAlgHom hV₁_sub U : PowerSeries K) * ↑(X + C w₁ : K[X])) := by
        calc V₁ ^ s * PowerSeries.substAlgHom hV₁_sub W₁
            = PowerSeries.substAlgHom hV₁_sub (PowerSeries.X ^ s * W₁) := by
                rw [map_mul, map_pow, PowerSeries.substAlgHom_X]
          _ = PowerSeries.substAlgHom hV₁_sub F₁ := by rw [hW₁_fac]
          _ = (PowerSeries.substAlgHom hV₁_sub F₂) * ↑(X + C w₁ : K[X]) := hrel₁.symm
          _ = V₁ ^ r * (PowerSeries.substAlgHom hV₁_sub U * ↑(X + C w₁ : K[X])) := by
                rw [← hF₂_fac, map_mul, map_pow, PowerSeries.substAlgHom_X, mul_assoc]
      have hord_eq := congr_arg PowerSeries.order hrel_s
      rw [PowerSeries.order_mul, PowerSeries.order_pow, hord_W₁, add_zero,
        PowerSeries.order_mul, PowerSeries.order_pow] at hord_eq
      have hrs_ord : r • V₁.order ≤ s • V₁.order := hord_eq ▸ le_self_add
      rcases ENat.ne_top_iff_exists.mp hV₁_ord_ne_top with ⟨m_ord, hm_ord⟩
      rw [← hm_ord] at hV₁_ord_pos hrs_ord
      have hm_pos : 1 ≤ m_ord := by exact_mod_cast hV₁_ord_pos
      have hrs_nat : r * m_ord ≤ s * m_ord := by
        rw [nsmul_eq_mul, nsmul_eq_mul] at hrs_ord
        exact_mod_cast hrs_ord
      have hrs : r ≤ s := le_of_mul_le_mul_right hrs_nat (by omega)
      refine ⟨PowerSeries.X ^ (s - r) * W₁, ?_⟩
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hrs, hW₁_fac]
  have heval_cc : ∀ (V : PowerSeries K) (hV_ne : V ≠ 0) (hV_cc : V.constantCoeff = 0)
      (hV_sub : PowerSeries.HasSubst V) (w : K),
      (PowerSeries.substAlgHom hV_sub F₂) * ↑(X + C w : K[X]) =
        PowerSeries.substAlgHom hV_sub F₁ →
      U.constantCoeff * w = G₁.constantCoeff := by
    intro V hV_ne hV_cc hV_sub w hrel
    rw [← hF₂_fac, hF₁_fac, map_mul, map_mul, map_pow, PowerSeries.substAlgHom_X,
      mul_assoc] at hrel
    have hVr_ne : (V : PowerSeries K) ^ r ≠ 0 := pow_ne_zero r hV_ne
    have hcan : PowerSeries.subst V U * ↑(X + C w : K[X]) = PowerSeries.subst V G₁ := by
      rw [← PowerSeries.coe_substAlgHom hV_sub]
      exact mul_left_cancel₀ hVr_ne hrel
    have hcc := congr_arg PowerSeries.constantCoeff hcan
    rw [map_mul, Polynomial.constantCoeff_coe,
      PowerSeries.constantCoeff_eq (PowerSeries.subst V U),
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hV_cc,
      PowerSeries.constantCoeff_eq (PowerSeries.subst V G₁),
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hV_cc] at hcc
    simpa using hcc
  exact mul_left_cancel₀ hU_cc_ne
    ((heval_cc V₁ hV₁_ne hV₁_cc hV₁_sub w₁ hrel₁).trans
      (heval_cc V₂ hV₂_ne hV₂_cc hV₂_sub w₂ hrel₂).symm)

end SmoothFiberInjectivity

section MainRigidityTheorem

private lemma card_preimageFinset_le_natDegree {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] {S : K[X]} (hS : 1 ≤ S.natDegree) (z : K) :
    (S.preimageFinset z).card ≤ S.natDegree := calc
  (S.preimageFinset z).card = ∑ _ ∈ S.preimageFinset z, 1 := by simp
  _ ≤ ∑ x ∈ S.preimageFinset z, S.localDegree x :=
      Finset.sum_le_sum fun x _ ↦ one_le_localDegree hS x
  _ = S.natDegree := sum_localDegree_preimage_eq_natDegree hS z

private lemma sum_card_preimageFinset_eq {K : Type*} [Field K] [DecidableEq K]
    {S : K[X]} (hS : 1 ≤ S.natDegree) (P : Finset K) :
    ∑ z ∈ P, (S.preimageFinset z).card = (S.preimageFinsetOfFinset P).card := by
  rw [preimageFinsetOfFinset_def, Finset.card_biUnion]
  intro z₁ _ z₂ _ hz12
  exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    hz12 (((mem_preimageFinset hS).mp hx1).symm.trans ((mem_preimageFinset hS).mp hx2))

private lemma card_preimageFinsetOfFinset_add_sub_one {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [DecidableEq K] {S : K[X]} (hS : 1 ≤ S.natDegree) {P : Finset K}
    (hcrit : ∀ c ∈ S.criticalPoints, S.eval c ∈ P) :
    (S.preimageFinsetOfFinset P).card + (S.natDegree - 1) = S.natDegree * P.card := by
  have hSd : S.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hsub : S.criticalPointsFinset ⊆ S.preimageFinsetOfFinset P := fun c hc ↦
    (mem_preimageFinsetOfFinset hS).mpr (hcrit c ((mem_criticalPointsFinset hSd).mp hc))
  have hsum_sub : ∑ x ∈ S.preimageFinsetOfFinset P, (S.localDegree x - 1) = S.natDegree - 1 := by
    rw [← Finset.sum_subset hsub]
    · exact sum_localDegree_sub_one_criticalPoints_eq_natDegree_sub_one hS
    · intro x _ hx_not
      have h1 : S.localDegree x = 1 :=
        (localDegree_eq_one_iff_notMem_criticalPoints hS x).mpr
          fun hc ↦ hx_not ((mem_criticalPointsFinset hSd).mpr hc)
      omega
  have hpoint : ∀ x ∈ S.preimageFinsetOfFinset P,
      1 + (S.localDegree x - 1) = S.localDegree x := fun x _ ↦ by
    have := one_le_localDegree hS x; omega
  calc (S.preimageFinsetOfFinset P).card + (S.natDegree - 1)
      = (∑ _ ∈ S.preimageFinsetOfFinset P, 1) +
          ∑ x ∈ S.preimageFinsetOfFinset P, (S.localDegree x - 1) := by rw [hsum_sub]; simp
    _ = ∑ x ∈ S.preimageFinsetOfFinset P, (1 + (S.localDegree x - 1)) :=
          Finset.sum_add_distrib.symm
    _ = ∑ x ∈ S.preimageFinsetOfFinset P, S.localDegree x := Finset.sum_congr rfl hpoint
    _ = S.natDegree * P.card := sum_localDegree_preimageFinsetOfFinset hS P

private lemma natDegree_mul_card_le_card_preimageFinsetOfFinset_add {K : Type*} [Field K]
    [CharZero K] [IsAlgClosed K] [DecidableEq K] {R : K[X]} (hR : 1 ≤ R.natDegree) (Y : Finset K) :
    R.natDegree * Y.card ≤ (R.preimageFinsetOfFinset Y).card + (R.natDegree - 1) := by
  have hsum_le : ∑ s ∈ R.preimageFinsetOfFinset Y, (R.localDegree s - 1) ≤ R.natDegree - 1 := by
    have heq_crit : ∑ s ∈ R.preimageFinsetOfFinset Y, (R.localDegree s - 1) =
        ∑ s ∈ R.criticalPreimageFinset Y, (R.localDegree s - 1) := by
      refine (Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hnot ↦ ?_)).symm
      · exact (mem_preimageFinsetOfFinset hR).mpr ((mem_criticalPreimageFinset hR).mp hs).2
      · have hsY : R.eval s ∈ Y := (mem_preimageFinsetOfFinset hR).mp hs
        have hnc : s ∉ R.criticalPoints := fun hc ↦
          hnot ((mem_criticalPreimageFinset hR).mpr ⟨hc, hsY⟩)
        rw [(localDegree_eq_one_iff_notMem_criticalPoints hR s).mpr hnc]; rfl
    rw [heq_crit]
    exact sum_localDegree_sub_one_criticalPreimageFinset_le hR Y
  have hpoint : ∀ s ∈ R.preimageFinsetOfFinset Y,
      R.localDegree s = 1 + (R.localDegree s - 1) := fun s _ ↦ by
    have := one_le_localDegree hR s; omega
  have htot : R.natDegree * Y.card =
      (R.preimageFinsetOfFinset Y).card +
        ∑ s ∈ R.preimageFinsetOfFinset Y, (R.localDegree s - 1) := by
    rw [← sum_localDegree_preimageFinsetOfFinset hR Y, Finset.sum_congr rfl hpoint,
      Finset.sum_add_distrib]
    simp
  omega

private lemma preimageFinset_comp_eq_biUnion {K : Type*} [Field K] [DecidableEq K]
    {A B : K[X]} (hA : 1 ≤ A.natDegree) (hB : 1 ≤ B.natDegree) (z : K) :
    (A.comp B).preimageFinset z = (A.preimageFinset z).biUnion B.preimageFinset := by
  have hAB : 1 ≤ (A.comp B).natDegree := by rw [natDegree_comp]; exact Nat.mul_pos hA hB
  ext w
  rw [mem_preimageFinset hAB, Finset.mem_biUnion, eval_comp]
  exact ⟨fun hw ↦ ⟨B.eval w, (mem_preimageFinset hA).mpr hw, (mem_preimageFinset hB).mpr rfl⟩,
    fun ⟨x, hx, hw⟩ ↦ ((mem_preimageFinset hB).mp hw).symm ▸ (mem_preimageFinset hA).mp hx⟩

private lemma not_isDisintegrated_of_comm_of_pow_ne_of_monic {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {F Q : K[X]} (hF : 2 ≤ F.natDegree) (hF_mon : F.Monic) (hQ : 2 ≤ Q.natDegree)
    (hcomm : F.comp Q = Q.comp F)
    (hpow : ∀ u v : ℕ, 0 < u → 0 < v → F.natDegree ^ u ≠ Q.natDegree ^ v) :
    ¬ IsDisintegrated F := by
  classical
  intro hdis
  set d := F.natDegree
  set e := Q.natDegree
  have hF1 : 1 ≤ d := by omega
  have hQ1 : 1 ≤ e := by omega
  obtain ⟨hpcf, hPQ⟩ := isPostcriticallyFinite_of_comm_of_pow_ne hF hQ hcomm hpow
  obtain ⟨P, hmemP⟩ : ∃ P : Finset K, ∀ {z : K}, z ∈ P ↔ z ∈ F.postCriticalSet :=
    ⟨hpcf.toFinset, fun {_} ↦ hpcf.mem_toFinset⟩
  have hP_nonempty : P.Nonempty := by
    have hd_deg : F.derivative.degree ≠ 0 := by
      rw [degree_eq_natDegree (derivative_ne_zero.mpr (by omega)), natDegree_derivative]
      exact_mod_cast (show d - 1 ≠ 0 by omega)
    obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_root F.derivative hd_deg
    exact ⟨F.eval c₀, hmemP.mpr (image_criticalPoints_subset_postCriticalSet F ⟨c₀, hc₀, rfl⟩)⟩
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr hP_nonempty
  have hP_maps : ∀ z ∈ P, F.eval z ∈ P := fun z hz ↦
    hmemP.mpr (mapsTo_postCriticalSet F (hmemP.mp hz))
  have hP_maps_iter : ∀ (k : ℕ), ∀ z ∈ P, (F.polyIterate k).eval z ∈ P := by
    intro k
    induction k with
    | zero => intro z hz; simpa [polyIterate_zero] using hz
    | succ k ihk => intro z hz; rw [polyIterate_succ, eval_comp]; exact hP_maps _ (ihk z hz)
  set W : Finset K := F.preimageFinsetOfFinset P
  have hP_sub_W : P ⊆ W := fun z hz ↦ (mem_preimageFinsetOfFinset hF1).mpr (hP_maps z hz)
  have hF_crit_P : ∀ c ∈ F.criticalPoints, F.eval c ∈ P := fun c hc ↦
    hmemP.mpr (image_criticalPoints_subset_postCriticalSet F ⟨c, hc, rfl⟩)
  have hW_card_eq : W.card + (d - 1) = d * P.card :=
    card_preimageFinsetOfFinset_add_sub_one hF1 hF_crit_P
  -- Step 1: Every preimage y₀ ∈ W \ P must be a critical point of F
  have hram : ∀ y₀ ∈ W, y₀ ∉ P → 2 ≤ F.localDegree y₀ := by
    intro y₀ hy₀W hy₀P
    by_contra! hlt
    have hy₀_loc1 : F.localDegree y₀ = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp hlt) (one_le_localDegree hF1 y₀)
    set z₀ := F.eval y₀
    have hz₀P : z₀ ∈ P := (mem_preimageFinsetOfFinset hF1).mp hy₀W
    have hz₀Q : z₀ ∈ Q.postCriticalSet := hPQ ▸ hmemP.mp hz₀P
    obtain ⟨v₀, hv₀, c_Q, hc_Q, hcQ_ev⟩ := mem_postCriticalSet_iff_exists_polyIterate.mp hz₀Q
    have hcQ_ord : 2 ≤ (Q.polyIterate v₀).localDegree c_Q := by
      have hcQ2 : 2 ≤ Q.localDegree c_Q :=
        (one_lt_localDegree_iff_mem_criticalPoints hQ1 c_Q).mpr hc_Q
      obtain ⟨v₀', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v₀ ≠ 0)
      rw [localDegree_polyIterate hQ1 (v₀' + 1) c_Q, Finset.prod_range_succ', polyIterate_zero,
        eval_X]
      have hprod_pos : 1 ≤ ∏ i ∈ Finset.range v₀',
          Q.localDegree ((Q.polyIterate (i + 1)).eval c_Q) :=
        Finset.one_le_prod fun i _ ↦ one_le_localDegree hQ1 _
      simpa using Nat.mul_le_mul hprod_pos hcQ2
    obtain ⟨u, v, hu, hv, hm_gt, hn_gt⟩ :=
      exists_large_coprime_quotients_of_pow_ne hF hQ hpow v₀ (2 * d * e ^ v₀ + d) hv₀
    set g := Nat.gcd (d ^ u) (e ^ v)
    set m := d ^ u / g
    set n := e ^ v / g
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (pow_pos (by omega) u)
    have hgm : g * m = d ^ u := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hgn : g * n = e ^ v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hm1 : 1 ≤ m := by omega
    have hn1 : 1 ≤ n := by omega
    obtain ⟨R, R₂, A₁, B₁, A₂, B₂, P₁, P₂, _, hR_deg, _, hR₂_deg, hA₁_deg, hB₁_deg, hA₂_deg,
      hB₂_deg, hFu_comp, hQv_comp, hRB₁_comp, hA₁B₂_comm, hP₂_ne, hrat⟩ :=
      exists_coprime_intertwiner_with_rat_inv hF hF_mon hQ hcomm hu (hv₀.trans hv)
    change R.natDegree = g at hR_deg
    change B₁.natDegree = n at hB₁_deg
    change B₂.natDegree = n at hB₂_deg
    have hR1 : 1 ≤ R.natDegree := hR_deg.symm ▸ hg_pos
    have hR₂1 : 1 ≤ R₂.natDegree := hR₂_deg.symm ▸ hg_pos
    have hA₁1 : 1 ≤ A₁.natDegree := hA₁_deg.symm ▸ hm1
    have hB₁1 : 1 ≤ B₁.natDegree := hB₁_deg.symm ▸ hn1
    have hA₂1 : 1 ≤ A₂.natDegree := hA₂_deg.symm ▸ hm1
    have hB₂1 : 1 ≤ B₂.natDegree := hB₂_deg.symm ▸ hn1
    set H₁ : K[X] := A₁.comp B₂
    have hH₁_deg : H₁.natDegree = m * n := by rw [natDegree_comp, hA₁_deg, hB₂_deg]
    have hH₁1 : 1 ≤ H₁.natDegree := hH₁_deg.symm ▸ Nat.mul_pos hm1 hn1
    have hA₁_crit_P : ∀ c ∈ A₁.criticalPoints, A₁.eval c ∈ P := fun c hc ↦ by
      obtain ⟨t, rfl⟩ := exists_eval_eq_of_pos_natDegree hR1 c
      have ht_ord : 2 ≤ (F.polyIterate u).localDegree t := by
        rw [hFu_comp, localDegree_comp hA₁1 hR1]
        exact Nat.mul_le_mul ((one_lt_localDegree_iff_mem_criticalPoints hA₁1 _).mpr hc)
          (one_le_localDegree hR1 t)
      have hu_deg1 : 1 ≤ (F.polyIterate u).natDegree :=
        (natDegree_polyIterate F u).symm ▸ one_le_pow₀ hF1
      have hcv : (F.polyIterate u).eval t ∈ critValFinset (F.polyIterate u) :=
        (mem_critValFinset_iff hu_deg1).mpr
          ⟨t, (one_lt_localDegree_iff_mem_criticalPoints hu_deg1 t).mp ht_ord, rfl⟩
      have hpcs : (F.polyIterate u).eval t ∈ F.postCriticalSet :=
        (postCriticalSet_eq_iUnion_critValFinset hF).symm ▸ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hcv⟩
      exact hmemP.mpr (by simpa [hFu_comp, eval_comp] using hpcs)
    have hH₁_crit_P : ∀ w ∈ H₁.criticalPoints, H₁.eval w ∈ P := fun w hw ↦ by
      have hRR₂1 : 1 ≤ (R₂.comp R).natDegree := by rw [natDegree_comp]; exact Nat.mul_pos hR₂1 hR1
      obtain ⟨s, rfl⟩ := exists_eval_eq_of_pos_natDegree hRR₂1 w
      have htot_eq : H₁.comp (R₂.comp R) = (F.polyIterate u).comp (Q.polyIterate v) := calc
        H₁.comp (R₂.comp R) = A₁.comp ((B₂.comp R₂).comp R) := by simp [H₁, comp_assoc]
        _ = (A₁.comp R).comp (B₁.comp R) := by rw [← hRB₁_comp]; simp [comp_assoc]
        _ = (F.polyIterate u).comp (Q.polyIterate v) := by rw [hFu_comp, hQv_comp]
      have hFu1 : 1 ≤ (F.polyIterate u).natDegree :=
        (natDegree_polyIterate F u).symm ▸ one_le_pow₀ hF1
      have hQv1 : 1 ≤ (Q.polyIterate v).natDegree :=
        (natDegree_polyIterate Q v).symm ▸ one_le_pow₀ hQ1
      have hs_ord : 2 ≤ ((F.polyIterate u).comp (Q.polyIterate v)).localDegree s := by
        rw [← htot_eq, localDegree_comp hH₁1 hRR₂1]
        exact Nat.mul_le_mul ((one_lt_localDegree_iff_mem_criticalPoints hH₁1 _).mpr hw)
          (one_le_localDegree hRR₂1 s)
      rw [localDegree_comp hFu1 hQv1] at hs_ord
      have hval_eq : H₁.eval ((R₂.comp R).eval s) =
          (F.polyIterate u).eval ((Q.polyIterate v).eval s) := by
        simpa [eval_comp] using congr_arg (eval s) htot_eq
      rw [hval_eq]
      by_cases hsQ : 2 ≤ (Q.polyIterate v).localDegree s
      · have hsQ_crit := (one_lt_localDegree_iff_mem_criticalPoints hQv1 s).mp hsQ
        have hcvQ : (Q.polyIterate v).eval s ∈ critValFinset (Q.polyIterate v) :=
          (mem_critValFinset_iff hQv1).mpr ⟨s, hsQ_crit, rfl⟩
        have hpcsQ : (Q.polyIterate v).eval s ∈ Q.postCriticalSet := by
          rw [postCriticalSet_eq_iUnion_critValFinset hQ]
          exact Set.mem_iUnion.mpr ⟨⟨v, hv₀.trans hv⟩, hcvQ⟩
        exact hP_maps_iter u _ (hmemP.mpr (hPQ.symm ▸ hpcsQ))
      · have hQ1_s : (Q.polyIterate v).localDegree s = 1 :=
          le_antisymm (by omega) (one_le_localDegree hQv1 s)
        rw [hQ1_s, mul_one] at hs_ord
        have hsF_crit := (one_lt_localDegree_iff_mem_criticalPoints hFu1 _).mp hs_ord
        have hcvF : (F.polyIterate u).eval ((Q.polyIterate v).eval s) ∈
            critValFinset (F.polyIterate u) :=
          (mem_critValFinset_iff hFu1).mpr ⟨_, hsF_crit, rfl⟩
        have hpcsF : (F.polyIterate u).eval ((Q.polyIterate v).eval s) ∈ F.postCriticalSet := by
          rw [postCriticalSet_eq_iUnion_critValFinset hF]
          exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hcvF⟩
        exact hmemP.mpr hpcsF
    let U_A (z : K) : Finset K := (A₁.preimageFinset z).filter fun x ↦ A₁.localDegree x = 1
    let C_A (z : K) : Finset K := (A₁.preimageFinset z).filter fun x ↦ A₁.localDegree x ≠ 1
    let Δ_B (z : K) : ℕ := n - (B₁.preimageFinset z).card
    have hfib_ineq : ∀ z ∈ P,
        (H₁.preimageFinset z).card + (U_A z).card * Δ_B z ≤ (A₁.preimageFinset z).card * n := by
      intro z _
      have hB₁_le : (B₁.preimageFinset z).card ≤ n :=
        hB₁_deg ▸ card_preimageFinset_le_natDegree hB₁1 z
      have hpart : (A₁.preimageFinset z).card = (U_A z).card + (C_A z).card :=
        (Finset.card_filter_add_card_filter_not (fun x ↦ A₁.localDegree x = 1)).symm
      have hH₁_split : (H₁.preimageFinset z).card =
          (∑ x ∈ U_A z, (B₂.preimageFinset x).card) +
            ∑ x ∈ C_A z, (B₂.preimageFinset x).card := by
        rw [show H₁ = A₁.comp B₂ from rfl, preimageFinset_comp_eq_biUnion hA₁1 hB₂1,
          Finset.card_biUnion]
        · exact (Finset.sum_filter_add_sum_filter_not (A₁.preimageFinset z)
            (fun x ↦ A₁.localDegree x = 1) (fun x ↦ (B₂.preimageFinset x).card)).symm
        · intro x₁ _ x₂ _ hx12
          exact Finset.disjoint_left.mpr fun w hw1 hw2 ↦
            hx12 (((mem_preimageFinset hB₂1).mp hw1).symm.trans
              ((mem_preimageFinset hB₂1).mp hw2))
      have hU_bound : ∀ x ∈ U_A z, (B₂.preimageFinset x).card ≤ (B₁.preimageFinset z).card := by
        intro x hx
        have hx_pre : A₁.eval x = z := (mem_preimageFinset hA₁1).mp (Finset.mem_of_mem_filter x hx)
        have hx_loc : A₁.localDegree x = 1 := (Finset.mem_filter.mp hx).2
        have hmaps : (B₂.preimageFinset x).image A₂.eval ⊆ B₁.preimageFinset z := by
          intro y hy
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
          have hBw : B₂.eval w = x := (mem_preimageFinset hB₂1).mp hw
          refine (mem_preimageFinset hB₁1).mpr ?_
          have hc := congr_arg (eval w) hA₁B₂_comm
          rw [eval_comp, eval_comp, hBw, hx_pre] at hc
          exact hc.symm
        have hinj : Set.InjOn A₂.eval (B₂.preimageFinset x) := fun w₁ hw₁ w₂ hw₂ heq ↦
          eq_of_eval_eq_of_localDegree_eq_one hA₁1 hA₂1 hA₁B₂_comm hP₂_ne hrat hx_loc
            ((mem_preimageFinset hB₂1).mp hw₁) ((mem_preimageFinset hB₂1).mp hw₂) heq
        exact (Finset.card_image_of_injOn hinj).symm ▸ Finset.card_le_card hmaps
      have hsumU : ∑ x ∈ U_A z, (B₂.preimageFinset x).card ≤
          (U_A z).card * (B₁.preimageFinset z).card :=
        (Finset.sum_le_sum hU_bound).trans (by simp)
      have hsumC : ∑ x ∈ C_A z, (B₂.preimageFinset x).card ≤ (C_A z).card * n :=
        (Finset.sum_le_sum fun x _ ↦ hB₂_deg ▸ card_preimageFinset_le_natDegree hB₂1 x).trans
          (by simp)
      have hΔ_add : (B₁.preimageFinset z).card + Δ_B z = n := Nat.add_sub_of_le hB₁_le
      calc (H₁.preimageFinset z).card + (U_A z).card * Δ_B z
          ≤ (U_A z).card * (B₁.preimageFinset z).card + (C_A z).card * n +
              (U_A z).card * Δ_B z := by omega
        _ = (U_A z).card * ((B₁.preimageFinset z).card + Δ_B z) + (C_A z).card * n := by ring
        _ = (A₁.preimageFinset z).card * n := by rw [hΔ_add, ← add_mul, ← hpart]
    have htot_ineq : (H₁.preimageFinsetOfFinset P).card +
        ∑ z ∈ P, (U_A z).card * Δ_B z ≤ (A₁.preimageFinsetOfFinset P).card * n := calc
      (H₁.preimageFinsetOfFinset P).card + ∑ z ∈ P, (U_A z).card * Δ_B z
          = ∑ z ∈ P, ((H₁.preimageFinset z).card + (U_A z).card * Δ_B z) := by
              rw [Finset.sum_add_distrib, sum_card_preimageFinset_eq hH₁1 P]
        _ ≤ ∑ z ∈ P, (A₁.preimageFinset z).card * n := Finset.sum_le_sum hfib_ineq
        _ = (A₁.preimageFinsetOfFinset P).card * n := by
              rw [← Finset.sum_mul, sum_card_preimageFinset_eq hA₁1 P]
    have hH₁_rh := hH₁_deg ▸ card_preimageFinsetOfFinset_add_sub_one hH₁1 hH₁_crit_P
    have hA₁_rh := hA₁_deg ▸ card_preimageFinsetOfFinset_add_sub_one hA₁1 hA₁_crit_P
    have hkiller_z₀ : (U_A z₀).card * Δ_B z₀ ≤ n - 1 := by
      have hsingle := Finset.single_le_sum (fun z _ ↦ Nat.zero_le ((U_A z).card * Δ_B z)) hz₀P
      have hmn_pos : 1 ≤ m * n := Nat.mul_pos hm1 hn1
      have h1 : (A₁.preimageFinsetOfFinset P).card * n + (m - 1) * n = m * n * P.card := by
        calc (A₁.preimageFinsetOfFinset P).card * n + (m - 1) * n
            = ((A₁.preimageFinsetOfFinset P).card + (m - 1)) * n := (add_mul _ _ _).symm
          _ = (m * P.card) * n := by rw [hA₁_rh]
          _ = m * n * P.card := by ring
      have h2 : (m - 1) * n + n = m * n := by
        calc (m - 1) * n + n = (m - 1 + 1) * n := by ring
          _ = m * n := by rw [Nat.sub_add_cancel hm1]
      omega
    have hUA_lb : 2 * e ^ v₀ + 1 ≤ (U_A z₀).card := by
      set G_u := F.polyIterate (u - 1)
      have hGu_deg : G_u.natDegree = d ^ (u - 1) := natDegree_polyIterate F (u - 1)
      have hGu1 : 1 ≤ G_u.natDegree := hGu_deg.symm ▸ one_le_pow₀ hF1
      have hFu_split : F.polyIterate u = F.comp G_u := by
        conv_lhs => rw [show u = (u - 1) + 1 by omega, polyIterate_succ]
      have hGu_unram : ∀ t ∈ G_u.preimageFinset y₀, G_u.localDegree t = 1 := fun t ht ↦ by
        have ht_ev : G_u.eval t = y₀ := (mem_preimageFinset hGu1).mp ht
        by_contra hne1
        have hge2 : 2 ≤ G_u.localDegree t := by have := one_le_localDegree hGu1 t; omega
        rcases eq_or_ne (u - 1) 0 with hu0 | hu_pos
        · have hX : G_u = X := by dsimp [G_u]; rw [hu0, polyIterate_zero]
          rw [hX, localDegree_X] at hge2; omega
        · have ht_crit := (one_lt_localDegree_iff_mem_criticalPoints hGu1 t).mp hge2
          have hcv : y₀ ∈ critValFinset G_u := (mem_critValFinset_iff hGu1).mpr ⟨t, ht_crit, ht_ev⟩
          have hpcs : y₀ ∈ F.postCriticalSet := by
            rw [postCriticalSet_eq_iUnion_critValFinset hF]
            exact Set.mem_iUnion.mpr ⟨⟨u - 1, Nat.pos_of_ne_zero hu_pos⟩, hcv⟩
          exact hy₀P (hmemP.mpr hpcs)
      have hGu_card : (G_u.preimageFinset y₀).card = d ^ (u - 1) := by
        calc (G_u.preimageFinset y₀).card
            = ∑ t ∈ G_u.preimageFinset y₀, 1 := by simp
          _ = ∑ t ∈ G_u.preimageFinset y₀, G_u.localDegree t :=
              Finset.sum_congr rfl fun t ht ↦ (hGu_unram t ht).symm
          _ = d ^ (u - 1) := by rw [sum_localDegree_preimage_eq_natDegree hGu1, hGu_deg]
      have hsub_R : G_u.preimageFinset y₀ ⊆ (U_A z₀).biUnion R.preimageFinset := fun t ht ↦ by
        have ht_ev : G_u.eval t = y₀ := (mem_preimageFinset hGu1).mp ht
        have hFu_ev : (F.polyIterate u).eval t = z₀ := by rw [hFu_split, eval_comp, ht_ev]
        have hFu_loc : (F.polyIterate u).localDegree t = 1 := by
          rw [hFu_split, localDegree_comp hF1 hGu1, ht_ev, hy₀_loc1, hGu_unram t ht, mul_one]
        rw [hFu_comp, eval_comp] at hFu_ev
        rw [hFu_comp, localDegree_comp hA₁1 hR1] at hFu_loc
        exact Finset.mem_biUnion.mpr ⟨R.eval t,
          Finset.mem_filter.mpr ⟨(mem_preimageFinset hA₁1).mpr hFu_ev,
            Nat.eq_one_of_mul_eq_one_right hFu_loc⟩,
          (mem_preimageFinset hR1).mpr rfl⟩
      have hcard_le : d ^ (u - 1) ≤ (U_A z₀).card * g := calc
        d ^ (u - 1) = (G_u.preimageFinset y₀).card := hGu_card.symm
        _ ≤ ((U_A z₀).biUnion R.preimageFinset).card := Finset.card_le_card hsub_R
        _ ≤ ∑ x ∈ U_A z₀, (R.preimageFinset x).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ U_A z₀, g :=
            Finset.sum_le_sum fun x _ ↦ hR_deg ▸ card_preimageFinset_le_natDegree hR1 x
        _ = (U_A z₀).card * g := by simp
      have hgm_le : g * m ≤ g * (d * (U_A z₀).card) := calc
        g * m = d ^ u := hgm
        _ = d * d ^ (u - 1) := by conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
        _ ≤ d * ((U_A z₀).card * g) := Nat.mul_le_mul_left d hcard_le
        _ = g * (d * (U_A z₀).card) := by ring
      have hm_le : m ≤ d * (U_A z₀).card := le_of_mul_le_mul_left hgm_le hg_pos
      have hmul_le : d * (2 * e ^ v₀ + 1) ≤ d * (U_A z₀).card := by
        calc d * (2 * e ^ v₀ + 1) = 2 * d * e ^ v₀ + d := by ring
          _ ≤ m := hm_gt.le
          _ ≤ d * (U_A z₀).card := hm_le
      exact le_of_mul_le_mul_left hmul_le (by omega : 0 < d)
    have hn_lt_Δ : n < e ^ v₀ * (Δ_B z₀ + 1) := by
      set G_k := Q.polyIterate (v - v₀)
      have hGk_deg : G_k.natDegree = e ^ (v - v₀) := natDegree_polyIterate Q (v - v₀)
      have hGk1 : 1 ≤ G_k.natDegree := hGk_deg.symm ▸ one_le_pow₀ hQ1
      have hQv0_1 : 1 ≤ (Q.polyIterate v₀).natDegree := by
        rw [natDegree_polyIterate]; exact one_le_pow₀ hQ1
      have hQv1 : 1 ≤ (Q.polyIterate v).natDegree := by
        rw [natDegree_polyIterate]; exact one_le_pow₀ hQ1
      have hQv_split : Q.polyIterate v = (Q.polyIterate v₀).comp G_k := by
        dsimp [G_k]; rw [← polyIterate_add, Nat.add_sub_of_le hv]
      have hGk_sub : G_k.preimageFinset c_Q ⊆ (Q.polyIterate v).preimageFinset z₀ := fun s hs ↦ by
        have hs_ev : G_k.eval s = c_Q := (mem_preimageFinset hGk1).mp hs
        exact (mem_preimageFinset hQv1).mpr (by rw [hQv_split, eval_comp, hs_ev, hcQ_ev])
      have hQv_ram_sum : e ^ (v - v₀) ≤
          ∑ s ∈ (Q.polyIterate v).preimageFinset z₀, ((Q.polyIterate v).localDegree s - 1) := calc
        e ^ (v - v₀) = ∑ s ∈ G_k.preimageFinset c_Q, G_k.localDegree s := by
            rw [sum_localDegree_preimage_eq_natDegree hGk1, hGk_deg]
        _ ≤ ∑ s ∈ G_k.preimageFinset c_Q, ((Q.polyIterate v).localDegree s - 1) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            rw [hQv_split, localDegree_comp hQv0_1 hGk1, (mem_preimageFinset hGk1).mp hs]
            have hmul := Nat.mul_le_mul_right (G_k.localDegree s) hcQ_ord
            have := one_le_localDegree hGk1 s
            omega
        _ ≤ ∑ s ∈ (Q.polyIterate v).preimageFinset z₀, ((Q.polyIterate v).localDegree s - 1) :=
            Finset.sum_le_sum_of_subset hGk_sub
      have hQv_tot : ((Q.polyIterate v).preimageFinset z₀).card +
          ∑ s ∈ (Q.polyIterate v).preimageFinset z₀, ((Q.polyIterate v).localDegree s - 1) =
          e ^ v := by
        have hpt : ∀ s ∈ (Q.polyIterate v).preimageFinset z₀,
            1 + ((Q.polyIterate v).localDegree s - 1) = (Q.polyIterate v).localDegree s :=
          fun s _ ↦ by have := one_le_localDegree hQv1 s; omega
        calc ((Q.polyIterate v).preimageFinset z₀).card +
              ∑ s ∈ (Q.polyIterate v).preimageFinset z₀, ((Q.polyIterate v).localDegree s - 1)
            = ∑ s ∈ (Q.polyIterate v).preimageFinset z₀,
                (1 + ((Q.polyIterate v).localDegree s - 1)) := by
                rw [Finset.sum_add_distrib]; simp
          _ = ∑ s ∈ (Q.polyIterate v).preimageFinset z₀, (Q.polyIterate v).localDegree s :=
                Finset.sum_congr rfl hpt
          _ = e ^ v := by rw [sum_localDegree_preimage_eq_natDegree hQv1, natDegree_polyIterate]
      have hR_fib := natDegree_mul_card_le_card_preimageFinsetOfFinset_add hR1
        (B₁.preimageFinset z₀)
      rw [hR_deg, show R.preimageFinsetOfFinset (B₁.preimageFinset z₀) =
          (Q.polyIterate v).preimageFinset z₀ by
          rw [hQv_comp, preimageFinset_comp_eq_biUnion hB₁1 hR1, preimageFinsetOfFinset_def]]
        at hR_fib
      have hB₁_le : (B₁.preimageFinset z₀).card ≤ n :=
        hB₁_deg ▸ card_preimageFinset_le_natDegree hB₁1 z₀
      have hΔ_eq : (B₁.preimageFinset z₀).card + Δ_B z₀ = n := Nat.add_sub_of_le hB₁_le
      have hev_lt : e ^ (v - v₀) < g * (Δ_B z₀ + 1) := by
        have h1 : g * (B₁.preimageFinset z₀).card + e ^ (v - v₀) ≤ g * n + (g - 1) := by omega
        have h2 : g * (B₁.preimageFinset z₀).card + g * Δ_B z₀ = g * n := by
          rw [← mul_add, hΔ_eq]
        rw [mul_add, mul_one]; omega
      have hmul_lt : g * n < g * (e ^ v₀ * (Δ_B z₀ + 1)) := calc
        g * n = e ^ v := hgn
        _ = e ^ v₀ * e ^ (v - v₀) := by rw [← pow_add, Nat.add_sub_of_le hv]
        _ < e ^ v₀ * (g * (Δ_B z₀ + 1)) :=
            Nat.mul_lt_mul_of_pos_left hev_lt (pow_pos (by omega) v₀)
        _ = g * (e ^ v₀ * (Δ_B z₀ + 1)) := by ring
      exact lt_of_mul_lt_mul_left hmul_lt (Nat.zero_le g)
    have hΔ_ge2 : 2 ≤ Δ_B z₀ := by
      by_contra! hΔ_lt2
      have h1 : n < 2 * e ^ v₀ := by
        rw [mul_comm]; exact lt_of_lt_of_le hn_lt_Δ (Nat.mul_le_mul_left _ (by omega))
      have h2 : 2 * e ^ v₀ ≤ 2 * d * e ^ v₀ :=
        Nat.mul_le_mul_right (e ^ v₀) (Nat.le_mul_of_pos_right 2 (by omega))
      omega
    have hn_lt_prod : n < (U_A z₀).card * Δ_B z₀ := calc
      n < e ^ v₀ * (Δ_B z₀ + 1) := hn_lt_Δ
      _ ≤ e ^ v₀ * (2 * Δ_B z₀) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * e ^ v₀) * Δ_B z₀ := by ring
      _ < (2 * e ^ v₀ + 1) * Δ_B z₀ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ (U_A z₀).card * Δ_B z₀ := Nat.mul_le_mul_right _ hUA_lb
    omega
  -- Step 2: Deduce P.card ≤ 2
  have hWP_card_le : (W \ P).card ≤ d - 1 := by
    have hFd : F.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
    have hsub : W \ P ⊆ F.criticalPointsFinset := fun y hy ↦ by
      obtain ⟨hyW, hyP⟩ := Finset.mem_sdiff.mp hy
      exact (mem_criticalPointsFinset hFd).mpr
        ((one_lt_localDegree_iff_mem_criticalPoints hF1 y).mp (hram y hyW hyP))
    calc (W \ P).card
        ≤ F.criticalPointsFinset.card := Finset.card_le_card hsub
      _ = ∑ _ ∈ F.criticalPointsFinset, 1 := by simp
      _ ≤ ∑ c ∈ F.criticalPointsFinset, (F.localDegree c - 1) := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          have := (one_lt_localDegree_iff_mem_criticalPoints hF1 c).mpr
            ((mem_criticalPointsFinset hFd).mp hc)
          omega
      _ = d - 1 := sum_localDegree_sub_one_criticalPoints_eq_natDegree_sub_one hF1
  have hW_split : W.card = (W \ P).card + P.card :=
    (Finset.card_sdiff_add_card_eq_card hP_sub_W).symm
  have hP_le2 : P.card ≤ 2 := by
    have hmul_P : (d - 1) * P.card ≤ (d - 1) * 2 := by
      have hd_split : d * P.card = (d - 1) * P.card + P.card := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega]
        ring
      omega
    exact le_of_mul_le_mul_left hmul_P (by omega : 0 < d - 1)
  -- Step 3: Classify P.card = 1 (monomial) and P.card = 2 (Chebyshev)
  rcases (by omega : P.card = 1 ∨ P.card = 2) with hcard1 | hcard2
  · obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hcard1
    have hW_card1 : W.card = 1 := by rw [hcard1, mul_one] at hW_card_eq; omega
    have hW_eq : W = {z₀} := (Finset.eq_of_subset_of_card_le (hz₀_eq ▸ hP_sub_W)
      (by rw [hW_card1, Finset.card_singleton])).symm
    have hpre_eq : F.preimageFinset z₀ = {z₀} := by
      simpa [W, hz₀_eq, preimageFinsetOfFinset_def] using hW_eq
    have hz₀_ev : F.eval z₀ = z₀ :=
      (mem_preimageFinset hF1).mp (by rw [hpre_eq]; exact Finset.mem_singleton_self z₀)
    have hloc_d : F.localDegree z₀ = d := by
      have := sum_localDegree_preimage_eq_natDegree hF1 z₀
      rwa [hpre_eq, Finset.sum_singleton] at this
    have hdvd : (X - C z₀) ^ d ∣ F - C z₀ := by
      rw [← hloc_d, localDegree_def, hz₀_ev]; exact pow_rootMultiplicity_dvd (F - C z₀) z₀
    have hFz_mon : (F - C z₀).Monic := by
      rw [sub_eq_add_neg, ← C_neg]
      exact hF_mon.add_of_left (degree_lt_degree (by rw [natDegree_C]; omega))
    have hXz_mon : ((X - C z₀ : K[X]) ^ d).Monic := (monic_X_sub_C z₀).pow d
    rcases hdvd with ⟨c_pol, hc_eq⟩
    have hc_ne : c_pol ≠ 0 := right_ne_zero_of_mul (hc_eq ▸ hFz_mon.ne_zero)
    have hc_deg0 : c_pol.natDegree = 0 := by
      have hd := congr_arg natDegree hc_eq
      rw [natDegree_sub_C, natDegree_mul hXz_mon.ne_zero hc_ne, natDegree_pow,
        natDegree_X_sub_C, mul_one] at hd; omega
    rw [eq_C_of_natDegree_eq_zero hc_deg0] at hc_eq
    have hlc := congr_arg leadingCoeff hc_eq
    rw [hFz_mon.leadingCoeff, leadingCoeff_mul, hXz_mon.leadingCoeff, one_mul, leadingCoeff_C]
      at hlc
    rw [← hlc] at hc_eq
    have hF_form : F = C 1 * (X - C z₀) ^ d + C z₀ := by
      rw [C_1, one_mul]; rw [C_1, mul_one] at hc_eq; exact sub_eq_iff_eq_add.mp hc_eq
    have hnot : ¬ F.IsLinearlyConjugate (X ^ d) := hdis.2.1
    rw [hF_form] at hnot
    exact hnot (isLinearlyConjugate_C_mul_X_sub_pow hF one_ne_zero)
  · obtain ⟨z₁, z₂, hz12, hP_pair⟩ := Finset.card_eq_two.mp hcard2
    have h2_ne : (2 : K) ≠ 0 := two_ne_zero
    let u : K := (z₁ - z₂) / 2
    let v : K := (z₁ + z₂) / 2
    have hu_ne : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hz12) h2_ne
    let L : K[X] := C u * X + C v
    let L_inv : K[X] := C u⁻¹ * X + C (-(u⁻¹ * v))
    have hL_Linv : L.comp L_inv = X := by
      dsimp [L, L_inv]; simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hu_ne, C_1, one_mul,
        ← C_mul, show u * -(u⁻¹ * v) = -v by
          rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul], map_neg]
      ring
    let G : K[X] := L_inv.comp (F.comp L)
    have hconjG : F.IsLinearConjugacy G u⁻¹ (-(u⁻¹ * v)) :=
      ⟨(inv_ne_zero hu_ne).isUnit, by
        change L_inv.comp F = (L_inv.comp (F.comp L)).comp L_inv
        rw [comp_assoc, comp_assoc, hL_Linv, comp_X]⟩
    have hG_deg : G.natDegree = d := hconjG.natDegree_eq.symm
    have hLinv_z1 : u⁻¹ * z₁ + -(u⁻¹ * v) = 1 := by dsimp [u, v]; field_simp [hu_ne]; ring
    have hLinv_z2 : u⁻¹ * z₂ + -(u⁻¹ * v) = -1 := by dsimp [u, v]; field_simp [hu_ne]; ring
    have hL_1 : u * 1 + v = z₁ := by dsimp [u, v]; ring
    have hL_neg1 : u * (-1) + v = z₂ := by dsimp [u, v]; ring
    have hLinv_L : ∀ x' : K, u⁻¹ * (u * x' + v) + -(u⁻¹ * v) = x' := fun x' ↦ by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul, add_neg_cancel_right]
    have hG_pre_crit : ∀ x' : K, (G.eval x' = 1 ∨ G.eval x' = -1) →
        x' ≠ 1 → x' ≠ -1 → x' ∈ G.criticalPoints := by
      intro x' hGx' hx1 hx_neg1
      let x := u * x' + v
      have hGx_eq : u⁻¹ * F.eval x + -(u⁻¹ * v) = G.eval x' := by
        simpa [x, hLinv_L] using hconjG.eval_eq x
      have hFx_P : F.eval x ∈ P := by
        rw [hP_pair, Finset.mem_insert, Finset.mem_singleton]
        rcases hGx' with h1 | h2
        · left
          refine mul_left_cancel₀ (inv_ne_zero hu_ne) (add_right_cancel (b := -(u⁻¹ * v)) ?_)
          rw [hGx_eq, h1, hLinv_z1]
        · right
          refine mul_left_cancel₀ (inv_ne_zero hu_ne) (add_right_cancel (b := -(u⁻¹ * v)) ?_)
          rw [hGx_eq, h2, hLinv_z2]
      have hxW : x ∈ W := (mem_preimageFinsetOfFinset hF1).mpr hFx_P
      have hx_notP : x ∉ P := by
        rw [hP_pair, Finset.mem_insert, Finset.mem_singleton]
        rintro (hx_z1 | hx_z2)
        · exact hx1 (mul_left_cancel₀ hu_ne
            (add_right_cancel (by dsimp [x] at hx_z1; rw [hx_z1, hL_1])))
        · exact hx_neg1 (mul_left_cancel₀ hu_ne
            (add_right_cancel (by dsimp [x] at hx_z2; rw [hx_z2, hL_neg1])))
      have hx_crit : x ∈ F.criticalPoints :=
        (one_lt_localDegree_iff_mem_criticalPoints hF1 x).mp (hram x hxW hx_notP)
      simpa [x, hLinv_L] using (hconjG.mem_criticalPoints_iff x).mp hx_crit
    rcases eq_T_or_neg_T_of_ramification_neg_one_one (hG_deg ▸ hF) hG_pre_crit
      with hGT | hGnegT
    · rw [hG_deg] at hGT
      have hTC : (Chebyshev.T K d).IsLinearlyConjugate (Chebyshev.C K d) :=
        ⟨2, 0, Chebyshev.isLinearConjugacy_T_C d⟩
      exact hdis.2.2.1 (IsLinearlyConjugate.trans ⟨_, _, hconjG⟩ (hGT ▸ hTC))
    · rw [hG_deg] at hGnegT
      have hnegTC : (-Chebyshev.T K d).IsLinearlyConjugate (-Chebyshev.C K d) :=
        ⟨2, 0, h2_ne.isUnit, by
          have h := (Chebyshev.isLinearConjugacy_T_C (K := K) d).2
          rw [C_0, add_zero] at h ⊢
          rw [neg_comp, ← h, mul_comp, C_comp, X_comp, mul_comp, C_comp, X_comp, mul_neg]⟩
      exact hdis.2.2.2 (IsLinearlyConjugate.trans ⟨_, _, hconjG⟩ (hGnegT ▸ hnegTC))

/-- **Ritt's Multiplicative-Dependence Rigidity**: over an algebraically closed field $K$ of
characteristic zero, if $F, Q \in K[X]$ have degrees $\ge 2$, satisfy $F \circ Q = Q \circ F$, and
have multiplicatively independent degrees ($\forall u, v > 0,\, (\deg F)^u \ne (\deg Q)^v$), then
$F$ is not disintegrated (`F` is linearly conjugate to $X^d$ or $\pm C_d$). -/
theorem not_isDisintegrated_of_comm_of_pow_ne {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {F Q : K[X]} (hF : 2 ≤ F.natDegree) (hQ : 2 ≤ Q.natDegree) (hcomm : F.comp Q = Q.comp F)
    (hpow : ∀ u v : ℕ, 0 < u → 0 < v → F.natDegree ^ u ≠ Q.natDegree ^ v) :
    ¬ IsDisintegrated F := by
  obtain ⟨F_m, α, hconj, hFm_mon⟩ := exists_isLinearConjugacy_monic hF
  have hα0 : α ≠ 0 := hconj.1.ne_zero
  let L : K[X] := C α * X
  let L_inv : K[X] := C α⁻¹ * X
  have hLLinv : L.comp L_inv = X := by
    simp [L, L_inv, mul_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hα0]
  have hLinvL : L_inv.comp L = X := by
    simp [L, L_inv, mul_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hα0]
  have hLF : L.comp F = F_m.comp L := by simpa [L] using hconj.2
  have hFm_eq : F_m = L.comp (F.comp L_inv) := by
    calc F_m = F_m.comp (L.comp L_inv) := by rw [hLLinv, comp_X]
      _ = (F_m.comp L).comp L_inv := (comp_assoc F_m L L_inv).symm
      _ = L.comp (F.comp L_inv) := by rw [← hLF, comp_assoc]
  let Q_m : K[X] := L.comp (Q.comp L_inv)
  have hcomm_m : F_m.comp Q_m = Q_m.comp F_m := calc
    F_m.comp Q_m = L.comp (F.comp ((L_inv.comp L).comp (Q.comp L_inv))) := by
      simp only [hFm_eq, Q_m, comp_assoc]
    _ = L.comp ((Q.comp F).comp L_inv) := by rw [hLinvL, X_comp, ← comp_assoc F Q, hcomm]
    _ = Q_m.comp F_m := by
      simp only [hFm_eq, Q_m, comp_assoc]
      rw [← comp_assoc L_inv L, hLinvL, X_comp]
  have hFm_deg : F_m.natDegree = F.natDegree := hconj.natDegree_eq.symm
  have hQm_deg : Q_m.natDegree = Q.natDegree := by
    dsimp [Q_m, L, L_inv]
    rw [natDegree_comp, natDegree_comp, natDegree_C_mul_X _ hα0,
      natDegree_C_mul_X _ (inv_ne_zero hα0), one_mul, mul_one]
  intro hdis
  exact not_isDisintegrated_of_comm_of_pow_ne_of_monic (hFm_deg ▸ hF) hFm_mon (hQm_deg ▸ hQ)
    hcomm_m (by rwa [hFm_deg, hQm_deg])
    ((IsLinearlyConjugate.isDisintegrated_iff ⟨α, 0, hconj⟩).mp hdis)

/-- If a disintegrated polynomial $F \in K[X]$ over an algebraically closed field $K$ of
characteristic zero commutes with $Q \in K[X]$ of degree $\ge 2$, then there exist $u, v \ge 1$
such that $(\deg F)^u = (\deg Q)^v$. -/
theorem exists_pow_natDegree_eq_of_comm_of_isDisintegrated {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {F Q : K[X]} (hF : IsDisintegrated F) (hQ : 2 ≤ Q.natDegree)
    (hcomm : F.comp Q = Q.comp F) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ F.natDegree ^ u = Q.natDegree ^ v := by
  by_contra! hall
  exact not_isDisintegrated_of_comm_of_pow_ne hF.1 hQ hcomm hall hF

end MainRigidityTheorem

end PaperLib.Polynomial
