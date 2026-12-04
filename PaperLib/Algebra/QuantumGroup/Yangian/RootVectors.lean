/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Filtration
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Unconditional Root-Vector Decomposition Independence on the Yangian

This file proves under standard Lean axioms that for any finite-type Cartan matrix `A` (`hA :
A.IsFiniteCartan`)
and nonzero scalars `d` (`hd : ∀ i, d i ≠ 0`), the iterated root-vector brackets `rootBracketPos`,
`rootBracketNeg`, and `rootBracketH` depend modulo lower filtration degree `yangianFiltration A d r`
only on the sequence of simple-root vertices `L.map Prod.fst` and total degree
`(L.map Prod.snd).sum = r + 1`, independent of how the total degree is partitioned across the
individual generators.

The proof inducts on word length `p = L.length`: using positive-definiteness of the symmetrized
Cartan matrix to pick a vertex `k` with positive pairing `∑_{j ∈ w} A_{k j} ≥ 1`, it evaluates
`[X⁻_{k, 0}, rootBracketPos L]` modulo `Y_r` by the induction hypothesis, establishes nilpotency of
`ad(X⁺_{k, 0})` modulo `Y_r` from the Serre relations (Y6) and same-vertex commutativity, and
descends along the mode-zero $\mathfrak{sl}_2$-triple `(X⁺_{k, 0}, X⁻_{k, 0}, H_{k, 0})`.

## Main declarations

* `Yangian.rootBracketPos_sub_mem_yangianFiltration`,
  `Yangian.rootBracketNeg_sub_mem_yangianFiltration`,
  `Yangian.rootBracketH_sub_mem_yangianFiltration`: unconditional decomposition independence
  modulo `yangianFiltration A d r` for total degree `r + 1`.
* `Yangian.rootBracketPos_sub_mem_pred`, `Yangian.rootBracketNeg_sub_mem_pred`,
  `Yangian.rootBracketH_sub_mem_pred`: positive-degree (`0 < r`, `r - 1`) formulations.
-/

public section

namespace Yangian

section Helpers

variable {ι : Type*} {A : Matrix ι ι ℤ} {d : ι → ℂ}

private abbrev br (x y : Yangian A d) : Yangian A d := x * y - y * x

private theorem jacobi_br (x y z : Yangian A d) :
    br x (br y z) = br (br x y) z + br y (br x z) := by
  dsimp only [br]; noncomm_ring

private theorem shift_congr_of_step {M : Submodule ℂ (Yangian A d)} (f : ℕ → ℕ → Yangian A d)
    {r : ℕ} (hstep : ∀ a b, a + b = r → f (a + 1) b - f a (b + 1) ∈ M)
    {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ + r₂ = r + 1) (hs : s₁ + s₂ = r + 1) :
    f r₁ r₂ - f s₁ s₂ ∈ M := by
  have h0 : ∀ k m, k + m = r + 1 → f k m - f 0 (r + 1) ∈ M := by
    intro k; induction k with
    | zero => intro m hm; have hm' : m = r + 1 := (by omega); subst hm'; simp
    | succ k ih =>
      intro m hm
      have hsplit : f (k + 1) m - f 0 (r + 1) =
          (f (k + 1) m - f k (m + 1)) + (f k (m + 1) - f 0 (r + 1)) := by abel
      rw [hsplit]; exact M.add_mem (hstep k m (by omega)) (ih (m + 1) (by omega))
  have heq : f r₁ r₂ - f s₁ s₂ = (f r₁ r₂ - f 0 (r + 1)) - (f s₁ s₂ - f 0 (r + 1)) := by abel
  rw [heq]; exact M.sub_mem (h0 r₁ r₂ hr) (h0 s₁ s₂ hs)

private theorem hGen_zero_comm_rootBracketPos (k : ι) :
    ∀ {L : List (ι × ℕ)}, L ≠ [] →
      br (hGen A d k 0) (rootBracketPos A d L) =
        ((L.map Prod.fst).map fun j ↦ d k * (A k j : ℂ)).sum • rootBracketPos A d L
  | [], h => (h rfl).elim
  | [(j, s)], _ => by
    rw [rootBracketPos_singleton]
    simpa [br] using hGen_zero_comm_xPos k j s
  | (j, s) :: q :: qs, _ => by
    have ih := hGen_zero_comm_rootBracketPos k (L := q :: qs) (List.cons_ne_nil q qs)
    rw [rootBracketPos_cons_cons]
    change br (hGen A d k 0) (br (xPos A d j s) (rootBracketPos A d (q :: qs))) = _
    rw [jacobi_br, show br (hGen A d k 0) (xPos A d j s) = (d k * (A k j : ℂ)) • xPos A d j s from
      hGen_zero_comm_xPos k j s, ih]
    simp only [br, List.map_cons, List.sum_cons, smul_mul_assoc, mul_smul_comm]
    module

private theorem hGen_comm_xPos_sub_mem {k j : ι} :
    ∀ (a s : ℕ),
      br (hGen A d k a) (xPos A d j s) - (d k * (A k j : ℂ)) • xPos A d j (a + s) ∈
        yangianFiltration A d (a + s - 1)
  | 0, s => by simp [hGen_zero_comm_xPos]
  | a + 1, s => by
    have hstep := shift_congr_of_step
      (fun u v ↦ br (hGen A d k u) (xPos A d j v))
      (fun u v huv ↦ huv ▸ hGen_xPos_comm_shift_mem_yangianFiltration k j u v)
      (by omega : (a + 1) + s = (a + s) + 1) (by omega : 0 + (a + 1 + s) = (a + s) + 1)
    have h0 : br (hGen A d k 0) (xPos A d j (a + 1 + s)) =
        (d k * (A k j : ℂ)) • xPos A d j (a + 1 + s) := hGen_zero_comm_xPos k j (a + 1 + s)
    simpa [h0, show a + 1 + s - 1 = a + s by omega] using hstep

private def canonPos (A : Matrix ι ι ℤ) (d : ι → ℂ) (r : ℕ) : List ι → Yangian A d
  | [] => 0
  | i :: ws => rootBracketPos A d ((i, r + 1) :: ws.map fun j ↦ (j, 0))

private theorem canonPos_fst_sum {r : ℕ} {i : ι} {ws : List ι} :
    (((i, r + 1) :: ws.map fun j ↦ (j, 0)).map Prod.fst) = i :: ws ∧
      (((i, r + 1) :: ws.map fun j ↦ (j, 0)).map Prod.snd).sum = r + 1 := by
  refine ⟨?_, ?_⟩
  · simp only [List.map_cons, List.cons.injEq, true_and]
    induction ws with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  · have hz : ∀ u : List ι, ((u.map fun j ↦ (j, (0 : ℕ))).map Prod.snd).sum = 0 := by
      intro u; induction u with
      | nil => rfl
      | cons _ _ ih => rw [List.map_cons, List.map_cons, List.sum_cons, zero_add, ih]
    rw [List.map_cons, List.sum_cons, hz ws, add_zero]

private def applyPrefixPos (A : Matrix ι ι ℤ) (d : ι → ℂ) :
    List (ι × ℕ) → Yangian A d → Yangian A d
  | [], y => y
  | (i, s) :: P, y => br (xPos A d i s) (applyPrefixPos A d P y)

private theorem applyPrefixPos_zero : ∀ P : List (ι × ℕ), applyPrefixPos A d P 0 = 0
  | [] => rfl
  | (_, _) :: P => by simp [applyPrefixPos, applyPrefixPos_zero P, br]

private theorem applyPrefixPos_add (P : List (ι × ℕ)) (x y : Yangian A d) :
    applyPrefixPos A d P (x + y) = applyPrefixPos A d P x + applyPrefixPos A d P y := by
  induction P with
  | nil => rfl
  | cons _ _ ih => simp only [applyPrefixPos, ih, br]; noncomm_ring

private theorem applyPrefixPos_sub (P : List (ι × ℕ)) (x y : Yangian A d) :
    applyPrefixPos A d P (x - y) = applyPrefixPos A d P x - applyPrefixPos A d P y := by
  induction P with
  | nil => rfl
  | cons _ _ ih => simp only [applyPrefixPos, ih, br]; noncomm_ring

private theorem applyPrefixPos_neg (P : List (ι × ℕ)) (x : Yangian A d) :
    applyPrefixPos A d P (-x) = -applyPrefixPos A d P x := by
  simpa [applyPrefixPos_zero] using applyPrefixPos_sub P 0 x

private theorem applyPrefixPos_smul (P : List (ι × ℕ)) (c : ℂ) (x : Yangian A d) :
    applyPrefixPos A d P (c • x) = c • applyPrefixPos A d P x := by
  induction P with
  | nil => rfl
  | cons _ _ ih =>
    simp only [applyPrefixPos, ih, br, mul_smul_comm, smul_mul_assoc, smul_sub]

private theorem applyPrefixPos_append (P Q : List (ι × ℕ)) (x : Yangian A d) :
    applyPrefixPos A d (P ++ Q) x = applyPrefixPos A d P (applyPrefixPos A d Q x) := by
  induction P with
  | nil => rfl
  | cons _ _ ih => simp [applyPrefixPos, ih]

private theorem applyPrefixPos_rootBracketPos :
    ∀ (P R : List (ι × ℕ)), R ≠ [] →
      applyPrefixPos A d P (rootBracketPos A d R) = rootBracketPos A d (P ++ R)
  | [], _, _ => rfl
  | (i, s) :: P, R, hR => by
    rw [applyPrefixPos, applyPrefixPos_rootBracketPos P R hR]
    have hne : P ++ R ≠ [] := fun h ↦ hR (List.append_eq_nil_iff.mp h).2
    cases hPR : P ++ R with
    | nil => exact (hne hPR).elim
    | cons q qs =>
      simp only [List.cons_append]
      rw [hPR, rootBracketPos_cons_cons]

private theorem applyPrefixPos_mem_yangianFiltration :
    ∀ (P : List (ι × ℕ)) {t : ℕ} {z : Yangian A d},
      z ∈ yangianFiltration A d t →
        applyPrefixPos A d P z ∈ yangianFiltration A d ((P.map Prod.snd).sum + t)
  | [], _, _, hz => by simpa [applyPrefixPos] using hz
  | (_, _) :: P, _, _, hz => by
    simp only [applyPrefixPos, List.map_cons, List.sum_cons, add_assoc]
    exact comm_mem_yangianFiltration (xPos_mem_yangianFiltration le_rfl)
      (applyPrefixPos_mem_yangianFiltration P hz)

private theorem rootBracketPos_congr_canonPos_of_ih {p r : ℕ}
    (ih : ∀ {M₁ M₂ : List (ι × ℕ)}, M₁.length = p →
      M₁.map Prod.fst = M₂.map Prod.fst →
      (M₁.map Prod.snd).sum = r + 1 → (M₂.map Prod.snd).sum = r + 1 →
      rootBracketPos A d M₁ - rootBracketPos A d M₂ ∈ yangianFiltration A d r)
    {M : List (ι × ℕ)} (hlen : M.length = p) (hMp : 1 ≤ p)
    (hsum : (M.map Prod.snd).sum = r + 1) :
    rootBracketPos A d M - canonPos A d r (M.map Prod.fst) ∈ yangianFiltration A d r := by
  cases M with
  | nil => simp at hlen; omega
  | cons head _ =>
    rcases head with ⟨i, a⟩
    dsimp only [List.map_cons, canonPos]
    exact ih hlen canonPos_fst_sum.1.symm hsum canonPos_fst_sum.2

private theorem applyPrefixPos_hGen_comm_sub_mem {p r : ℕ}
    (ih : ∀ {M₁ M₂ : List (ι × ℕ)}, M₁.length = p →
      M₁.map Prod.fst = M₂.map Prod.fst →
      (M₁.map Prod.snd).sum = r + 1 → (M₂.map Prod.snd).sum = r + 1 →
      rootBracketPos A d M₁ - rootBracketPos A d M₂ ∈ yangianFiltration A d r)
    (k : ι) (b : ℕ) :
    ∀ (P R : List (ι × ℕ)), R ≠ [] → (P ++ R).length = p →
      (P.map Prod.snd).sum + b + (R.map Prod.snd).sum = r + 1 →
      applyPrefixPos A d P (br (hGen A d k b) (rootBracketPos A d R)) -
        (((R.map Prod.fst).map fun m ↦ d k * (A k m : ℂ)).sum) •
          canonPos A d r (P.map Prod.fst ++ R.map Prod.fst) ∈
        yangianFiltration A d r
  | _, [], hR, _, _ => (hR rfl).elim
  | P, [(j, s)], _, hlen, hsum => by
    have hp1 : 1 ≤ p := by rw [← hlen]; simp only [List.length_append, List.length_singleton]; omega
    cases b with
    | zero =>
      have h0 : br (hGen A d k 0) (rootBracketPos A d [(j, s)]) =
          (d k * (A k j : ℂ)) • rootBracketPos A d [(j, s)] := by
        rw [rootBracketPos_singleton]; exact hGen_zero_comm_xPos k j s
      rw [h0, applyPrefixPos_smul, applyPrefixPos_rootBracketPos P [(j, s)] (by simp),
        ← List.map_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← smul_sub]
      exact Submodule.smul_mem _ _ (rootBracketPos_congr_canonPos_of_ih ih hlen hp1
        (by simp only [List.map_append, List.sum_append] at hsum ⊢; omega))
    | succ b' =>
      have herr := applyPrefixPos_mem_yangianFiltration P
        (hGen_comm_xPos_sub_mem (A := A) (d := d) (k := k) (j := j) (b' + 1) s)
      have herr' : applyPrefixPos A d P
          (br (hGen A d k (b' + 1)) (xPos A d j s) -
            (d k * (A k j : ℂ)) • xPos A d j (b' + 1 + s)) ∈ yangianFiltration A d r :=
        yangianFiltration_mono (by simp only [List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero] at hsum; omega) herr
      rw [applyPrefixPos_sub, applyPrefixPos_smul] at herr'
      have hpr : applyPrefixPos A d P (xPos A d j (b' + 1 + s)) =
          rootBracketPos A d (P ++ [(j, b' + 1 + s)]) := by
        rw [← rootBracketPos_singleton (A := A) (d := d) j (b' + 1 + s)]
        exact applyPrefixPos_rootBracketPos P [(j, b' + 1 + s)] (by simp)
      rw [hpr] at herr'
      have hcan := Submodule.smul_mem (yangianFiltration A d r) (d k * (A k j : ℂ))
        (rootBracketPos_congr_canonPos_of_ih ih
          (M := P ++ [(j, b' + 1 + s)]) (by simpa using hlen) hp1
          (by simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero] at hsum ⊢; omega))
      have hfsteq : (P ++ [(j, b' + 1 + s)]).map Prod.fst = P.map Prod.fst ++ [j] := by simp
      rw [hfsteq] at hcan
      have htot := Submodule.add_mem _ herr' hcan
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        rootBracketPos_singleton, smul_sub, sub_add_sub_cancel] using htot
  | P, (j, s) :: u :: us, _, hlen, hsum => by
    have hp1 : 1 ≤ p := by rw [← hlen]; simp only [List.length_append, List.length_cons]; omega
    cases b with
    | zero =>
      rw [hGen_zero_comm_rootBracketPos k (List.cons_ne_nil (j, s) (u :: us)),
        applyPrefixPos_smul, applyPrefixPos_rootBracketPos P _ (List.cons_ne_nil _ _),
        ← List.map_append, ← smul_sub]
      exact Submodule.smul_mem _ _ (rootBracketPos_congr_canonPos_of_ih ih hlen hp1
        (by simpa using hsum))
    | succ b' =>
      set R' := u :: us
      have hjac : applyPrefixPos A d P
          (br (hGen A d k (b' + 1)) (rootBracketPos A d ((j, s) :: R'))) =
          applyPrefixPos A d P (br (br (hGen A d k (b' + 1)) (xPos A d j s))
            (rootBracketPos A d R')) +
          applyPrefixPos A d (P ++ [(j, s)])
            (br (hGen A d k (b' + 1)) (rootBracketPos A d R')) := by
        rw [applyPrefixPos_append, applyPrefixPos, applyPrefixPos, ← applyPrefixPos_add]
        congr 1
        rw [rootBracketPos_cons_cons]
        exact jacobi_br _ _ _
      have h1_err : applyPrefixPos A d P
          (br (br (hGen A d k (b' + 1)) (xPos A d j s) -
              (d k * (A k j : ℂ)) • xPos A d j (b' + 1 + s))
            (rootBracketPos A d R')) ∈ yangianFiltration A d r := by
        have hc := comm_mem_yangianFiltration
          (hGen_comm_xPos_sub_mem (A := A) (d := d) (k := k) (j := j) (b' + 1) s)
          (rootBracketPos_mem_yangianFiltration R')
        refine yangianFiltration_mono ?_ (applyPrefixPos_mem_yangianFiltration P hc)
        simp only [R', List.map_cons, List.sum_cons] at hsum ⊢; omega
      have h1_lin : applyPrefixPos A d P
          (br (br (hGen A d k (b' + 1)) (xPos A d j s)) (rootBracketPos A d R')) -
          (d k * (A k j : ℂ)) • rootBracketPos A d (P ++ (j, b' + 1 + s) :: R') ∈
          yangianFiltration A d r := by
        have hbr_eq : br (br (hGen A d k (b' + 1)) (xPos A d j s) -
            (d k * (A k j : ℂ)) • xPos A d j (b' + 1 + s)) (rootBracketPos A d R') =
            br (br (hGen A d k (b' + 1)) (xPos A d j s)) (rootBracketPos A d R') -
            (d k * (A k j : ℂ)) • rootBracketPos A d ((j, b' + 1 + s) :: R') := by
          dsimp only [R']
          rw [rootBracketPos_cons_cons]
          simp only [br, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
          abel
        rw [hbr_eq, applyPrefixPos_sub, applyPrefixPos_smul,
          applyPrefixPos_rootBracketPos P _ (List.cons_ne_nil _ _)] at h1_err
        exact h1_err
      have h1_can := Submodule.smul_mem (yangianFiltration A d r) (d k * (A k j : ℂ))
        (rootBracketPos_congr_canonPos_of_ih ih
          (M := P ++ (j, b' + 1 + s) :: R') (by simpa [R'] using hlen) hp1
          (by simp only [R', List.map_append, List.sum_append, List.map_cons,
            List.sum_cons] at hsum ⊢; omega))
      have hfsteq1 : (P ++ (j, b' + 1 + s) :: R').map Prod.fst =
          P.map Prod.fst ++ j :: R'.map Prod.fst := by simp
      rw [hfsteq1] at h1_can
      have h1_tot := Submodule.add_mem _ h1_lin h1_can
      rw [smul_sub, sub_add_sub_cancel] at h1_tot
      have h2_tot := applyPrefixPos_hGen_comm_sub_mem ih k (b' + 1) (P ++ [(j, s)]) R'
        (List.cons_ne_nil u us) (by simpa [R'] using hlen)
        (by simp only [R', List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero] at hsum ⊢; omega)
      have hfsteq2 : (P ++ [(j, s)]).map Prod.fst ++ R'.map Prod.fst =
          P.map Prod.fst ++ j :: R'.map Prod.fst := by simp
      rw [hfsteq2] at h2_tot
      have hcomb := Submodule.add_mem _ h1_tot h2_tot
      have hexpr : applyPrefixPos A d P
          (br (hGen A d k (b' + 1)) (rootBracketPos A d ((j, s) :: R'))) -
          ((((j, s) :: R').map Prod.fst).map fun m ↦ d k * (A k m : ℂ)).sum •
            canonPos A d r (P.map Prod.fst ++ ((j, s) :: R').map Prod.fst) =
          (applyPrefixPos A d P
              (br (br (hGen A d k (b' + 1)) (xPos A d j s)) (rootBracketPos A d R')) -
            (d k * (A k j : ℂ)) • canonPos A d r (P.map Prod.fst ++ j :: R'.map Prod.fst)) +
          (applyPrefixPos A d (P ++ [(j, s)])
              (br (hGen A d k (b' + 1)) (rootBracketPos A d R')) -
            ((R'.map Prod.fst).map fun m ↦ d k * (A k m : ℂ)).sum •
              canonPos A d r (P.map Prod.fst ++ j :: R'.map Prod.fst)) := by
        rw [hjac]; simp only [List.map_cons, List.sum_cons, add_smul]; abel
      rwa [hexpr]

private theorem iterate_ad_xPos_zero_mem_filtration (k : ι) {N : ℕ} :
    ∀ {t : ℕ} {z : Yangian A d}, z ∈ yangianFiltration A d t →
      (fun y ↦ br (xPos A d k 0) y)^[N] z ∈ yangianFiltration A d t := by
  induction N with
  | zero => intro _ _ hz; exact hz
  | succ N ih =>
    intro t z hz
    rw [Function.iterate_succ_apply']
    have hc := comm_mem_yangianFiltration (xPos_mem_yangianFiltration (i := k) (r := 0) le_rfl)
      (ih hz)
    simpa [br] using hc

private theorem iterate_ad_xPos_zero_serre_eq_zero {k j : ι} (hkj : k ≠ j) (s : ℕ) :
    (fun y ↦ br (xPos A d k 0) y)^[(1 - A k j).toNat] (xPos A d j s) = 0 := by
  let m := (1 - A k j).toNat
  have hserre := serre_xPos (A := A) (d := d) hkj (fun _ ↦ 0) s
  have hconst : ∀ n : ℕ, nestedComm (List.replicate n (xPos A d k 0)) (xPos A d j s) =
      (fun y ↦ br (xPos A d k 0) y)^[n] (xPos A d j s) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, nestedComm_cons, Function.iterate_succ_apply', ih]
  have hterm : ∀ π : Equiv.Perm (Fin m),
      nestedComm (List.ofFn fun u : Fin m ↦ xPos A d k ((fun _ : Fin m ↦ 0) (π u))) (xPos A d j s) =
        (fun y ↦ br (xPos A d k 0) y)^[m] (xPos A d j s) := fun π ↦ by
    have hrep : (List.ofFn fun u : Fin m ↦ xPos A d k ((fun _ : Fin m ↦ 0) (π u))) =
        List.replicate m (xPos A d k 0) :=
      List.ext_get (by simp) fun _ _ _ ↦ by simp
    rw [hrep, hconst m]
  have hsum_eq : (∑ π : Equiv.Perm (Fin m),
      nestedComm (List.ofFn fun u : Fin m ↦ xPos A d k ((fun _ : Fin m ↦ 0) (π u)))
        (xPos A d j s)) =
      ∑ _ : Equiv.Perm (Fin m), (fun y ↦ br (xPos A d k 0) y)^[m] (xPos A d j s) :=
    Finset.sum_congr rfl fun π _ ↦ hterm π
  change (∑ π : Equiv.Perm (Fin m),
    nestedComm (List.ofFn fun u : Fin m ↦ xPos A d k ((fun _ : Fin m ↦ 0) (π u)))
      (xPos A d j s)) = 0 at hserre
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ] at hserre
  have hfac_ne : ((Nat.factorial m : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hinv := congr_arg (((Nat.factorial m : ℂ)⁻¹) • ·) hserre
  simpa [m, smul_smul, inv_mul_cancel₀ hfac_ne] using hinv

private theorem iterate_br_leibniz (x : Yangian A d) :
    ∀ (N : ℕ) (u v : Yangian A d),
      (fun y ↦ br x y)^[N] (br u v) =
        ∑ a ∈ Finset.range (N + 1),
          (Nat.choose N a : ℂ) •
            br ((fun y ↦ br x y)^[a] u) ((fun y ↦ br x y)^[N - a] v)
  | 0, u, v => by simp
  | N + 1, u, v => by
    let D : Yangian A d → Yangian A d := fun y ↦ br x y
    have hD_add : ∀ y₁ y₂, D (y₁ + y₂) = D y₁ + D y₂ := fun y₁ y₂ ↦ by
      simp only [D, br]; noncomm_ring
    have hD_smul : ∀ (c : ℂ) y, D (c • y) = c • D y := fun c y ↦ by
      simp only [D, br, mul_smul_comm, smul_mul_assoc, smul_sub]
    have hD_sum : ∀ (s : Finset ℕ) (f : ℕ → Yangian A d),
        D (∑ a ∈ s, f a) = ∑ a ∈ s, D (f a) := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp [D, br]
      | insert a s ha ih => rw [Finset.sum_insert ha, hD_add, ih, Finset.sum_insert ha]
    rw [Function.iterate_succ_apply', iterate_br_leibniz x N u v]
    change D _ = ∑ k ∈ Finset.range (N + 1 + 1),
      (Nat.choose (N + 1) k : ℂ) • br (D^[k] u) (D^[N + 1 - k] v)
    rw [hD_sum]
    have hterm : ∀ a ∈ Finset.range (N + 1),
        D ((Nat.choose N a : ℂ) • br (D^[a] u) (D^[N - a] v)) =
          (Nat.choose N a : ℂ) • br (D^[a + 1] u) (D^[N - a] v) +
          (Nat.choose N a : ℂ) • br (D^[a] u) (D^[N + 1 - a] v) := fun a ha ↦ by
      rw [Finset.mem_range] at ha
      rw [hD_smul, show D (br (D^[a] u) (D^[N - a] v)) =
        br (D (D^[a] u)) (D^[N - a] v) + br (D^[a] u) (D (D^[N - a] v)) from jacobi_br _ _ _,
        ← Function.iterate_succ_apply' D a u, ← Function.iterate_succ_apply' D (N - a) v,
        show (N - a).succ = N + 1 - a by omega, smul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun a ↦ (Nat.choose N a : ℂ) • br (D^[a + 1] u) (D^[N - a] v)) N,
      Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self]
    rw [Finset.sum_range_succ' (fun a ↦ (Nat.choose N a : ℂ) • br (D^[a] u) (D^[N + 1 - a] v)) N,
      Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero]
    rw [Finset.sum_range_succ'
      (fun k ↦ (Nat.choose (N + 1) k : ℂ) • br (D^[k] u) (D^[N + 1 - k] v)) (N + 1),
      Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero]
    rw [Finset.sum_range_succ
      (fun k ↦ (Nat.choose (N + 1) (k + 1) : ℂ) • br (D^[k + 1] u) (D^[N + 1 - (k + 1)] v)) N,
      Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self]
    have hmid : (∑ a ∈ Finset.range N, (Nat.choose N a : ℂ) • br (D^[a + 1] u) (D^[N - a] v)) +
        (∑ a ∈ Finset.range N,
          (Nat.choose N (a + 1) : ℂ) • br (D^[a + 1] u) (D^[N + 1 - (a + 1)] v)) =
        ∑ k ∈ Finset.range N,
          (Nat.choose (N + 1) (k + 1) : ℂ) • br (D^[k + 1] u) (D^[N + 1 - (k + 1)] v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.add_sub_add_right]
      rw [← add_smul, Nat.choose_succ_succ N k, Nat.cast_add]
    rw [← hmid]
    abel

private theorem exists_iterate_ad_xPos_zero_nilpotent (k : ι) :
    ∀ L : List (ι × ℕ), L ≠ [] →
      (((L.map Prod.snd).sum = 0 →
          ∃ N : ℕ, (fun y ↦ br (xPos A d k 0) y)^[N] (rootBracketPos A d L) = 0) ∧
       (∀ r : ℕ, (L.map Prod.snd).sum = r + 1 →
          ∃ N : ℕ, (fun y ↦ br (xPos A d k 0) y)^[N] (rootBracketPos A d L) ∈
            yangianFiltration A d r))
  | [], h => (h rfl).elim
  | [(j, s)], _ => by
    classical
    by_cases hkj : k = j
    · subst hkj
      refine ⟨fun hs ↦ ⟨1, ?_⟩, fun r hs ↦ ⟨1, ?_⟩⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
        subst hs; rw [rootBracketPos_singleton]; simp [br]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
        subst hs; rw [rootBracketPos_singleton]
        simpa [br] using xPos_self_comm_mem_yangianFiltration (A := A) (d := d)
          (i := k) (by omega : 0 + (r + 1) = r + 1)
    · refine ⟨fun _ ↦ ⟨(1 - A k j).toNat, ?_⟩, fun r _ ↦ ⟨(1 - A k j).toNat, ?_⟩⟩
      · rw [rootBracketPos_singleton]; exact iterate_ad_xPos_zero_serre_eq_zero hkj s
      · rw [rootBracketPos_singleton, iterate_ad_xPos_zero_serre_eq_zero hkj s]
        exact Submodule.zero_mem _
  | (j, s) :: u :: us, _ => by
    let D : Yangian A d → Yangian A d := fun y ↦ br (xPos A d k 0) y
    have hD_zero : ∀ {m : ℕ} {z : Yangian A d}, D^[m] z = 0 → ∀ n ≥ m, D^[n] z = 0 := by
      intro m z hz n hnm
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [add_comm m c, Function.iterate_add_apply, hz]
      clear hz hnm; induction c with
      | zero => rfl
      | succ c ih => rw [Function.iterate_succ_apply', ih]; simp [D, br]
    have hD_mem : ∀ {m t : ℕ} {z : Yangian A d},
        D^[m] z ∈ yangianFiltration A d t → ∀ n ≥ m, D^[n] z ∈ yangianFiltration A d t := by
      intro m t z hz n hnm
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [add_comm m c, Function.iterate_add_apply]
      exact iterate_ad_xPos_zero_mem_filtration k hz
    have ih_head := exists_iterate_ad_xPos_zero_nilpotent k [(j, s)] (by simp)
    have ih_tail := exists_iterate_ad_xPos_zero_nilpotent k (u :: us) (List.cons_ne_nil u us)
    set x := rootBracketPos A d [(j, s)]
    set y := rootBracketPos A d (u :: us)
    have hxy : rootBracketPos A d ((j, s) :: u :: us) = br x y := by
      simp [x, y, rootBracketPos_cons_cons, rootBracketPos_singleton, br]
    set S_y := ((u :: us).map Prod.snd).sum
    constructor
    · intro hsum0
      rw [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hsum0
      obtain ⟨N₁, hN₁⟩ := ih_head.1 (by simpa using hsum0.1)
      obtain ⟨N₂, hN₂⟩ := ih_tail.1 hsum0.2
      refine ⟨N₁ + N₂, ?_⟩
      rw [hxy]
      change D^[N₁ + N₂] (br x y) = 0
      rw [iterate_br_leibniz]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha1 : N₁ ≤ a
      · rw [hD_zero hN₁ a ha1]; simp [br]
      · rw [hD_zero hN₂ (N₁ + N₂ - a) (by omega)]; simp [br]
    · intro r hsum
      rw [List.map_cons, List.sum_cons] at hsum
      have hsum' : s + S_y = r + 1 := hsum
      have hx_all : ∀ a, D^[a] x ∈ yangianFiltration A d s := fun a ↦
        iterate_ad_xPos_zero_mem_filtration k
          (by simpa [x, rootBracketPos_singleton] using xPos_mem_yangianFiltration le_rfl)
      have hy_all : ∀ b, D^[b] y ∈ yangianFiltration A d S_y := fun b ↦
        iterate_ad_xPos_zero_mem_filtration k (rootBracketPos_mem_yangianFiltration (u :: us))
      obtain ⟨N₁, hN₁⟩ : ∃ N₁, (s = 0 ∧ D^[N₁] x = 0) ∨
          (∃ s', s = s' + 1 ∧ D^[N₁] x ∈ yangianFiltration A d s') := by
        cases s with
        | zero => obtain ⟨N₁, h1⟩ := ih_head.1 rfl; exact ⟨N₁, Or.inl ⟨rfl, h1⟩⟩
        | succ s' => obtain ⟨N₁, h1⟩ := ih_head.2 s' rfl; exact ⟨N₁, Or.inr ⟨s', rfl, h1⟩⟩
      obtain ⟨N₂, hN₂⟩ : ∃ N₂, (S_y = 0 ∧ D^[N₂] y = 0) ∨
          (∃ t', S_y = t' + 1 ∧ D^[N₂] y ∈ yangianFiltration A d t') := by
        cases hSy : S_y with
        | zero => obtain ⟨N₂, h2⟩ := ih_tail.1 hSy; exact ⟨N₂, Or.inl ⟨rfl, h2⟩⟩
        | succ t' => obtain ⟨N₂, h2⟩ := ih_tail.2 t' hSy; exact ⟨N₂, Or.inr ⟨t', rfl, h2⟩⟩
      refine ⟨N₁ + N₂, ?_⟩
      rw [hxy]
      change D^[N₁ + N₂] (br x y) ∈ yangianFiltration A d r
      rw [iterate_br_leibniz]
      refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
      by_cases ha1 : N₁ ≤ a
      · rcases hN₁ with ⟨_, hx0⟩ | ⟨s', hs_eq, hxs⟩
        · rw [hD_zero hx0 a ha1]; simp [br]
        · exact yangianFiltration_mono (by omega : s' + S_y ≤ r)
            (comm_mem_yangianFiltration (hD_mem hxs a ha1) (hy_all _))
      · have hb2 : N₂ ≤ N₁ + N₂ - a := by omega
        rcases hN₂ with ⟨_, hy0⟩ | ⟨t', hSy_eq, hyt⟩
        · rw [hD_zero hy0 _ hb2]; simp [br]
        · exact yangianFiltration_mono (by omega : s + t' ≤ r)
            (comm_mem_yangianFiltration (hx_all _) (hD_mem hyt _ hb2))
termination_by L => L.length

private theorem sl2_ad_hGen_iterate (k : ι) (hAkk : A k k = 2) {z : Yangian A d} {μ : ℂ}
    (hz : br (hGen A d k 0) z = (d k * μ) • z) :
    ∀ c : ℕ, br (hGen A d k 0) ((fun y ↦ br (xPos A d k 0) y)^[c] z) =
      (d k * (μ + 2 * (c : ℂ))) • (fun y ↦ br (xPos A d k 0) y)^[c] z
  | 0 => by simpa using hz
  | c + 1 => by
    let E : Yangian A d → Yangian A d := fun y ↦ br (xPos A d k 0) y
    rw [Function.iterate_succ_apply']
    change br (hGen A d k 0) (br (xPos A d k 0) (E^[c] z)) = _
    rw [jacobi_br, show br (hGen A d k 0) (xPos A d k 0) = (d k * 2) • xPos A d k 0 by
      simpa [hAkk] using hGen_zero_comm_xPos (A := A) (d := d) k k 0,
      sl2_ad_hGen_iterate k hAkk hz c]
    simp only [E, br, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← add_smul, Nat.cast_add,
      Nat.cast_one]
    congr 1; ring

private theorem sl2_ad_xNeg_iterate_xPos (k : ι) (hAkk : A k k = 2) {z : Yangian A d} {μ : ℂ}
    (hz : br (hGen A d k 0) z = (d k * μ) • z) :
    ∀ c : ℕ,
      br (xNeg A d k 0) ((fun y ↦ br (xPos A d k 0) y)^[c + 1] z) -
        (fun y ↦ br (xPos A d k 0) y)^[c + 1] (br (xNeg A d k 0) z) =
        -(d k * ((c + 1 : ℂ) * (μ + (c : ℂ)))) • (fun y ↦ br (xPos A d k 0) y)^[c] z
  | 0 => by
    simp only [Function.iterate_zero, Function.iterate_one, id_eq, Nat.cast_zero, zero_add,
      add_zero, one_mul]
    calc br (xNeg A d k 0) (br (xPos A d k 0) z) - br (xPos A d k 0) (br (xNeg A d k 0) z)
        = br (br (xNeg A d k 0) (xPos A d k 0)) z := by simp only [br]; noncomm_ring
      _ = -br (hGen A d k 0) z := by
          have h := xPos_comm_xNeg_same (A := A) (d := d) k 0 0
          have h' : br (xNeg A d k 0) (xPos A d k 0) = -hGen A d k 0 := by
            simp only [br] at h ⊢; rw [← h]; abel
          rw [h']; simp only [br]; noncomm_ring
      _ = -(d k * μ) • z := by rw [hz, neg_smul]
  | c + 1 => by
    let E : Yangian A d → Yangian A d := fun y ↦ br (xPos A d k 0) y
    have ih := sl2_ad_xNeg_iterate_xPos k hAkk hz c
    have hH := sl2_ad_hGen_iterate k hAkk hz (c + 1)
    have hFE : ∀ y : Yangian A d,
        br (xNeg A d k 0) (E y) = E (br (xNeg A d k 0) y) - br (hGen A d k 0) y := fun y ↦ by
      have h' : br (xNeg A d k 0) (xPos A d k 0) = -hGen A d k 0 := by
        have h := xPos_comm_xNeg_same (A := A) (d := d) k 0 0
        simp only [br] at h ⊢; rw [← h]; abel
      calc br (xNeg A d k 0) (br (xPos A d k 0) y)
          = br (br (xNeg A d k 0) (xPos A d k 0)) y + br (xPos A d k 0) (br (xNeg A d k 0) y) :=
            jacobi_br _ _ _
        _ = E (br (xNeg A d k 0) y) - br (hGen A d k 0) y := by
            rw [h']; simp only [E, br]; noncomm_ring
    rw [Function.iterate_succ_apply' E (c + 1) z, Function.iterate_succ_apply' E (c + 1),
      hFE (E^[c + 1] z)]
    have hE_sub : E (br (xNeg A d k 0) (E^[c + 1] z)) - E (E^[c + 1] (br (xNeg A d k 0) z)) =
        E (br (xNeg A d k 0) (E^[c + 1] z) - E^[c + 1] (br (xNeg A d k 0) z)) := by
      simp only [E, br]; noncomm_ring
    have hE_smul : ∀ (α : ℂ) y, E (α • y) = α • E y := fun α y ↦ by
      simp only [E, br, mul_smul_comm, smul_mul_assoc, smul_sub]
    calc E (br (xNeg A d k 0) (E^[c + 1] z)) - br (hGen A d k 0) (E^[c + 1] z) -
          E (E^[c + 1] (br (xNeg A d k 0) z))
        = (E (br (xNeg A d k 0) (E^[c + 1] z)) - E (E^[c + 1] (br (xNeg A d k 0) z))) -
            br (hGen A d k 0) (E^[c + 1] z) := by abel
      _ = -(d k * ((c + 1 : ℂ) * (μ + (c : ℂ)))) • E^[c + 1] z -
            (d k * (μ + 2 * ((c + 1 : ℕ) : ℂ))) • E^[c + 1] z := by
            rw [hE_sub, ih, hE_smul, ← Function.iterate_succ_apply' E c z, hH]
      _ = -(d k * (((c + 1 : ℕ) + 1 : ℂ) * (μ + ((c + 1 : ℕ) : ℂ)))) • E^[c + 1] z := by
            rw [← sub_smul]; congr 1; push_cast; ring

end Helpers

section DecidableHelpers

variable {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℂ}

private def fTargetPos (A : Matrix ι ι ℤ) (d : ι → ℂ) (k : ι) (r : ℕ) :
    List ι → List ι → Yangian A d
  | _, [] => 0
  | wP, [j] =>
      if k = j then
        match wP.getLast? with
        | none => 0
        | some i => (d k * (A k i : ℂ)) • canonPos A d r wP
      else 0
  | wP, j :: u :: us =>
      (if k = j then
        -(((u :: us).map fun m ↦ d k * (A k m : ℂ)).sum) • canonPos A d r (wP ++ u :: us)
      else 0) + fTargetPos A d k r (wP ++ [j]) (u :: us)

private theorem applyPrefixPos_xNeg_zero_sub_mem {p r : ℕ}
    (ih : ∀ {M₁ M₂ : List (ι × ℕ)}, M₁.length = p →
      M₁.map Prod.fst = M₂.map Prod.fst →
      (M₁.map Prod.snd).sum = r + 1 → (M₂.map Prod.snd).sum = r + 1 →
      rootBracketPos A d M₁ - rootBracketPos A d M₂ ∈ yangianFiltration A d r)
    (hp : 1 ≤ p) (k : ι) :
    ∀ (P R : List (ι × ℕ)), R ≠ [] → (P ++ R).length = p + 1 →
      (P.map Prod.snd).sum + (R.map Prod.snd).sum = r + 1 →
      applyPrefixPos A d P (br (xNeg A d k 0) (rootBracketPos A d R)) -
        fTargetPos A d k r (P.map Prod.fst) (R.map Prod.fst) ∈ yangianFiltration A d r
  | _, [], hR, _, _ => (hR rfl).elim
  | P, [(j, b)], _, hlen, hsum => by
    have hPne : P ≠ [] := by
      intro h0; subst h0; simp at hlen; omega
    set P' := P.dropLast
    set q := P.getLast hPne
    have hsplit : P = P' ++ [q] := (List.dropLast_append_getLast hPne).symm
    rw [hsplit] at hlen hsum ⊢
    rcases q with ⟨i, a⟩
    have hlast : ((P' ++ [(i, a)]).map Prod.fst).getLast? = some i := by simp
    simp only [List.map_cons, List.map_nil, fTargetPos, hlast]
    by_cases hkj : k = j
    · subst hkj
      have hcomm : br (xNeg A d k 0) (rootBracketPos A d [(k, b)]) = -hGen A d k b := by
        rw [rootBracketPos_singleton, br, ← neg_sub, xPos_comm_xNeg_same, add_zero]
      have hpref : applyPrefixPos A d (P' ++ [(i, a)]) (-hGen A d k b) =
          applyPrefixPos A d P' (br (hGen A d k b) (xPos A d i a)) := by
        rw [applyPrefixPos_append, applyPrefixPos, applyPrefixPos]
        congr 1; simp only [br]; noncomm_ring
      simp only [↓reduceIte, hcomm, hpref]
      have hstep := applyPrefixPos_hGen_comm_sub_mem ih k b P' [(i, a)] (by simp)
        (by simp at hlen ⊢; omega)
        (by simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero] at hsum ⊢; omega)
      simpa [List.map_append] using hstep
    · have hcomm : br (xNeg A d k 0) (rootBracketPos A d [(j, b)]) = 0 := by
        have h := xPos_comm_xNeg_ne (A := A) (d := d) (Ne.symm hkj) b 0
        simp only [rootBracketPos_singleton, br]
        calc xNeg A d k 0 * xPos A d j b - xPos A d j b * xNeg A d k 0
            = -(xPos A d j b * xNeg A d k 0 - xNeg A d k 0 * xPos A d j b) := by abel
          _ = 0 := by rw [h, neg_zero]
      simp only [hkj, ↓reduceIte, hcomm, applyPrefixPos_zero, sub_zero]
      exact Submodule.zero_mem _
  | P, (j, b) :: u :: us, _, hlen, hsum => by
    set R' := u :: us
    have hjac : applyPrefixPos A d P
        (br (xNeg A d k 0) (rootBracketPos A d ((j, b) :: R'))) =
        applyPrefixPos A d P (br (br (xNeg A d k 0) (xPos A d j b)) (rootBracketPos A d R')) +
        applyPrefixPos A d (P ++ [(j, b)]) (br (xNeg A d k 0) (rootBracketPos A d R')) := by
      rw [applyPrefixPos_append, applyPrefixPos, applyPrefixPos, ← applyPrefixPos_add]
      congr 1
      rw [rootBracketPos_cons_cons]
      exact jacobi_br _ _ _
    have h2 := applyPrefixPos_xNeg_zero_sub_mem ih hp k (P ++ [(j, b)]) R'
      (List.cons_ne_nil u us) (by simpa [R'] using hlen)
      (by simp only [R', List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] at hsum ⊢; omega)
    rw [List.map_append, List.map_cons, List.map_nil] at h2
    have h1 : applyPrefixPos A d P
        (br (br (xNeg A d k 0) (xPos A d j b)) (rootBracketPos A d R')) -
        (if k = j then
          -(((R'.map Prod.fst).map fun m ↦ d k * (A k m : ℂ)).sum) •
            canonPos A d r (P.map Prod.fst ++ R'.map Prod.fst)
        else 0) ∈ yangianFiltration A d r := by
      by_cases hkj : k = j
      · subst hkj
        have hcomm : br (xNeg A d k 0) (xPos A d k b) = -hGen A d k b := by
          simp only [br]
          calc xNeg A d k 0 * xPos A d k b - xPos A d k b * xNeg A d k 0
              = -(xPos A d k b * xNeg A d k 0 - xNeg A d k 0 * xPos A d k b) := by abel
            _ = -hGen A d k b := by rw [xPos_comm_xNeg_same, add_zero]
        have hneg_br : br (-hGen A d k b) (rootBracketPos A d R') =
            -br (hGen A d k b) (rootBracketPos A d R') := by simp only [br]; noncomm_ring
        simp only [↓reduceIte, hcomm, hneg_br, applyPrefixPos_neg]
        have hstep := Submodule.neg_mem _ (applyPrefixPos_hGen_comm_sub_mem ih k b P R'
          (List.cons_ne_nil u us) (by simp [R'] at hlen ⊢; omega)
          (by simp only [R', List.map_cons, List.sum_cons] at hsum ⊢; omega))
        simpa only [neg_sub, sub_neg_eq_add, neg_smul] using
          (show -applyPrefixPos A d P (br (hGen A d k b) (rootBracketPos A d R')) -
            -(((R'.map Prod.fst).map fun m ↦ d k * (A k m : ℂ)).sum •
              canonPos A d r (P.map Prod.fst ++ R'.map Prod.fst)) ∈ yangianFiltration A d r by
            convert hstep using 1; abel)
      · have hcomm : br (xNeg A d k 0) (xPos A d j b) = 0 := by
          have h := xPos_comm_xNeg_ne (A := A) (d := d) (Ne.symm hkj) b 0
          simp only [br]
          calc xNeg A d k 0 * xPos A d j b - xPos A d j b * xNeg A d k 0
              = -(xPos A d j b * xNeg A d k 0 - xNeg A d k 0 * xPos A d j b) := by abel
            _ = 0 := by rw [h, neg_zero]
        simp only [hkj, ↓reduceIte, hcomm,
          show br (0 : Yangian A d) (rootBracketPos A d R') = 0 by simp [br],
          applyPrefixPos_zero, sub_zero]
        exact Submodule.zero_mem _
    have hcomb := Submodule.add_mem _ h1 h2
    have hexpr : applyPrefixPos A d P
        (br (xNeg A d k 0) (rootBracketPos A d ((j, b) :: R'))) -
        fTargetPos A d k r (P.map Prod.fst) (((j, b) :: R').map Prod.fst) =
        (applyPrefixPos A d P (br (br (xNeg A d k 0) (xPos A d j b)) (rootBracketPos A d R')) -
          (if k = j then
            -(((R'.map Prod.fst).map fun m ↦ d k * (A k m : ℂ)).sum) •
              canonPos A d r (P.map Prod.fst ++ R'.map Prod.fst)
          else 0)) +
        (applyPrefixPos A d (P ++ [(j, b)]) (br (xNeg A d k 0) (rootBracketPos A d R')) -
          fTargetPos A d k r (P.map Prod.fst ++ [j]) (R'.map Prod.fst)) := by
      rw [hjac]; simp only [R', List.map_cons, fTargetPos]; abel
    rwa [hexpr]

end DecidableHelpers

section GeneralDecompositionIndependence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℂ}

private theorem list_sum_cartan_eq_finset_sum (k : ι) :
    ∀ w : List ι, (w.map fun j ↦ A k j).sum = ∑ j : ι, A k j * (w.count j : ℤ)
  | [] => by simp
  | i :: ws => by
    rw [List.map_cons, List.sum_cons, list_sum_cartan_eq_finset_sum k ws]
    have hcnt : ∀ j : ι, ((i :: ws).count j : ℤ) =
        (ws.count j : ℤ) + if j = i then 1 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · rw [List.count_cons]; simp [beq_false_of_ne (Ne.symm hji), hji]
    simp only [hcnt, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

private theorem exists_pos_cartan_sum_of_nonempty (hA : A.IsFiniteCartan) {w : List ι}
    (hw : w ≠ []) : ∃ k : ι, 1 ≤ (w.map fun j ↦ A k j).sum := by
  obtain ⟨d_pos, hd_pos, hG⟩ := hA.exists_posDef
  let y : ι → ℤ := fun j ↦ (w.count j : ℤ)
  have hy_ne : y ≠ 0 := by
    cases w with
    | nil => exact (hw rfl).elim
    | cons i₀ ws =>
      intro h0
      have hi₀ := congr_fun h0 i₀
      simp only [y, Pi.zero_apply, List.count_cons_self, Nat.cast_eq_zero] at hi₀
      omega
  have hpos : 0 < dotProduct y ((Matrix.diagonal d_pos * A).mulVec y) := by
    simpa only [star_trivial] using hG.dotProduct_mulVec_pos hy_ne
  by_contra hle; push Not at hle
  have hnonpos : dotProduct y ((Matrix.diagonal d_pos * A).mulVec y) ≤ 0 := by
    rw [← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    have hyk : 0 ≤ y k := Nat.cast_nonneg _
    have hdk : 0 ≤ d_pos k := (hd_pos k).le
    have hAk : (A.mulVec y) k ≤ 0 := by
      have h1 : (A.mulVec y) k = (w.map fun j ↦ A k j).sum := by
        rw [list_sum_cartan_eq_finset_sum]; simp [Matrix.mulVec, dotProduct, y]
      linarith [hle k]
    exact mul_nonpos_of_nonneg_of_nonpos hyk (mul_nonpos_of_nonneg_of_nonpos hdk hAk)
  omega

private theorem rootBracketPos_sub_mem_of_length (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0) :
    ∀ (p : ℕ) {L₁ L₂ : List (ι × ℕ)} {r : ℕ},
      L₁.length = p → L₁.map Prod.fst = L₂.map Prod.fst →
      (L₁.map Prod.snd).sum = r + 1 → (L₂.map Prod.snd).sum = r + 1 →
      rootBracketPos A d L₁ - rootBracketPos A d L₂ ∈ yangianFiltration A d r
  | 0, L₁, _, _, hlen, _, hsum₁, _ => by
    cases L₁ with
    | nil => simp at hsum₁
    | cons _ _ => simp at hlen
  | 1, _, _, _, hlen, hfst, hsum₁, hsum₂ =>
    rootBracketPos_sub_mem_of_length_le_two (by omega) hfst hsum₁ hsum₂
  | p + 2, L₁, L₂, r, hlen, hfst, hsum₁, hsum₂ => by
    have ih := fun {M₁ M₂ : List (ι × ℕ)} (hm : M₁.length = p + 1)
        (hf : M₁.map Prod.fst = M₂.map Prod.fst)
        (hs₁ : (M₁.map Prod.snd).sum = r + 1) (hs₂ : (M₂.map Prod.snd).sum = r + 1) ↦
      rootBracketPos_sub_mem_of_length hA hd (p + 1) hm hf hs₁ hs₂
    have hL₁_ne : L₁ ≠ [] := by intro h0; subst h0; simp at hlen
    have hL₂_ne : L₂ ≠ [] := by
      intro h0; subst h0
      have := congr_arg List.length hfst; simp [hlen] at this
    have hw_ne : L₁.map Prod.fst ≠ [] := fun hm ↦ hL₁_ne (List.map_eq_nil_iff.mp hm)
    obtain ⟨k, hk_sum⟩ := exists_pos_cartan_sum_of_nonempty hA hw_ne
    set m : ℤ := ((L₁.map Prod.fst).map fun j ↦ A k j).sum
    set z : Yangian A d := rootBracketPos A d L₁ - rootBracketPos A d L₂
    have hHz : br (hGen A d k 0) z = (d k * (m : ℂ)) • z := by
      have h1 := hGen_zero_comm_rootBracketPos (A := A) (d := d) k hL₁_ne
      have h2 := hGen_zero_comm_rootBracketPos (A := A) (d := d) k hL₂_ne
      rw [← hfst] at h2
      have hsc : (((L₁.map Prod.fst).map fun j ↦ d k * (A k j : ℂ)).sum) = d k * (m : ℂ) := by
        have hpull : ∀ u : List ι,
            (u.map fun j ↦ d k * (A k j : ℂ)).sum = d k * ((u.map fun j ↦ A k j).sum : ℂ) := by
          intro u; induction u with
          | nil => simp
          | cons _ _ ihu => simp [ihu, mul_add]
        exact hpull (L₁.map Prod.fst)
      rw [hsc] at h1 h2
      calc br (hGen A d k 0) (rootBracketPos A d L₁ - rootBracketPos A d L₂)
          = br (hGen A d k 0) (rootBracketPos A d L₁) -
              br (hGen A d k 0) (rootBracketPos A d L₂) := by simp only [br]; noncomm_ring
        _ = (d k * (m : ℂ)) • z := by rw [h1, h2, ← smul_sub]
    have hFz : br (xNeg A d k 0) z ∈ yangianFiltration A d r := by
      have hlen₂ : L₂.length = p + 2 := by
        have := congr_arg List.length hfst; simp only [List.length_map] at this; omega
      have h1 := applyPrefixPos_xNeg_zero_sub_mem (A := A) (d := d) ih (by omega) k [] L₁ hL₁_ne
        (by simpa using hlen) (by simpa using hsum₁)
      have h2 := applyPrefixPos_xNeg_zero_sub_mem (A := A) (d := d) ih (by omega) k [] L₂ hL₂_ne
        (by simpa using hlen₂) (by simpa using hsum₂)
      simp only [applyPrefixPos, List.map_nil, ← hfst] at h1 h2
      have hdiff := Submodule.sub_mem _ h1 h2
      have hexpr : (br (xNeg A d k 0) (rootBracketPos A d L₁) -
          fTargetPos A d k r [] (L₁.map Prod.fst)) -
          (br (xNeg A d k 0) (rootBracketPos A d L₂) -
            fTargetPos A d k r [] (L₁.map Prod.fst)) = br (xNeg A d k 0) z := by
        simp only [z, br]; noncomm_ring
      rwa [hexpr] at hdiff
    obtain ⟨N₁, hN₁⟩ := (exists_iterate_ad_xPos_zero_nilpotent (A := A) (d := d) k L₁ hL₁_ne).2
      r hsum₁
    obtain ⟨N₂, hN₂⟩ := (exists_iterate_ad_xPos_zero_nilpotent (A := A) (d := d) k L₂ hL₂_ne).2
      r hsum₂
    let E : Yangian A d → Yangian A d := fun y ↦ br (xPos A d k 0) y
    have hE_sub : ∀ n : ℕ, ∀ x y, E^[n] (x - y) = E^[n] x - E^[n] y := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ihn =>
        intro x y
        rw [Function.iterate_succ_apply' E n (x - y), Function.iterate_succ_apply' E n x,
          Function.iterate_succ_apply' E n y, ihn]
        simp only [E, br]; noncomm_ring
    let N := max N₁ N₂
    have hEN_L₁ : E^[N] (rootBracketPos A d L₁) ∈ yangianFiltration A d r := by
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (le_max_left N₁ N₂)
      change E^[max N₁ N₂] (rootBracketPos A d L₁) ∈ yangianFiltration A d r
      rw [hc, add_comm N₁ c, Function.iterate_add_apply]
      exact iterate_ad_xPos_zero_mem_filtration k hN₁
    have hEN_L₂ : E^[N] (rootBracketPos A d L₂) ∈ yangianFiltration A d r := by
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (le_max_right N₁ N₂)
      change E^[max N₁ N₂] (rootBracketPos A d L₂) ∈ yangianFiltration A d r
      rw [hc, add_comm N₂ c, Function.iterate_add_apply]
      exact iterate_ad_xPos_zero_mem_filtration k hN₂
    have hEN : E^[N] z ∈ yangianFiltration A d r := by
      rw [hE_sub]; exact Submodule.sub_mem _ hEN_L₁ hEN_L₂
    have hdesc : ∀ n : ℕ, E^[n] z ∈ yangianFiltration A d r → z ∈ yangianFiltration A d r := by
      intro n; induction n with
      | zero => intro h0; simpa using h0
      | succ c ihc =>
        intro hc1
        have hid := sl2_ad_xNeg_iterate_xPos k (hA.diag k) hHz c
        have hF_Ec1 : br (xNeg A d k 0) (E^[c + 1] z) ∈ yangianFiltration A d r := by
          have hc' := comm_mem_yangianFiltration
            (xNeg_mem_yangianFiltration (i := k) (r := 0) le_rfl) hc1
          simpa [br] using hc'
        have hEc1_Fz : E^[c + 1] (br (xNeg A d k 0) z) ∈ yangianFiltration A d r :=
          iterate_ad_xPos_zero_mem_filtration k hFz
        have hsc_mem : -(d k * ((c + 1 : ℂ) * ((m : ℂ) + (c : ℂ)))) • E^[c] z ∈
            yangianFiltration A d r := by
          rw [← hid]; exact Submodule.sub_mem _ hF_Ec1 hEc1_Fz
        have hm_pos : (0 : ℤ) < ((c + 1 : ℕ) : ℤ) * (m + (c : ℤ)) :=
          mul_pos (by omega) (by omega)
        have hnum_ne : ((c + 1 : ℂ) * ((m : ℂ) + (c : ℂ))) ≠ 0 := by
          have hcast : ((((c + 1 : ℕ) : ℤ) * (m + (c : ℤ)) : ℤ) : ℂ) ≠ 0 :=
            Int.cast_ne_zero.mpr (ne_of_gt hm_pos)
          push_cast at hcast
          exact hcast
        have hcoeff_ne : -(d k * ((c + 1 : ℂ) * ((m : ℂ) + (c : ℂ)))) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (hd k) hnum_ne)
        have hEc : E^[c] z ∈ yangianFiltration A d r := by
          have hinv := Submodule.smul_mem _
            ((-(d k * ((c + 1 : ℂ) * ((m : ℂ) + (c : ℂ)))))⁻¹) hsc_mem
          rwa [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at hinv
        exact ihc hEc
    exact hdesc N hEN

/-- Unconditional decomposition independence modulo lower filtration degree for iterated raising
root-vector brackets `rootBracketPos` over any finite-type Cartan matrix `A` with nonzero
scalars `d`. -/
theorem rootBracketPos_sub_mem_yangianFiltration (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    {L₁ L₂ : List (ι × ℕ)} {r : ℕ} (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r + 1) (hsum₂ : (L₂.map Prod.snd).sum = r + 1) :
    rootBracketPos A d L₁ - rootBracketPos A d L₂ ∈ yangianFiltration A d r :=
  rootBracketPos_sub_mem_of_length hA hd L₁.length rfl hfst hsum₁ hsum₂

/-- Unconditional decomposition independence modulo lower filtration degree for iterated lowering
root-vector brackets `rootBracketNeg` over any finite-type Cartan matrix `A` with nonzero
scalars `d`. -/
theorem rootBracketNeg_sub_mem_yangianFiltration (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    {L₁ L₂ : List (ι × ℕ)} {r : ℕ} (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r + 1) (hsum₂ : (L₂.map Prod.snd).sum = r + 1) :
    rootBracketNeg A d L₁ - rootBracketNeg A d L₂ ∈ yangianFiltration A d r := by
  have hpos := rootBracketPos_sub_mem_yangianFiltration hA hd hfst hsum₁ hsum₂
  have hchev := chevalleyInvolution_mem_yangianFiltration hpos
  rw [map_sub, chevalleyInvolution_rootBracketPos, chevalleyInvolution_rootBracketPos,
    hsum₁, hsum₂, ← smul_sub] at hchev
  have hinv := Submodule.smul_mem _ ((-1 : ℂ) ^ (r + 1)) hchev
  rwa [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at hinv

/-- Unconditional decomposition independence modulo lower filtration degree for Cartan
root-vector elements `rootBracketH` over any finite-type Cartan matrix `A` with nonzero
scalars `d`. -/
theorem rootBracketH_sub_mem_yangianFiltration (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    {L₁ L₂ : List (ι × ℕ)} {r : ℕ} (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r + 1) (hsum₂ : (L₂.map Prod.snd).sum = r + 1) :
    rootBracketH A d L₁ - rootBracketH A d L₂ ∈ yangianFiltration A d r :=
  rootBracketH_sub_mem_of_rootBracketNeg hfst
    (rootBracketNeg_sub_mem_yangianFiltration hA hd hfst hsum₁ hsum₂)

/-- Positive-degree (`0 < r`, `r - 1`) version of `rootBracketPos_sub_mem_yangianFiltration`. -/
theorem rootBracketPos_sub_mem_pred (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    {L₁ L₂ : List (ι × ℕ)} {r : ℕ} (hr : 0 < r) (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r) (hsum₂ : (L₂.map Prod.snd).sum = r) :
    rootBracketPos A d L₁ - rootBracketPos A d L₂ ∈ yangianFiltration A d (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact rootBracketPos_sub_mem_yangianFiltration hA hd hfst hsum₁ hsum₂

/-- Positive-degree (`0 < r`, `r - 1`) version of `rootBracketNeg_sub_mem_yangianFiltration`. -/
theorem rootBracketNeg_sub_mem_pred (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    {L₁ L₂ : List (ι × ℕ)} {r : ℕ} (hr : 0 < r) (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r) (hsum₂ : (L₂.map Prod.snd).sum = r) :
    rootBracketNeg A d L₁ - rootBracketNeg A d L₂ ∈ yangianFiltration A d (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact rootBracketNeg_sub_mem_yangianFiltration hA hd hfst hsum₁ hsum₂

/-- Positive-degree (`0 < r`, `r - 1`) version of `rootBracketH_sub_mem_yangianFiltration`. -/
theorem rootBracketH_sub_mem_pred (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    {L₁ L₂ : List (ι × ℕ)} {r : ℕ} (hr : 0 < r) (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r) (hsum₂ : (L₂.map Prod.snd).sum = r) :
    rootBracketH A d L₁ - rootBracketH A d L₂ ∈ yangianFiltration A d (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact rootBracketH_sub_mem_yangianFiltration hA hd hfst hsum₁ hsum₂

end GeneralDecompositionIndependence

end Yangian
