module

public import PaperLib.GroupTheory.Coxeter.ReducedWordGraph.Bipartite
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Canonical Relative Braid Sign Ratios and the Ridge-Flip Sign Theorem

This module constructs the canonical $\mathbb{Z}^\times$-valued relative sign ratio
`CoxeterSystem.braidSignRatio` on reduced words of any Coxeter system (along with its
specializations `CoxeterSystem.tSignRatio` and `CoxeterSystem.oddSignRatio`), establishes
prefix/suffix invariance from Matsumoto's theorem, proves the unconditional **Ridge-Flip Sign
Theorem** for $\tau$ (`tSignRatio_cons_append_singleton` and `tSignRatio_append_cons_append`),
and records concrete non-vacuity witnesses on $A_2$ and $A_3$.

## Main declarations

* `CoxeterSystem.braidSignRatio`, `CoxeterSystem.braidSignRatio_self`,
  `CoxeterSystem.braidSignRatio_symm`, `CoxeterSystem.braidSignRatio_mul`,
  `CoxeterSystem.braidSignRatio_mul_self`, `CoxeterSystem.braidSignRatio_of_isBraidMoveOfLen`,
  `CoxeterSystem.braidSignRatio_append_left`, `CoxeterSystem.braidSignRatio_append_right`.
* `CoxeterSystem.tSignRatio`, `CoxeterSystem.oddSignRatio`, `CoxeterSystem.tSignRatio_def`,
  `CoxeterSystem.oddSignRatio_def`, `CoxeterSystem.tSignRatio_of_isBraidMoveOfLen`,
  `CoxeterSystem.oddSignRatio_of_isBraidMoveOfLen`.
* `CoxeterSystem.tSignRatio_cons_append_singleton`,
  `CoxeterSystem.tSignRatio_append_cons_append`.
* `CoxeterSystem.witness_reducedWordGraph_A2`, `CoxeterSystem.witness_reducedWordGraph_A3_comm`.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private def zmod2ToUnits (x : ZMod 2) : ℤˣ := if x = 0 then 1 else -1

private lemma zmod2_add_self' (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

private lemma zmod2ToUnits_add (x y : ZMod 2) :
    zmod2ToUnits (x + y) = zmod2ToUnits x * zmod2ToUnits y := by
  fin_cases x <;> fin_cases y <;> rfl

private noncomputable def braidSign (cs : CoxeterSystem M W) (E : Set ℕ) (u v : List B) : ℤˣ :=
  zmod2ToUnits (cs.wordParityColor (fun D ↦ D.card ∈ E) u +
    cs.wordParityColor (fun D ↦ D.card ∈ E) v)

private lemma braidSign_self (cs : CoxeterSystem M W) (E : Set ℕ) (u : List B) :
    cs.braidSign E u u = 1 := by
  simp [braidSign, zmod2_add_self', zmod2ToUnits]

private lemma braidSign_symm (cs : CoxeterSystem M W) (E : Set ℕ) (u v : List B) :
    cs.braidSign E u v = cs.braidSign E v u := by
  simp only [braidSign, add_comm]

private lemma braidSign_mul (cs : CoxeterSystem M W) (E : Set ℕ) (u v z : List B) :
    cs.braidSign E u v * cs.braidSign E v z = cs.braidSign E u z := by
  simp only [braidSign, ← zmod2ToUnits_add]
  congr 1
  calc
    (cs.wordParityColor (fun D ↦ D.card ∈ E) u + cs.wordParityColor (fun D ↦ D.card ∈ E) v) +
      (cs.wordParityColor (fun D ↦ D.card ∈ E) v + cs.wordParityColor (fun D ↦ D.card ∈ E) z)
        = cs.wordParityColor (fun D ↦ D.card ∈ E) u +
          (cs.wordParityColor (fun D ↦ D.card ∈ E) v +
            cs.wordParityColor (fun D ↦ D.card ∈ E) v) +
          cs.wordParityColor (fun D ↦ D.card ∈ E) z := by abel
    _ = cs.wordParityColor (fun D ↦ D.card ∈ E) u +
        cs.wordParityColor (fun D ↦ D.card ∈ E) z := by rw [zmod2_add_self', add_zero]

private lemma braidSign_of_isBraidMoveOfLen (cs : CoxeterSystem M W) (E : Set ℕ) {m : ℕ}
    {u v : List B} (h : IsBraidMoveOfLen M m u v) :
    cs.braidSign E u v = by classical exact if m ∈ E then -1 else 1 := by
  classical
  rw [braidSign, cs.wordParityColor_add_of_isBraidMoveOfLen E h]
  split_ifs <;> rfl

private lemma braidSign_context (cs : CoxeterSystem M W) (E : Set ℕ) (pre suf : List B)
    {u v : List B} (heqv : BraidEquivalent M u v) :
    cs.braidSign E (pre ++ u ++ suf) (pre ++ v ++ suf) = cs.braidSign E u v := by
  refine BraidEquivalent.induction_on
    (P := fun x y ↦ cs.braidSign E (pre ++ x ++ suf) (pre ++ y ++ suf) = cs.braidSign E x y)
    heqv ?_ (fun _ ↦ by simp [braidSign_self])
    (fun ih ↦ by rw [braidSign_symm, ih, braidSign_symm])
    (fun iha ihb ↦ by rw [← braidSign_mul cs E _ (pre ++ _ ++ suf), iha, ihb, braidSign_mul])
  intro a b hab
  rcases hab.eq_or_exists_isBraidMoveOfLen with rfl | ⟨m, hm⟩
  · simp [braidSign_self]
  · rw [cs.braidSign_of_isBraidMoveOfLen E ((hm.append_left pre).append_right suf),
      cs.braidSign_of_isBraidMoveOfLen E hm]

/-- The canonical relative sign ratio `cs.braidSignRatio E u v : ℤˣ` between two reduced words
`u, v` for the same element `w`: it equals `-1` across a single braid move of length `m ∈ E` and
`1` across a braid move of length `m ∉ E`, and is multiplicative along chains of reduced words. -/
noncomputable def braidSignRatio (cs : CoxeterSystem M W) (E : Set ℕ) {w : W}
    (u v : cs.ReducedWord w) : ℤˣ :=
  cs.braidSign E u.1 v.1

@[simp]
theorem braidSignRatio_self (cs : CoxeterSystem M W) (E : Set ℕ) {w : W}
    (u : cs.ReducedWord w) : cs.braidSignRatio E u u = 1 :=
  cs.braidSign_self E u.1

theorem braidSignRatio_symm (cs : CoxeterSystem M W) (E : Set ℕ) {w : W}
    (u v : cs.ReducedWord w) : cs.braidSignRatio E u v = cs.braidSignRatio E v u :=
  cs.braidSign_symm E u.1 v.1

theorem braidSignRatio_mul (cs : CoxeterSystem M W) (E : Set ℕ) {w : W}
    (u v z : cs.ReducedWord w) :
    cs.braidSignRatio E u v * cs.braidSignRatio E v z = cs.braidSignRatio E u z :=
  cs.braidSign_mul E u.1 v.1 z.1

theorem braidSignRatio_mul_self (cs : CoxeterSystem M W) (E : Set ℕ) {w : W}
    (u v : cs.ReducedWord w) : cs.braidSignRatio E u v * cs.braidSignRatio E u v = 1 := by
  calc
    cs.braidSignRatio E u v * cs.braidSignRatio E u v
        = cs.braidSignRatio E u v * cs.braidSignRatio E v u := by rw [braidSignRatio_symm cs E u v]
    _ = 1 := by rw [braidSignRatio_mul, braidSignRatio_self]

/-- Across a single braid move of length `m`, `braidSignRatio cs E` is `-1` if `m ∈ E` and `1`
otherwise. -/
theorem braidSignRatio_of_isBraidMoveOfLen (cs : CoxeterSystem M W) (E : Set ℕ) {w : W}
    {m : ℕ} {u v : cs.ReducedWord w} (h : IsBraidMoveOfLen M m u.1 v.1) :
    cs.braidSignRatio E u v = by classical exact if m ∈ E then -1 else 1 :=
  cs.braidSign_of_isBraidMoveOfLen E h

/-- Prefix invariance of `braidSignRatio`: prepending a common prefix `pre` preserving reducedness
leaves `braidSignRatio` unchanged. -/
theorem braidSignRatio_append_left (cs : CoxeterSystem M W) (E : Set ℕ) {w : W}
    (pre : List B) {u v : cs.ReducedWord w}
    (hu : cs.IsReduced (pre ++ u.1)) (hv : cs.IsReduced (pre ++ v.1)) :
    cs.braidSignRatio E
      (⟨pre ++ u.1, hu, by rw [cs.wordProd_append, u.2.2]⟩ :
        cs.ReducedWord (cs.wordProd pre * w))
      (⟨pre ++ v.1, hv, by rw [cs.wordProd_append, v.2.2]⟩ :
        cs.ReducedWord (cs.wordProd pre * w)) =
      cs.braidSignRatio E u v := by
  have heqv := TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs u.2.1 v.2.1
    (u.2.2.trans v.2.2.symm)
  simpa [braidSignRatio] using cs.braidSign_context E pre [] heqv

/-- Suffix invariance of `braidSignRatio`: appending a common suffix `suf` preserving reducedness
leaves `braidSignRatio` unchanged. -/
theorem braidSignRatio_append_right (cs : CoxeterSystem M W) (E : Set ℕ) {w : W}
    {u v : cs.ReducedWord w} (suf : List B)
    (hu : cs.IsReduced (u.1 ++ suf)) (hv : cs.IsReduced (v.1 ++ suf)) :
    cs.braidSignRatio E
      (⟨u.1 ++ suf, hu, by rw [cs.wordProd_append, u.2.2]⟩ :
        cs.ReducedWord (w * cs.wordProd suf))
      (⟨v.1 ++ suf, hv, by rw [cs.wordProd_append, v.2.2]⟩ :
        cs.ReducedWord (w * cs.wordProd suf)) =
      cs.braidSignRatio E u v := by
  have heqv := TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs u.2.1 v.2.1
    (u.2.2.trans v.2.2.symm)
  simpa [braidSignRatio] using cs.braidSign_context E [] suf heqv

/-- The canonical $T$-sign ratio $\tau(u) / \tau(v) \in \mathbb{Z}^\times$: flips by `-1` on every
even-length braid move and stays `+1` on every odd-length braid move. -/
noncomputable def tSignRatio (cs : CoxeterSystem M W) {w : W}
    (u v : cs.ReducedWord w) : ℤˣ :=
  cs.braidSignRatio {m | Even m} u v

/-- The canonical odd-braid sign ratio $F_{\mathrm{odd}}(u) / F_{\mathrm{odd}}(v) \in
\mathbb{Z}^\times$: flips by `-1` on every odd-length braid move and stays `+1` on every
even-length braid move. -/
noncomputable def oddSignRatio (cs : CoxeterSystem M W) {w : W}
    (u v : cs.ReducedWord w) : ℤˣ :=
  cs.braidSignRatio {m | Odd m} u v

theorem tSignRatio_def (cs : CoxeterSystem M W) {w : W} (u v : cs.ReducedWord w) :
    cs.tSignRatio u v = cs.braidSignRatio {m | Even m} u v := by rfl

theorem oddSignRatio_def (cs : CoxeterSystem M W) {w : W} (u v : cs.ReducedWord w) :
    cs.oddSignRatio u v = cs.braidSignRatio {m | Odd m} u v := by rfl

@[simp]
theorem tSignRatio_self (cs : CoxeterSystem M W) {w : W} (u : cs.ReducedWord w) :
    cs.tSignRatio u u = 1 :=
  cs.braidSignRatio_self _ u

theorem tSignRatio_symm (cs : CoxeterSystem M W) {w : W} (u v : cs.ReducedWord w) :
    cs.tSignRatio u v = cs.tSignRatio v u :=
  cs.braidSignRatio_symm _ u v

theorem tSignRatio_mul (cs : CoxeterSystem M W) {w : W} (u v z : cs.ReducedWord w) :
    cs.tSignRatio u v * cs.tSignRatio v z = cs.tSignRatio u z :=
  cs.braidSignRatio_mul _ u v z

private lemma tSign_of_isBraidMoveOfLen (cs : CoxeterSystem M W) {m : ℕ} {u v : List B}
    (h : IsBraidMoveOfLen M m u v) : cs.braidSign {k | Even k} u v = (-1 : ℤˣ) ^ (m - 1) := by
  classical
  have hm2 := h.two_le
  rw [cs.braidSign_of_isBraidMoveOfLen _ h]
  simp only [Set.mem_ofPred_eq]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [hk, Nat.succ_sub_one]
  by_cases hpar : Even k
  · simp [show ¬ Even (k + 1) by simpa [Nat.even_add_one] using hpar, hpar.neg_one_pow]
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hpar
    simp [show Even (k + 1) by simpa [Nat.even_add_one] using hpar, hodd.neg_one_pow]

/-- Across a braid move of length `m` (`m ≥ 2`), `tSignRatio` equals `(-1 : ℤˣ) ^ (m - 1)`. -/
theorem tSignRatio_of_isBraidMoveOfLen (cs : CoxeterSystem M W) {w : W} {m : ℕ}
    {u v : cs.ReducedWord w} (h : IsBraidMoveOfLen M m u.1 v.1) :
    cs.tSignRatio u v = (-1 : ℤˣ) ^ (m - 1) :=
  cs.tSign_of_isBraidMoveOfLen h

theorem tSignRatio_append_left (cs : CoxeterSystem M W) {w : W}
    (pre : List B) {u v : cs.ReducedWord w}
    (hu : cs.IsReduced (pre ++ u.1)) (hv : cs.IsReduced (pre ++ v.1)) :
    cs.tSignRatio
      (⟨pre ++ u.1, hu, by rw [cs.wordProd_append, u.2.2]⟩ :
        cs.ReducedWord (cs.wordProd pre * w))
      (⟨pre ++ v.1, hv, by rw [cs.wordProd_append, v.2.2]⟩ :
        cs.ReducedWord (cs.wordProd pre * w)) =
      cs.tSignRatio u v :=
  cs.braidSignRatio_append_left _ pre hu hv

theorem tSignRatio_append_right (cs : CoxeterSystem M W) {w : W}
    {u v : cs.ReducedWord w} (suf : List B)
    (hu : cs.IsReduced (u.1 ++ suf)) (hv : cs.IsReduced (v.1 ++ suf)) :
    cs.tSignRatio
      (⟨u.1 ++ suf, hu, by rw [cs.wordProd_append, u.2.2]⟩ :
        cs.ReducedWord (w * cs.wordProd suf))
      (⟨v.1 ++ suf, hv, by rw [cs.wordProd_append, v.2.2]⟩ :
        cs.ReducedWord (w * cs.wordProd suf)) =
      cs.tSignRatio u v :=
  cs.braidSignRatio_append_right _ suf hu hv

@[simp]
theorem oddSignRatio_self (cs : CoxeterSystem M W) {w : W} (u : cs.ReducedWord w) :
    cs.oddSignRatio u u = 1 :=
  cs.braidSignRatio_self _ u

theorem oddSignRatio_symm (cs : CoxeterSystem M W) {w : W} (u v : cs.ReducedWord w) :
    cs.oddSignRatio u v = cs.oddSignRatio v u :=
  cs.braidSignRatio_symm _ u v

theorem oddSignRatio_mul (cs : CoxeterSystem M W) {w : W} (u v z : cs.ReducedWord w) :
    cs.oddSignRatio u v * cs.oddSignRatio v z = cs.oddSignRatio u z :=
  cs.braidSignRatio_mul _ u v z

/-- Across a braid move of length `m`, `oddSignRatio` equals `(-1 : ℤˣ) ^ m`. -/
theorem oddSignRatio_of_isBraidMoveOfLen (cs : CoxeterSystem M W) {w : W} {m : ℕ}
    {u v : cs.ReducedWord w} (h : IsBraidMoveOfLen M m u.1 v.1) :
    cs.oddSignRatio u v = (-1 : ℤˣ) ^ m := by
  classical
  rw [oddSignRatio, cs.braidSignRatio_of_isBraidMoveOfLen _ h]
  simp only [Set.mem_ofPred_eq]
  by_cases hodd : Odd m
  · simp [hodd, hodd.neg_one_pow]
  · simp [hodd, (Nat.not_odd_iff_even.mp hodd).neg_one_pow]

/-- **Ridge-Flip Sign Theorem for $\tau$**: in any Coxeter system, whenever `a :: u` and `u ++ [b]`
are both reduced words for the same group element, their relative $T$-sign ratio is
`(-1 : ℤˣ) ^ u.length`. -/
theorem tSignRatio_cons_append_singleton (cs : CoxeterSystem M W) {a b : B} {u : List B}
    (h₁ : cs.IsReduced (a :: u)) (h₂ : cs.IsReduced (u ++ [b]))
    (heq : cs.wordProd (a :: u) = cs.wordProd (u ++ [b])) :
    cs.tSignRatio ⟨a :: u, h₁, rfl⟩ ⟨u ++ [b], h₂, heq.symm⟩ = (-1 : ℤˣ) ^ u.length := by
  change cs.braidSign {k | Even k} (a :: u) (u ++ [b]) = (-1 : ℤˣ) ^ u.length
  suffices H : ∀ n : ℕ, ∀ (a b : B) (u : List B), u.length = n →
      cs.IsReduced (a :: u) → cs.IsReduced (u ++ [b]) →
      cs.wordProd (a :: u) = cs.wordProd (u ++ [b]) →
      cs.braidSign {k | Even k} (a :: u) (u ++ [b]) = (-1 : ℤˣ) ^ u.length from
    H u.length a b u rfl h₁ h₂ heq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b u hlen h₁ h₂ heq
    cases u with
    | nil =>
      obtain rfl : a = b := cs.simple_injective (by simpa using heq)
      simp [braidSign_self]
    | cons c v =>
      have hac : a ≠ c := (List.isChain_cons_cons.mp h₁.isChain_ne).1
      set w := cs.wordProd (a :: c :: v)
      have hda : cs.IsLeftDescent w a := h₁.isLeftDescent_wordProd_cons
      have hdc : cs.IsLeftDescent w c := by
        have h2c : cs.IsReduced (c :: (v ++ [b])) := by simpa using h₂
        have hw' : cs.wordProd (c :: (v ++ [b])) = w := by simpa [w] using heq.symm
        exact hw' ▸ h2c.isLeftDescent_wordProd_cons
      obtain ⟨x, hmpos, hx₁, hx₂, hlenw⟩ :=
        cs.exists_wordProd_alternatingWord_mul_of_isLeftDescent_pair hda hdc
      rw [cs.orderOf_simple_mul_simple] at hmpos hx₁ hx₂ hlenw
      set m := M a c
      have hm2 : 2 ≤ m := by have := M.off_diagonal a c hac; omega
      obtain ⟨σ, hσ, hxσ⟩ := cs.exists_isReduced x
      have hprod₁ : cs.wordProd (leftBraidWord M a c ++ σ) = w := by
        rw [cs.wordProd_append, ← hxσ, leftBraidWord_eq_braidWord]
        split_ifs
        · exact hx₁.symm
        · simpa [braidWord, M.symmetric c a] using hx₂.symm
      have hprod₂ : cs.wordProd (leftBraidWord M c a ++ σ) = w := by
        rw [cs.wordProd_append, ← cs.wordProd_leftBraidWord_eq a c, ← cs.wordProd_append, hprod₁]
      have hred₁ : cs.IsReduced (leftBraidWord M a c ++ σ) := by
        rw [IsReduced, hprod₁, hlenw, hxσ, hσ.eq]; simp [m]
      have hred₂ : cs.IsReduced (leftBraidWord M c a ++ σ) := by
        rw [IsReduced, hprod₂, hlenw, hxσ, hσ.eq, List.length_append, length_leftBraidWord,
          M.symmetric c a]
      set k := m - 2
      have hlb1 : leftBraidWord M a c = a :: c :: leftAlternatingWord a c k := by
        rw [leftBraidWord_def, show M a c = k + 2 by omega, leftAlternatingWord_succ,
          leftAlternatingWord_succ]
      set p' := leftAlternatingWord a c k
      set e := if Even k then a else c
      have hlb2 : leftBraidWord M c a = c :: (p' ++ [e]) := by
        rw [leftBraidWord_def, M.symmetric c a, show M a c = k + 2 by omega,
          leftAlternatingWord_succ, leftAlternatingWord_succ_right]
      have hv_red : cs.IsReduced v := by simpa using h₁.drop 2
      have hp'σ_red : cs.IsReduced (p' ++ σ) := by simpa [hlb1] using hred₁.drop 2
      have hp'σ_prod : cs.wordProd (p' ++ σ) = cs.wordProd v := by
        have h := hprod₁; rw [hlb1] at h; simpa [w, cs.wordProd_cons] using h
      have heqv_v : BraidEquivalent M v (p' ++ σ) :=
        TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs hv_red hp'σ_red hp'σ_prod.symm
      have hstep1 : cs.braidSign {r | Even r} (a :: c :: v) (leftBraidWord M a c ++ σ) =
          cs.braidSign {r | Even r} v (p' ++ σ) := by
        simpa [hlb1] using cs.braidSign_context {r | Even r} [a, c] [] heqv_v
      have hstep2 : cs.braidSign {r | Even r} (leftBraidWord M a c ++ σ)
          (leftBraidWord M c a ++ σ) = (-1 : ℤˣ) ^ (m - 1) :=
        cs.tSign_of_isBraidMoveOfLen
          (isBraidMoveOfLen_iff.mpr ⟨[], σ, a, c, hac, rfl, by omega, by simp, by simp⟩)
      have hstep3b : cs.braidSign {r | Even r} (c :: ((p' ++ σ) ++ [b])) ((c :: v) ++ [b]) =
          cs.braidSign {r | Even r} (p' ++ σ) v := by
        simpa [List.append_assoc] using cs.braidSign_context {r | Even r} [c] [b] heqv_v.symm
      have hcp'σb_prod : cs.wordProd (c :: ((p' ++ σ) ++ [b])) = w := by
        have h' : cs.wordProd ((p' ++ σ) ++ [b]) = cs.wordProd (v ++ [b]) := by
          rw [cs.wordProd_append (p' ++ σ) [b], cs.wordProd_append v [b], hp'σ_prod]
        rw [cs.wordProd_cons, h', ← cs.wordProd_cons]
        simpa [w] using heq.symm
      have hcp'σb_red : cs.IsReduced (c :: ((p' ++ σ) ++ [b])) := by
        rw [IsReduced, hcp'σb_prod]
        have hlenv : (p' ++ σ).length = v.length := by
          rw [← hp'σ_red.eq, hp'σ_prod, hv_red.eq]
        have h2eq := h₂.eq; rw [← heq] at h2eq
        simp only [w, List.length_cons, List.length_append] at h2eq hlenv ⊢
        omega
      have heσ_red : cs.IsReduced (e :: σ) := by
        simpa [hlb2, p', List.append_assoc] using hred₂.drop (k + 1)
      have hσb_red : cs.IsReduced (σ ++ [b]) := by
        simpa [p', List.append_assoc] using hcp'σb_red.drop (k + 1)
      have heσ_eq : cs.wordProd (e :: σ) = cs.wordProd (σ ++ [b]) := by
        have h := hprod₂.trans hcp'σb_prod.symm; rw [hlb2] at h
        have h' : cs.wordProd ((c :: p') ++ (e :: σ)) = cs.wordProd ((c :: p') ++ (σ ++ [b])) := by
          simpa [List.append_assoc] using h
        rw [cs.wordProd_append, cs.wordProd_append] at h'
        exact mul_left_cancel h'
      have hlen_sum : (m - 1) + σ.length = (c :: v).length := by
        have h1len := h₁.eq; have hb1len := hred₁.eq; rw [hprod₁] at hb1len
        simp only [w, List.length_cons, List.length_append, length_leftBraidWord] at h1len hb1len ⊢
        have hm_eq : M a c = m := rfl
        omega
      have hσ_lt : σ.length < n := by rw [← hlen]; omega
      have heqv_eσ : BraidEquivalent M (e :: σ) (σ ++ [b]) :=
        TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs heσ_red hσb_red heσ_eq
      have hstep3a : cs.braidSign {r | Even r} (leftBraidWord M c a ++ σ)
          (c :: ((p' ++ σ) ++ [b])) = (-1 : ℤˣ) ^ σ.length := by
        have hctx := cs.braidSign_context {r | Even r} (c :: p') [] heqv_eσ
        have hih := ih σ.length hσ_lt e b σ rfl heσ_red hσb_red heσ_eq
        simpa [hlb2, List.append_assoc, hih] using hctx
      calc
        cs.braidSign {r | Even r} (a :: c :: v) ((c :: v) ++ [b])
            = cs.braidSign {r | Even r} (a :: c :: v) (leftBraidWord M a c ++ σ) *
              cs.braidSign {r | Even r} (leftBraidWord M a c ++ σ) (leftBraidWord M c a ++ σ) *
              (cs.braidSign {r | Even r} (leftBraidWord M c a ++ σ) (c :: ((p' ++ σ) ++ [b])) *
                cs.braidSign {r | Even r} (c :: ((p' ++ σ) ++ [b])) ((c :: v) ++ [b])) := by
              rw [braidSign_mul, braidSign_mul, braidSign_mul]
        _ = cs.braidSign {r | Even r} v (p' ++ σ) * (-1 : ℤˣ) ^ (m - 1) *
              ((-1 : ℤˣ) ^ σ.length * cs.braidSign {r | Even r} (p' ++ σ) v) := by
              rw [hstep1, hstep2, hstep3a, hstep3b]
        _ = ((-1 : ℤˣ) ^ (m - 1) * (-1 : ℤˣ) ^ σ.length) *
              (cs.braidSign {r | Even r} v (p' ++ σ) * cs.braidSign {r | Even r} (p' ++ σ) v) := by
              ac_rfl
        _ = (-1 : ℤˣ) ^ (c :: v).length := by
              rw [← pow_add, hlen_sum, braidSign_mul, braidSign_self, mul_one]

/-- Context corollary of the Ridge-Flip Sign Theorem: replacing `a :: mid` by `mid ++ [b]` inside
a fixed prefix/suffix context multiplies $\tau$ by `(-1 : ℤˣ) ^ mid.length`. -/
theorem tSignRatio_append_cons_append (cs : CoxeterSystem M W) {pre mid suf : List B} {a b : B}
    (h₁ : cs.IsReduced (pre ++ (a :: mid) ++ suf))
    (h₂ : cs.IsReduced (pre ++ (mid ++ [b]) ++ suf))
    (heq : cs.wordProd (pre ++ (a :: mid) ++ suf) = cs.wordProd (pre ++ (mid ++ [b]) ++ suf)) :
    cs.tSignRatio ⟨pre ++ (a :: mid) ++ suf, h₁, rfl⟩
      ⟨pre ++ (mid ++ [b]) ++ suf, h₂, heq.symm⟩ = (-1 : ℤˣ) ^ mid.length := by
  have h1m : cs.IsReduced (a :: mid) := by
    have htake : cs.IsReduced (pre ++ (a :: mid)) := by
      have := h₁.take (pre ++ (a :: mid)).length; rwa [List.take_left] at this
    have := htake.drop pre.length; rwa [List.drop_left] at this
  have h2m : cs.IsReduced (mid ++ [b]) := by
    have htake : cs.IsReduced (pre ++ (mid ++ [b])) := by
      have := h₂.take (pre ++ (mid ++ [b])).length; rwa [List.take_left] at this
    have := htake.drop pre.length; rwa [List.drop_left] at this
  have heqm : cs.wordProd (a :: mid) = cs.wordProd (mid ++ [b]) := by
    rw [cs.wordProd_append, cs.wordProd_append, cs.wordProd_append, cs.wordProd_append] at heq
    exact mul_left_cancel (mul_right_cancel heq)
  have heqv := TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs h1m h2m heqm
  change cs.braidSign {k | Even k} (pre ++ (a :: mid) ++ suf) (pre ++ (mid ++ [b]) ++ suf) = _
  rw [cs.braidSign_context {k | Even k} pre suf heqv]
  exact cs.tSignRatio_cons_append_singleton h1m h2m heqm

/-! ### Non-vacuity witnesses -/

/-- Concrete non-vacuity witness on $A_2 = \mathfrak{S}_3$: `[0, 1, 0]` and `[1, 0, 1]` differ by
a length-$3$ braid move, with `tSignRatio = 1` and `oddSignRatio = -1`. -/
theorem witness_reducedWordGraph_A2 :
    let cs := TauCeti.permCoxeterSystem 3
    let w := cs.wordProd [0, 1, 0]
    ∃ (u v : cs.ReducedWord w),
      IsBraidMoveOfLen (CoxeterMatrix.A (3 - 1)) 3 u.1 v.1 ∧
      cs.tSignRatio u v = 1 ∧ cs.oddSignRatio u v = -1 := by
  let cs := TauCeti.permCoxeterSystem 3
  have hM : CoxeterMatrix.A 2 0 1 = 3 := by decide
  have hM' : CoxeterMatrix.A 2 1 0 = 3 := by decide
  have hlb01 : leftBraidWord (CoxeterMatrix.A 2) 0 1 = [0, 1, 0] := by
    simp [leftBraidWord_def, hM]
  have hlb10 : leftBraidWord (CoxeterMatrix.A 2) 1 0 = [1, 0, 1] := by
    simp [leftBraidWord_def, hM']
  have hmove : IsBraidMoveOfLen (CoxeterMatrix.A 2) 3 [0, 1, 0] [1, 0, 1] :=
    isBraidMoveOfLen_iff.mpr
      ⟨[], [], 0, 1, by decide, hM, by decide, by simp [hlb01], by simp [hlb10]⟩
  refine ⟨⟨[0, 1, 0], hlb01 ▸ cs.isReduced_leftBraidWord 0 1, rfl⟩,
    ⟨[1, 0, 1], hlb10 ▸ cs.isReduced_leftBraidWord 1 0,
      by rw [← hlb10, ← hlb01, cs.wordProd_leftBraidWord_eq 1 0]⟩, hmove, ?_, ?_⟩
  · rw [cs.tSignRatio_of_isBraidMoveOfLen hmove]; rfl
  · rw [cs.oddSignRatio_of_isBraidMoveOfLen hmove]; rfl

/-- Concrete non-vacuity witness on $A_3 = \mathfrak{S}_4$: `[0, 2]` and `[2, 0]` differ by a
length-$2$ braid move, with `tSignRatio = -1` and `oddSignRatio = 1`. -/
theorem witness_reducedWordGraph_A3_comm :
    let cs := TauCeti.permCoxeterSystem 4
    let w := cs.wordProd [0, 2]
    ∃ (u v : cs.ReducedWord w),
      IsBraidMoveOfLen (CoxeterMatrix.A (4 - 1)) 2 u.1 v.1 ∧
      cs.tSignRatio u v = -1 ∧ cs.oddSignRatio u v = 1 := by
  let cs := TauCeti.permCoxeterSystem 4
  have hM : CoxeterMatrix.A 3 0 2 = 2 := by decide
  have hM' : CoxeterMatrix.A 3 2 0 = 2 := by decide
  have hlb02 : leftBraidWord (CoxeterMatrix.A 3) 0 2 = [0, 2] := by
    simp [leftBraidWord_def, hM]
  have hlb20 : leftBraidWord (CoxeterMatrix.A 3) 2 0 = [2, 0] := by
    simp [leftBraidWord_def, hM']
  have hmove : IsBraidMoveOfLen (CoxeterMatrix.A 3) 2 [0, 2] [2, 0] :=
    isBraidMoveOfLen_iff.mpr
      ⟨[], [], 0, 2, by decide, hM, by decide, by simp [hlb02], by simp [hlb20]⟩
  refine ⟨⟨[0, 2], hlb02 ▸ cs.isReduced_leftBraidWord 0 2, rfl⟩,
    ⟨[2, 0], hlb20 ▸ cs.isReduced_leftBraidWord 2 0,
      by rw [← hlb20, ← hlb02, cs.wordProd_leftBraidWord_eq 2 0]⟩, hmove, ?_, ?_⟩
  · rw [cs.tSignRatio_of_isBraidMoveOfLen hmove]; rfl
  · rw [cs.oddSignRatio_of_isBraidMoveOfLen hmove]; rfl

end CoxeterSystem
