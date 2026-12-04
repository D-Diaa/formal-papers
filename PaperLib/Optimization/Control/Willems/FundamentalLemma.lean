module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.Willems.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Willems' Fundamental Lemma and Markovsky–Rapisarda State Uniqueness

This module proves Willems' fundamental lemma over arbitrary fields directly from the
Cayley–Hamilton characteristic-polynomial relation and Kalman controllability, and establishes
Markovsky–Rapisarda state uniqueness and well-posedness of Hankel-based data-driven simulation:

1. **Willems' fundamental lemma** (`\label{thm:ctrl-willems-fundamental}`):
   - Unconditional trajectory soundness (`Matrix.colBlockHankel_mulVec_mem_ltiBehavior`).
   - Full row rank `n + m L` of the stacked state–input Hankel matrix
     (`Matrix.rank_fromRows_blockHankel_state_input_eq`,
     `Matrix.rank_fromRows_blockHankel_input_state_eq`), with `mulVec` surjectivity and
     right Moore–Penrose identity `H * H.pinv = 1` over star-ordered fields.
   - Exact Hankel parametrization of `seqLtiBehavior A B C D L`
     (`Matrix.seq_willems_fundamental_lemma`).
   - Observable input–output Hankel rank identity `n + m L` when `(A, C)` is observable and
     `Fintype.card n ≤ L` (`Matrix.rank_fromRows_blockHankel_io_eq`).
2. **Markovsky–Rapisarda state uniqueness and data-driven simulation**
   (`\label{thm:ctrl-willems-markovsky-rapisarda}`):
   - Uniqueness of initial, intermediate, and terminal states along observable `T_ini ≥ |n|`
     input–output windows over arbitrary commutative rings
     (`Matrix.eq_state_of_isLtiTrajectory_of_isObservable`,
     `Matrix.zero_state_of_zero_io_of_isObservable`), plus explicit `ℝ` Gramian left-inverse
     recovery (`Matrix.state_zero_eq_observabilityGramianLeftInv_of_isObservable`).
   - Existence of Hankel simulation multipliers (`Matrix.exists_hankel_simulation_multiplier`)
     and uniqueness of induced states and predicted future outputs
     (`Matrix.hankel_simulation_unique_output`).

## Main declarations

- `Matrix.colBlockHankel_mulVec_mem_ltiBehavior`,
  `Matrix.rank_fromRows_blockHankel_state_input_eq`,
  `Matrix.rank_fromRows_blockHankel_input_state_eq`,
  `Matrix.mulVec_fromRows_blockHankel_surjective`,
  `Matrix.fromRows_blockHankel_mul_pinv`,
  `Matrix.seq_willems_fundamental_lemma`,
  `Matrix.rank_fromRows_blockHankel_io_eq`.
- `Matrix.eq_state_of_isLtiTrajectory_of_isObservable`,
  `Matrix.zero_state_of_zero_io_of_isObservable`,
  `Matrix.state_zero_eq_observabilityGramianLeftInv_of_isObservable`,
  `Matrix.exists_hankel_simulation_multiplier`,
  `Matrix.hankel_simulation_unique_output`.

## Source notes

None.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Willems' fundamental lemma via characteristic-polynomial elimination -/

section WillemsFundamentalLemma

section Soundness

variable {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]

/-- **Unconditional trajectory soundness** (part 1 of Willems' fundamental lemma): for any
LTI trajectory `(x, u, y)` on `{0, ..., T - 1}`, `L ≤ T`, and any multiplier `g : Fin M → R`
with `M = T + 1 - L`, `(H_L(u) *ᵥ g, H_L(y) *ᵥ g)` belongs to `seqLtiBehavior A B C D L`. -/
theorem colBlockHankel_mulVec_mem_ltiBehavior {A : Matrix n n R} {B : Matrix n m R}
    {C : Matrix p n R} {D : Matrix p m R} {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R}
    {L T : ℕ} (htraj : IsLtiTrajectory A B C D x u y T) (hLT : L ≤ T)
    (g : Fin (T + 1 - L) → R) :
    (colBlockHankel u L (T + 1 - L) *ᵥ g, colBlockHankel y L (T + 1 - L) *ᵥ g) ∈
      seqLtiBehavior A B C D L := by
  let M : ℕ := T + 1 - L
  have hcomb : IsLtiTrajectory A B C D
      (∑ j : Fin M, g j • fun k ↦ x (j.1 + k))
      (∑ j : Fin M, g j • fun k ↦ u (j.1 + k))
      (∑ j : Fin M, g j • fun k ↦ y (j.1 + k)) L :=
    isLtiTrajectory_sum Finset.univ g
      (fun j k ↦ x (j.1 + k)) (fun j k ↦ u (j.1 + k)) (fun j k ↦ y (j.1 + k))
      fun j _ ↦ htraj.shift (by omega)
  refine ⟨_, _, _, hcomb, ?_, ?_⟩ <;>
  · ext ⟨i, r⟩
    simp only [stackedWindow_apply, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      colBlockHankel_mulVec_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, Nat.add_comm]

end Soundness

section FullRowRankAndParametrization

variable {K n m p : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m]

private lemma charpoly_state_dot_sum {A : Matrix n n K} {B : Matrix n m K}
    {x : ℕ → n → K} {u : ℕ → m → K} (ξ : n → K) {k0 L T : ℕ} (hL : 1 ≤ L)
    (hk0 : k0 + Fintype.card n ≤ T - L) (hLT : L + Fintype.card n ≤ T)
    (hx : ∀ k, k + 1 < T → x (k + 1) = A *ᵥ x k + B *ᵥ u k) :
    let d := Fintype.card n
    let α : ℕ → K := fun j ↦ A.charpoly.coeff j
    let γtilde : ℕ → m → K := fun s r ↦
      if s < d then
        ∑ j ∈ Finset.Ico (s + 1) (d + 1), α j * (ξ ᵥ* (A ^ (j - 1 - s) * B)) r
      else 0
    (∑ j : Fin (d + 1), α j.1 * (ξ ⬝ᵥ x (k0 + j.1))) =
      ∑ s ∈ Finset.range d, γtilde s ⬝ᵥ u (k0 + s) := by
  intro d α γtilde
  have hchar : ∑ j ∈ Finset.range (d + 1), α j • A ^ j = 0 := by
    have heval := Matrix.aeval_self_charpoly A
    rwa [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim] at heval
  have hx_shift : ∀ j : Fin (d + 1),
      x (k0 + j.1) = (A ^ j.1) *ᵥ x k0 +
        ∑ s ∈ Finset.range j.1, (A ^ (j.1 - 1 - s) * B) *ᵥ u (k0 + s) := fun j ↦ by
    have hstep := eq_controlTrajectory_of_lt
      (A := A) (B := B) (x := fun t ↦ x (k0 + t)) (u := fun t ↦ u (k0 + t)) (T := j.1)
      (fun t ht ↦ by simpa [Nat.add_assoc] using hx (k0 + t) (by omega))
      (t := j.1) le_rfl
    simpa [controlTrajectory_eq_pow_add_sum] using hstep
  have hswap : ∀ s ∈ Finset.range d,
      (∑ j ∈ Finset.Ico (s + 1) (d + 1),
        α j * (ξ ⬝ᵥ ((A ^ (j - 1 - s) * B) *ᵥ u (k0 + s)))) =
        γtilde s ⬝ᵥ u (k0 + s) := fun s hs ↦ by
    have hsd : s < d := Finset.mem_range.mp hs
    simp_rw [Matrix.dotProduct_mulVec]
    simp only [γtilde, hsd, ↓reduceIte, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc ∑ j : Fin (d + 1), α j.1 * (ξ ⬝ᵥ x (k0 + j.1))
      = ∑ j : Fin (d + 1), α j.1 * (ξ ⬝ᵥ ((A ^ j.1) *ᵥ x k0) +
          ∑ s ∈ Finset.range j.1, ξ ⬝ᵥ ((A ^ (j.1 - 1 - s) * B) *ᵥ u (k0 + s))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hx_shift j, dotProduct_add, dotProduct_sum]
    _ = (∑ j : Fin (d + 1), α j.1 * (ξ ⬝ᵥ ((A ^ j.1) *ᵥ x k0))) +
          ∑ j : Fin (d + 1), ∑ s ∈ Finset.range j.1,
            α j.1 * (ξ ⬝ᵥ ((A ^ (j.1 - 1 - s) * B) *ᵥ u (k0 + s))) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ = 0 + ∑ j ∈ Finset.range (d + 1), ∑ s ∈ Finset.range j,
          α j * (ξ ⬝ᵥ ((A ^ (j - 1 - s) * B) *ᵥ u (k0 + s))) := by
          congr 1
          · calc ∑ j : Fin (d + 1), α j.1 * (ξ ⬝ᵥ ((A ^ j.1) *ᵥ x k0))
                = ξ ⬝ᵥ ((∑ j ∈ Finset.range (d + 1), α j • A ^ j) *ᵥ x k0) := by
                  rw [Matrix.sum_mulVec, dotProduct_sum,
                    ← Fin.sum_univ_eq_sum_range (f := fun j ↦
                      ξ ⬝ᵥ ((α j • A ^ j) *ᵥ x k0))]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
              _ = 0 := by rw [hchar, Matrix.zero_mulVec, dotProduct_zero]
          · exact Fin.sum_univ_eq_sum_range (fun j ↦
              ∑ s ∈ Finset.range j, α j * (ξ ⬝ᵥ ((A ^ (j - 1 - s) * B) *ᵥ u (k0 + s)))) (d + 1)
    _ = ∑ p ∈ (Finset.range (d + 1)).sigma Finset.range,
          α p.1 * (ξ ⬝ᵥ ((A ^ (p.1 - 1 - p.2) * B) *ᵥ u (k0 + p.2))) := by
          rw [zero_add, Finset.sum_sigma']
    _ = ∑ q ∈ (Finset.range d).sigma (fun s ↦ Finset.Ico (s + 1) (d + 1)),
          α q.2 * (ξ ⬝ᵥ ((A ^ (q.2 - 1 - q.1) * B) *ᵥ u (k0 + q.1))) := by
          refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩)
            (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
            (fun _ _ ↦ rfl)
          · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega
          · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq ⊢; omega
    _ = ∑ s ∈ Finset.range d, ∑ j ∈ Finset.Ico (s + 1) (d + 1),
          α j * (ξ ⬝ᵥ ((A ^ (j - 1 - s) * B) *ᵥ u (k0 + s))) :=
          (Finset.sum_sigma' (Finset.range d) (fun s ↦ Finset.Ico (s + 1) (d + 1))
            (fun s j ↦ α j * (ξ ⬝ᵥ ((A ^ (j - 1 - s) * B) *ᵥ u (k0 + s))))).symm
    _ = ∑ s ∈ Finset.range d, γtilde s ⬝ᵥ u (k0 + s) := Finset.sum_congr rfl hswap

private lemma sum_range_card_eq_fin_add (γtilde : ℕ → m → K) (u : ℕ → m → K)
    (L d k0 : ℕ) :
    (∑ s ∈ Finset.range d, γtilde s ⬝ᵥ u (k0 + s)) =
      ∑ s : Fin (L + d), (if s.1 < d then γtilde s.1 else 0) ⬝ᵥ u (s.1 + k0) := by
  symm
  have hite : ∀ s, (if s < d then γtilde s else 0) ⬝ᵥ u (s + k0) =
      if s < d then γtilde s ⬝ᵥ u (s + k0) else 0 := fun s ↦ by
    split_ifs <;> simp
  rw [Fin.sum_univ_eq_sum_range (f := fun s ↦
    (if s < d then γtilde s else 0) ⬝ᵥ u (s + k0))]
  simp_rw [hite]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun s hs ↦ ?_
  · ext s; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hs ↦ hs.2, fun hs ↦ ⟨hs.trans_le (Nat.le_add_left d L), hs⟩⟩
  · simp [Nat.add_comm]

private lemma vecMul_fromRows_blockHankel_injective_aux
    {A : Matrix n n K} {B : Matrix n m K} (hAB : IsControllable A B)
    {x : ℕ → n → K} {u : ℕ → m → K} {L T : ℕ} (hL : 1 ≤ L) (hLT : L + Fintype.card n ≤ T)
    (hx : ∀ k, k + 1 < T → x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsColPersistentlyExciting u (L + Fintype.card n) (T + 1 - (L + Fintype.card n))) :
    Function.Injective
      (Matrix.fromRows
        (colBlockHankel u L (T + 1 - L)) (colBlockHankel x 1 (T + 1 - L))).vecMul := by
  classical
  let d : ℕ := Fintype.card n
  let M : ℕ := T + 1 - L
  let M' : ℕ := T + 1 - (L + d)
  have hPE_inj : Function.Injective (colBlockHankel u (L + d) M').vecMul :=
    isColPersistentlyExciting_iff_vecMul_injective.mp hPE
  have hinj_zero : ∀ w, w ᵥ*
      Matrix.fromRows (colBlockHankel u L M) (colBlockHankel x 1 M) = 0 → w = 0 := by
    intro w hw
    let η : Fin L → m → K := fun i r ↦ w (Sum.inl (i, r))
    let ξ : n → K := fun a ↦ w (Sum.inr (0, a))
    have hw_col : ∀ j : Fin M, (∑ i : Fin L, η i ⬝ᵥ u (i + j)) + ξ ⬝ᵥ x j = 0 := fun j ↦ by
      have hj := congrFun hw j
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, colBlockHankel_apply,
        Fin.sum_univ_one, Fin.val_zero, zero_add, Pi.zero_apply] at hj
      simpa [η, ξ, dotProduct, Nat.add_comm] using hj
    let α : ℕ → K := fun j ↦ A.charpoly.coeff j
    let γtilde : ℕ → m → K := fun s r ↦
      if s < d then
        ∑ j ∈ Finset.Ico (s + 1) (d + 1), α j * (ξ ᵥ* (A ^ (j - 1 - s) * B)) r
      else 0
    have hα_lead : α d = 1 := by
      change A.charpoly.coeff (Fintype.card n) = 1
      rw [← A.charpoly_natDegree_eq_dim]; exact A.charpoly_monic.leadingCoeff
    have hη_zero : η = 0 := by
      by_cases hd0 : d = 0
      · have hξ0 : ξ = 0 := by ext a; exact (Fintype.card_eq_zero_iff.mp hd0).elim a
        let w' : Fin (L + d) × m → K := fun ⟨s, r⟩ ↦ η ⟨s.1, by omega⟩ r
        have hw'_inj : w' ᵥ* colBlockHankel u (L + d) M' = 0 := by
          ext k
          have hcol := hw_col ⟨k.1, by omega⟩
          simp only [hξ0, zero_dotProduct, add_zero] at hcol
          change (∑ p : Fin (L + d) × m, w' p * u (p.1.1 + k.1) p.2) = 0
          rw [← hcol]
          change _ = ∑ i : Fin L, ∑ r : m, η i r * u (i.1 + k.1) r
          rw [← Fintype.sum_prod_type (f := fun q : Fin L × m ↦ η q.1 q.2 * u (q.1.1 + k.1) q.2)]
          let e : Fin (L + d) × m ≃ Fin L × m :=
            (finCongr (by omega : L + d = L)).prodCongr (Equiv.refl m)
          exact Fintype.sum_equiv e _ _ fun ⟨s, r⟩ ↦ by
            simp only [e, w', Equiv.prodCongr_apply, Equiv.coe_refl, Nat.add_comm]
            rfl
        have hw'_eq0 : w' = 0 := hPE_inj (by simpa using hw'_inj)
        ext i r; exact congrFun hw'_eq0 (⟨i.1, by omega⟩, r)
      · let γhat : Fin (L + d) → m → K := fun s r ↦
          ∑ i : Fin L, ∑ j : Fin (d + 1), if i.1 + j.1 = s.1 then α j.1 * η i r else 0
        let γ : Fin (L + d) × m → K := fun ⟨s, r⟩ ↦
          (if s.1 < d then γtilde s.1 r else 0) + γhat s r
        have hγ_zero : γ ᵥ* colBlockHankel u (L + d) M' = 0 := by
          ext k
          have hsum_j : ∑ j : Fin (d + 1),
              α j.1 * ((∑ i : Fin L, η i ⬝ᵥ u (i + (k.1 + j.1))) + ξ ⬝ᵥ x (k.1 + j.1)) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [hw_col ⟨k.1 + j.1, by omega⟩, mul_zero]
          have hstate := charpoly_state_dot_sum ξ hL (by omega : k.1 + d ≤ T - L) hLT hx
          have hinput : (∑ j : Fin (d + 1), α j.1 * ∑ i : Fin L, η i ⬝ᵥ u (i + (k.1 + j.1))) =
              ∑ s : Fin (L + d), γhat s ⬝ᵥ u (s.1 + k.1) := by
            calc ∑ j : Fin (d + 1), α j.1 * ∑ i : Fin L, η i ⬝ᵥ u (i + (k.1 + j.1))
                = ∑ i : Fin L, ∑ j : Fin (d + 1),
                    ∑ s : Fin (L + d), (if i.1 + j.1 = s.1 then α j.1 * (η i ⬝ᵥ u (s.1 + k.1))
                      else 0) := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  have hlt : i.1 + j.1 < L + d := by omega
                  rw [Finset.sum_eq_single ⟨i.1 + j.1, hlt⟩]
                  · simp [show (i : ℕ) + (k.1 + j.1) = i.1 + j.1 + k.1 by omega]
                  · intro s _ hs; simp [Fin.ext_iff] at hs; simp [Ne.symm hs]
                  · intro hmem; exact (hmem (Finset.mem_univ _)).elim
              _ = ∑ s : Fin (L + d), ∑ i : Fin L, ∑ j : Fin (d + 1),
                    (if i.1 + j.1 = s.1 then α j.1 * (η i ⬝ᵥ u (s.1 + k.1)) else 0) :=
                  (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
              _ = ∑ s : Fin (L + d), ∑ i : Fin L, ∑ j : Fin (d + 1),
                    ∑ r : m, (if i.1 + j.1 = s.1 then α j.1 * η i r else 0) * u (s.1 + k.1) r := by
                  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
                    Finset.sum_congr rfl fun j _ ↦ ?_
                  by_cases hcond : i.1 + j.1 = s.1
                  · simp [hcond, dotProduct, Finset.mul_sum, mul_assoc]
                  · simp [hcond]
              _ = ∑ s : Fin (L + d), γhat s ⬝ᵥ u (s.1 + k.1) := by
                  refine Finset.sum_congr rfl fun s _ ↦ ?_
                  simp only [γhat, dotProduct, Finset.sum_mul]
                  exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
          calc (γ ᵥ* colBlockHankel u (L + d) M') k
              = ∑ s : Fin (L + d),
                  ((if s.1 < d then γtilde s.1 else 0) + γhat s) ⬝ᵥ u (s.1 + k.1) := by
                simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, colBlockHankel_apply]
                refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
                by_cases hs : s.1 < d <;> simp [γ, hs, Nat.add_comm]
            _ = (∑ s : Fin (L + d), (if s.1 < d then γtilde s.1 else 0) ⬝ᵥ u (s.1 + k.1)) +
                  (∑ s : Fin (L + d), γhat s ⬝ᵥ u (s.1 + k.1)) := by
                simp only [add_dotProduct, Finset.sum_add_distrib]
            _ = (∑ j : Fin (d + 1), α j.1 * (ξ ⬝ᵥ x (k.1 + j.1))) +
                  (∑ j : Fin (d + 1), α j.1 * ∑ i : Fin L, η i ⬝ᵥ u (i + (k.1 + j.1))) := by
                rw [← sum_range_card_eq_fin_add γtilde u L d k.1, ← hstate, ← hinput]
            _ = 0 := by rw [add_comm, ← Finset.sum_add_distrib]; simpa [mul_add] using hsum_j
        have hγ0 : γ = 0 := hPE_inj (by simpa using hγ_zero)
        have hη_down : ∀ t < L, η ⟨L - 1 - t, by omega⟩ = 0 := fun t ↦ by
          induction t using Nat.strong_induction_on with
          | ind t ih =>
            intro htL
            have hs_not_lt : ¬ (L - 1 - t + d) < d := by omega
            have hγs : γhat ⟨L - 1 - t + d, by omega⟩ = 0 := by
              ext c
              simpa [γ, hs_not_lt] using congrFun hγ0 (⟨L - 1 - t + d, by omega⟩, c)
            have hγs_eq : γhat ⟨L - 1 - t + d, by omega⟩ = η ⟨L - 1 - t, by omega⟩ := by
              ext c
              simp only [γhat]
              rw [Finset.sum_eq_single ⟨L - 1 - t, by omega⟩]
              · rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
                · simp [hα_lead]
                · intro j _ hj
                  have hj_lt : j.1 < d :=
                    Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h ↦ hj (Fin.ext h))
                  simp [Nat.add_left_cancel_iff, hj_lt.ne]
                · intro hmem; exact (hmem (Finset.mem_univ _)).elim
              · intro i _ hi
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                by_cases hij : i.1 + j.1 = L - 1 - t + d
                · have hiL : i.1 < L := i.isLt
                  have hj_le : j.1 ≤ d := Nat.lt_succ_iff.mp j.isLt
                  have hine : i.1 ≠ L - 1 - t := fun h ↦ hi (Fin.ext h)
                  have hi_gt : L - 1 - t < i.1 := by
                    by_contra hle
                    have hj_eq : j.1 = d := by omega
                    exact hine (by omega)
                  have hih := ih (L - 1 - i.1) (by omega) (by omega)
                  have hi_eq : (⟨L - 1 - (L - 1 - i.1), by omega⟩ : Fin L) = i :=
                    Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt hiL))
                  have hηi0 : η i c = 0 := by simpa [hi_eq] using congrFun hih c
                  simp [hij, hηi0]
                · simp [hij]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            simpa [hγs_eq] using hγs
        ext i r
        have hiL : i.1 < L := i.isLt
        have hi_eq : (⟨L - 1 - (L - 1 - i.1), by omega⟩ : Fin L) = i :=
          Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt hiL))
        simpa [hi_eq] using congrFun (hη_down (L - 1 - i.1) (by omega)) r
    have hξ_zero : ξ = 0 := by
      by_cases hd0 : d = 0
      · ext a; exact (Fintype.card_eq_zero_iff.mp hd0).elim a
      · have hcol_ξ : ∀ j : Fin M, ξ ⬝ᵥ x j = 0 := fun j ↦ by
          simpa [hη_zero] using hw_col j
        let γ : Fin (L + d) × m → K := fun ⟨s, r⟩ ↦ if s.1 < d then γtilde s.1 r else 0
        have hγ_zero : γ ᵥ* colBlockHankel u (L + d) M' = 0 := by
          ext k
          have hsum_j : (∑ j : Fin (d + 1), α j.1 * (ξ ⬝ᵥ x (k.1 + j.1))) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [hcol_ξ ⟨k.1 + j.1, by omega⟩, mul_zero]
          have hstate := charpoly_state_dot_sum ξ hL (by omega : k.1 + d ≤ T - L) hLT hx
          calc (γ ᵥ* colBlockHankel u (L + d) M') k
              = ∑ s : Fin (L + d), (if s.1 < d then γtilde s.1 else 0) ⬝ᵥ u (s.1 + k.1) := by
                simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, colBlockHankel_apply]
                refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
                by_cases hs : s.1 < d <;> simp [γ, hs, Nat.add_comm]
            _ = ∑ s ∈ Finset.range d, γtilde s ⬝ᵥ u (k.1 + s) :=
                (sum_range_card_eq_fin_add γtilde u L d k.1).symm
            _ = 0 := by rw [← hstate, hsum_j]
        have hγ0 : γ = 0 := hPE_inj (by simpa using hγ_zero)
        have hξ_ker : ∀ l < d, ξ ᵥ* (A ^ l * B) = 0 := fun l ↦ by
          induction l using Nat.strong_induction_on with
          | ind l ih =>
            intro hl
            have hsd : d - 1 - l < d := by omega
            have hγs : γtilde (d - 1 - l) = 0 := by
              ext c
              simpa [γ, hsd] using congrFun hγ0 (⟨d - 1 - l, by omega⟩, c)
            have hsplit : Finset.Ico ((d - 1 - l) + 1) (d + 1) =
                insert d (Finset.Ico ((d - 1 - l) + 1) d) := by
              ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
            ext c
            have hc := congrFun hγs c
            simp only [γtilde, hsd, ↓reduceIte, hsplit,
              Finset.sum_insert Finset.right_notMem_Ico, Pi.zero_apply] at hc
            have htrail : ∑ j ∈ Finset.Ico ((d - 1 - l) + 1) d,
                α j * (ξ ᵥ* (A ^ (j - 1 - (d - 1 - l)) * B)) c = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                have hj_mem := Finset.mem_Ico.mp hj
                have hih := ih (j - 1 - (d - 1 - l)) (by omega) (by omega)
                rw [congrFun hih c, Pi.zero_apply, mul_zero]
            rw [htrail, add_zero, hα_lead, one_mul, show d - 1 - (d - 1 - l) = l by omega] at hc
            exact hc
        ext a
        have ha_mem : Pi.single a (1 : K) ∈ reachableSubmoduleUpTo A B d := by
          rw [isControllable_iff_reachableSubmoduleUpTo_card.mp hAB]; exact Submodule.mem_top
        obtain ⟨u_ctl, hu_ctl⟩ := mem_reachableSubmoduleUpTo_iff_exists_control.mp ha_mem
        have hdot : ξ ⬝ᵥ Pi.single a (1 : K) = 0 := by
          rw [← hu_ctl, controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add,
            dotProduct_sum]
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hld : l < d := Finset.mem_range.mp hl
          rw [Matrix.dotProduct_mulVec, hξ_ker (d - 1 - l) (by omega), zero_dotProduct]
        simpa using hdot
    ext (⟨i, r⟩ | ⟨i, a⟩)
    · exact congrFun (congrFun hη_zero i) r
    · fin_cases i; exact congrFun hξ_zero a
  exact (injective_iff_map_eq_zero (Matrix.vecMulLinear
    (Matrix.fromRows (colBlockHankel u L M) (colBlockHankel x 1 M)))).mpr hinj_zero

/-- **Full row rank of the stacked input–state Hankel matrix** (part 2 of Willems' fundamental
lemma). -/
theorem rank_fromRows_blockHankel_input_state_eq
    {A : Matrix n n K} {B : Matrix n m K} (hAB : IsControllable A B)
    {x : ℕ → n → K} {u : ℕ → m → K} {L T : ℕ} (hL : 1 ≤ L) (hLT : L + Fintype.card n ≤ T)
    (hx : ∀ k, k + 1 < T → x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsColPersistentlyExciting u (L + Fintype.card n) (T + 1 - (L + Fintype.card n))) :
    (Matrix.fromRows (colBlockHankel u L (T + 1 - L)) (colBlockHankel x 1 (T + 1 - L))).rank =
      Fintype.card ((Fin L × m) ⊕ (Fin 1 × n)) :=
  (Matrix.rank_eq_card_iff_vecMul_injective _).mpr
    (vecMul_fromRows_blockHankel_injective_aux hAB hL hLT hx hPE)

/-- **Full row rank of the stacked state–input Hankel matrix** (part 2 of Willems' fundamental
lemma, with state block on top). -/
theorem rank_fromRows_blockHankel_state_input_eq
    {A : Matrix n n K} {B : Matrix n m K} (hAB : IsControllable A B)
    {x : ℕ → n → K} {u : ℕ → m → K} {L T : ℕ} (hL : 1 ≤ L) (hLT : L + Fintype.card n ≤ T)
    (hx : ∀ k, k + 1 < T → x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsColPersistentlyExciting u (L + Fintype.card n) (T + 1 - (L + Fintype.card n))) :
    (Matrix.fromRows ((colBlockHankel x 1 (T + 1 - L)).submatrix (Prod.mk 0) id)
        (colBlockHankel u L (T + 1 - L))).rank =
      Fintype.card (n ⊕ (Fin L × m)) := by
  let M : ℕ := T + 1 - L
  let e : n ⊕ (Fin L × m) ≃ (Fin L × m) ⊕ (Fin 1 × n) :=
    { toFun := Sum.elim (fun a ↦ Sum.inr (0, a)) Sum.inl
      invFun := Sum.elim Sum.inr (fun p ↦ Sum.inl p.2)
      left_inv := fun s ↦ by rcases s with a | p <;> rfl
      right_inv := fun s ↦ by rcases s with p | ⟨i, a⟩ <;> [rfl; (fin_cases i; rfl)] }
  have hsub : (Matrix.fromRows (colBlockHankel u L M) (colBlockHankel x 1 M)).submatrix e
      (Equiv.refl (Fin M)) =
      Matrix.fromRows ((colBlockHankel x 1 M).submatrix (Prod.mk 0) id) (colBlockHankel u L M) := by
    ext (a | p) j <;> simp [e]
  rw [← hsub, Matrix.rank_submatrix, rank_fromRows_blockHankel_input_state_eq hAB hL hLT hx hPE,
    Fintype.card_congr e]

/-- Surjectivity of `mulVec` for the stacked input–state Hankel matrix. -/
theorem mulVec_fromRows_blockHankel_surjective
    {A : Matrix n n K} {B : Matrix n m K} (hAB : IsControllable A B)
    {x : ℕ → n → K} {u : ℕ → m → K} {L T : ℕ} (hL : 1 ≤ L) (hLT : L + Fintype.card n ≤ T)
    (hx : ∀ k, k + 1 < T → x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsColPersistentlyExciting u (L + Fintype.card n) (T + 1 - (L + Fintype.card n))) :
    Function.Surjective
      (Matrix.fromRows (colBlockHankel u L (T + 1 - L)) (colBlockHankel x 1 (T + 1 - L))).mulVec :=
  Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (rank_fromRows_blockHankel_input_state_eq hAB hL hLT hx hPE)

/-- Right-inverse Moore–Penrose identity `H * H.pinv = 1` over any star-ordered field. -/
theorem fromRows_blockHankel_mul_pinv {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [DecidableEq m]
    {A : Matrix n n R} {B : Matrix n m R} (hAB : IsControllable A B)
    {x : ℕ → n → R} {u : ℕ → m → R} {L T : ℕ} (hL : 1 ≤ L) (hLT : L + Fintype.card n ≤ T)
    (hx : ∀ k, k + 1 < T → x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsColPersistentlyExciting u (L + Fintype.card n) (T + 1 - (L + Fintype.card n))) :
    let H := Matrix.fromRows (colBlockHankel u L (T + 1 - L)) (colBlockHankel x 1 (T + 1 - L))
    H * H.pinv = 1 := by
  intro H
  have hinj : Function.Injective H.vecMul :=
    vecMul_fromRows_blockHankel_injective_aux hAB hL hLT hx hPE
  have hunit : IsUnit (H * Hᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective H).mpr hinj
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- **Willems' Fundamental Lemma** (part 3): `(uBar, yBar) ∈ seqLtiBehavior A B C D L` if and only
if there exists `g` such that `H_L(u) *ᵥ g = uBar` and `H_L(y) *ᵥ g = yBar`. -/
theorem seq_willems_fundamental_lemma {A : Matrix n n K} {B : Matrix n m K}
    {C : Matrix p n K} {D : Matrix p m K} (hAB : IsControllable A B)
    {x : ℕ → n → K} {u : ℕ → m → K} {y : ℕ → p → K} {L T : ℕ}
    (hL : 1 ≤ L) (hLT : L + Fintype.card n ≤ T)
    (htraj : IsLtiTrajectory A B C D x u y T)
    (hPE : IsColPersistentlyExciting u (L + Fintype.card n) (T + 1 - (L + Fintype.card n)))
    (uBar : Fin L × m → K) (yBar : Fin L × p → K) :
    (uBar, yBar) ∈ seqLtiBehavior A B C D L ↔
      ∃ g : Fin (T + 1 - L) → K,
        colBlockHankel u L (T + 1 - L) *ᵥ g = uBar ∧
          colBlockHankel y L (T + 1 - L) *ᵥ g = yBar := by
  constructor
  · intro hmem
    obtain ⟨x₀, hy⟩ :=
      (mem_seqLtiBehavior_iff_eq_extendedObservability_add_ltiToeplitz
        A B C D L uBar yBar).mp hmem
    obtain ⟨g, hg⟩ :=
      mulVec_fromRows_blockHankel_surjective hAB hL hLT htraj.1 hPE
        (Sum.elim uBar (fun q ↦ x₀ q.2))
    have hu_g : colBlockHankel u L (T + 1 - L) *ᵥ g = uBar := by
      ext q; simpa using congrFun hg (Sum.inl q)
    have hx_g : (colBlockHankel x 1 (T + 1 - L)).submatrix (Prod.mk 0) id *ᵥ g = x₀ := by
      ext a; simpa [Matrix.mulVec, dotProduct] using congrFun hg (Sum.inr (0, a))
    refine ⟨g, hu_g, ?_⟩
    rw [colBlockHankel_output_eq_extendedObservability_add_ltiToeplitz htraj (by omega),
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx_g, hu_g, hy]
  · rintro ⟨g, rfl, rfl⟩
    exact colBlockHankel_mulVec_mem_ltiBehavior htraj (by omega) g

/-- **Observable I/O Hankel rank identity** (part 4 of Willems' fundamental lemma). -/
theorem rank_fromRows_blockHankel_io_eq
    {A : Matrix n n K} {B : Matrix n m K} {C : Matrix p n K} {D : Matrix p m K}
    (hAB : IsControllable A B) (hAC : IsObservable A C)
    {x : ℕ → n → K} {u : ℕ → m → K} {y : ℕ → p → K} {L T : ℕ}
    (hL : 1 ≤ L) (hnL : Fintype.card n ≤ L) (hLT : L + Fintype.card n ≤ T)
    (htraj : IsLtiTrajectory A B C D x u y T)
    (hPE : IsColPersistentlyExciting u (L + Fintype.card n) (T + 1 - (L + Fintype.card n))) :
    (Matrix.fromRows (colBlockHankel u L (T + 1 - L)) (colBlockHankel y L (T + 1 - L))).rank =
      Fintype.card n + Fintype.card m * L := by
  classical
  let M : ℕ := T + 1 - L
  let X0 : Matrix n (Fin M) K := (colBlockHankel x 1 M).submatrix (Prod.mk 0) id
  let Mblk : Matrix ((Fin L × m) ⊕ (Fin L × p)) ((Fin L × m) ⊕ n) K :=
    Matrix.fromBlocks 1 0 (ltiToeplitzMatrix A B C D L) (extendedObservabilityMatrix A C L)
  let Hxu : Matrix ((Fin L × m) ⊕ n) (Fin M) K := Matrix.fromRows (colBlockHankel u L M) X0
  have hfac : Matrix.fromRows (colBlockHankel u L M) (colBlockHankel y L M) = Mblk * Hxu := by
    rw [Matrix.fromBlocks_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    congr 1
    rw [colBlockHankel_output_eq_extendedObservability_add_ltiToeplitz htraj (by omega), add_comm]
  have hMblk_inj : Function.Injective Mblk.mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have htop : (fun q ↦ v (Sum.inl q)) = 0 := by
      ext q; simpa [Mblk, Matrix.fromBlocks_mulVec] using congrFun hv (Sum.inl q)
    have hbot : extendedObservabilityMatrix A C L *ᵥ (fun a ↦ v (Sum.inr a)) = 0 := by
      ext q
      have hq := congrFun hv (Sum.inr q)
      simp only [Mblk, Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.zero_apply] at hq
      change (ltiToeplitzMatrix A B C D L *ᵥ (fun q ↦ v (Sum.inl q))) q +
        (extendedObservabilityMatrix A C L *ᵥ (fun a ↦ v (Sum.inr a))) q = 0 at hq
      rw [htop, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at hq
      exact hq
    have hmem : (fun a ↦ v (Sum.inr a)) ∈ unobservableSubmoduleUpTo A C L := by
      rw [← ker_extendedObservabilityMatrix_eq_unobservableSubmoduleUpTo, LinearMap.mem_ker]
      exact hbot
    rw [unobservableSubmoduleUpTo_eq_of_card_le hnL, hAC] at hmem
    have hv_r : (fun a ↦ v (Sum.inr a)) = 0 := hmem
    ext (q | a) <;> [exact congrFun htop q; exact congrFun hv_r a]
  have hMblk_rank : Mblk.rank = Fintype.card ((Fin L × m) ⊕ n) :=
    (Matrix.rank_eq_card_iff_mulVec_injective Mblk).mpr hMblk_inj
  have hHxu_rank : Hxu.rank = Fintype.card ((Fin L × m) ⊕ n) := by
    let e : (Fin L × m) ⊕ n ≃ n ⊕ (Fin L × m) := Equiv.sumComm _ _
    have hsub :
        (Matrix.fromRows X0 (colBlockHankel u L M)).submatrix e (Equiv.refl (Fin M)) = Hxu := by
      ext (q | a) j <;> simp [Hxu, e]
    rw [← hsub, Matrix.rank_submatrix,
      rank_fromRows_blockHankel_state_input_eq hAB hL hLT htraj.1 hPE]
    simp [Fintype.card_sum, add_comm]
  have hHxu_surj : Function.Surjective Hxu.mulVecLin :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hHxu_rank
  rw [hfac, Matrix.rank, Matrix.mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top Mblk.mulVecLin (LinearMap.range_eq_top.mpr hHxu_surj),
    ← Matrix.rank, hMblk_rank, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

end FullRowRankAndParametrization

end WillemsFundamentalLemma

/-! ### 2. Markovsky–Rapisarda state uniqueness and data-driven simulation -/

section MarkovskyRapisarda

section StateUniqueness

variable {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m]

/-- **Markovsky–Rapisarda state uniqueness** over any commutative ring. -/
theorem eq_state_of_isLtiTrajectory_of_isObservable
    {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R} {D : Matrix p m R}
    (hobs : IsObservable A C) {T_ini : ℕ} (hT : Fintype.card n ≤ T_ini)
    {x₁ x₂ : ℕ → n → R} {u₁ u₂ : ℕ → m → R} {y₁ y₂ : ℕ → p → R}
    (hx₁ : ∀ k < T_ini, x₁ (k + 1) = A *ᵥ x₁ k + B *ᵥ u₁ k)
    (hy₁ : ∀ k < T_ini, y₁ k = seqLtiOutput C D x₁ u₁ k)
    (hx₂ : ∀ k < T_ini, x₂ (k + 1) = A *ᵥ x₂ k + B *ᵥ u₂ k)
    (hy₂ : ∀ k < T_ini, y₂ k = seqLtiOutput C D x₂ u₂ k)
    (hu : ∀ k < T_ini, u₁ k = u₂ k) (hy : ∀ k < T_ini, y₁ k = y₂ k) :
    x₁ 0 = x₂ 0 ∧ ∀ k ≤ T_ini, x₁ k = x₂ k := by
  have hstep : ∀ k ≤ T_ini, x₁ k - x₂ k = (A ^ k) *ᵥ (x₁ 0 - x₂ 0) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hx₁ k hk, hx₂ k hk, hu k hk, add_sub_add_right_eq_sub, ← mulVec_sub,
        ih (Nat.le_of_succ_le hk), mulVec_mulVec, ← pow_succ']
  have hker : x₁ 0 - x₂ 0 ∈ unobservableSubmoduleUpTo A C T_ini := by
    rw [mem_unobservableSubmoduleUpTo_iff]
    intro k hk
    rw [← mulVec_mulVec, ← hstep k hk.le]
    have hyk := hy k hk
    rw [hy₁ k hk, hy₂ k hk, seqLtiOutput_apply, seqLtiOutput_apply, hu k hk] at hyk
    rw [mulVec_sub, sub_eq_zero]
    exact add_right_cancel hyk
  rw [unobservableSubmoduleUpTo_eq_of_card_le hT, hobs] at hker
  have hx0 : x₁ 0 = x₂ 0 := sub_eq_zero.mp hker
  refine ⟨hx0, fun k hk ↦ ?_⟩
  have hdiff := hstep k hk
  rw [hx0, sub_self, mulVec_zero, sub_eq_zero] at hdiff
  exact hdiff

/-- Zero-I/O state annihilation over an observable `|n|`-step window. -/
theorem zero_state_of_zero_io_of_isObservable
    {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R} {D : Matrix p m R}
    (hobs : IsObservable A C) {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R}
    (hx : ∀ k < Fintype.card n, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hy : ∀ k < Fintype.card n, y k = seqLtiOutput C D x u k)
    (hu0 : ∀ k < Fintype.card n, u k = 0) (hy0 : ∀ k < Fintype.card n, y k = 0) :
    x 0 = 0 ∧ x (Fintype.card n) = 0 := by
  obtain ⟨h0, hle⟩ := eq_state_of_isLtiTrajectory_of_isObservable
    (x₁ := x) (x₂ := 0) (u₁ := u) (u₂ := 0) (y₁ := y) (y₂ := 0) hobs le_rfl
    hx hy (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hu0 hy0
  exact ⟨h0, hle (Fintype.card n) le_rfl⟩

/-- Explicit `ℝ` Gramian-left-inverse initial and terminal state recovery over an observable
`|n|`-step I/O window. -/
theorem state_zero_eq_observabilityGramianLeftInv_of_isObservable [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    (hobs : IsObservable A C) {x : ℕ → n → ℝ} {u : ℕ → m → ℝ} {y : ℕ → p → ℝ}
    (hx : ∀ k < Fintype.card n, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hy : ∀ k < Fintype.card n, y k = seqLtiOutput C D x u k) :
    x 0 = initStateEstimator A B C D (observabilityGramianLeftInv A C)
        (stackedWindow u 0 (Fintype.card n)) (stackedWindow y 0 (Fintype.card n)) ∧
      x (Fintype.card n) = termStateEstimator A B C D (observabilityGramianLeftInv A C)
        (stackedWindow u 0 (Fintype.card n)) (stackedWindow y 0 (Fintype.card n)) := by
  have hleft := observabilityGramianLeftInv_mul_extendedObservabilityMatrix hobs
  have htraj : IsLtiTrajectory A B C D x u y (Fintype.card n) :=
    ⟨fun k hk ↦ hx k (by omega), hy⟩
  exact ⟨(initStateEstimator_exact hleft htraj).symm,
    (termStateEstimator_exact hleft hx hy).symm⟩

end StateUniqueness

section DataDrivenSimulation

variable {K n m p : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m]

/-- **Existence of Hankel data-driven simulation multipliers** (part 2a of Markovsky–Rapisarda). -/
theorem exists_hankel_simulation_multiplier
    {A : Matrix n n K} {B : Matrix n m K} {C : Matrix p n K} {D : Matrix p m K}
    (hAB : IsControllable A B)
    {x : ℕ → n → K} {u : ℕ → m → K} {y : ℕ → p → K} {T_ini L_f T : ℕ}
    (hLf : 1 ≤ L_f) (hLT : T_ini + L_f + Fintype.card n ≤ T)
    (htraj : IsLtiTrajectory A B C D x u y T)
    (hPE : IsColPersistentlyExciting u (T_ini + L_f + Fintype.card n)
      (T + 1 - (T_ini + L_f + Fintype.card n)))
    {uIni : Fin T_ini × m → K} {yIni : Fin T_ini × p → K}
    (hini : (uIni, yIni) ∈ seqLtiBehavior A B C D T_ini) (uF : Fin L_f × m → K) :
    let L := T_ini + L_f
    let M := T + 1 - L
    ∃ g : Fin M → K,
      (∀ i : Fin T_ini, ∀ r : m, (colBlockHankel u L M *ᵥ g) (Fin.castAdd L_f i, r) = uIni (i, r)) ∧
      (∀ i : Fin T_ini, ∀ r : p, (colBlockHankel y L M *ᵥ g) (Fin.castAdd L_f i, r) = yIni (i, r)) ∧
      (∀ j : Fin L_f, ∀ r : m,
        (colBlockHankel u L M *ᵥ g) (Fin.natAdd T_ini j, r) = uF (j, r)) := by
  intro L M
  obtain ⟨x₀, hyIni⟩ :=
    (mem_seqLtiBehavior_iff_eq_extendedObservability_add_ltiToeplitz
      A B C D T_ini uIni yIni).mp hini
  let uBar : Fin L × m → K := fun q ↦ Sum.elim uIni uF ((blockRowEquiv T_ini L_f m).symm q)
  have huBar_inl : ∀ i : Fin T_ini, ∀ r : m, uBar (Fin.castAdd L_f i, r) = uIni (i, r) := by
    intro i r; dsimp only [uBar]
    rw [← blockRowEquiv_inl T_ini L_f m i r, Equiv.symm_apply_apply, Sum.elim_inl]
  have huBar_inr : ∀ j : Fin L_f, ∀ r : m, uBar (Fin.natAdd T_ini j, r) = uF (j, r) := by
    intro j r; dsimp only [uBar]
    rw [← blockRowEquiv_inr T_ini L_f m j r, Equiv.symm_apply_apply, Sum.elim_inr]
  let xBar := controlTrajectory A B x₀ (windowExtend uBar)
  let yFull := seqLtiOutput C D xBar (windowExtend uBar)
  let yBar : Fin L × p → K := stackedWindow yFull 0 L
  have htrajL : IsLtiTrajectory A B C D xBar (windowExtend uBar) yFull L :=
    ⟨fun k _ ↦ controlTrajectory_succ A B x₀ (windowExtend uBar) k, fun k _ ↦ rfl⟩
  have hmemL : (uBar, yBar) ∈ seqLtiBehavior A B C D L :=
    ⟨xBar, windowExtend uBar, yFull, htrajL, stackedWindow_windowExtend uBar, rfl⟩
  obtain ⟨g, hu_g, hy_g⟩ :=
    (seq_willems_fundamental_lemma hAB (by omega : 1 ≤ L) hLT htraj hPE uBar yBar).mp hmemL
  refine ⟨g, fun i r ↦ (congrFun hu_g _).trans (huBar_inl i r), fun i r ↦ ?_,
    fun j r ↦ (congrFun hu_g _).trans (huBar_inr j r)⟩
  have htraj_ini : IsLtiTrajectory A B C D xBar (windowExtend uBar) yFull T_ini :=
    htrajL.mono (by omega)
  have hstacked_u : stackedWindow (windowExtend uBar) 0 T_ini = uIni := by
    ext ⟨i', r'⟩
    have hcast : (⟨i'.1, by omega⟩ : Fin L) = Fin.castAdd L_f i' := Fin.ext rfl
    rw [stackedWindow_apply, zero_add, windowExtend_apply]
    split_ifs
    · rw [hcast]; exact huBar_inl i' r'
    · omega
  have hyIni_eq : stackedWindow yFull 0 T_ini = yIni := by
    rw [stackedWindow_output_eq_extendedObservability_add_ltiToeplitz htraj_ini, hstacked_u]
    exact hyIni.symm
  have hq := congrFun hy_g (Fin.castAdd L_f i, r)
  have hq' := congrFun hyIni_eq (i, r)
  simpa [yBar, stackedWindow_apply] using hq.trans hq'

/-- **Uniqueness of Hankel data-driven simulation** (part 2b of Markovsky–Rapisarda). -/
theorem hankel_simulation_unique_output
    {A : Matrix n n K} {B : Matrix n m K} {C : Matrix p n K} {D : Matrix p m K}
    (hobs : IsObservable A C)
    {x : ℕ → n → K} {u : ℕ → m → K} {y : ℕ → p → K} {T_ini L_f T : ℕ}
    (hnT : Fintype.card n ≤ T_ini) (hLf : 1 ≤ L_f) (hLT : T_ini + L_f ≤ T)
    (htraj : IsLtiTrajectory A B C D x u y T)
    {uIni : Fin T_ini × m → K} {yIni : Fin T_ini × p → K} {uF : Fin L_f × m → K}
    {g₁ g₂ : Fin (T + 1 - (T_ini + L_f)) → K}
    (hu₁ : ∀ i : Fin T_ini, ∀ r : m,
      (colBlockHankel u (T_ini + L_f) (T + 1 - (T_ini + L_f)) *ᵥ g₁) (Fin.castAdd L_f i, r) =
        uIni (i, r))
    (hy₁ : ∀ i : Fin T_ini, ∀ r : p,
      (colBlockHankel y (T_ini + L_f) (T + 1 - (T_ini + L_f)) *ᵥ g₁) (Fin.castAdd L_f i, r) =
        yIni (i, r))
    (hf₁ : ∀ j : Fin L_f, ∀ r : m,
      (colBlockHankel u (T_ini + L_f) (T + 1 - (T_ini + L_f)) *ᵥ g₁) (Fin.natAdd T_ini j, r) =
        uF (j, r))
    (hu₂ : ∀ i : Fin T_ini, ∀ r : m,
      (colBlockHankel u (T_ini + L_f) (T + 1 - (T_ini + L_f)) *ᵥ g₂) (Fin.castAdd L_f i, r) =
        uIni (i, r))
    (hy₂ : ∀ i : Fin T_ini, ∀ r : p,
      (colBlockHankel y (T_ini + L_f) (T + 1 - (T_ini + L_f)) *ᵥ g₂) (Fin.castAdd L_f i, r) =
        yIni (i, r))
    (hf₂ : ∀ j : Fin L_f, ∀ r : m,
      (colBlockHankel u (T_ini + L_f) (T + 1 - (T_ini + L_f)) *ᵥ g₂) (Fin.natAdd T_ini j, r) =
        uF (j, r)) :
    let L := T_ini + L_f
    let M := T + 1 - L
    let xStar : n → K := ∑ j : Fin M, g₁ j • x (j.1 + T_ini)
    (∑ j : Fin M, g₁ j • x j.1) = (∑ j : Fin M, g₂ j • x j.1) ∧
      xStar = (∑ j : Fin M, g₂ j • x (j.1 + T_ini)) ∧
      (∀ j : Fin L_f, ∀ r : p,
        (colBlockHankel y L M *ᵥ g₁) (Fin.natAdd T_ini j, r) =
          (colBlockHankel y L M *ᵥ g₂) (Fin.natAdd T_ini j, r) ∧
        (colBlockHankel y L M *ᵥ g₁) (Fin.natAdd T_ini j, r) =
          (extendedObservabilityMatrix A C L_f *ᵥ xStar +
            ltiToeplitzMatrix A B C D L_f *ᵥ uF) (j, r)) := by
  intro L M xStar
  let X1 : ℕ → n → K := ∑ j : Fin M, g₁ j • fun k ↦ x (j.1 + k)
  let U1 : ℕ → m → K := ∑ j : Fin M, g₁ j • fun k ↦ u (j.1 + k)
  let Y1 : ℕ → p → K := ∑ j : Fin M, g₁ j • fun k ↦ y (j.1 + k)
  let X2 : ℕ → n → K := ∑ j : Fin M, g₂ j • fun k ↦ x (j.1 + k)
  let U2 : ℕ → m → K := ∑ j : Fin M, g₂ j • fun k ↦ u (j.1 + k)
  let Y2 : ℕ → p → K := ∑ j : Fin M, g₂ j • fun k ↦ y (j.1 + k)
  have h1 : IsLtiTrajectory A B C D X1 U1 Y1 L :=
    isLtiTrajectory_sum Finset.univ g₁
      (fun j k ↦ x (j.1 + k)) (fun j k ↦ u (j.1 + k)) (fun j k ↦ y (j.1 + k))
      fun j _ ↦ htraj.shift (by omega)
  have h2 : IsLtiTrajectory A B C D X2 U2 Y2 L :=
    isLtiTrajectory_sum Finset.univ g₂
      (fun j k ↦ x (j.1 + k)) (fun j k ↦ u (j.1 + k)) (fun j k ↦ y (j.1 + k))
      fun j _ ↦ htraj.shift (by omega)
  have hU_eq : ∀ g : Fin M → K, ∀ k : Fin L, ∀ r : m,
      (∑ j : Fin M, g j • fun t ↦ u (j.1 + t)) k.1 r =
        (colBlockHankel u L M *ᵥ g) (k, r) := fun g k r ↦ by
    simp [Finset.sum_apply, colBlockHankel_mulVec_apply, mul_comm, Nat.add_comm]
  have hY_eq : ∀ g : Fin M → K, ∀ k : Fin L, ∀ r : p,
      (∑ j : Fin M, g j • fun t ↦ y (j.1 + t)) k.1 r =
        (colBlockHankel y L M *ᵥ g) (k, r) := fun g k r ↦ by
    simp [Finset.sum_apply, colBlockHankel_mulVec_apply, mul_comm, Nat.add_comm]
  have huniq := eq_state_of_isLtiTrajectory_of_isObservable hobs hnT
    (fun k hk ↦ h1.1 k (by omega)) (fun k hk ↦ h1.2 k (by omega))
    (fun k hk ↦ h2.1 k (by omega)) (fun k hk ↦ h2.2 k (by omega))
    (fun k hk ↦ by
      ext r
      have hcast : (⟨k, by omega⟩ : Fin L) = Fin.castAdd L_f ⟨k, hk⟩ := Fin.ext rfl
      have h1k := hU_eq g₁ ⟨k, by omega⟩ r; have h2k := hU_eq g₂ ⟨k, by omega⟩ r
      rw [hcast] at h1k h2k
      exact h1k.trans ((hu₁ ⟨k, hk⟩ r).trans (hu₂ ⟨k, hk⟩ r).symm |>.trans h2k.symm))
    (fun k hk ↦ by
      ext r
      have hcast : (⟨k, by omega⟩ : Fin L) = Fin.castAdd L_f ⟨k, hk⟩ := Fin.ext rfl
      have h1k := hY_eq g₁ ⟨k, by omega⟩ r; have h2k := hY_eq g₂ ⟨k, by omega⟩ r
      rw [hcast] at h1k h2k
      exact h1k.trans ((hy₁ ⟨k, hk⟩ r).trans (hy₂ ⟨k, hk⟩ r).symm |>.trans h2k.symm))
  have hx0 : (∑ j : Fin M, g₁ j • x j.1) = ∑ j : Fin M, g₂ j • x j.1 := by
    simpa [X1, X2, Finset.sum_apply] using huniq.1
  have hxT : xStar = ∑ j : Fin M, g₂ j • x (j.1 + T_ini) := by
    simpa [xStar, X1, X2, Finset.sum_apply] using huniq.2 T_ini le_rfl
  have hfut1 := h1.shift (a := T_ini) (L := L_f) (by omega)
  have hfut2 := h2.shift (a := T_ini) (L := L_f) (by omega)
  have hU1_fut : stackedWindow (fun k ↦ U1 (T_ini + k)) 0 L_f = uF := by
    ext ⟨j, r⟩
    rw [stackedWindow_apply, zero_add, ← Fin.val_natAdd T_ini j]
    exact (hU_eq g₁ (Fin.natAdd T_ini j) r).trans (hf₁ j r)
  have hU2_fut : stackedWindow (fun k ↦ U2 (T_ini + k)) 0 L_f = uF := by
    ext ⟨j, r⟩
    rw [stackedWindow_apply, zero_add, ← Fin.val_natAdd T_ini j]
    exact (hU_eq g₂ (Fin.natAdd T_ini j) r).trans (hf₂ j r)
  have hY1_fut : stackedWindow (fun k ↦ Y1 (T_ini + k)) 0 L_f =
      extendedObservabilityMatrix A C L_f *ᵥ xStar + ltiToeplitzMatrix A B C D L_f *ᵥ uF := by
    rw [stackedWindow_output_eq_extendedObservability_add_ltiToeplitz hfut1, hU1_fut]
    congr 2; ext a; simp [xStar, X1, Finset.sum_apply, Nat.add_comm]
  have hY2_fut : stackedWindow (fun k ↦ Y2 (T_ini + k)) 0 L_f =
      extendedObservabilityMatrix A C L_f *ᵥ xStar + ltiToeplitzMatrix A B C D L_f *ᵥ uF := by
    rw [stackedWindow_output_eq_extendedObservability_add_ltiToeplitz hfut2, hU2_fut, hxT]
    congr 2; ext a; simp [X2, Finset.sum_apply, Nat.add_comm]
  refine ⟨hx0, hxT, fun j r ↦ ?_⟩
  have h1j : (colBlockHankel y L M *ᵥ g₁) (Fin.natAdd T_ini j, r) =
      (extendedObservabilityMatrix A C L_f *ᵥ xStar +
        ltiToeplitzMatrix A B C D L_f *ᵥ uF) (j, r) := by
    have hq := congrFun hY1_fut (j, r)
    rw [stackedWindow_apply, zero_add, ← Fin.val_natAdd T_ini j] at hq
    exact (hY_eq g₁ (Fin.natAdd T_ini j) r).symm.trans hq
  have h2j : (colBlockHankel y L M *ᵥ g₂) (Fin.natAdd T_ini j, r) =
      (extendedObservabilityMatrix A C L_f *ᵥ xStar +
        ltiToeplitzMatrix A B C D L_f *ᵥ uF) (j, r) := by
    have hq := congrFun hY2_fut (j, r)
    rw [stackedWindow_apply, zero_add, ← Fin.val_natAdd T_ini j] at hq
    exact (hY_eq g₂ (Fin.natAdd T_ini j) r).symm.trans hq
  exact ⟨h1j.trans h2j.symm, h1j⟩

end DataDrivenSimulation

end MarkovskyRapisarda

end Matrix
