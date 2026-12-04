module

public import PaperLib.NumberTheory.ModularForms.LevelHurwitzNumber
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.NonElliptic

import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.Divisors

/-!
# Modular-Zero-Weighted Popa–Zagier Elliptic and Non-Elliptic Fiber Sums

This module evaluates the `projLineQuadZeros N`-weighted Popa–Zagier trace-determinant fiber sums
$$\sum_{\substack{\mathrm{tr}\, M = t \\ \det M = n}} \mathrm{weight}(M)\, \Phi_N(Q_M)$$
needed for the Pașol–Popa trace formula on $\Gamma_0(N)$:

* **Identity-translation invariance** (`finsum_weight_mul_projLineQuadZeros_add_two`): for $n > 0$,
  translating $M \mapsto M + 1$ preserves the weighted sum over `traceDetFiber (Fin 2) t n`.
* **Elliptic fibers**
  (`finsum_weight_mul_projLineQuadZeros_eq_neg_twelve_mul_levelHurwitzClassNumber`):
  for $t^2 - 4n = -D < 0$, the weighted sum equals $-12 H_N^*(D)$.
* **Non-elliptic fibers at odd prime determinant**
  (`finsum_weight_mul_projLineQuadZeros_prime_eq_zero_of_ne`,
  `finsum_weight_mul_projLineQuadZeros_four_prime_succ`,
  `finsum_weight_mul_projLineQuadZeros_eight_prime_succ`): for an odd prime $p$ and $4p \le t^2$,
  every fiber with $t \ne p + 1$ vanishes, while at $t = p + 1$ the fiber sums to $36(p - 1)$ for
  $N = 4$ and $48(p - 1)$ for $N = 8$.
-/

public section

open Finset Matrix ModularGroup TauCeti
open scoped MatrixGroups

namespace ModularForm

/-! ### Explicit Enumeration of `ProjLineZMod 8` -/

private def projLineEightPair : ZMod 8 ⊕ Fin 4 → AdmissiblePair 8
  | Sum.inl y => ⟨(1, y), ⟨1, 0, by ring⟩⟩
  | Sum.inr k => ⟨(2 * (k.val : ZMod 8), 1), ⟨0, 1, by ring⟩⟩

private lemma zmod8_not_isUnit_cases {x : ZMod 8} (hx : ¬ IsUnit x) :
    x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 := by
  revert hx; decide +revert

/-- Explicit 12-element parametrization `(ZMod 8 ⊕ Fin 4) ≃ ProjLineZMod 8` sending `inl y` to
`[1 : y]` and `inr k` (`k < 4`) to `[2k : 1]`. -/
noncomputable def projLineEightEquiv : (ZMod 8 ⊕ Fin 4) ≃ ProjLineZMod 8 := by
  refine Equiv.ofBijective (fun s ↦ ProjLineZMod.mk (projLineEightPair s)) ⟨?_, ?_⟩
  · rintro (y₁ | k₁) (y₂ | k₂) h <;> rw [ProjLineZMod.mk_eq_mk_iff] at h
    · obtain ⟨u, hu⟩ := h
      have hu1 : (u : ZMod 8) * 1 = 1 :=
        congrArg (fun p : AdmissiblePair 8 ↦ p.1.1) hu
      have hy : (u : ZMod 8) * y₂ = y₁ :=
        congrArg (fun p : AdmissiblePair 8 ↦ p.1.2) hu
      rw [mul_one] at hu1
      rw [hu1, one_mul] at hy
      exact congrArg Sum.inl hy.symm
    · obtain ⟨u, hu⟩ := h
      have hx : (u : ZMod 8) * (2 * (k₂.val : ZMod 8)) = 1 :=
        congrArg (fun p : AdmissiblePair 8 ↦ p.1.1) hu
      have h4 := congrArg (fun z : ZMod 8 ↦ 4 * z) hx
      have h8 : (8 : ZMod 8) = 0 := by decide
      have h0 : (4 : ZMod 8) * ((u : ZMod 8) * (2 * (k₂.val : ZMod 8))) = 0 := by
        calc (4 : ZMod 8) * ((u : ZMod 8) * (2 * (k₂.val : ZMod 8)))
            = (8 : ZMod 8) * ((u : ZMod 8) * (k₂.val : ZMod 8)) := by ring
          _ = 0 := by rw [h8, zero_mul]
      rw [h0] at h4
      exact absurd h4 (by decide)
    · obtain ⟨u, hu⟩ := h
      have hx : (u : ZMod 8) * 1 = 2 * (k₁.val : ZMod 8) :=
        congrArg (fun p : AdmissiblePair 8 ↦ p.1.1) hu
      rw [mul_one] at hx
      have h8 : (8 : ZMod 8) = 0 := by decide
      have h4 : (4 : ZMod 8) * 1 = 0 := by
        calc (4 : ZMod 8) * 1 = (4 : ZMod 8) * ((u : ZMod 8) * (↑u⁻¹ : ZMod 8)) := by
              rw [u.mul_inv]
          _ = (8 : ZMod 8) * ((k₁.val : ZMod 8) * (↑u⁻¹ : ZMod 8)) := by rw [hx]; ring
          _ = 0 := by rw [h8, zero_mul]
      exact absurd h4 (by decide)
    · obtain ⟨u, hu⟩ := h
      have hu1 : (u : ZMod 8) * 1 = 1 :=
        congrArg (fun p : AdmissiblePair 8 ↦ p.1.2) hu
      have hx : (u : ZMod 8) * (2 * (k₂.val : ZMod 8)) = 2 * (k₁.val : ZMod 8) :=
        congrArg (fun p : AdmissiblePair 8 ↦ p.1.1) hu
      rw [mul_one] at hu1
      rw [hu1, one_mul] at hx
      congr 1
      revert hx; fin_cases k₁ <;> fin_cases k₂ <;> decide +revert
  · intro L
    induction L using Quotient.inductionOn' with | h v =>
    rw [← ProjLineZMod.mk_def]
    by_cases hx : IsUnit v.1.1
    · let u := hx.unit
      refine ⟨Sum.inl ((↑u⁻¹ : ZMod 8) * v.1.2), ProjLineZMod.mk_eq_mk_iff.mpr ⟨u⁻¹, ?_⟩⟩
      apply Subtype.ext; apply Prod.ext
      · exact u.inv_mul
      · rfl
    · obtain ⟨a, b, hab⟩ := v.2
      have hy : IsUnit v.1.2 := by
        by_contra hy
        have h4 := congrArg (fun z : ZMod 8 ↦ 4 * z) hab
        have hx0 : (4 : ZMod 8) * v.1.1 = 0 := by
          rcases zmod8_not_isUnit_cases hx with h | h | h | h <;> (rw [h]; decide)
        have hy0 : (4 : ZMod 8) * v.1.2 = 0 := by
          rcases zmod8_not_isUnit_cases hy with h | h | h | h <;> (rw [h]; decide)
        have h0 : (4 : ZMod 8) * (a * v.1.1 + b * v.1.2) = 0 := by
          calc (4 : ZMod 8) * (a * v.1.1 + b * v.1.2)
              = a * ((4 : ZMod 8) * v.1.1) + b * ((4 : ZMod 8) * v.1.2) := by ring
            _ = 0 := by rw [hx0, hy0]; ring
        rw [h0] at h4
        exact absurd h4 (by decide)
      let u := hy.unit
      have hnu : ¬ IsUnit ((↑u⁻¹ : ZMod 8) * v.1.1) := fun h ↦
        hx (by
          have heq : v.1.1 = (u : ZMod 8) * ((↑u⁻¹ : ZMod 8) * v.1.1) := by
            rw [← mul_assoc, u.mul_inv, one_mul]
          rw [heq]; exact u.isUnit.mul h)
      obtain ⟨k, hk⟩ : ∃ k : Fin 4, 2 * (k.val : ZMod 8) = (↑u⁻¹ : ZMod 8) * v.1.1 := by
        rcases zmod8_not_isUnit_cases hnu with h | h | h | h
        · exact ⟨0, by rw [h]; decide⟩
        · exact ⟨1, by rw [h]; decide⟩
        · exact ⟨2, by rw [h]; decide⟩
        · exact ⟨3, by rw [h]; decide⟩
      refine ⟨Sum.inr k, ProjLineZMod.mk_eq_mk_iff.mpr ⟨u⁻¹, ?_⟩⟩
      apply Subtype.ext; apply Prod.ext
      · exact hk.symm
      · exact u.inv_mul

@[simp]
theorem card_projLineZMod_eight : Fintype.card (ProjLineZMod 8) = 12 := by
  rw [← Fintype.card_congr projLineEightEquiv]
  decide

/-- Computable Boolean test for quadratic vanishing modulo `8` on `ZMod 8 ⊕ Fin 4`. -/
@[expose]
def quadZeroEightBool (f : BinaryQuadraticForm ℤ) : ZMod 8 ⊕ Fin 4 → Bool
  | Sum.inl y => decide ((f.a : ZMod 8) + (f.b : ZMod 8) * y + (f.c : ZMod 8) * y ^ 2 = 0)
  | Sum.inr k =>
      decide ((f.a : ZMod 8) * (2 * (k.val : ZMod 8)) ^ 2 +
        (f.b : ZMod 8) * (2 * (k.val : ZMod 8)) + (f.c : ZMod 8) = 0)

/-- Fast explicit formula for `projLineQuadZeros 8 f` over the 12-element type `ZMod 8 ⊕ Fin 4`. -/
theorem projLineQuadZeros_eight_eq (f : BinaryQuadraticForm ℤ) :
    projLineQuadZeros 8 f =
      (Finset.univ.filter (fun s : ZMod 8 ⊕ Fin 4 ↦ quadZeroEightBool f s = true)).card := by
  have heq : ∀ s : ZMod 8 ⊕ Fin 4,
      (projLineEightEquiv s).isQuadZero f ↔ quadZeroEightBool f s = true := by
    rintro (y | k)
    · change (ProjLineZMod.mk (projLineEightPair (Sum.inl y))).isQuadZero f ↔ _
      rw [ProjLineZMod.isQuadZero_mk, quadZeroEightBool, decide_eq_true_iff]
      simp [projLineEightPair]
    · change (ProjLineZMod.mk (projLineEightPair (Sum.inr k))).isQuadZero f ↔ _
      rw [ProjLineZMod.isQuadZero_mk, quadZeroEightBool, decide_eq_true_iff]
      simp [projLineEightPair]
  rw [projLineQuadZeros_def]
  refine Finset.card_nbij' projLineEightEquiv.symm projLineEightEquiv
    (fun L hL ↦ ?_) (fun s hs ↦ ?_)
    (fun L _ ↦ projLineEightEquiv.apply_symm_apply L)
    (fun s _ ↦ projLineEightEquiv.symm_apply_apply s)
  · rw [Finset.mem_coe, Finset.mem_filter] at hL ⊢
    refine ⟨Finset.mem_univ _, (heq _).mp ?_⟩
    rw [projLineEightEquiv.apply_symm_apply]
    exact hL.2
  · rw [Finset.mem_coe, Finset.mem_filter] at hs ⊢
    exact ⟨Finset.mem_univ _, (heq s).mpr hs.2⟩

open TauCeti.PopaZagier

/-! ### Weighted Popa–Zagier Elliptic and Non-Elliptic Fiber Sums -/

section WeightedFibers

variable {N : ℕ} [NeZero N] {t n : ℤ}

private lemma ofMatrix_add_one (M : Matrix (Fin 2) (Fin 2) ℤ) :
    BinaryQuadraticForm.ofMatrix (M + 1) = BinaryQuadraticForm.ofMatrix M := by
  ext <;> simp [Matrix.add_apply]

private def wcorr₁ (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if 0 ≤ M 1 0 ∧ M 1 0 = M 0 0 then chainWeight₃ (M 0 0 - M 1 1) (-M 0 1) (M 1 0) else 0

private def wcorr₂ (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if M 0 1 = M 1 1 ∧ M 1 1 ≤ -1 then chainWeight₃ (-M 0 1) (M 0 0 - M 1 1) (M 1 0) else 0

private def wcorr₃ (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if M 1 1 = 0 ∧ M 0 1 < 0 then
    chainWeight₃ (-M 0 1) (M 0 0 - M 1 1) (M 1 0) +
      chainWeight₄ 0 (M 0 0 - M 1 1) (-M 0 1) (M 1 0)
  else 0

private def wcorr₄ (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if M 0 0 = 0 ∧ 0 < M 1 0 then chainWeight₄ 0 (M 0 0 - M 1 1) (M 1 0) (-M 0 1) else 0

private lemma weight_add_one_add_one' (a b c d : ℤ) :
    weight₁ (a + 1) b c (d + 1) - weight₂ (a + 1) b c (d + 1) - weight₃ (a + 1) b c (d + 1) -
      weight₄ (a + 1) b c (d + 1) =
    weight₁ a b c d - weight₂ a b c d - weight₃ a b c d - weight₄ a b c d +
      ((if 0 ≤ c ∧ c = a then chainWeight₃ (a - d) (-b) c else 0) -
        (if b = d ∧ d ≤ -1 then chainWeight₃ (-b) (a - d) c else 0) +
        (if d = 0 ∧ b < 0 then
          chainWeight₃ (-b) (a - d) c + chainWeight₄ 0 (a - d) (-b) c else 0) +
        (if a = 0 ∧ 0 < c then chainWeight₄ 0 (a - d) c (-b) else 0)) := by
  simp only [weight₁, weight₂, weight₃, weight₄, add_sub_add_right_eq_sub]
  generalize chainWeight₃ (a - d) (-b) c = X
  generalize chainWeight₃ (-b) (a - d) c = Y
  generalize chainWeight₄ 0 (a - d) c (-b) = Z
  generalize chainWeight₄ 0 (a - d) (-b) c = W
  have h₁ : (if 0 ≤ c ∧ c < a + 1 then X else 0) =
      (if 0 ≤ c ∧ c < a then X else 0) + (if 0 ≤ c ∧ c = a then X else 0) := by
    split_ifs <;> omega
  have h₂ : (if b < d + 1 ∧ d + 1 ≤ 0 then Y else 0) = (if b < d ∧ d ≤ 0 then Y else 0) +
      (if b = d ∧ d ≤ -1 then Y else 0) - (if d = 0 ∧ b < 0 then Y else 0) := by
    split_ifs <;> omega
  have h₃ : (if a + 1 ≤ 0 ∧ 0 < c then Z else 0) =
      (if a ≤ 0 ∧ 0 < c then Z else 0) - (if a = 0 ∧ 0 < c then Z else 0) := by
    split_ifs <;> omega
  have h₄ : (if d + 1 ≤ 0 ∧ 0 < -b then W else 0) =
      (if d ≤ 0 ∧ 0 < -b then W else 0) - (if d = 0 ∧ b < 0 then W else 0) := by
    split_ifs <;> omega
  have h₅ : (if d = 0 ∧ b < 0 then Y + W else 0) =
      (if d = 0 ∧ b < 0 then Y else 0) + (if d = 0 ∧ b < 0 then W else 0) := by
    split_ifs <;> omega
  rw [h₁, h₂, h₃, h₄, h₅]; ring

private lemma weight_add_one_eq (M : Matrix (Fin 2) (Fin 2) ℤ) :
    weight (M + 1) = weight M + (wcorr₁ M - wcorr₂ M + wcorr₃ M + wcorr₄ M) := by
  simpa [weight, wcorr₁, wcorr₂, wcorr₃, wcorr₄, Matrix.add_apply, Matrix.one_apply] using
    weight_add_one_add_one' (M 0 0) (M 0 1) (M 1 0) (M 1 1)

private lemma finsum_eq_sum_divisorsAntidiagonal' (g : Matrix (Fin 2) (Fin 2) ℤ → ℤ)
    (φ : ℕ × ℕ → Matrix (Fin 2) (Fin 2) ℤ)
    (hφ : ∀ p ∈ n.toNat.divisorsAntidiagonal, φ p ∈ traceDetFiber (Fin 2) t n)
    (hinj : Set.InjOn φ n.toNat.divisorsAntidiagonal)
    (hsupp : ∀ M ∈ traceDetFiber (Fin 2) t n, g M ≠ 0 →
      ∃ p ∈ n.toNat.divisorsAntidiagonal, φ p = M) :
    (Function.support fun M : traceDetFiber (Fin 2) t n ↦ g M.1).Finite ∧
      ∑ᶠ M : traceDetFiber (Fin 2) t n, g M.1 = ∑ p ∈ n.toNat.divisorsAntidiagonal, g (φ p) := by
  classical
  set s : Finset (traceDetFiber (Fin 2) t n) :=
    n.toNat.divisorsAntidiagonal.attach.image fun p ↦ ⟨φ p.1, hφ p.1 p.2⟩ with hs
  have hsub : (Function.support fun M : traceDetFiber (Fin 2) t n ↦ g M.1) ⊆ s := by
    intro M hM
    obtain ⟨p, hp, hpM⟩ := hsupp M.1 M.2 hM
    exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, Subtype.ext hpM⟩
  refine ⟨s.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, hs, Finset.sum_image fun p _ q _ h ↦
    Subtype.ext (hinj p.2 q.2 (congrArg Subtype.val h))]
  exact Finset.sum_attach _ fun p ↦ g (φ p)

private lemma projLineQuadZeros_ofMatrix_corr₁ (u v t : ℤ) :
    projLineQuadZeros N (BinaryQuadraticForm.ofMatrix !![u, t - u - v; u, t - u]) =
      projLineQuadZeros N ⟨u, t, v⟩ := by
  have heq : BinaryQuadraticForm.ofMatrix !![u, t - u - v; u, t - u] =
      (T : SL(2, ℤ)) • (⟨u, t, v⟩ : BinaryQuadraticForm ℤ) := by
    ext <;> simp [BinaryQuadraticForm.T_smul] <;> ring
  rw [heq, projLineQuadZeros_smul]

private lemma projLineQuadZeros_ofMatrix_corr₂ (u v t : ℤ) :
    projLineQuadZeros N (BinaryQuadraticForm.ofMatrix !![t + u, -u; t + u + v, -u]) =
      projLineQuadZeros N ⟨u, t, v⟩ := by
  have heq : BinaryQuadraticForm.ofMatrix !![t + u, -u; t + u + v, -u] =
      (S : SL(2, ℤ)) • ((T ^ (-1 : ℤ) : SL(2, ℤ)) • (⟨u, t, v⟩ : BinaryQuadraticForm ℤ)) := by
    rw [BinaryQuadraticForm.T_zpow_smul]
    ext <;> simp [BinaryQuadraticForm.S_smul] <;> ring
  rw [heq, projLineQuadZeros_smul, projLineQuadZeros_smul]

private lemma projLineQuadZeros_ofMatrix_corr₃ (u v t : ℤ) :
    projLineQuadZeros N (BinaryQuadraticForm.ofMatrix !![t, -v; u, 0]) =
      projLineQuadZeros N ⟨u, t, v⟩ := by
  have heq : BinaryQuadraticForm.ofMatrix !![t, -v; u, 0] =
      (⟨u, t, v⟩ : BinaryQuadraticForm ℤ).reflected := by
    ext <;> simp
  rw [heq, projLineQuadZeros_reflected]

private lemma projLineQuadZeros_ofMatrix_corr₄ (u v t : ℤ) :
    projLineQuadZeros N (BinaryQuadraticForm.ofMatrix !![0, -v; u, t]) =
      projLineQuadZeros N ⟨u, t, v⟩ := by
  have heq : BinaryQuadraticForm.ofMatrix !![0, -v; u, t] = ⟨u, t, v⟩ := by
    ext <;> simp
  rw [heq]

private lemma projLineQuadZeros_swap_uv (u v t : ℤ) :
    projLineQuadZeros N ⟨v, t, u⟩ = projLineQuadZeros N ⟨u, t, v⟩ := by
  have heq : (⟨v, t, u⟩ : BinaryQuadraticForm ℤ) =
      ((S : SL(2, ℤ)) • (⟨u, t, v⟩ : BinaryQuadraticForm ℤ)).reflected := by
    ext <;> simp [BinaryQuadraticForm.S_smul]
  rw [heq, projLineQuadZeros_reflected, projLineQuadZeros_smul]

private lemma finsum_wcorr₁ (hn : 0 < n) :
    (Function.support fun M : traceDetFiber (Fin 2) t n ↦
      wcorr₁ M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ)).Finite ∧
    ∑ᶠ M : traceDetFiber (Fin 2) t n,
        wcorr₁ M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
      ∑ p ∈ n.toNat.divisorsAntidiagonal,
        chainWeight₃ (2 * p.1 - t) (p.1 + p.2 - t) p.1 *
          (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ) := by
  obtain ⟨hfin, hsum⟩ := finsum_eq_sum_divisorsAntidiagonal' (t := t) (n := n)
    (fun M ↦ wcorr₁ M * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M) : ℤ))
    (fun p ↦ !![(p.1 : ℤ), t - p.1 - p.2; p.1, t - p.1])
    (fun p hp ↦ mem_traceDetFiber_fin_two.mpr ⟨by simp, by
      obtain ⟨-, -, h⟩ := Int.pos_pos_mul_eq_of_mem_divisorsAntidiagonal_toNat hp
      simp only [Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
      linear_combination h⟩)
    (Set.LeftInvOn.injOn (f₁' := fun M ↦ ((M 0 0).toNat, (M 1 1 - M 0 1).toNat))
      fun _ _ ↦ by simp)
    (fun M hM h ↦ by
      have hw : wcorr₁ M ≠ 0 := fun h0 ↦ h (by rw [h0, zero_mul])
      obtain ⟨ht, hdet⟩ := mem_traceDetFiber_fin_two.mp hM
      unfold wcorr₁ at hw
      split_ifs at hw with hg
      · obtain ⟨hc, hca⟩ := hg
        have hdet' : M 0 0 * (M 1 1 - M 0 1) = n := by rw [← hdet, hca]; ring
        obtain ⟨hu, hv⟩ : 0 < M 0 0 ∧ 0 < M 1 1 - M 0 1 := by
          rcases pos_and_pos_or_neg_and_neg_of_mul_pos (hdet' ▸ hn) with h' | h'
          · exact h'
          · omega
        refine ⟨_, Int.prodMk_toNat_mem_divisorsAntidiagonal_toNat hu hv hdet',
          Eq.trans ?_ (eta_fin_two M).symm⟩
        simp only [Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg hv.le,
          EmbeddingLike.apply_eq_iff_eq, vecCons_inj, and_true, true_and]
        omega
      · exact absurd rfl hw)
  refine ⟨hfin, hsum.trans (Finset.sum_congr rfl fun p hp ↦ ?_)⟩
  obtain ⟨h1, -, -⟩ := Int.pos_pos_mul_eq_of_mem_divisorsAntidiagonal_toNat hp
  rw [projLineQuadZeros_ofMatrix_corr₁]
  simp only [wcorr₁, Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
    h1.le, true_and, ite_true]
  ring_nf

private lemma finsum_wcorr₂ (hn : 0 < n) :
    (Function.support fun M : traceDetFiber (Fin 2) t n ↦
      wcorr₂ M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ)).Finite ∧
    ∑ᶠ M : traceDetFiber (Fin 2) t n,
        wcorr₂ M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
      ∑ p ∈ n.toNat.divisorsAntidiagonal,
        chainWeight₃ p.1 (t + 2 * p.1) (t + p.1 + p.2) *
          (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ) := by
  obtain ⟨hfin, hsum⟩ := finsum_eq_sum_divisorsAntidiagonal' (t := t) (n := n)
    (fun M ↦ wcorr₂ M * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M) : ℤ))
    (fun p ↦ !![t + p.1, -(p.1 : ℤ); t + p.1 + p.2, -(p.1 : ℤ)])
    (fun p hp ↦ mem_traceDetFiber_fin_two.mpr ⟨by simp, by
      obtain ⟨-, -, h⟩ := Int.pos_pos_mul_eq_of_mem_divisorsAntidiagonal_toNat hp
      simp only [Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
      linear_combination h⟩)
    (Set.LeftInvOn.injOn (f₁' := fun M ↦ ((-M 1 1).toNat, (M 1 0 - M 0 0).toNat))
      fun _ _ ↦ by simp)
    (fun M hM h ↦ by
      have hw : wcorr₂ M ≠ 0 := fun h0 ↦ h (by rw [h0, zero_mul])
      obtain ⟨ht, hdet⟩ := mem_traceDetFiber_fin_two.mp hM
      unfold wcorr₂ at hw
      split_ifs at hw with hg
      · obtain ⟨hbd, hd⟩ := hg
        have hdet' : -M 1 1 * (M 1 0 - M 0 0) = n := by rw [← hdet, hbd]; ring
        have hu : 0 < -M 1 1 := by omega
        have hv : 0 < M 1 0 - M 0 0 := pos_of_mul_pos_right (hdet' ▸ hn) hu.le
        refine ⟨_, Int.prodMk_toNat_mem_divisorsAntidiagonal_toNat hu hv hdet',
          Eq.trans ?_ (eta_fin_two M).symm⟩
        simp only [Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg hv.le,
          EmbeddingLike.apply_eq_iff_eq, vecCons_inj, and_true]
        omega
      · exact absurd rfl hw)
  refine ⟨hfin, hsum.trans (Finset.sum_congr rfl fun p hp ↦ ?_)⟩
  obtain ⟨h1, -, -⟩ := Int.pos_pos_mul_eq_of_mem_divisorsAntidiagonal_toNat hp
  have hd : -(p.1 : ℤ) ≤ -1 := by omega
  rw [projLineQuadZeros_ofMatrix_corr₂]
  simp only [wcorr₂, Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, hd,
    and_self, ite_true]
  ring_nf

private lemma finsum_wcorr₃ (hn : 0 < n) :
    (Function.support fun M : traceDetFiber (Fin 2) t n ↦
      wcorr₃ M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ)).Finite ∧
    ∑ᶠ M : traceDetFiber (Fin 2) t n,
        wcorr₃ M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
      ∑ p ∈ n.toNat.divisorsAntidiagonal,
        (chainWeight₃ p.2 t p.1 + chainWeight₄ 0 t p.2 p.1) *
          (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ) := by
  obtain ⟨hfin, hsum⟩ := finsum_eq_sum_divisorsAntidiagonal' (t := t) (n := n)
    (fun M ↦ wcorr₃ M * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M) : ℤ))
    (fun p ↦ !![t, -(p.2 : ℤ); p.1, 0])
    (fun p hp ↦ mem_traceDetFiber_fin_two.mpr ⟨by simp, by
      obtain ⟨-, -, h⟩ := Int.pos_pos_mul_eq_of_mem_divisorsAntidiagonal_toNat hp
      simp only [Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
      linear_combination h⟩)
    (Set.LeftInvOn.injOn (f₁' := fun M ↦ ((M 1 0).toNat, (-M 0 1).toNat)) fun _ _ ↦ by simp)
    (fun M hM h ↦ by
      have hw : wcorr₃ M ≠ 0 := fun h0 ↦ h (by rw [h0, zero_mul])
      obtain ⟨ht, hdet⟩ := mem_traceDetFiber_fin_two.mp hM
      unfold wcorr₃ at hw
      split_ifs at hw with hg
      · obtain ⟨hd, hb⟩ := hg
        have hdet' : M 1 0 * -M 0 1 = n := by rw [← hdet, hd]; ring
        have hv : 0 < -M 0 1 := by omega
        have hu : 0 < M 1 0 := pos_of_mul_pos_left (hdet' ▸ hn) hv.le
        refine ⟨_, Int.prodMk_toNat_mem_divisorsAntidiagonal_toNat hu hv hdet',
          Eq.trans ?_ (eta_fin_two M).symm⟩
        simp only [Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg hv.le,
          EmbeddingLike.apply_eq_iff_eq, vecCons_inj, and_true, true_and]
        omega
      · exact absurd rfl hw)
  refine ⟨hfin, hsum.trans (Finset.sum_congr rfl fun p hp ↦ ?_)⟩
  obtain ⟨-, h2, -⟩ := Int.pos_pos_mul_eq_of_mem_divisorsAntidiagonal_toNat hp
  have hb : -(p.2 : ℤ) < 0 := by omega
  rw [projLineQuadZeros_ofMatrix_corr₃]
  simp only [wcorr₃, Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, hb,
    and_self, ite_true, neg_neg, sub_zero]

private lemma finsum_wcorr₄ (hn : 0 < n) :
    (Function.support fun M : traceDetFiber (Fin 2) t n ↦
      wcorr₄ M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ)).Finite ∧
    ∑ᶠ M : traceDetFiber (Fin 2) t n,
        wcorr₄ M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
      ∑ p ∈ n.toNat.divisorsAntidiagonal,
        chainWeight₄ 0 (-t) p.1 p.2 * (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ) := by
  obtain ⟨hfin, hsum⟩ := finsum_eq_sum_divisorsAntidiagonal' (t := t) (n := n)
    (fun M ↦ wcorr₄ M * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M) : ℤ))
    (fun p ↦ !![0, -(p.2 : ℤ); p.1, t])
    (fun p hp ↦ mem_traceDetFiber_fin_two.mpr ⟨by simp, by
      obtain ⟨-, -, h⟩ := Int.pos_pos_mul_eq_of_mem_divisorsAntidiagonal_toNat hp
      simp only [Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
      linear_combination h⟩)
    (Set.LeftInvOn.injOn (f₁' := fun M ↦ ((M 1 0).toNat, (-M 0 1).toNat)) fun _ _ ↦ by simp)
    (fun M hM h ↦ by
      have hw : wcorr₄ M ≠ 0 := fun h0 ↦ h (by rw [h0, zero_mul])
      obtain ⟨ht, hdet⟩ := mem_traceDetFiber_fin_two.mp hM
      unfold wcorr₄ at hw
      split_ifs at hw with hg
      · obtain ⟨ha, hc⟩ := hg
        have hdet' : M 1 0 * -M 0 1 = n := by rw [← hdet, ha]; ring
        have hv : 0 < -M 0 1 := pos_of_mul_pos_right (hdet' ▸ hn) hc.le
        refine ⟨_, Int.prodMk_toNat_mem_divisorsAntidiagonal_toNat hc hv hdet',
          Eq.trans ?_ (eta_fin_two M).symm⟩
        simp only [Int.toNat_of_nonneg hc.le, Int.toNat_of_nonneg hv.le,
          EmbeddingLike.apply_eq_iff_eq, vecCons_inj, and_true, true_and]
        omega
      · exact absurd rfl hw)
  refine ⟨hfin, hsum.trans (Finset.sum_congr rfl fun p hp ↦ ?_)⟩
  obtain ⟨h1, -, -⟩ := Int.pos_pos_mul_eq_of_mem_divisorsAntidiagonal_toNat hp
  rw [projLineQuadZeros_ofMatrix_corr₄]
  simp only [wcorr₄, Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, h1,
    and_self, ite_true, neg_neg, zero_sub]

private def wpairTerm (u v t : ℤ) : ℤ :=
  chainWeight₃ (2 * u - t) (u + v - t) u - chainWeight₃ u (t + 2 * u) (t + u + v) +
    chainWeight₃ v t u + chainWeight₄ 0 (-t) u v + chainWeight₄ 0 t v u

private lemma wpairTerm_add_wpairTerm (u v t : ℤ) (hu : 0 < u) (hv : 0 < v) :
    wpairTerm u v t + wpairTerm v u t = 0 := by
  wlog huv : u ≤ v generalizing u v
  · rw [add_comm]
    exact this v u hv hu (by omega)
  unfold wpairTerm chainWeight₃ chainWeight₄
  have hcases : t < -v ∨ t = -v ∨ (-v < t ∧ t < -u) ∨ t = -u ∨ (-u < t ∧ t < 0) ∨ t = 0 ∨
      (0 < t ∧ t < u) ∨ t = u ∨ (u < t ∧ t < v) ∨ t = v ∨ v < t := by omega
  rcases huv.lt_or_eq with h | rfl <;>
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right, and_true] <;> omega

private lemma finite_support_weight_mul_projLineQuadZeros (t n : ℤ) :
    (Function.support fun M : traceDetFiber (Fin 2) t n ↦
      weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ)).Finite :=
  (finite_support_weight_traceDetFiber t n).subset fun M hM h0 ↦
    hM (by dsimp only at h0 ⊢; rw [h0, zero_mul])

/-- Translation invariance `M ↦ M + 1` of the `projLineQuadZeros`-weighted Popa–Zagier trace-det
fiber sum for `0 < n`. -/
theorem finsum_weight_mul_projLineQuadZeros_add_two (hn : 0 < n) :
    ∑ᶠ M : traceDetFiber (Fin 2) (t + 2) (n + t + 1),
        weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
      ∑ᶠ M : traceDetFiber (Fin 2) t n,
        weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) := by
  obtain ⟨h₁, e₁⟩ := finsum_wcorr₁ (N := N) (t := t) hn
  obtain ⟨h₂, e₂⟩ := finsum_wcorr₂ (N := N) (t := t) hn
  obtain ⟨h₃, e₃⟩ := finsum_wcorr₃ (N := N) (t := t) hn
  obtain ⟨h₄, e₄⟩ := finsum_wcorr₄ (N := N) (t := t) hn
  have h₁₂ := (h₁.union h₂).subset (Function.support_sub _ _)
  have h₁₂₃ := (h₁₂.union h₃).subset (Function.support_add _ _)
  have h₁₂₃₄ := (h₁₂₃.union h₄).subset (Function.support_add _ _)
  have ht : t + 2 = t + 2 * 1 := by ring
  have hn' : n + t + 1 = n + 1 * t + 1 ^ 2 := by ring
  rw [ht, hn', ← finsum_comp_equiv (traceDetFiberAddScalarEquiv t n 1)]
  simp only [traceDetFiberAddScalarEquiv_apply_coe, map_one, weight_add_one_eq, ofMatrix_add_one]
  have hdist : ∀ M : traceDetFiber (Fin 2) t n,
      (weight M.1 + (wcorr₁ M.1 - wcorr₂ M.1 + wcorr₃ M.1 + wcorr₄ M.1)) *
        (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
      weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) +
        (wcorr₁ M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) -
          wcorr₂ M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) +
          wcorr₃ M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) +
          wcorr₄ M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ)) := fun _ ↦ by
    ring
  rw [finsum_congr hdist,
    finsum_add_distrib (finite_support_weight_mul_projLineQuadZeros t n) h₁₂₃₄,
    finsum_add_distrib h₁₂₃ h₄, finsum_add_distrib h₁₂ h₃, finsum_sub_distrib h₁ h₂,
    e₁, e₂, e₃, e₄, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    add_eq_left]
  have hterm : ∑ p ∈ n.toNat.divisorsAntidiagonal,
      (chainWeight₃ (2 * p.1 - t) (p.1 + p.2 - t) p.1 *
          (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ) -
        chainWeight₃ p.1 (t + 2 * p.1) (t + p.1 + p.2) *
          (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ) +
        (chainWeight₃ p.2 t p.1 + chainWeight₄ 0 t p.2 p.1) *
          (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ) +
        chainWeight₄ 0 (-t) p.1 p.2 * (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ)) =
      ∑ p ∈ n.toNat.divisorsAntidiagonal,
        wpairTerm p.1 p.2 t * (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ) :=
    Finset.sum_congr rfl fun p _ ↦ by unfold wpairTerm; ring
  rw [hterm]
  have hswap : ∑ p ∈ n.toNat.divisorsAntidiagonal,
        wpairTerm p.1 p.2 t * (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ) =
      ∑ p ∈ n.toNat.divisorsAntidiagonal,
        wpairTerm p.2 p.1 t * (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ) := by
    conv_rhs =>
      rw [← Finset.sum_congr rfl (fun p _ ↦ by
        rw [← projLineQuadZeros_swap_uv (N := N) p.1 p.2 t]),
        ← Nat.map_swap_divisorsAntidiagonal, Finset.sum_map]
    rfl
  have hzero : ∑ p ∈ n.toNat.divisorsAntidiagonal,
      (wpairTerm p.1 p.2 t * (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ) +
        wpairTerm p.2 p.1 t * (projLineQuadZeros N ⟨p.1, t, p.2⟩ : ℤ)) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      obtain ⟨hu, hv, -⟩ := Int.pos_pos_mul_eq_of_mem_divisorsAntidiagonal_toNat hp
      rw [← add_mul, wpairTerm_add_wpairTerm _ _ t hu hv, zero_mul]
  rw [Finset.sum_add_distrib, ← hswap] at hzero
  omega

/-! #### Weighted Elliptic Fibers -/

private def wsixWeight (f : BinaryQuadraticForm ℤ) : ℤ :=
  if f.b = 0 ∧ f.a = f.c then 3 else if f.a = f.b ∧ f.b = f.c then 2 else 6

private lemma six_mul_reducedFormWeight' (f : BinaryQuadraticForm ℤ) :
    6 * reducedFormWeight f = wsixWeight f := by
  by_cases h1 : f.b = 0 ∧ f.a = f.c
  · obtain ⟨hb, hac⟩ := h1
    have hf' : f = ⟨f.a, 0, f.a⟩ := by ext <;> simp [hb, hac]
    rw [hf', reducedFormWeight_self_zero_self]
    unfold wsixWeight; simp; norm_num
  · by_cases h2 : f.a = f.b ∧ f.b = f.c
    · obtain ⟨hab, hbc⟩ := h2
      have ha0 : f.a ≠ 0 := fun ha ↦ h1 ⟨by omega, by omega⟩
      have hf' : f = ⟨f.a, f.a, f.a⟩ := by ext <;> simp [hab, hbc]
      rw [hf', reducedFormWeight_self_self_self ha0]
      unfold wsixWeight; simp [ha0]; norm_num
    · rw [reducedFormWeight_eq_one h1 h2]
      unfold wsixWeight; simp [h1, h2]

private def wnegMiddle (f : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ :=
  if 0 < |f.b| ∧ |f.b| < f.a ∧ f.a < f.c then ⟨f.a, -f.b, f.c⟩ else f

private lemma projLineQuadZeros_wnegMiddle (f : BinaryQuadraticForm ℤ) :
    projLineQuadZeros N (wnegMiddle f) = projLineQuadZeros N f := by
  unfold wnegMiddle
  split_ifs
  · have href : (⟨f.a, -f.b, f.c⟩ : BinaryQuadraticForm ℤ) = f.reflected := by ext <;> simp
    rw [href, projLineQuadZeros_reflected]
  · rfl

private lemma chainWeight₄_sub_wsixWeight {D : ℕ} [NeZero D] {f : BinaryQuadraticForm ℤ}
    (hf : f ∈ reducedForms D) :
    chainWeight₄ 0 f.b f.a f.c - wsixWeight f =
      (if 0 < f.b ∧ f.b < f.a ∧ f.a < f.c then 6 else 0) -
        (if 0 < -f.b ∧ -f.b < f.a ∧ f.a < f.c then 6 else 0) := by
  have ha := a_pos_of_mem_reducedForms hf
  obtain ⟨-, h1, h2, h3⟩ := (mem_reducedForms (NeZero.ne D)).mp hf
  unfold chainWeight₄ wsixWeight
  rcases abs_cases f.b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> rw [hb] at h1 h3 <;>
  rcases lt_trichotomy f.b 0 with h | h | h <;>
  rcases lt_trichotomy f.b f.a with h' | h' | h' <;>
  rcases lt_trichotomy (-f.b) f.a with h₀ | h₀ | h₀ <;>
  rcases h2.lt_or_eq with h'' | h'' <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> omega

private lemma sum_reducedForms_chainWeight₄_mul_projLineQuadZeros (D : ℕ) [NeZero D] :
    ∑ f ∈ reducedForms D, chainWeight₄ 0 f.b f.a f.c * (projLineQuadZeros N f : ℤ) =
      ∑ f ∈ reducedForms D, wsixWeight f * (projLineQuadZeros N f : ℤ) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_involution (fun f _ ↦ wnegMiddle f) (fun f hf ↦ ?_) (fun f hf hne ↦ ?_)
    (fun f hf ↦ ?_) (fun f hf ↦ ?_)
  · rw [projLineQuadZeros_wnegMiddle, ← sub_mul, ← sub_mul, ← add_mul]
    suffices h0 : chainWeight₄ 0 f.b f.a f.c - wsixWeight f +
        (chainWeight₄ 0 (wnegMiddle f).b (wnegMiddle f).a (wnegMiddle f).c -
          wsixWeight (wnegMiddle f)) = 0 by rw [h0, zero_mul]
    unfold wnegMiddle
    split_ifs with hs
    · rw [chainWeight₄_sub_wsixWeight (D := D) hf,
        chainWeight₄_sub_wsixWeight (D := D) (mk_neg_mem_reducedForms hf hs.2.1 hs.2.2)]
      dsimp only
      rcases abs_cases f.b with ⟨hb, -⟩ | ⟨hb, -⟩ <;> rw [hb] at hs <;>
      simp (disch := omega) only [ite_eq_left, ite_eq_right, neg_neg] <;> omega
    · rw [chainWeight₄_sub_wsixWeight (D := D) hf,
        ite_eq_right fun h ↦ hs (by rw [abs_of_pos h.1]; exact h),
        ite_eq_right fun h ↦ hs (by rw [abs_of_neg (by omega)]; exact h)]
      rfl
  · unfold wnegMiddle
    split_ifs with hs
    · intro h
      have := congrArg BinaryQuadraticForm.b h
      dsimp only at this
      have := abs_pos.mp hs.1
      omega
    · rw [← sub_mul, chainWeight₄_sub_wsixWeight (D := D) hf,
        ite_eq_right fun h ↦ hs (by rw [abs_of_pos h.1]; exact h),
        ite_eq_right fun h ↦ hs (by rw [abs_of_neg (by omega)]; exact h), sub_self,
        zero_mul] at hne
      exact absurd rfl hne
  · unfold wnegMiddle
    split_ifs with hs
    · exact mk_neg_mem_reducedForms hf hs.2.1 hs.2.2
    · exact hf
  · unfold wnegMiddle
    split_ifs with hs hs'
    · ext <;> simp
    · simp only [abs_neg] at hs'
      exact absurd hs hs'
    · rfl

private lemma finsum_chainWeight₄_forms_mul_projLineQuadZeros (D : ℕ) [NeZero D] :
    (Function.support fun f : {f : BinaryQuadraticForm ℤ // f.discrim = -(D : ℤ)} ↦
      chainWeight₄ 0 f.1.b f.1.a f.1.c * (projLineQuadZeros N f.1 : ℤ)).Finite ∧
    ∑ᶠ f : {f : BinaryQuadraticForm ℤ // f.discrim = -(D : ℤ)},
        chainWeight₄ 0 f.1.b f.1.a f.1.c * (projLineQuadZeros N f.1 : ℤ) =
      ∑ f ∈ reducedForms D, wsixWeight f * (projLineQuadZeros N f : ℤ) := by
  classical
  have hsub : (Function.support fun f : {f : BinaryQuadraticForm ℤ // f.discrim = -(D : ℤ)} ↦
      chainWeight₄ 0 f.1.b f.1.a f.1.c * (projLineQuadZeros N f.1 : ℤ)) ⊆
      ((reducedForms D).subtype fun f ↦ f.discrim = -(D : ℤ) : Set _) := by
    intro f hf
    have hc : chainWeight₄ 0 f.1.b f.1.a f.1.c ≠ 0 := fun h0 ↦
      hf (by dsimp only; rw [h0, zero_mul])
    obtain ⟨h0, h1, h2⟩ := le_of_chainWeight₄_ne_zero hc
    rw [Finset.mem_coe, Finset.mem_subtype]
    refine (mem_reducedForms (NeZero.ne D)).mpr ⟨f.2, ?_⟩
    rw [isReducedForm_iff, abs_of_nonneg h0]
    exact ⟨h1, h2, fun _ ↦ h0⟩
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub]
  exact (Finset.sum_subtype_of_mem
    (fun g : BinaryQuadraticForm ℤ ↦ chainWeight₄ 0 g.b g.a g.c * (projLineQuadZeros N g : ℤ))
    fun g hg ↦ ((mem_reducedForms (NeZero.ne D)).mp hg).1).trans
    (sum_reducedForms_chainWeight₄_mul_projLineQuadZeros (N := N) D)

private lemma weight_eq_of_le_neg_D {M : Matrix (Fin 2) (Fin 2) ℤ} {D : ℤ} (hD : 0 < D)
    (hM : M ∈ traceDetFiber (Fin 2) t n) (h : t ^ 2 - 4 * n = -D) (ht : t ≤ -D) :
    weight M = -(chainWeight₄ 0 (-(BinaryQuadraticForm.ofMatrix M).b)
        (BinaryQuadraticForm.ofMatrix M).a (BinaryQuadraticForm.ofMatrix M).c +
      chainWeight₄ 0 (-(BinaryQuadraticForm.ofMatrix M).b)
        (BinaryQuadraticForm.ofMatrix M).c (BinaryQuadraticForm.ofMatrix M).a) := by
  obtain ⟨htr, hdet⟩ := mem_traceDetFiber_fin_two.mp hM
  rw [weight]
  simp only [BinaryQuadraticForm.ofMatrix_a, BinaryQuadraticForm.ofMatrix_b,
    BinaryQuadraticForm.ofMatrix_c, neg_sub]
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  have hdisc : (a - d) ^ 2 + 4 * b * c = -D := by rw [← h, ← htr, ← hdet]; ring
  have h₁ : weight₁ a b c d = 0 := by
    unfold weight₁; split_ifs with hg
    · by_contra hne; have := le_of_chainWeight₃_ne_zero hne; omega
    · rfl
  have h₂ : weight₂ a b c d = 0 := by
    unfold weight₂; split_ifs with hg
    · by_contra hne
      obtain ⟨hx, hy⟩ := le_of_chainWeight₃_ne_zero hne
      rcases le_or_gt (2 * -b) (a - d) with hyx | hyx
      · omega
      · have hzy : 0 ≤ c - (a - d) := by omega
        have hx₀ : 0 ≤ -b := by omega
        have hy₁ : 0 ≤ a - d - 1 := by omega
        have hxy : 0 ≤ 4 * -b - (a - d) := by omega
        nlinarith [mul_nonneg hzy hx₀, mul_nonneg hy₁ hxy]
    · rfl
  have h₃ : weight₃ a b c d = chainWeight₄ 0 (a - d) c (-b) := by
    unfold weight₃; split_ifs with hg
    · rfl
    · by_contra hne
      obtain ⟨h0, hy, hz⟩ := le_of_chainWeight₄_ne_zero (Ne.symm hne)
      have hc : 0 < c := by
        rcases hy.lt_or_eq with hy | hy
        · omega
        · nlinarith
      have : 3 * c ^ 2 ≤ D := by nlinarith [mul_le_mul_of_nonneg_left hz hc.le]
      have : c ≤ D := by nlinarith
      omega
  have h₄ : weight₄ a b c d = chainWeight₄ 0 (a - d) (-b) c := by
    unfold weight₄; split_ifs with hg
    · rfl
    · by_contra hne
      obtain ⟨h0, hy, hz⟩ := le_of_chainWeight₄_ne_zero (Ne.symm hne)
      have hb : 0 < -b := by
        rcases hy.lt_or_eq with hy | hy
        · omega
        · nlinarith
      omega
  rw [h₁, h₂, h₃, h₄]; ring

private def wformEquiv {D : ℕ} (h : t ^ 2 - 4 * n = -D) :
    traceDetFiber (Fin 2) t n ≃ {f : BinaryQuadraticForm ℤ // f.discrim = -(D : ℤ)} :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_traceDetFiber).trans
    ((BinaryQuadraticForm.ofMatrixEquiv t n).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [h]))

private lemma coe_wformEquiv {D : ℕ} (h : t ^ 2 - 4 * n = -D) (M : traceDetFiber (Fin 2) t n) :
    (wformEquiv h M : BinaryQuadraticForm ℤ) = BinaryQuadraticForm.ofMatrix M.1 := by
  simp [wformEquiv]

private lemma finsum_weight_mul_projLineQuadZeros_of_le {D : ℕ} [NeZero D]
    (h : t ^ 2 - 4 * n = -D) (ht : t ≤ -D) :
    ∑ᶠ M : traceDetFiber (Fin 2) t n,
        weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
      -(2 * ∑ f ∈ reducedForms D, wsixWeight f * (projLineQuadZeros N f : ℤ)) := by
  obtain ⟨hfin, hsum⟩ := finsum_chainWeight₄_forms_mul_projLineQuadZeros (N := N) D
  set g : {f : BinaryQuadraticForm ℤ // f.discrim = -(D : ℤ)} → ℤ :=
    fun f ↦ chainWeight₄ 0 f.1.b f.1.a f.1.c * (projLineQuadZeros N f.1 : ℤ)
  let e₁ : {f : BinaryQuadraticForm ℤ // f.discrim = -(D : ℤ)} ≃
      {f : BinaryQuadraticForm ℤ // f.discrim = -(D : ℤ)} :=
    { toFun f := ⟨f.1.reflected, by rw [BinaryQuadraticForm.discrim_reflected, f.2]⟩
      invFun f := ⟨f.1.reflected, by rw [BinaryQuadraticForm.discrim_reflected, f.2]⟩
      left_inv f := Subtype.ext f.1.reflected_reflected
      right_inv f := Subtype.ext f.1.reflected_reflected }
  let e₂ : {f : BinaryQuadraticForm ℤ // f.discrim = -(D : ℤ)} ≃
      {f : BinaryQuadraticForm ℤ // f.discrim = -(D : ℤ)} :=
    (MulAction.toPerm (α := SL(2, ℤ)) S).subtypeEquiv
      fun f ↦ by rw [MulAction.toPerm_apply, BinaryQuadraticForm.discrim_smul]
  have hfin₁ : (Function.support (g ∘ e₁)).Finite := hfin.preimage e₁.injective.injOn
  have hfin₂ : (Function.support (g ∘ e₂)).Finite := hfin.preimage e₂.injective.injOn
  have hD : (0 : ℤ) < D := by exact_mod_cast NeZero.pos D
  calc ∑ᶠ M : traceDetFiber (Fin 2) t n,
          weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ)
      = ∑ᶠ M : traceDetFiber (Fin 2) t n,
          -((g ∘ e₁) (wformEquiv h M) + (g ∘ e₂) (wformEquiv h M)) :=
        finsum_congr fun M ↦ by
          rw [weight_eq_of_le_neg_D hD M.2 h ht]
          change -(_ + _) * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
            -(g ⟨(wformEquiv h M).1.reflected, _⟩ + g ⟨S • (wformEquiv h M).1, _⟩)
          dsimp only [g]
          rw [coe_wformEquiv, projLineQuadZeros_reflected, projLineQuadZeros_smul]
          simp only [BinaryQuadraticForm.reflected_a, BinaryQuadraticForm.reflected_b,
            BinaryQuadraticForm.reflected_c, BinaryQuadraticForm.S_smul]
          ring
    _ = ∑ᶠ f, -((g ∘ e₁) f + (g ∘ e₂) f) :=
        finsum_comp_equiv (wformEquiv h) (f := fun f ↦ -((g ∘ e₁) f + (g ∘ e₂) f))
    _ = -(∑ᶠ f, g (e₁ f) + ∑ᶠ f, g (e₂ f)) := by
        rw [finsum_neg_distrib, finsum_add_distrib hfin₁ hfin₂]; rfl
    _ = -(2 * ∑ f ∈ reducedForms D, wsixWeight f * (projLineQuadZeros N f : ℤ)) := by
        rw [finsum_comp_equiv, finsum_comp_equiv, hsum, two_mul]

/-- **Weighted elliptic fiber sum**: for `t² - 4 n = -D < 0`, the `projLineQuadZeros N`-weighted
Popa–Zagier fiber sum equals `-12 * levelHurwitzClassNumber N D`. -/
theorem finsum_weight_mul_projLineQuadZeros_eq_neg_twelve_mul_levelHurwitzClassNumber
    {D : ℕ} [NeZero D] (h : t ^ 2 - 4 * n = -D) :
    (↑(∑ᶠ M : traceDetFiber (Fin 2) t n,
        weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ)) : ℚ) =
      -12 * levelHurwitzClassNumber N D := by
  have key (k : ℕ) : ∀ t n : ℤ, t ^ 2 - 4 * n = -D → t ≤ 2 * k - D →
      ∑ᶠ M : traceDetFiber (Fin 2) t n,
          weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
        -(2 * ∑ f ∈ reducedForms D, wsixWeight f * (projLineQuadZeros N f : ℤ)) := by
    induction k with
    | zero => exact fun t n h ht ↦ finsum_weight_mul_projLineQuadZeros_of_le h (by simpa using ht)
    | succ k ih =>
      intro t n h ht
      by_cases ht' : t ≤ -D
      · exact finsum_weight_mul_projLineQuadZeros_of_le h ht'
      have hD : (0 : ℤ) < D := by exact_mod_cast NeZero.pos D
      have hpos : 0 < n - t + 1 := by nlinarith [sq_nonneg (t - 2)]
      have hstep := finsum_weight_mul_projLineQuadZeros_add_two (N := N) (t := t - 2) hpos
      have hn' : n - t + 1 + (t - 2) + 1 = n := by ring
      rw [sub_add_cancel, hn'] at hstep
      rw [hstep]
      exact ih (t - 2) (n - t + 1) (by linear_combination h) (by push_cast at ht ⊢; omega)
  rw [key (t + D).toNat t n h (by omega), levelHurwitzClassNumber_of_ne_zero (NeZero.ne D),
    Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← six_mul_reducedFormWeight']
  ring

/-! #### Weighted Non-Elliptic Fibers at Odd Prime Determinant -/

private lemma finsum_weight_mul_projLineQuadZeros_of_nonpos (hn : n ≤ 0) :
    ∑ᶠ M : traceDetFiber (Fin 2) t n,
        weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun M ↦ by
    by_cases hw : weight M.1 = 0
    · rw [hw, zero_mul]
    · have := det_pos_of_weight_ne_zero hw
      rw [(mem_traceDetFiber.mp M.2).2] at this
      omega

private lemma finsum_weight_mul_projLineQuadZeros_eq_zero_of_neg
    (ht : t < 0) (hD : 4 * n ≤ t ^ 2) :
    ∑ᶠ M : traceDetFiber (Fin 2) t n,
        weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) = 0 := by
  suffices h : ∀ (k : ℕ) (t n : ℤ), n.toNat = k → t < 0 → 4 * n ≤ t ^ 2 →
      ∑ᶠ M : traceDetFiber (Fin 2) t n,
        weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) = 0 by
    exact h n.toNat t n rfl ht hD
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t n hk ht hD
  rcases le_or_gt n 0 with hn | hn
  · exact finsum_weight_mul_projLineQuadZeros_of_nonpos hn
  rw [← finsum_weight_mul_projLineQuadZeros_add_two hn]
  have ht₂ : t ≤ -2 := by nlinarith
  rcases (show t + 2 < 0 ∨ t + 2 = 0 by omega) with ht' | ht'
  · exact ih (n + t + 1).toNat (by omega) (t + 2) (n + t + 1) rfl ht' (by nlinarith)
  · exact finsum_weight_mul_projLineQuadZeros_of_nonpos (by nlinarith)

private lemma eq_one_of_le_neg_le' {a b c d : ℤ} (htr : a + d = t) (hdet : a * d - b * c = n)
    (hn : 0 < n) (ht : n < t) (hc : 0 ≤ c) (hca : c < a) (h₁ : a - d ≤ -b) (h₂ : -b ≤ c) :
    a = 1 := by
  have hf : -b * c = a ^ 2 - a * t + n := by rw [← htr, ← hdet]; ring
  have hD : (n - 1) ^ 2 ≤ t ^ 2 - 4 * n := by nlinarith
  rcases lt_or_ge a d with had | had
  · have h₃ : (a - d) * c ≤ -b * c := mul_le_mul_of_nonneg_right h₁ hc
    have h₄ : (a - d) * (a - 1) ≤ (a - d) * c :=
      mul_le_mul_of_nonpos_left (by omega) (by omega)
    nlinarith [sq_nonneg (a - 1)]
  · have h₃ : (a - d) ^ 2 ≤ (-b) ^ 2 := pow_le_pow_left₀ (by omega) h₁ 2
    have h₄ : (-b) * (-b) ≤ -b * c := mul_le_mul_of_nonneg_left h₂ (by omega)
    have h₅ : t ^ 2 - 4 * n = 0 := by nlinarith
    have h₆ : n = 1 := by nlinarith [sq_nonneg (n - 1)]
    have h₇ : (a - d) ^ 2 = 0 := by nlinarith
    have : a = d := by nlinarith [sq_nonneg (a - d)]
    nlinarith

private lemma weight_eq_of_lt' {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M ∈ traceDetFiber (Fin 2) t n) (hn : 0 < n) (ht : n < t) :
    weight M = if M 0 0 = 1 ∧ M 1 0 = 0 then weight !![1, M 0 1; 0, M 1 1] else 0 := by
  split_ifs with hT
  · conv_lhs => rw [eta_fin_two M, hT.1, hT.2]
  obtain ⟨htr, hdet⟩ := mem_traceDetFiber_fin_two.mp hM
  rw [weight]
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  have hdisc : 0 ≤ (a - d) ^ 2 + 4 * b * c := by
    have : (a - d) ^ 2 + 4 * b * c = t ^ 2 - 4 * n := by rw [← htr, ← hdet]; ring
    nlinarith [sq_nonneg (n - 1)]
  have h₁ : weight₁ a b c d = 0 := by
    unfold weight₁; split_ifs with hg
    · by_contra hne
      obtain ⟨hx, hy⟩ := le_of_chainWeight₃_ne_zero hne
      have ha := eq_one_of_le_neg_le' htr hdet hn ht hg.1 hg.2 hx hy
      exact hT ⟨ha, by omega⟩
    · rfl
  have h₂ : weight₂ a b c d = 0 := by
    unfold weight₂; split_ifs with hg
    · by_contra hne
      obtain ⟨hx, hy⟩ := le_of_chainWeight₃_ne_zero hne
      have h₃ : (1 - d) * c ≤ -b * c := mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h₄ : (1 - d) * (a - d) ≤ (1 - d) * c := mul_le_mul_of_nonneg_left hy (by omega)
      nlinarith
    · rfl
  have h₃ : weight₃ a b c d = 0 := by
    unfold weight₃; split_ifs with hg
    · by_contra hne
      obtain ⟨h0, hy, hz⟩ := le_of_chainWeight₄_ne_zero hne
      nlinarith [mul_le_mul_of_nonneg_left hz hg.2.le, mul_le_mul hy hy h0 hg.2.le]
    · rfl
  have h₄ : weight₄ a b c d = 0 := by
    unfold weight₄; split_ifs with hg
    · by_contra hne
      obtain ⟨h0, hy, hz⟩ := le_of_chainWeight₄_ne_zero hne
      nlinarith [mul_le_mul_of_nonneg_left hz hg.2.le, mul_le_mul hy hy h0 hg.2.le]
    · rfl
  rw [h₁, h₂, h₃, h₄]; norm_num

private lemma finsum_weight_mul_projLineQuadZeros_of_lt (hn : 0 < n) (ht : n < t) :
    ∑ᶠ M : traceDetFiber (Fin 2) t n,
        weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
      if t = n + 1 then
        ∑ k ∈ Finset.range n.toNat,
          weight !![1, (k : ℤ); 0, n] *
            (projLineQuadZeros N ⟨0, n - 1, -(k : ℤ)⟩ : ℤ)
      else 0 := by
  classical
  have hcongr : ∀ M : traceDetFiber (Fin 2) t n,
      weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
        if M.1 0 0 = 1 ∧ M.1 1 0 = 0 then
          weight !![1, M.1 0 1; 0, M.1 1 1] *
            (projLineQuadZeros N ⟨0, M.1 1 1 - 1, -M.1 0 1⟩ : ℤ)
        else 0 := fun M ↦ by
    rw [weight_eq_of_lt' M.2 hn ht]
    split_ifs with hT
    · congr 1
      have hof : BinaryQuadraticForm.ofMatrix M.1 = ⟨0, M.1 1 1 - 1, -M.1 0 1⟩ := by
        ext <;> simp [hT.1, hT.2]
      rw [hof]
    · simp
  rw [finsum_congr hcongr]
  by_cases ht₁ : t = n + 1
  swap
  · rw [ite_eq_right ht₁]
    refine finsum_eq_zero_of_forall_eq_zero fun M ↦ ite_eq_right fun h ↦ ht₁ ?_
    obtain ⟨htr, hdet⟩ := mem_traceDetFiber_fin_two.mp M.2
    simp only [h.1, h.2, one_mul, mul_zero, sub_zero] at htr hdet
    omega
  rw [ite_eq_left ht₁]
  subst ht₁
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  simp only [Int.toNat_natCast]
  have hmem (k : ℕ) :
      !![1, (k : ℤ); 0, (m : ℤ)] ∈ traceDetFiber (Fin 2) ((m : ℤ) + 1) m :=
    mem_traceDetFiber_fin_two.mpr ⟨by simp [add_comm], by simp⟩
  set s : Finset (traceDetFiber (Fin 2) ((m : ℤ) + 1) m) :=
    (Finset.range m).image fun k ↦ ⟨_, hmem k⟩ with hs
  have hsub : (Function.support fun M : traceDetFiber (Fin 2) ((m : ℤ) + 1) m ↦
      if M.1 0 0 = 1 ∧ M.1 1 0 = 0 then
        weight !![1, M.1 0 1; 0, M.1 1 1] *
          (projLineQuadZeros N ⟨0, M.1 1 1 - 1, -M.1 0 1⟩ : ℤ)
      else 0) ⊆ s := by
    intro M hM
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hM
    obtain ⟨⟨ha, hc⟩, hne⟩ := hM
    have hne' : weight !![1, M.1 0 1; 0, M.1 1 1] ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_mul])
    obtain ⟨htr, -⟩ := mem_traceDetFiber_fin_two.mp M.2
    rw [weight_upperTriangular _ _ _ one_pos] at hne'
    have hb : 0 ≤ M.1 0 1 ∧ M.1 0 1 < m := by split_ifs at hne' <;> omega
    refine Finset.mem_image.mpr ⟨(M.1 0 1).toNat, Finset.mem_range.mpr (by omega),
      Subtype.ext (Eq.trans ?_ (eta_fin_two M.1).symm)⟩
    simp only [Int.toNat_of_nonneg (show 0 ≤ M.1 0 1 by omega), ha, hc,
      EmbeddingLike.apply_eq_iff_eq, vecCons_inj, and_true, true_and]
    omega
  rw [finsum_eq_sum_of_support_subset _ hsub, hs, Finset.sum_image fun k _ k' _ h ↦ by
    simpa using congrArg (fun M : traceDetFiber (Fin 2) ((m : ℤ) + 1) m ↦ M.1 0 1) h]
  simp only [Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, and_self,
    ite_true]

/-- For an odd prime `p`, every non-elliptic fiber (`4 p ≤ t²`) with `t ≠ p + 1` has zero
`projLineQuadZeros N`-weighted Popa–Zagier fiber sum. -/
theorem finsum_weight_mul_projLineQuadZeros_prime_eq_zero_of_ne {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {t : ℤ} (hD : 4 * (p : ℤ) ≤ t ^ 2) (htp : t ≠ (p : ℤ) + 1) :
    ∑ᶠ M : traceDetFiber (Fin 2) t (p : ℤ),
        weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) = 0 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rcases lt_or_ge t 0 with htneg | htpos
  · exact finsum_weight_mul_projLineQuadZeros_eq_zero_of_neg htneg hD
  have ht4 : 4 ≤ t := by nlinarith
  suffices hdesc : ∀ (k : ℕ) (t₀ n₀ : ℤ), n₀.toNat = k → 0 ≤ t₀ → 0 < n₀ →
      t₀ ^ 2 - 4 * n₀ = t ^ 2 - 4 * (p : ℤ) → t₀ ≠ n₀ + 1 →
      ∑ᶠ M : traceDetFiber (Fin 2) t₀ n₀,
        weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) = 0 by
    exact hdesc p t p (Int.toNat_natCast p) htpos (by positivity) rfl htp
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t₀ n₀ hk ht₀ hn₀ hdisc hne
  rcases lt_or_ge n₀ t₀ with hlt | hle
  · rw [finsum_weight_mul_projLineQuadZeros_of_lt hn₀ hlt, ite_eq_right hne]
  · have ht₀4 : 4 ≤ t₀ := by nlinarith
    have hn' : 0 < n₀ - t₀ + 1 := by nlinarith [sq_nonneg (t₀ - 2)]
    have hstep := finsum_weight_mul_projLineQuadZeros_add_two (N := N) (t := t₀ - 2) hn'
    have heq_n : n₀ - t₀ + 1 + (t₀ - 2) + 1 = n₀ := by ring
    rw [sub_add_cancel, heq_n] at hstep
    rw [hstep]
    refine ih (n₀ - t₀ + 1).toNat (by omega) (t₀ - 2) (n₀ - t₀ + 1) rfl (by omega) hn'
      (by linear_combination hdisc) ?_
    intro hbad
    have hm_sq : t ^ 2 - 4 * (p : ℤ) = (t₀ - 4) ^ 2 := by
      linear_combination -hdisc + 4 * hbad
    set m : ℤ := t₀ - 4
    have hfac : (t - m) * (t + m) = 4 * (p : ℤ) := by linear_combination hm_sq
    have hm_nonneg : 0 ≤ m := by omega
    have htm_pos : 0 < t + m := by omega
    have htm_sub_pos : 0 < t - m := pos_of_mul_pos_left (hfac ▸ by positivity) htm_pos.le
    have heven : 2 ∣ t - m := by
      rcases Int.emod_two_eq_zero_or_one (t - m) with h0 | h1
      · exact Int.dvd_of_emod_eq_zero h0
      · have h1' : (t + m) % 2 = 1 := by omega
        have hmul := congrArg (· % 2) hfac
        rw [Int.mul_emod, h1, h1'] at hmul
        omega
    obtain ⟨u, hu⟩ := heven
    obtain ⟨v, hv⟩ : 2 ∣ t + m := ⟨u + m, by omega⟩
    have huv : u * v = (p : ℤ) := by nlinarith
    have hu_pos : 0 < u := by omega
    have hv_pos : 0 < v := by omega
    have huv_nat : u.toNat * v.toNat = p := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_mul, Int.toNat_of_nonneg hu_pos.le, Int.toNat_of_nonneg hv_pos.le, huv]
    rcases (Nat.dvd_prime hp).mp ⟨v.toNat, huv_nat.symm⟩ with hu1 | hup
    · have hu_eq : u = 1 := by omega
      have hv_eq : v = p := by
        rw [hu_eq, one_mul] at huv
        exact huv
      exact htp (by omega)
    · have hu_eq : u = p := by omega
      -- `t - m = 2 p` and `t + m ≥ t - m = 2 p`, so `(t - m)(t + m) ≥ 4 p² > 4 p`.
      have : 4 * (p : ℤ) * (p : ℤ) ≤ (t - m) * (t + m) := by nlinarith
      nlinarith

private lemma projLineQuadZeros_zero_congr {b₁ b₂ c₁ c₂ : ℤ}
    (hb : (b₁ : ZMod N) = (b₂ : ZMod N)) (hc : (c₁ : ZMod N) = (c₂ : ZMod N)) :
    projLineQuadZeros N ⟨0, b₁, c₁⟩ = projLineQuadZeros N ⟨0, b₂, c₂⟩ := by
  rw [projLineQuadZeros_def, projLineQuadZeros_def]
  congr 1; ext L
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  induction L using Quotient.inductionOn' with | h v =>
  rw [← ProjLineZMod.mk_def, ProjLineZMod.isQuadZero_mk, ProjLineZMod.isQuadZero_mk, hb, hc]

private lemma projLineQuadZeros_zero_add_b (b k : ℤ) :
    projLineQuadZeros N ⟨0, b, -(k + b)⟩ = projLineQuadZeros N ⟨0, b, -k⟩ := by
  have heq : (⟨0, b, -(k + b)⟩ : BinaryQuadraticForm ℤ) =
      (T : SL(2, ℤ)) • (⟨0, b, -k⟩ : BinaryQuadraticForm ℤ) := by
    ext <;> simp [BinaryQuadraticForm.T_smul]
  rw [heq, projLineQuadZeros_smul]

private lemma periodic_mul_shift {f : ℕ → ℕ} {d : ℕ} (hper : ∀ k, f (k + d) = f k)
    (q r : ℕ) : f (q * d + r) = f r := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc f ((q + 1) * d + r) = f ((q * d + r) + d) := by congr 1; ring
      _ = f (q * d + r) := hper _
      _ = f r := ih

private lemma sum_range_mul_periodic {f : ℕ → ℕ} {d : ℕ} (hper : ∀ k, f (k + d) = f k) (q : ℕ) :
    ∑ k ∈ Finset.range (q * d), f k = q * ∑ r ∈ Finset.range d, f r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih,
      Finset.sum_congr rfl fun r _ ↦ periodic_mul_shift hper q r, Nat.succ_mul]

private lemma sum_upper_projLineQuadZeros_four {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ k ∈ Finset.range (p - 1), projLineQuadZeros 4 ⟨0, (p : ℤ) - 1, -(k : ℤ)⟩ = 3 * (p - 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  rcases (show (p - 1) % 4 = 0 ∨ (p - 1) % 4 = 2 by omega) with h0 | h2
  · obtain ⟨q, hq⟩ : 4 ∣ p - 1 := Nat.dvd_of_mod_eq_zero h0
    have hcongr : ∀ k : ℕ, projLineQuadZeros 4 ⟨0, (p : ℤ) - 1, -(k : ℤ)⟩ =
        projLineQuadZeros 4 ⟨0, 0, -(k : ℤ)⟩ := fun k ↦
      projLineQuadZeros_zero_congr
        (by rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact ⟨-(q : ℤ), by omega⟩) rfl
    have hper : ∀ k : ℕ, projLineQuadZeros 4 ⟨0, 0, -((k + 4 : ℕ) : ℤ)⟩ =
        projLineQuadZeros 4 ⟨0, 0, -(k : ℤ)⟩ := fun k ↦
      projLineQuadZeros_zero_congr rfl
        (by rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact ⟨1, by omega⟩)
    have hbase : ∑ r ∈ Finset.range 4, projLineQuadZeros 4 ⟨0, 0, -(r : ℤ)⟩ = 12 := by decide
    rw [Finset.sum_congr rfl (fun k _ ↦ hcongr k), show p - 1 = q * 4 by omega,
      sum_range_mul_periodic hper q, hbase]
    omega
  · obtain ⟨q, hq⟩ : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
    have hcongr : ∀ k : ℕ, projLineQuadZeros 4 ⟨0, (p : ℤ) - 1, -(k : ℤ)⟩ =
        projLineQuadZeros 4 ⟨0, 2, -(k : ℤ)⟩ := fun k ↦
      projLineQuadZeros_zero_congr
        (by
          rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
          exact ⟨-(((p - 1) / 4 : ℕ) : ℤ), by omega⟩) rfl
    have hper : ∀ k : ℕ, projLineQuadZeros 4 ⟨0, 2, -((k + 2 : ℕ) : ℤ)⟩ =
        projLineQuadZeros 4 ⟨0, 2, -(k : ℤ)⟩ := fun k ↦ by
      simpa [Nat.cast_add] using projLineQuadZeros_zero_add_b (N := 4) 2 k
    have hbase : ∑ r ∈ Finset.range 2, projLineQuadZeros 4 ⟨0, 2, -(r : ℤ)⟩ = 6 := by decide
    rw [Finset.sum_congr rfl (fun k _ ↦ hcongr k), show p - 1 = q * 2 by omega,
      sum_range_mul_periodic hper q, hbase]
    omega

private lemma sum_upper_projLineQuadZeros_eight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ k ∈ Finset.range (p - 1), projLineQuadZeros 8 ⟨0, (p : ℤ) - 1, -(k : ℤ)⟩ = 4 * (p - 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  rcases (show (p - 1) % 8 = 0 ∨ (p - 1) % 8 = 2 ∨ (p - 1) % 8 = 4 ∨ (p - 1) % 8 = 6 by omega)
    with h0 | h2 | h4 | h6
  · obtain ⟨q, hq⟩ : 8 ∣ p - 1 := Nat.dvd_of_mod_eq_zero h0
    have hcongr : ∀ k : ℕ, projLineQuadZeros 8 ⟨0, (p : ℤ) - 1, -(k : ℤ)⟩ =
        projLineQuadZeros 8 ⟨0, 0, -(k : ℤ)⟩ := fun k ↦
      projLineQuadZeros_zero_congr
        (by rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact ⟨-(q : ℤ), by omega⟩) rfl
    have hper : ∀ k : ℕ, projLineQuadZeros 8 ⟨0, 0, -((k + 8 : ℕ) : ℤ)⟩ =
        projLineQuadZeros 8 ⟨0, 0, -(k : ℤ)⟩ := fun k ↦
      projLineQuadZeros_zero_congr rfl
        (by rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact ⟨1, by omega⟩)
    have hbase : ∑ r ∈ Finset.range 8, projLineQuadZeros 8 ⟨0, 0, -(r : ℤ)⟩ = 32 := by
      simp_rw [projLineQuadZeros_eight_eq]; decide
    rw [Finset.sum_congr rfl (fun k _ ↦ hcongr k), show p - 1 = q * 8 by omega,
      sum_range_mul_periodic hper q, hbase]; omega
  · obtain ⟨q, hq⟩ : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
    have hcongr : ∀ k : ℕ, projLineQuadZeros 8 ⟨0, (p : ℤ) - 1, -(k : ℤ)⟩ =
        projLineQuadZeros 8 ⟨0, 2, -(k : ℤ)⟩ := fun k ↦
      projLineQuadZeros_zero_congr
        (by
          rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
          exact ⟨-(((p - 1) / 8 : ℕ) : ℤ), by omega⟩) rfl
    have hper : ∀ k : ℕ, projLineQuadZeros 8 ⟨0, 2, -((k + 2 : ℕ) : ℤ)⟩ =
        projLineQuadZeros 8 ⟨0, 2, -(k : ℤ)⟩ := fun k ↦ by
      simpa [Nat.cast_add] using projLineQuadZeros_zero_add_b (N := 8) 2 k
    have hbase : ∑ r ∈ Finset.range 2, projLineQuadZeros 8 ⟨0, 2, -(r : ℤ)⟩ = 8 := by
      simp_rw [projLineQuadZeros_eight_eq]; decide
    rw [Finset.sum_congr rfl (fun k _ ↦ hcongr k), show p - 1 = q * 2 by omega,
      sum_range_mul_periodic hper q, hbase]; omega
  · obtain ⟨q, hq⟩ : 4 ∣ p - 1 := ⟨(p - 1) / 4, by omega⟩
    have hcongr : ∀ k : ℕ, projLineQuadZeros 8 ⟨0, (p : ℤ) - 1, -(k : ℤ)⟩ =
        projLineQuadZeros 8 ⟨0, 4, -(k : ℤ)⟩ := fun k ↦
      projLineQuadZeros_zero_congr
        (by
          rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
          exact ⟨-(((p - 1) / 8 : ℕ) : ℤ), by omega⟩) rfl
    have hper : ∀ k : ℕ, projLineQuadZeros 8 ⟨0, 4, -((k + 4 : ℕ) : ℤ)⟩ =
        projLineQuadZeros 8 ⟨0, 4, -(k : ℤ)⟩ := fun k ↦ by
      simpa [Nat.cast_add] using projLineQuadZeros_zero_add_b (N := 8) 4 k
    have hbase : ∑ r ∈ Finset.range 4, projLineQuadZeros 8 ⟨0, 4, -(r : ℤ)⟩ = 16 := by
      simp_rw [projLineQuadZeros_eight_eq]; decide
    rw [Finset.sum_congr rfl (fun k _ ↦ hcongr k), show p - 1 = q * 4 by omega,
      sum_range_mul_periodic hper q, hbase]; omega
  · obtain ⟨q, hq⟩ : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
    have hcongr : ∀ k : ℕ, projLineQuadZeros 8 ⟨0, (p : ℤ) - 1, -(k : ℤ)⟩ =
        projLineQuadZeros 8 ⟨0, -2, -(k : ℤ)⟩ := fun k ↦
      projLineQuadZeros_zero_congr
        (by
          rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
          exact ⟨-(((p - 1) / 8 + 1 : ℕ) : ℤ), by omega⟩) rfl
    have hper : ∀ k : ℕ, projLineQuadZeros 8 ⟨0, -2, -((k + 2 : ℕ) : ℤ)⟩ =
        projLineQuadZeros 8 ⟨0, -2, -(k : ℤ)⟩ := fun k ↦ by
      have h1 := projLineQuadZeros_zero_add_b (N := 8) (-2) (k + 2)
      simpa [Nat.cast_add] using h1.symm
    have hbase : ∑ r ∈ Finset.range 2, projLineQuadZeros 8 ⟨0, -2, -(r : ℤ)⟩ = 8 := by
      simp_rw [projLineQuadZeros_eight_eq]; decide
    rw [Finset.sum_congr rfl (fun k _ ↦ hcongr k), show p - 1 = q * 2 by omega,
      sum_range_mul_periodic (f := fun k ↦ projLineQuadZeros 8 ⟨0, -2, -(k : ℤ)⟩) hper q, hbase]
    omega

private lemma finsum_upper_combine {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ᶠ M : traceDetFiber (Fin 2) ((p : ℤ) + 1) (p : ℤ),
        weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
      12 * ∑ k ∈ Finset.range (p - 1),
        (projLineQuadZeros N ⟨0, (p : ℤ) - 1, -(k : ℤ)⟩ : ℤ) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [finsum_weight_mul_projLineQuadZeros_of_lt (by positivity) (by omega), ite_eq_left rfl,
    Int.toNat_natCast]
  obtain ⟨r, hr⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
  have hsub : p - 1 = r + 1 := by omega
  rw [hsub]
  conv_lhs => rw [hr, Finset.sum_range_succ, Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
  have hw0 : weight !![1, ((0 : ℕ) : ℤ); 0, (p : ℤ)] = 6 := by
    rw [weight_upperTriangular _ _ _ one_pos]
    split_ifs <;> omega
  have hlast : weight !![1, ((r + 1 : ℕ) : ℤ); 0, (p : ℤ)] = 6 := by
    rw [weight_upperTriangular _ _ _ one_pos]
    split_ifs <;> omega
  have hmid : ∀ k ∈ Finset.range r,
      weight !![1, ((k + 1 : ℕ) : ℤ); 0, (p : ℤ)] *
        (projLineQuadZeros N ⟨0, (p : ℤ) - 1, -((k + 1 : ℕ) : ℤ)⟩ : ℤ) =
      12 * (projLineQuadZeros N ⟨0, (p : ℤ) - 1, -((k + 1 : ℕ) : ℤ)⟩ : ℤ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [weight_upperTriangular _ _ _ one_pos]
    have : 0 < ((k + 1 : ℕ) : ℤ) ∧ ((k + 1 : ℕ) : ℤ) < (p : ℤ) - 1 := by omega
    rw [ite_eq_left this]
  have hend : projLineQuadZeros N ⟨0, (p : ℤ) - 1, -((r + 1 : ℕ) : ℤ)⟩ =
      projLineQuadZeros N ⟨0, (p : ℤ) - 1, 0⟩ := by
    have heq : ((r + 1 : ℕ) : ℤ) = 0 + ((p : ℤ) - 1) := by omega
    rw [heq, projLineQuadZeros_zero_add_b, neg_zero]
  rw [← hr, hw0, hlast, hend, Finset.sum_congr rfl hmid, Nat.cast_zero, neg_zero]
  ring

/-- At `N = 4` and odd prime `p`, the `(p + 1, p)` fiber sum is `36 (p - 1)`. -/
theorem finsum_weight_mul_projLineQuadZeros_four_prime_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ᶠ M : traceDetFiber (Fin 2) ((p : ℤ) + 1) (p : ℤ),
        weight M.1 * (projLineQuadZeros 4 (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
      36 * ((p : ℤ) - 1) := by
  have hp2_le := hp.two_le
  rw [finsum_upper_combine hp hp2, ← Nat.cast_sum, sum_upper_projLineQuadZeros_four hp hp2]
  push_cast [show 1 ≤ p by omega]; ring

/-- At `N = 8` and odd prime `p`, the `(p + 1, p)` fiber sum is `48 (p - 1)`. -/
theorem finsum_weight_mul_projLineQuadZeros_eight_prime_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ᶠ M : traceDetFiber (Fin 2) ((p : ℤ) + 1) (p : ℤ),
        weight M.1 * (projLineQuadZeros 8 (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
      48 * ((p : ℤ) - 1) := by
  have hp2_le := hp.two_le
  rw [finsum_upper_combine hp hp2, ← Nat.cast_sum, sum_upper_projLineQuadZeros_eight hp hp2]
  push_cast [show 1 ≤ p by omega]; ring

end WeightedFibers

end ModularForm
