module

public import PaperLib.Algebra.BiHomLie.ChevalleyEilenbergNR

import TauCeti.Algebra.Ring.NegOnePow

/-!
# Pointwise Lie-Wedge Graded Lie Algebra and Right-Insertion Identities

This module develops the degree-`0` pointwise Lie-wedge graded Lie algebra
(`LieAlgebra.wedgeLie`, `LieAlgebra.wedgeLieDS`) on alternating cochains
`AlternatingCochain R g := ⨁ n : ℕ, g [⋀^Fin n]→ₗ[R] g` of any Lie algebra `g` over a
commutative ring `R`, together with its fundamental interaction laws with the
Nijenhuis–Richardson composition product:

1. **Pointwise Lie-wedge graded Lie algebra** (`LieAlgebra.wedgeLie`, `LieAlgebra.wedgeLieDS`):
   defines the degree-`0` shuffle-Lie bracket `wedgeLie p q A B`, proves Koszul skew-symmetry,
   first-argument currying, and graded Jacobi (`LieAlgebra.isGradedLieAlgebra_wedgeLieDS`).
2. **Nijenhuis–Richardson interaction laws** (`LieAlgebra.compNR_bracketAlt_assoc`,
   `LieAlgebra.wedgeLie_compNR`): proves the associator identity
   `(μ ∘_{NR} K) ∘_{NR} L - μ ∘_{NR} (K ∘_{NR} L) = (-1)^{k(l+1)} • [K, L]_∧` and the
   right-insertion derivation law
   `[A, B]_∧ ∘_{NR} C = [A ∘_{NR} C, B]_∧ + (-1)^{p(r-1)} • [A, B ∘_{NR} C]_∧`.

## Main declarations

- `LieAlgebra.wedgeLie`, `LieAlgebra.wedgeLie_skew`, `LieAlgebra.curryLeft_wedgeLie_succ_succ`,
  `LieAlgebra.wedgeLie_jacobi`, `LieAlgebra.wedgeLieDS`,
  `LieAlgebra.isGradedLieAlgebra_wedgeLieDS`.
- `LieAlgebra.compNR_bracketAlt_assoc`, `LieAlgebra.wedgeLie_compNR`.
-/

@[expose] public section

open scoped DirectSum

universe u v

namespace LieAlgebra

open AlternatingMap Equiv

private lemma negOnePow_natCast_lw (n : ℕ) : (n : ℤ).negOnePow = (-1 : ℤˣ) ^ n := by
  simp [Int.negOnePow_def]

/-! ### 2. Pointwise Lie-Wedge Graded Lie Algebra -/

section WedgeLie

variable {R : Type u} {g : Type v} [CommRing R] [LieRing g] [LieAlgebra R g]

/-- The curried bilinear map `u ↦ (v ↦ ⁅A u, B v⁆)` underlying `wedgeLie`. -/
def wedgeLieCurried {p q : ℕ} (A : g [⋀^Fin p]→ₗ[R] g) (B : g [⋀^Fin q]→ₗ[R] g) :
    g [⋀^Fin p]→ₗ[R] (g [⋀^Fin q]→ₗ[R] g) :=
  { toFun := fun u ↦ (LieModule.toEnd R g g (A u)).compAlternatingMap B
    map_update_add' := fun u i x y ↦ by
      ext w
      simp only [LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply,
        A.map_update_add, add_lie, add_apply]
    map_update_smul' := fun u i c x ↦ by
      ext w
      simp only [LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply,
        A.map_update_smul, smul_lie, smul_apply, RingHom.id_apply]
    map_eq_zero_of_eq' := fun u i j hu hij ↦ by
      ext w
      simp only [LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply,
        A.map_eq_zero_of_eq u hu hij, zero_lie, zero_apply] }

@[simp]
theorem wedgeLieCurried_apply {p q : ℕ} (A : g [⋀^Fin p]→ₗ[R] g) (B : g [⋀^Fin q]→ₗ[R] g)
    (u : Fin p → g) (w : Fin q → g) :
    wedgeLieCurried A B u w = ⁅A u, B w⁆ := rfl

private lemma flipAlternating_wedgeLieCurried {p q : ℕ} (A : g [⋀^Fin p]→ₗ[R] g)
    (B : g [⋀^Fin q]→ₗ[R] g) :
    flipAlternating (wedgeLieCurried A B) = -wedgeLieCurried B A := by
  ext w u
  simp only [flipAlternating_apply, wedgeLieCurried_apply, _root_.neg_apply, lie_skew]

/-- Pointwise Lie-wedge product `[A, B]_∧` of homogeneous alternating maps `A : g [⋀^Fin p]→ₗ[R] g`
and `B : g [⋀^Fin q]→ₗ[R] g`, summing `sign σ • ⁅A (v ∘ σ ∘ inl), B (v ∘ σ ∘ inr)⁆` over
`(p, q)`-unshuffles. -/
noncomputable def wedgeLie (p q : ℕ) :
    (g [⋀^Fin p]→ₗ[R] g) →ₗ[R] (g [⋀^Fin q]→ₗ[R] g) →ₗ[R] (g [⋀^Fin (p + q)]→ₗ[R] g) where
  toFun A :=
    { toFun := fun B ↦ (unshuffleAlternating (wedgeLieCurried A B)).domDomCongr finSumFinEquiv
      map_add' := fun B₁ B₂ ↦ by
        ext v
        have h : wedgeLieCurried A (B₁ + B₂) = wedgeLieCurried A B₁ + wedgeLieCurried A B₂ := by
          ext u w; simp
        change (unshuffleAlternatingLM (R := R) (M := g) (N := g) (Fin p) (Fin q)
            (wedgeLieCurried A (B₁ + B₂))) (v ∘ finSumFinEquiv) = _
        rw [h, map_add, add_apply]; rfl
      map_smul' := fun c B ↦ by
        ext v
        have h : wedgeLieCurried A (c • B) = c • wedgeLieCurried A B := by
          ext u w; simp
        change (unshuffleAlternatingLM (R := R) (M := g) (N := g) (Fin p) (Fin q)
            (wedgeLieCurried A (c • B))) (v ∘ finSumFinEquiv) = _
        rw [h, map_smul, smul_apply]; rfl }
  map_add' A₁ A₂ := by
    ext B v
    have h : wedgeLieCurried (A₁ + A₂) B = wedgeLieCurried A₁ B + wedgeLieCurried A₂ B := by
      ext u w; simp
    change (unshuffleAlternatingLM (R := R) (M := g) (N := g) (Fin p) (Fin q)
        (wedgeLieCurried (A₁ + A₂) B)) (v ∘ finSumFinEquiv) = _
    rw [h, map_add, add_apply]; rfl
  map_smul' c A := by
    ext B v
    have h : wedgeLieCurried (c • A) B = c • wedgeLieCurried A B := by
      ext u w; simp
    change (unshuffleAlternatingLM (R := R) (M := g) (N := g) (Fin p) (Fin q)
        (wedgeLieCurried (c • A) B)) (v ∘ finSumFinEquiv) = _
    rw [h, map_smul, smul_apply]; rfl

theorem wedgeLie_def (p q : ℕ) (A : g [⋀^Fin p]→ₗ[R] g) (B : g [⋀^Fin q]→ₗ[R] g) :
    wedgeLie p q A B = (unshuffleAlternating (wedgeLieCurried A B)).domDomCongr finSumFinEquiv :=
  rfl

@[simp]
theorem wedgeLie_apply {p q : ℕ} (A : g [⋀^Fin p]→ₗ[R] g) (B : g [⋀^Fin q]→ₗ[R] g)
    (v : Fin (p + q) → g) :
    wedgeLie p q A B v = unshuffleAlternating (wedgeLieCurried A B) (v ∘ finSumFinEquiv) := rfl

theorem wedgeLie_zero_left {q : ℕ} (A : g [⋀^Fin 0]→ₗ[R] g) (B : g [⋀^Fin q]→ₗ[R] g)
    (v : Fin (0 + q) → g) :
    wedgeLie 0 q A B v = ⁅A ![], B (v ∘ finCongr (Nat.zero_add q).symm)⁆ := by
  simpa only [wedgeLie_def, wedgeLieCurried_apply] using
    unshuffleAlternating_fin_zero_left (wedgeLieCurried A B) v

theorem wedgeLie_zero_right {p : ℕ} (A : g [⋀^Fin p]→ₗ[R] g) (B : g [⋀^Fin 0]→ₗ[R] g)
    (v : Fin (p + 0) → g) :
    wedgeLie p 0 A B v = ⁅A v, B ![]⁆ := by
  simpa only [wedgeLie_def, wedgeLieCurried_apply] using
    unshuffleAlternating_fin_zero_right (wedgeLieCurried A B) v

theorem wedgeLie_compLinearMap (p q : ℕ) (φ : g →ₗ⁅R⁆ g)
    {A : g [⋀^Fin p]→ₗ[R] g} {B : g [⋀^Fin q]→ₗ[R] g}
    (hA : A.compLinearMap φ.toLinearMap = φ.toLinearMap.compAlternatingMap A)
    (hB : B.compLinearMap φ.toLinearMap = φ.toLinearMap.compAlternatingMap B) :
    (wedgeLie p q A B).compLinearMap φ.toLinearMap =
      φ.toLinearMap.compAlternatingMap (wedgeLie p q A B) := by
  ext v
  simp only [wedgeLie_def, compLinearMap_apply, domDomCongr_apply,
    LinearMap.compAlternatingMap_apply, unshuffleAlternating_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | _ σ
  simp only [unshuffleSummand_mk, wedgeLieCurried_apply, LinearMap.map_smul_of_tower]
  congr 1
  have hAu := congrArg (· ((v ∘ finSumFinEquiv) ∘ ⇑σ ∘ Sum.inl)) hA
  have hBu := congrArg (· ((v ∘ finSumFinEquiv) ∘ ⇑σ ∘ Sum.inr)) hB
  simp only [compLinearMap_apply, LinearMap.compAlternatingMap_apply] at hAu hBu
  change ⁅A (fun i ↦ φ.toLinearMap (((v ∘ finSumFinEquiv) ∘ ⇑σ ∘ Sum.inl) i)),
      B (fun i ↦ φ.toLinearMap (((v ∘ finSumFinEquiv) ∘ ⇑σ ∘ Sum.inr) i))⁆ = _
  rw [hAu, hBu]
  exact (φ.map_lie _ _).symm

/-- Koszul skew-symmetry of `wedgeLie`: `[B, A]_∧ = -(-1)^(p * q) • [A, B]_∧`. -/
theorem wedgeLie_skew (p q : ℕ) (A : g [⋀^Fin p]→ₗ[R] g) (B : g [⋀^Fin q]→ₗ[R] g) :
    (wedgeLie q p B A).domDomCongr (finCongr (add_comm q p)) =
      -(((p * q : ℕ) : ℤ).negOnePow • wedgeLie p q A B) := by
  ext v
  have hcomm := congrArg (· (v ∘ finSumFinEquiv ∘ Equiv.sumComm (Fin q) (Fin p)))
    (unshuffleAlternating_domDomCongr_sumComm (wedgeLieCurried A B))
  have hneg : unshuffleAlternating (flipAlternating (wedgeLieCurried A B)) =
      -unshuffleAlternating (wedgeLieCurried B A) := by
    rw [flipAlternating_wedgeLieCurried]
    have h0 := map_neg (unshuffleAlternatingLM (R := R) (M := g) (N := g)
      (Fin q) (Fin p)) (wedgeLieCurried B A)
    simpa only [unshuffleAlternatingLM_apply] using h0
  rw [hneg] at hcomm
  let π : Perm (Fin (q + p)) := (finCongr (Nat.add_comm q p)).trans (blockSwapEquiv q p)
  let τ : Perm (Fin q ⊕ Fin p) := Equiv.permCongr finSumFinEquiv.symm π
  have hswap : (v ∘ finCongr (add_comm q p)) ∘ finSumFinEquiv =
      (v ∘ finSumFinEquiv ∘ Equiv.sumComm (Fin q) (Fin p)) ∘ τ := by
    ext x
    rcases x with j | i
    · change v (finCongr (add_comm q p) (finSumFinEquiv (Sum.inl j))) =
        v (finSumFinEquiv (Equiv.sumComm (Fin q) (Fin p)
          (finSumFinEquiv.symm (finSumFinEquiv (Equiv.sumComm (Fin p) (Fin q)
            (finSumFinEquiv.symm (finCongr (Nat.add_comm q p) (finSumFinEquiv (Sum.inl j)))))))))
      simp only [Equiv.symm_apply_apply]
      congr 1; apply Fin.ext
      simp [finSumFinEquiv_apply_left]
    · change v (finCongr (add_comm q p) (finSumFinEquiv (Sum.inr i))) =
        v (finSumFinEquiv (Equiv.sumComm (Fin q) (Fin p)
          (finSumFinEquiv.symm (finSumFinEquiv (Equiv.sumComm (Fin p) (Fin q)
            (finSumFinEquiv.symm (finCongr (Nat.add_comm q p) (finSumFinEquiv (Sum.inr i)))))))))
      simp only [Equiv.symm_apply_apply]
      congr 1; apply Fin.ext
      simp [finSumFinEquiv_apply_right]
  have hval : unshuffleAlternating (wedgeLieCurried B A)
        ((v ∘ finCongr (add_comm q p)) ∘ finSumFinEquiv) =
      (Perm.sign π) •
        unshuffleAlternating (wedgeLieCurried B A)
          (v ∘ finSumFinEquiv ∘ Equiv.sumComm (Fin q) (Fin p)) := by
    have hperm := (unshuffleAlternating (wedgeLieCurried B A)).map_perm
      (v ∘ finSumFinEquiv ∘ Equiv.sumComm (Fin q) (Fin p)) τ
    rw [hswap, hperm]
    have hsign : Perm.sign τ = Perm.sign π := Perm.sign_permCongr _ _
    rw [hsign]
  simp only [domDomCongr_apply, wedgeLie_apply, _root_.neg_apply, smul_apply] at hcomm ⊢
  have hcancel : (v ∘ finSumFinEquiv ∘ Equiv.sumComm (Fin q) (Fin p)) ∘
        Equiv.sumComm (Fin p) (Fin q) =
      v ∘ finSumFinEquiv := by
    ext s; cases s <;> rfl
  rw [hcancel] at hcomm
  rw [hval, sign_blockSwap, negOnePow_natCast_lw, mul_comm q p]
  have h1 : unshuffleAlternating (wedgeLieCurried B A)
        (v ∘ finSumFinEquiv ∘ Equiv.sumComm (Fin q) (Fin p)) =
      -unshuffleAlternating (wedgeLieCurried A B) (v ∘ finSumFinEquiv) := by
    rw [← neg_inj, neg_neg]
    exact hcomm.symm
  rw [h1, smul_neg]

/-- First-argument currying of `wedgeLie` when both degrees are positive. -/
theorem curryLeft_wedgeLie_succ_succ {p q : ℕ} (A : g [⋀^Fin (p + 1)]→ₗ[R] g)
    (B : g [⋀^Fin (q + 1)]→ₗ[R] g) (x : g) :
    ((wedgeLie (p + 1) (q + 1) A B).domDomCongr
        (finCongr (by omega : p + 1 + (q + 1) = (p + q + 1) + 1))).curryLeft x =
      (wedgeLie p (q + 1) (A.curryLeft x) B).domDomCongr
          (finCongr (by omega : p + (q + 1) = p + q + 1)) +
        ((-1 : ℤˣ) ^ (p + 1)) •
          (wedgeLie (p + 1) q A (B.curryLeft x)).domDomCongr
            (finCongr (by omega : p + 1 + q = p + q + 1)) := by
  have hcur := curryLeft_unshuffleAlternating (wedgeLieCurried A B) x
  have h1 : (wedgeLieCurried A B).curryLeft x = wedgeLieCurried (A.curryLeft x) B := by
    ext u w; rfl
  have h2 : curryLeftCodomain (wedgeLieCurried A B) x = wedgeLieCurried A (B.curryLeft x) := by
    ext u w; rfl
  rw [h1, h2] at hcur
  ext v
  have hv := congrArg (· (v ∘ finCongr (by omega : (p + 1) + q = p + q + 1))) hcur
  simp only [curryLeft_apply_apply, domDomCongr_apply, wedgeLie_apply, add_apply, smul_apply]
    at hv ⊢
  rw [show (Matrix.vecCons x v ∘ finCongr (by omega : p + 1 + (q + 1) = (p + q + 1) + 1)) ∘
      finSumFinEquiv =
      Matrix.vecCons x (v ∘ finCongr (by omega : (p + 1) + q = p + q + 1)) ∘ finSumFinEquiv from by
    ext s
    rcases s with i | j
    · cases i using Fin.cases with
      | zero => rfl
      | succ i' => rfl
    · simp only [Function.comp_apply, finSumFinEquiv_apply_right]
      have hj1 : finCongr (by omega : p + 1 + (q + 1) = (p + q + 1) + 1) (Fin.natAdd (p + 1) j) =
          Fin.succ (⟨p + j.val, by omega⟩ : Fin (p + q + 1)) := by
        ext; simp; omega
      have hj2 : Fin.natAdd (p + 1) j = Fin.succ (⟨p + j.val, by omega⟩ : Fin ((p + 1) + q)) := by
        ext; simp; omega
      rw [hj1, hj2]
      rfl]
  rw [hv]
  congr 1

theorem curryLeft_wedgeLie_zero_succ {q : ℕ} (A : g [⋀^Fin 0]→ₗ[R] g)
    (B : g [⋀^Fin (q + 1)]→ₗ[R] g) (x : g) :
    ((wedgeLie 0 (q + 1) A B).domDomCongr (finCongr (by omega : 0 + (q + 1) = q + 1))).curryLeft x =
      (wedgeLie 0 q A (B.curryLeft x)).domDomCongr (finCongr (by omega : 0 + q = q)) := by
  ext v
  simp only [curryLeft_apply_apply, domDomCongr_apply, wedgeLie_zero_left]
  congr 2

theorem curryLeft_wedgeLie_succ_zero {p : ℕ} (A : g [⋀^Fin (p + 1)]→ₗ[R] g)
    (B : g [⋀^Fin 0]→ₗ[R] g) (x : g) :
    ((wedgeLie (p + 1) 0 A B).domDomCongr (finCongr (by omega : p + 1 + 0 = p + 1))).curryLeft x =
      (wedgeLie p 0 (A.curryLeft x) B).domDomCongr (finCongr (by omega : p + 0 = p)) := by
  ext v
  simp only [curryLeft_apply_apply, domDomCongr_apply, wedgeLie_zero_right]
  congr 2

private lemma wedgeLie_domDomCongr_left {p p' q : ℕ} (hp : p = p')
    (A : g [⋀^Fin p]→ₗ[R] g) (B : g [⋀^Fin q]→ₗ[R] g) (v : Fin (p' + q) → g) :
    wedgeLie p' q (A.domDomCongr (finCongr hp)) B v =
      wedgeLie p q A B (v ∘ finCongr (by omega : p + q = p' + q)) := by
  subst hp; simp

private lemma wedgeLie_domDomCongr_right {p q q' : ℕ} (hq : q = q')
    (A : g [⋀^Fin p]→ₗ[R] g) (B : g [⋀^Fin q]→ₗ[R] g) (v : Fin (p + q') → g) :
    wedgeLie p q' A (B.domDomCongr (finCongr hq)) v =
      wedgeLie p q A B (v ∘ finCongr (by omega : p + q = p + q')) := by
  subst hq; simp

private lemma compNR_domDomCongr_left' {p p' q : ℕ} (hp : p = p')
    (K : g [⋀^Fin p]→ₗ[R] g) (L : g [⋀^Fin q]→ₗ[R] g) (v : Fin (p' + q - 1) → g) :
    compNR p' q (K.domDomCongr (finCongr hp)) L v =
      compNR p q K L (v ∘ finCongr (by omega : p + q - 1 = p' + q - 1)) := by
  subst hp; simp

private lemma compNR_domDomCongr_right' {p q q' : ℕ} (hq : q = q')
    (K : g [⋀^Fin p]→ₗ[R] g) (L : g [⋀^Fin q]→ₗ[R] g) (v : Fin (p + q' - 1) → g) :
    compNR p q' K (L.domDomCongr (finCongr hq)) v =
      compNR p q K L (v ∘ finCongr (by omega : p + q - 1 = p + q' - 1)) := by
  subst hq; simp

omit [LieRing g] in
private lemma comp_finCongr_lw {a b c : ℕ} (h1 : b = a) (h2 : c = b) (u : Fin a → g) :
    (u ∘ finCongr h1) ∘ finCongr h2 = u ∘ finCongr (h2.trans h1) := rfl

omit [LieRing g] in
private lemma vecCons_comp_finCongr_lw {a b c : ℕ} (h1 : a = b + 1) (h2 : c = b)
    (h3 : a = c + 1) (x : g) (w : Fin b → g) :
    Matrix.vecCons x w ∘ finCongr h1 = Matrix.vecCons x (w ∘ finCongr h2) ∘ finCongr h3 := by
  subst h2; subst h1; rfl

/-- Graded Jacobi identity for `wedgeLie` in homogeneous degrees `p, q, r : ℕ`. -/
theorem wedgeLie_jacobi :
    ∀ (n p q r : ℕ), p + q + r = n →
      ∀ (A : g [⋀^Fin p]→ₗ[R] g) (B : g [⋀^Fin q]→ₗ[R] g) (C : g [⋀^Fin r]→ₗ[R] g),
        wedgeLie p (q + r) A (wedgeLie q r B C) =
          (wedgeLie (p + q) r (wedgeLie p q A B) C).domDomCongr
              (finCongr (by omega : p + q + r = p + (q + r))) +
            (((p * q : ℕ) : ℤ).negOnePow •
              (wedgeLie q (p + r) B (wedgeLie p r A C)).domDomCongr
                (finCongr (by omega : q + (p + r) = p + (q + r)))) := by
  intro n
  induction n with
  | zero =>
    intro p q r hn A B C
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    have hr : r = 0 := by omega
    subst hp hq hr
    ext v
    simp only [wedgeLie_zero_left, add_apply, domDomCongr_apply, mul_zero,
      Nat.cast_zero, Int.negOnePow_zero, one_smul]
    have h0 : ∀ u : Fin 0 → g, u = ![] := fun u ↦ Subsingleton.elim u ![]
    rw [wedgeLie_zero_left, wedgeLie_zero_left]
    simp only [h0]
    exact leibniz_lie (A ![]) (B ![]) (C ![])
  | succ n ih =>
    intro p q r hn A B C
    let lhsMap : g [⋀^Fin (n + 1)]→ₗ[R] g :=
      (wedgeLie p (q + r) A (wedgeLie q r B C)).domDomCongr (finCongr (by omega))
    let rhsMap : g [⋀^Fin (n + 1)]→ₗ[R] g :=
      (wedgeLie (p + q) r (wedgeLie p q A B) C).domDomCongr (finCongr (by omega)) +
        (((p * q : ℕ) : ℤ).negOnePow •
          (wedgeLie q (p + r) B (wedgeLie p r A C)).domDomCongr (finCongr (by omega)))
    suffices hEq : lhsMap = rhsMap by
      ext v
      have hv := congrArg (· (v ∘ finCongr (by omega : n + 1 = p + (q + r)))) hEq
      simpa only [lhsMap, rhsMap, domDomCongr_apply, add_apply, smul_apply, comp_finCongr_lw,
        finCongr_refl, Equiv.coe_refl, Function.comp_id] using hv
    apply AlternatingMap.curryLeft_injective
    ext x v
    rcases p with _ | p' <;> rcases q with _ | q' <;> rcases r with _ | r'
    · omega
    · have hrec := congrArg (· (v ∘ finCongr (by omega : 0 + (0 + r') = n)))
        (ih 0 0 r' (by omega) A B (C.curryLeft x))
      simp only [lhsMap, rhsMap, curryLeft_apply_apply, domDomCongr_apply, add_apply,
        mul_zero, Nat.cast_zero, Int.negOnePow_zero, one_smul, wedgeLie_zero_left,
        comp_finCongr_lw] at hrec ⊢
      have h1 : wedgeLie (0 + 0) (r' + 1) (wedgeLie 0 0 A B) C
            (Matrix.vecCons x v ∘ finCongr hn) =
          ⁅⁅A ![], B ![]⁆, C (Matrix.vecCons x (v ∘ finCongr (by omega : r' = n)))⁆ := by
        rw [wedgeLie_zero_left, wedgeLie_zero_left]
        congr 2; funext ⟨j, hj⟩; cases j <;> rfl
      have h2 : wedgeLie (0 + 0) r' (wedgeLie 0 0 A B) (C.curryLeft x)
            (v ∘ finCongr (by omega : 0 + 0 + r' = n)) =
          ⁅⁅A ![], B ![]⁆, C (Matrix.vecCons x (v ∘ finCongr (by omega : r' = n)))⁆ := by
        rw [wedgeLie_zero_left, wedgeLie_zero_left]; rfl
      have hv1 : Matrix.vecCons x v ∘ finCongr (by omega : r' + 1 = n + 1) =
          Matrix.vecCons x (v ∘ finCongr (by omega : r' = n)) := by
        funext ⟨j, hj⟩; cases j <;> rfl
      rw [h1, hv1]
      rw [h2] at hrec
      exact hrec
    · have hrec := congrArg (· (v ∘ finCongr (by omega : 0 + (q' + 0) = n)))
        (ih 0 q' 0 (by omega) A (B.curryLeft x) C)
      simp only [lhsMap, rhsMap, curryLeft_apply_apply, domDomCongr_apply, add_apply,
        zero_mul, Nat.cast_zero, Int.negOnePow_zero, one_smul, wedgeLie_zero_left,
        wedgeLie_zero_right, comp_finCongr_lw] at hrec ⊢
      have h1 : wedgeLie (q' + 1) (0 + 0) B (wedgeLie 0 0 A C)
            (Matrix.vecCons x v ∘ finCongr (by omega : q' + 1 + (0 + 0) = n + 1)) =
          ⁅B (Matrix.vecCons x (v ∘ finCongr (by omega : q' = n))), ⁅A ![], C ![]⁆⁆ := by
        rw [wedgeLie_zero_right, wedgeLie_zero_left]
        congr 1; congr 1; funext ⟨j, hj⟩; cases j <;> rfl
      have h2 : wedgeLie q' (0 + 0) (B.curryLeft x) (wedgeLie 0 0 A C)
            (v ∘ finCongr (by omega : q' + (0 + 0) = n)) =
          ⁅B (Matrix.vecCons x (v ∘ finCongr (by omega : q' = n))), ⁅A ![], C ![]⁆⁆ := by
        rw [wedgeLie_zero_right, wedgeLie_zero_left]; rfl
      have hv1 : Matrix.vecCons x v ∘ finCongr (by omega : q' + 1 + 0 = n + 1) =
          Matrix.vecCons x (v ∘ finCongr (by omega : q' = n)) := by
        funext ⟨j, hj⟩; cases j <;> rfl
      have hv3 : v ∘ finCongr (by omega : q' + 0 = n) =
          v ∘ finCongr (by omega : q' = n) := by funext ⟨j, hj⟩; rfl
      rw [h1, hv1]
      rw [h2, hv3] at hrec
      exact hrec
    · have hrec1 := congrArg (· (v ∘ finCongr (by omega : 0 + (q' + (r' + 1)) = n)))
        (ih 0 q' (r' + 1) (by omega) A (B.curryLeft x) C)
      have hrec2 := congrArg (· (v ∘ finCongr (by omega : 0 + (q' + 1 + r') = n)))
        (ih 0 (q' + 1) r' (by omega) A B (C.curryLeft x))
      have hL := congrArg (· (v ∘ finCongr (by omega : q' + r' + 1 = n)))
        (curryLeft_wedgeLie_succ_succ B C x)
      have hR1 := congrArg (· (v ∘ finCongr (by omega : q' + r' + 1 = n)))
        (curryLeft_wedgeLie_succ_succ ((wedgeLie 0 (q' + 1) A B).domDomCongr
          (finCongr (by omega : 0 + (q' + 1) = q' + 1))) C x)
      have hR2 := congrArg (· (v ∘ finCongr (by omega : q' + r' + 1 = n)))
        (curryLeft_wedgeLie_succ_succ B ((wedgeLie 0 (r' + 1) A C).domDomCongr
          (finCongr (by omega : 0 + (r' + 1) = r' + 1))) x)
      have hcAB := curryLeft_wedgeLie_zero_succ A B x
      have hcAC := curryLeft_wedgeLie_zero_succ A C x
      simp only [lhsMap, rhsMap, curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
        zero_mul, Nat.cast_zero, Int.negOnePow_zero, one_smul, wedgeLie_zero_left,
        comp_finCongr_lw] at hrec1 hrec2 hL hR1 hR2 ⊢
      have hL' : ⁅A ![], wedgeLie (q' + 1) (r' + 1) B C
            (Matrix.vecCons x v ∘ finCongr (by omega : q' + 1 + (r' + 1) = n + 1))⁆ =
          ⁅A ![], wedgeLie q' (r' + 1) (B.curryLeft x) C
            (v ∘ finCongr (by omega : q' + (r' + 1) = n))⁆ +
          ((-1 : ℤˣ) ^ (q' + 1)) • ⁅A ![], wedgeLie (q' + 1) r' B (C.curryLeft x)
            (v ∘ finCongr (by omega : q' + 1 + r' = n))⁆ := by
        rw [vecCons_comp_finCongr_lw (by omega) (by omega : q' + r' + 1 = n) (by omega),
          hL, lie_add, Units.smul_def, lie_zsmul, ← Units.smul_def]
      have hR1' : wedgeLie (0 + (q' + 1)) (r' + 1) (wedgeLie 0 (q' + 1) A B) C
            (Matrix.vecCons x v ∘ finCongr (by omega : 0 + (q' + 1) + (r' + 1) = n + 1)) =
          wedgeLie (0 + q') (r' + 1) (wedgeLie 0 q' A (B.curryLeft x)) C
            (v ∘ finCongr (by omega : 0 + q' + (r' + 1) = n)) +
          ((-1 : ℤˣ) ^ (q' + 1)) •
            wedgeLie (0 + (q' + 1)) r' (wedgeLie 0 (q' + 1) A B) (C.curryLeft x)
              (v ∘ finCongr (by omega : 0 + (q' + 1) + r' = n)) := by
        rw [show wedgeLie (0 + (q' + 1)) (r' + 1) (wedgeLie 0 (q' + 1) A B) C
            (Matrix.vecCons x v ∘ finCongr (by omega : 0 + (q' + 1) + (r' + 1) = n + 1)) =
            wedgeLie (q' + 1) (r' + 1)
              ((wedgeLie 0 (q' + 1) A B).domDomCongr (finCongr (by omega : 0 + (q' + 1) = q' + 1)))
              C (Matrix.vecCons x (v ∘ finCongr (by omega : q' + r' + 1 = n)) ∘
                finCongr (by omega : q' + 1 + (r' + 1) = (q' + r' + 1) + 1)) by
          rw [wedgeLie_domDomCongr_left, ← vecCons_comp_finCongr_lw (by omega) (by omega)
            (by omega)]; rfl]
        rw [hR1, hcAB, wedgeLie_domDomCongr_left, wedgeLie_domDomCongr_left]
        rfl
      have hR2' : wedgeLie (q' + 1) (0 + (r' + 1)) B (wedgeLie 0 (r' + 1) A C)
            (Matrix.vecCons x v ∘ finCongr (by omega : q' + 1 + (0 + (r' + 1)) = n + 1)) =
          wedgeLie q' (0 + (r' + 1)) (B.curryLeft x) (wedgeLie 0 (r' + 1) A C)
            (v ∘ finCongr (by omega : q' + (0 + (r' + 1)) = n)) +
          ((-1 : ℤˣ) ^ (q' + 1)) •
            wedgeLie (q' + 1) (0 + r') B (wedgeLie 0 r' A (C.curryLeft x))
              (v ∘ finCongr (by omega : q' + 1 + (0 + r') = n)) := by
        rw [show wedgeLie (q' + 1) (0 + (r' + 1)) B (wedgeLie 0 (r' + 1) A C)
            (Matrix.vecCons x v ∘ finCongr (by omega : q' + 1 + (0 + (r' + 1)) = n + 1)) =
            wedgeLie (q' + 1) (r' + 1) B
              ((wedgeLie 0 (r' + 1) A C).domDomCongr (finCongr (by omega : 0 + (r' + 1) = r' + 1)))
              (Matrix.vecCons x (v ∘ finCongr (by omega : q' + r' + 1 = n)) ∘
                finCongr (by omega : q' + 1 + (r' + 1) = (q' + r' + 1) + 1)) by
          rw [wedgeLie_domDomCongr_right, ← vecCons_comp_finCongr_lw (by omega) (by omega)
            (by omega)]; rfl]
        rw [hR2, hcAC, wedgeLie_domDomCongr_right, wedgeLie_domDomCongr_right]
        rfl
      rw [hL', hR1', hR2', hrec1, hrec2, smul_add]; abel
    · have hrec := congrArg (· (v ∘ finCongr (by omega : p' + (0 + 0) = n)))
        (ih p' 0 0 (by omega) (A.curryLeft x) B C)
      simp only [lhsMap, rhsMap, curryLeft_apply_apply, domDomCongr_apply, add_apply,
        mul_zero, Nat.cast_zero, Int.negOnePow_zero, one_smul, wedgeLie_zero_left,
        wedgeLie_zero_right, comp_finCongr_lw] at hrec ⊢
      have h1 : wedgeLie (p' + 1) (0 + 0) A (wedgeLie 0 0 B C)
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + (0 + 0) = n + 1)) =
          ⁅A (Matrix.vecCons x (v ∘ finCongr (by omega : p' = n))), ⁅B ![], C ![]⁆⁆ := by
        rw [wedgeLie_zero_right, wedgeLie_zero_left]
        congr 1; congr 1; funext ⟨j, hj⟩; cases j <;> rfl
      have h2 : wedgeLie p' (0 + 0) (A.curryLeft x) (wedgeLie 0 0 B C)
            (v ∘ finCongr (by omega : p' + (0 + 0) = n)) =
          ⁅A (Matrix.vecCons x (v ∘ finCongr (by omega : p' = n))), ⁅B ![], C ![]⁆⁆ := by
        rw [wedgeLie_zero_right, wedgeLie_zero_left]; rfl
      have hv1 : Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + 0 = n + 1) =
          Matrix.vecCons x (v ∘ finCongr (by omega : p' = n)) := by
        funext ⟨j, hj⟩; cases j <;> rfl
      have hv3 : v ∘ finCongr (by omega : p' + 0 = n) =
          v ∘ finCongr (by omega : p' = n) := by funext ⟨j, hj⟩; rfl
      rw [h1, hv1]
      rw [h2, hv3] at hrec
      exact hrec
    · have hrec1 := congrArg (· (v ∘ finCongr (by omega : p' + (0 + (r' + 1)) = n)))
        (ih p' 0 (r' + 1) (by omega) (A.curryLeft x) B C)
      have hrec2 := congrArg (· (v ∘ finCongr (by omega : p' + 1 + (0 + r') = n)))
        (ih (p' + 1) 0 r' (by omega) A B (C.curryLeft x))
      have hL := congrArg (· (v ∘ finCongr (by omega : p' + r' + 1 = n)))
        (curryLeft_wedgeLie_succ_succ A ((wedgeLie 0 (r' + 1) B C).domDomCongr
          (finCongr (by omega : 0 + (r' + 1) = r' + 1))) x)
      have hR1 := congrArg (· (v ∘ finCongr (by omega : p' + r' + 1 = n)))
        (curryLeft_wedgeLie_succ_succ ((wedgeLie (p' + 1) 0 A B).domDomCongr
          (finCongr (by omega : p' + 1 + 0 = p' + 1))) C x)
      have hR2 := congrArg (· (v ∘ finCongr (by omega : p' + r' + 1 = n)))
        (curryLeft_wedgeLie_succ_succ A C x)
      have hcBC := curryLeft_wedgeLie_zero_succ B C x
      have hcAB := curryLeft_wedgeLie_succ_zero A B x
      simp only [lhsMap, rhsMap, curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
        mul_zero, Nat.cast_zero, Int.negOnePow_zero, one_smul, wedgeLie_zero_left,
        comp_finCongr_lw] at hrec1 hrec2 hL hR1 hR2 ⊢
      have hL' : wedgeLie (p' + 1) (0 + (r' + 1)) A (wedgeLie 0 (r' + 1) B C)
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + (0 + (r' + 1)) = n + 1)) =
          wedgeLie p' (0 + (r' + 1)) (A.curryLeft x) (wedgeLie 0 (r' + 1) B C)
            (v ∘ finCongr (by omega : p' + (0 + (r' + 1)) = n)) +
          ((-1 : ℤˣ) ^ (p' + 1)) •
            wedgeLie (p' + 1) (0 + r') A (wedgeLie 0 r' B (C.curryLeft x))
              (v ∘ finCongr (by omega : p' + 1 + (0 + r') = n)) := by
        rw [show wedgeLie (p' + 1) (0 + (r' + 1)) A (wedgeLie 0 (r' + 1) B C)
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + (0 + (r' + 1)) = n + 1)) =
            wedgeLie (p' + 1) (r' + 1) A
              ((wedgeLie 0 (r' + 1) B C).domDomCongr (finCongr (by omega : 0 + (r' + 1) = r' + 1)))
              (Matrix.vecCons x (v ∘ finCongr (by omega : p' + r' + 1 = n)) ∘
                finCongr (by omega : p' + 1 + (r' + 1) = (p' + r' + 1) + 1)) by
          rw [wedgeLie_domDomCongr_right, ← vecCons_comp_finCongr_lw (by omega) (by omega)
            (by omega)]; rfl]
        rw [hL, hcBC, wedgeLie_domDomCongr_right, wedgeLie_domDomCongr_right]; rfl
      have hR1' : wedgeLie (p' + 1 + 0) (r' + 1) (wedgeLie (p' + 1) 0 A B) C
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + 0 + (r' + 1) = n + 1)) =
          wedgeLie (p' + 0) (r' + 1) (wedgeLie p' 0 (A.curryLeft x) B) C
            (v ∘ finCongr (by omega : p' + 0 + (r' + 1) = n)) +
          ((-1 : ℤˣ) ^ (p' + 1)) •
            wedgeLie (p' + 1 + 0) r' (wedgeLie (p' + 1) 0 A B) (C.curryLeft x)
              (v ∘ finCongr (by omega : p' + 1 + 0 + r' = n)) := by
        rw [show wedgeLie (p' + 1 + 0) (r' + 1) (wedgeLie (p' + 1) 0 A B) C
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + 0 + (r' + 1) = n + 1)) =
            wedgeLie (p' + 1) (r' + 1)
              ((wedgeLie (p' + 1) 0 A B).domDomCongr (finCongr (by omega : p' + 1 + 0 = p' + 1)))
              C (Matrix.vecCons x (v ∘ finCongr (by omega : p' + r' + 1 = n)) ∘
                finCongr (by omega : p' + 1 + (r' + 1) = (p' + r' + 1) + 1)) by
          rw [wedgeLie_domDomCongr_left, ← vecCons_comp_finCongr_lw (by omega) (by omega)
            (by omega)]; rfl]
        rw [hR1, hcAB, wedgeLie_domDomCongr_left, wedgeLie_domDomCongr_left]; rfl
      have hR2' : ⁅B ![], wedgeLie (p' + 1) (r' + 1) A C
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + (r' + 1) = n + 1))⁆ =
          ⁅B ![], wedgeLie p' (r' + 1) (A.curryLeft x) C
            (v ∘ finCongr (by omega : p' + (r' + 1) = n))⁆ +
          ((-1 : ℤˣ) ^ (p' + 1)) • ⁅B ![], wedgeLie (p' + 1) r' A (C.curryLeft x)
            (v ∘ finCongr (by omega : p' + 1 + r' = n))⁆ := by
        rw [vecCons_comp_finCongr_lw (by omega) (by omega : p' + r' + 1 = n) (by omega),
          hR2, lie_add, Units.smul_def, lie_zsmul, ← Units.smul_def]
      rw [hL', hR1', hR2', hrec1, hrec2, smul_add]; abel
    · have hrec1 := congrArg (· (v ∘ finCongr (by omega : p' + (q' + 1 + 0) = n)))
        (ih p' (q' + 1) 0 (by omega) (A.curryLeft x) B C)
      have hrec2 := congrArg (· (v ∘ finCongr (by omega : p' + 1 + (q' + 0) = n)))
        (ih (p' + 1) q' 0 (by omega) A (B.curryLeft x) C)
      have hL := congrArg (· (v ∘ finCongr (by omega : p' + q' + 1 = n)))
        (curryLeft_wedgeLie_succ_succ A ((wedgeLie (q' + 1) 0 B C).domDomCongr
          (finCongr (by omega : q' + 1 + 0 = q' + 1))) x)
      have hR1 := congrArg (· (v ∘ finCongr (by omega : p' + q' + 1 = n)))
        (curryLeft_wedgeLie_succ_succ A B x)
      have hR2 := congrArg (· (v ∘ finCongr (by omega : q' + p' + 1 = n)))
        (curryLeft_wedgeLie_succ_succ B ((wedgeLie (p' + 1) 0 A C).domDomCongr
          (finCongr (by omega : p' + 1 + 0 = p' + 1))) x)
      have hcBC := curryLeft_wedgeLie_succ_zero B C x
      have hcAC := curryLeft_wedgeLie_succ_zero A C x
      simp only [lhsMap, rhsMap, curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
        wedgeLie_zero_right, comp_finCongr_lw] at hrec1 hrec2 hL hR1 hR2 ⊢
      have hL' : wedgeLie (p' + 1) (q' + 1 + 0) A (wedgeLie (q' + 1) 0 B C)
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + (q' + 1 + 0) = n + 1)) =
          wedgeLie p' (q' + 1 + 0) (A.curryLeft x) (wedgeLie (q' + 1) 0 B C)
            (v ∘ finCongr (by omega : p' + (q' + 1 + 0) = n)) +
          ((-1 : ℤˣ) ^ (p' + 1)) •
            wedgeLie (p' + 1) (q' + 0) A (wedgeLie q' 0 (B.curryLeft x) C)
              (v ∘ finCongr (by omega : p' + 1 + (q' + 0) = n)) := by
        rw [show wedgeLie (p' + 1) (q' + 1 + 0) A (wedgeLie (q' + 1) 0 B C)
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + (q' + 1 + 0) = n + 1)) =
            wedgeLie (p' + 1) (q' + 1) A
              ((wedgeLie (q' + 1) 0 B C).domDomCongr (finCongr (by omega : q' + 1 + 0 = q' + 1)))
              (Matrix.vecCons x (v ∘ finCongr (by omega : p' + q' + 1 = n)) ∘
                finCongr (by omega : p' + 1 + (q' + 1) = (p' + q' + 1) + 1)) by
          rw [wedgeLie_domDomCongr_right, ← vecCons_comp_finCongr_lw (by omega) (by omega)
            (by omega)]; rfl]
        rw [hL, hcBC, wedgeLie_domDomCongr_right, wedgeLie_domDomCongr_right]; rfl
      have hR1' : ⁅wedgeLie (p' + 1) (q' + 1) A B
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + (q' + 1) + 0 = n + 1)), C ![]⁆ =
          ⁅wedgeLie p' (q' + 1) (A.curryLeft x) B
            (v ∘ finCongr (by omega : p' + (q' + 1) + 0 = n)), C ![]⁆ +
          ((-1 : ℤˣ) ^ (p' + 1)) • ⁅wedgeLie (p' + 1) q' A (B.curryLeft x)
            (v ∘ finCongr (by omega : p' + 1 + q' + 0 = n)), C ![]⁆ := by
        rw [vecCons_comp_finCongr_lw (by omega) (by omega : p' + q' + 1 = n) (by omega),
          hR1, add_lie, Units.smul_def, zsmul_lie, ← Units.smul_def]
      have hR2' : wedgeLie (q' + 1) (p' + 1 + 0) B (wedgeLie (p' + 1) 0 A C)
            (Matrix.vecCons x v ∘ finCongr (by omega : q' + 1 + (p' + 1 + 0) = n + 1)) =
          wedgeLie q' (p' + 1 + 0) (B.curryLeft x) (wedgeLie (p' + 1) 0 A C)
            (v ∘ finCongr (by omega : q' + (p' + 1 + 0) = n)) +
          ((-1 : ℤˣ) ^ (q' + 1)) •
            wedgeLie (q' + 1) (p' + 0) B (wedgeLie p' 0 (A.curryLeft x) C)
              (v ∘ finCongr (by omega : q' + 1 + (p' + 0) = n)) := by
        rw [show wedgeLie (q' + 1) (p' + 1 + 0) B (wedgeLie (p' + 1) 0 A C)
            (Matrix.vecCons x v ∘ finCongr (by omega : q' + 1 + (p' + 1 + 0) = n + 1)) =
            wedgeLie (q' + 1) (p' + 1) B
              ((wedgeLie (p' + 1) 0 A C).domDomCongr (finCongr (by omega : p' + 1 + 0 = p' + 1)))
              (Matrix.vecCons x (v ∘ finCongr (by omega : q' + p' + 1 = n)) ∘
                finCongr (by omega : q' + 1 + (p' + 1) = (q' + p' + 1) + 1)) by
          rw [wedgeLie_domDomCongr_right, ← vecCons_comp_finCongr_lw (by omega) (by omega)
            (by omega)]; rfl]
        rw [hR2, hcAC, wedgeLie_domDomCongr_right, wedgeLie_domDomCongr_right]; rfl
      have hs1 : (((p' + 1) * (q' + 1) : ℕ) : ℤ).negOnePow * ((-1 : ℤˣ) ^ (q' + 1)) =
          ((p' * (q' + 1) : ℕ) : ℤ).negOnePow := by
        rw [negOnePow_natCast_lw, negOnePow_natCast_lw, ← pow_add]
        have heq : (p' + 1) * (q' + 1) + (q' + 1) = p' * (q' + 1) + 2 * (q' + 1) := by ring
        rw [heq, pow_add, pow_mul (-1 : ℤˣ) 2, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, mul_one]
      have hs2 : ((-1 : ℤˣ) ^ (p' + 1)) * (((p' + 1) * q' : ℕ) : ℤ).negOnePow =
          (((p' + 1) * (q' + 1) : ℕ) : ℤ).negOnePow := by
        rw [negOnePow_natCast_lw, negOnePow_natCast_lw, ← pow_add]
        congr 1; ring
      rw [hL', hR1', hR2', hrec1, hrec2, smul_add, smul_add, smul_smul, smul_smul, hs1, hs2]
      abel
    · have hrec1 := congrArg (· (v ∘ finCongr (by omega : p' + (q' + 1 + (r' + 1)) = n)))
        (ih p' (q' + 1) (r' + 1) (by omega) (A.curryLeft x) B C)
      have hrec2 := congrArg (· (v ∘ finCongr (by omega : p' + 1 + (q' + (r' + 1)) = n)))
        (ih (p' + 1) q' (r' + 1) (by omega) A (B.curryLeft x) C)
      have hrec3 := congrArg (· (v ∘ finCongr (by omega : p' + 1 + (q' + 1 + r') = n)))
        (ih (p' + 1) (q' + 1) r' (by omega) A B (C.curryLeft x))
      have hL := congrArg (· (v ∘ finCongr (by omega : p' + (q' + r' + 1) + 1 = n)))
        (curryLeft_wedgeLie_succ_succ A ((wedgeLie (q' + 1) (r' + 1) B C).domDomCongr
          (finCongr (by omega : q' + 1 + (r' + 1) = (q' + r' + 1) + 1))) x)
      have hR1 := congrArg (· (v ∘ finCongr (by omega : (p' + q' + 1) + r' + 1 = n)))
        (curryLeft_wedgeLie_succ_succ ((wedgeLie (p' + 1) (q' + 1) A B).domDomCongr
          (finCongr (by omega : p' + 1 + (q' + 1) = (p' + q' + 1) + 1))) C x)
      have hR2 := congrArg (· (v ∘ finCongr (by omega : q' + (p' + r' + 1) + 1 = n)))
        (curryLeft_wedgeLie_succ_succ B ((wedgeLie (p' + 1) (r' + 1) A C).domDomCongr
          (finCongr (by omega : p' + 1 + (r' + 1) = (p' + r' + 1) + 1))) x)
      have hcBC := curryLeft_wedgeLie_succ_succ B C x
      have hcAB := curryLeft_wedgeLie_succ_succ A B x
      have hcAC := curryLeft_wedgeLie_succ_succ A C x
      simp only [lhsMap, rhsMap, curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
        comp_finCongr_lw] at hrec1 hrec2 hrec3 hL hR1 hR2 ⊢
      have hL' : wedgeLie (p' + 1) (q' + 1 + (r' + 1)) A (wedgeLie (q' + 1) (r' + 1) B C)
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + (q' + 1 + (r' + 1)) = n + 1)) =
          wedgeLie p' (q' + 1 + (r' + 1)) (A.curryLeft x) (wedgeLie (q' + 1) (r' + 1) B C)
            (v ∘ finCongr (by omega : p' + (q' + 1 + (r' + 1)) = n)) +
          ((-1 : ℤˣ) ^ (p' + 1)) •
            wedgeLie (p' + 1) (q' + (r' + 1)) A (wedgeLie q' (r' + 1) (B.curryLeft x) C)
              (v ∘ finCongr (by omega : p' + 1 + (q' + (r' + 1)) = n)) +
          ((-1 : ℤˣ) ^ (p' + 1 + (q' + 1))) •
            wedgeLie (p' + 1) (q' + 1 + r') A (wedgeLie (q' + 1) r' B (C.curryLeft x))
              (v ∘ finCongr (by omega : p' + 1 + (q' + 1 + r') = n)) := by
        rw [show wedgeLie (p' + 1) (q' + 1 + (r' + 1)) A (wedgeLie (q' + 1) (r' + 1) B C)
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + (q' + 1 + (r' + 1)) = n + 1)) =
            wedgeLie (p' + 1) ((q' + r' + 1) + 1) A
              ((wedgeLie (q' + 1) (r' + 1) B C).domDomCongr
                (finCongr (by omega : q' + 1 + (r' + 1) = (q' + r' + 1) + 1)))
              (Matrix.vecCons x (v ∘ finCongr (by omega : p' + (q' + r' + 1) + 1 = n)) ∘
                finCongr (by omega : p' + 1 + ((q' + r' + 1) + 1) =
                  (p' + (q' + r' + 1) + 1) + 1)) by
          rw [wedgeLie_domDomCongr_right, ← vecCons_comp_finCongr_lw (by omega) (by omega)
            (by omega)]; rfl]
        rw [hL, hcBC, map_add, LinearMap.map_smul_of_tower, add_apply, smul_apply,
          wedgeLie_domDomCongr_right, wedgeLie_domDomCongr_right, wedgeLie_domDomCongr_right,
          smul_add, smul_smul, ← pow_add]
        simp only [comp_finCongr_lw]
        abel
      have hR1' : wedgeLie (p' + 1 + (q' + 1)) (r' + 1) (wedgeLie (p' + 1) (q' + 1) A B) C
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + (q' + 1) + (r' + 1) = n + 1)) =
          wedgeLie (p' + (q' + 1)) (r' + 1) (wedgeLie p' (q' + 1) (A.curryLeft x) B) C
            (v ∘ finCongr (by omega : p' + (q' + 1) + (r' + 1) = n)) +
          ((-1 : ℤˣ) ^ (p' + 1)) •
            wedgeLie (p' + 1 + q') (r' + 1) (wedgeLie (p' + 1) q' A (B.curryLeft x)) C
              (v ∘ finCongr (by omega : p' + 1 + q' + (r' + 1) = n)) +
          ((-1 : ℤˣ) ^ (p' + 1 + (q' + 1))) •
            wedgeLie (p' + 1 + (q' + 1)) r' (wedgeLie (p' + 1) (q' + 1) A B) (C.curryLeft x)
              (v ∘ finCongr (by omega : p' + 1 + (q' + 1) + r' = n)) := by
        rw [show wedgeLie (p' + 1 + (q' + 1)) (r' + 1) (wedgeLie (p' + 1) (q' + 1) A B) C
            (Matrix.vecCons x v ∘ finCongr (by omega : p' + 1 + (q' + 1) + (r' + 1) = n + 1)) =
            wedgeLie ((p' + q' + 1) + 1) (r' + 1)
              ((wedgeLie (p' + 1) (q' + 1) A B).domDomCongr
                (finCongr (by omega : p' + 1 + (q' + 1) = (p' + q' + 1) + 1))) C
              (Matrix.vecCons x (v ∘ finCongr (by omega : (p' + q' + 1) + r' + 1 = n)) ∘
                finCongr (by omega : (p' + q' + 1) + 1 + (r' + 1) =
                  ((p' + q' + 1) + r' + 1) + 1)) by
          rw [wedgeLie_domDomCongr_left, ← vecCons_comp_finCongr_lw (by omega) (by omega)
            (by omega)]; rfl]
        rw [hR1, hcAB, map_add, LinearMap.map_smul_of_tower, LinearMap.add_apply,
          LinearMap.smul_apply, add_apply, smul_apply, wedgeLie_domDomCongr_left,
          wedgeLie_domDomCongr_left, wedgeLie_domDomCongr_left]
        have hpow : (-1 : ℤˣ) ^ (p' + q' + 1 + 1) = (-1 : ℤˣ) ^ (p' + 1 + (q' + 1)) := by
          congr 1; omega
        rw [hpow]
        simp only [comp_finCongr_lw]
      have hR2' : wedgeLie (q' + 1) (p' + 1 + (r' + 1)) B (wedgeLie (p' + 1) (r' + 1) A C)
            (Matrix.vecCons x v ∘ finCongr (by omega : q' + 1 + (p' + 1 + (r' + 1)) = n + 1)) =
          wedgeLie q' (p' + 1 + (r' + 1)) (B.curryLeft x) (wedgeLie (p' + 1) (r' + 1) A C)
            (v ∘ finCongr (by omega : q' + (p' + 1 + (r' + 1)) = n)) +
          ((-1 : ℤˣ) ^ (q' + 1)) •
            wedgeLie (q' + 1) (p' + (r' + 1)) B (wedgeLie p' (r' + 1) (A.curryLeft x) C)
              (v ∘ finCongr (by omega : q' + 1 + (p' + (r' + 1)) = n)) +
          ((-1 : ℤˣ) ^ (q' + 1 + (p' + 1))) •
            wedgeLie (q' + 1) (p' + 1 + r') B (wedgeLie (p' + 1) r' A (C.curryLeft x))
              (v ∘ finCongr (by omega : q' + 1 + (p' + 1 + r') = n)) := by
        rw [show wedgeLie (q' + 1) (p' + 1 + (r' + 1)) B (wedgeLie (p' + 1) (r' + 1) A C)
            (Matrix.vecCons x v ∘ finCongr (by omega : q' + 1 + (p' + 1 + (r' + 1)) = n + 1)) =
            wedgeLie (q' + 1) ((p' + r' + 1) + 1) B
              ((wedgeLie (p' + 1) (r' + 1) A C).domDomCongr
                (finCongr (by omega : p' + 1 + (r' + 1) = (p' + r' + 1) + 1)))
              (Matrix.vecCons x (v ∘ finCongr (by omega : q' + (p' + r' + 1) + 1 = n)) ∘
                finCongr (by omega : q' + 1 + ((p' + r' + 1) + 1) =
                  (q' + (p' + r' + 1) + 1) + 1)) by
          rw [wedgeLie_domDomCongr_right, ← vecCons_comp_finCongr_lw (by omega) (by omega)
            (by omega)]; rfl]
        rw [hR2, hcAC, map_add, LinearMap.map_smul_of_tower, add_apply, smul_apply,
          wedgeLie_domDomCongr_right, wedgeLie_domDomCongr_right, wedgeLie_domDomCongr_right,
          smul_add, smul_smul, ← pow_add]
        simp only [comp_finCongr_lw]
        abel
      have hs1 : (((p' + 1) * (q' + 1) : ℕ) : ℤ).negOnePow * ((-1 : ℤˣ) ^ (q' + 1)) =
          ((p' * (q' + 1) : ℕ) : ℤ).negOnePow := by
        rw [negOnePow_natCast_lw, negOnePow_natCast_lw, ← pow_add]
        have heq : (p' + 1) * (q' + 1) + (q' + 1) = p' * (q' + 1) + 2 * (q' + 1) := by ring
        rw [heq, pow_add, pow_mul (-1 : ℤˣ) 2, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, mul_one]
      have hs2 : ((-1 : ℤˣ) ^ (p' + 1)) * (((p' + 1) * q' : ℕ) : ℤ).negOnePow =
          (((p' + 1) * (q' + 1) : ℕ) : ℤ).negOnePow := by
        rw [negOnePow_natCast_lw, negOnePow_natCast_lw, ← pow_add]; congr 1; ring
      have hs3 : (((p' + 1) * (q' + 1) : ℕ) : ℤ).negOnePow * ((-1 : ℤˣ) ^ (q' + 1 + (p' + 1))) =
          ((-1 : ℤˣ) ^ (p' + 1 + (q' + 1))) * (((p' + 1) * (q' + 1) : ℕ) : ℤ).negOnePow := by
        rw [mul_comm, add_comm (q' + 1) (p' + 1)]
      rw [hL', hR1', hR2', hrec1, hrec2, hrec3]
      simp only [smul_add, smul_smul, hs1, hs2, hs3]
      abel

variable (R g) in
/-- Total Lie-wedge bracket `wedgeLieDS R g` on `AlternatingCochain R g`. -/
noncomputable def wedgeLieDS :
    AlternatingCochain R g →ₗ[R] AlternatingCochain R g →ₗ[R] AlternatingCochain R g :=
  DirectSum.toModule R ℕ (AlternatingCochain R g →ₗ[R] AlternatingCochain R g) fun p ↦
    { toFun := fun A ↦ DirectSum.toModule R ℕ (AlternatingCochain R g) fun q ↦
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (p + q)).comp (wedgeLie p q A)
      map_add' := fun A₁ A₂ ↦ by
        apply DirectSum.linearMap_ext R; intro q; ext B; simp
      map_smul' := fun c A ↦ by
        apply DirectSum.linearMap_ext R; intro q; ext B; simp }

@[simp]
theorem wedgeLieDS_lof_lof (p q : ℕ) (A : g [⋀^Fin p]→ₗ[R] g) (B : g [⋀^Fin q]→ₗ[R] g) :
    wedgeLieDS R g
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) p A)
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) q B) =
      DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (p + q) (wedgeLie p q A B) := by
  simp [wedgeLieDS]

/-- `(AlternatingCochain R g, wedgeLieDS R g)` is a graded Lie algebra of degree `0` over any
commutative ring `R`. -/
theorem isGradedLieAlgebra_wedgeLieDS :
    TauCeti.IsGradedLieAlgebra (alternatingCochainPiece R g) 0 (wedgeLieDS R g) where
  bracket_mem {p q x y} hx hy := by
    rcases p with p | m
    · obtain ⟨A, rfl⟩ := hx
      rcases q with q | n
      · obtain ⟨B, rfl⟩ := hy
        rw [wedgeLieDS_lof_lof]
        have hdeg : Int.ofNat p + Int.ofNat q + (0 : ℤ) = ((p + q : ℕ) : ℤ) := by
          change (p : ℤ) + (q : ℤ) + 0 = _; omega
        rw [hdeg]
        exact lof_mem_alternatingCochainPiece R g (p + q) (wedgeLie p q A B)
      · have hy0 : y = 0 := hy; subst hy0; simp
    · have hx0 : x = 0 := hx; subst hx0; simp
  skew {p q x y} hx hy := by
    rcases p with p | m
    · obtain ⟨A, rfl⟩ := hx
      rcases q with q | n
      · obtain ⟨B, rfl⟩ := hy
        rw [wedgeLieDS_lof_lof, wedgeLieDS_lof_lof,
          ← lof_domDomCongr_finCongr (add_comm q p) (wedgeLie q p B A), wedgeLie_skew,
          map_neg, LinearMap.map_smul_of_tower]
        simp [Int.ofNat_eq_natCast]
      · have hy0 : y = 0 := hy; subst hy0; simp
    · have hx0 : x = 0 := hx; subst hx0; simp
  jacobi {p q r x y z} hx hy hz := by
    rcases p with p | m
    · obtain ⟨A, rfl⟩ := hx
      rcases q with q | n
      · obtain ⟨B, rfl⟩ := hy
        rcases r with r | o
        · obtain ⟨C, rfl⟩ := hz
          rw [wedgeLieDS_lof_lof, wedgeLieDS_lof_lof, wedgeLieDS_lof_lof, wedgeLieDS_lof_lof,
            wedgeLieDS_lof_lof, wedgeLieDS_lof_lof, wedgeLie_jacobi (p + q + r) p q r rfl A B C,
            map_add, LinearMap.map_smul_of_tower, lof_domDomCongr_finCongr,
            lof_domDomCongr_finCongr]
          simp [Int.ofNat_eq_natCast]
        · have hz0 : z = 0 := hz; subst hz0; simp
      · have hy0 : y = 0 := hy; subst hy0; simp
    · have hx0 : x = 0 := hx; subst hx0; simp

/-- **Associator identity for `bracketAlt`**:
`([μ, K] ← compNR 2 k μ K) ∘_{NR} L - μ ∘_{NR} (K ∘_{NR} L) = (-1)^{k(l+1)} • [K, L]_∧`
in `AlternatingCochain R g`. -/
theorem compNR_bracketAlt_assoc :
    ∀ (n k l : ℕ), k + l = n →
      ∀ (K : g [⋀^Fin k]→ₗ[R] g) (L : g [⋀^Fin l]→ₗ[R] g),
        compNRDS R g
              (compNRDS R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) 2 (bracketAlt R g))
                (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K))
              (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L) -
            compNRDS R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) 2 (bracketAlt R g))
              (compNRDS R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K)
                (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L)) =
          (((k * (l + 1) : ℕ) : ℤ).negOnePow) •
            DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (k + l) (wedgeLie k l K L) := by
  intro n
  induction n with
  | zero =>
    intro k l hn K L
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk hl
    simp only [compNRDS_lof_lof, compNR_zero_left, _root_.map_zero, sub_zero, zero_mul,
      Nat.cast_zero, Int.negOnePow_zero, one_smul]
    rw [← lof_domDomCongr_finCongr (by omega : 2 + 0 - 1 + 0 - 1 = 0 + 0)]
    congr 1; ext v
    rw [domDomCongr_apply, compNR_one_left, curryLeft_compNR_zero_right, wedgeLie_zero_left]
    simp [curryLeft_apply_apply]
  | succ n ih =>
    intro k l hn K L
    rcases k with _ | k'
    · simp only [compNRDS_lof_lof, compNR_zero_left, _root_.map_zero, sub_zero, zero_mul,
        Nat.cast_zero, Int.negOnePow_zero, one_smul]
      rw [← lof_domDomCongr_finCongr (by omega : 2 + 0 - 1 + l - 1 = 0 + l)]
      congr 1; ext v
      rw [domDomCongr_apply, compNR_one_left, curryLeft_compNR_zero_right, wedgeLie_zero_left]
      simp only [domDomCongr_apply, comp_finCongr_lw]
      rw [show ![L (v ∘ finCongr (by omega : l = 0 + l))] ∘ finCongr (by omega : 1 = 2 + 0 - 1) =
          ![L (v ∘ finCongr (by omega : l = 0 + l))] by ext i; fin_cases i; rfl,
        bracketAlt_curryLeft_apply]
    · rcases l with _ | l'
      · simp only [compNRDS_lof_lof]
        rw [← lof_domDomCongr_finCongr (by omega : 2 + (k' + 1) - 1 + 0 - 1 = k' + 1 + 0),
          ← lof_domDomCongr_finCongr (by omega : 2 + (k' + 1 + 0 - 1) - 1 = k' + 1 + 0),
          ← map_sub, ← LinearMap.map_smul_of_tower]
        congr 1; ext v
        have hcur := congrArg (· (v ∘ finCongr (by omega : 0 + k' + 1 = k' + 1 + 0)))
          (curryLeft_compNR (bracketAlt R g) K (L ![]))
        simp only [sub_apply, smul_apply, domDomCongr_apply, curryLeft_apply_apply, add_apply,
          comp_finCongr_lw] at hcur ⊢
        have h1 : compNR (2 + (k' + 1) - 1) 0 (compNR 2 (k' + 1) (bracketAlt R g) K) L
              (v ∘ finCongr (by omega : 2 + (k' + 1) - 1 + 0 - 1 = k' + 1 + 0)) =
            compNR 2 (k' + 1) (bracketAlt R g) K
              (Matrix.vecCons (L ![]) (v ∘ finCongr (by omega : 0 + k' + 1 = k' + 1 + 0)) ∘
                finCongr (by omega : 2 + (k' + 1) - 1 = (0 + k' + 1) + 1)) := by
          have hc := curryLeft_compNR_zero_right
            ((compNR 2 (k' + 1) (bracketAlt R g) K).domDomCongr
              (finCongr (by omega : 2 + (k' + 1) - 1 = (k' + 1) + 1))) L
          have hcv := congrArg (· (v ∘ finCongr (by omega : k' + 1 + 1 + 0 - 1 = k' + 1 + 0))) hc
          simp only [domDomCongr_apply, curryLeft_apply_apply, comp_finCongr_lw] at hcv
          rw [compNR_domDomCongr_left'] at hcv
          have hvA : (v ∘ finCongr (by omega : k' + 1 + 1 + 0 - 1 = k' + 1 + 0)) ∘
                finCongr (by omega : 2 + (k' + 1) - 1 + 0 - 1 = k' + 1 + 1 + 0 - 1) =
              v ∘ finCongr (by omega : 2 + (k' + 1) - 1 + 0 - 1 = k' + 1 + 0) := rfl
          have hvB : Matrix.vecCons (L ![])
                (v ∘ finCongr (by omega : k' + 1 + 1 + 0 - 1 = k' + 1 + 0)) ∘
                finCongr (by omega : 2 + (k' + 1) - 1 = k' + 1 + 1) =
              Matrix.vecCons (L ![]) (v ∘ finCongr (by omega : 0 + k' + 1 = k' + 1 + 0)) ∘
                finCongr (by omega : 2 + (k' + 1) - 1 = (0 + k' + 1) + 1) := by
            funext ⟨j, hj⟩; cases j <;> rfl
          rw [hvA, hvB] at hcv
          exact hcv
        have h2 : compNR 2 (k' + 1 + 0 - 1) (bracketAlt R g) (compNR (k' + 1) 0 K L)
              (v ∘ finCongr (by omega : 2 + (k' + 1 + 0 - 1) - 1 = k' + 1 + 0)) =
            compNR 2 k' (bracketAlt R g) (K.curryLeft (L ![]))
              (v ∘ finCongr (by omega : 2 + k' - 1 = k' + 1 + 0)) := by
          rw [curryLeft_compNR_zero_right, compNR_domDomCongr_right']; rfl
        rw [h1, h2, hcur, add_sub_cancel_left, compNR_one_left, wedgeLie_zero_right]
        simp only [curryLeft_apply_apply, negOnePow_natCast_lw]
        rw [bracketAlt_pair, show (k' + 1) * (0 + 1) = k' + 1 by omega,
          ← lie_skew (K v) (L ![]), smul_neg, show (-1 : ℤˣ) ^ (k' + 1) = -((-1 : ℤˣ) ^ k') by
          rw [pow_succ, mul_neg, mul_one], Units.neg_smul, neg_neg]
        congr 2
      · simp only [compNRDS_lof_lof]
        rw [← lof_domDomCongr_finCongr
            (by omega : 2 + (k' + 1) - 1 + (l' + 1) - 1 = (k' + 1) + (l' + 1)),
          ← lof_domDomCongr_finCongr
            (by omega : 2 + ((k' + 1) + (l' + 1) - 1) - 1 = (k' + 1) + (l' + 1)),
          ← map_sub, ← LinearMap.map_smul_of_tower]
        congr 1
        let lhsM : g [⋀^Fin (n + 1)]→ₗ[R] g :=
          ((compNR (2 + (k' + 1) - 1) (l' + 1) (compNR 2 (k' + 1) (bracketAlt R g) K) L -
            (compNR 2 ((k' + 1) + (l' + 1) - 1) (bracketAlt R g) (compNR (k' + 1) (l' + 1) K L)
              ).domDomCongr (finCongr (by omega)))).domDomCongr (finCongr (by omega))
        let rhsM : g [⋀^Fin (n + 1)]→ₗ[R] g :=
          (((k' + 1) * (l' + 1 + 1) : ℕ) : ℤ).negOnePow •
            (wedgeLie (k' + 1) (l' + 1) K L).domDomCongr (finCongr (by omega))
        suffices hEq : lhsM = rhsM by
          ext v
          have hv := congrArg (· (v ∘ finCongr (by omega : n + 1 = (k' + 1) + (l' + 1)))) hEq
          simpa only [lhsM, rhsM, domDomCongr_apply, sub_apply, smul_apply, comp_finCongr_lw,
            finCongr_refl, Equiv.coe_refl, Function.comp_id] using hv
        apply AlternatingMap.curryLeft_injective
        ext x v
        have hih1 : compNR (2 + (k' + 1) - 1) l' (compNR 2 (k' + 1) (bracketAlt R g) K)
              (L.curryLeft x)
              (v ∘ finCongr (by omega : 2 + (k' + 1) - 1 + l' - 1 = n)) -
            compNR 2 (k' + 1 + l' - 1) (bracketAlt R g) (compNR (k' + 1) l' K (L.curryLeft x))
              (v ∘ finCongr (by omega : 2 + (k' + 1 + l' - 1) - 1 = n)) =
            (((k' + 1) * (l' + 1) : ℕ) : ℤ).negOnePow •
              wedgeLie (k' + 1) l' K (L.curryLeft x)
                (v ∘ finCongr (by omega : k' + 1 + l' = n)) := by
          have h := ih (k' + 1) l' (by omega) K (L.curryLeft x)
          simp only [compNRDS_lof_lof] at h
          rw [← lof_domDomCongr_finCongr (by omega : 2 + (k' + 1) - 1 + l' - 1 = k' + 1 + l'),
            ← lof_domDomCongr_finCongr (by omega : 2 + (k' + 1 + l' - 1) - 1 = k' + 1 + l'),
            ← map_sub, ← LinearMap.map_smul_of_tower] at h
          have hinj := DirectSum.of_injective (k' + 1 + l') h
          have hv := congrArg (· (v ∘ finCongr (by omega : k' + 1 + l' = n))) hinj
          simpa only [sub_apply, smul_apply, domDomCongr_apply, comp_finCongr_lw] using hv
        have hih2 : compNR (2 + k' - 1) (l' + 1) (compNR 2 k' (bracketAlt R g) (K.curryLeft x)) L
              (v ∘ finCongr (by omega : 2 + k' - 1 + (l' + 1) - 1 = n)) -
            compNR 2 (k' + (l' + 1) - 1) (bracketAlt R g) (compNR k' (l' + 1) (K.curryLeft x) L)
              (v ∘ finCongr (by omega : 2 + (k' + (l' + 1) - 1) - 1 = n)) =
            ((k' * (l' + 1 + 1) : ℕ) : ℤ).negOnePow •
              wedgeLie k' (l' + 1) (K.curryLeft x) L
                (v ∘ finCongr (by omega : k' + (l' + 1) = n)) := by
          have h := ih k' (l' + 1) (by omega) (K.curryLeft x) L
          simp only [compNRDS_lof_lof] at h
          rw [← lof_domDomCongr_finCongr (by omega : 2 + k' - 1 + (l' + 1) - 1 = k' + (l' + 1)),
            ← lof_domDomCongr_finCongr (by omega : 2 + (k' + (l' + 1) - 1) - 1 = k' + (l' + 1)),
            ← map_sub, ← LinearMap.map_smul_of_tower] at h
          have hinj := DirectSum.of_injective (k' + (l' + 1)) h
          have hv := congrArg (· (v ∘ finCongr (by omega : k' + (l' + 1) = n))) hinj
          simpa only [sub_apply, smul_apply, domDomCongr_apply, comp_finCongr_lw] using hv
        have h1assoc := congrArg (· (v ∘ finCongr (by omega : 1 + (k' + 1) - 1 + (l' + 1) - 1 = n)))
          (compNR_one_left_assoc (k' + 1) (l' + 1) (Or.inl (by omega))
            ((bracketAlt R g).curryLeft x) K L)
        simp only [domDomCongr_apply, comp_finCongr_lw] at h1assoc
        have hA1 := congrArg (· (v ∘ finCongr (by omega : k' + l' + 1 = n)))
          (curryLeft_compNR ((compNR 2 (k' + 1) (bracketAlt R g) K).domDomCongr
            (finCongr (by omega : 2 + (k' + 1) - 1 = k' + 2))) L x)
        have hA2 := congrArg (· (v ∘ finCongr (by omega : 0 + (k' + l') + 1 = n)))
          (curryLeft_compNR (bracketAlt R g) ((compNR (k' + 1) (l' + 1) K L).domDomCongr
            (finCongr (by omega : k' + 1 + (l' + 1) - 1 = k' + l' + 1))) x)
        have hcK := curryLeft_compNR (bracketAlt R g) K x
        have hcKL : ((compNR (k' + 1) (l' + 1) K L).domDomCongr
              (finCongr (by omega : k' + 1 + (l' + 1) - 1 = k' + l' + 1))).curryLeft x =
            (compNR (k' + 1) l' K (L.curryLeft x)).domDomCongr
                (finCongr (by omega : k' + 1 + l' - 1 = k' + l')) +
              ((-1 : ℤˣ) ^ l') • (compNR k' (l' + 1) (K.curryLeft x) L).domDomCongr
                (finCongr (by omega : k' + (l' + 1) - 1 = k' + l')) := by
          rcases k' with _ | k''
          · ext u
            simp only [curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
              compNR_zero_left, zero_apply, smul_zero, add_zero]
            rw [compNR_one_left, compNR_one_left]
            congr 1; ext i; fin_cases i
            simp only [Matrix.cons_val_fin_one, curryLeft_apply_apply]
            congr 1; funext ⟨j, hj⟩; cases j <;> rfl
          · ext u
            have h := congrArg (· (u ∘ finCongr (by omega : k'' + l' + 1 = k'' + 1 + l')))
              (curryLeft_compNR K L x)
            simp only [curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
              comp_finCongr_lw] at h ⊢
            rw [vecCons_comp_finCongr_lw (by omega) (by omega : k'' + l' + 1 = k'' + 1 + l')
              (by omega)]
            exact h
        have hW := congrArg (· (v ∘ finCongr (by omega : k' + l' + 1 = n)))
          (curryLeft_wedgeLie_succ_succ K L x)
        simp only [lhsM, rhsM, curryLeft_apply_apply, domDomCongr_apply, sub_apply, add_apply,
          smul_apply, comp_finCongr_lw] at hA1 hA2 hW ⊢
        have hLHS1 : compNR (2 + (k' + 1) - 1) (l' + 1) (compNR 2 (k' + 1) (bracketAlt R g) K) L
              (Matrix.vecCons x v ∘ finCongr (by omega : 2 + (k' + 1) - 1 + (l' + 1) - 1 = n + 1)) =
            compNR (2 + (k' + 1) - 1) l' (compNR 2 (k' + 1) (bracketAlt R g) K) (L.curryLeft x)
              (v ∘ finCongr (by omega : 2 + (k' + 1) - 1 + l' - 1 = n)) +
            ((-1 : ℤˣ) ^ l') • compNR (2 + k' - 1) (l' + 1)
              (compNR 2 k' (bracketAlt R g) (K.curryLeft x)) L
              (v ∘ finCongr (by omega : 2 + k' - 1 + (l' + 1) - 1 = n)) +
            ((-1 : ℤˣ) ^ (l' + k')) • compNR (1 + (k' + 1) - 1) (l' + 1)
              (compNR 1 (k' + 1) ((bracketAlt R g).curryLeft x) K) L
              (v ∘ finCongr (by omega : 1 + (k' + 1) - 1 + (l' + 1) - 1 = n)) := by
          rw [show compNR (2 + (k' + 1) - 1) (l' + 1) (compNR 2 (k' + 1) (bracketAlt R g) K) L
              (Matrix.vecCons x v ∘
                finCongr (by omega : 2 + (k' + 1) - 1 + (l' + 1) - 1 = n + 1)) =
              compNR (k' + 2) (l' + 1)
                ((compNR 2 (k' + 1) (bracketAlt R g) K).domDomCongr
                  (finCongr (by omega : 2 + (k' + 1) - 1 = k' + 2))) L
                (Matrix.vecCons x (v ∘ finCongr (by omega : k' + l' + 1 = n)) ∘
                  finCongr (by omega : k' + 2 + (l' + 1) - 1 = (k' + l' + 1) + 1)) by
            rw [compNR_domDomCongr_left', ← vecCons_comp_finCongr_lw (by omega) (by omega)
              (by omega)]; rfl]
          rw [hA1, compNR_domDomCongr_left']
          have hcK' : ((compNR 2 (k' + 1) (bracketAlt R g) K).domDomCongr
                (finCongr (by omega : 2 + (k' + 1) - 1 = k' + 2))).curryLeft x =
              (compNR 2 k' (bracketAlt R g) (K.curryLeft x)).domDomCongr
                  (finCongr (by omega : 2 + k' - 1 = k' + 1)) +
                ((-1 : ℤˣ) ^ k') •
                  (compNR 1 (k' + 1) ((bracketAlt R g).curryLeft x) K).domDomCongr
                    (finCongr (by omega : 1 + (k' + 1) - 1 = k' + 1)) := by
            ext u
            have hu := congrArg (· (u ∘ finCongr (by omega : 0 + k' + 1 = k' + 1))) hcK
            simp only [curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
              comp_finCongr_lw] at hu ⊢
            rw [vecCons_comp_finCongr_lw (by omega) (by omega : 0 + k' + 1 = k' + 1) (by omega)]
            exact hu
          rw [hcK', map_add, LinearMap.map_smul_of_tower, LinearMap.add_apply, LinearMap.smul_apply,
            add_apply, smul_apply, compNR_domDomCongr_left', compNR_domDomCongr_left', smul_add,
            smul_smul, ← pow_add]
          simp only [comp_finCongr_lw]
          abel
        have hLHS2 : compNR 2 ((k' + 1) + (l' + 1) - 1) (bracketAlt R g)
              (compNR (k' + 1) (l' + 1) K L)
              (Matrix.vecCons x v ∘ finCongr (by omega : 2 + (k' + 1 + (l' + 1) - 1) - 1 = n + 1)) =
            compNR 2 (k' + 1 + l' - 1) (bracketAlt R g) (compNR (k' + 1) l' K (L.curryLeft x))
              (v ∘ finCongr (by omega : 2 + (k' + 1 + l' - 1) - 1 = n)) +
            ((-1 : ℤˣ) ^ l') • compNR 2 (k' + (l' + 1) - 1) (bracketAlt R g)
              (compNR k' (l' + 1) (K.curryLeft x) L)
              (v ∘ finCongr (by omega : 2 + (k' + (l' + 1) - 1) - 1 = n)) +
            ((-1 : ℤˣ) ^ (k' + l')) • compNR 1 (k' + 1 + (l' + 1) - 1)
              ((bracketAlt R g).curryLeft x) (compNR (k' + 1) (l' + 1) K L)
              (v ∘ finCongr (by omega : 1 + (k' + 1 + (l' + 1) - 1) - 1 = n)) := by
          rw [show compNR 2 ((k' + 1) + (l' + 1) - 1) (bracketAlt R g)
              (compNR (k' + 1) (l' + 1) K L)
              (Matrix.vecCons x v ∘
                finCongr (by omega : 2 + (k' + 1 + (l' + 1) - 1) - 1 = n + 1)) =
              compNR 2 (k' + l' + 1) (bracketAlt R g)
                ((compNR (k' + 1) (l' + 1) K L).domDomCongr
                  (finCongr (by omega : k' + 1 + (l' + 1) - 1 = k' + l' + 1)))
                (Matrix.vecCons x (v ∘ finCongr (by omega : 0 + (k' + l') + 1 = n)) ∘
                  finCongr (by omega : 2 + (k' + l' + 1) - 1 = (0 + (k' + l') + 1) + 1)) by
            rw [compNR_domDomCongr_right', ← vecCons_comp_finCongr_lw (by omega) (by omega)
              (by omega)]; rfl]
          rw [hA2, hcKL, map_add, LinearMap.map_smul_of_tower, add_apply, smul_apply,
            compNR_domDomCongr_right', compNR_domDomCongr_right', compNR_domDomCongr_right']
          rfl
        have hRHS : wedgeLie (k' + 1) (l' + 1) K L
              (Matrix.vecCons x v ∘ finCongr (by omega : k' + 1 + (l' + 1) = n + 1)) =
            wedgeLie k' (l' + 1) (K.curryLeft x) L
              (v ∘ finCongr (by omega : k' + (l' + 1) = n)) +
            ((-1 : ℤˣ) ^ (k' + 1)) • wedgeLie (k' + 1) l' K (L.curryLeft x)
              (v ∘ finCongr (by omega : k' + 1 + l' = n)) := by
          rw [vecCons_comp_finCongr_lw (by omega) (by omega : k' + l' + 1 = n) (by omega), hW]
        have hs1 : (((k' + 1) * (l' + 1 + 1) : ℕ) : ℤ).negOnePow * ((-1 : ℤˣ) ^ (k' + 1)) =
            (((k' + 1) * (l' + 1) : ℕ) : ℤ).negOnePow := by
          rw [negOnePow_natCast_lw, negOnePow_natCast_lw, ← pow_add]
          have heq : (k' + 1) * (l' + 1 + 1) + (k' + 1) =
              (k' + 1) * (l' + 1) + 2 * (k' + 1) := by ring
          rw [heq, pow_add, pow_mul (-1 : ℤˣ) 2, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, mul_one]
        have hs2 : ((-1 : ℤˣ) ^ l') * ((k' * (l' + 1 + 1) : ℕ) : ℤ).negOnePow =
            (((k' + 1) * (l' + 1 + 1) : ℕ) : ℤ).negOnePow := by
          rw [negOnePow_natCast_lw, negOnePow_natCast_lw, ← pow_add,
            show (k' + 1) * (l' + 1 + 1) = (l' + k' * (l' + 1 + 1)) + 2 by ring,
            pow_add (-1 : ℤˣ) (l' + k' * (l' + 1 + 1)) 2, show (-1 : ℤˣ) ^ 2 = 1 by decide, mul_one]
        rw [hLHS1, hLHS2, hRHS, add_comm l' k', h1assoc]
        have hdiff : ∀ a₁ a₂ b₁ b₂ c : g,
            (a₁ + ((-1 : ℤˣ) ^ l') • b₁ + c) - (a₂ + ((-1 : ℤˣ) ^ l') • b₂ + c) =
              (a₁ - a₂) + ((-1 : ℤˣ) ^ l') • (b₁ - b₂) := fun _ _ _ _ _ ↦ by
          rw [smul_sub]; abel
        rw [hdiff, hih1, hih2, smul_add, smul_smul, smul_smul, hs1, hs2]
        abel

private lemma wedgeLie_compNR_succ_step (n p' q' r' : ℕ)
    (hn : p' + 1 + (q' + 1) + (r' + 1) = n + 1)
    (ih : ∀ (p q r : ℕ), p + q + r = n →
      ∀ (A : g [⋀^Fin p]→ₗ[R] g) (B : g [⋀^Fin q]→ₗ[R] g) (C : g [⋀^Fin r]→ₗ[R] g),
        compNRDS R g
            (wedgeLieDS R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) p A)
              (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) q B))
            (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) r C) =
          wedgeLieDS R g
              (compNRDS R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) p A)
                (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) r C))
              (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) q B) +
            (((p : ℤ) * ((r : ℤ) - 1)).negOnePow) •
              wedgeLieDS R g
                (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) p A)
                (compNRDS R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) q B)
                  (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) r C)))
    (A : g [⋀^Fin (p' + 1)]→ₗ[R] g) (B : g [⋀^Fin (q' + 1)]→ₗ[R] g)
    (C : g [⋀^Fin (r' + 1)]→ₗ[R] g) :
    compNRDS R g
        (wedgeLieDS R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (p' + 1) A)
          (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (q' + 1) B))
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (r' + 1) C) =
      wedgeLieDS R g
          (compNRDS R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (p' + 1) A)
            (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (r' + 1) C))
          (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (q' + 1) B) +
        ((((p' + 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - 1)).negOnePow) •
          wedgeLieDS R g
            (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (p' + 1) A)
            (compNRDS R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (q' + 1) B)
              (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (r' + 1) C)) := by
  simp only [wedgeLieDS_lof_lof, compNRDS_lof_lof]
  rw [← lof_domDomCongr_finCongr
      (by omega : p' + 1 + (q' + 1) + (r' + 1) - 1 = p' + 1 + (r' + 1) - 1 + (q' + 1)),
    ← lof_domDomCongr_finCongr
      (by omega : p' + 1 + (q' + 1 + (r' + 1) - 1) = p' + 1 + (r' + 1) - 1 + (q' + 1)),
    ← LinearMap.map_smul_of_tower, ← map_add]
  congr 1
  let m : ℕ := p' + q' + r' + 1
  let lhsM : g [⋀^Fin (m + 1)]→ₗ[R] g :=
    (compNR (p' + 1 + (q' + 1)) (r' + 1) (wedgeLie (p' + 1) (q' + 1) A B) C).domDomCongr
      (finCongr (by omega))
  let rhsM : g [⋀^Fin (m + 1)]→ₗ[R] g :=
    (wedgeLie (p' + 1 + (r' + 1) - 1) (q' + 1) (compNR (p' + 1) (r' + 1) A C) B).domDomCongr
      (finCongr (by omega)) +
    ((((p' + 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - 1)).negOnePow) •
      (wedgeLie (p' + 1) (q' + 1 + (r' + 1) - 1) A
        (compNR (q' + 1) (r' + 1) B C)).domDomCongr (finCongr (by omega))
  suffices hEq : lhsM = rhsM by
    ext v
    have hv := congrArg (· (v ∘ finCongr
      (by omega : m + 1 = p' + 1 + (r' + 1) - 1 + (q' + 1)))) hEq
    simpa only [lhsM, rhsM, domDomCongr_apply, add_apply, smul_apply, comp_finCongr_lw,
      finCongr_refl, Equiv.coe_refl, Function.comp_id] using hv
  apply AlternatingMap.curryLeft_injective
  ext x v
  have hihC : compNR (p' + 1 + (q' + 1)) r' (wedgeLie (p' + 1) (q' + 1) A B) (C.curryLeft x)
        (v ∘ finCongr (by omega : p' + 1 + (q' + 1) + r' - 1 = m)) =
      wedgeLie (p' + 1 + r' - 1) (q' + 1) (compNR (p' + 1) r' A (C.curryLeft x)) B
        (v ∘ finCongr (by omega : p' + 1 + r' - 1 + (q' + 1) = m)) +
      ((((p' + 1 : ℕ) : ℤ) * ((r' : ℤ) - 1)).negOnePow) •
        wedgeLie (p' + 1) (q' + 1 + r' - 1) A (compNR (q' + 1) r' B (C.curryLeft x))
          (v ∘ finCongr (by omega : p' + 1 + (q' + 1 + r' - 1) = m)) := by
    have h := ih (p' + 1) (q' + 1) r' (by omega) A B (C.curryLeft x)
    simp only [wedgeLieDS_lof_lof, compNRDS_lof_lof] at h
    rw [← lof_domDomCongr_finCongr
        (by omega : p' + 1 + (q' + 1) + r' - 1 = p' + 1 + r' - 1 + (q' + 1)),
      ← lof_domDomCongr_finCongr
        (by omega : p' + 1 + (q' + 1 + r' - 1) = p' + 1 + r' - 1 + (q' + 1)),
      ← LinearMap.map_smul_of_tower, ← map_add] at h
    have hv := congrArg (· (v ∘ finCongr (by omega : p' + 1 + r' - 1 + (q' + 1) = m)))
      (DirectSum.of_injective _ h)
    simpa only [domDomCongr_apply, add_apply, smul_apply, comp_finCongr_lw] using hv
  have hihA : compNR (p' + (q' + 1)) (r' + 1) (wedgeLie p' (q' + 1) (A.curryLeft x) B) C
        (v ∘ finCongr (by omega : p' + (q' + 1) + (r' + 1) - 1 = m)) =
      wedgeLie (p' + (r' + 1) - 1) (q' + 1) (compNR p' (r' + 1) (A.curryLeft x) C) B
        (v ∘ finCongr (by omega : p' + (r' + 1) - 1 + (q' + 1) = m)) +
      (((p' : ℤ) * (((r' + 1 : ℕ) : ℤ) - 1)).negOnePow) •
        wedgeLie p' (q' + 1 + (r' + 1) - 1) (A.curryLeft x)
          (compNR (q' + 1) (r' + 1) B C)
          (v ∘ finCongr (by omega : p' + (q' + 1 + (r' + 1) - 1) = m)) := by
    have h := ih p' (q' + 1) (r' + 1) (by omega) (A.curryLeft x) B C
    simp only [wedgeLieDS_lof_lof, compNRDS_lof_lof] at h
    rw [← lof_domDomCongr_finCongr
        (by omega : p' + (q' + 1) + (r' + 1) - 1 = p' + (r' + 1) - 1 + (q' + 1)),
      ← lof_domDomCongr_finCongr
        (by omega : p' + (q' + 1 + (r' + 1) - 1) = p' + (r' + 1) - 1 + (q' + 1)),
      ← LinearMap.map_smul_of_tower, ← map_add] at h
    have hv := congrArg (· (v ∘ finCongr (by omega : p' + (r' + 1) - 1 + (q' + 1) = m)))
      (DirectSum.of_injective _ h)
    simpa only [domDomCongr_apply, add_apply, smul_apply, comp_finCongr_lw] using hv
  have hihB : compNR (p' + 1 + q') (r' + 1) (wedgeLie (p' + 1) q' A (B.curryLeft x)) C
        (v ∘ finCongr (by omega : p' + 1 + q' + (r' + 1) - 1 = m)) =
      wedgeLie (p' + 1 + (r' + 1) - 1) q' (compNR (p' + 1) (r' + 1) A C) (B.curryLeft x)
        (v ∘ finCongr (by omega : p' + 1 + (r' + 1) - 1 + q' = m)) +
      ((((p' + 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - 1)).negOnePow) •
        wedgeLie (p' + 1) (q' + (r' + 1) - 1) A (compNR q' (r' + 1) (B.curryLeft x) C)
          (v ∘ finCongr (by omega : p' + 1 + (q' + (r' + 1) - 1) = m)) := by
    have h := ih (p' + 1) q' (r' + 1) (by omega) A (B.curryLeft x) C
    simp only [wedgeLieDS_lof_lof, compNRDS_lof_lof] at h
    rw [← lof_domDomCongr_finCongr
        (by omega : p' + 1 + q' + (r' + 1) - 1 = p' + 1 + (r' + 1) - 1 + q'),
      ← lof_domDomCongr_finCongr
        (by omega : p' + 1 + (q' + (r' + 1) - 1) = p' + 1 + (r' + 1) - 1 + q'),
      ← LinearMap.map_smul_of_tower, ← map_add] at h
    have hv := congrArg (· (v ∘ finCongr (by omega : p' + 1 + (r' + 1) - 1 + q' = m)))
      (DirectSum.of_injective _ h)
    simpa only [domDomCongr_apply, add_apply, smul_apply, comp_finCongr_lw] using hv
  have hcAC : ((compNR (p' + 1) (r' + 1) A C).domDomCongr
        (finCongr (by omega : p' + 1 + (r' + 1) - 1 = p' + r' + 1))).curryLeft x =
      (compNR (p' + 1) r' A (C.curryLeft x)).domDomCongr
          (finCongr (by omega : p' + 1 + r' - 1 = p' + r')) +
        ((-1 : ℤˣ) ^ r') • (compNR p' (r' + 1) (A.curryLeft x) C).domDomCongr
          (finCongr (by omega : p' + (r' + 1) - 1 = p' + r')) := by
    rcases p' with _ | p''
    · ext u
      simp only [curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
        compNR_zero_left, zero_apply, smul_zero, add_zero]
      rw [compNR_one_left, compNR_one_left]
      congr 1; ext i; fin_cases i
      simp only [Matrix.cons_val_fin_one, curryLeft_apply_apply]
      congr 1; funext ⟨j, hj⟩; cases j <;> rfl
    · ext u
      have h := congrArg (· (u ∘ finCongr (by omega : p'' + r' + 1 = p'' + 1 + r')))
        (curryLeft_compNR A C x)
      simp only [curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
        comp_finCongr_lw] at h ⊢
      rw [vecCons_comp_finCongr_lw (by omega) (by omega : p'' + r' + 1 = p'' + 1 + r') (by omega)]
      exact h
  have hcBC : ((compNR (q' + 1) (r' + 1) B C).domDomCongr
        (finCongr (by omega : q' + 1 + (r' + 1) - 1 = q' + r' + 1))).curryLeft x =
      (compNR (q' + 1) r' B (C.curryLeft x)).domDomCongr
          (finCongr (by omega : q' + 1 + r' - 1 = q' + r')) +
        ((-1 : ℤˣ) ^ r') • (compNR q' (r' + 1) (B.curryLeft x) C).domDomCongr
          (finCongr (by omega : q' + (r' + 1) - 1 = q' + r')) := by
    rcases q' with _ | q''
    · ext u
      simp only [curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
        compNR_zero_left, zero_apply, smul_zero, add_zero]
      rw [compNR_one_left, compNR_one_left]
      congr 1; ext i; fin_cases i
      simp only [Matrix.cons_val_fin_one, curryLeft_apply_apply]
      congr 1; funext ⟨j, hj⟩; cases j <;> rfl
    · ext u
      have h := congrArg (· (u ∘ finCongr (by omega : q'' + r' + 1 = q'' + 1 + r')))
        (curryLeft_compNR B C x)
      simp only [curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
        comp_finCongr_lw] at h ⊢
      rw [vecCons_comp_finCongr_lw (by omega) (by omega : q'' + r' + 1 = q'' + 1 + r') (by omega)]
      exact h
  have hL := congrArg (· (v ∘ finCongr (by omega : p' + q' + r' + 1 = m)))
    (curryLeft_compNR ((wedgeLie (p' + 1) (q' + 1) A B).domDomCongr
      (finCongr (by omega : p' + 1 + (q' + 1) = (p' + q') + 2))) C x)
  have hR1 := congrArg (· (v ∘ finCongr (by omega : (p' + r') + q' + 1 = m)))
    (curryLeft_wedgeLie_succ_succ ((compNR (p' + 1) (r' + 1) A C).domDomCongr
      (finCongr (by omega : p' + 1 + (r' + 1) - 1 = (p' + r') + 1))) B x)
  have hR2 := congrArg (· (v ∘ finCongr (by omega : p' + (q' + r') + 1 = m)))
    (curryLeft_wedgeLie_succ_succ A ((compNR (q' + 1) (r' + 1) B C).domDomCongr
      (finCongr (by omega : q' + 1 + (r' + 1) - 1 = (q' + r') + 1))) x)
  have hcAB := curryLeft_wedgeLie_succ_succ A B x
  simp only [lhsM, rhsM, curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
    comp_finCongr_lw] at hL hR1 hR2 ⊢
  have hLHS' : compNR (p' + 1 + (q' + 1)) (r' + 1) (wedgeLie (p' + 1) (q' + 1) A B) C
        (Matrix.vecCons x v ∘
          finCongr (by omega : p' + 1 + (q' + 1) + (r' + 1) - 1 = m + 1)) =
      compNR (p' + 1 + (q' + 1)) r' (wedgeLie (p' + 1) (q' + 1) A B) (C.curryLeft x)
        (v ∘ finCongr (by omega : p' + 1 + (q' + 1) + r' - 1 = m)) +
      ((-1 : ℤˣ) ^ r') •
        compNR (p' + (q' + 1)) (r' + 1) (wedgeLie p' (q' + 1) (A.curryLeft x) B) C
          (v ∘ finCongr (by omega : p' + (q' + 1) + (r' + 1) - 1 = m)) +
      ((-1 : ℤˣ) ^ (r' + (p' + 1))) •
        compNR (p' + 1 + q') (r' + 1) (wedgeLie (p' + 1) q' A (B.curryLeft x)) C
          (v ∘ finCongr (by omega : p' + 1 + q' + (r' + 1) - 1 = m)) := by
    rw [show compNR (p' + 1 + (q' + 1)) (r' + 1) (wedgeLie (p' + 1) (q' + 1) A B) C
        (Matrix.vecCons x v ∘
          finCongr (by omega : p' + 1 + (q' + 1) + (r' + 1) - 1 = m + 1)) =
        compNR (p' + q' + 2) (r' + 1)
          ((wedgeLie (p' + 1) (q' + 1) A B).domDomCongr
            (finCongr (by omega : p' + 1 + (q' + 1) = (p' + q') + 2))) C
          (Matrix.vecCons x (v ∘ finCongr (by omega : p' + q' + r' + 1 = m)) ∘
            finCongr (by omega : p' + q' + 2 + (r' + 1) - 1 = (p' + q' + r' + 1) + 1)) by
      rw [compNR_domDomCongr_left', ← vecCons_comp_finCongr_lw (by omega) (by omega)
        (by omega)]; rfl]
    rw [hL, compNR_domDomCongr_left']
    have hcAB' : ((wedgeLie (p' + 1) (q' + 1) A B).domDomCongr
          (finCongr (by omega : p' + 1 + (q' + 1) = (p' + q') + 2))).curryLeft x =
        (wedgeLie p' (q' + 1) (A.curryLeft x) B).domDomCongr
            (finCongr (by omega : p' + (q' + 1) = p' + q' + 1)) +
          ((-1 : ℤˣ) ^ (p' + 1)) •
            (wedgeLie (p' + 1) q' A (B.curryLeft x)).domDomCongr
              (finCongr (by omega : p' + 1 + q' = p' + q' + 1)) := by
      ext u
      have hu := congrArg (· u) hcAB
      simp only [curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply] at hu ⊢
      exact hu
    rw [hcAB', map_add, LinearMap.map_smul_of_tower, LinearMap.add_apply,
      LinearMap.smul_apply, add_apply, smul_apply, compNR_domDomCongr_left',
      compNR_domDomCongr_left', smul_add, smul_smul, ← pow_add]
    simp only [comp_finCongr_lw]
    abel
  have hR1' : wedgeLie (p' + 1 + (r' + 1) - 1) (q' + 1) (compNR (p' + 1) (r' + 1) A C) B
        (Matrix.vecCons x v ∘
          finCongr (by omega : p' + 1 + (r' + 1) - 1 + (q' + 1) = m + 1)) =
      wedgeLie (p' + 1 + r' - 1) (q' + 1) (compNR (p' + 1) r' A (C.curryLeft x)) B
        (v ∘ finCongr (by omega : p' + 1 + r' - 1 + (q' + 1) = m)) +
      ((-1 : ℤˣ) ^ r') •
        wedgeLie (p' + (r' + 1) - 1) (q' + 1) (compNR p' (r' + 1) (A.curryLeft x) C) B
          (v ∘ finCongr (by omega : p' + (r' + 1) - 1 + (q' + 1) = m)) +
      ((-1 : ℤˣ) ^ (p' + r' + 1)) •
        wedgeLie (p' + 1 + (r' + 1) - 1) q' (compNR (p' + 1) (r' + 1) A C) (B.curryLeft x)
          (v ∘ finCongr (by omega : p' + 1 + (r' + 1) - 1 + q' = m)) := by
    rw [show wedgeLie (p' + 1 + (r' + 1) - 1) (q' + 1) (compNR (p' + 1) (r' + 1) A C) B
        (Matrix.vecCons x v ∘
          finCongr (by omega : p' + 1 + (r' + 1) - 1 + (q' + 1) = m + 1)) =
        wedgeLie ((p' + r') + 1) (q' + 1)
          ((compNR (p' + 1) (r' + 1) A C).domDomCongr
            (finCongr (by omega : p' + 1 + (r' + 1) - 1 = (p' + r') + 1))) B
          (Matrix.vecCons x (v ∘ finCongr (by omega : p' + r' + q' + 1 = m)) ∘
            finCongr (by omega : (p' + r') + 1 + (q' + 1) = (p' + r' + q' + 1) + 1)) by
      rw [wedgeLie_domDomCongr_left, ← vecCons_comp_finCongr_lw (by omega) (by omega)
        (by omega)]; rfl]
    rw [hR1, hcAC, map_add, LinearMap.map_smul_of_tower, LinearMap.add_apply,
      LinearMap.smul_apply, add_apply, smul_apply,
      wedgeLie_domDomCongr_left, wedgeLie_domDomCongr_left, wedgeLie_domDomCongr_left]
    simp only [comp_finCongr_lw]
  have hR2' : wedgeLie (p' + 1) (q' + 1 + (r' + 1) - 1) A (compNR (q' + 1) (r' + 1) B C)
        (Matrix.vecCons x v ∘
          finCongr (by omega : p' + 1 + (q' + 1 + (r' + 1) - 1) = m + 1)) =
      wedgeLie p' (q' + 1 + (r' + 1) - 1) (A.curryLeft x) (compNR (q' + 1) (r' + 1) B C)
        (v ∘ finCongr (by omega : p' + (q' + 1 + (r' + 1) - 1) = m)) +
      ((-1 : ℤˣ) ^ (p' + 1)) •
        wedgeLie (p' + 1) (q' + 1 + r' - 1) A (compNR (q' + 1) r' B (C.curryLeft x))
          (v ∘ finCongr (by omega : p' + 1 + (q' + 1 + r' - 1) = m)) +
      ((-1 : ℤˣ) ^ (p' + 1 + r')) •
        wedgeLie (p' + 1) (q' + (r' + 1) - 1) A (compNR q' (r' + 1) (B.curryLeft x) C)
          (v ∘ finCongr (by omega : p' + 1 + (q' + (r' + 1) - 1) = m)) := by
    rw [show wedgeLie (p' + 1) (q' + 1 + (r' + 1) - 1) A (compNR (q' + 1) (r' + 1) B C)
        (Matrix.vecCons x v ∘
          finCongr (by omega : p' + 1 + (q' + 1 + (r' + 1) - 1) = m + 1)) =
        wedgeLie (p' + 1) ((q' + r') + 1) A
          ((compNR (q' + 1) (r' + 1) B C).domDomCongr
            (finCongr (by omega : q' + 1 + (r' + 1) - 1 = (q' + r') + 1)))
          (Matrix.vecCons x (v ∘ finCongr (by omega : p' + (q' + r') + 1 = m)) ∘
            finCongr (by omega : p' + 1 + ((q' + r') + 1) = (p' + (q' + r') + 1) + 1)) by
      rw [wedgeLie_domDomCongr_right, ← vecCons_comp_finCongr_lw (by omega) (by omega)
        (by omega)]; rfl]
    rw [hR2, hcBC, map_add, LinearMap.map_smul_of_tower, add_apply, smul_apply,
      wedgeLie_domDomCongr_right, wedgeLie_domDomCongr_right, wedgeLie_domDomCongr_right,
      smul_add, smul_smul, ← pow_add]
    simp only [comp_finCongr_lw]
    abel
  have hsA : ((-1 : ℤˣ) ^ r') * (((p' : ℤ) * (((r' + 1 : ℕ) : ℤ) - 1)).negOnePow) =
      (((p' + 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - 1)).negOnePow := by
    rw [show (((r' + 1 : ℕ) : ℤ) - 1) = (r' : ℤ) by omega,
      show ((p' : ℤ) * (r' : ℤ)) = ((p' * r' : ℕ) : ℤ) by push_cast; rfl,
      show (((p' + 1 : ℕ) : ℤ) * (r' : ℤ)) = (((p' + 1) * r' : ℕ) : ℤ) by push_cast; rfl,
      negOnePow_natCast_lw, negOnePow_natCast_lw, ← pow_add]
    congr 1; ring
  have hsB : (((p' + 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - 1)).negOnePow *
      ((-1 : ℤˣ) ^ (p' + 1)) =
      (((p' + 1 : ℕ) : ℤ) * ((r' : ℤ) - 1)).negOnePow := by
    have h1 : (((p' + 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - 1)) + ((p' + 1 : ℕ) : ℤ) =
        (((p' + 1 : ℕ) : ℤ) * ((r' : ℤ) - 1)) + 2 * ((p' + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [← negOnePow_natCast_lw, ← Int.negOnePow_add, h1, Int.negOnePow_add,
      Int.negOnePow_two_mul, mul_one]
  have hsC : ((-1 : ℤˣ) ^ (p' + r' + 1)) *
      (((p' + 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - 1)).negOnePow =
      (((p' + 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - 1)).negOnePow *
        ((-1 : ℤˣ) ^ (p' + 1 + r')) := by
    rw [mul_comm, show p' + r' + 1 = p' + 1 + r' by omega]
  have hsD : r' + (p' + 1) = p' + r' + 1 := by omega
  have hfin (t1 t2 t3 t4 t5 t6 : g)
      (s1 s2 s3 s4 s5 s6 s7 s8 s9 : ℤˣ)
      (e1 : s2 * s3 = s5) (e2 : s5 * s6 = s1) (e3 : s4 * s5 = s5 * s7)
      (e4 : s8 = s4) (e5 : s9 = s2) :
      (t1 + s1 • t2) + s2 • (t3 + s3 • t4) + s8 • (t5 + s5 • t6) =
        (t1 + s9 • t3 + s4 • t5) + s5 • (t4 + s6 • t2 + s7 • t6) := by
    simp only [smul_add, smul_smul, e4, e5, e1, e2, e3]; abel
  rw [hLHS', hR1', hR2', hihC, hihA, hihB]
  exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsA hsB hsC (by rw [hsD]) rfl

/-- **Right-insertion derivation law for `wedgeLie`**:
`[A, B]_∧ ∘_{NR} C = [A ∘_{NR} C, B]_∧ + (-1)^{p(r - 1)} • [A, B ∘_{NR} C]_∧`
in `AlternatingCochain R g`. -/
theorem wedgeLie_compNR :
    ∀ (n p q r : ℕ), p + q + r = n →
      ∀ (A : g [⋀^Fin p]→ₗ[R] g) (B : g [⋀^Fin q]→ₗ[R] g) (C : g [⋀^Fin r]→ₗ[R] g),
        compNRDS R g
            (wedgeLieDS R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) p A)
              (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) q B))
            (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) r C) =
          wedgeLieDS R g
              (compNRDS R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) p A)
                (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) r C))
              (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) q B) +
            (((p : ℤ) * ((r : ℤ) - 1)).negOnePow) •
              wedgeLieDS R g
                (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) p A)
                (compNRDS R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) q B)
                  (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) r C)) := by
  intro n
  induction n with
  | zero =>
    intro p q r hn A B C
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    have hr : r = 0 := by omega
    subst hp hq hr
    simp only [wedgeLieDS_lof_lof, compNRDS_lof_lof, Nat.add_zero]
    rw [compNR_zero_left, compNR_zero_left, compNR_zero_left]
    simp
  | succ n ih =>
    intro p q r hn A B C
    rcases p with _ | p'
    · rcases q with _ | q'
      · simp only [wedgeLieDS_lof_lof, compNRDS_lof_lof, Nat.add_zero]
        rw [compNR_zero_left, compNR_zero_left, compNR_zero_left]
        simp
      · simp only [wedgeLieDS_lof_lof, compNRDS_lof_lof, compNR_zero_left, _root_.map_zero,
          LinearMap.zero_apply, zero_add, Nat.cast_zero, zero_mul, Int.negOnePow_zero, one_smul]
        rw [← lof_domDomCongr_finCongr (by omega : 0 + (q' + 1) + r - 1 = 0 + (q' + 1 + r - 1))]
        congr 1
        have hW : wedgeLie 0 (q' + 1) A B =
            (compNR 1 (q' + 1) ((bracketAlt R g).curryLeft (A ![])) B).domDomCongr
              (finCongr (by omega : 1 + (q' + 1) - 1 = 0 + (q' + 1))) := by
          ext u; rw [wedgeLie_zero_left, domDomCongr_apply, compNR_one_left]
          simp only [curryLeft_apply_apply, bracketAlt_pair]; rfl
        have hW' : wedgeLie 0 (q' + 1 + r - 1) A (compNR (q' + 1) r B C) =
            (compNR 1 (q' + 1 + r - 1) ((bracketAlt R g).curryLeft (A ![]))
              (compNR (q' + 1) r B C)).domDomCongr
              (finCongr (by omega : 1 + (q' + 1 + r - 1) - 1 = 0 + (q' + 1 + r - 1))) := by
          ext u; rw [wedgeLie_zero_left, domDomCongr_apply, compNR_one_left]
          simp only [curryLeft_apply_apply, bracketAlt_pair]; rfl
        have ha := compNR_one_left_assoc (q' + 1) r (Or.inl (by omega))
          ((bracketAlt R g).curryLeft (A ![])) B C
        ext v
        rw [domDomCongr_apply, hW, hW', compNR_domDomCongr_left', domDomCongr_apply]
        have hav := congrArg (· (v ∘ finCongr
          (by omega : 1 + (q' + 1) - 1 + r - 1 = 0 + (q' + 1 + r - 1)))) ha
        simpa only [domDomCongr_apply, comp_finCongr_lw] using hav.symm
    · rcases q with _ | q'
      · simp only [wedgeLieDS_lof_lof, compNRDS_lof_lof, compNR_zero_left, _root_.map_zero,
          smul_zero, add_zero]
        rw [← lof_domDomCongr_finCongr (by omega : p' + 1 + 0 + r - 1 = p' + 1 + r - 1 + 0)]
        congr 1
        have hW : wedgeLie (p' + 1) 0 A B =
            -(compNR 1 (p' + 1) ((bracketAlt R g).curryLeft (B ![])) A).domDomCongr
              (finCongr (by omega : 1 + (p' + 1) - 1 = p' + 1 + 0)) := by
          ext u
          rw [wedgeLie_zero_right, _root_.neg_apply, domDomCongr_apply, compNR_one_left,
            bracketAlt_curryLeft_apply, ← lie_skew (A u) (B ![])]
          rfl
        have hW' : wedgeLie (p' + 1 + r - 1) 0 (compNR (p' + 1) r A C) B =
            -(compNR 1 (p' + 1 + r - 1) ((bracketAlt R g).curryLeft (B ![]))
              (compNR (p' + 1) r A C)).domDomCongr
              (finCongr (by omega : 1 + (p' + 1 + r - 1) - 1 = p' + 1 + r - 1 + 0)) := by
          ext u
          rw [wedgeLie_zero_right, _root_.neg_apply, domDomCongr_apply, compNR_one_left,
            bracketAlt_curryLeft_apply, ← lie_skew _ (B ![])]
          rfl
        have ha := compNR_one_left_assoc (p' + 1) r (Or.inl (by omega))
          ((bracketAlt R g).curryLeft (B ![])) A C
        ext v
        rw [domDomCongr_apply, hW, hW', map_neg, LinearMap.neg_apply, _root_.neg_apply,
          _root_.neg_apply, domDomCongr_apply, compNR_domDomCongr_left']
        congr 1
        have hav := congrArg (· (v ∘ finCongr
          (by omega : 1 + (p' + 1) - 1 + r - 1 = p' + 1 + r - 1 + 0))) ha
        simpa only [domDomCongr_apply, comp_finCongr_lw] using hav.symm
      · rcases r with _ | r'
        · simp only [wedgeLieDS_lof_lof, compNRDS_lof_lof]
          rw [← lof_domDomCongr_finCongr
              (by omega : p' + 1 + (q' + 1) + 0 - 1 = p' + 1 + 0 - 1 + (q' + 1)),
            ← lof_domDomCongr_finCongr
              (by omega : p' + 1 + (q' + 1 + 0 - 1) = p' + 1 + 0 - 1 + (q' + 1)),
            ← LinearMap.map_smul_of_tower, ← map_add]
          congr 1; ext v
          have hcur := congrArg
            (· (v ∘ finCongr (by omega : p' + q' + 1 = p' + 1 + 0 - 1 + (q' + 1))))
            (curryLeft_wedgeLie_succ_succ A B (C ![]))
          simp only [domDomCongr_apply, add_apply, smul_apply, curryLeft_apply_apply,
            comp_finCongr_lw] at hcur ⊢
          have hL : compNR (p' + 1 + (q' + 1)) 0 (wedgeLie (p' + 1) (q' + 1) A B) C
                (v ∘ finCongr (by omega : p' + 1 + (q' + 1) + 0 - 1 = p' + 1 + 0 - 1 + (q' + 1))) =
              wedgeLie (p' + 1) (q' + 1) A B
                (Matrix.vecCons (C ![])
                  (v ∘ finCongr (by omega : p' + q' + 1 = p' + 1 + 0 - 1 + (q' + 1))) ∘
                  finCongr (by omega : p' + 1 + (q' + 1) = p' + q' + 1 + 1)) := by
            have hc := curryLeft_compNR_zero_right
              ((wedgeLie (p' + 1) (q' + 1) A B).domDomCongr
                (finCongr (by omega : p' + 1 + (q' + 1) = (p' + q' + 1) + 1))) C
            have hcv := congrArg (· (v ∘ finCongr
              (by omega : p' + q' + 1 + 1 + 0 - 1 = p' + 1 + 0 - 1 + (q' + 1)))) hc
            simp only [domDomCongr_apply, curryLeft_apply_apply, comp_finCongr_lw] at hcv
            rw [compNR_domDomCongr_left'] at hcv
            have hvA : (v ∘ finCongr
                  (by omega : p' + q' + 1 + 1 + 0 - 1 = p' + 1 + 0 - 1 + (q' + 1))) ∘
                  finCongr (by omega : p' + 1 + (q' + 1) + 0 - 1 = p' + q' + 1 + 1 + 0 - 1) =
                v ∘ finCongr
                  (by omega : p' + 1 + (q' + 1) + 0 - 1 = p' + 1 + 0 - 1 + (q' + 1)) := rfl
            have hvB : Matrix.vecCons (C ![])
                  (v ∘ finCongr (by omega : p' + q' + 1 + 1 + 0 - 1 = p' + 1 + 0 - 1 + (q' + 1))) ∘
                  finCongr (by omega : p' + 1 + (q' + 1) = p' + q' + 1 + 1) =
                Matrix.vecCons (C ![])
                  (v ∘ finCongr (by omega : p' + q' + 1 = p' + 1 + 0 - 1 + (q' + 1))) ∘
                  finCongr (by omega : p' + 1 + (q' + 1) = p' + q' + 1 + 1) := by
              funext ⟨j, hj⟩; cases j <;> rfl
            rw [hvA, hvB] at hcv
            exact hcv
          rw [hL, hcur, curryLeft_compNR_zero_right, curryLeft_compNR_zero_right,
            wedgeLie_domDomCongr_left, wedgeLie_domDomCongr_right]
          have hsgn : (((p' + 1 : ℕ) : ℤ) * (((0 : ℕ) : ℤ) - 1)).negOnePow =
              (-1 : ℤˣ) ^ (p' + 1) := by
            rw [Nat.cast_zero, zero_sub, mul_neg, mul_one, Int.negOnePow_neg, negOnePow_natCast_lw]
          rw [hsgn]; rfl
        · exact wedgeLie_compNR_succ_step n p' q' r' hn ih A B C

end WedgeLie

end LieAlgebra
