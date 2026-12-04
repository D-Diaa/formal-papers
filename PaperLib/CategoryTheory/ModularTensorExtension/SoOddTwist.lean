/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddBraiding

/-!
# Ribbon Twist and Open Hopf Operators on Spinor Tensor Powers

This file defines the categorical ribbon twist `spinorPowTwist` (matching
`φ_X ≫ (drinfeldIso X).inv` of `TauCeti.balancedOfBraidedPivotal`) and the partial-trace open Hopf
operator `spinorPowOpenHopf` on `SoOddQMod.spinorPow r R s n` over any commutative ring `R` and
unit `s : Rˣ`.

Main results:
1. Explicit matrix formulas `spinorPowTwist_toMatrix` and `spinorPowOpenHopf_toMatrix`.
2. Base-change compatibility (`spinorPowTwist_baseChange`, `spinorPowOpenHopf_baseChange`).
3. Exact scalar action on highest-weight vectors (`spinorPowTwist_apply_hw` with eigenvalue
   $s^{\langle w, w \rangle + 2\langle 2\rho, w \rangle}$ and `spinorPowOpenHopf_apply_hw` with
   eigenvalue $\sum_u (s^2)^{\langle w + 2\rho, \mathrm{wt}(u) \rangle} p_{u, u}$).
4. Reduction of the double-braiding pivotal trace to the trace of `spinorPowOpenHopf`
   (`spinorPow_hopfLink_eq_trace_openHopf`).
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix Kronecker

section TwistAndHopf

private lemma perm_left_apply {α β γ R : Type*} [Fintype α] [DecidableEq β] [Semiring R]
    (e : α ≃ β) (P : Matrix β α R) (A : Matrix α γ R)
    (hP : ∀ y x, P y x = if y = e x then 1 else 0) (y : β) (x : γ) :
    (P * A) y x = A (e.symm y) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm y)]
  · simp [hP]
  · intro z _ hz
    have hne : y ≠ e z := fun h ↦ hz (e.injective (by simp [h]))
    simp [hP, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma mul_perm_apply {α β γ R : Type*} [Fintype β] [DecidableEq β] [Semiring R]
    (e : γ ≃ β) (A : Matrix α β R) (P : Matrix β γ R)
    (hP : ∀ y x, P y x = if y = e x then 1 else 0) (y : α) (x : γ) :
    (A * P) y x = A y (e x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
  · simp [hP]
  · intro z _ hz; simp [hP, hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma spinorPowDualCoeff_pivotal_cancel (r : ℕ) {R : Type*} [CommRing R] (s : Rˣ)
    (n : ℕ) (u : Fin n → Fin r → Bool) :
    ((spinorPivotalSign r R ^ n : Rˣ) : R) * (spinorPowDualCoeff r s n u : R) *
        ((spinorPowDualCoeff r s n (spinorPowRevNot n r u))⁻¹ : Rˣ) =
      (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
        ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) := by
  have hr := spinorPowDualCoeff_mul_inv_revNot r s n u
  have hsq :
      ((spinorPivotalSign r R ^ n : Rˣ) : R) * ((spinorPivotalSign r R ^ n : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← pow_add, show n + n = 2 * n by omega, pow_mul,
      spinorPivotalSign_sq, one_pow, Units.val_one]
  calc ((spinorPivotalSign r R ^ n : Rˣ) : R) * (spinorPowDualCoeff r s n u : R) *
          ((spinorPowDualCoeff r s n (spinorPowRevNot n r u))⁻¹ : Rˣ)
      = ((spinorPivotalSign r R ^ n : Rˣ) : R) *
          ((spinorPowDualCoeff r s n u *
            (spinorPowDualCoeff r s n (spinorPowRevNot n r u))⁻¹ : Rˣ) : R) := by
        rw [Units.val_mul, mul_assoc]
    _ = ((spinorPivotalSign r R ^ n : Rˣ) : R) *
          ((((-1 : Rˣ) ^ (r * (r + 1) / 2)) ^ n *
            (s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
              ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) := by
        rw [hr]
    _ = (((spinorPivotalSign r R ^ n : Rˣ) : R) * ((spinorPivotalSign r R ^ n : Rˣ) : R)) *
          (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
            ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) := by
        rw [Units.val_mul]
        exact (mul_assoc _ _ _).symm
    _ = (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) := by
        rw [hsq, one_mul]

/-- The categorical ribbon twist $\theta_n = \varphi_n \gg u_n^{-1}$ on $S^{\otimes n}$, matching
`TauCeti.balancedOfBraidedPivotal` with self-duality $(\varepsilon_n, \eta_n)$ and pivotal
isomorphism `spinorPowPivotal`. -/
def spinorPowTwist (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n) :=
  let X := SoOddQMod.spinorPow r R s n
  (SoOddQHom.tensorOneRight X).comp
    ((SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowEps r R s n)).comp
      ((SoOddQHom.tensorAssoc X X X).comp
        ((SoOddQHom.tensorHom (spinorPowBraid r R s n n) (SoOddQHom.id X)).comp
          ((SoOddQHom.tensorAssocInv X X X).comp
            ((SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowEta r R s n)).comp
              ((SoOddQHom.tensorOneRightInv X).comp (spinorPowPivotal r R s n)))))))

/-- Matrix entry formula for `spinorPowTwist`:
$(\theta_n)_{y, x} = \sum_u (s^2)^{\langle 2\rho, \mathrm{wt}(u) \rangle}
(\beta_{n, n})_{(y, u), (x, u)}$. -/
@[simp]
lemma spinorPowTwist_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ)
    (y x : Fin n → Fin r → Bool) :
    (spinorPowTwist r R s n).toMatrix y x =
      ∑ u : Fin n → Fin r → Bool,
        (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) *
          (spinorPowBraid r R s n n).toMatrix (y, u) (x, u) := by
  let X := SoOddQMod.spinorPow r R s n
  unfold spinorPowTwist
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
    spinorPowPivotal_toMatrix, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [perm_left_apply (Equiv.prodPUnit _) _ _ (SoOddQHom.tensorOneRight_toMatrix X)]
  simp only [← Matrix.mul_assoc]
  rw [mul_perm_apply (Equiv.prodPUnit _).symm _ _ (SoOddQHom.tensorOneRightInv_toMatrix X)]
  simp only [Matrix.mul_assoc, Equiv.prodPUnit_symm_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul]
    have hterm : ∀ p : (Fin n → Fin r → Bool) × (Fin n → Fin r → Bool),
        (spinorPowEps r R s n).toMatrix PUnit.unit p *
          (((SoOddQHom.tensorAssoc X X X).toMatrix *
            (((spinorPowBraid r R s n n).toMatrix ⊗ₖ
                (1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R)) *
              ((SoOddQHom.tensorAssocInv X X X).toMatrix *
                ((1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R) ⊗ₖ
                  (spinorPowEta r R s n).toMatrix)))) (y, p) (x, PUnit.unit)) =
        if p.2 = spinorPowRevNot n r p.1 then
          (spinorPowDualCoeff r s n p.1 : R) *
            ((spinorPowDualCoeff r s n (spinorPowRevNot n r p.1))⁻¹ : Rˣ) *
            (spinorPowBraid r R s n n).toMatrix (y, p.1) (x, p.1)
        else 0 := fun ⟨u, z⟩ ↦ by
      rw [perm_left_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix X X X)]
      simp only [Equiv.prodAssoc_symm_apply]
      rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single z]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one]
        have hstep : ∀ q : (Fin n → Fin r → Bool) × (Fin n → Fin r → Bool),
            ((SoOddQHom.tensorAssocInv X X X).toMatrix *
              ((1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R) ⊗ₖ
                (spinorPowEta r R s n).toMatrix)) (q, z) (x, PUnit.unit) =
            if q.1 = x ∧ q.2 = spinorPowRevNot n r z then
              (((spinorPowDualCoeff r s n z)⁻¹ : Rˣ) : R)
            else 0 := fun ⟨q1, q2⟩ ↦ by
          rw [perm_left_apply (Equiv.prodAssoc _ _ _).symm _ _
            (SoOddQHom.tensorAssocInv_toMatrix X X X)]
          simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, spinorPowEta_toMatrix]
          by_cases h1 : q1 = x <;> by_cases h2 : q2 = spinorPowRevNot n r z <;> simp [h1, h2]
        simp_rw [hstep]
        rw [Finset.sum_eq_single (x, spinorPowRevNot n r z)]
        · simp only [and_self, ↓reduceIte, spinorPowEps_toMatrix]
          by_cases hzu : z = spinorPowRevNot n r u
          · subst hzu
            have hinv : spinorPowRevNot n r (spinorPowRevNot n r u) = u :=
              (spinorPowRevNot n r).left_inv u
            simp only [hinv, ↓reduceIte]; ring
          · simp [hzu]
        · intro q _ hq
          have hcond : ¬(q.1 = x ∧ q.2 = spinorPowRevNot n r z) := fun ⟨h1, h2⟩ ↦
            hq (Prod.ext h1 h2)
          simp [hcond]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro w _ hw
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.kroneckerMap_apply, Ne.symm hw]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single (spinorPowRevNot n r u)]
    · simp only [↓reduceIte]
      rw [← mul_assoc, ← mul_assoc, spinorPowDualCoeff_pivotal_cancel]
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.kroneckerMap_apply, Ne.symm ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Base-change compatibility of `spinorPowTwist` along any ring homomorphism `φ : R →+* R'`. -/
lemma spinorPowTwist_baseChange {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (r : ℕ) (s : Rˣ) (n : ℕ) :
    (spinorPowTwist r R s n).toMatrix.map φ =
      (spinorPowTwist r R' (Units.map φ.toMonoidHom s) n).toMatrix := by
  ext y x
  rw [Matrix.map_apply, spinorPowTwist_toMatrix, spinorPowTwist_toMatrix, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_mul]
  have h1 : φ (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
      ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) =
      ((((Units.map φ.toMonoidHom s) ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
        ((SoOddQMod.spinorPow r R' (Units.map φ.toMonoidHom s) n).wt u) : R'ˣ) : R') := by
    have hwt : (SoOddQMod.spinorPow r R' (Units.map φ.toMonoidHom s) n).wt u =
        (SoOddQMod.spinorPow r R s n).wt u := by simp [SoOddQMod.spinorPow_wt]
    rw [hwt]
    change (Units.map φ.toMonoidHom
      ((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) ((SoOddQMod.spinorPow r R s n).wt u)) : R') = _
    rw [map_zpow, map_pow]
  have h2 := congrArg (fun M : Matrix _ _ R' ↦ M (y, u) (x, u))
    (spinorPowBraid_baseChange (s := s) φ r n n)
  rw [Matrix.map_apply] at h2
  rw [h1, h2]

/-- Exact ribbon twist eigenvalue on any highest-weight vector $v$ of weight $w$ in $S^{\otimes n}$:
$\theta_n(v) = s^{\langle w, w \rangle + 2\langle 2\rho, w \rangle} v$. -/
theorem spinorPowTwist_apply_hw {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {w : Fin r → ℤ}
    {v : (Fin n → Fin r → Bool) → R} (hv : IsSoOddHW (SoOddQMod.spinorPow r R s n) w v)
    (y : Fin n → Fin r → Bool) :
    ∑ x : Fin n → Fin r → Bool, (spinorPowTwist r R s n).toMatrix y x * v x =
      ((s ^ (soOddWeightDot r w w + 2 * soOddWeightDot r (soOddTwoRho r) w) : Rˣ) : R) * v y := by
  simp_rw [spinorPowTwist_toMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ u : Fin n → Fin r → Bool,
      ∑ x : Fin n → Fin r → Bool,
        (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) *
          (spinorPowBraid r R s n n).toMatrix (y, u) (x, u) * v x =
      if y = u then
        (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) *
          ((s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) * v u
      else 0 := fun u ↦ by
    calc ∑ x : Fin n → Fin r → Bool,
          (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
            ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) *
            (spinorPowBraid r R s n n).toMatrix (y, u) (x, u) * v x
        = (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
            ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) *
            ∑ x : Fin n → Fin r → Bool,
              (spinorPowBraid r R s n n).toMatrix (y, u) (x, u) * v x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
            ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) *
            (if y = u then
              ((s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s n).wt u) : Rˣ) : R) * v u
            else 0) := by
          rw [spinorPowBraid_apply_hw hv n y u u]
      _ = _ := by split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    by_cases hvy : v y = 0
    · simp [hvy]
    · have hwt : (SoOddQMod.spinorPow r R s n).wt y = w := hv.1 y hvy
      rw [hwt]
      have hpow : (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) w : Rˣ) : R) *
          ((s ^ soOddWeightDot r w w : Rˣ) : R) =
          ((s ^ (soOddWeightDot r w w + 2 * soOddWeightDot r (soOddTwoRho r) w) : Rˣ) : R) := by
        rw [← Units.val_mul]
        congr 1
        rw [← zpow_natCast s 2, ← zpow_mul, ← zpow_add, add_comm]
        simp
      rw [hpow]
  · intro u _ hu; simp [Ne.symm hu]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Open Hopf operator on $S^{\otimes a}$ obtained by taking the partial right pivotal trace over
$S^{\otimes b}$ of the double braiding composed with `id ⊗ p`. -/
def spinorPowOpenHopf {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {b : ℕ}
    (p : SoOddQHom (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s b)) (a : ℕ) :
    SoOddQHom (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinorPow r R s a) :=
  let X := SoOddQMod.spinorPow r R s a
  let Y := SoOddQMod.spinorPow r R s b
  let dbl := (spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)
  let epsP := (spinorPowEps r R s b).comp
    (SoOddQHom.tensorHom ((spinorPowPivotal r R s b).comp p) (SoOddQHom.id Y))
  (SoOddQHom.tensorOneRight X).comp
    ((SoOddQHom.tensorHom (SoOddQHom.id X) epsP).comp
      ((SoOddQHom.tensorAssoc X Y Y).comp
        ((SoOddQHom.tensorHom dbl (SoOddQHom.id Y)).comp
          ((SoOddQHom.tensorAssocInv X Y Y).comp
            ((SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowEta r R s b)).comp
              (SoOddQHom.tensorOneRightInv X))))))

/-- Matrix entry formula for `spinorPowOpenHopf`. -/
@[simp]
lemma spinorPowOpenHopf_toMatrix {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {b : ℕ}
    (p : SoOddQHom (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s b))
    (a : ℕ) (y x : Fin a → Fin r → Bool) :
    (spinorPowOpenHopf p a).toMatrix y x =
      ∑ u : Fin b → Fin r → Bool, ∑ t : Fin b → Fin r → Bool,
        (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) *
          p.toMatrix u t *
          ((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)).toMatrix (y, t) (x, u) := by
  let X := SoOddQMod.spinorPow r R s a
  let Y := SoOddQMod.spinorPow r R s b
  let dbl := (spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)
  unfold spinorPowOpenHopf
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
    spinorPowPivotal_toMatrix, Matrix.smul_mul, Matrix.one_mul]
  rw [perm_left_apply (Equiv.prodPUnit _) _ _ (SoOddQHom.tensorOneRight_toMatrix X)]
  simp only [← Matrix.mul_assoc]
  rw [mul_perm_apply (Equiv.prodPUnit _).symm _ _ (SoOddQHom.tensorOneRightInv_toMatrix X)]
  simp only [Matrix.mul_assoc, Equiv.prodPUnit_symm_apply]
  have hepsP : ∀ t z : Fin b → Fin r → Bool,
      ((spinorPowEps r R s b).toMatrix *
        ((((spinorPivotalSign r R ^ b : Rˣ) : R) • p.toMatrix) ⊗ₖ
          (1 : Matrix (Fin b → Fin r → Bool) (Fin b → Fin r → Bool) R))) PUnit.unit (t, z) =
      ((spinorPivotalSign r R ^ b : Rˣ) : R) *
        (spinorPowDualCoeff r s b (spinorPowRevNot b r z) : R) *
        p.toMatrix (spinorPowRevNot b r z) t := fun t z ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single (spinorPowRevNot b r z)]
      · simp only [spinorPowEps_toMatrix,
          show spinorPowRevNot b r (spinorPowRevNot b r z) = z from
            (spinorPowRevNot b r).left_inv z, ↓reduceIte, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
        ring
      · intro w _ hw
        have hne : z ≠ spinorPowRevNot b r w := fun h ↦
          hw (by
            have h2 := congrArg (spinorPowRevNot b r) h
            rw [show spinorPowRevNot b r (spinorPowRevNot b r w) = w from
              (spinorPowRevNot b r).left_inv w] at h2
            exact h2.symm)
        simp [spinorPowEps_toMatrix, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro w _ hw
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.kroneckerMap_apply, hw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul]
    have hterm : ∀ q : (Fin b → Fin r → Bool) × (Fin b → Fin r → Bool),
        ((spinorPowEps r R s b).toMatrix *
          ((((spinorPivotalSign r R ^ b : Rˣ) : R) • p.toMatrix) ⊗ₖ
            (1 : Matrix (Fin b → Fin r → Bool) (Fin b → Fin r → Bool) R))) PUnit.unit q *
          (((SoOddQHom.tensorAssoc X Y Y).toMatrix *
            ((dbl.toMatrix ⊗ₖ
                (1 : Matrix (Fin b → Fin r → Bool) (Fin b → Fin r → Bool) R)) *
              ((SoOddQHom.tensorAssocInv X Y Y).toMatrix *
                ((1 : Matrix (Fin a → Fin r → Bool) (Fin a → Fin r → Bool) R) ⊗ₖ
                  (spinorPowEta r R s b).toMatrix)))) (y, q) (x, PUnit.unit)) =
        (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s b).wt (spinorPowRevNot b r q.2)) : Rˣ) : R) *
          p.toMatrix (spinorPowRevNot b r q.2) q.1 *
          dbl.toMatrix (y, q.1) (x, spinorPowRevNot b r q.2) := fun ⟨t, z⟩ ↦ by
      rw [hepsP t z,
        perm_left_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix X Y Y)]
      simp only [Equiv.prodAssoc_symm_apply]
      rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single z]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one]
        have hstep : ∀ w : (Fin a → Fin r → Bool) × (Fin b → Fin r → Bool),
            ((SoOddQHom.tensorAssocInv X Y Y).toMatrix *
              ((1 : Matrix (Fin a → Fin r → Bool) (Fin a → Fin r → Bool) R) ⊗ₖ
                (spinorPowEta r R s b).toMatrix)) (w, z) (x, PUnit.unit) =
            if w.1 = x ∧ w.2 = spinorPowRevNot b r z then
              (((spinorPowDualCoeff r s b z)⁻¹ : Rˣ) : R)
            else 0 := fun ⟨w1, w2⟩ ↦ by
          rw [perm_left_apply (Equiv.prodAssoc _ _ _).symm _ _
            (SoOddQHom.tensorAssocInv_toMatrix X Y Y)]
          simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, spinorPowEta_toMatrix]
          by_cases h1 : w1 = x <;> by_cases h2 : w2 = spinorPowRevNot b r z <;> simp [h1, h2]
        simp_rw [hstep]
        rw [Finset.sum_eq_single (x, spinorPowRevNot b r z)]
        · simp only [and_self, ↓reduceIte]
          have hcancel := spinorPowDualCoeff_pivotal_cancel r s b (spinorPowRevNot b r z)
          rw [show spinorPowRevNot b r (spinorPowRevNot b r z) = z from
            (spinorPowRevNot b r).left_inv z] at hcancel
          calc ((spinorPivotalSign r R ^ b : Rˣ) : R) *
                (spinorPowDualCoeff r s b (spinorPowRevNot b r z) : R) *
                p.toMatrix (spinorPowRevNot b r z) t *
                (dbl.toMatrix (y, t) (x, spinorPowRevNot b r z) *
                  (((spinorPowDualCoeff r s b z)⁻¹ : Rˣ) : R))
              = (((spinorPivotalSign r R ^ b : Rˣ) : R) *
                  (spinorPowDualCoeff r s b (spinorPowRevNot b r z) : R) *
                  (((spinorPowDualCoeff r s b z)⁻¹ : Rˣ) : R)) *
                  p.toMatrix (spinorPowRevNot b r z) t *
                  dbl.toMatrix (y, t) (x, spinorPowRevNot b r z) := by ring
            _ = _ := by rw [hcancel]
        · intro w _ hw
          have hcond : ¬(w.1 = x ∧ w.2 = spinorPowRevNot b r z) := fun ⟨h1, h2⟩ ↦
            hw (Prod.ext h1 h2)
          simp [hcond]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro w _ hw
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.kroneckerMap_apply, Ne.symm hw]
      · intro h; exact (h (Finset.mem_univ _)).elim
    refine (Finset.sum_congr rfl fun q _ ↦ hterm q).trans ?_
    rw [Fintype.sum_prod_type_right]
    exact Fintype.sum_equiv (spinorPowRevNot b r) _ _ fun z ↦ rfl
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.kroneckerMap_apply, Ne.symm ha']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Base-change compatibility of `spinorPowOpenHopf` along any ring homomorphism `φ : R →+* R'`. -/
lemma spinorPowOpenHopf_baseChange {r b : ℕ} {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {s : Rˣ}
    (p : SoOddQHom (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s b))
    (p' : SoOddQHom (SoOddQMod.spinorPow r R' (Units.map φ.toMonoidHom s) b)
      (SoOddQMod.spinorPow r R' (Units.map φ.toMonoidHom s) b))
    (hp : p.toMatrix.map φ = p'.toMatrix) (a : ℕ) :
    (spinorPowOpenHopf p a).toMatrix.map φ = (spinorPowOpenHopf p' a).toMatrix := by
  ext y x
  rw [Matrix.map_apply, spinorPowOpenHopf_toMatrix, spinorPowOpenHopf_toMatrix, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_mul, map_mul]
  have h1 : φ (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
      ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) =
      ((((Units.map φ.toMonoidHom s) ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
        ((SoOddQMod.spinorPow r R' (Units.map φ.toMonoidHom s) b).wt u) : R'ˣ) : R') := by
    have hwt : (SoOddQMod.spinorPow r R' (Units.map φ.toMonoidHom s) b).wt u =
        (SoOddQMod.spinorPow r R s b).wt u := by simp [SoOddQMod.spinorPow_wt]
    rw [hwt]
    change (Units.map φ.toMonoidHom
      ((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) ((SoOddQMod.spinorPow r R s b).wt u)) : R') = _
    rw [map_zpow, map_pow]
  have h2 : φ (p.toMatrix u t) = p'.toMatrix u t := by
    have := congrArg (fun M : Matrix _ _ R' ↦ M u t) hp
    simpa [Matrix.map_apply] using this
  have h3 : φ (((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)).toMatrix
      (y, t) (x, u)) =
      ((spinorPowBraid r R' (Units.map φ.toMonoidHom s) b a).comp
        (spinorPowBraid r R' (Units.map φ.toMonoidHom s) a b)).toMatrix (y, t) (x, u) := by
    have hdbl : (((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)).toMatrix).map φ =
        ((spinorPowBraid r R' (Units.map φ.toMonoidHom s) b a).comp
          (spinorPowBraid r R' (Units.map φ.toMonoidHom s) a b)).toMatrix := by
      rw [SoOddQHom.comp_toMatrix, Matrix.map_mul, spinorPowBraid_baseChange,
        spinorPowBraid_baseChange, SoOddQHom.comp_toMatrix]
    have := congrArg (fun M : Matrix _ _ R' ↦ M (y, t) (x, u)) hdbl
    simpa [Matrix.map_apply] using this
  rw [h1, h2, h3]

/-- Exact scalar action of `spinorPowOpenHopf p a` on any highest-weight vector $v$ of weight $w$
in $S^{\otimes a}$:
$\mathrm{openHopf}(p)(v) = \left(\sum_u (s^2)^{\langle w + 2\rho, \mathrm{wt}(u) \rangle}
p_{u, u}\right) v$. -/
theorem spinorPowOpenHopf_apply_hw {r a b : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (p : SoOddQHom (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s b))
    {w : Fin r → ℤ} {v : (Fin a → Fin r → Bool) → R}
    (hv : IsSoOddHW (SoOddQMod.spinorPow r R s a) w v) (y : Fin a → Fin r → Bool) :
    ∑ x : Fin a → Fin r → Bool, (spinorPowOpenHopf p a).toMatrix y x * v x =
      (∑ u : Fin b → Fin r → Bool,
        (((s ^ 2) ^ soOddWeightDot r (w + soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) * p.toMatrix u u) * v y := by
  simp_rw [spinorPowOpenHopf_toMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ t : Fin b → Fin r → Bool,
      ∑ x : Fin a → Fin r → Bool,
        (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) * p.toMatrix u t *
          ((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)).toMatrix (y, t) (x, u) *
          v x =
      if t = u then
        (((s ^ 2) ^ soOddWeightDot r (w + soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) * p.toMatrix u u * v y
      else 0 := fun t ↦ by
    by_cases hput : p.toMatrix u t = 0
    · split_ifs with htu
      · subst htu; simp [hput]
      · simp [hput]
    · have hwt_ut : (SoOddQMod.spinorPow r R s b).wt u = (SoOddQMod.spinorPow r R s b).wt t :=
        p.wt_eq u t hput
      have hrho : soOddRhoLevel r ((SoOddQMod.spinorPow r R s b).wt t) =
          soOddRhoLevel r ((SoOddQMod.spinorPow r R s b).wt u) := by rw [hwt_ut]
      have hsum_x :
          ∑ x : Fin a → Fin r → Bool,
            ((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)).toMatrix (y, t) (x, u) *
              v x =
          if t = u then
            ((s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) *
              ((s ^ soOddWeightDot r ((SoOddQMod.spinorPow r R s b).wt u)
                ((SoOddQMod.spinorPow r R s a).wt y) : Rˣ) : R) * v y
          else 0 := by
        simp only [SoOddQHom.comp_toMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun x w2 ↦ (spinorPowBraid r R s b a).toMatrix (y, t) (_, w2) *
            (spinorPowBraid r R s a b).toMatrix (_, w2) (x, u) * v x)]
        calc ∑ w1 : Fin b → Fin r → Bool, ∑ w2 : Fin a → Fin r → Bool,
              ∑ x : Fin a → Fin r → Bool,
                (spinorPowBraid r R s b a).toMatrix (y, t) (w1, w2) *
                  (spinorPowBraid r R s a b).toMatrix (w1, w2) (x, u) * v x
            = ∑ w1 : Fin b → Fin r → Bool, ∑ w2 : Fin a → Fin r → Bool,
                (spinorPowBraid r R s b a).toMatrix (y, t) (w1, w2) *
                  ∑ x : Fin a → Fin r → Bool,
                    (spinorPowBraid r R s a b).toMatrix (w1, w2) (x, u) * v x := by
              refine Finset.sum_congr rfl fun w1 _ ↦ Finset.sum_congr rfl fun w2 _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
          _ = ∑ w1 : Fin b → Fin r → Bool, ∑ w2 : Fin a → Fin r → Bool,
                (spinorPowBraid r R s b a).toMatrix (y, t) (w1, w2) *
                  (if w1 = u then
                    ((s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) *
                      v w2
                  else 0) := by
              refine Finset.sum_congr rfl fun w1 _ ↦ Finset.sum_congr rfl fun w2 _ ↦ by
                rw [spinorPowBraid_apply_hw hv b w1 w2 u]
          _ = ∑ w2 : Fin a → Fin r → Bool,
                (spinorPowBraid r R s b a).toMatrix (y, t) (u, w2) *
                  (((s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) *
                    v w2) := by
              rw [Finset.sum_eq_single u]
              · simp
              · intro w1 _ hw1; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hw1]
              · intro h; exact (h (Finset.mem_univ _)).elim
          _ = ∑ w2 : Fin a → Fin r → Bool,
                (if y = w2 ∧ t = u then
                  ((s ^ soOddWeightDot r ((SoOddQMod.spinorPow r R s b).wt u)
                    ((SoOddQMod.spinorPow r R s a).wt w2) : Rˣ) : R)
                else 0) *
                  (((s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) *
                    v w2) := by
              refine Finset.sum_congr rfl fun w2 _ ↦ by
                rw [spinorPowBraid_rhoLevel_eq r b a y t u w2 hrho]
          _ = _ := by
              rw [Finset.sum_eq_single y]
              · by_cases htu : t = u
                · simp only [htu, and_self, ↓reduceIte]; ring
                · simp [htu]
              · intro w2 _ hw2; simp [Ne.symm hw2]
              · intro h; exact (h (Finset.mem_univ _)).elim
      calc ∑ x : Fin a → Fin r → Bool,
            (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
              ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) * p.toMatrix u t *
              ((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)).toMatrix (y, t) (x, u) *
              v x
          = (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
              ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) * p.toMatrix u t *
              ∑ x : Fin a → Fin r → Bool,
                ((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)).toMatrix
                  (y, t) (x, u) * v x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
        _ = _ := by
            rw [hsum_x]
            split_ifs with htu
            · subst htu
              by_cases hvy : v y = 0
              · simp [hvy]
              · have hwy : (SoOddQMod.spinorPow r R s a).wt y = w := hv.1 y hvy
                rw [hwy, soOddWeightDot_symm r ((SoOddQMod.spinorPow r R s b).wt t) w]
                have hpow :
                    (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
                      ((SoOddQMod.spinorPow r R s b).wt t) : Rˣ) : R) *
                    (((s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt t) : Rˣ) : R) *
                      ((s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt t) : Rˣ) : R)) =
                    (((s ^ 2) ^ soOddWeightDot r (w + soOddTwoRho r)
                      ((SoOddQMod.spinorPow r R s b).wt t) : Rˣ) : R) := by
                  have hsq : s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt t) *
                      s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt t) =
                      (s ^ 2) ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt t) := by
                    rw [← zpow_add, ← zpow_natCast s 2, ← zpow_mul]
                    congr 1; push_cast; ring
                  rw [← Units.val_mul, ← Units.val_mul]
                  congr 1
                  rw [hsq, soOddWeightDot_add_left, zpow_add, mul_comm]
                calc (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
                      ((SoOddQMod.spinorPow r R s b).wt t) : Rˣ) : R) * p.toMatrix t t *
                      (((s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt t) : Rˣ) : R) *
                        ((s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt t) : Rˣ) : R) *
                        v y)
                    = ((((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
                        ((SoOddQMod.spinorPow r R s b).wt t) : Rˣ) : R) *
                        (((s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt t) : Rˣ) : R) *
                          ((s ^ soOddWeightDot r w
                            ((SoOddQMod.spinorPow r R s b).wt t) : Rˣ) : R))) *
                        p.toMatrix t t * v y := by ring
                  _ = _ := by rw [hpow]
            · ring
  simp_rw [hinner]
  rw [Finset.sum_eq_single u]
  · simp
  · intro t _ ht; simp [ht]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The pivotal trace of `(q ⊗ p) ∘ β_{b, a} ∘ β_{a, b}` on $S^{\otimes a} \otimes S^{\otimes b}$
equals the pivotal trace of `q ∘ openHopf(p, a)` on $S^{\otimes a}$. -/
theorem spinorPow_hopfLink_eq_trace_openHopf {r a b : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (q : SoOddQHom (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinorPow r R s a))
    (p : SoOddQHom (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s b)) :
    Matrix.trace
        (((SoOddQMod.spinorPow r R s a).tensor (SoOddQMod.spinorPow r R s b)).kTwoRhoOp *
          ((SoOddQHom.tensorHom q p).comp
            ((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b))).toMatrix) =
      Matrix.trace
        ((SoOddQMod.spinorPow r R s a).kTwoRhoOp *
          (q.comp (spinorPowOpenHopf p a)).toMatrix) := by
  simp only [Matrix.trace, Matrix.diag, SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hL : ∀ u : Fin b → Fin r → Bool,
      (((SoOddQMod.spinorPow r R s a).tensor (SoOddQMod.spinorPow r R s b)).kTwoRhoOp *
        ((q.toMatrix ⊗ₖ p.toMatrix) *
          ((spinorPowBraid r R s b a).toMatrix * (spinorPowBraid r R s a b).toMatrix)))
        (x, u) (x, u) =
      (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
        ((SoOddQMod.spinorPow r R s a).wt x) : Rˣ) : R) *
      (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
        ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) *
      ∑ y : Fin a → Fin r → Bool, ∑ t : Fin b → Fin r → Bool,
        q.toMatrix x y * p.toMatrix u t *
          ((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)).toMatrix
            (y, t) (x, u) := fun u ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (x, u)]
    · simp only [SoOddQMod.kTwoRhoOp_apply, ↓reduceIte, SoOddQMod.tensor_wt,
        soOddWeightDot_add_right, zpow_add, Units.val_mul, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, SoOddQHom.comp_toMatrix]
    · intro k _ hk; simp [SoOddQMod.kTwoRhoOp_apply, Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hR :
      ((SoOddQMod.spinorPow r R s a).kTwoRhoOp *
        (q.toMatrix * (spinorPowOpenHopf p a).toMatrix)) x x =
      (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
        ((SoOddQMod.spinorPow r R s a).wt x) : Rˣ) : R) *
      ∑ y : Fin a → Fin r → Bool, q.toMatrix x y *
        ∑ u : Fin b → Fin r → Bool, ∑ t : Fin b → Fin r → Bool,
          (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
            ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) * p.toMatrix u t *
            ((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)).toMatrix
              (y, t) (x, u) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp only [SoOddQMod.kTwoRhoOp_apply, ↓reduceIte, Matrix.mul_apply,
        spinorPowOpenHopf_toMatrix]
    · intro k _ hk; simp [SoOddQMod.kTwoRhoOp_apply, Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hL, hR]
  rw [Finset.sum_congr rfl fun u _ ↦ mul_assoc _ _ _, ← Finset.mul_sum]
  congr 1
  calc ∑ u : Fin b → Fin r → Bool,
        (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) *
        ∑ y : Fin a → Fin r → Bool, ∑ t : Fin b → Fin r → Bool,
          q.toMatrix x y * p.toMatrix u t *
            ((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)).toMatrix (y, t) (x, u)
      = ∑ u : Fin b → Fin r → Bool, ∑ y : Fin a → Fin r → Bool, ∑ t : Fin b → Fin r → Bool,
          q.toMatrix x y *
            ((((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
              ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) * p.toMatrix u t *
              ((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)).toMatrix
                (y, t) (x, u)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ = ∑ y : Fin a → Fin r → Bool, ∑ u : Fin b → Fin r → Bool, ∑ t : Fin b → Fin r → Bool,
          q.toMatrix x y *
            ((((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
              ((SoOddQMod.spinorPow r R s b).wt u) : Rˣ) : R) * p.toMatrix u t *
              ((spinorPowBraid r R s b a).comp (spinorPowBraid r R s a b)).toMatrix
                (y, t) (x, u)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]

end TwistAndHopf

end CategoryTheory
