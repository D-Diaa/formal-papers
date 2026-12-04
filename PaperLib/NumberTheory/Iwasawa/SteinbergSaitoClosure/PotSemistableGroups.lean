/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Congruence Level-Structure Groups $\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})$ ($r \ge 1$)

Proved unconditionally under standard Lean axioms (`[propext, Classical.choice, Quot.sound]` only,
zero custom axioms or placeholders), for **all primes $p \ge 2$** and **all level exponents
$r \ge 1$**, this module establishes the exact group-theoretic structure of the finite level-$p^r$
modular congruence group $\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})$ and its canonical subgroup tower:

1. **Mod-$p$ & Step Reduction Surjections and Principal Congruence Kernel**
   (`gl2ReductionHom`, `gl2StepReductionHom`, `surjective_gl2ReductionHom`,
   `surjective_gl2StepReductionHom`, `natCard_ker_gl2ReductionHom`):
   Proves surjectivity of $\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z}) \twoheadrightarrow
   \mathrm{GL}_2(\mathbb{F}_p)$ and $\mathrm{GL}_2(\mathbb{Z}/p^{r+1}\mathbb{Z})
   \twoheadrightarrow \mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})$ and identifies the principal
   congruence kernel $I + p M_2(\mathbb{Z}/p^{r - 1}\mathbb{Z})$ of exact order $p^{4(r - 1)}$.
2. **Exact Orders of $\mathrm{GL}_2$, $\mathrm{SL}_2$, and Unit Groups mod $p^r$**
   (`natCard_gl2_zmod_prime`, `natCard_gl2_zmod_primePow`, `fintypeCard_gl2_zmod_primePow`,
   `surjective_gl2DetHom`, `natCard_units_zmod_primePow`, `natCard_sl2_zmod_primePow`):
   Establishes $|\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})| = (p^2 - 1)(p^2 - p) p^{4(r - 1)}$ and
   $|\mathrm{SL}_2(\mathbb{Z}/p^r\mathbb{Z})| = (p^2 - 1) p \cdot p^{3(r - 1)}$ (including
   $|\mathrm{SL}_2(\mathbb{F}_3)| = 24$, the binary tetrahedral group $2.A_4$).
3. **Borel, Split Cartan, and Unipotent Congruence Subgroups & Exact Coset Index**
   (`borelCongruenceSubgroup`, `splitCartanCongruenceSubgroup`, `unipotentCongruenceSubgroup`,
   `natCard_borelCongruenceSubgroup`, `index_borelCongruenceSubgroup`,
   `natCard_splitCartanCongruenceSubgroup`, `natCard_unipotentCongruenceSubgroup`):
   Proves $|B_0(p^r)| = (p - 1)^2 p^{3r - 2}$, $|T(p^r)| = (p - 1)^2 p^{2(r - 1)}$,
   $|N(p^r)| = p^r$, and $[\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z}) : B_0(p^r)] =
   (p + 1) p^{r - 1} = |\mathbb{P}^1(\mathbb{Z}/p^r\mathbb{Z})|$.

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, LNM **349** (1973),
  143--316, MR0337993.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Ann. Math. Studies **108**,
  Princeton Univ. Press, 1985, MR0772569.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
  Japan **11**, Princeton Univ. Press, 1971, MR0314766.
-/

public section
noncomputable section

open Matrix Matrix.GeneralLinearGroup
open scoped Matrix MatrixGroups

namespace PaperLib.NumberTheory.Iwasawa.SteinbergSaitoClosure

/-! ### 1. Reduction Surjections and Principal Congruence Kernel -/

section ReductionAndKernel

/-- Reduction homomorphism $\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z}) \to
\mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$ for any natural $p$ and exponent $r \ge 1$. -/
@[expose] def gl2ReductionHom (p : ℕ) (r : ℕ) (hr : 1 ≤ r) :
    GL (Fin 2) (ZMod (p ^ r)) →* GL (Fin 2) (ZMod p) :=
  Units.map
    ((ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)).mapMatrix :
      Matrix (Fin 2) (Fin 2) (ZMod (p ^ r)) →+* Matrix (Fin 2) (Fin 2) (ZMod p)).toMonoidHom

@[simp]
theorem gl2ReductionHom_apply_entry (p : ℕ) (r : ℕ) (hr : 1 ≤ r)
    (g : GL (Fin 2) (ZMod (p ^ r))) (i j : Fin 2) :
    ((gl2ReductionHom p r hr g : Matrix (Fin 2) (Fin 2) (ZMod p)) i j) =
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
        ((g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))) i j) :=
  rfl

/-- Step reduction homomorphism $\mathrm{GL}_2(\mathbb{Z}/p^{r+1}\mathbb{Z}) \to
\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})$ in the inverse level tower. -/
@[expose] def gl2StepReductionHom (p r : ℕ) :
    GL (Fin 2) (ZMod (p ^ (r + 1))) →* GL (Fin 2) (ZMod (p ^ r)) :=
  Units.map
    ((ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))).mapMatrix :
      Matrix (Fin 2) (Fin 2) (ZMod (p ^ (r + 1))) →+*
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))).toMonoidHom

/-- Helper: an element of `ZMod (p ^ r)` (`r ≥ 1`) is a unit iff its reduction mod `p` is nonzero.
-/
private theorem isUnit_zmod_primePow_iff (p : ℕ) [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r)
    (x : ZMod (p ^ r)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x ≠ 0 := by
  have hpr : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  have hr0 : r ≠ 0 := by omega
  have hcast : ZMod.castHom (dvd_pow_self p hr0) (ZMod p) x = (x.val : ZMod p) := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p hr0) (ZMod p)) (ZMod.natCast_zmod_val x)
    simpa only [map_natCast] using h1.symm
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, hcast, ne_eq,
    ZMod.natCast_eq_zero_iff]
  constructor
  · intro hcop hdvd
    have h1 : p ∣ Nat.gcd x.val (p ^ r) := Nat.dvd_gcd hdvd (dvd_pow_self p hr0)
    rw [hcop] at h1
    exact hp.out.not_dvd_one h1
  · intro hndvd
    exact ((hp.out.coprime_iff_not_dvd.mpr hndvd).symm).pow_right r

/-- Exact surjectivity of $\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z}) \twoheadrightarrow
\mathrm{GL}_2(\mathbb{F}_p)$ for every prime $p$ and $r \ge 1$. -/
theorem surjective_gl2ReductionHom (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (hr : 1 ≤ r) :
    Function.Surjective (gl2ReductionHom p r hr) := by
  intro A
  let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r)) :=
    Matrix.of fun i j ↦ (((A : Matrix (Fin 2) (Fin 2) (ZMod p)) i j).val : ZMod (p ^ r))
  have hM_red :
      (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)).mapMatrix M =
        (A : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply, map_natCast,
      ZMod.natCast_zmod_val]
  have hdet_red :
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) M.det =
        (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det := by
    rw [RingHom.map_det, hM_red]
  have hdet_ne : (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero
  have hdet_unit : IsUnit M.det :=
    (isUnit_zmod_primePow_iff p hr M.det).mpr (hdet_red.symm ▸ hdet_ne)
  refine ⟨Matrix.nonsingInvUnit M hdet_unit, Units.ext ?_⟩
  change (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)).mapMatrix M =
    (A : Matrix (Fin 2) (Fin 2) (ZMod p))
  exact hM_red

/-- Exact surjectivity of the step reduction $\mathrm{GL}_2(\mathbb{Z}/p^{r+1}\mathbb{Z})
\twoheadrightarrow \mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})$ for every prime $p$ and $r \ge 1$. -/
theorem surjective_gl2StepReductionHom (p : ℕ) [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) :
    Function.Surjective (gl2StepReductionHom p r) := by
  have hpr : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  intro A
  let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (r + 1))) :=
    Matrix.of fun i j ↦ (((A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))) i j).val : ZMod (p ^ (r + 1)))
  have hM_red :
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))).mapMatrix M =
        (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply, map_natCast,
      ZMod.natCast_zmod_val]
  have hdet_r :
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r)) M.det =
        (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))).det := by
    rw [RingHom.map_det, hM_red]
  have hdet_A_unit : IsUnit (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  have hdet_p_ne :
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) M.det ≠ 0 := by
    have hcomp :
        (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)).comp
          (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))) =
          ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) :=
      ZMod.castHom_comp _ _
    have h1 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) M.det =
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
          ((A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))).det) := by
      rw [← hdet_r, ← RingHom.comp_apply, hcomp]
    rw [h1]
    exact (isUnit_zmod_primePow_iff p hr _).mp hdet_A_unit
  have hdet_unit : IsUnit M.det :=
    (isUnit_zmod_primePow_iff p (by omega) M.det).mpr hdet_p_ne
  refine ⟨Matrix.nonsingInvUnit M hdet_unit, Units.ext ?_⟩
  change (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))).mapMatrix M =
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r)))
  exact hM_red

/-- Explicit bijection between the kernel of `ZMod.castHom : ZMod (p ^ r) →+* ZMod p` and
`ZMod (p ^ (r - 1))` via `y ↦ p * y.val`. -/
private def zmodPrimePowKerEquiv (p : ℕ) [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) :
    { x : ZMod (p ^ r) // ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x = 0 } ≃
      ZMod (p ^ (r - 1)) := by
  have hpr : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  have hpr1 : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero (r - 1) hp.out.ne_zero⟩
  have hpow : p * p ^ (r - 1) = p ^ r := by
    conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  refine
    { toFun := fun x ↦ ((x.1.val / p : ℕ) : ZMod (p ^ (r - 1)))
      invFun := fun y ↦ ⟨((p * y.val : ℕ) : ZMod (p ^ r)), by
        rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        have hcast : (x.val : ZMod p) = 0 := by
          have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
            (ZMod.natCast_zmod_val x)
          rw [map_natCast] at h1
          exact h1.trans hx
        have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp hcast
        have hlt : x.val / p < p ^ (r - 1) := by
          rw [Nat.div_lt_iff_lt_mul hp.out.pos, mul_comm, hpow]
          exact ZMod.val_lt x
        have hval_div : ((x.val / p : ℕ) : ZMod (p ^ (r - 1))).val = x.val / p :=
          ZMod.val_natCast_of_lt hlt
        change ((p * ((x.val / p : ℕ) : ZMod (p ^ (r - 1))).val : ℕ) : ZMod (p ^ r)) = x
        rw [hval_div, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
      right_inv := fun y ↦ by
        have hlt : p * y.val < p ^ r := by
          rw [← hpow]
          exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) hp.out.pos
        have hval_mul : ((p * y.val : ℕ) : ZMod (p ^ r)).val = p * y.val :=
          ZMod.val_natCast_of_lt hlt
        change ((((p * y.val : ℕ) : ZMod (p ^ r)).val / p : ℕ) : ZMod (p ^ (r - 1))) = y
        rw [hval_mul, Nat.mul_div_cancel_left y.val hp.out.pos, ZMod.natCast_zmod_val] }

/-- **Exact Cardinality of the Principal Congruence Kernel**
$\ker(\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z}) \twoheadrightarrow \mathrm{GL}_2(\mathbb{F}_p))$
equals $p^{4(r - 1)}$ for every prime $p$ and $r \ge 1$. -/
theorem natCard_ker_gl2ReductionHom (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (hr : 1 ≤ r) :
    Nat.card (gl2ReductionHom p r hr).ker = p ^ (4 * (r - 1)) := by
  have hpr : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  have hpr1 : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero (r - 1) hp.out.ne_zero⟩
  let f : ZMod (p ^ r) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  let eMat : (gl2ReductionHom p r hr).ker ≃ Matrix (Fin 2) (Fin 2) (ZMod (p ^ (r - 1))) :=
    { toFun := fun g i j ↦
        zmodPrimePowKerEquiv p hr
          ⟨(g.1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))) i j - (1 : Matrix (Fin 2) (Fin 2) _) i j,
            by
              have h1 : f ((g.1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))) i j) =
                  (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j := by
                have hg := congrArg (fun u : GL (Fin 2) (ZMod p) ↦
                  (u : Matrix (Fin 2) (Fin 2) (ZMod p)) i j) g.2
                simpa [f] using hg
              rw [map_sub, h1]
              fin_cases i <;> fin_cases j <;> simp [map_one, map_zero]⟩
      invFun := fun B ↦
        let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r)) :=
          1 + Matrix.of fun i j ↦ ((zmodPrimePowKerEquiv p hr).symm (B i j)).1
        have hM_red : f.mapMatrix M = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
          ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.add_apply,
            Matrix.of_apply, map_add]
          have h0 : f ((zmodPrimePowKerEquiv p hr).symm (B i j)).1 = 0 :=
            ((zmodPrimePowKerEquiv p hr).symm (B i j)).2
          rw [h0, add_zero]
          fin_cases i <;> fin_cases j <;> simp [map_one, map_zero]
        have hdet_red : f M.det = 1 := by
          rw [RingHom.map_det, hM_red, Matrix.det_one]
        have hdet_unit : IsUnit M.det :=
          (isUnit_zmod_primePow_iff p hr M.det).mpr (hdet_red.symm ▸ one_ne_zero)
        ⟨Matrix.nonsingInvUnit M hdet_unit, Units.ext hM_red⟩
      left_inv := fun g ↦ Subtype.ext <| Units.ext <| by
        ext i j
        change ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))) i j) +
          ((zmodPrimePowKerEquiv p hr).symm (zmodPrimePowKerEquiv p hr ⟨_, _⟩)).1 = _
        rw [Equiv.symm_apply_apply]
        ring
      right_inv := fun B ↦ by
        ext i j
        refine (congrArg (zmodPrimePowKerEquiv p hr) ?_).trans (Equiv.apply_symm_apply _ _)
        exact Subtype.ext (add_sub_cancel_left _ _) }
  rw [Nat.card_congr eMat, Nat.card_eq_fintype_card]
  change Fintype.card (Fin 2 → Fin 2 → ZMod (p ^ (r - 1))) = p ^ (4 * (r - 1))
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, ← pow_mul]
  congr 1; ring

end ReductionAndKernel

/-! ### 2. Exact Orders of $\mathrm{GL}_2$, $\mathrm{SL}_2$, and Unit Groups mod $p^r$ -/

section ExactOrders

/-- **Exact Order of $\mathrm{GL}_2(\mathbb{F}_p)$**:
$|\mathrm{GL}_2(\mathbb{F}_p)| = (p^2 - 1)(p^2 - p)$ for every prime $p$. -/
theorem natCard_gl2_zmod_prime (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  classical
  let eGL : GL (Fin 2) (ZMod p) ≃
      { q : ZMod p × ZMod p × ZMod p × ZMod p // q.1 * q.2.2.2 - q.2.1 * q.2.2.1 ≠ 0 } :=
    { toFun := fun g ↦
        ⟨((g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0,
          (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1,
          (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0,
          (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1), by
          have hd := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
          simpa [Matrix.det_fin_two] using hd⟩
      invFun := fun ⟨⟨a, b, c, d⟩, h⟩ ↦
        Matrix.nonsingInvUnit !![a, b; c, d] (by
          rw [Matrix.det_fin_two]
          exact isUnit_iff_ne_zero.mpr (by simpa using h))
      left_inv := fun g ↦ Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ Subtype.ext rfl }
  let S : Finset (ZMod p × ZMod p × ZMod p × ZMod p) :=
    Finset.univ.filter fun q ↦ q.1 * q.2.2.2 - q.2.1 * q.2.2.1 ≠ 0
  let S0 : Finset (ZMod p × ZMod p × ZMod p × ZMod p) := S.filter fun q ↦ q.1 = 0
  let S1 : Finset (ZMod p × ZMod p × ZMod p × ZMod p) := S.filter fun q ↦ q.1 ≠ 0
  have hS_card : S.card = S0.card + S1.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun q ↦ q.1 = 0)).symm
  have hS0 : S0.card = (p - 1) * (p - 1) * p := by
    let e0 : { q // q ∈ S0 } ≃
        { b : ZMod p // b ≠ 0 } × { c : ZMod p // c ≠ 0 } × ZMod p :=
      { toFun := fun ⟨⟨a, b, c, d⟩, hq⟩ ↦
          have hmem := Finset.mem_filter.mp hq
          have ha0 : a = 0 := hmem.2
          have hdet : a * d - b * c ≠ 0 := (Finset.mem_filter.mp hmem.1).2
          have hbc : b * c ≠ 0 := by
            rw [ha0, zero_mul, zero_sub, neg_ne_zero] at hdet; exact hdet
          ⟨⟨b, left_ne_zero_of_mul hbc⟩, ⟨c, right_ne_zero_of_mul hbc⟩, d⟩
        invFun := fun ⟨⟨b, hb⟩, ⟨c, hc⟩, d⟩ ↦
          ⟨(0, b, c, d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [mul_ne_zero hb hc]⟩, rfl⟩⟩
        left_inv := fun ⟨⟨a, b, c, d⟩, hq⟩ ↦ by
          have ha0 : a = 0 := (Finset.mem_filter.mp hq).2
          subst ha0; rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ ↦ rfl }
    have hcard := Fintype.card_congr e0
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, ZMod.card] at hcard
    rw [hcard]; ring
  have hS1 : S1.card = (p - 1) * p * p * (p - 1) := by
    let e1 : { q // q ∈ S1 } ≃
        { a : ZMod p // a ≠ 0 } × ZMod p × ZMod p × { t : ZMod p // t ≠ 0 } :=
      { toFun := fun ⟨⟨a, b, c, d⟩, hq⟩ ↦
          have hmem := Finset.mem_filter.mp hq
          ⟨⟨a, hmem.2⟩, b, c, ⟨a * d - b * c, (Finset.mem_filter.mp hmem.1).2⟩⟩
        invFun := fun ⟨⟨a, ha⟩, b, c, ⟨t, ht⟩⟩ ↦
          ⟨(a, b, c, a⁻¹ * (t + b * c)), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hcalc : a * (a⁻¹ * (t + b * c)) - b * c = t := by
                rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, add_sub_cancel_right]
              rwa [hcalc]⟩, ha⟩⟩
        left_inv := fun ⟨⟨a, b, c, d⟩, hq⟩ ↦ Subtype.ext <| by
          have ha : a ≠ 0 := (Finset.mem_filter.mp hq).2
          have hd : a⁻¹ * (a * d - b * c + b * c) = d := by
            rw [sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hd))
        right_inv := fun ⟨⟨a, ha⟩, b, c, ⟨t, ht⟩⟩ ↦ by
          have hcalc : a * (a⁻¹ * (t + b * c)) - b * c = t := by
            rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, add_sub_cancel_right]
          ext <;> simp [hcalc] }
    have hcard := Fintype.card_congr e1
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, ZMod.card] at hcard
    rw [hcard]; ring
  rw [Nat.card_congr eGL, Nat.card_eq_fintype_card]
  have heq_S : Fintype.card
      { q : ZMod p × ZMod p × ZMod p × ZMod p // q.1 * q.2.2.2 - q.2.1 * q.2.2.1 ≠ 0 } = S.card :=
    (Fintype.card_subtype _).trans rfl
  rw [heq_S, hS_card, hS0, hS1]
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hp2 : p ≤ p ^ 2 := by nlinarith
  have h1p2 : 1 ≤ p ^ 2 := by nlinarith
  zify [hp1, hp2, h1p2]
  ring

/-- **Exact Order of $\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})$**:
$|\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})| = (p^2 - 1)(p^2 - p) p^{4(r - 1)}$ for every prime $p$
and $r \ge 1$. -/
theorem natCard_gl2_zmod_primePow (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (hr : 1 ≤ r) :
    Nat.card (GL (Fin 2) (ZMod (p ^ r))) = (p ^ 2 - 1) * (p ^ 2 - p) * p ^ (4 * (r - 1)) := by
  have hmul := Subgroup.card_mul_index (gl2ReductionHom p r hr).ker
  have hq := QuotientGroup.quotientKerEquivOfSurjective (gl2ReductionHom p r hr)
    (surjective_gl2ReductionHom p r hr)
  have hidx : (gl2ReductionHom p r hr).ker.index = Nat.card (GL (Fin 2) (ZMod p)) := by
    rw [Subgroup.index_eq_card, Nat.card_congr hq.toEquiv]
  rw [← hmul, hidx, natCard_ker_gl2ReductionHom p r hr, natCard_gl2_zmod_prime p, mul_comm]

/-- `Fintype.card` version of `natCard_gl2_zmod_primePow`. -/
theorem fintypeCard_gl2_zmod_primePow (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (hr : 1 ≤ r)
    [NeZero (p ^ r)] :
    Fintype.card (GL (Fin 2) (ZMod (p ^ r))) = (p ^ 2 - 1) * (p ^ 2 - p) * p ^ (4 * (r - 1)) := by
  rw [← Nat.card_eq_fintype_card, natCard_gl2_zmod_primePow p r hr]

/-- Exact surjectivity of the determinant $\det : \mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})
\twoheadrightarrow (\mathbb{Z}/p^r\mathbb{Z})^\times$ for all $p, r$. -/
theorem surjective_gl2DetHom (p r : ℕ) :
    Function.Surjective (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod (p ^ r))) := by
  intro u
  let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r)) := !![(u : ZMod (p ^ r)), 0; 0, 1]
  have hdet : M.det = (u : ZMod (p ^ r)) := by
    simp [M, Matrix.det_fin_two]
  refine ⟨Matrix.nonsingInvUnit M (hdet ▸ u.isUnit), Units.ext ?_⟩
  change M.det = (u : ZMod (p ^ r))
  exact hdet

/-- Exact cardinality of the unit group $(\mathbb{Z}/p^r\mathbb{Z})^\times$ equals
$(p - 1) p^{r - 1}$ for every prime $p$ and $r \ge 1$. -/
theorem natCard_units_zmod_primePow (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (hr : 1 ≤ r) :
    Nat.card (ZMod (p ^ r))ˣ = (p - 1) * p ^ (r - 1) := by
  have hpr : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp.out hr,
    mul_comm]

/-- **Exact Order of $\mathrm{SL}_2(\mathbb{Z}/p^r\mathbb{Z})$**:
$|\mathrm{SL}_2(\mathbb{Z}/p^r\mathbb{Z})| = (p^2 - 1) p \cdot p^{3(r - 1)}$ for every prime $p$
and $r \ge 1$ (in particular $|\mathrm{SL}_2(\mathbb{F}_3)| = 24$, the binary tetrahedral group
$2.A_4$). -/
theorem natCard_sl2_zmod_primePow (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (hr : 1 ≤ r) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ r))) =
      (p ^ 2 - 1) * p * p ^ (3 * (r - 1)) := by
  let eSL : Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ r)) ≃
      (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod (p ^ r))).ker :=
    { toFun := fun g ↦
        ⟨Matrix.nonsingInvUnit g.1 (g.2.symm ▸ isUnit_one), Units.ext g.2⟩
      invFun := fun g ↦
        ⟨(g.1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))), congrArg Units.val g.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Units.ext rfl) }
  have hmul := Subgroup.card_mul_index
    (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod (p ^ r))).ker
  have hq := QuotientGroup.quotientKerEquivOfSurjective
    (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod (p ^ r)))
    (surjective_gl2DetHom p r)
  have hidx : (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod (p ^ r))).ker.index =
      (p - 1) * p ^ (r - 1) := by
    rw [Subgroup.index_eq_card, Nat.card_congr hq.toEquiv, natCard_units_zmod_primePow p r hr]
  rw [hidx, natCard_gl2_zmod_primePow p r hr] at hmul
  have hpos : 0 < (p - 1) * p ^ (r - 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos _)
  have hfact : (p ^ 2 - 1) * (p ^ 2 - p) * p ^ (4 * (r - 1)) =
      ((p ^ 2 - 1) * p * p ^ (3 * (r - 1))) * ((p - 1) * p ^ (r - 1)) := by
    have hp1 : 1 ≤ p := hp.out.one_lt.le
    have hp2 : p ≤ p ^ 2 := by nlinarith
    have h1p2 : 1 ≤ p ^ 2 := by nlinarith
    have hpow : p ^ (4 * (r - 1)) = p ^ (3 * (r - 1)) * p ^ (r - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    zify [hp1, hp2, h1p2]
    ring
  rw [Nat.card_congr eSL]
  exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans hfact)

end ExactOrders

/-! ### 3. Borel, Split Cartan, and Unipotent Subgroups & Exact Coset Index -/

section SubgroupsAndIndex

/-- Upper-triangular Borel subgroup $B_0(p^r) \le \mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})$
(matrices with lower-left entry $c = 0$). -/
@[expose] def borelCongruenceSubgroup (p r : ℕ) : Subgroup (GL (Fin 2) (ZMod (p ^ r))) where
  carrier := { g | g.1 1 0 = 0 }
  mul_mem' {g h} hg hh := by
    change (g.1 * h.1) 1 0 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hg, hh, zero_mul, mul_zero, add_zero]
  one_mem' := by simp
  inv_mem' {g} hg := by
    have h1 : g.1 * (g⁻¹).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hprod : (g.1 * (g⁻¹).1) 1 0 = 0 := by rw [h1]; simp
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hprod
    rw [hg, zero_mul, zero_add] at hprod
    have hdet : g.1.det = g.1 0 0 * g.1 1 1 := by
      rw [Matrix.det_fin_two, hg, mul_zero, sub_zero]
    have hu11 : IsUnit (g.1 1 1) := by
      have hdu : IsUnit g.1.det := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
      rw [hdet] at hdu
      exact isUnit_of_mul_isUnit_right hdu
    exact hu11.mul_right_eq_zero.mp hprod

/-- Split Cartan (diagonal) subgroup $T(p^r) \le \mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})$. -/
@[expose] def splitCartanCongruenceSubgroup (p r : ℕ) : Subgroup (GL (Fin 2) (ZMod (p ^ r))) where
  carrier := { g | g.1 0 1 = 0 ∧ g.1 1 0 = 0 }
  mul_mem' {g h} hg hh := by
    refine ⟨?_, ?_⟩
    · change (g.1 * h.1) 0 1 = 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hg.1, hh.1, mul_zero, zero_mul, add_zero]
    · change (g.1 * h.1) 1 0 = 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hg.2, hh.2, mul_zero, zero_mul, add_zero]
  one_mem' := by simp
  inv_mem' {g} hg := by
    have h1 : g.1 * (g⁻¹).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hdet : g.1.det = g.1 0 0 * g.1 1 1 := by
      rw [Matrix.det_fin_two, hg.2, mul_zero, sub_zero]
    have hdu : IsUnit g.1.det := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
    rw [hdet] at hdu
    have hu00 : IsUnit (g.1 0 0) := isUnit_of_mul_isUnit_left hdu
    have hu11 : IsUnit (g.1 1 1) := isUnit_of_mul_isUnit_right hdu
    refine ⟨?_, ?_⟩
    · have h01 : (g.1 * (g⁻¹).1) 0 1 = 0 := by rw [h1]; simp
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h01
      rw [hg.1, zero_mul, add_zero] at h01
      exact hu00.mul_right_eq_zero.mp h01
    · have h10 : (g.1 * (g⁻¹).1) 1 0 = 0 := by rw [h1]; simp
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h10
      rw [hg.2, zero_mul, zero_add] at h10
      exact hu11.mul_right_eq_zero.mp h10

/-- Upper-triangular unipotent subgroup $N(p^r) \le B_0(p^r) \le
\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})$. -/
@[expose] def unipotentCongruenceSubgroup (p r : ℕ) : Subgroup (GL (Fin 2) (ZMod (p ^ r))) where
  carrier := { g | g.1 0 0 = 1 ∧ g.1 1 0 = 0 ∧ g.1 1 1 = 1 }
  mul_mem' {g h} hg hh := by
    refine ⟨?_, ?_, ?_⟩
    · change (g.1 * h.1) 0 0 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hg.1, hh.1, hh.2.1, mul_one, mul_zero, add_zero]
    · change (g.1 * h.1) 1 0 = 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hg.2.1, hh.2.1, zero_mul, mul_zero, add_zero]
    · change (g.1 * h.1) 1 1 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hg.2.1, hg.2.2, hh.2.2, zero_mul, one_mul, zero_add]
  one_mem' := by simp
  inv_mem' {g} hg := by
    have h1 : g.1 * (g⁻¹).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h10 : (g.1 * (g⁻¹).1) 1 0 = 0 := by rw [h1]; simp
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h10
    rw [hg.2.1, hg.2.2, zero_mul, one_mul, zero_add] at h10
    have h00 : (g.1 * (g⁻¹).1) 0 0 = 1 := by rw [h1]; simp
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00
    rw [hg.1, h10, one_mul, mul_zero, add_zero] at h00
    have h11 : (g.1 * (g⁻¹).1) 1 1 = 1 := by rw [h1]; simp
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h11
    rw [hg.2.1, hg.2.2, zero_mul, one_mul, zero_add] at h11
    exact ⟨h00, h10, h11⟩

/-- **Exact Order of the Borel Congruence Subgroup $B_0(p^r)$**:
$|B_0(p^r)| = (p - 1)^2 p^{3r - 2}$ for every prime $p$ and $r \ge 1$. -/
theorem natCard_borelCongruenceSubgroup (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (hr : 1 ≤ r) :
    Nat.card (borelCongruenceSubgroup p r) = (p - 1) ^ 2 * p ^ (3 * r - 2) := by
  have hpr : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  let eB : borelCongruenceSubgroup p r ≃ (ZMod (p ^ r))ˣ × (ZMod (p ^ r))ˣ × ZMod (p ^ r) :=
    { toFun := fun g ↦
        have hdet : g.1.1.det = g.1.1 0 0 * g.1.1 1 1 := by
          rw [Matrix.det_fin_two, g.2, mul_zero, sub_zero]
        have hdu : IsUnit g.1.1.det := (Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit
        have hu00 : IsUnit (g.1.1 0 0) := isUnit_of_mul_isUnit_left (hdet ▸ hdu)
        have hu11 : IsUnit (g.1.1 1 1) := isUnit_of_mul_isUnit_right (hdet ▸ hdu)
        ⟨hu00.unit, hu11.unit, g.1.1 0 1⟩
      invFun := fun ⟨a, d, b⟩ ↦
        let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r)) :=
          !![(a : ZMod (p ^ r)), b; 0, (d : ZMod (p ^ r))]
        have hdet : IsUnit M.det := by
          rw [Matrix.det_fin_two]
          simp [M]
        ⟨Matrix.nonsingInvUnit M hdet, rfl⟩
      left_inv := fun g ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · rfl
        · exact g.2.symm
        · rfl
      right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (Units.ext rfl) (Prod.ext (Units.ext rfl) rfl) }
  rw [Nat.card_congr eB, Nat.card_prod, Nat.card_prod,
    natCard_units_zmod_primePow p r hr, Nat.card_eq_fintype_card, ZMod.card]
  have hexp : r - 1 + (r - 1) + r = 3 * r - 2 := by omega
  calc (p - 1) * p ^ (r - 1) * ((p - 1) * p ^ (r - 1) * p ^ r)
      = (p - 1) ^ 2 * (p ^ (r - 1) * p ^ (r - 1) * p ^ r) := by ring
    _ = (p - 1) ^ 2 * p ^ (r - 1 + (r - 1) + r) := by rw [pow_add, pow_add]
    _ = (p - 1) ^ 2 * p ^ (3 * r - 2) := by rw [hexp]

/-- **Exact Borel Index $[\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z}) : B_0(p^r)] = (p + 1) p^{r - 1}$**
matching $|\mathbb{P}^1(\mathbb{Z}/p^r\mathbb{Z})|$ (the exact degree of the level-$p^r$ forgetful
cover $X_0(p^r) \to X(1)$ at a bad prime $p$). -/
theorem index_borelCongruenceSubgroup (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (hr : 1 ≤ r) :
    (borelCongruenceSubgroup p r).index = (p + 1) * p ^ (r - 1) := by
  have hmul := Subgroup.card_mul_index (borelCongruenceSubgroup p r)
  rw [natCard_borelCongruenceSubgroup p r hr, natCard_gl2_zmod_primePow p r hr] at hmul
  have hpos : 0 < (p - 1) ^ 2 * p ^ (3 * r - 2) :=
    Nat.mul_pos (pow_pos (Nat.sub_pos_of_lt hp.out.one_lt) 2) (pow_pos hp.out.pos _)
  have hfact : (p ^ 2 - 1) * (p ^ 2 - p) * p ^ (4 * (r - 1)) =
      ((p - 1) ^ 2 * p ^ (3 * r - 2)) * ((p + 1) * p ^ (r - 1)) := by
    have hp1 : 1 ≤ p := hp.out.one_lt.le
    have hp2 : p ≤ p ^ 2 := by nlinarith
    have h1p2 : 1 ≤ p ^ 2 := by nlinarith
    have hexp : 3 * r - 2 + (r - 1) = 4 * (r - 1) + 1 := by omega
    have hpow : p ^ (3 * r - 2) * p ^ (r - 1) = p ^ (4 * (r - 1)) * p := by
      rw [← pow_add, hexp, pow_succ]
    calc (p ^ 2 - 1) * (p ^ 2 - p) * p ^ (4 * (r - 1))
        = (p - 1) ^ 2 * (p + 1) * (p ^ (4 * (r - 1)) * p) := by
          zify [hp1, hp2, h1p2]; ring
      _ = (p - 1) ^ 2 * (p + 1) * (p ^ (3 * r - 2) * p ^ (r - 1)) := by rw [← hpow]
      _ = ((p - 1) ^ 2 * p ^ (3 * r - 2)) * ((p + 1) * p ^ (r - 1)) := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos (hmul.trans hfact)

/-- Exact cardinality of the split Cartan subgroup $T(p^r) \le
\mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})$ equals $(p - 1)^2 p^{2(r - 1)}$ for $r \ge 1$. -/
theorem natCard_splitCartanCongruenceSubgroup (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (hr : 1 ≤ r) :
    Nat.card (splitCartanCongruenceSubgroup p r) = (p - 1) ^ 2 * p ^ (2 * (r - 1)) := by
  let eT : splitCartanCongruenceSubgroup p r ≃ (ZMod (p ^ r))ˣ × (ZMod (p ^ r))ˣ :=
    { toFun := fun g ↦
        have hdet : g.1.1.det = g.1.1 0 0 * g.1.1 1 1 := by
          rw [Matrix.det_fin_two, g.2.2, mul_zero, sub_zero]
        have hdu : IsUnit g.1.1.det := (Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit
        ⟨(isUnit_of_mul_isUnit_left (hdet ▸ hdu)).unit,
          (isUnit_of_mul_isUnit_right (hdet ▸ hdu)).unit⟩
      invFun := fun ⟨a, d⟩ ↦
        let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r)) :=
          !![(a : ZMod (p ^ r)), 0; 0, (d : ZMod (p ^ r))]
        have hdet : IsUnit M.det := by
          rw [Matrix.det_fin_two]; simp [M]
        ⟨Matrix.nonsingInvUnit M hdet, ⟨rfl, rfl⟩⟩
      left_inv := fun g ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exact g.2.1.symm
        · exact g.2.2.symm
        · rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Units.ext rfl) (Units.ext rfl) }
  rw [Nat.card_congr eT, Nat.card_prod, natCard_units_zmod_primePow p r hr]
  have hexp : r - 1 + (r - 1) = 2 * (r - 1) := by omega
  calc (p - 1) * p ^ (r - 1) * ((p - 1) * p ^ (r - 1))
      = (p - 1) ^ 2 * (p ^ (r - 1) * p ^ (r - 1)) := by ring
    _ = (p - 1) ^ 2 * p ^ (r - 1 + (r - 1)) := by rw [pow_add]
    _ = (p - 1) ^ 2 * p ^ (2 * (r - 1)) := by rw [hexp]

/-- Exact cardinality of the unipotent subgroup $N(p^r) \le \mathrm{GL}_2(\mathbb{Z}/p^r\mathbb{Z})$
equals $p^r$. -/
theorem natCard_unipotentCongruenceSubgroup (p : ℕ) [hp : Fact p.Prime] (r : ℕ) :
    Nat.card (unipotentCongruenceSubgroup p r) = p ^ r := by
  have hpr : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  let eN : unipotentCongruenceSubgroup p r ≃ ZMod (p ^ r) :=
    { toFun := fun g ↦ g.1.1 0 1
      invFun := fun b ↦
        let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r)) := !![1, b; 0, 1]
        have hdet : IsUnit M.det := by rw [Matrix.det_fin_two]; simp [M]
        ⟨Matrix.nonsingInvUnit M hdet, ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun g ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j
        · exact g.2.1.symm
        · rfl
        · exact g.2.2.1.symm
        · exact g.2.2.2.symm
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eN, Nat.card_eq_fintype_card, ZMod.card]

end SubgroupsAndIndex

end PaperLib.NumberTheory.Iwasawa.SteinbergSaitoClosure
end
