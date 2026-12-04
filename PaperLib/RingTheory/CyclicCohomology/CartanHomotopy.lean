module

public import PaperLib.RingTheory.CyclicCohomology.LieDerivative

import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Rinehart–Goodwillie–Cartan Homotopy on Normalized Periodic Cochains

Building on `PaperLib.RingTheory.CyclicCohomology.LieDerivative`, this module constructs
Goodwillie's two-component Cartan contracting homotopy `(e_D, E_D)` (`TauCeti.goodwillieUp`,
`TauCeti.goodwillieDown`) for any derivation `D ∈ Der_R(A)` over a commutative ring `R`, proves
anticommutation of `e_D` with `b`, vanishing of `B ∘ E_D` and `E_D ∘ B` on normalized cochains,
the Rinehart–Goodwillie–Cartan homotopy formula `(B ∘ e_D + e_D ∘ B) + (b ∘ E_D + E_D ∘ b) = L_D`,
and homotopy triviality `L_D = 0` on normalized periodic cyclic cohomology `HP_norm^i(A; M)`.

## Main declarations

* `TauCeti.goodwillieUp`, `TauCeti.goodwillieDown`.
* `TauCeti.hochschildCoboundary_goodwillieUp_add_goodwillieUp_hochschildCoboundary`,
  `TauCeti.goodwillieUp_mem_normalizedHochschildCochains`,
  `TauCeti.goodwillieDown_mem_normalizedHochschildCochains`,
  `TauCeti.connesB_goodwillieDown_eq_zero_of_mem_normalizedHochschildCochains`,
  `TauCeti.goodwillieDown_connesB_eq_zero_of_mem_normalizedHochschildCochains`.
* `TauCeti.connesB_goodwillieUp_zero_add_goodwillieDown_hochschildCoboundary_zero`,
  `TauCeti.connesB_goodwillieUp_add_goodwillieUp_connesB_add`.
* `TauCeti.normalizedMixedCartanHomotopy`, `TauCeti.normalizedPeriodicCartanHomotopy`,
  `TauCeti.normalizedMixedDifferential_comp_cartanHomotopy_add`,
  `TauCeti.normalizedPeriodicCochainsι_differential_cartanHomotopy_add`,
  `TauCeti.normalizedPeriodicDifferential_cartanHomotopy_add_apply`,
  `TauCeti.normalizedPeriodicCohomology.lieDeriv_eq_zero`.
-/

public section
open Function
namespace TauCeti

/-! ### Goodwillie's two-component Cartan contracting homotopy -/

section Goodwillie
section Up
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup M] [Module R M]
  (D : derivationLieAlgebra R A)

/-- Goodwillie's degree-up operator `e_D : C^n(A; M) →ₗ[R] C^{n+1}(A; M)`, sending `φ` to
`(a_0, …, a_{n+1}) ↦ (-1)^n φ(D(a_{n+1}) a_0, a_1, …, a_n)`. -/
def goodwillieUp (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) M :=
  (-1 : ℤ) ^ n • (MultilinearMap.compLinearMapₗ
    (update (fun _ : Fin (n + 2) ↦ LinearMap.id)
      (Fin.last (n + 1)) (D : Module.End R A)) ∘ₗ hochschildCoface R A M (Fin.last (n + 1)))

/-- Definitional equation for `goodwillieUp`. -/
theorem goodwillieUp_def (n : ℕ) :
    goodwillieUp (M := M) D n = (-1 : ℤ) ^ n • (MultilinearMap.compLinearMapₗ
      (update (fun _ : Fin (n + 2) ↦ LinearMap.id)
        (Fin.last (n + 1)) (D : Module.End R A)) ∘ₗ
      hochschildCoface R A M (Fin.last (n + 1))) := (rfl)

/-- Evaluation formula for `goodwillieUp` on an `(n + 2)`-tuple `a`. -/
@[simp, grind =]
theorem goodwillieUp_apply (n : ℕ)
    (φ : (Fin (n + 1) → A) →ₘₗ[R] M) (a : Fin (n + 2) → A) :
    goodwillieUp D n φ a = (-1 : ℤ) ^ n •
      φ (Fin.cons ((D : Module.End R A) (a (Fin.last (n + 1))) * a 0)
        fun k : Fin n ↦ a k.castSucc.succ) := by
  have h0 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := (Fin.last_ne_zero (Nat.succ_ne_zero n)).symm
  have hk (k : Fin n) : k.castSucc.succ ≠ Fin.last (n + 1) :=
    (Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_last k)).ne
  rw [goodwillieUp_def, ← cochainSlotMap_def, LinearMap.smul_apply, LinearMap.comp_apply,
    smul_apply, cochainSlotMap_apply, hochschildCoface_apply, hochschildFace_last, update_self,
    update_of_ne h0]
  simp only [update_of_ne (hk _)]
end Up

section UpAssoc
variable {R A M : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup M] [Module R M]
  (D : derivationLieAlgebra R A)

/-- Goodwillie's operator `e_D` anticommutes with `b`: `b_{n+1}(e_D φ) + e_D(b_n φ) = 0`. -/
theorem hochschildCoboundary_goodwillieUp_add_goodwillieUp_hochschildCoboundary
    (n : ℕ) (φ : (Fin (n + 1) → A) →ₘₗ[R] M) :
    hochschildCoboundary R A M (n + 1) (goodwillieUp D n φ) +
      goodwillieUp D (n + 1) (hochschildCoboundary R A M n φ) = 0 := by
  ext a; simp only [_root_.add_apply, zero_apply, hochschildCoboundary_apply, goodwillieUp_apply,
    Finset.smul_sum, smul_smul]
  let F (d : ℕ) (w : Fin (d + 2) → A) : Fin (d + 1) → A :=
    Fin.cons ((D : Module.End R A) (w (Fin.last (d + 1))) * w 0) fun k ↦ w k.castSucc.succ
  change (∑ i : Fin (n + 3), ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ n) • φ (F n (hochschildFace i a))) +
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (i : ℕ)) •
      φ (hochschildFace i (F (n + 1) a)) = 0
  rw [Fin.sum_univ_castSucc (n := n + 2), Fin.sum_univ_castSucc (n := n + 1),
    Fin.sum_univ_castSucc (n := n + 1)]
  have hcancel (j : Fin (n + 1)) :
      ((-1 : ℤ) ^ (j.castSucc.castSucc : ℕ) * (-1 : ℤ) ^ n) •
        φ (F n (hochschildFace j.castSucc.castSucc a)) +
      ((-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (j.castSucc : ℕ)) •
        φ (hochschildFace j.castSucc (F (n + 1) a)) = 0 := by
    have hpre : F n (hochschildFace j.castSucc.castSucc a) =
        hochschildFace j.castSucc (F (n + 1) a) := by
      dsimp [F]; rw [hochschildFace_castSucc, hochschildFace_castSucc,
        Fin.contractNth_castSucc_castSucc_apply_last]
      funext m; cases m using Fin.cases with
      | zero => cases j using Fin.cases <;> simp [Fin.contractNth, mul_assoc]
      | succ u =>
        rcases lt_trichotomy ((u : ℕ) + 1) (j : ℕ) with h | h | h
        · simp [Fin.contractNth, h]
        · simp [Fin.contractNth, h]
        · simp [Fin.contractNth, show ¬(u : ℕ) + 1 < (j : ℕ) by omega,
            show (u : ℕ) + 1 ≠ (j : ℕ) by omega]
    rw [hpre, Fin.val_castSucc, Fin.val_castSucc, ← pow_add, ← pow_add,
      show (j : ℕ) + n = n + (j : ℕ) by omega, show n + 1 + (j : ℕ) = n + (j : ℕ) + 1 by omega,
      pow_succ (-1 : ℤ) (n + j), mul_neg_one, neg_smul, add_neg_cancel]
  let c : Fin n → A := fun k ↦ a k.castSucc.castSucc.succ
  let x := a (Fin.last (n + 1)).castSucc
  let y := a (Fin.last (n + 2))
  have hpen : F n (hochschildFace (Fin.last (n + 1)).castSucc a) =
      Fin.cons ((D : Module.End R A) x * (y * a 0) + x * ((D : Module.End R A) y * a 0)) c := by
    dsimp [F, x, y, c]; rw [hochschildFace_castSucc, Fin.contractNth_castSucc_last_apply_last,
      Fin.contractNth_apply_of_lt _ _ _ _ (Nat.succ_pos n), derivationLieAlgebra.leibniz,
      add_mul, mul_assoc, mul_assoc]
    funext m; cases m using Fin.cases with
    | zero => rfl
    | succ k => exact Fin.contractNth_apply_of_lt _ _ _ _ (by simp [k.isLt])
  have hl₁ : F n (hochschildFace (Fin.last (n + 2)) a) =
      Fin.cons ((D : Module.End R A) x * (y * a 0)) c := by
    dsimp [F]; rw [hochschildFace_last]; funext m; cases m using Fin.cases <;>
      simp [← Fin.succ_last, c, x, y]
  have hl₂ : hochschildFace (Fin.last (n + 1)) (F (n + 1) a) =
      Fin.cons (x * ((D : Module.End R A) y * a 0)) c := by
    dsimp [F]; rw [hochschildFace_last]; funext m; cases m using Fin.cases <;>
      simp [← Fin.succ_last, c, x, y]
  have hs_p : (-1 : ℤ) ^ ((Fin.last (n + 1)).castSucc : ℕ) * (-1 : ℤ) ^ n = -1 := by
    rw [Fin.val_castSucc, Fin.val_last, ← pow_add]; exact Odd.neg_one_pow ⟨n, by omega⟩
  have hs₁ : (-1 : ℤ) ^ (Fin.last (n + 2) : ℕ) * (-1 : ℤ) ^ n = 1 := by
    rw [Fin.val_last, ← pow_add]; exact Even.neg_one_pow ⟨n + 1, by omega⟩
  have hs₂ : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (Fin.last (n + 1) : ℕ) = 1 := by
    rw [Fin.val_last, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hpen, hl₁, hl₂, hs_p, hs₁, hs₂, neg_one_smul, one_smul, one_smul, φ.cons_add c _ _]
  convert Finset.sum_eq_zero (s := Finset.univ) (fun j _ ↦ hcancel j) using 1
  rw [Finset.sum_add_distrib]; abel
end UpAssoc

section Down
variable {R A M : Type*} [CommRing R] [NonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup M] [Module R M]
  (D : derivationLieAlgebra R A)

/-- Goodwillie's degree-up operator `e_D` preserves normalized Hochschild cochains. -/
theorem goodwillieUp_mem_normalizedHochschildCochains (n : ℕ)
    {φ : (Fin (n + 1) → A) →ₘₗ[R] M} (hφ : φ ∈ normalizedHochschildCochains R A M n) :
    goodwillieUp D n φ ∈ normalizedHochschildCochains R A M (n + 1) := by
  rw [mem_normalizedHochschildCochains_iff] at hφ ⊢
  intro a i hi ha; rw [goodwillieUp_apply]
  induction i using Fin.lastCases with
  | last =>
    rw [ha, derivationLieAlgebra.apply_one_eq_zero, zero_mul, φ.map_coord_zero 0 rfl, smul_zero]
  | cast j =>
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 from fun h ↦ hi (by rw [h]; rfl))
    have hk' : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
    exact smul_eq_zero_of_right _
      (hφ _ k.succ (Fin.succ_ne_zero k) (by rw [Fin.cons_succ, hk', ha]))

private def normUp (n : ℕ) :
    normalizedHochschildCochains R A M n →ₗ[R] normalizedHochschildCochains R A M (n + 1) :=
  (goodwillieUp D n).restrict fun _ ↦ goodwillieUp_mem_normalizedHochschildCochains D n

/-- Goodwillie's degree-down shuffle contraction `E_D : C^{n+1}(A; M) →ₗ[R] C^n(A; M)`. -/
def goodwillieDown (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M :=
  ∑ r ∈ (Finset.Icc 1 n).attach, ∑ p : Fin (n - r.1 + 1), (-1 : ℤ) ^ (r.1 * n + 1) •
    ((MultilinearMap.domDomCongrLinearEquiv R (RingHom.id R) A M
        (finRotate (n + 1) ^ r.1)).toLinearMap ∘ₗ
      MultilinearMap.compLinearMapₗ (update (fun _ : Fin (n + 1) ↦ LinearMap.id)
        ⟨p.1, by have := (Finset.mem_Icc.1 r.2).2; omega⟩ (D : Module.End R A)) ∘ₗ
      barContraction R A M n)

/-- Definitional equation for `goodwillieDown`. -/
theorem goodwillieDown_def (n : ℕ) :
    goodwillieDown (M := M) D n = ∑ r ∈ (Finset.Icc 1 n).attach, ∑ p : Fin (n - r.1 + 1),
      (-1 : ℤ) ^ (r.1 * n + 1) •
        ((MultilinearMap.domDomCongrLinearEquiv R (RingHom.id R) A M
            (finRotate (n + 1) ^ r.1)).toLinearMap ∘ₗ
          MultilinearMap.compLinearMapₗ (update (fun _ : Fin (n + 1) ↦ LinearMap.id)
            ⟨p.1, by have := (Finset.mem_Icc.1 r.2).2; omega⟩ (D : Module.End R A)) ∘ₗ
          barContraction R A M n) := (rfl)

/-- In degree `0`, `goodwillieDown` vanishes identically. -/
@[simp]
theorem goodwillieDown_zero : goodwillieDown (M := M) D 0 = 0 := by
  rw [goodwillieDown_def]; exact Finset.sum_eq_zero fun r _ ↦ absurd r.2 (by simp)

private theorem rot_pow_apply {n r p : ℕ} (hr : r ≤ n) (hp : p < n - r + 1) :
    (finRotate (n + 1) ^ r) ⟨p, by omega⟩ = ⟨r + p, by omega⟩ := by
  ext; rw [Fin.coe_finRotate_pow]; dsimp; rw [Nat.mod_eq_of_lt (by omega), add_comm]

/-- Evaluation formula for `goodwillieDown` as a double sum over cyclic rotations and slots. -/
@[simp, grind =]
theorem goodwillieDown_apply (n : ℕ)
    (φ : (Fin (n + 2) → A) →ₘₗ[R] M) (a : Fin (n + 1) → A) :
    goodwillieDown D n φ a = ∑ r ∈ (Finset.Icc 1 n).attach, ∑ p : Fin (n - r.1 + 1),
      (-1 : ℤ) ^ (r.1 * n + 1) • φ (Fin.cons 1
        (update (a ∘ ⇑(finRotate (n + 1) ^ r.1)) ⟨p.1, by have := (Finset.mem_Icc.1 r.2).2; omega⟩
          ((D : Module.End R A) (a ⟨r.1 + p.1, by have := (Finset.mem_Icc.1 r.2).2; omega⟩)))) := by
  simp only [goodwillieDown_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    sum_apply, smul_apply, LinearEquiv.coe_coe, MultilinearMap.domDomCongrLinearEquiv_apply]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  have hr : r.1 ≤ n := (Finset.mem_Icc.1 r.2).2
  rw [← cochainSlotMap_def]
  change (-1 : ℤ) ^ (r.1 * n + 1) • cochainSlotMap D n ⟨p.1, by omega⟩
    (barContraction R A M n φ) (a ∘ ⇑(finRotate (n + 1) ^ r.1)) = _
  rw [cochainSlotMap_apply, barContraction_apply, comp_apply, rot_pow_apply hr p.isLt]

/-- Goodwillie's degree-down operator `E_D` preserves normalized Hochschild cochains. -/
theorem goodwillieDown_mem_normalizedHochschildCochains (n : ℕ)
    {φ : (Fin (n + 2) → A) →ₘₗ[R] M} (hφ : φ ∈ normalizedHochschildCochains R A M (n + 1)) :
    goodwillieDown D n φ ∈ normalizedHochschildCochains R A M n := by
  rw [mem_normalizedHochschildCochains_iff] at hφ ⊢
  intro a k hk ha; rw [goodwillieDown_apply]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
  have hr₂ : r.1 ≤ n := (Finset.mem_Icc.1 r.2).2
  set j : Fin (n + 1) := (finRotate (n + 1) ^ r.1).symm k
  have hj : (finRotate (n + 1) ^ r.1) j = k := Equiv.apply_symm_apply _ k
  rcases eq_or_ne j ⟨p.1, by omega⟩ with hjp | hjp
  · have hk_eq : k = ⟨r.1 + p.1, by omega⟩ := by rw [← hj, hjp, rot_pow_apply hr₂ p.isLt]
    rw [← hk_eq, ha, derivationLieAlgebra.apply_one_eq_zero, Fin.cons_update,
      φ.map_update_zero, smul_zero]
  · rw [hφ _ j.succ (Fin.succ_ne_zero j)
      (by rw [Fin.cons_succ, update_of_ne hjp, comp_apply, hj, ha]), smul_zero]

private def normDown (n : ℕ) :
    normalizedHochschildCochains R A M (n + 1) →ₗ[R] normalizedHochschildCochains R A M n :=
  (goodwillieDown D n).restrict fun _ ↦ goodwillieDown_mem_normalizedHochschildCochains D n

private theorem normDown_zero : normDown (M := M) D 0 = 0 :=
  LinearMap.ext fun φ ↦ Subtype.ext (LinearMap.congr_fun (goodwillieDown_zero D) φ.1)

/-- On normalized cochains, `B_n(E_D φ) = 0`. -/
theorem connesB_goodwillieDown_eq_zero_of_mem_normalizedHochschildCochains
    (n : ℕ)
    {φ : (Fin (n + 3) → A) →ₘₗ[R] M} (hφ : φ ∈ normalizedHochschildCochains R A M (n + 2)) :
    connesB R A M n (goodwillieDown D (n + 1) φ) = 0 := by
  rw [connesB_eq_cyclicNorm_barContraction_of_mem_normalizedHochschildCochains
    (goodwillieDown_mem_normalizedHochschildCochains D (n + 1) hφ)]
  suffices barContraction R A M n (goodwillieDown D (n + 1) φ) = 0 by rw [this, map_zero]
  ext b; rw [barContraction_apply, zero_apply, goodwillieDown_apply]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
  have hr₁ : 1 ≤ r.1 := (Finset.mem_Icc.1 r.2).1
  have hr₂ : r.1 ≤ n + 1 := (Finset.mem_Icc.1 r.2).2
  let idx : Fin (n + 2) := ⟨n + 2 - r.1, by omega⟩
  have hne : idx ≠ ⟨p.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [idx] at this; omega
  have hrot : (finRotate (n + 2) ^ r.1) idx = 0 := by
    ext; rw [Fin.coe_finRotate_pow, Fin.val_zero]; dsimp [idx]
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  rw [mem_normalizedHochschildCochains_iff.1 hφ _ idx.succ (Fin.succ_ne_zero idx)
    (by rw [Fin.cons_succ, update_of_ne hne, comp_apply, hrot, Fin.cons_zero]), smul_zero]

/-- On normalized cochains, `E_D(B_{n+1} φ) = 0`. -/
theorem goodwillieDown_connesB_eq_zero_of_mem_normalizedHochschildCochains
    (n : ℕ)
    {φ : (Fin (n + 3) → A) →ₘₗ[R] M} (hφ : φ ∈ normalizedHochschildCochains R A M (n + 2)) :
    goodwillieDown D n (connesB R A M (n + 1) φ) = 0 := by
  ext a; rw [zero_apply, goodwillieDown_apply]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
  rw [connesB_apply_eq_zero_of_mem_normalizedHochschildCochains hφ _ 0 rfl, smul_zero]

/-- Degree-zero Goodwillie–Cartan homotopy identity: `B_0(e_D φ) + E_D(b_0 φ) = L_D φ`. -/
theorem connesB_goodwillieUp_zero_add_goodwillieDown_hochschildCoboundary_zero
    (φ : (Fin 1 → A) →ₘₗ[R] M) :
    connesB R A M 0 (goodwillieUp D 0 φ) +
      goodwillieDown D 0 (hochschildCoboundary R A M 0 φ) = cochainLieDeriv D 0 φ := by
  have hnorm : goodwillieUp D 0 φ ∈ normalizedHochschildCochains R A M 1 :=
    goodwillieUp_mem_normalizedHochschildCochains D 0 (by simp)
  rw [goodwillieDown_zero, LinearMap.zero_apply, add_zero]
  ext a; rw [connesB_apply_of_mem_normalizedHochschildCochains hnorm, Finset.sum_range_one,
    cochainLieDeriv_apply, Fin.sum_univ_one]
  simp only [mul_zero, pow_zero, one_smul, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.coe_refl,
    comp_id, goodwillieUp_apply, Fin.cons_succ, Fin.cons_zero, mul_one]
  congr 1; funext i; fin_cases i; simp
end Down

/-! ### Prefix-sum operator calculus and assembled Cartan homotopy -/

section CartanAndPeriodic
variable {R A M : Type*} [CommRing R] [Ring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup M] [Module R M]
  (D : derivationLieAlgebra R A)

private def prefDeriv (d k : ℕ) :
    Module.End R ((Fin (d + 1) → A) →ₘₗ[R] M) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) < k), cochainSlotMap D d i

private def sufDeriv (d k : ℕ) :
    Module.End R ((Fin (d + 1) → A) →ₘₗ[R] M) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ k ≤ (i : ℕ)), cochainSlotMap D d i

private theorem prefDeriv_zero (d : ℕ) :
    prefDeriv (M := M) D d 0 = 0 := by simp [prefDeriv]

private theorem prefDeriv_full (d : ℕ) :
    prefDeriv (M := M) D d (d + 1) = cochainLieDeriv D d := by
  rw [prefDeriv, cochainLieDeriv_def, Finset.filter_true_of_mem fun x _ ↦ x.isLt]

private theorem prefDeriv_add_suf (d k : ℕ) :
    prefDeriv (M := M) D d k + sufDeriv D d k = cochainLieDeriv D d := by
  simp only [prefDeriv, sufDeriv, cochainLieDeriv_def, ← not_lt]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private theorem prefDeriv_succ (d : ℕ) {k : ℕ} (hk : k < d + 1) :
    prefDeriv (M := M) D d (k + 1) = prefDeriv D d k + cochainSlotMap D d ⟨k, hk⟩ := by
  have hset : Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) < k)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [prefDeriv, hset, Finset.sum_insert (by simp)]; exact add_comm _ _

private theorem prefDeriv_eq_sum_fin (d : ℕ)
    {k : ℕ} (hk : k ≤ d + 1) : prefDeriv (M := M) D d k =
      ∑ p : Fin k, cochainSlotMap D d ⟨p.1, lt_of_lt_of_le p.isLt hk⟩ := by
  induction k with
  | zero => simp [prefDeriv_zero]
  | succ k ih => rw [prefDeriv_succ D d hk, ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc]; rfl

private theorem goodwillieDown_eq_sum (d : ℕ)
    (ψ : (Fin (d + 2) → A) →ₘₗ[R] M) : goodwillieDown D d ψ = -∑ k ∈ Finset.Icc 1 d,
      (cyclicOperator R A M d ^ k) (prefDeriv D d k (barContraction R A M d ψ)) := by
  let inv (r : ↥(Finset.Icc 1 d)) : ↥(Finset.Icc 1 d) :=
    ⟨d + 1 - r.1, by have := Finset.mem_Icc.1 r.2; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have hinv : Function.Involutive inv := fun r ↦ Subtype.ext <| by
    have := Finset.mem_Icc.1 r.2; dsimp [inv]; omega
  ext a; rw [goodwillieDown_apply, neg_apply, sum_apply, ← Finset.sum_neg_distrib,
    ← Finset.sum_attach (Finset.Icc 1 d), Finset.attach_eq_univ]
  conv_rhs => rw [← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr₁ : 1 ≤ r.1 := (Finset.mem_Icc.1 r.2).1
  have hr₂ : r.1 ≤ d := (Finset.mem_Icc.1 r.2).2
  have hrot : (finRotate (d + 1) ^ (d + 1 - r.1)).symm = finRotate (d + 1) ^ r.1 := by
    ext c; obtain ⟨c', rfl⟩ := (finRotate (d + 1) ^ (d + 1 - r.1)).surjective c
    rw [Equiv.symm_apply_apply, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega),
      Fin.coe_finRotate_pow, Nat.add_mod_right, Nat.mod_eq_of_lt c'.isLt]
  have hsign : -((-1 : ℤ) ^ (d * (d + 1 - r.1))) = (-1 : ℤ) ^ (r.1 * d + 1) := by
    obtain ⟨m₀, hm₀⟩ : Even (d * (d + 1 - r.1) + r.1 * d) := by
      rw [Nat.mul_sub_left_distrib, mul_comm r.1 d,
        Nat.sub_add_cancel (Nat.mul_le_mul_left d (by omega))]
      exact Nat.even_mul_succ_self d
    have heq : (-1 : ℤ) ^ (d * (d + 1 - r.1)) = (-1 : ℤ) ^ (r.1 * d) := by
      rcases Nat.even_or_odd (r.1 * d) with ⟨l, hl⟩ | ⟨l, hl⟩
      · rw [Even.neg_one_pow ⟨m₀ - l, by omega⟩, Even.neg_one_pow ⟨l, hl⟩]
      · rw [Odd.neg_one_pow ⟨m₀ - l - 1, by omega⟩, Odd.neg_one_pow ⟨l, hl⟩]
    rw [heq, pow_succ (-1 : ℤ), mul_neg_one]
  simp only [Function.Involutive.coe_toPerm]; dsimp only [inv]
  rw [cyclicOperator_pow_apply, hrot, ← neg_smul, hsign]
  conv_rhs => rw [show d + 1 - r.1 = d - r.1 + 1 by omega, prefDeriv_eq_sum_fin D d (by omega)]
  rw [LinearMap.sum_apply, sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [cochainSlotMap_apply, barContraction_apply, comp_apply, rot_pow_apply hr₂ p.isLt]

private theorem barC_cobdry_succ (m : ℕ) (φ : (Fin (m + 2) → A) →ₘₗ[R] M) :
    barContraction R A M (m + 1) (hochschildCoboundary R A M (m + 1) φ) =
      φ - cyclicOperator R A M (m + 1) φ - barCoboundary R A M m (barContraction R A M m φ) := by
  have hb := eq_sub_of_add_eq' (barCoboundary_barContraction_add_barContraction_barCoboundary φ)
  have hl : barContraction R A M (m + 1)
      ((-1 : ℤ) ^ (m + 2) • hochschildCoface R A M (Fin.last (m + 2)) φ) =
      -cyclicOperator R A M (m + 1) φ := by
    ext x; rw [map_zsmul, smul_apply, barContraction_apply, hochschildCoface_apply,
      hochschildFace_last, neg_apply, cyclicOperator_apply]
    have hc : (Fin.cons ((Fin.cons (1 : A) x : Fin (m + 3) → A) (Fin.last (m + 2)) *
        (Fin.cons (1 : A) x : Fin (m + 3) → A) 0)
        fun k : Fin (m + 1) ↦ (Fin.cons (1 : A) x : Fin (m + 3) → A) k.castSucc.succ) =
        x ∘ (finRotate (m + 2)).symm := by
      funext k; cases k using Fin.cases with
      | zero => rw [Fin.cons_zero, comp_apply, Fin.finRotate_symm_zero]; simp [← Fin.succ_last]
      | succ u => rw [Fin.cons_succ, comp_apply, Fin.finRotate_symm_succ]; simp
    rw [hc, pow_succ (-1 : ℤ) (m + 1), mul_neg_one, neg_smul]
  rw [hochschildCoboundary_eq_barCoboundary_add, map_add, hb, hl]; abel

private theorem cochainSlotMap_castSucc_cycOp {d : ℕ} (q : Fin d)
    (ψ : (Fin (d + 1) → A) →ₘₗ[R] M) :
    cochainSlotMap D d q.castSucc (cyclicOperator R A M d ψ) =
      cyclicOperator R A M d (cochainSlotMap D d q.succ ψ) := by
  ext a
  rw [cochainSlotMap_apply, cyclicOperator_apply, cyclicOperator_apply, cochainSlotMap_apply]
  congr 2; rw [update_comp_equiv, Equiv.symm_symm, Fin.finRotate_castSucc, comp_apply,
    Fin.finRotate_symm_succ]

private theorem prefDeriv_cycOp {d k : ℕ} (hk : k ≤ d)
    (ψ : (Fin (d + 1) → A) →ₘₗ[R] M) :
    prefDeriv D d k (cyclicOperator R A M d ψ) +
      cyclicOperator R A M d (cochainSlotMap D d 0 ψ) =
      cyclicOperator R A M d (prefDeriv D d (k + 1) ψ) := by
  induction k with
  | zero =>
    rw [prefDeriv_zero, LinearMap.zero_apply, zero_add, prefDeriv_succ D d (Nat.succ_pos d),
      prefDeriv_zero, zero_add]; rfl
  | succ j ih =>
    have hj : j < d := hk
    have hs : (⟨j, Nat.lt_succ_of_lt hj⟩ : Fin (d + 1)) = (⟨j, hj⟩ : Fin d).castSucc := rfl
    rw [prefDeriv_succ D d (Nat.lt_succ_of_lt hj), LinearMap.add_apply, add_right_comm, ih hj.le,
      hs, cochainSlotMap_castSucc_cycOp D ⟨j, hj⟩ ψ, ← map_add,
      prefDeriv_succ D d (Nat.succ_lt_succ hj)]
    rfl

private theorem barC_goodwillieUp (d : ℕ)
    (φ : (Fin (d + 1) → A) →ₘₗ[R] M) :
    barContraction R A M d (goodwillieUp D d φ) =
      cyclicOperator R A M d (cochainSlotMap D d 0 φ) := by
  ext x; rw [barContraction_apply, goodwillieUp_apply, cyclicOperator_apply, cochainSlotMap_apply]
  congr 2; funext k; cases k using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, update_self, comp_apply, Fin.finRotate_symm_zero]; simp [← Fin.succ_last]
  | succ u =>
    rw [Fin.cons_succ, update_of_ne (Fin.succ_ne_zero u), comp_apply, Fin.finRotate_symm_succ,
      Fin.cons_succ]

private theorem pieceOne_eq (m : ℕ) {φ : (Fin (m + 2) → A) →ₘₗ[R] M}
    (hφ : φ ∈ normalizedHochschildCochains R A M (m + 1)) :
    -(∑ k ∈ Finset.Icc 1 (m + 1), (cyclicOperator R A M (m + 1) ^ k)
        (prefDeriv D (m + 1) k (φ - cyclicOperator R A M (m + 1) φ))) =
      cochainLieDeriv D (m + 1) φ - connesB R A M (m + 1) (goodwillieUp D (m + 1) φ) := by
  let L := cyclicOperator R A M (m + 1)
  let s₀ := cochainSlotMap D (m + 1) 0 φ
  rw [show Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) from rfl, Finset.sum_Ico_eq_sum_range]
  simp only [show m + 2 - 1 = m + 1 by omega, add_comm 1]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      (L ^ (j + 1)) (prefDeriv D (m + 1) (j + 1) (φ - L φ)) =
        (L ^ (j + 1)) (prefDeriv D (m + 1) (j + 1) φ) -
          (L ^ (j + 2)) (prefDeriv D (m + 1) (j + 2) φ) + (L ^ (j + 2)) s₀ := by
    have hcyc := eq_sub_of_add_eq (prefDeriv_cycOp D (Finset.mem_range.1 hj) φ)
    rw [map_sub, map_sub, hcyc, map_sub, ← _root_.mul_apply_eq_comp (L ^ (j + 1)) L,
      ← _root_.mul_apply_eq_comp (L ^ (j + 1)) L, ← pow_succ]; abel
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  set g : ℕ → (Fin (m + 2) → A) →ₘₗ[R] M := fun j ↦ (L ^ (j + 1)) (prefDeriv D (m + 1) (j + 1) φ)
  have htel : (∑ j ∈ Finset.range (m + 1), g j) - (∑ j ∈ Finset.range (m + 1), g (j + 1)) =
      g 0 - g (m + 1) := by
    have hsub := congrArg Neg.neg (Finset.sum_range_sub g (m + 1))
    rwa [Finset.sum_sub_distrib, neg_sub, neg_sub] at hsub
  have hg_top : g (m + 1) = cochainLieDeriv D (m + 1) φ := by
    dsimp [g, L]; rw [cyclicOperator_pow_eq_one, _root_.one_apply_eq_self, prefDeriv_full]
  have hg₀ : g 0 = L s₀ := by
    dsimp [g, s₀]; rw [pow_one, prefDeriv_succ D (m + 1) (Nat.succ_pos _), prefDeriv_zero, zero_add]
    rfl
  have hB : connesB R A M (m + 1) (goodwillieUp D (m + 1) φ) =
      (∑ j ∈ Finset.range m, (L ^ (j + 2)) s₀) + L s₀ + s₀ := by
    rw [connesB_eq_cyclicNorm_barContraction_of_mem_normalizedHochschildCochains
        (goodwillieUp_mem_normalizedHochschildCochains D (m + 1) hφ),
      barC_goodwillieUp, ← _root_.mul_apply_eq_comp, cyclicNorm_mul_cyclicOperator, cyclicNorm_def,
      LinearMap.sum_apply, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ m]
    simp only [L, s₀, zero_add, pow_zero, pow_one, _root_.one_apply_eq_self, add_assoc]
  have hsh : (∑ j ∈ Finset.range (m + 1), (L ^ (j + 2)) s₀) =
      (∑ j ∈ Finset.range m, (L ^ (j + 2)) s₀) + s₀ := by
    rw [Finset.sum_range_succ _ m]; dsimp [L]
    rw [cyclicOperator_pow_eq_one, _root_.one_apply_eq_self]
  rw [htel, hg_top, hg₀, hsh, hB]; abel

private theorem prefDeriv_coface_le {m : ℕ} (j : Fin (m + 1))
    {k : ℕ} (hk : k ≤ (j : ℕ)) (ψ : (Fin (m + 1) → A) →ₘₗ[R] M) :
    prefDeriv D (m + 1) k (hochschildCoface R A M j.castSucc ψ) =
      hochschildCoface R A M j.castSucc (prefDeriv D m k ψ) := by
  ext a; rw [prefDeriv_eq_sum_fin D (m + 1) (by have := j.isLt; omega),
    prefDeriv_eq_sum_fin D m (lt_of_le_of_lt hk j.isLt).le]
  simp only [LinearMap.sum_apply, sum_apply, cochainSlotMap_apply, hochschildCoface_apply,
    hochschildFace_castSucc]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg ψ (funext fun q ↦ ?_)
  have := p.isLt
  simp only [Fin.contractNth, update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | rfl

private theorem prefDeriv_coface_ge {m : ℕ} (j : Fin (m + 1))
    {k : ℕ} (hk₁ : (j : ℕ) + 2 ≤ k) (ψ : (Fin (m + 1) → A) →ₘₗ[R] M) :
    prefDeriv D (m + 1) k (hochschildCoface R A M j.castSucc ψ) =
      hochschildCoface R A M j.castSucc (prefDeriv D m (k - 1) ψ) := by
  have hsuf : sufDeriv D (m + 1) k (hochschildCoface R A M j.castSucc ψ) =
      hochschildCoface R A M j.castSucc (sufDeriv D m (k - 1) ψ) := by
    ext a; simp only [sufDeriv, LinearMap.sum_apply, sum_apply, cochainSlotMap_apply,
      hochschildCoface_apply, hochschildFace_castSucc]
    refine (Finset.sum_bij (fun u _ ↦ u.succ) ?_ ?_ ?_ ?_).symm
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hu ⊢
      omega
    · intro u₁ _ u₂ _ h; exact Fin.succ_injective _ h
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases i using Fin.cases with
      | zero => rw [Fin.val_zero] at hi; omega
      | succ u =>
        rw [Fin.val_succ] at hi
        exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, rfl⟩
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      congr 1; funext q
      simp only [Fin.contractNth, update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | omega | rfl
  have h₁ := LinearMap.congr_fun (prefDeriv_add_suf (M := M) D (m + 1) k)
    (hochschildCoface R A M j.castSucc ψ)
  have h₂ := congrArg (hochschildCoface R A M j.castSucc)
    (LinearMap.congr_fun (prefDeriv_add_suf (M := M) D m (k - 1)) ψ)
  rw [LinearMap.add_apply, cochainLieDeriv_hochschildCoface, ← h₂, LinearMap.add_apply, map_add,
    hsuf] at h₁
  exact add_right_cancel h₁

private theorem cycOp_pow_slot_coface {m : ℕ} (u : ℕ)
    (hu : u < m + 1) (ψ : (Fin (m + 1) → A) →ₘₗ[R] M) :
    (cyclicOperator R A M (m + 1) ^ u)
        (cochainSlotMap D (m + 1) ⟨u, Nat.lt_succ_of_lt hu⟩
          (hochschildCoface R A M (⟨u, hu⟩ : Fin (m + 1)).castSucc ψ)) =
      (-1 : ℤ) ^ u • cochainSlotMap D (m + 1) 0
        (hochschildCoface R A M 0 ((cyclicOperator R A M m ^ u) ψ)) := by
  induction u generalizing ψ with
  | zero => simp
  | succ u ih =>
    have hu' : u < m + 1 := Nat.lt_of_succ_lt hu
    have hstep : cyclicOperator R A M (m + 1)
        (cochainSlotMap D (m + 1) ⟨u + 1, Nat.lt_succ_of_lt hu⟩
          (hochschildCoface R A M (⟨u + 1, hu⟩ : Fin (m + 1)).castSucc ψ)) =
        -cochainSlotMap D (m + 1) ⟨u, Nat.lt_succ_of_lt hu'⟩
          (hochschildCoface R A M (⟨u, hu'⟩ : Fin (m + 1)).castSucc
            (cyclicOperator R A M m ψ)) := by
      change cyclicOperator R A M (m + 1)
        (cochainSlotMap D (m + 1) (⟨u, hu'⟩ : Fin (m + 1)).succ
          (hochschildCoface R A M (⟨u, hu'⟩ : Fin (m + 1)).succ ψ)) = _
      rw [← cochainSlotMap_castSucc_cycOp, cyclicOperator_hochschildCoface_succ, map_neg]; rfl
    rw [pow_succ, _root_.mul_apply_eq_comp, hstep, map_neg, ih hu',
      ← _root_.mul_apply_eq_comp _ (cyclicOperator R A M m), ← pow_succ,
      pow_succ (-1 : ℤ), mul_neg_one, neg_smul]

private theorem cycOp_slot_zero_coface_zero (m : ℕ)
    (η : (Fin (m + 1) → A) →ₘₗ[R] M) :
    cyclicOperator R A M (m + 1)
      (cochainSlotMap D (m + 1) 0 (hochschildCoface R A M 0 η)) =
      -goodwillieUp D m η := by
  ext a
  rw [cyclicOperator_apply, cochainSlotMap_apply, hochschildCoface_apply, ← Fin.castSucc_zero,
    hochschildFace_castSucc, Fin.castSucc_zero, neg_apply, goodwillieUp_apply,
    pow_succ (-1 : ℤ) m, mul_neg_one, neg_smul, neg_inj]
  congr 2; funext k; cases k using Fin.cases with
  | zero =>
    rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.cons_zero, Fin.castSucc_zero, update_self,
      update_of_ne (Fin.succ_ne_zero (0 : Fin (m + 1))), comp_apply, comp_apply,
      Fin.finRotate_symm_zero, Fin.finRotate_symm_succ, Fin.castSucc_zero]
  | succ w =>
    rw [Fin.contractNth_apply_of_gt _ _ _ _ (Fin.succ_pos w), Fin.cons_succ,
      update_of_ne (Fin.succ_ne_zero _), comp_apply, Fin.finRotate_symm_succ]; rfl

private def splitTerm (m r : ℕ) (η : (Fin (m + 1) → A) →ₘₗ[R] M) (j : Fin (m + 1)) :
    (Fin (m + 2) → A) →ₘₗ[R] M :=
  (if r ≤ (j : ℕ) then (-1 : ℤ) ^ (j : ℕ) •
      (cyclicOperator R A M (m + 1) ^ r) (hochschildCoface R A M j.castSucc η) else 0) +
    if (j : ℕ) ≤ r then (-1 : ℤ) ^ (j : ℕ) •
      (cyclicOperator R A M (m + 1) ^ (r + 1)) (hochschildCoface R A M j.castSucc η) else 0

private theorem sum_splitTerm_eq {m r : ℕ} (hr : r ≤ m) (η : (Fin (m + 1) → A) →ₘₗ[R] M) :
    (∑ j : Fin (m + 1), splitTerm m r η j) =
      hochschildCoboundary R A M m ((cyclicOperator R A M m ^ r) η) := by
  induction r generalizing η with
  | zero =>
    simp only [splitTerm, Nat.zero_le, ↓reduceIte, pow_zero, zero_add, pow_one,
      _root_.one_apply_eq_self, Nat.le_zero, Finset.sum_add_distrib]
    have hbar : (∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) • hochschildCoface R A M j.castSucc η) =
        barCoboundary R A M m η := by ext; simp
    have h0 : (∑ x : Fin (m + 1), if (x : ℕ) = 0 then (-1 : ℤ) ^ (x : ℕ) •
        cyclicOperator R A M (m + 1) (hochschildCoface R A M x.castSucc η) else 0) =
        (-1 : ℤ) ^ (m + 1) • hochschildCoface R A M (Fin.last (m + 1)) η := by
      rw [Fin.sum_univ_succ]; simp [cyclicOperator_hochschildCoface_zero]
    rw [hbar, h0, ← hochschildCoboundary_eq_barCoboundary_add]
  | succ r ih =>
    rw [← Equiv.sum_comp (finRotate (m + 1)), pow_succ, _root_.mul_apply_eq_comp,
      ← ih (Nat.le_of_succ_le hr)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    induction i using Fin.lastCases with
    | last =>
      rw [finRotate_last]; simp only [splitTerm, Fin.val_zero, Fin.val_last,
        show ¬r + 1 ≤ 0 by omega, Nat.zero_le, Nat.le_of_succ_le hr, show ¬m ≤ r by omega,
        ↓reduceIte, zero_add, add_zero, pow_zero, one_smul, Fin.castSucc_zero]
      rw [show r + 2 = (r + 1) + 1 from rfl, pow_succ, _root_.mul_apply_eq_comp,
        cyclicOperator_hochschildCoface_zero, pow_succ, _root_.mul_apply_eq_comp,
        ← Fin.succ_last m, map_zsmul, cyclicOperator_hochschildCoface_succ, smul_neg, map_neg,
        map_zsmul, pow_succ (-1 : ℤ) m, mul_neg_one, neg_smul, neg_neg]
    | cast u =>
      rw [Fin.finRotate_castSucc]
      have hterm (p : ℕ) : (-1 : ℤ) ^ ((u : ℕ) + 1) •
          (cyclicOperator R A M (m + 1) ^ (p + 1)) (hochschildCoface R A M u.succ.castSucc η) =
          (-1 : ℤ) ^ (u : ℕ) • (cyclicOperator R A M (m + 1) ^ p)
            (hochschildCoface R A M u.castSucc.castSucc (cyclicOperator R A M m η)) := by
        rw [show u.succ.castSucc = u.castSucc.succ from Fin.ext rfl,
          pow_succ (-1 : ℤ), mul_neg_one, neg_smul, pow_succ, _root_.mul_apply_eq_comp,
          cyclicOperator_hochschildCoface_succ, map_neg, smul_neg, neg_neg]
      simp only [splitTerm, Fin.val_succ, Fin.val_castSucc, Nat.succ_le_succ_iff,
        hterm r, hterm (r + 1)]

private theorem sum_prefDeriv_coface {m : ℕ} (j : Fin (m + 1))
    (ψ : (Fin (m + 1) → A) →ₘₗ[R] M) :
    (∑ k ∈ Finset.Icc 1 (m + 1), (-1 : ℤ) ^ (j : ℕ) • (cyclicOperator R A M (m + 1) ^ k)
        (prefDeriv D (m + 1) k (hochschildCoface R A M j.castSucc ψ))) =
      (-goodwillieUp D m ((cyclicOperator R A M m ^ (j : ℕ)) ψ)) +
        ∑ r ∈ Finset.Icc 1 m, splitTerm m r (prefDeriv D m r ψ) j := by
  let L₁ := cyclicOperator R A M (m + 1)
  let δj := hochschildCoface R A M j.castSucc
  let tm (r p : ℕ) := (-1 : ℤ) ^ (j : ℕ) • (L₁ ^ p) (δj (prefDeriv D m r ψ))
  let ltm (k : ℕ) := (-1 : ℤ) ^ (j : ℕ) • (L₁ ^ k) (prefDeriv D (m + 1) k (δj ψ))
  change (∑ k ∈ Finset.Icc 1 (m + 1), ltm k) = _
  have hp : Finset.Icc 1 (m + 1) =
      insert ((j : ℕ) + 1) (Finset.Icc 1 (j : ℕ) ∪ Finset.Icc ((j : ℕ) + 2) (m + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hnot : (j : ℕ) + 1 ∉ Finset.Icc 1 (j : ℕ) ∪ Finset.Icc ((j : ℕ) + 2) (m + 1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (j : ℕ)) (Finset.Icc ((j : ℕ) + 2) (m + 1)) :=
    Finset.disjoint_left.2 fun k h₁ h₂ ↦ by simp only [Finset.mem_Icc] at h₁ h₂; omega
  have hmid : ltm ((j : ℕ) + 1) = tm j (j + 1) -
      goodwillieUp D m ((cyclicOperator R A M m ^ (j : ℕ)) ψ) := by
    dsimp [ltm, tm, L₁, δj]
    rw [prefDeriv_succ D (m + 1) (Nat.lt_succ_of_lt j.isLt), LinearMap.add_apply,
      prefDeriv_coface_le D j le_rfl ψ, map_add, smul_add, sub_eq_add_neg]
    congr 1; rw [pow_succ', _root_.mul_apply_eq_comp, cycOp_pow_slot_coface D j j.isLt ψ,
      map_zsmul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
      cycOp_slot_zero_coface_zero]
  have hlow : (∑ k ∈ Finset.Icc 1 (j : ℕ), ltm k) =
      ∑ r ∈ (Finset.Icc 1 m).filter (· ≤ (j : ℕ)), tm r r := by
    rw [show Finset.Icc 1 (j : ℕ) = (Finset.Icc 1 m).filter (· ≤ (j : ℕ)) by
      have := j.isLt; ext r; simp only [Finset.mem_Icc, Finset.mem_filter]; omega]
    exact Finset.sum_congr rfl fun r hr ↦ by
      dsimp [ltm, tm, δj]; rw [prefDeriv_coface_le D j (Finset.mem_filter.1 hr).2 ψ]
  have hrew : (∑ k ∈ Finset.Icc ((j : ℕ) + 2) (m + 1), ltm k) =
      ∑ r ∈ Finset.Icc ((j : ℕ) + 1) m, tm r (r + 1) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr
      exact ⟨r + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, Nat.add_sub_cancel r 1⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk; dsimp [ltm, tm, δj]
      rw [prefDeriv_coface_ge D j hk.1 ψ, Nat.sub_add_cancel (by omega)]
  have hhigh : tm j (j + 1) + (∑ k ∈ Finset.Icc ((j : ℕ) + 2) (m + 1), ltm k) =
      ∑ r ∈ (Finset.Icc 1 m).filter ((j : ℕ) ≤ ·), tm r (r + 1) := by
    rw [hrew]; rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
    · dsimp [tm]; rw [hj0, prefDeriv_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero,
        zero_add]; congr 1; ext r; simp
    · have hm' : (j : ℕ) ∈ (Finset.Icc 1 m).filter ((j : ℕ) ≤ ·) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have he : ((Finset.Icc 1 m).filter ((j : ℕ) ≤ ·)).erase (j : ℕ) =
          Finset.Icc ((j : ℕ) + 1) m := by
        ext r; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ hm', he]
  rw [hp, Finset.sum_insert hnot, Finset.sum_union hdisj, hmid, hlow]
  simp only [splitTerm, Finset.sum_add_distrib, ← Finset.sum_filter]
  dsimp [tm, L₁, δj] at hhigh ⊢; rw [← hhigh]; abel

private theorem pieceTwo_eq (m : ℕ) {φ : (Fin (m + 2) → A) →ₘₗ[R] M}
    (hφ : φ ∈ normalizedHochschildCochains R A M (m + 1)) :
    (∑ k ∈ Finset.Icc 1 (m + 1), (cyclicOperator R A M (m + 1) ^ k)
        (prefDeriv D (m + 1) k (barCoboundary R A M m (barContraction R A M m φ)))) =
      -goodwillieUp D m (connesB R A M m φ) -
        hochschildCoboundary R A M m (goodwillieDown D m φ) := by
  set ψ := barContraction R A M m φ
  have hbar : barCoboundary R A M m ψ =
      ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) • hochschildCoface R A M j.castSucc ψ := by ext; simp
  simp_rw [hbar, map_sum, map_zsmul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ sum_prefDeriv_coface D j ψ,
    Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range
      (fun j ↦ -goodwillieUp D m ((cyclicOperator R A M m ^ j) ψ)) (m + 1)]
  have h1 : (∑ j ∈ Finset.range (m + 1), -goodwillieUp D m ((cyclicOperator R A M m ^ j) ψ)) =
      -goodwillieUp D m (connesB R A M m φ) := by
    rw [Finset.sum_neg_distrib, neg_inj, ← map_sum, ← LinearMap.sum_apply, ← cyclicNorm_def,
      ← connesB_eq_cyclicNorm_barContraction_of_mem_normalizedHochschildCochains hφ]
  rw [h1, sub_eq_add_neg]; congr 1
  rw [Finset.sum_comm, Finset.sum_congr rfl fun r hr ↦
      sum_splitTerm_eq (Finset.mem_Icc.1 hr).2 _, ← map_sum, goodwillieDown_eq_sum D m φ,
    map_neg, neg_neg]

/-- Positive-degree Rinehart–Goodwillie–Cartan homotopy identity on normalized cochains:
`B_{m+1}(e_D φ) + e_D(B_m φ) + b_m(E_D φ) + E_D(b_{m+1} φ) = L_D φ`. -/
theorem connesB_goodwillieUp_add_goodwillieUp_connesB_add
    (m : ℕ)
    {φ : (Fin (m + 2) → A) →ₘₗ[R] M} (hφ : φ ∈ normalizedHochschildCochains R A M (m + 1)) :
    connesB R A M (m + 1) (goodwillieUp D (m + 1) φ) +
      goodwillieUp D m (connesB R A M m φ) +
      hochschildCoboundary R A M m (goodwillieDown D m φ) +
      goodwillieDown D (m + 1) (hochschildCoboundary R A M (m + 1) φ) =
      cochainLieDeriv D (m + 1) φ := by
  have hdown : goodwillieDown D (m + 1) (hochschildCoboundary R A M (m + 1) φ) =
      cochainLieDeriv D (m + 1) φ - connesB R A M (m + 1) (goodwillieUp D (m + 1) φ) +
        (-goodwillieUp D m (connesB R A M m φ) -
          hochschildCoboundary R A M m (goodwillieDown D m φ)) := by
    have hs (k : ℕ) : (cyclicOperator R A M (m + 1) ^ k) (prefDeriv D (m + 1) k
        ((φ - cyclicOperator R A M (m + 1) φ) - barCoboundary R A M m (barContraction R A M m φ))) =
        (cyclicOperator R A M (m + 1) ^ k)
          (prefDeriv D (m + 1) k (φ - cyclicOperator R A M (m + 1) φ)) -
          (cyclicOperator R A M (m + 1) ^ k)
            (prefDeriv D (m + 1) k (barCoboundary R A M m (barContraction R A M m φ))) := by
      rw [map_sub, map_sub]
    rw [goodwillieDown_eq_sum, barC_cobdry_succ]; simp_rw [hs]
    rw [Finset.sum_sub_distrib, neg_sub, sub_eq_neg_add, pieceOne_eq D m hφ, pieceTwo_eq D m hφ]
  rw [hdown]; abel

private def mixedHomotopyAux :
    ∀ n, normalizedHochschildCochains R A M n →ₗ[R] Π₀ k, normalizedHochschildCochains R A M k
  | 0 => (DFinsupp.lsingle 1).comp (normUp D 0)
  | n + 1 => (DFinsupp.lsingle (n + 2)).comp (normUp D (n + 1)) +
      (DFinsupp.lsingle n).comp (normDown D n)

/-- Goodwillie's two-component Cartan contracting homotopy `H_D = e_D + E_D` on finitely supported
families `Π₀ n, normalizedHochschildCochains R A M n`. -/
def normalizedMixedCartanHomotopy :
    (Π₀ n, normalizedHochschildCochains R A M n) →ₗ[R]
      Π₀ n, normalizedHochschildCochains R A M n :=
  DFinsupp.lsum ℕ (mixedHomotopyAux D)

/-- The degree-`0` component of `normalizedMixedCartanHomotopy D φ` vanishes. -/
@[simp]
theorem normalizedMixedCartanHomotopy_apply_zero
    (φ : Π₀ n, normalizedHochschildCochains R A M n) :
    normalizedMixedCartanHomotopy D φ 0 = 0 := by
  induction φ using DFinsupp.induction with
  | h0 => simp
  | ha m x φ _ _ ih =>
    rw [map_add, DFinsupp.add_apply, ih, add_zero]
    rcases m with _ | _ | m <;>
      simp [normalizedMixedCartanHomotopy, mixedHomotopyAux, normDown_zero]

/-- The degree-`(n + 1)` component of `normalizedMixedCartanHomotopy D φ` is
`e_D (φ n) + E_D (φ (n + 2))`. -/
theorem normalizedMixedCartanHomotopy_apply_succ
    (φ : Π₀ n, normalizedHochschildCochains R A M n) (n : ℕ) :
    normalizedMixedCartanHomotopy D φ (n + 1) =
      ⟨goodwillieUp D n (φ n), goodwillieUp_mem_normalizedHochschildCochains D n (φ n).2⟩ +
      ⟨goodwillieDown D (n + 1) (φ (n + 2)),
        goodwillieDown_mem_normalizedHochschildCochains D (n + 1) (φ (n + 2)).2⟩ := by
  change normalizedMixedCartanHomotopy D φ (n + 1) =
    normUp D n (φ n) + normDown D (n + 1) (φ (n + 2))
  induction φ using DFinsupp.induction with
  | h0 => simp
  | ha m x φ _ _ ih =>
    rw [map_add, DFinsupp.add_apply, ih, DFinsupp.add_apply, DFinsupp.add_apply, map_add,
      map_add, add_add_add_comm]; congr 1
    rcases m with _ | m
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [normalizedMixedCartanHomotopy, mixedHomotopyAux]
      · simp [normalizedMixedCartanHomotopy, mixedHomotopyAux, hn, Ne.symm hn]
    · rcases eq_or_ne n (m + 1) with rfl | h₁
      · simp [normalizedMixedCartanHomotopy, mixedHomotopyAux, show m ≠ m + 1 + 1 by omega]
      rcases eq_or_ne m (n + 1) with rfl | h₂
      · simp [normalizedMixedCartanHomotopy, mixedHomotopyAux, show n + 1 + 1 ≠ n by omega]
      simp [normalizedMixedCartanHomotopy, mixedHomotopyAux, h₂, Ne.symm h₁]

/-- Rinehart–Goodwillie–Cartan homotopy formula on the normalized mixed complex:
`(b + B) ∘ H_D + H_D ∘ (b + B) = L_D`. -/
theorem normalizedMixedDifferential_comp_cartanHomotopy_add :
    normalizedMixedDifferential R A M ∘ₗ normalizedMixedCartanHomotopy D +
      normalizedMixedCartanHomotopy D ∘ₗ normalizedMixedDifferential R A M =
      normalizedMixedLieDeriv D := by
  refine LinearMap.ext fun φ ↦ DFinsupp.ext fun m ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, DFinsupp.add_apply,
    normalizedMixedLieDeriv_apply]
  rcases m with _ | _ | d
  · simp only [normalizedMixedDifferential_apply_zero, normalizedMixedCartanHomotopy_apply_succ,
      normalizedMixedCartanHomotopy_apply_zero, add_zero, map_add]
    apply Subtype.ext
    simpa [connesB_goodwillieDown_eq_zero_of_mem_normalizedHochschildCochains D 0 (φ 2).2] using
      connesB_goodwillieUp_zero_add_goodwillieDown_hochschildCoboundary_zero D (φ 0).1
  · simp only [normalizedMixedDifferential_apply_succ, normalizedMixedCartanHomotopy_apply_zero,
      normalizedMixedCartanHomotopy_apply_succ, normalizedMixedDifferential_apply_zero,
      map_zero, zero_add, map_add]
    apply Subtype.ext
    have hc := connesB_goodwillieUp_add_goodwillieUp_connesB_add D 0 (φ 1).2
    rw [goodwillieDown_zero, LinearMap.zero_apply, map_zero, add_zero] at hc
    simpa [connesB_goodwillieDown_eq_zero_of_mem_normalizedHochschildCochains D 1 (φ 3).2,
      goodwillieDown_connesB_eq_zero_of_mem_normalizedHochschildCochains D 1 (φ 3).2,
      add_assoc] using hc
  · simp only [normalizedMixedDifferential_apply_succ, normalizedMixedCartanHomotopy_apply_succ,
      map_add]
    apply Subtype.ext
    simp only [Submodule.coe_add, coe_normalizedHochschildCoboundary, coe_normalizedConnesB,
      coe_normalizedLieDeriv_apply, map_add,
      connesB_goodwillieDown_eq_zero_of_mem_normalizedHochschildCochains D (d + 2) (φ (d + 4)).2,
      goodwillieDown_connesB_eq_zero_of_mem_normalizedHochschildCochains D (d + 2) (φ (d + 4)).2,
      add_zero]
    have hb := hochschildCoboundary_goodwillieUp_add_goodwillieUp_hochschildCoboundary D d (φ d).1
    have hc := connesB_goodwillieUp_add_goodwillieUp_connesB_add D (d + 1) (φ (d + 2)).2
    rw [← hc, ← add_zero (connesB R A M (d + 2) _ + _ + _ + _), ← hb]; abel

private theorem mixedHomotopy_ι_of_ne {i : ZMod 2}
    (φ : normalizedPeriodicCochains R A M i) {m : ℕ} (hm : (m : ZMod 2) ≠ i + 1) :
    normalizedMixedCartanHomotopy D (normalizedPeriodicCochainsι R A M i φ) m = 0 := by
  have key : ∀ a b : ZMod 2, a + 1 ≠ b + 1 → a ≠ b ∧ a + 2 ≠ b := by decide
  rcases m with _ | n; · simp
  have h := key n i (by simpa using hm)
  rw [normalizedMixedCartanHomotopy_apply_succ, normalizedPeriodicCochainsι_apply_of_ne _ h.1,
    normalizedPeriodicCochainsι_apply_of_ne _ (by simpa using h.2)]
  ext; simp

/-- Parity-shifting Cartan contracting homotopy `H_D : C_per^i(A; M) →ₗ[R] C_per^{i+1}(A; M)`. -/
def normalizedPeriodicCartanHomotopy (i : ZMod 2) :
    normalizedPeriodicCochains R A M i →ₗ[R] normalizedPeriodicCochains R A M (i + 1) :=
  DFinsupp.subtypeDomainLinearMap R (fun n : ℕ ↦ normalizedHochschildCochains R A M n)
      (fun n : ℕ ↦ (n : ZMod 2) = i + 1) ∘ₗ
    normalizedMixedCartanHomotopy D ∘ₗ normalizedPeriodicCochainsι R A M i

/-- Definitional equation for `normalizedPeriodicCartanHomotopy`. -/
theorem normalizedPeriodicCartanHomotopy_def (i : ZMod 2) :
    normalizedPeriodicCartanHomotopy (M := M) D i =
      DFinsupp.subtypeDomainLinearMap R (fun n : ℕ ↦ normalizedHochschildCochains R A M n)
        (fun n : ℕ ↦ (n : ZMod 2) = i + 1) ∘ₗ
        normalizedMixedCartanHomotopy D ∘ₗ normalizedPeriodicCochainsι R A M i := (rfl)

/-- Evaluation formula for `normalizedPeriodicCartanHomotopy` on parity-`(i + 1)` degrees. -/
@[simp, grind =]
theorem normalizedPeriodicCartanHomotopy_apply (i : ZMod 2)
    (φ : normalizedPeriodicCochains R A M i) (m : {n : ℕ // (n : ZMod 2) = i + 1}) :
    normalizedPeriodicCartanHomotopy D i φ m =
      normalizedMixedCartanHomotopy D (normalizedPeriodicCochainsι R A M i φ) m.1 := (rfl)

/-- Inclusion of periodic cochains intertwines `normalizedPeriodicCartanHomotopy` with
`normalizedMixedCartanHomotopy`. -/
@[simp]
theorem normalizedPeriodicCochainsι_normalizedPeriodicCartanHomotopy
    (i : ZMod 2) (φ : normalizedPeriodicCochains R A M i) :
    normalizedPeriodicCochainsι R A M (i + 1) (normalizedPeriodicCartanHomotopy D i φ) =
      normalizedMixedCartanHomotopy D (normalizedPeriodicCochainsι R A M i φ) := by
  rw [normalizedPeriodicCochainsι_apply]
  exact DFinsupp.extendDomain_subtypeDomain fun _ hm ↦ mixedHomotopy_ι_of_ne D φ hm

private theorem ι_diff_succ_self (i : ZMod 2) (ψ : normalizedPeriodicCochains R A M (i + 1)) :
    normalizedPeriodicCochainsι R A M i (normalizedPeriodicDifferential R A M (i + 1) i ψ) =
      normalizedMixedDifferential R A M (normalizedPeriodicCochainsι R A M (i + 1) ψ) := by
  have hi : i + 1 + 1 = i := by rw [add_assoc, add_eq_left]; decide
  have h := normalizedPeriodicCochainsι_normalizedPeriodicDifferential (i + 1) ψ
  rwa [hi] at h

/-- Parity-graded Cartan homotopy identity on normalized periodic cochains via
`normalizedPeriodicCochainsι`: `ι_i(d(H_D φ)) + ι_{i+1+1}(H_D(d φ)) = ι_i(L_D φ)`. -/
theorem normalizedPeriodicCochainsι_differential_cartanHomotopy_add
    (i : ZMod 2) (φ : normalizedPeriodicCochains R A M i) :
    normalizedPeriodicCochainsι R A M i
        (normalizedPeriodicDifferential R A M (i + 1) i (normalizedPeriodicCartanHomotopy D i φ)) +
      normalizedPeriodicCochainsι R A M (i + 1 + 1)
        (normalizedPeriodicCartanHomotopy D (i + 1)
          (normalizedPeriodicDifferential R A M i (i + 1) φ)) =
      normalizedPeriodicCochainsι R A M i (normalizedPeriodicLieDeriv D i φ) := by
  have hm := LinearMap.congr_fun (normalizedMixedDifferential_comp_cartanHomotopy_add (M := M) D)
    (normalizedPeriodicCochainsι R A M i φ)
  simp only [LinearMap.add_apply, LinearMap.comp_apply] at hm
  rw [ι_diff_succ_self, normalizedPeriodicCochainsι_normalizedPeriodicCartanHomotopy,
    normalizedPeriodicCochainsι_normalizedPeriodicCartanHomotopy,
    normalizedPeriodicCochainsι_normalizedPeriodicDifferential, hm,
    normalizedPeriodicCochainsι_normalizedPeriodicLieDeriv]

/-- Componentwise parity-graded Cartan homotopy identity on normalized periodic cochains. -/
theorem normalizedPeriodicDifferential_cartanHomotopy_add_apply
    (i : ZMod 2)
    (φ : normalizedPeriodicCochains R A M i) (m : ℕ) (hm : (m : ZMod 2) = i) :
    normalizedPeriodicDifferential R A M (i + 1) i
        (normalizedPeriodicCartanHomotopy D i φ) ⟨m, hm⟩ +
      normalizedPeriodicCartanHomotopy D (i + 1)
        (normalizedPeriodicDifferential R A M i (i + 1) φ)
        ⟨m, hm.trans ((by decide : ∀ x : ZMod 2, x = x + 1 + 1) i)⟩ =
      normalizedPeriodicLieDeriv D i φ ⟨m, hm⟩ := by
  have hi : (m : ZMod 2) = i + 1 + 1 := hm.trans ((by decide : ∀ x : ZMod 2, x = x + 1 + 1) i)
  have h := congrArg (fun x ↦ x m)
    (normalizedPeriodicCochainsι_differential_cartanHomotopy_add D i φ)
  simpa only [DFinsupp.add_apply, normalizedPeriodicCochainsι_apply_of_eq _ hm,
    normalizedPeriodicCochainsι_apply_of_eq _ hi] using h

variable (M) in
/-- **Rinehart–Goodwillie–Cartan Periodic Triviality**: for every derivation `D ∈ Der_R(A)` of a
unital associative `R`-algebra `A` over any commutative ring `R` and every parity `i : ZMod 2`,
the induced Lie derivative `L_D` on `HP_norm^i(A; M)` is identically zero. -/
theorem normalizedPeriodicCohomology.lieDeriv_eq_zero
    (i : ZMod 2) :
    normalizedPeriodicCohomology.lieDeriv M D i = 0 := by
  ext x; obtain ⟨φ, rfl⟩ := normalizedPeriodicCohomology.mk_surjective i x
  rw [normalizedPeriodicCohomology.lieDeriv_mk, LinearMap.zero_apply,
    normalizedPeriodicCohomology.mk_eq_zero_iff]
  refine ⟨normalizedPeriodicCartanHomotopy D i φ.1, ?_⟩
  have hd : normalizedPeriodicDifferential R A M i (i + 1) φ.1 = 0 :=
    mem_normalizedPeriodicCocycles_iff.1 φ.2
  ext ⟨m, hm⟩ : 1
  have h := normalizedPeriodicDifferential_cartanHomotopy_add_apply D i φ.1 m hm
  rwa [hd, map_zero, DFinsupp.zero_apply, add_zero] at h
end CartanAndPeriodic
end Goodwillie
end TauCeti
