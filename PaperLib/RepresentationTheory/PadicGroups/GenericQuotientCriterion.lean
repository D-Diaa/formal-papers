module

public import PaperLib.RepresentationTheory.PadicGroups.UnlinkedSegmentCommute
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Whittaker Unipotent Equivariance, Rodier Heredity, and Generic Langlands Quotients

Establishes the nondegenerate Whittaker functional calculus on upper-triangular unipotent subgroups
of $\mathrm{GL}_n(R)$ ($n \ge 2$) together with the Bernstein-Zelevinsky, Rodier, and
Jacquet-Shalika characterization of generic Langlands quotients $L(\Delta_1, \dots, \Delta_t)$,
covering superdiagonal additivity and negation on $U_n(R)$, right-unipotent Whittaker equivariance
and determinant-character vanishing, greedy maximal extraction of the unique pairwise-unlinked
generic multisegment on any cuspidal support, highest Bernstein-Zelevinsky derivatives, Rodier's
multiplicity-one heredity, Möbius inversion, exact Whittaker radical sequences, and the three-way
Langlands genericity criterion.
References: Zelevinsky (1980), Ann. Sci. École Norm. Sup. (4) **13**, 165–210. Rodier (1982),
Lecture Notes in Math. **880**, 408–424. Jacquet–Shalika (1983), Amer. J. Math. **105**, 367–464.
-/

@[expose] public section

namespace RepresentationTheory.PadicGroups.GenericQuotientCriterion

open RepresentationTheory.PadicGroups.UnlinkedSegmentCommute

/-! ### Section 1: Upper-Triangular Unipotent Subgroup and Whittaker Sign Law -/

/-- Upper-triangular unipotent $n \times n$ matrices: ones on the diagonal, zeros below. -/
def IsUpperUnip {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, A i i = 1) ∧ ∀ i j : Fin n, j < i → A i j = 0
/-- The $n \times n$ identity matrix is upper-triangular unipotent. -/
@[scoped simp]
theorem isUpperUnip_one {n : ℕ} {R : Type*} [CommRing R] :
    IsUpperUnip (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨fun _ ↦ Matrix.one_apply_eq _, fun _ _ hji ↦ Matrix.one_apply_ne (ne_of_gt hji)⟩
/-- Closure of `IsUpperUnip` under matrix multiplication. -/
theorem isUpperUnip_mul {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperUnip A) (hB : IsUpperUnip B) :
    IsUpperUnip (A * B) := by
  refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.1 i, hB.1 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA.2 i k hlt, zero_mul]
      · rw [hB.2 k i hgt, mul_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k < i
    · rw [hA.2 i k hki, zero_mul]
    · rw [hB.2 k j (lt_of_lt_of_le hji (le_of_not_gt hki)), mul_zero]
/-- Every upper-triangular unipotent matrix has determinant equal to $1$. -/
theorem det_of_isUpperUnip {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUpperUnip A) : Matrix.det A = 1 := by
  have htri : A.BlockTriangular id := fun i j hij ↦ hA.2 i j hij
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ ↦ hA.1 i
/-- Closure of `IsUpperUnip` under group inversion inside $\mathrm{GL}_n(R)$. -/
theorem isUpperUnip_gl_inv {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) (hg : IsUpperUnip g.val) :
    IsUpperUnip (g⁻¹).val := by
  have hmul : g.val * (g⁻¹).val = 1 := Matrix.GeneralLinearGroup.coe_mul g g⁻¹ ▸
    by simp only [mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hbelow : ∀ d : ℕ, ∀ i j : Fin n, n - 1 - i.1 ≤ d → j < i → (g⁻¹).val i j = 0 := by
    intro d
    induction d with
    | zero =>
      intro i j hd hji
      have hrow := congrFun (congrFun hmul i) j
      rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_gt hji), Finset.sum_eq_single i] at hrow
      · rwa [hg.1 i, one_mul] at hrow
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hg.2 i k hlt, zero_mul]
        · exfalso
          have hi_b := i.2
          have hk_b := k.2
          have hik : i.1 < k.1 := hgt
          omega
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    | succ m ih =>
      intro i j hd hji
      by_cases hle : n - 1 - i.1 ≤ m
      · exact ih i j hle hji
      · have hrow := congrFun (congrFun hmul i) j
        rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_gt hji), Finset.sum_eq_single i] at hrow
        · rwa [hg.1 i, one_mul] at hrow
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hg.2 i k hlt, zero_mul]
          · have hik : i.1 < k.1 := hgt
            rw [ih k j (by omega) (lt_trans hji hgt), mul_zero]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hsub : ∀ i j : Fin n, j < i → (g⁻¹).val i j = 0 :=
    fun i j hji ↦ hbelow (n - 1 - i.1) i j le_rfl hji
  refine ⟨fun i ↦ ?_, hsub⟩
  have hdiag := congrFun (congrFun hmul i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i] at hdiag
  · rwa [hg.1 i, one_mul] at hdiag
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hg.2 i k hlt, zero_mul]
    · rw [hsub k i hgt, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi
/-- Subgroup $U_n(R) \le \mathrm{GL}_n(R)$ of upper-triangular unipotent matrices. -/
def upperUnipSubgrp (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g | IsUpperUnip g.val}
  mul_mem' ha hb := isUpperUnip_mul ha hb
  one_mem' := isUpperUnip_one
  inv_mem' ha := isUpperUnip_gl_inv _ ha
/-- Canonical subgroup inclusion $\eta_n : U_n(R) \to \mathrm{GL}_n(R)$. -/
def etaUnip {n : ℕ} {R : Type*} [CommRing R] (u : upperUnipSubgrp n R) :
    Matrix.GeneralLinearGroup (Fin n) R := u.val
/-- Multiplicativity $\eta_n(u_1 u_2) = \eta_n(u_1)\,\eta_n(u_2)$. -/
@[scoped simp]
theorem etaUnip_mul {n : ℕ} {R : Type*} [CommRing R] (u₁ u₂ : upperUnipSubgrp n R) :
    etaUnip (u₁ * u₂) = etaUnip u₁ * etaUnip u₂ := rfl
/-- Inverse compatibility $\eta_n(u^{-1}) = (\eta_n(u))^{-1}$. -/
@[scoped simp]
theorem etaUnip_inv {n : ℕ} {R : Type*} [CommRing R] (u : upperUnipSubgrp n R) :
    etaUnip u⁻¹ = (etaUnip u)⁻¹ := rfl
/-- Identity determinant law $\det(\eta_n(u)) = 1$ in $R^\times$. -/
@[scoped simp]
theorem det_etaUnip {n : ℕ} {R : Type*} [CommRing R] (u : upperUnipSubgrp n R) :
    Matrix.GeneralLinearGroup.det (etaUnip u) = 1 := by
  ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  exact det_of_isUpperUnip u.2
/-- Every upper-triangular unipotent element lies in the kernel of `glDetNorm`. -/
theorem glDetNorm_etaUnip {n : ℕ} {R : Type*} [CommRing R]
    (v : PadicValScale) (valHom : Rˣ →* Multiplicative ℤ) (u : upperUnipSubgrp n R) :
    glDetNorm v valHom (etaUnip u) = 1 := by
  rw [glDetNorm_def, scaleDetNorm_def, det_etaUnip, map_one, toAdd_one, mul_zero, detNorm_zero]
/-- Exact superdiagonal additivity $(A B)_{i, i+1} = A_{i, i+1} + B_{i, i+1}$. -/
theorem superdiag_mul {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperUnip A) (hB : IsUpperUnip B)
    (i : Fin n) (hi : i.1 + 1 < n) :
    (A * B) i ⟨i.1 + 1, hi⟩ = A i ⟨i.1 + 1, hi⟩ + B i ⟨i.1 + 1, hi⟩ := by
  let j : Fin n := ⟨i.1 + 1, hi⟩
  have hij : i ≠ j := fun hEq ↦ by
    have hv := congrArg Fin.val hEq
    simp only [j] at hv
    omega
  rw [Matrix.mul_apply]
  have hsub : (∑ k : Fin n, A i k * B k j) = ∑ k ∈ ({i, j} : Finset (Fin n)), A i k * B k j :=
    (Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      by_cases hki : k < i
      · rw [hA.2 i k hki, zero_mul]
      · have hjk : j < k := by
          have hik : i.1 ≤ k.1 := le_of_not_gt hki
          have h1 : k.1 ≠ i.1 := fun he ↦ hk.1 (Fin.ext he)
          have h2 : k.1 ≠ i.1 + 1 := fun he ↦ hk.2 (Fin.ext he)
          change i.1 + 1 < k.1
          omega
        rw [hB.2 k j hjk, mul_zero]).symm
  rw [hsub, Finset.sum_pair hij, hA.1 i, one_mul, hB.1 j, mul_one, add_comm]
/-- Exact superdiagonal negation $(\eta_n(u)^{-1})_{i, i+1} = -(\eta_n(u))_{i, i+1}$ on $U_n(R)$. -/
theorem superdiag_inv {n : ℕ} {R : Type*} [CommRing R]
    (u : upperUnipSubgrp n R) (i : Fin n) (hi : i.1 + 1 < n) :
    ((etaUnip u)⁻¹).val i ⟨i.1 + 1, hi⟩ = -(etaUnip u).val i ⟨i.1 + 1, hi⟩ := by
  have hprod := superdiag_mul u.2 (u⁻¹).2 i hi
  have hone : (u.val.val * (u⁻¹).val.val) i ⟨i.1 + 1, hi⟩ = 0 := by
    have hm : u.val.val * (u⁻¹).val.val = 1 :=
      Matrix.GeneralLinearGroup.coe_mul u.val (u.val)⁻¹ ▸
        by simp only [mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [hm]
    refine Matrix.one_apply_ne fun hEq ↦ ?_
    have hv := congrArg Fin.val hEq
    simp only at hv
    omega
  rw [hone] at hprod
  exact eq_neg_of_add_eq_zero_right hprod.symm
/-- Nondegenerate Whittaker character $\psi_N(u) = \prod_{i + 1 < n} \psi_v(u_{i, i+1})$ on
$U_n(R)$. -/
def psiWhittaker {n : ℕ} {R : Type*} [CommRing R]
    (ψ : R → ℂˣ) (u : upperUnipSubgrp n R) : ℂˣ :=
  ∏ i : {i : Fin n // i.1 + 1 < n}, ψ ((etaUnip u).val i.1 ⟨i.1.1 + 1, i.2⟩)
private theorem addChar_zero_eq_one {R : Type*} [CommRing R]
    {ψ : R → ℂˣ} (hψ : ∀ x y : R, ψ (x + y) = ψ x * ψ y) : ψ 0 = 1 := by
  have h0 := hψ 0 0
  rw [add_zero] at h0
  simpa only [inv_mul_cancel_left, inv_mul_cancel] using congrArg ((ψ 0)⁻¹ * ·) h0.symm
/-- Multiplicativity $\psi_N(u_1 u_2) = \psi_N(u_1)\,\psi_N(u_2)$ of `psiWhittaker`. -/
theorem psiWhittaker_mul {n : ℕ} {R : Type*} [CommRing R]
    {ψ : R → ℂˣ} (hψ : ∀ x y : R, ψ (x + y) = ψ x * ψ y)
    (u₁ u₂ : upperUnipSubgrp n R) :
    psiWhittaker ψ (u₁ * u₂) = psiWhittaker ψ u₁ * psiWhittaker ψ u₂ := by
  unfold psiWhittaker
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun idx _ ↦ ?_
  change ψ ((u₁.val.val * u₂.val.val) idx.1 ⟨idx.1.1 + 1, idx.2⟩) =
    ψ (u₁.val.val idx.1 ⟨idx.1.1 + 1, idx.2⟩) * ψ (u₂.val.val idx.1 ⟨idx.1.1 + 1, idx.2⟩)
  rw [superdiag_mul u₁.2 u₂.2 idx.1 idx.2, hψ]
/-- Inverse law $\psi_N(u^{-1}) = (\psi_N(u))^{-1}$ of `psiWhittaker`. -/
theorem psiWhittaker_inv {n : ℕ} {R : Type*} [CommRing R]
    {ψ : R → ℂˣ} (hψ : ∀ x y : R, ψ (x + y) = ψ x * ψ y) (u : upperUnipSubgrp n R) :
    psiWhittaker ψ u⁻¹ = (psiWhittaker ψ u)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← psiWhittaker_mul hψ, inv_mul_cancel]
  unfold psiWhittaker
  refine Finset.prod_eq_one fun idx _ ↦ ?_
  have hne : idx.1 ≠ ⟨idx.1.1 + 1, idx.2⟩ := fun hEq ↦ by
    have hv := congrArg Fin.val hEq
    simp only at hv
    omega
  change ψ ((1 : Matrix (Fin n) (Fin n) R) idx.1 ⟨idx.1.1 + 1, idx.2⟩) = 1
  rw [Matrix.one_apply_ne hne]
  exact addChar_zero_eq_one hψ
/-- Right-unipotent Whittaker equivariance $W(g \cdot (\eta_n(u))^{-1}) = (\psi_N(u))^{-1} W(g)$. -/
def IsRightWhittaker {n : ℕ} {R : Type*} [CommRing R]
    (ψ : R → ℂˣ) (W : Matrix.GeneralLinearGroup (Fin n) R → ℂ) : Prop :=
  ∀ (g : Matrix.GeneralLinearGroup (Fin n) R) (u : upperUnipSubgrp n R),
    W (g * (etaUnip u)⁻¹) = ((psiWhittaker ψ u)⁻¹ : ℂˣ).val * W g
/-- Canonical unipotent-coset Whittaker indicator extending $\psi_N$ by $0$ off $U_n(R)$. -/
noncomputable def unipWhittakerInd (n : ℕ) {R : Type*} [CommRing R]
    (ψ : R → ℂˣ) (g : Matrix.GeneralLinearGroup (Fin n) R) : ℂ :=
  @dite ℂ (g ∈ upperUnipSubgrp n R) (Classical.dec _)
    (fun hg ↦ (psiWhittaker ψ ⟨g, hg⟩ : ℂˣ).val) (fun _ ↦ 0)
/-- The indicator `unipWhittakerInd` is right Whittaker equivariant with value $1$ at $1$. -/
theorem isRightWhittaker_ind (n : ℕ) {R : Type*} [CommRing R]
    {ψ : R → ℂˣ} (hψ : ∀ x y : R, ψ (x + y) = ψ x * ψ y) :
    unipWhittakerInd n ψ 1 = 1 ∧ IsRightWhittaker ψ (unipWhittakerInd n ψ) := by
  refine ⟨?_, fun g u ↦ ?_⟩
  · unfold unipWhittakerInd
    rw [dite_eq_left_of_eq_true (eq_true (upperUnipSubgrp n R).one_mem)]
    have h1 : psiWhittaker ψ (1 : upperUnipSubgrp n R) = 1 := by
      unfold psiWhittaker
      refine Finset.prod_eq_one fun idx _ ↦ ?_
      have hne : idx.1 ≠ ⟨idx.1.1 + 1, idx.2⟩ := fun hEq ↦ by
        have hv := congrArg Fin.val hEq
        simp only at hv
        omega
      change ψ ((1 : Matrix (Fin n) (Fin n) R) idx.1 ⟨idx.1.1 + 1, idx.2⟩) = 1
      rw [Matrix.one_apply_ne hne]
      exact addChar_zero_eq_one hψ
    exact congrArg Units.val h1
  · unfold unipWhittakerInd
    by_cases hg : g ∈ upperUnipSubgrp n R
    · have hgu : g * (etaUnip u)⁻¹ ∈ upperUnipSubgrp n R :=
        (upperUnipSubgrp n R).mul_mem hg ((upperUnipSubgrp n R).inv_mem u.2)
      rw [dite_eq_left_of_eq_true (eq_true hgu), dite_eq_left_of_eq_true (eq_true hg)]
      have hsub : (⟨g * (etaUnip u)⁻¹, hgu⟩ : upperUnipSubgrp n R) = ⟨g, hg⟩ * u⁻¹ := rfl
      rw [hsub, psiWhittaker_mul hψ, psiWhittaker_inv hψ, Units.val_mul, mul_comm]
    · have hgu : g * (etaUnip u)⁻¹ ∉ upperUnipSubgrp n R := fun hm ↦ hg (by
        have h1 := (upperUnipSubgrp n R).mul_mem hm u.2
        rwa [etaUnip, mul_assoc, inv_mul_cancel, mul_one] at h1)
      rw [dite_eq_right_of_eq_false (eq_false hgu),
        dite_eq_right_of_eq_false (eq_false hg), mul_zero]
/-- Equivalence of inverse-form and positive-form right-unipotent Whittaker equivariance. -/
theorem isRightWhittaker_pos {n : ℕ} {R : Type*} [CommRing R]
    {ψ : R → ℂˣ} (hψ : ∀ x y : R, ψ (x + y) = ψ x * ψ y)
    (W : Matrix.GeneralLinearGroup (Fin n) R → ℂ) :
    IsRightWhittaker ψ W ↔
      ∀ (g : Matrix.GeneralLinearGroup (Fin n) R) (u : upperUnipSubgrp n R),
        W (g * etaUnip u) = (psiWhittaker ψ u : ℂˣ).val * W g := by
  refine ⟨fun hWh g u ↦ ?_, fun hPos g u ↦ ?_⟩
  · have h := hWh g u⁻¹
    rwa [etaUnip_inv, inv_inv, psiWhittaker_inv hψ, inv_inv] at h
  · have h := hPos g u⁻¹
    rwa [etaUnip_inv, psiWhittaker_inv hψ] at h
/-- Elementary simple-root unipotent transvection $I_n + x E_{0, 1} \in U_n(R)$ for $n \ge 2$. -/
noncomputable def elemRoot01 {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (x : R) :
    upperUnipSubgrp n R :=
  let i0 : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  let i1 : Fin n := ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hn⟩
  have hUpper : IsUpperUnip
      (Matrix.of fun i j : Fin n ↦
        if i = j then (1 : R) else if i = i0 ∧ j = i1 then x else 0) := by
    refine ⟨fun i ↦ by simp only [Matrix.of_apply, ite_true], fun i j hji ↦ ?_⟩
    have hij : i ≠ j := ne_of_gt hji
    have hnot01 : ¬ (i = i0 ∧ j = i1) := fun ⟨hi0, _⟩ ↦ by
      have hjlt : j.1 < i.1 := hji
      have hi0v : i.1 = 0 := congrArg Fin.val hi0
      omega
    simp only [Matrix.of_apply, hij, hnot01, ite_false]
  ⟨Matrix.GeneralLinearGroup.mk''
    (Matrix.of fun i j : Fin n ↦
      if i = j then (1 : R) else if i = i0 ∧ j = i1 then x else 0)
    ((det_of_isUpperUnip hUpper).symm ▸ isUnit_one), hUpper⟩
/-- Evaluating `psiWhittaker` on $I_n + x E_{0,1}$ ($n \ge 2$) recovers $\psi_v(x)$. -/
theorem psiWhittaker_root01 {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    {ψ : R → ℂˣ} (hψ : ∀ x y : R, ψ (x + y) = ψ x * ψ y) (x : R) :
    psiWhittaker ψ (elemRoot01 hn x) = ψ x := by
  unfold psiWhittaker
  let i0 : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  let i1 : Fin n := ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hn⟩
  let idx0 : {i : Fin n // i.1 + 1 < n} := ⟨i0, lt_of_lt_of_le (by decide : 0 + 1 < 2) hn⟩
  rw [Finset.prod_eq_single idx0]
  · have hne01 : i0 ≠ i1 := fun hEq ↦ Nat.zero_ne_one (congrArg Fin.val hEq)
    change ψ ((Matrix.of fun i j : Fin n ↦
      if i = j then (1 : R) else if i = i0 ∧ j = i1 then x else 0) i0 i1) = ψ x
    simp only [Matrix.of_apply, hne01, ite_false, and_self, ite_true]
  · intro b _ hb
    have hb0 : b.1 ≠ i0 := fun hEq ↦ hb (Subtype.ext hEq)
    have hne : b.1 ≠ ⟨b.1.1 + 1, b.2⟩ := fun hEq ↦ by
      have hv := congrArg Fin.val hEq
      simp only at hv
      omega
    change ψ ((Matrix.of fun i j : Fin n ↦
      if i = j then (1 : R) else if i = i0 ∧ j = i1 then x else 0) b.1 ⟨b.1.1 + 1, b.2⟩) = 1
    simp only [Matrix.of_apply, hne, hb0, false_and, ite_false]
    exact addChar_zero_eq_one hψ
  · exact fun hmem ↦ absurd (Finset.mem_univ idx0) hmem
/-- Vanishing of right-Whittaker functions on determinant characters for $n \ge 2$. -/
theorem whittaker_det_zero {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    {ψ : R → ℂˣ} (hψ : ∀ x y : R, ψ (x + y) = ψ x * ψ y) (hnt : ∃ x₀ : R, ψ x₀ ≠ 1)
    (χ : Rˣ →* ℂˣ) {W : Matrix.GeneralLinearGroup (Fin n) R → ℂ}
    (hDet : ∀ g h : Matrix.GeneralLinearGroup (Fin n) R,
      W (g * h) = (χ (Matrix.GeneralLinearGroup.det h) : ℂˣ).val * W g)
    (hWh : IsRightWhittaker ψ W) :
    ∀ g : Matrix.GeneralLinearGroup (Fin n) R, W g = 0 := by
  rcases hnt with ⟨x₀, hx₀⟩
  intro g
  let u := elemRoot01 hn x₀
  have h1 := hDet g (etaUnip u)⁻¹
  rw [map_inv, det_etaUnip, inv_one, map_one, Units.val_one, one_mul] at h1
  have h2 := hWh g u
  rw [psiWhittaker_root01 hn hψ x₀, h1] at h2
  have hdiff : (((ψ x₀)⁻¹ : ℂˣ).val - 1) * W g = 0 := by
    rw [sub_mul, one_mul, ← h2, sub_self]
  rcases mul_eq_zero.mp hdiff with hpsi | hWg
  · exact absurd (inv_eq_one.mp (Units.ext (sub_eq_zero.mp hpsi))) hx₀
  · exact hWg
/-- Ground nontrivial additive character $x \mapsto (-1)^x$ on $\mathbb{Z}/2\mathbb{Z}$. -/
def mod2SignChar (x : ZMod 2) : ℂˣ := (-1 : ℂˣ) ^ x.val
/-- Ground verification for `mod2SignChar` on $\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$. -/
theorem mod2SignChar_ground :
    (∀ x y : ZMod 2, mod2SignChar (x + y) = mod2SignChar x * mod2SignChar y) ∧
      mod2SignChar 1 ≠ 1 ∧
      psiWhittaker mod2SignChar (elemRoot01 (by decide : 2 ≤ 2) (1 : ZMod 2)) = -1 := by
  have hm0 : mod2SignChar 0 = 1 := by
    unfold mod2SignChar
    rw [show ZMod.val (0 : ZMod 2) = 0 from rfl, pow_zero]
  have hm1 : mod2SignChar 1 = -1 := by
    unfold mod2SignChar
    rw [show ZMod.val (1 : ZMod 2) = 1 from rfl, pow_one]
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hAdd : ∀ x y : ZMod 2, mod2SignChar (x + y) = mod2SignChar x * mod2SignChar y := by
    intro x y
    rcases h2 x with rfl | rfl
    · rcases h2 y with rfl | rfl
      · rw [zero_add, hm0, mul_one]
      · rw [zero_add, hm0, hm1, one_mul]
    · rcases h2 y with rfl | rfl
      · rw [add_zero, hm1, hm0, mul_one]
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, hm0, hm1]
        ext
        norm_num
  refine ⟨hAdd, fun h1 ↦ ?_, ?_⟩
  · rw [hm1] at h1
    have hv := congrArg Units.val h1
    norm_num at hv
  · rw [psiWhittaker_root01 (by decide : 2 ≤ 2) hAdd (1 : ZMod 2), hm1]

/-! ### Section 2: Greedy Maximal Extraction and Unique Generic Multisegment -/

private theorem mem_msSum {α : Type*} {x : α} {M : Multiset (Multiset α)} :
    x ∈ M.sum ↔ ∃ s ∈ M, x ∈ s := by
  induction M using Multiset.induction_on with
  | empty => simp only [Multiset.sum_zero, Multiset.notMem_zero, false_and, exists_false]
  | cons a tl ih => simp only [Multiset.sum_cons, Multiset.mem_add, Multiset.mem_cons,
      ih, exists_eq_or_imp]
/-- Validity predicate requiring positive supercuspidal degree $d \ge 1$ across $S$. -/
def ValidSupport (S : Multiset (ℕ × ℕ × ℤ)) : Prop := ∀ p ∈ S, 1 ≤ p.2.1
/-- Every multisegment has valid cuspidal support `ValidSupport (msSupportMS m)`. -/
theorem valid_msSupportMS (m : Multiset SteinbergSeg) : ValidSupport (msSupportMS m) := by
  intro p hp
  rw [msSupportMS_def] at hp
  rcases mem_msSum.mp hp with ⟨M, hM, hpM⟩
  rcases Multiset.mem_map.mp hM with ⟨s, _, rfl⟩
  rw [((mem_segSupport_iff s p).mp hpM).2.1]
  exact s.hDeg
/-- Contiguous upward run length starting at $(l, d, a)$ inside $S$. -/
def maxRunLen (S : Multiset (ℕ × ℕ × ℤ)) (l d : ℕ) (a : ℤ) : ℕ :=
  if (l, d, a) ∈ S then 1 + maxRunLen (S.erase (l, d, a)) l d (a + 1) else 0
termination_by S.card
decreasing_by exact Multiset.card_erase_lt_of_mem ‹_›
/-- Contiguity and right-maximality specification of `maxRunLen`. -/
theorem maxRunLen_spec (S : Multiset (ℕ × ℕ × ℤ)) (l d : ℕ) (a : ℤ) :
    (∀ j < maxRunLen S l d a, (l, d, a + (j : ℤ)) ∈ S) ∧
      (l, d, a + (maxRunLen S l d a : ℤ)) ∉ S := by
  refine ⟨?_, ?_⟩
  · induction S using WellFounded.induction (InvImage.wf Multiset.card wellFounded_lt)
      generalizing a with
    | h S ih =>
      intro j hj
      rw [maxRunLen] at hj
      split_ifs at hj with hmem
      · by_cases hj0 : j = 0
        · subst hj0
          simpa only [CharP.cast_eq_zero, add_zero] using hmem
        · have hrec := ih (S.erase (l, d, a)) (Multiset.card_erase_lt_of_mem hmem) (a + 1)
            (j - 1) (by omega)
          rw [show a + 1 + ((j - 1 : ℕ) : ℤ) = a + (j : ℤ) by omega] at hrec
          exact Multiset.mem_of_mem_erase hrec
      · exact absurd hj (Nat.not_lt_zero j)
  · induction S using WellFounded.induction (InvImage.wf Multiset.card wellFounded_lt)
      generalizing a with
    | h S ih =>
      rw [maxRunLen]
      split_ifs with hmem
      · have hrec := ih (S.erase (l, d, a)) (Multiset.card_erase_lt_of_mem hmem) (a + 1)
        have heq : a + 1 + (maxRunLen (S.erase (l, d, a)) l d (a + 1) : ℤ) =
            a + ((1 + maxRunLen (S.erase (l, d, a)) l d (a + 1) : ℕ) : ℤ) := by
          push_cast
          ring
        rw [← heq]
        intro hin
        have hne : (l, d, a + 1 + (maxRunLen (S.erase (l, d, a)) l d (a + 1) : ℤ)) ≠ (l, d, a) := by
          intro hc
          simp only [Prod.mk.injEq] at hc
          omega
        exact hrec ((Multiset.mem_erase_of_ne hne).mpr hin)
      · simpa only [CharP.cast_eq_zero, add_zero] using hmem
/-- Greedy maximal Steinberg segment anchored at the lexicographically minimal element of $S$. -/
noncomputable def pickMinSeg (S : Multiset (ℕ × ℕ × ℤ))
    (hne : (S.filter fun p ↦ decide (1 ≤ p.2.1)) ≠ 0) : SteinbergSeg :=
  let S' := S.filter fun p ↦ decide (1 ≤ p.2.1)
  have hneL : (S'.toFinset.image Prod.fst).Nonempty := by
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨p, hp⟩
    exact ⟨p.1, Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr hp)⟩
  let l₀ := (S'.toFinset.image Prod.fst).min' hneL
  have hneD : ((S'.toFinset.filter fun p ↦ p.1 = l₀).image fun p ↦ p.2.1).Nonempty := by
    rcases Finset.mem_image.mp ((S'.toFinset.image Prod.fst).min'_mem hneL) with ⟨p, hp, hpl⟩
    exact ⟨p.2.1, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpl⟩)⟩
  let d₀ := ((S'.toFinset.filter fun p ↦ p.1 = l₀).image fun p ↦ p.2.1).min' hneD
  have hneA : ((S'.toFinset.filter fun p ↦ p.1 = l₀ ∧ p.2.1 = d₀).image fun p ↦ p.2.2).Nonempty :=
    by
      rcases Finset.mem_image.mp
        (((S'.toFinset.filter fun p ↦ p.1 = l₀).image fun p ↦ p.2.1).min'_mem hneD) with
        ⟨p, hp, hpd⟩
      rw [Finset.mem_filter] at hp
      exact ⟨p.2.2, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp.1, hp.2, hpd⟩)⟩
  let a₀ := ((S'.toFinset.filter fun p ↦ p.1 = l₀ ∧ p.2.1 = d₀).image fun p ↦ p.2.2).min' hneA
  have hmemS' : (l₀, d₀, a₀) ∈ S' := by
    rcases Finset.mem_image.mp
      (((S'.toFinset.filter fun p ↦ p.1 = l₀ ∧ p.2.1 = d₀).image fun p ↦ p.2.2).min'_mem hneA) with
      ⟨⟨l, d, a⟩, hp, hpa⟩
    rw [Finset.mem_filter] at hp
    simp only at hpa
    rcases hp with ⟨hm, hl, hd⟩
    simp only at hl hd
    subst hl hd hpa
    exact Multiset.mem_toFinset.mp hm
  { cuspLine := l₀
    cuspDeg := d₀
    hDeg := of_decide_eq_true (Multiset.mem_filter.mp hmemS').2
    baseExp := a₀
    segLen := maxRunLen S l₀ d₀ a₀
    hLen := by
      rw [maxRunLen, ite_eq_left_iff.mpr fun hc ↦ absurd (Multiset.mem_of_mem_filter hmemS') hc]
      exact Nat.le_add_right 1 _ }
private theorem nodup_le_of_sub {m t : Multiset (ℕ × ℕ × ℤ)}
    (hm : m.Nodup) (hsub : m ⊆ t) : m ≤ t := by
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ m
  · rw [Multiset.count_eq_one_of_mem hm hx]
    exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (hsub hx))
  · simp only [Multiset.count_eq_zero.mpr hx, Nat.zero_le]
/-- Support inclusion, right-maximality, and base minimality of `pickMinSeg`. -/
theorem pickMinSeg_props (S : Multiset (ℕ × ℕ × ℤ))
    (hne : (S.filter fun p ↦ decide (1 ≤ p.2.1)) ≠ 0) :
    segSupport (pickMinSeg S hne) ≤ S ∧
      ((pickMinSeg S hne).cuspLine, (pickMinSeg S hne).cuspDeg,
        (pickMinSeg S hne).baseExp + ((pickMinSeg S hne).segLen : ℤ)) ∉ S ∧
      ∀ x : ℤ, ((pickMinSeg S hne).cuspLine, (pickMinSeg S hne).cuspDeg, x) ∈ S →
        (pickMinSeg S hne).baseExp ≤ x := by
  let Δ := pickMinSeg S hne
  have hle : segSupport Δ ≤ S := nodup_le_of_sub (nodup_segSupport Δ) fun p hp ↦ by
    rw [segSupport_def] at hp
    rcases Multiset.mem_map.mp hp with ⟨j, hj, rfl⟩
    exact (maxRunLen_spec S Δ.cuspLine Δ.cuspDeg Δ.baseExp).1 j (Multiset.mem_range.mp hj)
  refine ⟨hle, (maxRunLen_spec S Δ.cuspLine Δ.cuspDeg Δ.baseExp).2, fun x hx ↦ ?_⟩
  dsimp only [Δ, pickMinSeg] at hx ⊢
  set S' := S.filter fun p ↦ decide (1 ≤ p.2.1)
  have hxS' : (Δ.cuspLine, Δ.cuspDeg, x) ∈ S' :=
    Multiset.mem_filter.mpr ⟨hx, decide_eq_true Δ.hDeg⟩
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨(Δ.cuspLine, Δ.cuspDeg, x),
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hxS', rfl, rfl⟩, rfl⟩
/-- Greedy minimal segment extracted from the singleton support `{(1, 2, -2)}`. -/
theorem pickMinSeg_singleton :
    pickMinSeg {(1, 2, (-2 : ℤ))} (by decide) = mkUnitSeg 1 2 (by decide) (-2) := by
  set Δ := pickMinSeg {(1, 2, (-2 : ℤ))} (by decide)
  have hle := (pickMinSeg_props {(1, 2, (-2 : ℤ))} (by decide)).1
  have hcard : Δ.segLen ≤ 1 := by
    simpa only [card_segSupport, Multiset.card_singleton] using Multiset.card_le_card hle
  have hmem : (Δ.cuspLine, Δ.cuspDeg, Δ.baseExp) ∈ ({(1, 2, (-2 : ℤ))} : Multiset _) :=
    Multiset.subset_of_le hle ((mem_segSupport_iff Δ _).mpr
      ⟨rfl, rfl, le_rfl, (topExp_nat_sub Δ).2⟩)
  rcases Prod.ext_iff.mp (Multiset.mem_singleton.mp hmem) with ⟨hl, hp⟩
  rcases Prod.ext_iff.mp hp with ⟨hd, ha⟩
  exact steinbergSeg_ext hl hd ha (le_antisymm hcard Δ.hLen)
/-- Canonical pairwise-unlinked generic multisegment $\mathfrak{m}_{\mathrm{gen}}(S)$ on $S$. -/
noncomputable def genMultiseg (S : Multiset (ℕ × ℕ × ℤ)) : Multiset SteinbergSeg :=
  if hne : (S.filter fun p ↦ decide (1 ≤ p.2.1)) ≠ 0 then
    {pickMinSeg S hne} + genMultiseg (S - segSupport (pickMinSeg S hne))
  else 0
termination_by S.card
decreasing_by
  have hle := (pickMinSeg_props S hne).1
  rw [Multiset.card_sub hle, card_segSupport]
  exact Nat.sub_lt (lt_of_lt_of_le (pickMinSeg S hne).hLen
    (card_segSupport (pickMinSeg S hne) ▸ Multiset.card_le_card hle))
    (pickMinSeg S hne).hLen
/-- Multisegment-level pairwise unlinkedness predicate: no two elements of `m` are linked. -/
def IsMultisegUnlinked (m : Multiset SteinbergSeg) : Prop :=
  ∀ s₁ ∈ m, ∀ s₂ ∈ m, ¬ SegLinked s₁ s₂
/-- Decidability of `IsMultisegUnlinked`. -/
scoped instance instDecUnlinkedMS : DecidablePred IsMultisegUnlinked := fun _ ↦
  Multiset.decidableForallMultiset
/-- Equivalence between `IsMultisegUnlinked` on `Multiset.ofList ms` and `List.Pairwise`. -/
theorem unlinked_ofList_iff (ms : List SteinbergSeg) :
    IsMultisegUnlinked (Multiset.ofList ms) ↔ ms.Pairwise fun a b ↦ ¬ SegLinked a b := by
  unfold IsMultisegUnlinked
  induction ms with
  | nil => simp only [Multiset.coe_nil, Multiset.notMem_zero, IsEmpty.forall_iff, implies_true,
      List.Pairwise.nil]
  | cons a tl ih =>
    rw [List.pairwise_cons]
    change (∀ s₁ ∈ a ::ₘ Multiset.ofList tl, ∀ s₂ ∈ a ::ₘ Multiset.ofList tl, ¬ SegLinked s₁ s₂) ↔ _
    simp only [Multiset.mem_cons, Multiset.mem_coe]
    refine ⟨fun h ↦ ⟨fun b hb ↦ h a (Or.inl rfl) b (Or.inr hb),
        ih.mp fun s₁ hs₁ s₂ hs₂ ↦ h s₁ (Or.inr hs₁) s₂ (Or.inr hs₂)⟩,
      fun ⟨ha, htl⟩ s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    rcases hs₁ with rfl | hs₁
    · exact hs₂.elim (fun hEq ↦ hEq ▸ segLinked_irrefl s₁) (ha s₂)
    · exact hs₂.elim (fun hEq hL ↦ ha s₁ hs₁ (segLinked_symm (hEq ▸ hL))) ((ih.mpr htl) s₁ hs₁ s₂)
/-- Normalization `genMultiseg 0 = 0` on the empty cuspidal support. -/
@[scoped simp]
theorem genMultiseg_zero : genMultiseg 0 = 0 := by
  rw [genMultiseg]
  simp only [Multiset.filter_zero]
  exact dite_eq_right_of_eq_false (eq_false (not_not.mpr rfl))
/-- For every valid cuspidal support $S$, `genMultiseg S` has exact cuspidal support $S$. -/
theorem supp_genMultiseg {S : Multiset (ℕ × ℕ × ℤ)} (hS : ValidSupport S) :
    msSupportMS (genMultiseg S) = S := by
  induction S using WellFounded.induction (InvImage.wf Multiset.card wellFounded_lt) with
  | h S ih =>
    rw [genMultiseg]
    split_ifs with hne
    · set Δ := pickMinSeg S hne
      have hle := (pickMinSeg_props S hne).1
      have hcard : (S - segSupport Δ).card < S.card := by
        rw [Multiset.card_sub hle, card_segSupport]
        exact Nat.sub_lt (lt_of_lt_of_le Δ.hLen (card_segSupport Δ ▸ Multiset.card_le_card hle))
          Δ.hLen
      rw [msSupportMS_def, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton]
      have hrec := ih (S - segSupport Δ) hcard
        (fun p hp ↦ hS p (Multiset.mem_of_le (Multiset.sub_le_self S _) hp))
      rw [msSupportMS_def] at hrec
      rw [hrec, add_comm, Multiset.sub_add_cancel hle]
    · push Not at hne
      have hS0 : S = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun p hp ↦ by
        have hm : p ∈ S.filter fun q ↦ decide (1 ≤ q.2.1) :=
          Multiset.mem_filter.mpr ⟨hp, decide_eq_true (hS p hp)⟩
        rw [hne] at hm
        exact Multiset.notMem_zero p hm
      rw [hS0, msSupportMS_def, Multiset.map_zero, Multiset.sum_zero]
private theorem supp_genMultiseg_le (S : Multiset (ℕ × ℕ × ℤ)) :
    msSupportMS (genMultiseg S) ≤ S := by
  induction S using WellFounded.induction (InvImage.wf Multiset.card wellFounded_lt) with
  | h S ih =>
    rw [genMultiseg]
    split_ifs with hne
    · set Δ := pickMinSeg S hne
      have hle := (pickMinSeg_props S hne).1
      have hcard : (S - segSupport Δ).card < S.card := by
        rw [Multiset.card_sub hle, card_segSupport]
        exact Nat.sub_lt (lt_of_lt_of_le Δ.hLen (card_segSupport Δ ▸ Multiset.card_le_card hle))
          Δ.hLen
      rw [msSupportMS_def, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton]
      have hrec := ih (S - segSupport Δ) hcard
      rw [msSupportMS_def] at hrec
      calc
        segSupport Δ + (Multiset.map segSupport (genMultiseg (S - segSupport Δ))).sum
          ≤ segSupport Δ + (S - segSupport Δ) := add_le_add le_rfl hrec
        _ = S := by rw [add_comm, Multiset.sub_add_cancel hle]
    · exact Multiset.zero_le S
/-- For every cuspidal support $S$, `genMultiseg S` is pairwise unlinked. -/
theorem unlinked_genMultiseg (S : Multiset (ℕ × ℕ × ℤ)) :
    IsMultisegUnlinked (genMultiseg S) := by
  induction S using WellFounded.induction (InvImage.wf Multiset.card wellFounded_lt) with
  | h S ih =>
    rw [genMultiseg]
    split_ifs with hne
    · set Δ := pickMinSeg S hne
      rcases pickMinSeg_props S hne with ⟨hle, hend, hmin⟩
      have hcard : (S - segSupport Δ).card < S.card := by
        rw [Multiset.card_sub hle, card_segSupport]
        exact Nat.sub_lt (lt_of_lt_of_le Δ.hLen (card_segSupport Δ ▸ Multiset.card_le_card hle))
          Δ.hLen
      have ih_sub := ih (S - segSupport Δ) hcard
      have hnoLink : ∀ s ∈ genMultiseg (S - segSupport Δ), ¬ SegLinked Δ s := fun s hs hLink ↦ by
        have hs_le : segSupport s ≤ S :=
          le_trans (nodup_le_of_sub (nodup_segSupport s) fun p hp ↦
            mem_msSum.mpr ⟨segSupport s, Multiset.mem_map_of_mem segSupport hs, hp⟩)
            (le_trans (supp_genMultiseg_le (S - segSupport Δ)) (Multiset.sub_le_self S _))
        rcases hLink with hp | hp
        · change (Δ.cuspLine, Δ.cuspDeg, Δ.baseExp + (Δ.segLen : ℤ)) ∉ S at hend
          refine hend (Multiset.subset_of_le hs_le ((mem_segSupport_iff s _).mpr
            ⟨hp.1.1, hp.1.2, ?_, ?_⟩))
          · dsimp only
            have h1 := hp.2.2.1
            rw [topExp_def] at h1
            linarith
          · dsimp only
            have h2 := hp.2.2.2
            simp only [topExp_def] at h2 ⊢
            omega
        · exact not_le_of_gt hp.2.1 (hmin s.baseExp (Multiset.subset_of_le hs_le
            ((mem_segSupport_iff s _).mpr
              ⟨hp.1.1.symm, hp.1.2.symm, le_rfl, (topExp_nat_sub s).2⟩)))
      intro s₁ hs₁ s₂ hs₂
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hs₁ hs₂
      rcases hs₁ with rfl | hs₁
      · exact hs₂.elim (fun hEq ↦ by
          rw [hEq]
          exact segLinked_irrefl Δ) (hnoLink s₂)
      · exact hs₂.elim (fun hEq hL ↦ by
          rw [hEq] at hL
          exact hnoLink s₁ hs₁ (segLinked_symm hL)) (ih_sub s₁ hs₁ s₂)
    · exact fun s₁ hs₁ ↦ absurd hs₁ (Multiset.notMem_zero s₁)
/-- Every pairwise-unlinked multisegment `m` equals `genMultiseg (msSupportMS m)`. -/
theorem genMultiseg_unique {m : Multiset SteinbergSeg} (hUnl : IsMultisegUnlinked m) :
    m = genMultiseg (msSupportMS m) := by
  induction m using WellFounded.induction
    (InvImage.wf (fun x : Multiset SteinbergSeg ↦ (msSupportMS x).card) wellFounded_lt) with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact genMultiseg_zero.symm
    · set S := msSupportMS m
      have hne : (S.filter fun p ↦ decide (1 ≤ p.2.1)) ≠ 0 := by
        rcases Multiset.exists_mem_of_ne_zero hm0 with ⟨s, hs⟩
        intro hEmpty
        have hp_in_S : (s.cuspLine, s.cuspDeg, s.baseExp) ∈ S :=
          mem_msSum.mpr ⟨segSupport s, Multiset.mem_map_of_mem segSupport hs,
            (mem_segSupport_iff s _).mpr ⟨rfl, rfl, le_rfl, (topExp_nat_sub s).2⟩⟩
        have hp_f : (s.cuspLine, s.cuspDeg, s.baseExp) ∈ S.filter fun p ↦ decide (1 ≤ p.2.1) :=
          Multiset.mem_filter.mpr ⟨hp_in_S, decide_eq_true s.hDeg⟩
        rw [hEmpty] at hp_f
        exact Multiset.notMem_zero _ hp_f
      set Δ := pickMinSeg S hne
      rcases pickMinSeg_props S hne with ⟨hle, hend, hmin⟩
      have hΔ_base : (Δ.cuspLine, Δ.cuspDeg, Δ.baseExp) ∈ S :=
        Multiset.subset_of_le hle
          ((mem_segSupport_iff Δ _).mpr ⟨rfl, rfl, le_rfl, (topExp_nat_sub Δ).2⟩)
      have hex_start : ∃ s ∈ m, s.cuspLine = Δ.cuspLine ∧ s.cuspDeg = Δ.cuspDeg ∧
          s.baseExp = Δ.baseExp := by
        rcases mem_msSum.mp hΔ_base with ⟨M, hM, hpM⟩
        rcases Multiset.mem_map.mp hM with ⟨s, hs, rfl⟩
        rw [mem_segSupport_iff] at hpM
        have hs_b : (Δ.cuspLine, Δ.cuspDeg, s.baseExp) ∈ S :=
          mem_msSum.mpr ⟨segSupport s, Multiset.mem_map_of_mem segSupport hs,
            (mem_segSupport_iff s _).mpr ⟨hpM.1, hpM.2.1, le_rfl, (topExp_nat_sub s).2⟩⟩
        exact ⟨s, hs, hpM.1.symm, hpM.2.1.symm, le_antisymm hpM.2.2.1 (hmin s.baseExp hs_b)⟩
      let cand := m.toFinset.filter fun s ↦
        s.cuspLine = Δ.cuspLine ∧ s.cuspDeg = Δ.cuspDeg ∧ s.baseExp = Δ.baseExp
      have hcand_ne : cand.Nonempty := by
        rcases hex_start with ⟨s, hs, h1, h2, h3⟩
        exact ⟨s, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hs, h1, h2, h3⟩⟩
      rcases Finset.mem_image.mp ((cand.image SteinbergSeg.segLen).max'_mem (hcand_ne.image _)) with
        ⟨sMax, hsMax_cand, hsMax_len⟩
      rcases Finset.mem_filter.mp hsMax_cand with ⟨hsMax_tf, hsL, hsD, hsB⟩
      have hsMax_mem : sMax ∈ m := Multiset.mem_toFinset.mp hsMax_tf
      have hsMax_eq_Δ : sMax = Δ := by
        have hk_le : sMax.segLen ≤ Δ.segLen := by
          by_contra hgt
          push Not at hgt
          change (Δ.cuspLine, Δ.cuspDeg, Δ.baseExp + (Δ.segLen : ℤ)) ∉ S at hend
          refine hend (mem_msSum.mpr ⟨segSupport sMax,
            Multiset.mem_map_of_mem segSupport hsMax_mem, (mem_segSupport_iff sMax _).mpr ?_⟩)
          refine ⟨hsL.symm, hsD.symm, ?_, ?_⟩
          · dsimp only
            rw [hsB]
            omega
          · dsimp only
            rw [topExp_def, hsB]
            omega
        have hk_ge : Δ.segLen ≤ sMax.segLen := by
          by_contra hlt
          push Not at hlt
          have hp_S : (Δ.cuspLine, Δ.cuspDeg, Δ.baseExp + (sMax.segLen : ℤ)) ∈ S :=
            Multiset.subset_of_le hle ((mem_segSupport_iff Δ _).mpr
              ⟨rfl, rfl, by
                dsimp only
                omega, by
                dsimp only
                rw [topExp_def]
                omega⟩)
          rcases mem_msSum.mp hp_S with ⟨M, hM, hpM⟩
          rcases Multiset.mem_map.mp hM with ⟨s₂, hs₂, rfl⟩
          rw [mem_segSupport_iff] at hpM
          have hs₂_ge : Δ.baseExp ≤ s₂.baseExp := hmin s₂.baseExp (mem_msSum.mpr
            ⟨segSupport s₂, Multiset.mem_map_of_mem segSupport hs₂,
              (mem_segSupport_iff s₂ _).mpr ⟨hpM.1, hpM.2.1, le_rfl, (topExp_nat_sub s₂).2⟩⟩)
          rcases lt_or_eq_of_le hs₂_ge with hstrict | hEqBase
          · refine hUnl sMax hsMax_mem s₂ hs₂ (Or.inl ⟨⟨hsL.trans hpM.1, hsD.trans hpM.2.1⟩,
              hsB ▸ hstrict, ?_, ?_⟩)
            · rw [topExp_def, hsB]
              linarith [hpM.2.2.1]
            · simp only [topExp_def] at hpM ⊢
              rw [hsB]
              linarith [hpM.2.2.2]
          · have hs₂_le : s₂.segLen ≤ sMax.segLen := hsMax_len ▸ Finset.le_max' _ _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
                ⟨Multiset.mem_toFinset.mpr hs₂, hpM.1.symm, hpM.2.1.symm, hEqBase.symm⟩))
            have hhi := hpM.2.2.2
            dsimp only at hhi
            rw [topExp_def, ← hEqBase] at hhi
            omega
        exact steinbergSeg_ext hsL hsD hsB (le_antisymm hk_le hk_ge)
      have hΔ_mem : Δ ∈ m := hsMax_eq_Δ ▸ hsMax_mem
      have hsupp_er : msSupportMS (m.erase Δ) = S - segSupport Δ := by
        have hsum : segSupport Δ + msSupportMS (m.erase Δ) = S := by
          calc
            segSupport Δ + msSupportMS (m.erase Δ) = msSupportMS ({Δ} + m.erase Δ) := by
              rw [msSupportMS_def, msSupportMS_def, Multiset.map_add, Multiset.sum_add,
                Multiset.map_singleton, Multiset.sum_singleton]
            _ = S := by rw [Multiset.singleton_add, Multiset.cons_erase hΔ_mem]
        rw [← hsum, add_comm, Multiset.add_sub_cancel_right]
      have hcard : (msSupportMS (m.erase Δ)).card < S.card := by
        rw [hsupp_er, Multiset.card_sub hle, card_segSupport]
        exact Nat.sub_lt (lt_of_lt_of_le Δ.hLen (card_segSupport Δ ▸ Multiset.card_le_card hle))
          Δ.hLen
      have hrec := ih (m.erase Δ) hcard fun a ha b hb ↦
        hUnl a (Multiset.mem_of_mem_erase ha) b (Multiset.mem_of_mem_erase hb)
      rw [hsupp_er] at hrec
      rw [genMultiseg, dite_eq_left_of_eq_true (eq_true hne)]
      change m = {Δ} + genMultiseg (S - segSupport Δ)
      rw [← hrec, Multiset.singleton_add, Multiset.cons_erase hΔ_mem]
private theorem elemLink_pres_supp {m n : Multiset SteinbergSeg}
    (h : Relation.ReflTransGen ElemLinkStep m n) : msSupportMS n = msSupportMS m := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (elemLinkStep_invar hstep).1.trans ih
/-- Reachability of the unique generic multisegment inside `elemLinkSet m`. -/
theorem genMultiseg_mem_link (m : Multiset SteinbergSeg) :
    genMultiseg (msSupportMS m) ∈ elemLinkSet m := by
  induction m using WellFounded.induction
    (InvImage.wf (fun x : Multiset SteinbergSeg ↦ (msSupportMS x).card ^ 2 - quadPotMS x)
      wellFounded_lt) with
  | h m ih =>
    by_cases hEmp : oneStepSet m = ∅
    · rcases Quot.exists_rep m with ⟨ms, hms⟩
      have hm : Multiset.ofList ms = m := hms
      rw [← hm] at hEmp ⊢
      rw [← genMultiseg_unique ((unlinked_ofList_iff ms).mpr ((oneStepSet_empty_iff ms).mp hEmp))]
      exact self_mem_elemLinkSet _
    · rcases Finset.nonempty_iff_ne_empty.mpr hEmp with ⟨n, hn⟩
      have hstep := (mem_oneStepSet_iff m n).mp hn
      rcases elemLinkStep_invar hstep with ⟨hsupp, hpot, hbd⟩
      have hlt : (msSupportMS n).card ^ 2 - quadPotMS n <
          (msSupportMS m).card ^ 2 - quadPotMS m := by
        rw [hsupp] at hbd ⊢
        omega
      have hmem_n := ih n hlt
      rw [hsupp] at hmem_n
      exact (mem_elemLinkSet_iff m _).mpr
        (Relation.ReflTransGen.head hstep ((mem_elemLinkSet_iff n _).mp hmem_n))

/-! ### Section 3: Bernstein-Zelevinsky Highest Derivative, Rodier Heredity, and Genericity -/

/-- Truncated Steinberg tail segment obtained by stripping $j$ bottom supercuspidal factors. -/
def derivTailSeg (s : SteinbergSeg) (j : ℕ) : Multiset SteinbergSeg :=
  if hj : j < s.segLen then
    { { cuspLine := s.cuspLine, cuspDeg := s.cuspDeg, hDeg := s.hDeg
        baseExp := s.baseExp + (j : ℤ), segLen := s.segLen - j, hLen := by omega } }
  else 0
/-- Top stripping normalization `derivTailSeg s s.segLen = 0`. -/
@[scoped simp]
theorem derivTailSeg_top (s : SteinbergSeg) : derivTailSeg s s.segLen = 0 := by
  unfold derivTailSeg
  split_ifs with hc
  · exact absurd hc (lt_irrefl _)
  · rfl
/-- Bernstein-Zelevinsky total derivative $\mathcal{D}(\Delta) = \sum_{j=0}^k \Delta_{\ge j}$. -/
noncomputable def segDeriv (s : SteinbergSeg) : Multiset SteinbergSeg →₀ ℕ :=
  ∑ j ∈ Finset.range (s.segLen + 1), Finsupp.single (derivTailSeg s j) 1
/-- Every Steinberg segment has top Bernstein-Zelevinsky derivative multiplicity equal to $1$. -/
@[scoped simp]
theorem segDeriv_top (s : SteinbergSeg) : segDeriv s 0 = 1 := by
  unfold segDeriv
  let ev0 : (Multiset SteinbergSeg →₀ ℕ) →+ ℕ :=
    { toFun := fun f ↦ f 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change ev0 _ = 1
  rw [map_sum, Finset.sum_eq_single s.segLen]
  · dsimp only [ev0]
    rw [derivTailSeg_top]
    exact Finsupp.single_eq_same
  · intro j hj hne
    dsimp only [ev0]
    have hjLt : j < s.segLen := by
      have hm := Finset.mem_range.mp hj
      omega
    have hne0 : derivTailSeg s j ≠ 0 := by
      unfold derivTailSeg
      rw [dite_eq_left_of_eq_true (eq_true hjLt)]
      exact Multiset.singleton_ne_zero _
    exact Finsupp.single_eq_of_ne hne0.symm
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self s.segLen)) hmem
/-- Convolution product on the commutative multisegment derivative module via `liftBilin`. -/
noncomputable def derivMul (x y : Multiset SteinbergSeg →₀ ℕ) : Multiset SteinbergSeg →₀ ℕ :=
  liftBilin (· + ·) x y
/-- Multiplicativity of the top-derivative evaluation `· 0` across `derivMul`. -/
theorem derivMul_zero (x y : Multiset SteinbergSeg →₀ ℕ) :
    derivMul x y 0 = x 0 * y 0 := by
  induction x using Finsupp.induction_linear with
  | zero =>
    simp only [derivMul, map_zero, AddMonoidHom.zero_apply, Finsupp.coe_zero, Pi.zero_apply,
      zero_mul]
  | add f g hf hg =>
    simp only [derivMul, map_add, AddMonoidHom.add_apply, Finsupp.add_apply, add_mul] at hf hg ⊢
    rw [hf, hg]
  | single a c =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [derivMul, map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    | add f g hf hg =>
      simp only [derivMul, map_add, Finsupp.add_apply, mul_add] at hf hg ⊢
      rw [hf, hg]
    | single b d =>
      simp only [derivMul, liftBilin_single]
      by_cases ha : a = 0
      · subst ha
        rw [zero_add, Finsupp.single_eq_same]
        by_cases hb : b = 0
        · subst hb
          simp only [Finsupp.single_eq_same]
        · simp only [Finsupp.single_eq_of_ne (Ne.symm hb), mul_zero]
      · have hab : a + b ≠ 0 := fun h0 ↦ by
          rcases Multiset.exists_mem_of_ne_zero ha with ⟨s, hs⟩
          exact Multiset.notMem_zero s (h0 ▸ Multiset.mem_add.mpr (Or.inl hs))
        rw [Finsupp.single_eq_of_ne (Ne.symm hab), Finsupp.single_eq_of_ne (Ne.symm ha), zero_mul]
/-- Multiplicative Leibniz extension of `segDeriv` to ordered segment lists. -/
noncomputable def stdDeriv : List SteinbergSeg → (Multiset SteinbergSeg →₀ ℕ)
  | [] => Finsupp.single 0 1
  | s :: tl => derivMul (segDeriv s) (stdDeriv tl)
/-- Top Bernstein-Zelevinsky derivative dimension of a standard module. -/
noncomputable def stdWhDim (ms : List SteinbergSeg) : ℕ := stdDeriv ms 0
/-- Rodier's Heredity Theorem: every standard module has Whittaker dimension $1$. -/
theorem rodier_stdWhDim_one (ms : List SteinbergSeg) :
    stdDeriv ms 0 = 1 ∧ stdWhDim ms = 1 := by
  have h1 : stdDeriv ms 0 = 1 := by
    induction ms with
    | nil => exact Finsupp.single_eq_same
    | cons s tl ih => simp only [stdDeriv, derivMul_zero, segDeriv_top, ih, mul_one]
  exact ⟨h1, h1⟩
/-- Strict elementary-linking radical support `radLinkSet m = (elemLinkSet m).erase m`. -/
def radLinkSet (m : Multiset SteinbergSeg) : Finset (Multiset SteinbergSeg) :=
  (elemLinkSet m).erase m
/-- `radLinkSet (Multiset.ofList ms)` is empty if and only if `ms` is pairwise unlinked. -/
theorem radLinkSet_empty_iff (ms : List SteinbergSeg) :
    radLinkSet (Multiset.ofList ms) = ∅ ↔ ms.Pairwise fun a b ↦ ¬ SegLinked a b := by
  unfold radLinkSet
  rw [← elemLinkSet_eq_sng]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Finset.erase_singleton]⟩
  ext n
  rw [Finset.mem_singleton]
  refine ⟨fun hn ↦ ?_, fun hEq ↦ hEq ▸ self_mem_elemLinkSet _⟩
  by_contra hne
  have hm : n ∈ (elemLinkSet (Multiset.ofList ms)).erase (Multiset.ofList ms) :=
    Finset.mem_erase.mpr ⟨hne, hn⟩
  rw [h] at hm
  exact Finset.notMem_empty n hm
/-- Support invariance and strict quadratic potential jump across `radLinkSet`. -/
theorem radLinkSet_pot_jump {m n : Multiset SteinbergSeg} (hn : n ∈ radLinkSet m) :
    msSupportMS n = msSupportMS m ∧ quadPotMS m + 2 ≤ quadPotMS n ∧
      (msSupportMS n).card ^ 2 - quadPotMS n < (msSupportMS m).card ^ 2 - quadPotMS m := by
  rcases Finset.mem_erase.mp hn with ⟨hne, hmem⟩
  have hrt := (mem_elemLinkSet_iff m n).mp hmem
  rcases Relation.ReflTransGen.cases_head hrt with rfl | ⟨k, hstep, hkn⟩
  · exact absurd rfl hne
  · have hsupp : msSupportMS n = msSupportMS m := elemLink_pres_supp hrt
    have hpot_mk := (elemLinkStep_invar hstep).2.1
    have hpot_kn : quadPotMS k ≤ quadPotMS n := by
      clear hn hne hmem hrt hsupp hpot_mk hstep
      induction hkn with
      | refl => exact le_rfl
      | tail _ hs ih =>
        exact le_trans ih (le_trans (Nat.le_add_right _ 2) (elemLinkStep_invar hs).2.1)
    have hbd : quadPotMS n ≤ (msSupportMS n).card ^ 2 := by
      rcases Quot.exists_rep n with ⟨ms, hms⟩
      exact (show Multiset.ofList ms = n from hms) ▸ quadPot_le_card_sq ms
    refine ⟨hsupp, le_trans hpot_mk hpot_kn, ?_⟩
    rw [hsupp] at hbd ⊢
    omega
/-- Grothendieck Möbius recursion for the Whittaker multiplicity of $L(\mathfrak{m})$. -/
noncomputable def irredWhZ (m : Multiset SteinbergSeg) : ℤ :=
  (stdWhDim m.toList : ℤ) - (radLinkSet m).attach.sum fun x ↦ irredWhZ x.1
termination_by (msSupportMS m).card ^ 2 - quadPotMS m
decreasing_by exact (radLinkSet_pot_jump x.2).2.2
/-- Möbius dichotomy for `irredWhZ`: $1$ on pairwise-unlinked multisegments and $0$ otherwise. -/
theorem irredWhZ_dichotomy (m : Multiset SteinbergSeg) :
    (IsMultisegUnlinked m ∧ irredWhZ m = 1) ∨ (¬ IsMultisegUnlinked m ∧ irredWhZ m = 0) := by
  induction m using WellFounded.induction
    (InvImage.wf (fun x : Multiset SteinbergSeg ↦ (msSupportMS x).card ^ 2 - quadPotMS x)
      wellFounded_lt) with
  | h m ih =>
    by_cases hUnl : IsMultisegUnlinked m
    · left
      refine ⟨hUnl, ?_⟩
      rw [irredWhZ, (rodier_stdWhDim_one m.toList).2, Finset.sum_attach (radLinkSet m) irredWhZ]
      have hrad0 : radLinkSet m = ∅ := by
        rcases Quot.exists_rep m with ⟨ms, hms⟩
        have hm : Multiset.ofList ms = m := hms
        rw [← hm] at hUnl ⊢
        exact (radLinkSet_empty_iff ms).mpr ((unlinked_ofList_iff ms).mp hUnl)
      rw [hrad0, Finset.sum_empty]
      norm_num
    · right
      refine ⟨hUnl, ?_⟩
      rw [irredWhZ, (rodier_stdWhDim_one m.toList).2]
      let g := genMultiseg (msSupportMS m)
      have hg_unl : IsMultisegUnlinked g := unlinked_genMultiseg (msSupportMS m)
      have hg_rad : g ∈ radLinkSet m :=
        Finset.mem_erase.mpr ⟨fun hEq ↦ hUnl (hEq ▸ hg_unl), genMultiseg_mem_link m⟩
      have hsum1 : ((radLinkSet m).attach.sum fun x ↦ irredWhZ x.1) = 1 := by
        rw [Finset.sum_eq_single ⟨g, hg_rad⟩]
        · rcases ih g (radLinkSet_pot_jump hg_rad).2.2 with ⟨_, hg1⟩ | ⟨hnu, _⟩
          · exact hg1
          · exact absurd hg_unl hnu
        · rintro ⟨n, hn⟩ _ hne_sub
          have hn_not_unl : ¬ IsMultisegUnlinked n := fun hn_u ↦ hne_sub (Subtype.ext (by
            have heq := genMultiseg_unique hn_u
            rwa [(radLinkSet_pot_jump hn).1] at heq))
          rcases ih n (radLinkSet_pot_jump hn).2.2 with ⟨hu, _⟩ | ⟨_, hz0⟩
          · exact absurd hu hn_not_unl
          · exact hz0
        · exact fun hmem ↦ absurd (Finset.mem_attach _ ⟨g, hg_rad⟩) hmem
      rw [hsum1]
      norm_num
/-- Base evaluation `irredWhZ 0 = 1` on the empty multisegment. -/
@[scoped simp] theorem irredWhZ_zero : irredWhZ 0 = 1 :=
  ((irredWhZ_dichotomy 0).resolve_right fun h ↦ h.1 fun _ hs ↦ nomatch hs).2
/-- Nonnegative Whittaker dimension $\dim_{\mathbb{C}} \mathrm{Wh}_{\psi_v}(L(\mathfrak{m}))$. -/
noncomputable def whDimIrred (m : Multiset SteinbergSeg) : ℕ := (irredWhZ m).toNat
/-- Exact characterization `whDimIrred m = 1 ↔ IsMultisegUnlinked m` and vanishing otherwise. -/
theorem whDimIrred_unlinked (m : Multiset SteinbergSeg) :
    (whDimIrred m = 1 ↔ IsMultisegUnlinked m) ∧ (whDimIrred m = 0 ↔ ¬ IsMultisegUnlinked m) := by
  unfold whDimIrred
  rcases irredWhZ_dichotomy m with ⟨hu, h1⟩ | ⟨hnu, h0⟩
  · rw [h1]
    exact ⟨⟨fun _ ↦ hu, fun _ ↦ rfl⟩, ⟨fun hc ↦ absurd hc (by decide), fun h ↦ absurd hu h⟩⟩
  · rw [h0]
    exact ⟨⟨fun hc ↦ absurd hc (by decide), fun hu ↦ absurd hu hnu⟩, ⟨fun _ ↦ hnu, fun _ ↦ rfl⟩⟩
/-- Whittaker dimension of the maximal proper radical $\mathrm{rad}(I(\mathfrak{m}))$. -/
noncomputable def whDimRad (m : Multiset SteinbergSeg) : ℕ :=
  ∑ n ∈ radLinkSet m, whDimIrred n
/-- Additivity of radical and irreducible Whittaker dimensions on `Multiset.ofList ms`. -/
theorem whDim_rad_add_irred (ms : List SteinbergSeg) :
    whDimRad (Multiset.ofList ms) + whDimIrred (Multiset.ofList ms) = stdWhDim ms := by
  set m := Multiset.ofList ms
  rw [(rodier_stdWhDim_one ms).2]
  unfold whDimRad
  have hnonneg : ∀ n : Multiset SteinbergSeg, (whDimIrred n : ℤ) = irredWhZ n := fun n ↦ by
    unfold whDimIrred
    rcases irredWhZ_dichotomy n with ⟨_, h1⟩ | ⟨_, h0⟩
    · rw [h1]
      rfl
    · rw [h0]
      rfl
  zify
  have hsum_eq : (∑ x ∈ radLinkSet m, (whDimIrred x : ℤ)) = ∑ x ∈ radLinkSet m, irredWhZ x :=
    Finset.sum_congr rfl fun n _ ↦ hnonneg n
  rw [hsum_eq, hnonneg m]
  have hrec := irredWhZ.eq_def m
  rw [(rodier_stdWhDim_one m.toList).2, Finset.sum_attach (radLinkSet m) irredWhZ] at hrec
  norm_num at hrec
  linarith
/-- Basis index type of the standard-module Whittaker space. -/
def StdWhIdx (ms : List SteinbergSeg) : Type :=
  {n : Multiset SteinbergSeg // n ∈ elemLinkSet (Multiset.ofList ms) ∧ IsMultisegUnlinked n}
/-- Finite basis instance on `StdWhIdx ms`. -/
scoped instance instFinStdWhIdx (ms : List SteinbergSeg) : Fintype (StdWhIdx ms) :=
  Fintype.ofFinset (p := {n : Multiset SteinbergSeg |
      n ∈ elemLinkSet (Multiset.ofList ms) ∧ IsMultisegUnlinked n})
    ((elemLinkSet (Multiset.ofList ms)).filter fun n ↦ decide (IsMultisegUnlinked n))
    fun _ ↦ Finset.mem_filter.trans (and_congr_right fun _ ↦ iff_of_eq decide_eq_true_eq)
/-- Basis index type of the radical Whittaker space. -/
def RadWhIdx (ms : List SteinbergSeg) : Type :=
  {n : Multiset SteinbergSeg // n ∈ radLinkSet (Multiset.ofList ms) ∧ IsMultisegUnlinked n}
/-- Finite basis instance on `RadWhIdx ms`. -/
scoped instance instFinRadWhIdx (ms : List SteinbergSeg) : Fintype (RadWhIdx ms) :=
  Fintype.ofFinset (p := {n : Multiset SteinbergSeg |
      n ∈ radLinkSet (Multiset.ofList ms) ∧ IsMultisegUnlinked n})
    ((radLinkSet (Multiset.ofList ms)).filter fun n ↦ decide (IsMultisegUnlinked n))
    fun _ ↦ Finset.mem_filter.trans (and_congr_right fun _ ↦ iff_of_eq decide_eq_true_eq)
/-- Basis index type of the Langlands-quotient Whittaker space. -/
def LangWhIdx (ms : List SteinbergSeg) : Type :=
  {n : Multiset SteinbergSeg // n = Multiset.ofList ms ∧ IsMultisegUnlinked n}
/-- Finite basis instance on `LangWhIdx ms`. -/
scoped instance instFinLangWhIdx (ms : List SteinbergSeg) : Fintype (LangWhIdx ms) :=
  Fintype.ofFinset (p := {n : Multiset SteinbergSeg |
      n = Multiset.ofList ms ∧ IsMultisegUnlinked n})
    (({Multiset.ofList ms} : Finset (Multiset SteinbergSeg)).filter
      fun n ↦ decide (IsMultisegUnlinked n))
    fun _ ↦ Finset.mem_filter.trans ((and_congr_left fun _ ↦ Finset.mem_singleton).trans
      (and_congr_right fun _ ↦ iff_of_eq decide_eq_true_eq))
/-- Canonical $\mathbb{C}$-linear Whittaker radical inclusion. -/
def radWhIncl (ms : List SteinbergSeg) :
    (RadWhIdx ms → ℂ) →ₗ[ℂ] (StdWhIdx ms → ℂ) where
  toFun f idx :=
    if hne : idx.1 ≠ Multiset.ofList ms then
      f ⟨idx.1, Finset.mem_erase.mpr ⟨hne, idx.2.1⟩, idx.2.2⟩
    else 0
  map_add' f g := by
    ext idx
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · simp only [add_zero]
  map_smul' c f := by
    ext idx
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rfl
    · simp only [smul_zero]
/-- Canonical $\mathbb{C}$-linear Whittaker quotient projection. -/
def stdWhProj (ms : List SteinbergSeg) :
    (StdWhIdx ms → ℂ) →ₗ[ℂ] (LangWhIdx ms → ℂ) where
  toFun f idx :=
    f ⟨idx.1, idx.2.1.symm ▸ self_mem_elemLinkSet (Multiset.ofList ms), idx.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Injectivity, surjectivity, and exactness of the short exact Whittaker radical sequence. -/
theorem wh_rad_seq_exact (ms : List SteinbergSeg) :
    Function.Injective (radWhIncl ms) ∧
      Function.Surjective (stdWhProj ms) ∧
      Function.Exact (radWhIncl ms) (stdWhProj ms) := by
  refine ⟨fun f g hfg ↦ ?_, fun y ↦ ?_, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩⟩
  · ext ⟨n, hn_rad, hn_unl⟩
    have hne : n ≠ Multiset.ofList ms := (Finset.mem_erase.mp hn_rad).1
    have hpt := congrFun hfg ⟨n, (Finset.mem_erase.mp hn_rad).2, hn_unl⟩
    change (if h : n ≠ Multiset.ofList ms then
        f ⟨n, Finset.mem_erase.mpr ⟨h, (Finset.mem_erase.mp hn_rad).2⟩, hn_unl⟩ else 0) =
      (if h : n ≠ Multiset.ofList ms then
        g ⟨n, Finset.mem_erase.mpr ⟨h, (Finset.mem_erase.mp hn_rad).2⟩, hn_unl⟩ else 0) at hpt
    rwa [dite_eq_left_of_eq_true (eq_true hne), dite_eq_left_of_eq_true (eq_true hne)] at hpt
  · refine ⟨fun idx ↦ if hEq : idx.1 = Multiset.ofList ms then y ⟨idx.1, hEq, idx.2.2⟩ else 0, ?_⟩
    ext ⟨n, hnEq, hnUnl⟩
    change (if h : n = Multiset.ofList ms then y ⟨n, h, hnUnl⟩ else 0) = y ⟨n, hnEq, hnUnl⟩
    exact dite_eq_left_of_eq_true (eq_true hnEq)
  · refine ⟨fun idx ↦ x ⟨idx.1, (Finset.mem_erase.mp idx.2.1).2, idx.2.2⟩, ?_⟩
    ext ⟨n, hnMem, hnUnl⟩
    change (if h : n ≠ Multiset.ofList ms then
        x ⟨n, hnMem, hnUnl⟩ else 0) = x ⟨n, hnMem, hnUnl⟩
    by_cases hne : n ≠ Multiset.ofList ms
    · exact dite_eq_left_of_eq_true (eq_true hne)
    · push Not at hne
      rw [dite_eq_right_of_eq_false (eq_false (not_not.mpr hne))]
      exact (congrFun hx ⟨n, hne, hnUnl⟩).symm
  · subst hw
    ext ⟨n, hnEq, hnUnl⟩
    unfold stdWhProj radWhIncl
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    exact dite_eq_right_of_eq_false (eq_false (not_not.mpr hnEq))
/-- Concrete `Module.finrank ℂ` Rodier heredity (`= 1`) and rank-nullity additivity. -/
theorem finrank_stdWh_one (ms : List SteinbergSeg) :
    Module.finrank ℂ (StdWhIdx ms → ℂ) = 1 ∧
      Module.finrank ℂ (LangWhIdx ms → ℂ) = whDimIrred (Multiset.ofList ms) ∧
      Module.finrank ℂ (RadWhIdx ms → ℂ) + Module.finrank ℂ (LangWhIdx ms → ℂ) =
        Module.finrank ℂ (StdWhIdx ms → ℂ) := by
  let g := genMultiseg (msSupportMS (Multiset.ofList ms))
  have hStd1 : Module.finrank ℂ (StdWhIdx ms → ℂ) = 1 := by
    rw [Module.finrank_pi]
    have huniq : Unique (StdWhIdx ms) :=
      { default := ⟨g, genMultiseg_mem_link _, unlinked_genMultiseg _⟩
        uniq := fun ⟨n, hnMem, hnUnl⟩ ↦ Subtype.ext (by
          dsimp only
          rw [genMultiseg_unique hnUnl, elemLink_pres_supp ((mem_elemLinkSet_iff _ _).mp hnMem)]) }
    exact Fintype.card_unique
  have hLang : Module.finrank ℂ (LangWhIdx ms → ℂ) = whDimIrred (Multiset.ofList ms) := by
    rw [Module.finrank_pi]
    by_cases hUnl : IsMultisegUnlinked (Multiset.ofList ms)
    · rw [(whDimIrred_unlinked _).1.mpr hUnl]
      have huniq : Unique (LangWhIdx ms) :=
        { default := ⟨Multiset.ofList ms, rfl, hUnl⟩
          uniq := fun ⟨_, hnEq, _⟩ ↦ Subtype.ext hnEq }
      exact Fintype.card_unique
    · rw [(whDimIrred_unlinked _).2.mpr hUnl]
      have hemp : IsEmpty (LangWhIdx ms) := ⟨fun ⟨_, hnEq, hu⟩ ↦ hUnl (hnEq ▸ hu)⟩
      exact Fintype.card_eq_zero
  refine ⟨hStd1, hLang, ?_⟩
  rw [hStd1, hLang, Module.finrank_pi]
  by_cases hUnl : IsMultisegUnlinked (Multiset.ofList ms)
  · rw [(whDimIrred_unlinked _).1.mpr hUnl]
    have hrad0 : radLinkSet (Multiset.ofList ms) = ∅ :=
      (radLinkSet_empty_iff ms).mpr ((unlinked_ofList_iff ms).mp hUnl)
    have hemp : IsEmpty (RadWhIdx ms) :=
      ⟨fun ⟨n, hnMem, _⟩ ↦ Finset.notMem_empty n (hrad0 ▸ hnMem)⟩
    rw [Fintype.card_eq_zero, zero_add]
  · rw [(whDimIrred_unlinked _).2.mpr hUnl, add_zero]
    have hg_rad : g ∈ radLinkSet (Multiset.ofList ms) :=
      Finset.mem_erase.mpr ⟨fun hEq ↦ hUnl (hEq ▸ unlinked_genMultiseg _), genMultiseg_mem_link _⟩
    have huniq : Unique (RadWhIdx ms) :=
      { default := ⟨g, hg_rad, unlinked_genMultiseg _⟩
        uniq := fun ⟨n, hnMem, hnUnl⟩ ↦ Subtype.ext (by
          dsimp only
          rw [genMultiseg_unique hnUnl, (radLinkSet_pot_jump hnMem).1]) }
    exact Fintype.card_unique
/-- First forward-preceding pair locator (`SegPrecedes a b` with `a` left of `b`). -/
def findFwdPair : List SteinbergSeg →
    Option (List SteinbergSeg × SteinbergSeg × SteinbergSeg × List SteinbergSeg)
  | [] => none
  | a :: tl =>
    match tl.find? (fun b ↦ decide (SegPrecedes a b)) with
    | some b => some ([], a, b, tl.erase b)
    | none =>
      match findFwdPair tl with
      | some (l₁, x, y, l₂) => some (a :: l₁, x, y, l₂)
      | none => none
/-- `findFwdPair` vanishes on every Langlands standard-ordered list. -/
theorem findFwdPair_std_none {ms : List SteinbergSeg} (hStd : IsStdOrder ms) :
    findFwdPair ms = none := by
  rw [isStdOrder_def] at hStd
  induction ms with
  | nil => rfl
  | cons a tl ih =>
    rw [List.pairwise_cons] at hStd
    unfold findFwdPair
    have hnone : tl.find? (fun b ↦ decide (SegPrecedes a b)) = none :=
      List.find?_eq_none.mpr fun b hb ↦ by
        simp only [decide_eq_true_eq]
        exact hStd.1 b hb
    rw [hnone, ih hStd.2]
private theorem findFwdPair_some_spec {ms l₁ l₂ : List SteinbergSeg} {x y : SteinbergSeg}
    (hf : findFwdPair ms = some (l₁, x, y, l₂)) :
    SegPrecedes x y ∧ Multiset.ofList ms = Multiset.ofList (l₁ ++ l₂) + (x ::ₘ {y}) := by
  induction ms generalizing l₁ with
  | nil => cases hf
  | cons a tl ih =>
    unfold findFwdPair at hf
    cases hfind : tl.find? (fun b ↦ decide (SegPrecedes a b)) with
    | some b =>
      rw [hfind] at hf
      injection hf with hEq
      rcases Prod.mk.inj hEq with ⟨rfl, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
      rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
      have hsat : decide (SegPrecedes a b) = true :=
        List.find?_some (p := fun u ↦ decide (SegPrecedes a u)) hfind
      refine ⟨of_decide_eq_true hsat, ?_⟩
      have her : b ::ₘ Multiset.ofList (tl.erase b) = Multiset.ofList tl := by
        rw [← Multiset.coe_erase, Multiset.cons_erase (List.mem_of_find?_eq_some hfind)]
      change a ::ₘ Multiset.ofList tl = Multiset.ofList (tl.erase b) + (a ::ₘ {b})
      rw [← her]
      simp only [← Multiset.singleton_add]
      ac_rfl
    | none =>
      rw [hfind] at hf
      cases hrec : findFwdPair tl with
      | none =>
        rw [hrec] at hf
        cases hf
      | some quad =>
        rw [hrec] at hf
        rcases quad with ⟨m₁, u, v, m₂⟩
        injection hf with hEq
        rcases Prod.mk.inj hEq with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
        rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
        rcases ih hrec with ⟨hp, hm⟩
        refine ⟨hp, ?_⟩
        change a ::ₘ Multiset.ofList tl = (a ::ₘ Multiset.ofList (m₁ ++ m₂)) + (u ::ₘ {v})
        rw [hm, Multiset.cons_add]
/-- Ordered cosocle multisegment obtained by contracting forward-preceding pairs. -/
def fwdCosocle (ms : List SteinbergSeg) : Multiset SteinbergSeg :=
  match _h : findFwdPair ms with
  | none => Multiset.ofList ms
  | some (l₁, x, y, l₂) => fwdCosocle (l₁ ++ linkPairList x y ++ l₂)
termination_by (msSupport ms).card ^ 2 - quadPot ms
decreasing_by
  rcases findFwdPair_some_spec _h with ⟨hprec, hm⟩
  let next := l₁ ++ linkPairList x y ++ l₂
  have hn_eq : Multiset.ofList next =
      Multiset.ofList (l₁ ++ l₂) + Multiset.ofList (linkPairList x y) := by
    simp only [next, List.append_assoc, ← Multiset.coe_add]
    ac_rfl
  have hstep : ElemLinkStep (Multiset.ofList ms) (Multiset.ofList next) :=
    ⟨x, y, Multiset.ofList (l₁ ++ l₂), Or.inl hprec, hm, hn_eq⟩
  rcases elemLinkStep_invar hstep with ⟨hsupp, hpot, hbd⟩
  have hs1 := (ms_ofList_bridge ms).1
  have hs2 := (ms_ofList_bridge next).1
  have hq1 := (ms_ofList_bridge ms).2
  have hq2 := (ms_ofList_bridge next).2
  rw [hs2, hs1] at hsupp
  rw [hq1, hq2] at hpot
  rw [hs2, hq2, hsupp] at hbd
  change (msSupport next).card ^ 2 - quadPot next < (msSupport ms).card ^ 2 - quadPot ms
  rw [hsupp]
  omega
/-- On any Langlands standard-ordered list `ms`, `fwdCosocle ms` equals `Multiset.ofList ms`. -/
theorem fwdCosocle_of_std {ms : List SteinbergSeg} (hStd : IsStdOrder ms) :
    fwdCosocle ms = Multiset.ofList ms := by
  rw [fwdCosocle]
  split
  · rfl
  · rename_i _ _ _ _ hEq
    rw [findFwdPair_std_none hStd] at hEq
    cases hEq
/-- Basis index type of the ordered-cosocle Whittaker space. -/
def CosocleWhIdx (c : IndChain) : Type :=
  {n : Multiset SteinbergSeg // n = fwdCosocle c.segs ∧ IsMultisegUnlinked n}
/-- Finite basis instance on `CosocleWhIdx c`. -/
scoped instance instFinCosocleWh (c : IndChain) : Fintype (CosocleWhIdx c) :=
  Fintype.ofFinset (p := {n : Multiset SteinbergSeg |
      n = fwdCosocle c.segs ∧ IsMultisegUnlinked n})
    (({fwdCosocle c.segs} : Finset (Multiset SteinbergSeg)).filter
      fun n ↦ decide (IsMultisegUnlinked n))
    fun _ ↦ Finset.mem_filter.trans ((and_congr_left fun _ ↦ Finset.mem_singleton).trans
      (and_congr_right fun _ ↦ iff_of_eq decide_eq_true_eq))
/-- Langlands quotient configuration with additive character conductor $c(\psi_v) \ge 1$. -/
structure LanglandsQuot where
  /-- Ambient ordered parabolic induction chain $\Delta_1 \times \dots \times \Delta_t$. -/
  stdChain : IndChain
  /-- Positive conductor exponent $c(\psi_v) \ge 1$ of the local additive Whittaker character. -/
  psiCond : ℕ
  /-- Lower bound $1 \le c(\psi_v)$ on the additive character conductor. -/
  hPsiCond : 1 ≤ psiCond
/-- Ground standard-ordered linked Langlands parameter $[1] \times [0]$ on $\mathrm{GL}_2$. -/
def quotGl2LinkedQ3 : LanglandsQuot :=
  ⟨⟨padicScaleQ3, [mkUnitSeg 2 1 (by decide) 1, mkUnitSeg 2 1 (by decide) 0]⟩, 4, by decide⟩
/-- Ground standard-ordered pairwise-unlinked Langlands parameter on $\mathrm{GL}_{23}$. -/
def quotGl23UnlinkQ9 : LanglandsQuot :=
  ⟨⟨padicScaleQ9Ram2, [segLine4Base2, segLine1BaseNeg2, mkUnitSeg 7 2 (by decide) 1]⟩, 5, by decide⟩
/-- Default inhabited instance on `LanglandsQuot` witnessed by `quotGl2LinkedQ3`. -/
scoped instance instInhabLangQuot : Inhabited LanglandsQuot := ⟨quotGl2LinkedQ3⟩
/-- Local Godement-Jacquet conductor gauge factor $q_v^{-e_v \cdot c(\psi_v) \cdot n}$. -/
noncomputable def psiCondScale (q : LanglandsQuot) : ℝ :=
  scaleDetNorm q.stdChain.valScale ((q.psiCond : ℤ) * (indRank q.stdChain : ℤ))
/-- Strict upper bound `psiCondScale q < 1` whenever the induced rank is positive. -/
theorem psiCondScale_lt_one (q : LanglandsQuot) (hr : 1 ≤ indRank q.stdChain) :
    psiCondScale q < 1 := by
  unfold psiCondScale
  exact scaleDetNorm_lt_one q.stdChain.valScale (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast q.hPsiCond) (by exact_mod_cast hr))
/-- Zelevinsky-Rodier-Jacquet-Shalika genericity equivalence on standard-ordered chains. -/
theorem generic_quot_iff {c : IndChain} (hStd : IsStdOrder c.segs) :
    Module.finrank ℂ (CosocleWhIdx c → ℂ) = 1 ↔ IsIndIrred c := by
  rw [Module.finrank_pi, zelevinsky_irred_iff, ← unlinked_ofList_iff]
  have hcos : fwdCosocle c.segs = Multiset.ofList c.segs := fwdCosocle_of_std hStd
  refine ⟨fun hcard ↦ ?_, fun hUnl ↦ ?_⟩
  · rcases Fintype.card_eq_one_iff.mp hcard with ⟨⟨n, hnEq, hnUnl⟩, _⟩
    exact (hnEq.trans hcos) ▸ hnUnl
  · have huniq : Unique (CosocleWhIdx c) :=
      { default := ⟨Multiset.ofList c.segs, hcos.symm, hUnl⟩
        uniq := fun ⟨_, hnEq, _⟩ ↦ Subtype.ext (hnEq.trans hcos) }
    exact Fintype.card_unique
/-- Direct segment characterization of generic Langlands quotients via pairwise unlinkedness. -/
theorem generic_quot_unlinked {c : IndChain} (hStd : IsStdOrder c.segs) :
    Module.finrank ℂ (CosocleWhIdx c → ℂ) = 1 ↔ c.segs.Pairwise fun a b ↦ ¬ SegLinked a b :=
  (generic_quot_iff hStd).trans (zelevinsky_irred_iff c)
/-- Three-way Langlands genericity criterion, radical vanishing, and conductor contraction. -/
theorem langlands_gen_crit (q : LanglandsQuot)
    (hStd : IsStdOrder q.stdChain.segs) (hRank : 2 ≤ indRank q.stdChain) :
    (Module.finrank ℂ (CosocleWhIdx q.stdChain → ℂ) = 1 ↔ IsIndIrred q.stdChain) ∧
      (IsIndIrred q.stdChain ↔ q.stdChain.segs.Pairwise fun a b ↦ ¬ SegLinked a b) ∧
      (Module.finrank ℂ (RadWhIdx q.stdChain.segs → ℂ) = 0 ↔ IsIndIrred q.stdChain) ∧
      psiCondScale q < 1 := by
  refine ⟨generic_quot_iff hStd, zelevinsky_irred_iff q.stdChain, ?_,
    psiCondScale_lt_one q (le_trans (by decide : 1 ≤ 2) hRank)⟩
  rcases finrank_stdWh_one q.stdChain.segs with ⟨h1, hLang, hsum⟩
  rw [h1, hLang] at hsum
  rw [zelevinsky_irred_iff, ← unlinked_ofList_iff]
  refine ⟨fun hrad0 ↦ ?_, fun hUnl ↦ ?_⟩
  · rw [hrad0, zero_add] at hsum
    exact (whDimIrred_unlinked _).1.mp hsum
  · have hEq1 := (whDimIrred_unlinked _).1.mpr hUnl
    omega
/-- Sharpness of Langlands standard order: anti-standard $[0] \times [1]$ has a generic cosocle
while remaining reducible. -/
theorem sharp_nonstd_cosocle :
    ¬ IsStdOrder [mkUnitSeg 2 1 (by decide) 0, mkUnitSeg 2 1 (by decide) 1] ∧
      Module.finrank ℂ
        (CosocleWhIdx
          { valScale := padicScaleQ3
            segs := [mkUnitSeg 2 1 (by decide) 0, mkUnitSeg 2 1 (by decide) 1] } → ℂ) = 1 ∧
      ¬ IsIndIrred
        { valScale := padicScaleQ3
          segs := [mkUnitSeg 2 1 (by decide) 0, mkUnitSeg 2 1 (by decide) 1] } := by
  let antiChain : IndChain :=
    { valScale := padicScaleQ3, segs := [mkUnitSeg 2 1 (by decide) 0, mkUnitSeg 2 1 (by decide) 1] }
  have hPrec : SegPrecedes (mkUnitSeg 2 1 (by decide) 0) (mkUnitSeg 2 1 (by decide) 1) := by
    decide
  refine ⟨by decide, ?_, fun hIrr ↦ ?_⟩
  · rw [Module.finrank_pi]
    have hf : findFwdPair antiChain.segs =
        some ([], mkUnitSeg 2 1 (by decide) 0, mkUnitSeg 2 1 (by decide) 1, []) := by decide
    have hf2 : findFwdPair
        (linkPairList (mkUnitSeg 2 1 (by decide) 0) (mkUnitSeg 2 1 (by decide) 1)) = none := by
      decide
    have hcos : fwdCosocle antiChain.segs =
        Multiset.ofList
          (linkPairList (mkUnitSeg 2 1 (by decide) 0) (mkUnitSeg 2 1 (by decide) 1)) := by
      rw [fwdCosocle]
      split
      · rename_i hEq
        rw [hf] at hEq
        cases hEq
      · rename_i l₁ x y l₂ hEq
        rw [hf] at hEq
        injection hEq with hEq'
        rcases Prod.mk.inj hEq' with ⟨rfl, hr1⟩
        rcases Prod.mk.inj hr1 with ⟨rfl, hr2⟩
        rcases Prod.mk.inj hr2 with ⟨rfl, rfl⟩
        simp only [List.nil_append, List.append_nil]
        rw [fwdCosocle]
        split
        · rfl
        · rename_i _ _ _ _ hEq2
          rw [hf2] at hEq2
          cases hEq2
    have hUnl : IsMultisegUnlinked (fwdCosocle antiChain.segs) := by
      rw [hcos, unlinked_ofList_iff]
      exact unlinked_linkPair _ _
    have huniq : Unique (CosocleWhIdx antiChain) :=
      { default := ⟨fwdCosocle antiChain.segs, rfl, hUnl⟩
        uniq := fun ⟨_, hnEq, _⟩ ↦ Subtype.ext hnEq }
    exact Fintype.card_unique
  · rw [zelevinsky_irred_iff, List.pairwise_cons] at hIrr
    exact hIrr.1 _ List.mem_cons_self (Or.inl hPrec)
/-- Ground Whittaker vanishing check on the linked standard parameter `quotGl2LinkedQ3`. -/
theorem quotGl2_linked_ground :
    IsStdOrder quotGl2LinkedQ3.stdChain.segs ∧
      Module.finrank ℂ (CosocleWhIdx quotGl2LinkedQ3.stdChain → ℂ) = 0 := by
  have hStd2 : IsStdOrder quotGl2LinkedQ3.stdChain.segs := by decide
  refine ⟨hStd2, ?_⟩
  rw [Module.finrank_pi]
  have hcos := fwdCosocle_of_std hStd2
  have hNotUnl : ¬ IsMultisegUnlinked (Multiset.ofList quotGl2LinkedQ3.stdChain.segs) := by
    decide
  have hemp : IsEmpty (CosocleWhIdx quotGl2LinkedQ3.stdChain) :=
    ⟨fun ⟨_, hnEq, hu⟩ ↦ hNotUnl ((hnEq.trans hcos) ▸ hu)⟩
  exact Fintype.card_eq_zero
/-- Ground genericity and conductor check on the unlinked parameter `quotGl23UnlinkQ9`. -/
theorem quotGl23_unlink_ground :
    IsStdOrder quotGl23UnlinkQ9.stdChain.segs ∧
      Module.finrank ℂ (CosocleWhIdx quotGl23UnlinkQ9.stdChain → ℂ) = 1 ∧
      psiCondScale quotGl23UnlinkQ9 < psiCondScale quotGl2LinkedQ3 := by
  have hStd23 : IsStdOrder quotGl23UnlinkQ9.stdChain.segs := by decide
  refine ⟨hStd23, (generic_quot_unlinked hStd23).mpr (by decide), ?_⟩
  unfold psiCondScale
  rw [(by decide : quotGl23UnlinkQ9.psiCond = 5),
    (by decide : indRank quotGl23UnlinkQ9.stdChain = 23),
    (by decide : quotGl2LinkedQ3.psiCond = 4),
    (by decide : indRank quotGl2LinkedQ3.stdChain = 2),
    scaleDetNorm_def, scaleDetNorm_def, detNorm_eq_zpow, detNorm_eq_zpow,
    (by decide : quotGl23UnlinkQ9.stdChain.valScale.resCard = 9),
    (by decide : quotGl23UnlinkQ9.stdChain.valScale.unifStep = 2),
    (by decide : quotGl2LinkedQ3.stdChain.valScale.resCard = 3),
    (by decide : quotGl2LinkedQ3.stdChain.valScale.unifStep = 1)]
  norm_num

end RepresentationTheory.PadicGroups.GenericQuotientCriterion
