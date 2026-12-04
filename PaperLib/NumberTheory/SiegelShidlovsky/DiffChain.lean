module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Order

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Adjoint Differential Chains and Formal Laurent-Series Tools

This module develops the algebraic infrastructure supporting Shidlovsky's lemma: the adjoint
differential chain `diffChain`, linear-algebraic pivot-column and permutation extraction over
fields, formal Laurent-series derivation calculus with the constant-basis lemma for
derivation-closed kernels, formal fundamental solution matrices at nonsingular points, uniform
rational-ratio degree and power-series order bounds on finite-dimensional subspaces, and shift
equivalences on `Polynomial ℂ` and `RatFunc ℂ`.

## Main declarations

* `SiegelShidlovsky.diffChain`: adjoint differential chain $P_{k+1,j} = T P_{k,j}' + \sum_i P_{k,i}
  B_{i,j}$ over any commutative ring.
* `SiegelShidlovsky.diffChain_map`, `SiegelShidlovsky.diffChain_natDegree_le`: ring-homomorphism
  naturality and degree bounds along `diffChain`.
* `SiegelShidlovsky.exists_const_basis_of_deriv_closed`: constant-basis theorem for
  derivation-closed kernels of formal Laurent-series matrices.
* `SiegelShidlovsky.exists_formal_fundSolMatrix`: existence of a formal fundamental solution matrix
  at any nonsingular point $T(\alpha) \neq 0$.
* `SiegelShidlovsky.exists_ratio_degree_bound`,
  `SiegelShidlovsky.exists_order_lt_of_finiteDimensional`: uniform rational degree and vanishing
  order bounds on finite-dimensional $\mathbb{C}$-subspaces.
* `SiegelShidlovsky.diffChain_first_rank_basis`: first-`ρ` basis theorem for the differential chain.
-/

@[expose] public section

open Finset Matrix Polynomial PowerSeries
open scoped LaurentSeries PowerSeries RatFunc

namespace SiegelShidlovsky

/-! ### Differential Chain on Polynomial Row Vectors -/

/-- The adjoint differential chain associated to a cleared homogeneous system $T f' = B f$:
starting from a polynomial row vector $P_0 : \mathrm{Fin}\,m \to R[X]$, each step applies
$P_{k+1, j} = T P_{k, j}' + \sum_i P_{k, i} B_{i, j}$. -/
noncomputable def diffChain {R : Type*} [CommRing R] {m : ℕ}
    (T : Polynomial R) (B : Matrix (Fin m) (Fin m) (Polynomial R))
    (P₀ : Fin m → Polynomial R) : ℕ → Fin m → Polynomial R
  | 0 => P₀
  | k + 1 => fun j ↦ T * (diffChain T B P₀ k j).derivative + ∑ i, diffChain T B P₀ k i * B i j

@[simp]
lemma diffChain_zero {R : Type*} [CommRing R] {m : ℕ}
    (T : Polynomial R) (B : Matrix (Fin m) (Fin m) (Polynomial R))
    (P₀ : Fin m → Polynomial R) :
    diffChain T B P₀ 0 = P₀ :=
  rfl

@[simp]
lemma diffChain_succ {R : Type*} [CommRing R] {m : ℕ}
    (T : Polynomial R) (B : Matrix (Fin m) (Fin m) (Polynomial R))
    (P₀ : Fin m → Polynomial R) (k : ℕ) (j : Fin m) :
    diffChain T B P₀ (k + 1) j =
      T * (diffChain T B P₀ k j).derivative + ∑ i, diffChain T B P₀ k i * B i j :=
  rfl

/-- Mapping coefficients along a ring homomorphism commutes with `diffChain`. -/
lemma diffChain_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (T : Polynomial R) (B : Matrix (Fin m) (Fin m) (Polynomial R))
    (P₀ : Fin m → Polynomial R) (k : ℕ) (j : Fin m) :
    (diffChain T B P₀ k j).map φ =
      diffChain (T.map φ) (B.map (Polynomial.map φ)) (fun i ↦ (P₀ i).map φ) k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [diffChain_succ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum,
      Matrix.map_apply]
    congr 1
    · rw [← Polynomial.derivative_map, ih j]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [ih i]

/-- Degree bound along `diffChain`: if $\deg T \le d$, $\deg B_{i,j} \le d$, and
$\deg P_{0,j} \le n$, then $\deg P_{k,j} \le n + k d$. -/
theorem diffChain_natDegree_le {R : Type*} [CommRing R] {m : ℕ}
    {T : Polynomial R} {B : Matrix (Fin m) (Fin m) (Polynomial R)}
    {P₀ : Fin m → Polynomial R} {n d : ℕ}
    (hT : T.natDegree ≤ d) (hB : ∀ i j, (B i j).natDegree ≤ d)
    (hP₀ : ∀ j, (P₀ j).natDegree ≤ n) (k : ℕ) (j : Fin m) :
    (diffChain T B P₀ k j).natDegree ≤ n + k * d := by
  induction k generalizing j with
  | zero => simpa using hP₀ j
  | succ k ih =>
    rw [diffChain_succ]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · calc (T * (diffChain T B P₀ k j).derivative).natDegree
        _ ≤ T.natDegree + (diffChain T B P₀ k j).derivative.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ d + (diffChain T B P₀ k j).natDegree :=
            Nat.add_le_add hT ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _))
        _ ≤ d + (n + k * d) := Nat.add_le_add_left (ih j) d
        _ = n + (k + 1) * d := by ring
    · refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i _ ↦ ?_⟩
      calc (diffChain T B P₀ k i * B i j).natDegree
        _ ≤ (diffChain T B P₀ k i).natDegree + (B i j).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (n + k * d) + d := Nat.add_le_add (ih i) (hB i j)
        _ = n + (k + 1) * d := by ring

/-! ### Linear Algebra Helpers over Fields -/

lemma det_ne_zero_of_linearIndependent_rows {F : Type*} [Field F] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) F} (hA : LinearIndependent F A.row) : A.det ≠ 0 := by
  have hinj : Function.Injective A.vecMulLinear := Matrix.vecMul_injective_iff.mpr hA
  have hbij : Function.Bijective A.vecMulLinear :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective A.vecMulLinear hbij
  let B : Matrix (Fin d) (Fin d) F := Matrix.of fun i j ↦ e.symm (Pi.single i (1 : F)) j
  have hAB : B * A = 1 := by
    ext i j
    have hv : (e.symm (Pi.single i (1 : F))) ᵥ* A = Pi.single i (1 : F) :=
      e.apply_symm_apply (Pi.single i (1 : F))
    have hentry : (B * A) i j = ((e.symm (Pi.single i (1 : F))) ᵥ* A) j := by
      simp [B, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [hentry, hv, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  exact Matrix.det_ne_zero_of_left_inverse hAB

lemma exists_pivot_cols_of_linearIndependent_rows {F : Type*} [Field F] {d m : ℕ}
    (M : Matrix (Fin d) (Fin m) F) (hM : LinearIndependent F M.row) :
    ∃ col : Fin d ↪ Fin m, (Matrix.of fun a b ↦ M a (col b)).det ≠ 0 := by
  classical
  have hrank : M.rank = d := by
    have h1 : M.rank = Mᵀ.rank := (Matrix.rank_transpose M).symm
    rw [h1, Matrix.rank_eq_finrank_span_cols]
    have hcols : Set.range (fun a : Fin d ↦ Mᵀ.col a) = Set.range M.row := rfl
    rw [hcols, finrank_span_eq_card hM, Fintype.card_fin]
  have hrange_top : Submodule.span F (Set.range (fun j : Fin m ↦ M.col j)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent F (Set.range (fun j : Fin m ↦ M.col j))
  rw [hrange_top] at hs_span
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let sFin : Finset (Fin d → F) := hs_fin.toFinset
  have hs_card : sFin.card = d := by
    have hli_fin : LinearIndependent F (fun x : sFin ↦ (x : Fin d → F)) := by
      refine hs_li.comp (fun x : sFin ↦ (⟨x.1, hs_fin.mem_toFinset.mp x.2⟩ : s)) ?_
      intro a b hab
      exact Subtype.ext (congr_arg (Subtype.val : s → Fin d → F) hab)
    have hrange_fin : Set.range (fun x : sFin ↦ (x : Fin d → F)) = s := by
      ext v
      simp [sFin, hs_fin.mem_toFinset]
    have hfr : Module.finrank F (Submodule.span F s) = d := by
      rw [hs_span, finrank_top, Module.finrank_fin_fun]
    rw [← hrange_fin, finrank_span_eq_card hli_fin, Fintype.card_coe] at hfr
    exact hfr
  let e : Fin d ≃ sFin := (sFin.equivFinOfCardEq hs_card).symm
  have hex : ∀ a : Fin d, ∃ j : Fin m, M.col j = (e a : Fin d → F) := fun a ↦
    hs_sub (hs_fin.mem_toFinset.mp (e a).2)
  choose col hcol using hex
  have hcol_inj : Function.Injective col := by
    intro a b hab
    have h1 : (e a : Fin d → F) = (e b : Fin d → F) := by
      rw [← hcol a, ← hcol b, hab]
    exact e.injective (Subtype.ext h1)
  refine ⟨⟨col, hcol_inj⟩, ?_⟩
  let A : Matrix (Fin d) (Fin d) F := Matrix.of fun a b ↦ M a (col b)
  change A.det ≠ 0
  rw [← Matrix.det_transpose A]
  apply det_ne_zero_of_linearIndependent_rows
  have hrows : Aᵀ.row = fun b : Fin d ↦ ((e b : Fin d → F)) := by
    ext b a
    simpa [A, Matrix.row, Matrix.col] using congr_fun (hcol b) a
  rw [hrows]
  let f : Fin d → s := fun b ↦ ⟨(e b : Fin d → F), hs_fin.mem_toFinset.mp (e b).2⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    e.injective (Subtype.ext (congr_arg (Subtype.val : s → Fin d → F) hab))
  exact hs_li.comp f hf_inj

lemma exists_perm_det_ne_zero_of_linearIndependent_rows {F : Type*} [Field F] {ρ m : ℕ}
    (hρm : ρ ≤ m) (M : Matrix (Fin ρ) (Fin m) F) (hM : LinearIndependent F M.row) :
    ∃ π : Equiv.Perm (Fin m),
      (Matrix.of fun a b : Fin ρ ↦ M a (π (Fin.castLE hρm b))).det ≠ 0 := by
  classical
  obtain ⟨col, hdet⟩ := exists_pivot_cols_of_linearIndependent_rows M hM
  let S : Finset (Fin m) := Finset.univ.image col
  let T : Finset (Fin m) := Finset.univ.image (Fin.castLE hρm)
  have hcardS : S.card = ρ := by
    rw [Finset.card_image_of_injective _ col.injective, Finset.card_fin]
  have hcardT : T.card = ρ := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hρm), Finset.card_fin]
  have hcardSc : Tᶜ.card = Sᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcardS, hcardT]
  let eCompl : (Tᶜ : Finset (Fin m)) ≃ (Sᶜ : Finset (Fin m)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcardSc])
  let fT : {x : Fin m // x ∈ (T : Set (Fin m))} ≃ {x : Fin m // x ∈ (S : Set (Fin m))} :=
    { toFun := fun x ↦
        let b : Fin ρ := ⟨x.1.1, by
          obtain ⟨b, _, hb⟩ := Finset.mem_image.mp x.2
          rw [← hb]; exact b.2⟩
        ⟨col b, Finset.mem_image_of_mem col (Finset.mem_univ b)⟩
      invFun := fun y ↦
        let b : Fin ρ := Classical.choose (Finset.mem_image.mp y.2)
        ⟨Fin.castLE hρm b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
      left_inv := fun x ↦ by
        dsimp only
        ext
        simp only [Fin.val_castLE]
        have hx : ∃ b ∈ Finset.univ, Fin.castLE hρm b = x.1 := Finset.mem_image.mp x.2
        have hspec := Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem col (Finset.mem_univ
            (⟨x.1.1, by obtain ⟨b, _, hb⟩ := hx; rw [← hb]; exact b.2⟩ : Fin ρ))))
        have heq := col.injective hspec.2
        exact congr_arg Fin.val heq
      right_inv := fun y ↦ by
        dsimp only
        ext
        have hspec := Classical.choose_spec (Finset.mem_image.mp y.2)
        have hval : (⟨(Fin.castLE hρm (Classical.choose (Finset.mem_image.mp y.2))).1, by
              obtain ⟨b, _, hb⟩ := Finset.mem_image.mp
                (Finset.mem_image_of_mem (Fin.castLE hρm)
                  (Finset.mem_univ (Classical.choose (Finset.mem_image.mp y.2))))
              rw [← hb]; exact b.2⟩ : Fin ρ) =
            Classical.choose (Finset.mem_image.mp y.2) := by
          ext; rfl
        rw [hval]
        exact congr_arg Fin.val hspec.2 }
  let eCompl' : {x : Fin m // x ∉ (T : Set (Fin m))} ≃ {x : Fin m // x ∉ (S : Set (Fin m))} :=
    { toFun := fun x ↦
        let y := eCompl ⟨x.1, Finset.mem_compl.mpr x.2⟩
        ⟨y.1, Finset.mem_compl.mp y.2⟩
      invFun := fun y ↦
        let x := eCompl.symm ⟨y.1, Finset.mem_compl.mpr y.2⟩
        ⟨x.1, Finset.mem_compl.mp x.2⟩
      left_inv := fun x ↦ by
        dsimp only
        apply Subtype.ext
        simp
      right_inv := fun y ↦ by
        dsimp only
        apply Subtype.ext
        simp }
  let π : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ (T : Set (Fin m)))).symm.trans
      ((Equiv.sumCongr fT eCompl').trans (Equiv.sumCompl (· ∈ (S : Set (Fin m)))))
  refine ⟨π, ?_⟩
  have hπ : ∀ b : Fin ρ, π (Fin.castLE hρm b) = col b := by
    intro b
    have hmem : Fin.castLE hρm b ∈ (T : Set (Fin m)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ b)
    change (Equiv.sumCompl (· ∈ (S : Set (Fin m))))
      ((Equiv.sumCongr fT eCompl') ((Equiv.sumCompl (· ∈ (T : Set (Fin m)))).symm
        (Fin.castLE hρm b))) = col b
    rw [Equiv.sumCompl_symm_apply_of_pos hmem]
    simp [fT]
  simpa [hπ] using hdet

/-! ### Laurent Series Derivation Calculus and Constant-Basis Lemma -/

lemma laurent_derivative_coe_powerSeries (f : PowerSeries ℂ) :
    LaurentSeries.derivative ℂ (f : ℂ⸨X⸩) = ((PowerSeries.derivative f : ℂ⟦X⟧) : ℂ⸨X⸩) := by
  ext n
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    Ring.choose_one_right, Nat.cast_one, zsmul_eq_mul, PowerSeries.coeff_coe]
  by_cases hn : n < 0
  · simp only [hn, ↓reduceIte]
    by_cases hn1 : n + 1 < 0
    · simp [hn1]
    · have hneq : n + 1 = 0 := by omega
      simp [hneq]
  · have hn0 : 0 ≤ n := le_of_not_gt hn
    have hn1 : ¬ (n + 1 < 0) := by omega
    simp only [hn, hn1, ↓reduceIte, PowerSeries.coeff_derivative]
    have habs : (n + 1).natAbs = n.natAbs + 1 := by omega
    have hcast : ((n + 1 : ℤ) : ℂ) = (n.natAbs : ℂ) + 1 := by
      have hn_eq : (n : ℂ) = (n.natAbs : ℂ) := by
        conv_lhs => rw [← Int.natAbs_of_nonneg hn0]
        simp
      push_cast
      rw [hn_eq]
    rw [habs, hcast, mul_comm]

private lemma laurent_derivative_single_one_mul (k : ℤ) (x : ℂ⸨X⸩) :
    LaurentSeries.derivative ℂ (HahnSeries.single k (1 : ℂ) * x) =
      LaurentSeries.derivative ℂ (HahnSeries.single k (1 : ℂ)) * x +
        HahnSeries.single k (1 : ℂ) * LaurentSeries.derivative ℂ x := by
  ext n
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    Ring.choose_one_right, Nat.cast_one, zsmul_eq_mul, HahnSeries.coeff_add,
    LaurentSeries.hasseDeriv_single]
  have h1 : (HahnSeries.single k (1 : ℂ) * x).coeff (n + 1) = x.coeff (n + 1 - k) := by
    have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := x) (a := n + 1 - k) (b := k)
    simpa [sub_add_cancel] using h
  have h2 : (HahnSeries.single (k - 1) ((k : ℂ) * 1) * x).coeff n =
      (k : ℂ) * x.coeff (n + 1 - k) := by
    have h := HahnSeries.coeff_single_mul_add (r := (k : ℂ) * 1) (x := x)
      (a := n - (k - 1)) (b := k - 1)
    have hsub : n - (k - 1) = n + 1 - k := by ring
    simpa [sub_add_cancel, hsub] using h
  have h3 : (HahnSeries.single k (1 : ℂ) * LaurentSeries.hasseDeriv ℂ 1 x).coeff n =
      ((n + 1 - k : ℤ) : ℂ) * x.coeff (n + 1 - k) := by
    have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ))
      (x := LaurentSeries.hasseDeriv ℂ 1 x) (a := n - k) (b := k)
    simp only [sub_add_cancel, one_mul, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
      Nat.cast_one, zsmul_eq_mul] at h
    rw [h]
    have hsub : n - k + 1 = n + 1 - k := by ring
    rw [hsub]
  rw [h1, h2, h3]
  push_cast
  ring

lemma laurent_derivative_mul (x y : ℂ⸨X⸩) :
    LaurentSeries.derivative ℂ (x * y) =
      LaurentSeries.derivative ℂ x * y + x * LaurentSeries.derivative ℂ y := by
  let sx : ℂ⸨X⸩ := HahnSeries.single x.order 1
  let sy : ℂ⸨X⸩ := HahnSeries.single y.order 1
  let px : ℂ⟦X⟧ := x.powerSeriesPart
  let py : ℂ⟦X⟧ := y.powerSeriesPart
  have hx : x = sx * (px : ℂ⸨X⸩) := (LaurentSeries.single_order_mul_powerSeriesPart x).symm
  have hy : y = sy * (py : ℂ⸨X⸩) := (LaurentSeries.single_order_mul_powerSeriesPart y).symm
  have hps : LaurentSeries.derivative ℂ ((px : ℂ⸨X⸩) * (py : ℂ⸨X⸩)) =
      LaurentSeries.derivative ℂ (px : ℂ⸨X⸩) * (py : ℂ⸨X⸩) +
        (px : ℂ⸨X⸩) * LaurentSeries.derivative ℂ (py : ℂ⸨X⸩) := by
    rw [← PowerSeries.coe_mul, laurent_derivative_coe_powerSeries,
      PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.coe_add,
      PowerSeries.coe_mul, PowerSeries.coe_mul, laurent_derivative_coe_powerSeries,
      laurent_derivative_coe_powerSeries]
    ring
  have hsxy : sx * sy = HahnSeries.single (x.order + y.order) (1 : ℂ) := by
    simp [sx, sy, HahnSeries.single_mul_single]
  have hdsxy : LaurentSeries.derivative ℂ (sx * sy) =
      LaurentSeries.derivative ℂ sx * sy + sx * LaurentSeries.derivative ℂ sy := by
    simpa [sx, sy] using laurent_derivative_single_one_mul x.order sy
  have hdx : LaurentSeries.derivative ℂ x =
      LaurentSeries.derivative ℂ sx * (px : ℂ⸨X⸩) +
        sx * LaurentSeries.derivative ℂ (px : ℂ⸨X⸩) := by
    rw [hx]
    exact laurent_derivative_single_one_mul x.order (px : ℂ⸨X⸩)
  have hdy : LaurentSeries.derivative ℂ y =
      LaurentSeries.derivative ℂ sy * (py : ℂ⸨X⸩) +
        sy * LaurentSeries.derivative ℂ (py : ℂ⸨X⸩) := by
    rw [hy]
    exact laurent_derivative_single_one_mul y.order (py : ℂ⸨X⸩)
  have hprod : x * y =
      HahnSeries.single (x.order + y.order) (1 : ℂ) * ((px : ℂ⸨X⸩) * (py : ℂ⸨X⸩)) := by
    calc x * y = (sx * (px : ℂ⸨X⸩)) * (sy * (py : ℂ⸨X⸩)) := congr_arg₂ (· * ·) hx hy
      _ = (sx * sy) * ((px : ℂ⸨X⸩) * (py : ℂ⸨X⸩)) := by ring
      _ = HahnSeries.single (x.order + y.order) (1 : ℂ) * ((px : ℂ⸨X⸩) * (py : ℂ⸨X⸩)) := by
          rw [hsxy]
  rw [hprod, laurent_derivative_single_one_mul, ← hsxy, hdsxy, hps, hdx, hdy]
  calc (LaurentSeries.derivative ℂ sx * sy + sx * LaurentSeries.derivative ℂ sy) *
          ((px : ℂ⸨X⸩) * (py : ℂ⸨X⸩)) +
        sx * sy * (LaurentSeries.derivative ℂ (px : ℂ⸨X⸩) * (py : ℂ⸨X⸩) +
          (px : ℂ⸨X⸩) * LaurentSeries.derivative ℂ (py : ℂ⸨X⸩))
    _ = (LaurentSeries.derivative ℂ sx * (px : ℂ⸨X⸩) +
          sx * LaurentSeries.derivative ℂ (px : ℂ⸨X⸩)) * (sy * (py : ℂ⸨X⸩)) +
        (sx * (px : ℂ⸨X⸩)) * (LaurentSeries.derivative ℂ sy * (py : ℂ⸨X⸩) +
          sy * LaurentSeries.derivative ℂ (py : ℂ⸨X⸩)) := by
          ring
    _ = (LaurentSeries.derivative ℂ sx * (px : ℂ⸨X⸩) +
          sx * LaurentSeries.derivative ℂ (px : ℂ⸨X⸩)) * y +
        x * (LaurentSeries.derivative ℂ sy * (py : ℂ⸨X⸩) +
          sy * LaurentSeries.derivative ℂ (py : ℂ⸨X⸩)) := by
          rw [← hx, ← hy]

private lemma laurent_derivative_eq_zero_iff (x : ℂ⸨X⸩) :
    LaurentSeries.derivative ℂ x = 0 ↔ ∃ c : ℂ, x = HahnSeries.C c := by
  constructor
  · intro hx
    refine ⟨x.coeff 0, ?_⟩
    ext n
    by_cases hn : n = 0
    · simp [hn, HahnSeries.C_apply]
    · have h0 := congr_arg (fun f : ℂ⸨X⸩ ↦ f.coeff (n - 1)) hx
      simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
        Ring.choose_one_right, Nat.cast_one, zsmul_eq_mul, sub_add_cancel,
        HahnSeries.coeff_zero] at h0
      have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hx0 : x.coeff n = 0 := (mul_eq_zero.mp h0).resolve_left hnC
      simp [hx0, HahnSeries.C_apply, hn]
  · rintro ⟨c, rfl⟩
    ext n
    simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
      Ring.choose_one_right, Nat.cast_one, zsmul_eq_mul, HahnSeries.C_apply,
      HahnSeries.coeff_single, HahnSeries.coeff_zero]
    split_ifs with h
    · have hn1 : ((n + 1 : ℤ) : ℂ) = 0 := by
        rw [h]
        simp
      simp [hn1]
    · simp

/-- Any subspace $W \subseteq \mathbb{C}\llparenthesis X \rrparenthesis^m$ closed under
componentwise formal differentiation admits a basis of constant vectors in $\mathbb{C}^m$. -/
lemma exists_const_basis_of_deriv_closed {m : ℕ}
    (W : Submodule ℂ⸨X⸩ (Fin m → ℂ⸨X⸩))
    (hclosed : ∀ v ∈ W, (fun j ↦ LaurentSeries.derivative ℂ (v j)) ∈ W) :
    ∃ (c : Fin (Module.finrank ℂ⸨X⸩ W) → Fin m → ℂ),
      LinearIndependent ℂ c ∧
      ∀ a, (fun j ↦ HahnSeries.C (c a j)) ∈ W := by
  classical
  set d := Module.finrank ℂ⸨X⸩ W
  let b : Module.Basis (Fin d) ℂ⸨X⸩ W := Module.finBasisOfFinrankEq ℂ⸨X⸩ W rfl
  let M : Matrix (Fin d) (Fin m) ℂ⸨X⸩ := fun a j ↦ (b a : Fin m → ℂ⸨X⸩) j
  have hM_rows : LinearIndependent ℂ⸨X⸩ M.row := by
    have hli := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg a
    refine hli g ?_ a
    apply Subtype.ext
    funext j
    simpa [M, Matrix.row] using congr_fun hg j
  obtain ⟨col, hdet⟩ := exists_pivot_cols_of_linearIndependent_rows M hM_rows
  let A : Matrix (Fin d) (Fin d) ℂ⸨X⸩ := Matrix.of fun a k ↦ M a (col k)
  let U : Matrix (Fin d) (Fin m) ℂ⸨X⸩ := A⁻¹ * M
  have hU_mem : ∀ a : Fin d, U a ∈ W := by
    intro a
    have hrow : U a = ∑ k : Fin d, (A⁻¹ a k) • (b k : Fin m → ℂ⸨X⸩) := by
      funext j
      change (A⁻¹ * M) a j = (∑ k : Fin d, (A⁻¹ a k) • (b k : Fin m → ℂ⸨X⸩)) j
      rw [Matrix.mul_apply]
      simp [M]
    rw [hrow]
    exact W.sum_mem fun k _ ↦ W.smul_mem _ (b k).2
  have hU_pivot : ∀ a k : Fin d, U a (col k) = if a = k then 1 else 0 := by
    intro a k
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
    have hval := congr_fun (congr_fun hinv a) k
    simpa [U, A, Matrix.mul_apply, Matrix.one_apply] using hval
  have hU_span : ∀ v ∈ W, v = ∑ a : Fin d, v (col a) • U a := by
    intro v hv
    have hv_b : ∃ g : Fin d → ℂ⸨X⸩, v = ∑ k : Fin d, g k • M k := by
      refine ⟨fun k ↦ b.repr ⟨v, hv⟩ k, ?_⟩
      have hs := b.sum_repr ⟨v, hv⟩
      funext j
      have hs' := congr_fun (congr_arg Subtype.val hs) j
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hs'
      simpa [M] using hs'.symm
    obtain ⟨g, rfl⟩ := hv_b
    have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
    funext j
    have h1 : (∑ a : Fin d, (∑ k : Fin d, g k * A k a) • U a) j =
        ∑ k : Fin d, g k * M k j := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U, Matrix.mul_apply]
      calc ∑ a : Fin d, (∑ k : Fin d, g k * A k a) * ∑ l : Fin d, A⁻¹ a l * M l j
        _ = ∑ k : Fin d, ∑ l : Fin d, g k * (∑ a : Fin d, A k a * A⁻¹ a l) * M l j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ k : Fin d, ∑ l : Fin d, g k * (if k = l then (1 : ℂ⸨X⸩) else 0) * M l j := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            have hkl := congr_fun (congr_fun hmul k) l
            simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun x ↦ g k * x * M l j) hkl
        _ = ∑ k : Fin d, g k * M k j := by
            refine Finset.sum_congr rfl fun k _ ↦ by simp
    simpa [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1.symm
  have hU_deriv_zero : ∀ a : Fin d, ∀ j : Fin m, LaurentSeries.derivative ℂ (U a j) = 0 := by
    intro a
    let v : Fin m → ℂ⸨X⸩ := fun j ↦ LaurentSeries.derivative ℂ (U a j)
    have hv_mem : v ∈ W := hclosed (U a) (hU_mem a)
    have hv_piv : ∀ k : Fin d, v (col k) = 0 := by
      intro k
      simp only [v, hU_pivot a k]
      split_ifs
      · exact (laurent_derivative_eq_zero_iff 1).mpr ⟨1, by simp⟩
      · simp
    have hv0 : v = 0 := by
      rw [hU_span v hv_mem]
      simp [hv_piv]
    intro j
    exact congr_fun hv0 j
  have hU_const : ∀ a : Fin d, ∀ j : Fin m, ∃ c : ℂ, U a j = HahnSeries.C c := fun a j ↦
    (laurent_derivative_eq_zero_iff _).mp (hU_deriv_zero a j)
  choose c hc using hU_const
  refine ⟨c, ?_, fun a ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hCk : (HahnSeries.C (g k) : ℂ⸨X⸩) = 0 := by
      have hsum := congr_arg (HahnSeries.C : ℂ →+* ℂ⸨X⸩) (congr_fun hg (col k))
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, map_sum, map_mul,
        map_zero] at hsum
      have hterm : ∀ a : Fin d, (HahnSeries.C (g a) : ℂ⸨X⸩) * HahnSeries.C (c a (col k)) =
          if a = k then HahnSeries.C (g a) else 0 := by
        intro a
        rw [← hc a (col k), hU_pivot a k]
        split_ifs <;> simp
      simp_rw [hterm] at hsum
      simpa [Finset.sum_ite_eq'] using hsum
    simpa [HahnSeries.C_apply] using congr_arg (fun f : ℂ⸨X⸩ ↦ f.coeff 0) hCk
  · have hEq : (fun j ↦ HahnSeries.C (c a j)) = U a := funext fun j ↦ (hc a j).symm
    rw [hEq]
    exact hU_mem a

/-! ### Formal Fundamental Solution Matrix at a Nonsingular Point -/

/-- Recursive Taylor coefficient sequence of the formal fundamental solution matrix $Y(w)$ of
$T(\alpha + w) Y'(w) = B(\alpha + w) Y(w)$ with $Y(0) = I_m$. -/
private noncomputable def fundSolCoeff {m : ℕ}
    (Tα : Polynomial ℂ) (Bα : Matrix (Fin m) (Fin m) (Polynomial ℂ)) :
    ℕ → Matrix (Fin m) (Fin m) ℂ
  | 0 => 1
  | ν + 1 => fun i s ↦
      ((Tα.coeff 0) * ((ν + 1 : ℕ) : ℂ))⁻¹ *
        ((∑ j : Fin m, ∑ a ∈ Finset.range (ν + 1),
            (Bα i j).coeff a * fundSolCoeff Tα Bα (ν - a) j s) -
          ∑ k ∈ Finset.range ν,
            Tα.coeff (k + 1) * (((ν - k : ℕ) : ℂ) * fundSolCoeff Tα Bα (ν - k) i s))

lemma exists_formal_fundSolMatrix {m : ℕ}
    (Tα : Polynomial ℂ) (Bα : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (hT0 : Tα.coeff 0 ≠ 0) :
    ∃ Y : Matrix (Fin m) (Fin m) (PowerSeries ℂ),
      (∀ i s, PowerSeries.constantCoeff (Y i s) = (1 : Matrix (Fin m) (Fin m) ℂ) i s) ∧
      (∀ i s, (Tα : PowerSeries ℂ) * PowerSeries.derivative (Y i s) =
        ∑ j : Fin m, (Bα i j : PowerSeries ℂ) * Y j s) := by
  let Y : Matrix (Fin m) (Fin m) (PowerSeries ℂ) :=
    fun i s ↦ PowerSeries.mk fun ν ↦ fundSolCoeff Tα Bα ν i s
  refine ⟨Y, fun i s ↦ by simp [Y, fundSolCoeff], fun i s ↦ ?_⟩
  ext ν
  rw [PowerSeries.coeff_mul, map_sum]
  simp only [PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_derivative,
    PowerSeries.coeff_mk, Y]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
    Tα.coeff a * (fundSolCoeff Tα Bα (b + 1) i s * ((b : ℂ) + 1)))]
  have hsplit : ∑ k ∈ Finset.range (ν + 1),
      Tα.coeff k * (fundSolCoeff Tα Bα (ν - k + 1) i s * (((ν - k : ℕ) : ℂ) + 1)) =
      Tα.coeff 0 * (fundSolCoeff Tα Bα (ν + 1) i s * ((ν + 1 : ℕ) : ℂ)) +
      ∑ k ∈ Finset.range ν,
        Tα.coeff (k + 1) * (((ν - k : ℕ) : ℂ) * fundSolCoeff Tα Bα (ν - k) i s) := by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · push_cast; simp
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < ν := Finset.mem_range.mp hk
      have hsub : ν - (k + 1) + 1 = ν - k := by omega
      have hcast : (((ν - (k + 1) : ℕ) : ℂ) + 1) = ((ν - k : ℕ) : ℂ) := by
        exact_mod_cast hsub
      rw [hsub, hcast]
      ring
  rw [hsplit]
  have hden : Tα.coeff 0 * ((ν + 1 : ℕ) : ℂ) ≠ 0 :=
    mul_ne_zero hT0 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero ν))
  have hterm0 : Tα.coeff 0 * (fundSolCoeff Tα Bα (ν + 1) i s * ((ν + 1 : ℕ) : ℂ)) =
      (∑ j : Fin m, ∑ a ∈ Finset.range (ν + 1),
        (Bα i j).coeff a * fundSolCoeff Tα Bα (ν - a) j s) -
      ∑ k ∈ Finset.range ν,
        Tα.coeff (k + 1) * (((ν - k : ℕ) : ℂ) * fundSolCoeff Tα Bα (ν - k) i s) := by
    have hmul : Tα.coeff 0 * (fundSolCoeff Tα Bα (ν + 1) i s * ((ν + 1 : ℕ) : ℂ)) =
        (Tα.coeff 0 * ((ν + 1 : ℕ) : ℂ)) * fundSolCoeff Tα Bα (ν + 1) i s := by ring
    rw [hmul, fundSolCoeff, mul_inv_cancel_left₀ hden]
  rw [hterm0, sub_add_cancel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (Bα i j).coeff a * fundSolCoeff Tα Bα b j s) ν).symm

/-! ### Finite-Dimensional Ratio Degree Bound and Power-Series Order Bound -/

/-- Any rational function in `RatFunc ℂ` expressible as a ratio $g_1 / g_2$ of elements of a fixed
finite-dimensional $\mathbb{C}$-subspace $\mathcal{H} \subseteq \mathbb{C}\llbracket X \rrbracket$
has numerator and denominator degrees bounded by a constant depending only on $\mathcal{H}$. -/
lemma exists_ratio_degree_bound
    (ℋ : Submodule ℂ (PowerSeries ℂ)) [FiniteDimensional ℂ ℋ] :
    ∃ D : ℕ, ∀ (g₁ g₂ : PowerSeries ℂ) (q : RatFunc ℂ),
      g₁ ∈ ℋ → g₂ ∈ ℋ → g₂ ≠ 0 →
      algebraMap (RatFunc ℂ) ℂ⸨X⸩ q * (g₂ : ℂ⸨X⸩) = (g₁ : ℂ⸨X⸩) →
      ∃ a b : Polynomial ℂ, b ≠ 0 ∧ a.natDegree ≤ D ∧ b.natDegree ≤ D ∧
        q = algebraMap (Polynomial ℂ) (RatFunc ℂ) a / algebraMap (Polynomial ℂ) (RatFunc ℂ) b := by
  classical
  let N := Module.finrank ℂ ℋ
  let bH : Module.Basis (Fin N) ℂ ℋ := Module.finBasisOfFinrankEq ℂ ℋ rfl
  let φ : Fin N → ℂ⸨X⸩ := fun k ↦ ((bH k : PowerSeries ℂ) : ℂ⸨X⸩)
  -- Pick a `RatFunc ℂ`-basis of `span_{RatFunc ℂ} (range φ)` inside `range φ`.
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent (RatFunc ℂ) (Set.range φ)
  have hs_fin : s.Finite := (Set.finite_range φ).subset hs_sub
  let sFin : Finset ℂ⸨X⸩ := hs_fin.toFinset
  have hmem_span : ∀ k : Fin N, φ k ∈ Submodule.span (RatFunc ℂ) (sFin : Set ℂ⸨X⸩) := by
    intro k
    have h1 : φ k ∈ Submodule.span (RatFunc ℂ) (Set.range φ) := Submodule.subset_span ⟨k, rfl⟩
    rw [← hs_span] at h1
    simpa [sFin] using h1
  -- Express each `φ k` as a `RatFunc ℂ`-linear combination of `sFin`.
  have hex_comb : ∀ k : Fin N, ∃ r : sFin → RatFunc ℂ,
      φ k = ∑ u : sFin, algebraMap (RatFunc ℂ) ℂ⸨X⸩ (r u) * (u : ℂ⸨X⸩) := by
    intro k
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_iff_linearCombination (RatFunc ℂ) (sFin : Set ℂ⸨X⸩)
      (φ k)).mp (hmem_span k)
    refine ⟨fun u ↦ c u, ?_⟩
    rw [← hc, Finsupp.linearCombination_apply]
    simp [Finsupp.sum_fintype, Algebra.smul_def]
  choose r hr using hex_comb
  -- Clear denominators of all `r k u` (`k : Fin N`, `u : sFin`) simultaneously.
  have hfrac : ∀ (k : Fin N) (u : sFin), ∃ num den : Polynomial ℂ, den ≠ 0 ∧
      r k u = algebraMap (Polynomial ℂ) (RatFunc ℂ) num /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) den := fun k u ↦ by
    obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) (r k u)
    refine ⟨num, den.1, nonZeroDivisors.ne_zero den.2, ?_⟩
    have hden0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) den.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr
        (nonZeroDivisors.ne_zero den.2)
    exact eq_div_of_mul_eq hden0 hden
  choose num den hden_ne hr_eq using hfrac
  let Pden : Polynomial ℂ := ∏ k : Fin N, ∏ u : sFin, den k u
  have hPden_ne : Pden ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Finset.prod_ne_zero_iff.mpr fun u _ ↦ hden_ne k u
  have hdvd : ∀ (k : Fin N) (u : sFin), den k u ∣ Pden := fun k u ↦
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ u)).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
  let R : Fin N → sFin → Polynomial ℂ := fun k u ↦ num k u * (Pden / den k u)
  have hR_eq : ∀ (k : Fin N) (u : sFin),
      algebraMap (Polynomial ℂ) (RatFunc ℂ) Pden * r k u =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (R k u) := by
    intro k u
    rw [hr_eq k u]
    have hmul : den k u * (Pden / den k u) = Pden :=
      EuclideanDomain.mul_div_cancel' (hden_ne k u) (hdvd k u)
    have hden0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (den k u) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr (hden_ne k u)
    rw [mul_div_assoc', div_eq_iff hden0]
    simp only [R, ← map_mul]
    congr 1
    calc Pden * num k u = (den k u * (Pden / den k u)) * num k u := by rw [hmul]
      _ = num k u * (Pden / den k u) * den k u := by ring
  let D : ℕ := Finset.univ.sup fun p : Fin N × sFin ↦ (R p.1 p.2).natDegree
  refine ⟨D, fun g₁ g₂ q hg₁ hg₂ hg₂0 hq ↦ ?_⟩
  let c₁ : Fin N → ℂ := fun k ↦ bH.repr ⟨g₁, hg₁⟩ k
  let c₂ : Fin N → ℂ := fun k ↦ bH.repr ⟨g₂, hg₂⟩ k
  have hg₁_eq : (g₁ : ℂ⸨X⸩) = ∑ k : Fin N, HahnSeries.C (c₁ k) * φ k := by
    have hs := congr_arg (fun x : ℋ ↦ ((x : PowerSeries ℂ) : ℂ⸨X⸩)) (bH.sum_repr ⟨g₁, hg₁⟩)
    rw [← hs]
    simp only [Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((c₁ k • (bH k : PowerSeries ℂ) : PowerSeries ℂ) : ℂ⸨X⸩) = HahnSeries.C (c₁ k) * φ k
    rw [PowerSeries.coe_smul, HahnSeries.C_mul_eq_smul]
  have hg₂_eq : (g₂ : ℂ⸨X⸩) = ∑ k : Fin N, HahnSeries.C (c₂ k) * φ k := by
    have hs := congr_arg (fun x : ℋ ↦ ((x : PowerSeries ℂ) : ℂ⸨X⸩)) (bH.sum_repr ⟨g₂, hg₂⟩)
    rw [← hs]
    simp only [Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((c₂ k • (bH k : PowerSeries ℂ) : PowerSeries ℂ) : ℂ⸨X⸩) = HahnSeries.C (c₂ k) * φ k
    rw [PowerSeries.coe_smul, HahnSeries.C_mul_eq_smul]
  let A : sFin → Polynomial ℂ := fun u ↦ ∑ k : Fin N, Polynomial.C (c₁ k) * R k u
  let B : sFin → Polynomial ℂ := fun u ↦ ∑ k : Fin N, Polynomial.C (c₂ k) * R k u
  have hdegA : ∀ u : sFin, (A u).natDegree ≤ D := by
    intro u
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
    exact Polynomial.natDegree_C_mul_le _ _ |>.trans
      (Finset.le_sup (f := fun p : Fin N × sFin ↦ (R p.1 p.2).natDegree) (Finset.mem_univ (k, u)))
  have hdegB : ∀ u : sFin, (B u).natDegree ≤ D := by
    intro u
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
    exact Polynomial.natDegree_C_mul_le _ _ |>.trans
      (Finset.le_sup (f := fun p : Fin N × sFin ↦ (R p.1 p.2).natDegree) (Finset.mem_univ (k, u)))
  have hC_map : ∀ z : ℂ, algebraMap (RatFunc ℂ) ℂ⸨X⸩
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C z)) = HahnSeries.C z := by
    intro z
    rw [← IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) ℂ⸨X⸩,
      Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, PowerSeries.coe_C]
  have hPden_g₁ : algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Pden) *
      (g₁ : ℂ⸨X⸩) =
      ∑ u : sFin, algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) (A u)) *
        (u : ℂ⸨X⸩) := by
    rw [hg₁_eq, Finset.mul_sum]
    calc ∑ k : Fin N, algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Pden) *
          (HahnSeries.C (c₁ k) * φ k)
      _ = ∑ k : Fin N, ∑ u : sFin,
            algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ)
              (Polynomial.C (c₁ k) * R k u)) * (u : ℂ⸨X⸩) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hr k, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [map_mul, map_mul, hC_map, ← hR_eq k u, map_mul]
          ring
      _ = ∑ u : sFin, algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) (A u)) *
            (u : ℂ⸨X⸩) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [A, map_sum, Finset.sum_mul]
  have hPden_g₂ : algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Pden) *
      (g₂ : ℂ⸨X⸩) =
      ∑ u : sFin, algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) (B u)) *
        (u : ℂ⸨X⸩) := by
    rw [hg₂_eq, Finset.mul_sum]
    calc ∑ k : Fin N, algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Pden) *
          (HahnSeries.C (c₂ k) * φ k)
      _ = ∑ k : Fin N, ∑ u : sFin,
            algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ)
              (Polynomial.C (c₂ k) * R k u)) * (u : ℂ⸨X⸩) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hr k, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [map_mul, map_mul, hC_map, ← hR_eq k u, map_mul]
          ring
      _ = ∑ u : sFin, algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) (B u)) *
            (u : ℂ⸨X⸩) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [B, map_sum, Finset.sum_mul]
  -- Deduce `q * B u = A u` for every `u : sFin` by `RatFunc ℂ`-linear independence of `s`.
  have hrel : ∑ u : sFin, (q * algebraMap (Polynomial ℂ) (RatFunc ℂ) (B u) -
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (A u)) • (u : ℂ⸨X⸩) = 0 := by
    have hmul : algebraMap (RatFunc ℂ) ℂ⸨X⸩ q *
        (algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Pden) *
          (g₂ : ℂ⸨X⸩)) =
        algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Pden) *
          (g₁ : ℂ⸨X⸩) := by
      rw [← hq]
      ring
    rw [hPden_g₁, hPden_g₂, Finset.mul_sum] at hmul
    have hsub : ∑ u : sFin, (algebraMap (RatFunc ℂ) ℂ⸨X⸩ q *
        (algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) (B u)) * (u : ℂ⸨X⸩)) -
        algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) (A u)) *
          (u : ℂ⸨X⸩)) = 0 := by
      rw [Finset.sum_sub_distrib, hmul, sub_self]
    refine Eq.trans ?_ hsub
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Algebra.smul_def, map_sub, map_mul]
    ring
  have hli_sFin : LinearIndependent (RatFunc ℂ) (fun u : sFin ↦ (u : ℂ⸨X⸩)) := by
    let ι : sFin → s := fun u ↦ ⟨u.1, hs_fin.mem_toFinset.mp u.2⟩
    exact hs_li.comp ι fun u v huv ↦ Subtype.ext (congr_arg (Subtype.val : s → ℂ⸨X⸩) huv)
  have hcoeff0 := Fintype.linearIndependent_iff.mp hli_sFin _ hrel
  -- At least one `B u` is nonzero since `Pden * g₂ ≠ 0`.
  have hB_ne : ∃ u : sFin, B u ≠ 0 := by
    by_contra! hAll
    have h0 : algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Pden) *
        (g₂ : ℂ⸨X⸩) = 0 := by
      rw [hPden_g₂]
      simp [hAll]
    rcases mul_eq_zero.mp h0 with hP0 | hg0
    · have hP0' : algebraMap (Polynomial ℂ) (RatFunc ℂ) Pden = 0 :=
        (RingHom.injective (algebraMap (RatFunc ℂ) ℂ⸨X⸩)) (by simpa using hP0)
      exact hPden_ne ((IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)) (by simpa using hP0'))
    · exact hg₂0
        ((map_eq_zero_iff (HahnSeries.ofPowerSeries ℤ ℂ) HahnSeries.ofPowerSeries_injective).mp hg0)
  obtain ⟨u₀, hu₀⟩ := hB_ne
  refine ⟨A u₀, B u₀, hu₀, hdegA u₀, hdegB u₀, ?_⟩
  have hB0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (B u₀) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hu₀
  exact eq_div_of_mul_eq hB0 (sub_eq_zero.mp (hcoeff0 u₀))

/-- In any finite-dimensional $\mathbb{C}$-subspace $\mathcal{W} \subseteq \mathbb{C}\llbracket X
\rrbracket$, the vanishing order at $0$ of nonzero elements is uniformly bounded. -/
lemma exists_order_lt_of_finiteDimensional
    (𝒲 : Submodule ℂ (PowerSeries ℂ)) [FiniteDimensional ℂ 𝒲] :
    ∃ C : ℕ, ∀ g ∈ 𝒲, g ≠ 0 → PowerSeries.order g < C := by
  classical
  let W_ord : ℕ → Submodule ℂ 𝒲 := fun N ↦
    { carrier := {x : 𝒲 | ∀ i < N, PowerSeries.coeff i (x : PowerSeries ℂ) = 0}
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      zero_mem' := fun i _ ↦ by simp
      smul_mem' := fun c x hx i hi ↦ by simp [hx i hi] }
  have hanti : ∀ N, W_ord (N + 1) ≤ W_ord N := fun N x hx i hi ↦
    hx i (Nat.lt_succ_of_lt hi)
  have hdim_anti : ∀ N, Module.finrank ℂ (W_ord (N + 1)) ≤ Module.finrank ℂ (W_ord N) := fun N ↦
    Submodule.finrank_mono (hanti N)
  have hzero : ∃ C : ℕ, Module.finrank ℂ (W_ord C) = 0 := by
    by_contra! hpos
    -- A non-increasing sequence of positive natural numbers attains a minimum at some `N₀`.
    have hex : ∃ m, ∃ N, Module.finrank ℂ (W_ord N) = m := ⟨_, 0, rfl⟩
    set m₀ := Nat.find hex
    obtain ⟨N₀, hN₀⟩ := Nat.find_spec hex
    change Module.finrank ℂ (W_ord N₀) = m₀ at hN₀
    have hge : ∀ N ≥ N₀, Module.finrank ℂ (W_ord N) = m₀ := by
      intro N hN
      have hle : Module.finrank ℂ (W_ord N) ≤ m₀ := by
        rw [← hN₀]
        induction hN with
        | refl => exact le_rfl
        | step _ ih => exact (hdim_anti _).trans ih
      have hge' : m₀ ≤ Module.finrank ℂ (W_ord N) := Nat.find_min' hex ⟨N, rfl⟩
      omega
    have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero (hN₀ ▸ hpos N₀)
    have hnt : Nontrivial (W_ord N₀) := Module.nontrivial_of_finrank_pos (hN₀.symm ▸ hm₀_pos)
    obtain ⟨x, hx0⟩ := exists_ne (0 : W_ord N₀)
    have hall : ∀ N ≥ N₀, x.1 ∈ W_ord N := by
      intro N hN
      have hsub : W_ord N ≤ W_ord N₀ := by
        induction hN with
        | refl => exact le_rfl
        | step _ ih => exact (hanti _).trans ih
      have heq : W_ord N = W_ord N₀ :=
        Submodule.eq_of_le_of_finrank_eq hsub (by rw [hge N hN, hN₀])
      rw [heq]
      exact x.2
    have hx_val0 : (x.1 : PowerSeries ℂ) = 0 := by
      ext i
      have hi_mem := hall (max N₀ (i + 1)) (le_max_left _ _)
      exact hi_mem i (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _))
    exact hx0 (Subtype.ext (Subtype.ext hx_val0))
  obtain ⟨C, hC⟩ := hzero
  refine ⟨C, fun g hg hg0 ↦ ?_⟩
  by_contra hge
  push Not at hge
  have hmem : (⟨g, hg⟩ : 𝒲) ∈ W_ord C := fun i hi ↦
    PowerSeries.coeff_of_lt_order i (lt_of_lt_of_le (by exact_mod_cast hi) hge)
  have hbot : W_ord C = ⊥ := Submodule.finrank_eq_zero.mp hC
  rw [hbot, Submodule.mem_bot] at hmem
  exact hg0 (congr_arg Subtype.val hmem)

/-! ### Shift Equivalence and Polynomial/PowerSeries Helpers -/

/-- Ring automorphism of `Polynomial ℂ` shifting the indeterminate by `α` (`X ↦ X + α`). -/
noncomputable def shiftPolyEquiv (α : ℂ) : Polynomial ℂ ≃+* Polynomial ℂ where
  toFun p := p.comp (Polynomial.X + Polynomial.C α)
  invFun p := p.comp (Polynomial.X + Polynomial.C (-α))
  left_inv p := by
    dsimp only
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero, Polynomial.comp_X]
  right_inv p := by
    dsimp only
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero, Polynomial.comp_X]
  map_mul' p q := Polynomial.mul_comp p q _
  map_add' _ _ := Polynomial.add_comp

@[simp]
lemma shiftPolyEquiv_natDegree (α : ℂ) (p : Polynomial ℂ) :
    (shiftPolyEquiv α p).natDegree = p.natDegree := by
  change (p.comp (Polynomial.X + Polynomial.C α)).natDegree = p.natDegree
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

@[simp]
lemma shiftPolyEquiv_derivative (α : ℂ) (p : Polynomial ℂ) :
    (shiftPolyEquiv α p).derivative = shiftPolyEquiv α p.derivative := by
  change (p.comp (Polynomial.X + Polynomial.C α)).derivative =
    p.derivative.comp (Polynomial.X + Polynomial.C α)
  rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, one_mul]

@[simp]
lemma shiftPolyEquiv_coeff_zero (α : ℂ) (p : Polynomial ℂ) :
    (shiftPolyEquiv α p).coeff 0 = p.eval α := by
  change (p.comp (Polynomial.X + Polynomial.C α)).coeff 0 = p.eval α
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, zero_add]

/-- Field automorphism of `RatFunc ℂ` induced by shifting the indeterminate by `α`. -/
noncomputable def shiftRatEquiv (α : ℂ) : RatFunc ℂ ≃+* RatFunc ℂ :=
  IsFractionRing.ringEquivOfRingEquiv (shiftPolyEquiv α)

@[simp]
lemma shiftRatEquiv_algebraMap (α : ℂ) (p : Polynomial ℂ) :
    shiftRatEquiv α (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftPolyEquiv α p) := by
  simp [shiftRatEquiv]

lemma order_coe_poly_le_natDegree {p : Polynomial ℂ} (hp : p ≠ 0) :
    PowerSeries.order (p : PowerSeries ℂ) ≤ p.natDegree := by
  refine PowerSeries.order_le p.natDegree ?_
  rw [Polynomial.coeff_coe]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp

private lemma le_order_sub_of_derivative {f : PowerSeries ℂ} {L : ℕ}
    (h : (L : ℕ∞) ≤ PowerSeries.order f) :
    ((L - 1 : ℕ) : ℕ∞) ≤ PowerSeries.order (PowerSeries.derivative f) := by
  rw [PowerSeries.le_order_iff] at h ⊢
  intro i hi
  rw [PowerSeries.coeff_derivative]
  have hi' : (i + 1 : ℕ) < L := by
    have hi_nat : i < L - 1 := by exact_mod_cast hi
    omega
  rw [h (i + 1) (by exact_mod_cast hi'), zero_mul]

private lemma diffChain_powerSeries_eq {m : ℕ}
    (T : Polynomial ℂ) (B : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (f : Fin m → PowerSeries ℂ)
    (hode : ∀ i, (T : PowerSeries ℂ) * PowerSeries.derivative (f i) =
      ∑ j, (B i j : PowerSeries ℂ) * f j)
    (P₀ : Fin m → Polynomial ℂ) (k : ℕ) :
    ∑ j : Fin m, (diffChain T B P₀ (k + 1) j : PowerSeries ℂ) * f j =
      (T : PowerSeries ℂ) * PowerSeries.derivative
        (∑ j : Fin m, (diffChain T B P₀ k j : PowerSeries ℂ) * f j) := by
  have hcoe_sum : ∀ (g : Fin m → Polynomial ℂ),
      ((∑ i : Fin m, g i : Polynomial ℂ) : PowerSeries ℂ) =
        ∑ i : Fin m, (g i : PowerSeries ℂ) := fun g ↦
    map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) g Finset.univ
  rw [map_sum, Finset.mul_sum]
  calc ∑ j : Fin m, (diffChain T B P₀ (k + 1) j : PowerSeries ℂ) * f j
    _ = ∑ j : Fin m, ((T : PowerSeries ℂ) * PowerSeries.derivative (diffChain T B P₀ k j : ℂ⟦X⟧)) *
          f j +
        ∑ j : Fin m, (∑ i : Fin m, (diffChain T B P₀ k i : ℂ⟦X⟧) * (B i j : ℂ⟦X⟧)) * f j := by
        simp_rw [diffChain_succ, Polynomial.coe_add, Polynomial.coe_mul, hcoe_sum,
          Polynomial.coe_mul, PowerSeries.derivative_coe, add_mul, Finset.sum_add_distrib]
    _ = ∑ i : Fin m, (T : PowerSeries ℂ) *
          (PowerSeries.derivative (diffChain T B P₀ k i : ℂ⟦X⟧) * f i) +
        ∑ i : Fin m, (diffChain T B P₀ k i : ℂ⟦X⟧) *
          ((T : PowerSeries ℂ) * PowerSeries.derivative (f i)) := by
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
        · simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hode i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin m, (T : PowerSeries ℂ) *
          PowerSeries.derivative ((diffChain T B P₀ k i : ℂ⟦X⟧) * f i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul]
        ring

lemma le_order_diffChain_form {m : ℕ}
    (T : Polynomial ℂ) (B : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (f : Fin m → PowerSeries ℂ)
    (hode : ∀ i, (T : PowerSeries ℂ) * PowerSeries.derivative (f i) =
      ∑ j, (B i j : PowerSeries ℂ) * f j)
    (P₀ : Fin m → Polynomial ℂ) {L : ℕ}
    (hL : (L : ℕ∞) ≤ PowerSeries.order (∑ j, (P₀ j : PowerSeries ℂ) * f j)) (k : ℕ) :
    ((L - k : ℕ) : ℕ∞) ≤
      PowerSeries.order (∑ j, (diffChain T B P₀ k j : PowerSeries ℂ) * f j) := by
  induction k with
  | zero => simpa using hL
  | succ k ih =>
    rw [diffChain_powerSeries_eq T B f hode P₀ k]
    have h1 := le_order_sub_of_derivative ih
    have hsub : L - (k + 1) = L - k - 1 := by omega
    rw [hsub]
    calc ((L - k - 1 : ℕ) : ℕ∞)
      _ = 0 + ((L - k - 1 : ℕ) : ℕ∞) := (zero_add _).symm
      _ ≤ PowerSeries.order (T : PowerSeries ℂ) +
            PowerSeries.order (PowerSeries.derivative
              (∑ j, (diffChain T B P₀ k j : PowerSeries ℂ) * f j)) :=
          add_le_add zero_le h1
      _ ≤ PowerSeries.order ((T : PowerSeries ℂ) * PowerSeries.derivative
            (∑ j, (diffChain T B P₀ k j : PowerSeries ℂ) * f j)) :=
          PowerSeries.le_order_mul _ _

/-- The first $\rho = \dim_{\mathbb{C}(z)} \mathrm{span}\{P_k : k \in \mathbb{N}\}$ vectors of
`diffChain` are linearly independent over `RatFunc ℂ` and span the entire chain. -/
lemma diffChain_first_rank_basis {m : ℕ}
    (T : Polynomial ℂ) (B : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (P₀ : Fin m → Polynomial ℂ) (hP₀ : P₀ ≠ 0) :
    let v : ℕ → Fin m → RatFunc ℂ :=
      fun k j ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) (diffChain T B P₀ k j)
    let V := Submodule.span (RatFunc ℂ) (Set.range v)
    let ρ := Module.finrank (RatFunc ℂ) V
    1 ≤ ρ ∧ ρ ≤ m ∧
      LinearIndependent (RatFunc ℂ) (fun k : Fin ρ ↦ v k) ∧
      ∀ k : ℕ, v k ∈ Submodule.span (RatFunc ℂ) (Set.range (fun a : Fin ρ ↦ v a)) := by
  classical
  intro v V ρ
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) (RatFunc ℂ)) :=
    IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
  -- Find the largest `ρ₀ ≤ m` such that `v 0, ..., v (ρ₀ - 1)` are linearly independent.
  have hli1 : LinearIndependent (RatFunc ℂ) (fun a : Fin 1 ↦ v a) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    fin_cases a
    have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hP₀
      funext j
      exact hinj (by simpa [v] using congr_fun h0 j)
    simpa using (smul_eq_zero.mp (by simpa using hg)).resolve_right hv0
  have hnot_succ : ¬ LinearIndependent (RatFunc ℂ) (fun a : Fin (m + 1) ↦ v a) := by
    intro hli
    have hcard := LinearIndependent.fintype_card_le_finrank hli
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at hcard
    omega
  have hex_dep : ∃ k : ℕ, ¬ LinearIndependent (RatFunc ℂ) (fun a : Fin (k + 1) ↦ v a) :=
    ⟨m, hnot_succ⟩
  let ρ₀ := Nat.find hex_dep
  have hρ₀_pos : 1 ≤ ρ₀ := by
    by_contra h0
    have h0' : Nat.find hex_dep = 0 := by omega
    have hspec := Nat.find_spec hex_dep
    rw [h0'] at hspec
    exact hspec hli1
  have hρ₀_le : ρ₀ ≤ m := Nat.find_min' hex_dep hnot_succ
  have hli_ρ₀ : LinearIndependent (RatFunc ℂ) (fun a : Fin ρ₀ ↦ v a) := by
    have hlt : ρ₀ - 1 < ρ₀ := by omega
    have hmin := Nat.find_min hex_dep hlt
    push Not at hmin
    have heq : ρ₀ - 1 + 1 = ρ₀ := by omega
    exact heq ▸ hmin
  let U : Submodule (RatFunc ℂ) (Fin m → RatFunc ℂ) :=
    Submodule.span (RatFunc ℂ) (Set.range (fun a : Fin ρ₀ ↦ v a))
  have hv_ρ₀_mem : v ρ₀ ∈ U := by
    have hdep := Nat.find_spec hex_dep
    by_contra hnot
    apply hdep
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_last : g (Fin.last ρ₀) = 0 := by
      by_contra hne
      apply hnot
      have hsplit : ∑ a : Fin (ρ₀ + 1), g a • v a =
          (∑ a : Fin ρ₀, g a.castSucc • v a) + g (Fin.last ρ₀) • v ρ₀ := by
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hsplit] at hg
      have heq : v ρ₀ = ∑ a : Fin ρ₀, (-(g (Fin.last ρ₀))⁻¹ * g a.castSucc) • v a := by
        have h1 : g (Fin.last ρ₀) • v ρ₀ = - ∑ a : Fin ρ₀, g a.castSucc • v a :=
          eq_neg_of_add_eq_zero_right hg
        calc v ρ₀ = (g (Fin.last ρ₀))⁻¹ • (g (Fin.last ρ₀) • v ρ₀) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (g (Fin.last ρ₀))⁻¹ • (- ∑ a : Fin ρ₀, g a.castSucc • v a) := by rw [h1]
          _ = ∑ a : Fin ρ₀, (-(g (Fin.last ρ₀))⁻¹ * g a.castSucc) • v a := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [smul_smul, neg_mul, neg_smul]
      rw [heq]
      exact U.sum_mem fun a _ ↦ U.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩)
    have hsum0 : ∑ a : Fin ρ₀, g a.castSucc • v a = 0 := by
      rw [Fin.sum_univ_castSucc, hg_last, zero_smul, add_zero] at hg
      exact hg
    have hall := Fintype.linearIndependent_iff.mp hli_ρ₀ (fun a ↦ g a.castSucc) hsum0
    intro a
    refine Fin.lastCases hg_last (fun b ↦ hall b) a
  -- Show `∀ k, v k ∈ U` by induction on `k`, clearing denominators and applying polynomial `D_vec`.
  have hv_all_mem : ∀ k : ℕ, v k ∈ U := by
    intro k
    induction k with
    | zero =>
      exact Submodule.subset_span ⟨⟨0, hρ₀_pos⟩, rfl⟩
    | succ k ih =>
      -- Express `v k` as a `RatFunc ℂ`-linear combination over `Fin ρ₀`.
      have hcomb : ∃ r : Fin ρ₀ → RatFunc ℂ, v k = ∑ a : Fin ρ₀, r a • v a := by
        obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ih
        refine ⟨fun a ↦ c a, ?_⟩
        rw [← hc, Finsupp.sum_fintype c (fun a x ↦ x • v a) (fun _ ↦ zero_smul _ _)]
      obtain ⟨r, hr⟩ := hcomb
      have hfrac : ∀ a : Fin ρ₀, ∃ num den : Polynomial ℂ, den ≠ 0 ∧
          r a = algebraMap (Polynomial ℂ) (RatFunc ℂ) num /
            algebraMap (Polynomial ℂ) (RatFunc ℂ) den := fun a ↦ by
        obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) (r a)
        refine ⟨num, den.1, nonZeroDivisors.ne_zero den.2, ?_⟩
        exact eq_div_of_mul_eq ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero den.2)) hden
      choose num den hden_ne hr_eq using hfrac
      let Q : Polynomial ℂ := ∏ a : Fin ρ₀, den a
      have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ hden_ne a
      let C : Fin ρ₀ → Polynomial ℂ := fun a ↦ num a * (Q / den a)
      have hQC : ∀ a : Fin ρ₀, algebraMap (Polynomial ℂ) (RatFunc ℂ) Q * r a =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (C a) := by
        intro a
        rw [hr_eq a]
        have hdvd : den a ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
        have hmul : den a * (Q / den a) = Q := EuclideanDomain.mul_div_cancel' (hden_ne a) hdvd
        rw [mul_div_assoc', div_eq_iff ((map_ne_zero_iff _ hinj).mpr (hden_ne a))]
        simp only [C, ← map_mul]
        congr 1
        calc Q * num a = (den a * (Q / den a)) * num a := by rw [hmul]
          _ = num a * (Q / den a) * den a := by ring
      have hpoly_eq : ∀ j : Fin m, Q * diffChain T B P₀ k j =
          ∑ a : Fin ρ₀, C a * diffChain T B P₀ a j := by
        intro j
        apply hinj
        have h1 := congr_arg (fun x : RatFunc ℂ ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) Q * x)
          (congr_fun hr j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, v] at h1
        rw [map_mul, h1, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← mul_assoc, hQC a, ← map_mul]
      -- Apply `D_vec` to both sides of `hpoly_eq`.
      have hD_eq : ∀ j : Fin m,
          (T * Q.derivative) * diffChain T B P₀ k j + Q * diffChain T B P₀ (k + 1) j =
          ∑ a : Fin ρ₀, ((T * (C a).derivative) * diffChain T B P₀ a j +
            C a * diffChain T B P₀ (a.1 + 1) j) := by
        intro j
        have hderiv := congr_arg Polynomial.derivative (hpoly_eq j)
        rw [Polynomial.derivative_mul, map_sum] at hderiv
        have hmul_T : T * (Q.derivative * diffChain T B P₀ k j +
            Q * (diffChain T B P₀ k j).derivative) =
            T * ∑ a : Fin ρ₀, ((C a).derivative * diffChain T B P₀ a j +
              C a * (diffChain T B P₀ a j).derivative) := by
          rw [hderiv]
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ Polynomial.derivative_mul
        have hBsum : ∑ i : Fin m, (Q * diffChain T B P₀ k i) * B i j =
            ∑ i : Fin m, (∑ a : Fin ρ₀, C a * diffChain T B P₀ a i) * B i j :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hpoly_eq i]
        have hcomb_eq := congr_arg₂ (· + ·) hmul_T hBsum
        simp only [diffChain_succ, mul_add]
        calc T * Q.derivative * diffChain T B P₀ k j +
              (Q * (T * (diffChain T B P₀ k j).derivative) +
                Q * ∑ i : Fin m, diffChain T B P₀ k i * B i j)
          _ = T * (Q.derivative * diffChain T B P₀ k j +
                Q * (diffChain T B P₀ k j).derivative) +
              ∑ i : Fin m, (Q * diffChain T B P₀ k i) * B i j := by
              rw [Finset.mul_sum]
              have : ∑ i : Fin m, Q * (diffChain T B P₀ k i * B i j) =
                  ∑ i : Fin m, (Q * diffChain T B P₀ k i) * B i j :=
                Finset.sum_congr rfl fun i _ ↦ by ring
              rw [this]
              ring
          _ = T * ∑ a : Fin ρ₀, ((C a).derivative * diffChain T B P₀ a j +
                C a * (diffChain T B P₀ a j).derivative) +
              ∑ i : Fin m, (∑ a : Fin ρ₀, C a * diffChain T B P₀ a i) * B i j := hcomb_eq
          _ = ∑ a : Fin ρ₀, (T * (C a).derivative * diffChain T B P₀ a j +
                (C a * (T * (diffChain T B P₀ a j).derivative) +
                  C a * ∑ i : Fin m, diffChain T B P₀ a i * B i j)) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                (f := fun i a ↦ C a * diffChain T B P₀ a i * B i j), ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have : ∑ i : Fin m, C a * diffChain T B P₀ a i * B i j =
                  ∑ i : Fin m, C a * (diffChain T B P₀ a i * B i j) :=
                Finset.sum_congr rfl fun i _ ↦ by ring
              rw [this]
              ring
      have hQ_rat : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr hQ_ne
      have hvec : (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q) • v (k + 1) =
          (∑ a : Fin ρ₀,
            ((algebraMap (Polynomial ℂ) (RatFunc ℂ) (T * (C a).derivative)) • v a +
             (algebraMap (Polynomial ℂ) (RatFunc ℂ) (C a)) • v (a.1 + 1))) -
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) (T * Q.derivative)) • v k := by
        ext j
        have hj := congr_arg (algebraMap (Polynomial ℂ) (RatFunc ℂ)) (hD_eq j)
        simp only [map_add, map_mul, map_sum, Finset.sum_apply, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, v] at hj ⊢
        exact eq_sub_of_add_eq' hj
      have hrhs_mem : (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q) • v (k + 1) ∈ U := by
        rw [hvec]
        refine U.sub_mem (U.sum_mem fun a _ ↦ U.add_mem
          (U.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩))
          (U.smul_mem _ ?_)) (U.smul_mem _ ih)
        by_cases ha : a.1 + 1 < ρ₀
        · exact Submodule.subset_span ⟨⟨a.1 + 1, ha⟩, rfl⟩
        · have heq : a.1 + 1 = ρ₀ := by omega
          rw [heq]
          exact hv_ρ₀_mem
      have hv_eq : v (k + 1) = (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q)⁻¹ •
          ((algebraMap (Polynomial ℂ) (RatFunc ℂ) Q) • v (k + 1)) := by
        rw [smul_smul, inv_mul_cancel₀ hQ_rat, one_smul]
      rw [hv_eq]
      exact U.smul_mem _ hrhs_mem
  have hVU : V = U := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hv_all_mem k
    · exact Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨a.1, rfl⟩)
  have hρ_eq : ρ = ρ₀ := by
    change Module.finrank (RatFunc ℂ) V = ρ₀
    rw [hVU, finrank_span_eq_card hli_ρ₀, Fintype.card_fin]
  refine ⟨hρ_eq ▸ hρ₀_pos, hρ_eq ▸ hρ₀_le, ?_, ?_⟩
  · have h : ∀ r : ℕ, r = ρ₀ → LinearIndependent (RatFunc ℂ) (fun k : Fin r ↦ v k) := by
      rintro _ rfl; exact hli_ρ₀
    exact h ρ hρ_eq
  · have h : ∀ r : ℕ, r = ρ₀ →
        ∀ k : ℕ, v k ∈ Submodule.span (RatFunc ℂ) (Set.range (fun a : Fin r ↦ v a)) := by
      rintro _ rfl; exact hv_all_mem
    exact h ρ hρ_eq

end SiegelShidlovsky
