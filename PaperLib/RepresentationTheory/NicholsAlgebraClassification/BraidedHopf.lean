module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedCoproduct

/-!
# Graded Coproduct, Convolution Algebra, and Braided Antipode on YD Nichols Algebras

Homogeneous degree and bidegree coproduct decompositions on `YDNicholsAlgebra K G V`, the
convolution product `ydConvAlg` for linear maps `YDNicholsAlgebra K G V →ₗ[K] A`, and the braided
antipode `ydAntipode` with its equivariance, grading preservation, braided anti-multiplicativity,
and braided anti-comultiplicativity laws.

## Main declarations

- `NicholsAlgebra.degComp`, `NicholsAlgebra.isYDSubmodule_ydDegSpace`,
  `NicholsAlgebra.ydComul_degSpace_sum`, `NicholsAlgebra.degComp_zero_ydComul`,
  `NicholsAlgebra.degComp_right_zero_ydComul`.
- `NicholsAlgebra.ydConvAlg`, `NicholsAlgebra.ydUnitCounitAlg`, `NicholsAlgebra.ydConvAlg_assoc`,
  `NicholsAlgebra.ydConvAlg_unique`, `NicholsAlgebra.ydConvAlg_algHom_comp`.
- `NicholsAlgebra.ydAntipode`, `NicholsAlgebra.ydAntipode_conv_left`,
  `NicholsAlgebra.ydAntipode_conv_right`, `NicholsAlgebra.ydAntipode_single_one_smul`,
  `NicholsAlgebra.ydAntipode_ydNicholsMap`, `NicholsAlgebra.ydAntipode_mem_weightSpace`,
  `NicholsAlgebra.ydAntipode_mem_ydDegSpace`, `NicholsAlgebra.ydAntipode_mem_ydBidegSpace`,
  `NicholsAlgebra.ydAntipode_mul_of_mem_weightSpace`, `NicholsAlgebra.ydComul_ydAntipode`.

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §2–§3.
-/

public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne
  mem_weightSpace)

namespace NicholsAlgebra

open scoped YDNichols

/-! ### 1. Degree and Bidegree Coproduct Decompositions -/

section DegreeCoproduct

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]

variable (K G V) in
/-- Homogeneous `(i, j)`-degree projection on `B ⊗_c B`. -/
noncomputable def degComp (i j : ℕ) :
    BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) :=
  btMapLin (ydDegProj K G V i) (ydDegProj K G V j)

@[simp] theorem degComp_btmul (i j : ℕ) (a b : YDNicholsAlgebra K G V) :
    degComp K G V i j (BraidedTensor.btmul a b) =
      BraidedTensor.btmul (ydDegProj K G V i a) (ydDegProj K G V j b) := by rfl

private theorem ydDegProj_mul_eq (n : ℕ) (x y : YDNicholsAlgebra K G V) :
    ∃ sx sy : Finset ℕ, ydDegProj K G V n (x * y) =
      ∑ i ∈ sx, ∑ j ∈ sy, if i + j = n then ydDegProj K G V i x * ydDegProj K G V j y else 0 := by
  classical
  obtain ⟨sx, _, hx⟩ := exists_finset_sum_ydDegProj x
  obtain ⟨sy, _, hy⟩ := exists_finset_sum_ydDegProj y
  refine ⟨sx, sy, ?_⟩
  conv_lhs => rw [hx, hy]
  rw [yd_sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [yd_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [← h, ydDegProj_of_mem (mul_mem_ydDegSpace (ydDegProj_mem_ydDegSpace i x)
      (ydDegProj_mem_ydDegSpace j y))]
  · exact ydDegProj_of_mem_of_ne (Ne.symm h) (mul_mem_ydDegSpace (ydDegProj_mem_ydDegSpace i x)
      (ydDegProj_mem_ydDegSpace j y))

/-- Every homogeneous degree component `ydDegSpace K G V n` is a Yetter–Drinfeld submodule. -/
theorem isYDSubmodule_ydDegSpace (n : ℕ) :
    IsYDSubmodule K G (ydDegSpace K G V n) := by
  let B := YDNicholsAlgebra K G V
  have hall : ∀ u : TensorAlgebra K V, ∀ m g,
      MonoidAlgebra.single g (1 : K) • ydDegProj K G V m (ydMk K G V u) ∈ ydDegSpace K G V m ∧
      weightProj K G B g (ydDegProj K G V m (ydMk K G V u)) ∈ ydDegSpace K G V m := by
    intro u
    induction u using TensorAlgebra.induction with
    | algebraMap r =>
      intro m g
      have hr : ydMk K G V (algebraMap K (TensorAlgebra K V) r) ∈ ydDegSpace K G V 0 := by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r one_mem_ydDegSpace
      by_cases hm : m = 0
      · subst hm
        rw [ydDegProj_of_mem hr, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
          single_one_smul_smul, IsYDAlgebra.smul_one, map_smul]
        refine ⟨Submodule.smul_mem _ r one_mem_ydDegSpace, ?_⟩
        by_cases hg : g = 1
        · subst hg
          rw [weightProj_of_mem (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G))]
          exact Submodule.smul_mem _ r one_mem_ydDegSpace
        · rw [weightProj_of_mem_of_ne hg (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
            smul_zero]
          exact Submodule.zero_mem _
      · rw [ydDegProj_of_mem_of_ne hm hr, smul_zero, map_zero]
        exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    | ι v =>
      intro m g
      rw [ydMk_ι]
      by_cases hm : m = 1
      · subst hm
        rw [ydDegProj_of_mem (ydι_mem_ydDegSpace v), yd_single_one_smul_ι]
        refine ⟨ydι_mem_ydDegSpace _, ?_⟩
        have hwp : weightProj K G B g (ydι K G V v) = ydι K G V (weightProj K G V g v) := by
          conv_lhs =>
            rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, map_sum, map_sum]
          conv_rhs =>
            rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [weightDecomposition_apply]
          have hvk := weightProj_mem_weightSpace (R := K) (G := G) k v
          by_cases hgk : g = k
          · subst hgk
            rw [weightProj_of_mem (ydι_mem_weightSpace hvk), weightProj_of_mem hvk]
          · rw [weightProj_of_mem_of_ne hgk (ydι_mem_weightSpace hvk),
              weightProj_of_mem_of_ne hgk hvk, map_zero]
        rw [hwp]; exact ydι_mem_ydDegSpace _
      · rw [ydDegProj_of_mem_of_ne hm (ydι_mem_ydDegSpace v), smul_zero, map_zero]
        exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    | add x y ihx ihy =>
      intro m g
      rw [map_add, map_add, smul_add, map_add]
      exact ⟨Submodule.add_mem _ (ihx m g).1 (ihy m g).1,
        Submodule.add_mem _ (ihx m g).2 (ihy m g).2⟩
    | mul x y ihx ihy =>
      intro m g
      rw [map_mul]
      obtain ⟨sx, sy, hmul⟩ := ydDegProj_mul_eq m (ydMk K G V x) (ydMk K G V y)
      rw [hmul]
      refine ⟨?_, ?_⟩
      · rw [Finset.smul_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        split_ifs with h
        · rw [IsYDAlgebra.smul_mul, ← h]
          exact mul_mem_ydDegSpace (ihx i g).1 (ihy j g).1
        · rw [smul_zero]; exact Submodule.zero_mem _
      · rw [map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_sum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        split_ifs with h
        · set a := ydDegProj K G V i (ydMk K G V x)
          set b := ydDegProj K G V j (ydMk K G V y)
          rw [← weightDecomposition_sum (R := K) (G := G) a,
            ← weightDecomposition_sum (R := K) (G := G) b, Finsupp.sum, Finsupp.sum,
            yd_sum_mul, map_sum]
          refine Submodule.sum_mem _ fun k₁ _ ↦ ?_
          rw [yd_mul_sum, map_sum]
          refine Submodule.sum_mem _ fun k₂ _ ↦ ?_
          rw [weightDecomposition_apply, weightDecomposition_apply]
          have h12 := IsYDAlgebra.mul_mem_weightSpace
            (weightProj_mem_weightSpace (R := K) (G := G) k₁ a)
            (weightProj_mem_weightSpace (R := K) (G := G) k₂ b)
          by_cases hg : g = k₁ * k₂
          · subst hg; rw [weightProj_of_mem h12, ← h]
            exact mul_mem_ydDegSpace (ihx i k₁).2 (ihy j k₂).2
          · rw [weightProj_of_mem_of_ne hg h12]; exact Submodule.zero_mem _
        · rw [map_zero]; exact Submodule.zero_mem _
  refine ⟨fun g b hb ↦ ?_, fun g b hb ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := ydMk_surjective (K := K) (G := G) (V := V) b
    simpa [ydDegProj_of_mem hb] using (hall u n g).1
  · obtain ⟨u, rfl⟩ := ydMk_surjective (K := K) (G := G) (V := V) b
    simpa [ydDegProj_of_mem hb] using (hall u n g).2

theorem ydComul_degSpace_sum {n : ℕ} {b : YDNicholsAlgebra K G V}
    (hb : b ∈ ydDegSpace K G V n) :
    ydComul K G V b =
      ∑ k ∈ Finset.range (n + 1), degComp K G V k (n - k) (ydComul K G V b) := by
  let B := YDNicholsAlgebra K G V
  let S (m : ℕ) : Submodule K (BraidedTensor K G B B) :=
    Submodule.span K {z | ∃ (i j : ℕ) (x y : B),
      i + j = m ∧ x ∈ ydDegSpace K G V i ∧ y ∈ ydDegSpace K G V j ∧ z = BraidedTensor.btmul x y}
  have hS_sum : ∀ (m : ℕ) {z : BraidedTensor K G B B}, z ∈ S m →
      z = ∑ k ∈ Finset.range (m + 1), degComp K G V k (m - k) z := fun m z hz ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
      simp only [map_add, Finset.sum_add_distrib, ← h₁, ← h₂]) (fun r _ _ h₁ ↦ by
      simp only [map_smul, ← Finset.smul_sum, ← h₁]) hz
    rintro _ ⟨i, j, x, y, hij, hx, hy, rfl⟩
    rw [Finset.sum_eq_single i]
    · have hj : m - i = j := by omega
      rw [hj, degComp_btmul, ydDegProj_of_mem hx, ydDegProj_of_mem hy]
    · intro k _ hki
      rw [degComp_btmul, ydDegProj_of_mem_of_ne hki hx, BraidedTensor.zero_btmul]
    · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
  have hS_mul : ∀ {m₁ m₂ : ℕ} {z₁ z₂ : BraidedTensor K G B B},
      z₁ ∈ S m₁ → z₂ ∈ S m₂ → z₁ * z₂ ∈ S (m₁ + m₂) := by
    intro m₁ m₂ z₁ z₂ hz₁ hz₂
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
      rw [add_mul]; exact Submodule.add_mem _ h₁ h₂) (fun r _ _ h₁ ↦ by
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h₁) hz₁
    rintro _ ⟨i₁, j₁, x₁, y₁, h₁, hx₁, hy₁, rfl⟩
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [mul_add]; exact Submodule.add_mem _ ha hb) (fun r _ _ ha ↦ by
      rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha) hz₂
    rintro _ ⟨i₂, j₂, x₂, y₂, h₂, hx₂, hy₂, rfl⟩
    rw [← weightDecomposition_sum (R := K) (G := G) y₁, Finsupp.sum, BraidedTensor.btmul_sum,
      Finset.sum_mul]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    rw [weightDecomposition_apply]
    have hy₁g := weightProj_mem_weightSpace (R := K) (G := G) g y₁
    rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hy₁g]
    exact Submodule.subset_span ⟨i₁ + i₂, j₁ + j₂, _, _, by omega,
      mul_mem_ydDegSpace hx₁ ((isYDSubmodule_ydDegSpace i₂).1 g hx₂),
      mul_mem_ydDegSpace ((isYDSubmodule_ydDegSpace j₁).2 g hy₁) hy₂, rfl⟩
  have hall : ∀ u : TensorAlgebra K V, ∀ m, ydComul K G V (ydDegProj K G V m (ydMk K G V u)) ∈
      S m := by
    intro u
    induction u using TensorAlgebra.induction with
    | algebraMap r =>
      intro m
      have hr : ydMk K G V (algebraMap K (TensorAlgebra K V) r) ∈ ydDegSpace K G V 0 := by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r one_mem_ydDegSpace
      by_cases hm : m = 0
      · subst hm
        rw [ydDegProj_of_mem hr, AlgHom.commutes, AlgHom.commutes, BraidedTensor.algebraMap_apply]
        exact Submodule.subset_span ⟨0, 0, algebraMap K B r, 1, rfl, by
          rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_ydDegSpace,
          one_mem_ydDegSpace, rfl⟩
      · rw [ydDegProj_of_mem_of_ne hm hr, map_zero]; exact Submodule.zero_mem _
    | ι v =>
      intro m
      rw [ydMk_ι]
      by_cases hm : m = 1
      · subst hm
        rw [ydDegProj_of_mem (ydι_mem_ydDegSpace v), ydComul_ι]
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨1, 0, ydι K G V v, 1, rfl, ydι_mem_ydDegSpace v,
            one_mem_ydDegSpace, rfl⟩)
          (Submodule.subset_span ⟨0, 1, 1, ydι K G V v, rfl, one_mem_ydDegSpace,
            ydι_mem_ydDegSpace v, rfl⟩)
      · rw [ydDegProj_of_mem_of_ne hm (ydι_mem_ydDegSpace v), map_zero]; exact Submodule.zero_mem _
    | add _ _ ihx ihy =>
      intro m; rw [map_add, map_add, map_add]; exact Submodule.add_mem _ (ihx m) (ihy m)
    | mul x y ihx ihy =>
      intro m; rw [map_mul]
      obtain ⟨sx, sy, hmul⟩ := ydDegProj_mul_eq m (ydMk K G V x) (ydMk K G V y)
      rw [hmul, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      split_ifs with h
      · rw [map_mul, ← h]; exact hS_mul (ihx i) (ihy j)
      · rw [map_zero]; exact Submodule.zero_mem _
  obtain ⟨u, rfl⟩ := ydMk_surjective (K := K) (G := G) (V := V) b
  exact hS_sum n (by simpa [ydDegProj_of_mem hb] using hall u n)

theorem degComp_zero_ydComul {n : ℕ} {b : YDNicholsAlgebra K G V}
    (hb : b ∈ ydDegSpace K G V n) :
    degComp K G V 0 n (ydComul K G V b) = BraidedTensor.btmul 1 b := by
  let cL := BraidedTensor.counitLeft (G := G) (B := YDNicholsAlgebra K G V) (ydCounit K G V)
    (ydCounit_single_one_smul (K := K) (G := G))
  have hdeg0 : ∀ x : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
      degComp K G V 0 n x = BraidedTensor.btmul 1 (cL (degComp K G V 0 n x)) := fun x ↦ by
    induction x using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, BraidedTensor.btmul_add, ← h₁, ← h₂]
    | btmul_case a c =>
      dsimp only [cL]
      rw [degComp_btmul, BraidedTensor.counitLeft_btmul, ydDegProj_zero_eq_counit,
        ydCounit_algebraMap, Algebra.algebraMap_eq_smul_one, BraidedTensor.smul_btmul,
        BraidedTensor.btmul_smul]
  have hcL : cL (degComp K G V 0 n (ydComul K G V b)) = b := by
    have hsum := congrArg cL (ydComul_degSpace_sum hb)
    rw [counitLeft_ydComul, map_sum, Finset.sum_eq_single 0] at hsum
    · simpa using hsum.symm
    · intro k _ hk0
      have hkill : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
          cL (degComp K G V k (n - k) z) = 0 := fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
        | btmul_case a c =>
          dsimp only [cL]
          rw [degComp_btmul, BraidedTensor.counitLeft_btmul,
            ydCounit_eq_zero_of_mem_ydDegSpace hk0 (ydDegProj_mem_ydDegSpace k a), zero_smul]
      exact hkill _
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  rw [hdeg0, hcL]

theorem degComp_right_zero_ydComul {n : ℕ} {b : YDNicholsAlgebra K G V}
    (hb : b ∈ ydDegSpace K G V n) :
    degComp K G V n 0 (ydComul K G V b) = BraidedTensor.btmul b 1 := by
  let cR := BraidedTensor.counitRight (G := G) (A := YDNicholsAlgebra K G V) (ydCounit K G V)
    (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb)
  have hdeg0 : ∀ x : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
      degComp K G V n 0 x = BraidedTensor.btmul (cR (degComp K G V n 0 x)) 1 := fun x ↦ by
    induction x using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, BraidedTensor.add_btmul, ← h₁, ← h₂]
    | btmul_case a c =>
      dsimp only [cR]
      rw [degComp_btmul, BraidedTensor.counitRight_btmul, ydDegProj_zero_eq_counit,
        ydCounit_algebraMap, Algebra.algebraMap_eq_smul_one, BraidedTensor.smul_btmul,
        BraidedTensor.btmul_smul]
  have hcR : cR (degComp K G V n 0 (ydComul K G V b)) = b := by
    have hsum := congrArg cR (ydComul_degSpace_sum hb)
    rw [counitRight_ydComul, map_sum, Finset.sum_eq_single n] at hsum
    · simpa using hsum.symm
    · intro k hk hkn
      have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
      have hnk0 : n - k ≠ 0 := by omega
      have hkill : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
          cR (degComp K G V k (n - k) z) = 0 := fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
        | btmul_case a c =>
          dsimp only [cR]
          rw [degComp_btmul, BraidedTensor.counitRight_btmul,
            ydCounit_eq_zero_of_mem_ydDegSpace hnk0 (ydDegProj_mem_ydDegSpace (n - k) c), zero_smul]
      exact hkill _
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
  rw [hdeg0, hcR]

end DegreeCoproduct

/-! ### 2. Convolution Product and Braided Antipode -/

section ConvolutionAndAntipode

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]

section ConvolutionAPI

variable {A : Type*} [Ring A] [Algebra K A]

/-- Convolution product `f ★ g : B →ₗ[K] A` for linear maps from `YDNicholsAlgebra K G V` to any
`K`-algebra `A`. -/
noncomputable def ydConvAlg (f g : YDNicholsAlgebra K G V →ₗ[K] A) :
    YDNicholsAlgebra K G V →ₗ[K] A :=
  btmulMul (K := K) (G := G) ∘ₗ btMapLin f g ∘ₗ (ydComul K G V).toLinearMap

theorem ydConvAlg_apply (f g : YDNicholsAlgebra K G V →ₗ[K] A) (b : YDNicholsAlgebra K G V) :
    ydConvAlg f g b = btmulMul (K := K) (G := G) (btMapLin f g (ydComul K G V b)) := by rfl

variable (K G V A) in
/-- Convolution unit `b ↦ algebraMap K A (ydCounit b)`. -/
noncomputable def ydUnitCounitAlg : YDNicholsAlgebra K G V →ₗ[K] A :=
  (Algebra.linearMap K A).comp (ydCounit K G V).toLinearMap

@[simp] theorem ydUnitCounitAlg_apply (b : YDNicholsAlgebra K G V) :
    ydUnitCounitAlg K G V A b = algebraMap K A (ydCounit K G V b) := by rfl

theorem ydConvAlg_unit_left (f : YDNicholsAlgebra K G V →ₗ[K] A) :
    ydConvAlg (ydUnitCounitAlg K G V A) f = f := by
  have hcollapse : ∀ x : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
      btmulMul (K := K) (G := G) (btMapLin (ydUnitCounitAlg K G V A) f x) =
      f (BraidedTensor.counitLeft (ydCounit K G V)
        (ydCounit_single_one_smul (K := K) (G := G)) x) := fun x ↦ by
    induction x using BraidedTensor.inductionOn with
    | btmul_case a b =>
      rw [btMapLin_btmul, btmulMul_btmul, ydUnitCounitAlg_apply, BraidedTensor.counitLeft_btmul,
        ← Algebra.smul_def, map_smul]
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  refine LinearMap.ext fun b ↦ ?_
  rw [ydConvAlg_apply, hcollapse, counitLeft_ydComul]

theorem ydConvAlg_unit_right (f : YDNicholsAlgebra K G V →ₗ[K] A) :
    ydConvAlg f (ydUnitCounitAlg K G V A) = f := by
  have hcollapse : ∀ x : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
      btmulMul (K := K) (G := G) (btMapLin f (ydUnitCounitAlg K G V A) x) =
      f (BraidedTensor.counitRight (ydCounit K G V)
        (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb) x) := fun x ↦ by
    induction x using BraidedTensor.inductionOn with
    | btmul_case a b =>
      rw [btMapLin_btmul, btmulMul_btmul, ydUnitCounitAlg_apply, BraidedTensor.counitRight_btmul,
        ← Algebra.commutes, ← Algebra.smul_def, map_smul]
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  refine LinearMap.ext fun b ↦ ?_
  rw [ydConvAlg_apply, hcollapse, counitRight_ydComul]

theorem ydConvAlg_assoc (f g h : YDNicholsAlgebra K G V →ₗ[K] A) :
    ydConvAlg (ydConvAlg f g) h = ydConvAlg f (ydConvAlg g h) := by
  let mul3L : BraidedTensor K G
      (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
      (YDNicholsAlgebra K G V) →ₗ[K] A :=
    btmulMul (K := K) (G := G) ∘ₗ btMapLin (btmulMul (K := K) (G := G) ∘ₗ btMapLin f g) h
  let mul3R : BraidedTensor K G (YDNicholsAlgebra K G V)
      (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)) →ₗ[K] A :=
    btmulMul (K := K) (G := G) ∘ₗ btMapLin f (btmulMul (K := K) (G := G) ∘ₗ btMapLin g h)
  have hassoc : mul3R ∘ₗ (BraidedTensor.assoc K G (YDNicholsAlgebra K G V)
      (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)).toLinearMap = mul3L := by
    refine BraidedTensor.linearMap_ext fun ab c ↦ ?_
    induction ab using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
    | btmul_case a b =>
      simp only [mul3R, mul3L, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        BraidedTensor.assoc_btmul, btMapLin_btmul, btmulMul_btmul, mul_assoc]
  have hL : ∀ x : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
      btmulMul (K := K) (G := G) (btMapLin (ydConvAlg f g) h x) =
      mul3L (BraidedTensor.map (ydComul K G V) (AlgHom.id K (YDNicholsAlgebra K G V))
        (ydComul_single_one_smul (K := K) (G := G))
        (fun _ _ hx ↦ by rw [AlgHom.id_apply]; exact hx) x) :=
    fun x ↦ by
      induction x using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | btmul_case a c =>
        rw [BraidedTensor.map_btmul, AlgHom.id_apply]
        rfl
  have hR : ∀ x : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
      btmulMul (K := K) (G := G) (btMapLin f (ydConvAlg g h) x) =
      mul3R (BraidedTensor.map (AlgHom.id K (YDNicholsAlgebra K G V)) (ydComul K G V)
        (fun _ _ ↦ by rw [AlgHom.id_apply, AlgHom.id_apply])
        (fun _ _ hx ↦ ydComul_mem_weightSpace hx) x) := fun x ↦ by
    induction x using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a c =>
      rw [BraidedTensor.map_btmul, AlgHom.id_apply]
      rfl
  refine LinearMap.ext fun b ↦ ?_
  rw [ydConvAlg_apply, ydConvAlg_apply, hL, hR]
  have hco := AlgHom.congr_fun (ydComul_coassoc (K := K) (G := G) (V := V)) b
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hco
  rw [← hco]
  exact (LinearMap.congr_fun hassoc _).symm

theorem ydConvAlg_unique {f g h : YDNicholsAlgebra K G V →ₗ[K] A}
    (hL : ydConvAlg f g = ydUnitCounitAlg K G V A)
    (hR : ydConvAlg g h = ydUnitCounitAlg K G V A) : f = h := by
  rw [← ydConvAlg_unit_right f, ← hR, ← ydConvAlg_assoc, hL, ydConvAlg_unit_left]

theorem ydConvAlg_algHom_comp {A' : Type*} [Ring A'] [Algebra K A']
    (φ : A →ₐ[K] A') (f g : YDNicholsAlgebra K G V →ₗ[K] A) :
    φ.toLinearMap ∘ₗ ydConvAlg f g = ydConvAlg (φ.toLinearMap ∘ₗ f) (φ.toLinearMap ∘ₗ g) := by
  have hstep : ∀ x : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
      φ (btmulMul (K := K) (G := G) (btMapLin f g x)) =
        btmulMul (K := K) (G := G) (btMapLin (φ.toLinearMap ∘ₗ f) (φ.toLinearMap ∘ₗ g) x) :=
    fun x ↦ by
      induction x using BraidedTensor.inductionOn with
      | btmul_case a b => simp
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  refine LinearMap.ext fun b ↦ hstep (ydComul K G V b)

end ConvolutionAPI

private noncomputable def antipodeLRec :
    ℕ → (YDNicholsAlgebra K G V →ₗ[K] YDNicholsAlgebra K G V)
  | 0 => ydDegProj K G V 0
  | n + 1 =>
    (-1 : K) • ∑ k ∈ (Finset.range (n + 1)).attach,
        btmulMul (K := K) (G := G) ∘ₗ btMapLin (antipodeLRec k.1) LinearMap.id ∘ₗ
          degComp K G V k.1 (n + 1 - k.1) ∘ₗ (ydComul K G V).toLinearMap
termination_by n => n
decreasing_by exact Finset.mem_range.mp k.2

private noncomputable def antipodeRRec :
    ℕ → (YDNicholsAlgebra K G V →ₗ[K] YDNicholsAlgebra K G V)
  | 0 => ydDegProj K G V 0
  | n + 1 =>
    (-1 : K) • ∑ k ∈ (Finset.range (n + 1)).attach,
        btmulMul (K := K) (G := G) ∘ₗ btMapLin LinearMap.id (antipodeRRec k.1) ∘ₗ
          degComp K G V (n + 1 - k.1) k.1 ∘ₗ (ydComul K G V).toLinearMap
termination_by n => n
decreasing_by exact Finset.mem_range.mp k.2

private noncomputable def sumDegMap
    (F : ℕ → (YDNicholsAlgebra K G V →ₗ[K] YDNicholsAlgebra K G V)) :
    YDNicholsAlgebra K G V →ₗ[K] YDNicholsAlgebra K G V :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  let _ := degComodule K V
  (Finsupp.lsum K fun m : Multiplicative ℤ ↦
    if 0 ≤ Multiplicative.toAdd m then F (Multiplicative.toAdd m).toNat else 0) ∘ₗ
    weightDecomposition K (Multiplicative ℤ) (YDNicholsAlgebra K G V)

private theorem sumDegMap_of_mem_ydDegSpace
    (F : ℕ → (YDNicholsAlgebra K G V →ₗ[K] YDNicholsAlgebra K G V)) {n : ℕ}
    {b : YDNicholsAlgebra K G V} (hb : b ∈ ydDegSpace K G V n) :
    sumDegMap F b = F n b := by
  classical
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  let _ := degComodule K V
  have hwd : weightDecomposition K (Multiplicative ℤ) (YDNicholsAlgebra K G V) b =
      Finsupp.single (Multiplicative.ofAdd (n : ℤ)) b := by
    ext m
    rw [weightDecomposition_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact weightProj_of_mem hb
    · exact weightProj_of_mem_of_ne (Ne.symm h) hb
  change (Finsupp.lsum K _) (weightDecomposition K (Multiplicative ℤ) _ b) = F n b
  rw [hwd, Finsupp.lsum_single]
  simp

private theorem ydAntipodeL_conv_id :
    ydConvAlg (sumDegMap (antipodeLRec (K := K) (G := G) (V := V))) LinearMap.id =
      ydUnitCounitAlg K G V (YDNicholsAlgebra K G V) := by
  let SL := sumDegMap (antipodeLRec (K := K) (G := G) (V := V))
  have hhom : ∀ (n : ℕ) {b : YDNicholsAlgebra K G V}, b ∈ ydDegSpace K G V n →
      ydConvAlg SL LinearMap.id b = ydUnitCounitAlg K G V (YDNicholsAlgebra K G V) b := by
    intro n b hb
    rw [ydConvAlg_apply, ydComul_degSpace_sum hb, map_sum, map_sum]
    cases n with
    | zero =>
      rw [Finset.sum_range_one, Nat.sub_zero, degComp_zero_ydComul hb, btMapLin_btmul,
        btmulMul_btmul, LinearMap.id_apply,
        sumDegMap_of_mem_ydDegSpace _ one_mem_ydDegSpace, antipodeLRec,
        ydDegProj_of_mem one_mem_ydDegSpace, one_mul, ydUnitCounitAlg_apply]
      conv_lhs => rw [← ydDegProj_of_mem hb, ydDegProj_zero_eq_counit]
    | succ n =>
      rw [Finset.sum_range_succ, Nat.sub_self, degComp_right_zero_ydComul hb, btMapLin_btmul,
        btmulMul_btmul, LinearMap.id_apply, mul_one, sumDegMap_of_mem_ydDegSpace _ hb,
        antipodeLRec, LinearMap.smul_apply, LinearMap.sum_apply, ydUnitCounitAlg_apply,
        ydCounit_eq_zero_of_mem_ydDegSpace (Nat.succ_ne_zero n) hb, map_zero]
      have hsum_eq : ∑ k ∈ Finset.range (n + 1),
          btmulMul (btMapLin SL LinearMap.id (degComp K G V k (n + 1 - k) (ydComul K G V b))) =
          ∑ k ∈ (Finset.range (n + 1)).attach,
            (btmulMul (K := K) (G := G) ∘ₗ btMapLin (antipodeLRec k.1) LinearMap.id ∘ₗ
              degComp K G V k.1 (n + 1 - k.1) ∘ₗ (ydComul K G V).toLinearMap) b := by
        rw [← Finset.sum_attach (Finset.range (n + 1))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
            btMapLin SL LinearMap.id (degComp K G V k.1 (n + 1 - k.1) z) =
              btMapLin (antipodeLRec k.1) LinearMap.id (degComp K G V k.1 (n + 1 - k.1) z) :=
          fun z ↦ by
            induction z using BraidedTensor.inductionOn with
            | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
            | btmul_case a c =>
              simp only [degComp_btmul, btMapLin_btmul, SL,
                sumDegMap_of_mem_ydDegSpace _ (ydDegProj_mem_ydDegSpace k.1 a)]
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hstep]
      have hcancel : ∀ y : YDNicholsAlgebra K G V, y + (-1 : K) • y = 0 := fun y ↦ by
        conv_lhs => lhs; rw [← one_smul K y]
        rw [← add_smul, add_neg_cancel, zero_smul]
      rw [hsum_eq, hcancel]
  refine LinearMap.ext fun b ↦ ?_
  obtain ⟨s, _, hsum⟩ := exists_finset_sum_ydDegProj b
  conv_lhs => rw [hsum, map_sum]
  conv_rhs => rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ hhom n (ydDegProj_mem_ydDegSpace n b)

private theorem id_conv_ydAntipodeR :
    ydConvAlg LinearMap.id (sumDegMap (antipodeRRec (K := K) (G := G) (V := V))) =
      ydUnitCounitAlg K G V (YDNicholsAlgebra K G V) := by
  let SR := sumDegMap (antipodeRRec (K := K) (G := G) (V := V))
  have hhom : ∀ (n : ℕ) {b : YDNicholsAlgebra K G V}, b ∈ ydDegSpace K G V n →
      ydConvAlg LinearMap.id SR b = ydUnitCounitAlg K G V (YDNicholsAlgebra K G V) b := by
    intro n b hb
    rw [ydConvAlg_apply, ydComul_degSpace_sum hb, map_sum, map_sum]
    cases n with
    | zero =>
      rw [Finset.sum_range_one, Nat.sub_zero, degComp_zero_ydComul hb, btMapLin_btmul,
        btmulMul_btmul, LinearMap.id_apply, one_mul, sumDegMap_of_mem_ydDegSpace _ hb,
        antipodeRRec, ydDegProj_zero_eq_counit]
      rfl
    | succ n =>
      rw [Finset.sum_range_succ', Nat.sub_zero, degComp_zero_ydComul hb, btMapLin_btmul,
        btmulMul_btmul, LinearMap.id_apply, one_mul, sumDegMap_of_mem_ydDegSpace _ hb,
        antipodeRRec, LinearMap.smul_apply, LinearMap.sum_apply, ydUnitCounitAlg_apply,
        ydCounit_eq_zero_of_mem_ydDegSpace (Nat.succ_ne_zero n) hb, map_zero]
      have hsum_eq : ∑ k ∈ Finset.range (n + 1),
          btmulMul (btMapLin LinearMap.id SR
            (degComp K G V (k + 1) (n + 1 - (k + 1)) (ydComul K G V b))) =
          ∑ j ∈ (Finset.range (n + 1)).attach,
            (btmulMul (K := K) (G := G) ∘ₗ btMapLin LinearMap.id (antipodeRRec j.1) ∘ₗ
              degComp K G V (n + 1 - j.1) j.1 ∘ₗ (ydComul K G V).toLinearMap) b := by
        refine Finset.sum_bij (fun k hk ↦ ⟨n - k, Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hk; omega)⟩) (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
        · intro a ha b' hb' h
          have hval : n - a = n - b' := congrArg Subtype.val h
          have ha' := Finset.mem_range.mp ha; have hb'' := Finset.mem_range.mp hb'
          omega
        · intro ⟨j, hj⟩ _
          have hj' := Finset.mem_range.mp hj
          exact ⟨n - j, Finset.mem_range.mpr (by omega),
            Subtype.ext (show n - (n - j) = j by omega)⟩
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          have h1 : n + 1 - (k + 1) = n - k := by omega
          have h2 : n + 1 - (n - k) = k + 1 := by omega
          have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
              btMapLin LinearMap.id SR (degComp K G V (k + 1) (n - k) z) =
                btMapLin LinearMap.id (antipodeRRec (n - k)) (degComp K G V (k + 1) (n - k) z) :=
            fun z ↦ by
              induction z using BraidedTensor.inductionOn with
              | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
              | btmul_case a c =>
                simp only [degComp_btmul, btMapLin_btmul, SR,
                  sumDegMap_of_mem_ydDegSpace _ (ydDegProj_mem_ydDegSpace (n - k) c)]
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h1, h2, hstep]
      have hcancel : ∀ y : YDNicholsAlgebra K G V, y + (-1 : K) • y = 0 := fun y ↦ by
        conv_lhs => lhs; rw [← one_smul K y]
        rw [← add_smul, add_neg_cancel, zero_smul]
      rw [hsum_eq, hcancel]
  refine LinearMap.ext fun b ↦ ?_
  obtain ⟨s, _, hsum⟩ := exists_finset_sum_ydDegProj b
  conv_lhs => rw [hsum, map_sum]
  conv_rhs => rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ hhom n (ydDegProj_mem_ydDegSpace n b)

variable (K G V) in
/-- Braided antipode `S : YDNicholsAlgebra K G V →ₗ[K] YDNicholsAlgebra K G V`. -/
noncomputable def ydAntipode : YDNicholsAlgebra K G V →ₗ[K] YDNicholsAlgebra K G V :=
  sumDegMap (antipodeLRec (K := K) (G := G) (V := V))

theorem ydAntipode_conv_left :
    ydConvAlg (ydAntipode K G V) LinearMap.id =
      ydUnitCounitAlg K G V (YDNicholsAlgebra K G V) :=
  ydAntipodeL_conv_id

theorem ydAntipode_conv_right :
    ydConvAlg LinearMap.id (ydAntipode K G V) =
      ydUnitCounitAlg K G V (YDNicholsAlgebra K G V) := by
  have heq : ydAntipode K G V = sumDegMap (antipodeRRec (K := K) (G := G) (V := V)) :=
    ydConvAlg_unique ydAntipodeL_conv_id id_conv_ydAntipodeR
  rw [heq]; exact id_conv_ydAntipodeR

@[simp] theorem ydAntipode_one : ydAntipode K G V 1 = 1 := by
  have h := LinearMap.congr_fun (ydAntipode_conv_left (K := K) (G := G) (V := V)) 1
  rw [ydConvAlg_apply, map_one, BraidedTensor.one_def, btMapLin_btmul, btmulMul_btmul,
    LinearMap.id_apply, mul_one, ydUnitCounitAlg_apply, map_one (ydCounit K G V),
    RingHom.map_one] at h
  exact h

@[simp] theorem ydAntipode_ι (v : V) : ydAntipode K G V (ydι K G V v) = - ydι K G V v := by
  have h := LinearMap.congr_fun (ydAntipode_conv_left (K := K) (G := G) (V := V)) (ydι K G V v)
  rw [ydConvAlg_apply, ydComul_ι] at h
  simp only [map_add, btMapLin_btmul, btmulMul_btmul, LinearMap.id_apply, mul_one, ydAntipode_one,
    one_mul, ydUnitCounitAlg_apply, ydCounit_ι, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem ydAntipode_single_one_smul (g : G) (b : YDNicholsAlgebra K G V) :
    ydAntipode K G V (MonoidAlgebra.single g (1 : K) • b) =
      MonoidAlgebra.single g (1 : K) • ydAntipode K G V b := by
  let α := IsYDAlgebra.actAlgHom (K := K) (A := YDNicholsAlgebra K G V) g
  have hL : ydConvAlg (ydAntipode K G V ∘ₗ α.toLinearMap) α.toLinearMap =
      ydUnitCounitAlg K G V (YDNicholsAlgebra K G V) := by
    refine LinearMap.ext fun x ↦ ?_
    have h1 := LinearMap.congr_fun (ydAntipode_conv_left (K := K) (G := G) (V := V)) (α x)
    have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
        btmulMul (K := K) (G := G) (btMapLin (ydAntipode K G V ∘ₗ α.toLinearMap) α.toLinearMap z) =
        btmulMul (K := K) (G := G)
          (btMapLin (ydAntipode K G V) LinearMap.id (MonoidAlgebra.single g (1 : K) • z)) :=
      fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | btmul_case a c => simp [α]
        | add_case _ _ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
    rw [ydConvAlg_apply, hstep, ← ydComul_single_one_smul]
    simpa [ydConvAlg_apply, α, ydCounit_single_one_smul] using h1
  have hR : ydConvAlg α.toLinearMap (α.toLinearMap ∘ₗ ydAntipode K G V) =
      ydUnitCounitAlg K G V (YDNicholsAlgebra K G V) := by
    change ydConvAlg (α.toLinearMap ∘ₗ LinearMap.id) (α.toLinearMap ∘ₗ ydAntipode K G V) = _
    rw [← ydConvAlg_algHom_comp α LinearMap.id (ydAntipode K G V), ydAntipode_conv_right]
    ext x; simp [α]
  exact LinearMap.congr_fun (ydConvAlg_unique hL hR) b

theorem ydAntipode_ydNicholsMap {W : Type*} [AddCommGroup W] [Module K W]
    [Module (MonoidAlgebra K G) W] [IsScalarTower K (MonoidAlgebra K G) W]
    [TauCeti.Comodule K (MonoidAlgebra K G) W] [YetterDrinfeldModule K G W] (f : V →ₗ[K] W)
    (hact : ∀ (g : G) (v : V), f (MonoidAlgebra.single g (1 : K) • v) =
      MonoidAlgebra.single g (1 : K) • f v)
    (hwt : ∀ (g : G) {v : V}, v ∈ weightSpace K G V g → f v ∈ weightSpace K G W g)
    (b : YDNicholsAlgebra K G V) :
    ydNicholsMap f hact hwt (ydAntipode K G V b) =
      ydAntipode K G W (ydNicholsMap f hact hwt b) := by
  let φ := ydNicholsMap f hact hwt
  have hL : ydConvAlg (φ.toLinearMap ∘ₗ ydAntipode K G V) φ.toLinearMap =
      ydUnitCounitAlg K G V (YDNicholsAlgebra K G W) := by
    change ydConvAlg (φ.toLinearMap ∘ₗ ydAntipode K G V) (φ.toLinearMap ∘ₗ LinearMap.id) = _
    rw [← ydConvAlg_algHom_comp φ (ydAntipode K G V) LinearMap.id, ydAntipode_conv_left]
    ext x; simp
  have hR : ydConvAlg φ.toLinearMap (ydAntipode K G W ∘ₗ φ.toLinearMap) =
      ydUnitCounitAlg K G V (YDNicholsAlgebra K G W) := by
    refine LinearMap.ext fun x ↦ ?_
    have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
        btmulMul (K := K) (G := G) (btMapLin φ.toLinearMap (ydAntipode K G W ∘ₗ φ.toLinearMap) z) =
        btmulMul (K := K) (G := G) (btMapLin LinearMap.id (ydAntipode K G W)
          (BraidedTensor.map φ φ (ydNicholsMap_single_one_smul f hact hwt)
            (ydNicholsMap_mem_weightSpace f hact hwt) z)) := fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | btmul_case a c => simp [φ]
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [ydConvAlg_apply, hstep]
    have hnat := AlgHom.congr_fun (ydComul_ydNicholsMap f hact hwt) x
    simp only [AlgHom.comp_apply] at hnat
    rw [hnat]
    have hr := LinearMap.congr_fun (ydAntipode_conv_right (K := K) (G := G) (V := W)) (φ x)
    simpa [ydConvAlg_apply, φ, ydCounit_ydNicholsMap] using hr
  exact LinearMap.congr_fun (ydConvAlg_unique hL hR) b

/-- Coassociativity of `ydComul` stated with the linear associator `btAssoc`. -/
theorem btAssoc_btMapLin_ydComul (b : YDNicholsAlgebra K G V) :
    btAssoc K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)
      (btMapLin (ydComul K G V).toLinearMap LinearMap.id (ydComul K G V b)) =
    btMapLin LinearMap.id (ydComul K G V).toLinearMap (ydComul K G V b) := by
  have hL : btMapLin (ydComul K G V).toLinearMap LinearMap.id =
      (BraidedTensor.map (ydComul K G V) (AlgHom.id K (YDNicholsAlgebra K G V))
        (ydComul_single_one_smul (K := K) (G := G))
        (fun _ _ h ↦ by rw [AlgHom.id_apply]; exact h)).toLinearMap :=
    BraidedTensor.linearMap_ext fun _ _ ↦ by simp
  have hR : btMapLin LinearMap.id (ydComul K G V).toLinearMap =
      (BraidedTensor.map (AlgHom.id K (YDNicholsAlgebra K G V)) (ydComul K G V)
        (fun _ _ ↦ by rw [AlgHom.id_apply, AlgHom.id_apply])
        (fun _ _ h ↦ ydComul_mem_weightSpace h)).toLinearMap :=
    BraidedTensor.linearMap_ext fun _ _ ↦ by simp
  have hass : (btAssoc K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)
      (YDNicholsAlgebra K G V)).toLinearMap =
      (BraidedTensor.assoc K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)
      (YDNicholsAlgebra K G V)).toLinearMap := by
    refine BraidedTensor.linearMap_ext fun ab c ↦ ?_
    induction ab using BraidedTensor.inductionOn with
    | btmul_case _ _ => simp
    | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
  have hco := AlgHom.congr_fun (ydComul_coassoc (K := K) (G := G) (V := V)) b
  rw [hL, hR, ← LinearEquiv.coe_toLinearMap, hass]
  exact hco

theorem ydAntipode_mem_weightSpace {g : G} {b : YDNicholsAlgebra K G V}
    (hb : b ∈ weightSpace K G (YDNicholsAlgebra K G V) g) :
    ydAntipode K G V b ∈ weightSpace K G (YDNicholsAlgebra K G V) g := by
  let co := IsYDAlgebra.coactAlgHom (K := K) (G := G) (A := YDNicholsAlgebra K G V)
  let Rmap : YDNicholsAlgebra K G V →ₗ[K] YDNicholsAlgebra K G V ⊗[K] MonoidAlgebra K G :=
    ((ydAntipode K G V).rTensor (MonoidAlgebra K G)) ∘ₗ co.toLinearMap
  have htmul : ∀ (u v : YDNicholsAlgebra K G V) (r s : MonoidAlgebra K G),
      (u ⊗ₜ[K] r) * (v ⊗ₜ[K] s) = (u * v) ⊗ₜ[K] (r * s) := fun u v r s ↦ by
    obtain ⟨u', rfl⟩ := ydMk_surjective (K := K) (G := G) (V := V) u
    obtain ⟨v', rfl⟩ := ydMk_surjective (K := K) (G := G) (V := V) v
    have hm := map_mul (Algebra.TensorProduct.map (ydMk K G V) (AlgHom.id K (MonoidAlgebra K G)))
      (u' ⊗ₜ[K] r) (v' ⊗ₜ[K] s)
    simpa [Algebra.TensorProduct.tmul_mul_tmul] using hm.symm
  have hL : ydConvAlg (co.toLinearMap ∘ₗ ydAntipode K G V) co.toLinearMap =
      ydUnitCounitAlg K G V (YDNicholsAlgebra K G V ⊗[K] MonoidAlgebra K G) := by
    change ydConvAlg (co.toLinearMap ∘ₗ ydAntipode K G V) (co.toLinearMap ∘ₗ LinearMap.id) = _
    rw [← ydConvAlg_algHom_comp co (ydAntipode K G V) LinearMap.id, ydAntipode_conv_left]
    ext x; simp
  have hR : ydConvAlg co.toLinearMap Rmap =
      ydUnitCounitAlg K G V (YDNicholsAlgebra K G V ⊗[K] MonoidAlgebra K G) := by
    let Φ : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) →ₗ[K]
        YDNicholsAlgebra K G V ⊗[K] MonoidAlgebra K G :=
      btmulMul (K := K) (G := G) ∘ₗ btMapLin co.toLinearMap Rmap
    let Ψ : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) →ₗ[K]
        YDNicholsAlgebra K G V ⊗[K] MonoidAlgebra K G :=
      ((btmulMul (K := K) (G := G) ∘ₗ btMapLin LinearMap.id (ydAntipode K G V)).rTensor
        (MonoidAlgebra K G)) ∘ₗ TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G)
    have hΦΨ : Φ = Ψ := by
      refine BraidedTensor.linearMap_ext fun a c ↦ ?_
      rw [← weightDecomposition_sum (R := K) (G := G) a,
        ← weightDecomposition_sum (R := K) (G := G) c, Finsupp.sum, Finsupp.sum,
        BraidedTensor.sum_btmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
      rw [weightDecomposition_apply, weightDecomposition_apply]
      have ha := weightProj_mem_weightSpace (R := K) (G := G) g₁ a
      have hc := weightProj_mem_weightSpace (R := K) (G := G) g₂ c
      dsimp only [Φ, Ψ, Rmap, co]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, btMapLin_btmul, btmulMul_btmul,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        IsYDAlgebra.coactAlgHom_apply, IsYDAlgebra.coactAlgHom_apply,
        mem_weightSpace.mp ha, mem_weightSpace.mp hc, LinearMap.rTensor_tmul,
        htmul, MonoidAlgebra.single_mul_single, one_mul,
        mem_weightSpace.mp (BraidedTensor.btmul_mem_weightSpace ha hc), LinearMap.rTensor_tmul,
        LinearMap.comp_apply, btMapLin_btmul, btmulMul_btmul, LinearMap.id_apply]
    refine LinearMap.ext fun x ↦ ?_
    rw [← weightDecomposition_sum (R := K) (G := G) x, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [weightDecomposition_apply]
    have hxm := weightProj_mem_weightSpace (R := K) (G := G) m x
    change Φ (ydComul K G V (weightProj K G (YDNicholsAlgebra K G V) m x)) = _
    rw [hΦΨ]
    dsimp only [Ψ]
    rw [LinearMap.comp_apply, mem_weightSpace.mp (ydComul_mem_weightSpace hxm),
      LinearMap.rTensor_tmul, LinearMap.comp_apply]
    have hr := LinearMap.congr_fun (ydAntipode_conv_right (K := K) (G := G) (V := V))
      (weightProj K G (YDNicholsAlgebra K G V) m x)
    rw [← ydConvAlg_apply, hr, ydUnitCounitAlg_apply]
    by_cases hm1 : m = 1
    · subst hm1
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', ydUnitCounitAlg_apply,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
        ← TensorProduct.smul_tmul', ← MonoidAlgebra.one_def]
    · rw [ydCounit_eq_zero_of_mem_weightSpace hm1 hxm, map_zero, TensorProduct.zero_tmul,
        ydUnitCounitAlg_apply, ydCounit_eq_zero_of_mem_weightSpace hm1 hxm, map_zero]
  have hcomm := ydConvAlg_unique hL hR
  have hb' := LinearMap.congr_fun hcomm b
  dsimp only [co, Rmap, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hb'
  rw [IsYDAlgebra.coactAlgHom_apply, IsYDAlgebra.coactAlgHom_apply] at hb'
  rw [mem_weightSpace] at hb ⊢
  rw [hb, LinearMap.rTensor_tmul] at hb'
  exact hb'

theorem ydAntipode_mem_ydDegSpace {n : ℕ} {b : YDNicholsAlgebra K G V}
    (hb : b ∈ ydDegSpace K G V n) : ydAntipode K G V b ∈ ydDegSpace K G V n := by
  have hrec : ∀ m : ℕ, ∀ {x : YDNicholsAlgebra K G V}, x ∈ ydDegSpace K G V m →
      antipodeLRec (K := K) (G := G) (V := V) m x ∈ ydDegSpace K G V m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x hx
      cases m with
      | zero => rw [antipodeLRec, ydDegProj_of_mem hx]; exact hx
      | succ m =>
        rw [antipodeLRec, LinearMap.smul_apply, LinearMap.sum_apply]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ ?_)
        have hk : k.1 < m + 1 := Finset.mem_range.mp k.2
        have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
            btmulMul (btMapLin (antipodeLRec k.1) LinearMap.id
              (degComp K G V k.1 (m + 1 - k.1) z)) ∈ ydDegSpace K G V (m + 1) := fun z ↦ by
          induction z using BraidedTensor.inductionOn with
          | add_case _ _ h₁ h₂ => simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
          | btmul_case a c =>
            simp only [degComp_btmul, btMapLin_btmul, btmulMul_btmul, LinearMap.id_apply]
            have hadd : k.1 + (m + 1 - k.1) = m + 1 := by omega
            have hmul := mul_mem_ydDegSpace (ih k.1 hk (ydDegProj_mem_ydDegSpace k.1 a))
              (ydDegProj_mem_ydDegSpace (m + 1 - k.1) c)
            rwa [hadd] at hmul
        exact hstep (ydComul K G V x)
  rw [ydAntipode, sumDegMap_of_mem_ydDegSpace _ hb]
  exact hrec n hb

theorem ydAntipode_mem_ydBidegSpace {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [Module (MonoidAlgebra K G) M₁] [IsScalarTower K (MonoidAlgebra K G) M₁]
    [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
    [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
    [IsScalarTower K (MonoidAlgebra K G) M₂] [TauCeti.Comodule K (MonoidAlgebra K G) M₂]
    [YetterDrinfeldModule K G M₂] {p q : ℕ} {x : YDNicholsAlgebra K G (M₁ × M₂)}
    (hx : x ∈ ydBidegSpace K G M₁ M₂ p q) :
    ydAntipode K G (M₁ × M₂) x ∈ ydBidegSpace K G M₁ M₂ p q := by
  have hrec : ∀ d : ℕ, ∀ p q : ℕ, p + q = d →
      ∀ {y : YDNicholsAlgebra K G (M₁ × M₂)}, y ∈ ydBidegSpace K G M₁ M₂ p q →
      ydAntipode K G (M₁ × M₂) y ∈ ydBidegSpace K G M₁ M₂ p q := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro p q hpq y hy
      have hy_deg : y ∈ ydDegSpace K G (M₁ × M₂) d := hpq ▸ ydBidegSpace_le_ydDegSpace p q hy
      rw [ydAntipode, sumDegMap_of_mem_ydDegSpace _ hy_deg]
      cases d with
      | zero =>
        rw [antipodeLRec, ydDegProj_of_mem hy_deg]; exact hy
      | succ d =>
        rw [antipodeLRec, LinearMap.smul_apply, LinearMap.sum_apply]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ ?_)
        have hk : k.1 < d + 1 := Finset.mem_range.mp k.2
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        rw [ydComul_bidegSpace_sum hy, map_sum, map_sum, map_sum]
        refine Submodule.sum_mem _ fun p₁ hp₁ ↦ ?_
        rw [map_sum, map_sum, map_sum]
        refine Submodule.sum_mem _ fun q₁ hq₁ ↦ ?_
        have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
              (YDNicholsAlgebra K G (M₁ × M₂)),
            btmulMul (btMapLin (antipodeLRec k.1) LinearMap.id
              (degComp K G (M₁ × M₂) k.1 (d + 1 - k.1)
                (bidegComp K G M₁ M₂ p₁ q₁ (p - p₁) (q - q₁) z))) ∈
              ydBidegSpace K G M₁ M₂ p q := fun z ↦ by
          induction z using BraidedTensor.inductionOn with
          | add_case _ _ h₁ h₂ => simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
          | btmul_case a c =>
            simp only [bidegComp_btmul, degComp_btmul, btMapLin_btmul, btmulMul_btmul,
              LinearMap.id_apply]
            have ha := ydBidegProj_mem p₁ q₁ a
            have hc := ydBidegProj_mem (p - p₁) (q - q₁) c
            by_cases h1 : k.1 = p₁ + q₁
            · have hp1 : p₁ ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁)
              have hq1 : q₁ ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq₁)
              have h2 : d + 1 - k.1 = (p - p₁) + (q - q₁) := by omega
              rw [ydDegProj_of_mem (h1 ▸ ydBidegSpace_le_ydDegSpace p₁ q₁ ha),
                ydDegProj_of_mem (h2 ▸ ydBidegSpace_le_ydDegSpace (p - p₁) (q - q₁) hc)]
              have haS : antipodeLRec k.1 (ydBidegProj K G M₁ M₂ p₁ q₁ a) ∈
                  ydBidegSpace K G M₁ M₂ p₁ q₁ := by
                have h := ih k.1 hk p₁ q₁ h1.symm ha
                rwa [ydAntipode, sumDegMap_of_mem_ydDegSpace _
                  (h1 ▸ ydBidegSpace_le_ydDegSpace p₁ q₁ ha)] at h
              have hmul := mul_mem_ydBidegSpace haS hc
              have hp' : p₁ + (p - p₁) = p := by omega
              have hq' : q₁ + (q - q₁) = q := by omega
              rwa [hp', hq'] at hmul
            · rw [ydDegProj_of_mem_of_ne h1 (ydBidegSpace_le_ydDegSpace p₁ q₁ ha), map_zero,
                zero_mul]
              exact Submodule.zero_mem _
        exact hstep (ydComul K G (M₁ × M₂) y)
  exact hrec (p + q) p q rfl hx

private theorem btMidSwap_btMapLin_right {A₁ A₂ B₁ B₂ A₂' B₂' : Type*}
    [AddCommMonoid A₁] [Module K A₁] [AddCommMonoid A₂] [Module K A₂]
    [AddCommMonoid B₁] [Module K B₁] [AddCommMonoid B₂] [Module K B₂]
    [AddCommMonoid A₂'] [Module K A₂'] [AddCommMonoid B₂'] [Module K B₂']
    [TauCeti.Comodule K (MonoidAlgebra K G) A₂] [TauCeti.Comodule K (MonoidAlgebra K G) A₂']
    [Module (MonoidAlgebra K G) B₁] [IsScalarTower K (MonoidAlgebra K G) B₁]
    (f : A₂ →ₗ[K] A₂') (h : B₂ →ₗ[K] B₂')
    (hf : ∀ (k : G) {a : A₂}, a ∈ weightSpace K G A₂ k → f a ∈ weightSpace K G A₂' k)
    (z : BraidedTensor K G (BraidedTensor K G A₁ A₂) (BraidedTensor K G B₁ B₂)) :
    btMapLin LinearMap.id (btMapLin f h) (btMidSwap (K := K) (G := G) z) =
      btMidSwap (K := K) (G := G)
        (btMapLin (btMapLin LinearMap.id f) (btMapLin LinearMap.id h) z) := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case u v =>
    induction u using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
    | btmul_case a₁ a₂ =>
      induction v using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [BraidedTensor.btmul_add, map_add, h₁, h₂]
      | btmul_case b₁ b₂ =>
        rw [← weightDecomposition_sum (R := K) (G := G) a₂, Finsupp.sum,
          BraidedTensor.btmul_sum, BraidedTensor.sum_btmul, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [weightDecomposition_apply]
        have ha₂ := weightProj_mem_weightSpace (R := K) (G := G) k a₂
        rw [btMidSwap_btmul_of_mem_weightSpace ha₂ a₁ b₁ b₂, btMapLin_btmul, btMapLin_btmul,
          btMapLin_btmul, btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply, LinearMap.id_apply,
          LinearMap.id_apply, btMidSwap_btmul_of_mem_weightSpace (hf k ha₂) a₁ b₁ (h b₂)]

private theorem btMidSwap_pentagon {A : Type*} [Ring A] [Algebra K A]
    [Module (MonoidAlgebra K G) A] [IsScalarTower K (MonoidAlgebra K G) A]
    [TauCeti.Comodule K (MonoidAlgebra K G) A] [YetterDrinfeldModule K G A] [IsYDAlgebra K G A]
    (z₁ z₂ : BraidedTensor K G (BraidedTensor K G A A) A) :
    btAssoc K G (BraidedTensor K G A A) (BraidedTensor K G A A) (BraidedTensor K G A A)
      (btMapLin (btMidSwap (K := K) (G := G)) LinearMap.id
        (btMidSwap (K := K) (G := G) (BraidedTensor.btmul z₁ z₂))) =
      btMapLin LinearMap.id (btMidSwap (K := K) (G := G)) (btMidSwap (K := K) (G := G)
        (BraidedTensor.btmul (btAssoc K G A A A z₁) (btAssoc K G A A A z₂))) := by
  simp only [← LinearEquiv.coe_toLinearMap]
  induction z₁ using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
  | btmul_case a₁₂ a₃ =>
    induction a₁₂ using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
    | btmul_case a₁ a₂ =>
      induction z₂ using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [BraidedTensor.btmul_add, map_add, h₁, h₂]
      | btmul_case b₁₂ b₃ =>
        induction b₁₂ using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ =>
          simp only [BraidedTensor.add_btmul, BraidedTensor.btmul_add, map_add, h₁, h₂]
        | btmul_case b₁ b₂ =>
          rw [← weightDecomposition_sum (R := K) (G := G) a₂,
            ← weightDecomposition_sum (R := K) (G := G) a₃, Finsupp.sum, Finsupp.sum,
            BraidedTensor.btmul_sum, BraidedTensor.sum_btmul, BraidedTensor.btmul_sum]
          simp only [map_sum, BraidedTensor.sum_btmul]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [weightDecomposition_apply, weightDecomposition_apply]
          have ha₂ := weightProj_mem_weightSpace (R := K) (G := G) l a₂
          have ha₃ := weightProj_mem_weightSpace (R := K) (G := G) k a₃
          rw [btMidSwap_btmul_of_mem_weightSpace ha₃, BraidedTensor.single_one_smul_btmul,
            btMapLin_btmul, btMidSwap_btmul_of_mem_weightSpace ha₂, LinearMap.id_apply,
            LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
            btAssoc_btmul, btAssoc_btmul, btAssoc_btmul,
            btMidSwap_btmul_of_mem_weightSpace (BraidedTensor.btmul_mem_weightSpace ha₂ ha₃),
            btMapLin_btmul, LinearMap.id_apply, btMidSwap_btmul_of_mem_weightSpace ha₃,
            ← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

private theorem btMidSwap_coassoc {A : Type*} [Ring A] [Algebra K A]
    [Module (MonoidAlgebra K G) A] [IsScalarTower K (MonoidAlgebra K G) A]
    [TauCeti.Comodule K (MonoidAlgebra K G) A] [YetterDrinfeldModule K G A] [IsYDAlgebra K G A]
    (Δ : A →ₗ[K] BraidedTensor K G A A)
    (hact : ∀ (g : G) (a : A),
      Δ (MonoidAlgebra.single g (1 : K) • a) = MonoidAlgebra.single g (1 : K) • Δ a)
    (hwt : ∀ (g : G) {a : A}, a ∈ weightSpace K G A g →
      Δ a ∈ weightSpace K G (BraidedTensor K G A A) g)
    (hco : ∀ a : A, btAssoc K G A A A (btMapLin Δ LinearMap.id (Δ a)) =
      btMapLin LinearMap.id Δ (Δ a)) :
    let comul2 : BraidedTensor K G A A →ₗ[K]
        BraidedTensor K G (BraidedTensor K G A A) (BraidedTensor K G A A) :=
      btMidSwap ∘ₗ btMapLin Δ Δ
    (btAssoc K G (BraidedTensor K G A A) (BraidedTensor K G A A)
        (BraidedTensor K G A A)).toLinearMap ∘ₗ
        btMapLin comul2 LinearMap.id ∘ₗ comul2 =
      btMapLin LinearMap.id comul2 ∘ₗ comul2 := by
  intro comul2
  have hnatL : ∀ z : BraidedTensor K G (BraidedTensor K G A A) (BraidedTensor K G A A),
      btMapLin (btMapLin Δ Δ) LinearMap.id (btMidSwap (K := K) (G := G) z) =
        btMidSwap (K := K) (G := G)
          (btMapLin (btMapLin Δ LinearMap.id) (btMapLin Δ LinearMap.id) z) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case u v =>
      induction u using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
      | btmul_case a₁ a₂ =>
        induction v using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [BraidedTensor.btmul_add, map_add, h₁, h₂]
        | btmul_case b₁ b₂ =>
          rw [← weightDecomposition_sum (R := K) (G := G) a₂, Finsupp.sum,
            BraidedTensor.btmul_sum, BraidedTensor.sum_btmul, map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [weightDecomposition_apply]
          have ha₂ := weightProj_mem_weightSpace (R := K) (G := G) k a₂
          rw [btMidSwap_btmul_of_mem_weightSpace ha₂ a₁ b₁ b₂, btMapLin_btmul, btMapLin_btmul,
            btMapLin_btmul, btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply, LinearMap.id_apply,
            LinearMap.id_apply, btMidSwap_btmul_of_mem_weightSpace ha₂ (Δ a₁) (Δ b₁) b₂, hact]
  have hnatR : ∀ z : BraidedTensor K G (BraidedTensor K G A A) (BraidedTensor K G A A),
      btMapLin LinearMap.id (btMapLin Δ Δ) (btMidSwap (K := K) (G := G) z) =
        btMidSwap (K := K) (G := G)
          (btMapLin (btMapLin LinearMap.id Δ) (btMapLin LinearMap.id Δ) z) :=
    btMidSwap_btMapLin_right Δ Δ hwt
  refine BraidedTensor.linearMap_ext fun x y ↦ ?_
  dsimp only [comul2]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, btMapLin_btmul]
  have hcompL : btMapLin (G := G) (btMidSwap (K := K) (G := G) ∘ₗ btMapLin Δ Δ)
        (LinearMap.id (R := K) (M := BraidedTensor K G A A)) =
      btMapLin (G := G) (btMidSwap (K := K) (G := G)) LinearMap.id ∘ₗ
        btMapLin (G := G) (btMapLin Δ Δ) LinearMap.id := by
    simpa using btMapLin_comp (G := G) (btMidSwap (K := K) (G := G))
      (LinearMap.id (R := K) (M := BraidedTensor K G A A)) (btMapLin Δ Δ) LinearMap.id
  have hcompR : btMapLin (G := G) (LinearMap.id (R := K) (M := BraidedTensor K G A A))
        (btMidSwap (K := K) (G := G) ∘ₗ btMapLin Δ Δ) =
      btMapLin (G := G) LinearMap.id (btMidSwap (K := K) (G := G)) ∘ₗ
        btMapLin (G := G) LinearMap.id (btMapLin Δ Δ) := by
    simpa using btMapLin_comp (G := G) (LinearMap.id (R := K) (M := BraidedTensor K G A A))
      (btMidSwap (K := K) (G := G)) LinearMap.id (btMapLin Δ Δ)
  rw [hcompL, hcompR, LinearMap.comp_apply, LinearMap.comp_apply, hnatL, hnatR,
    btMapLin_btmul, btMapLin_btmul, btMidSwap_pentagon, hco x, hco y]

/-- Braided anti-multiplicativity of `ydAntipode`: `S(a * b) = S(g • b) * S(a)` for `a ∈ B_g`. -/
theorem ydAntipode_mul_of_mem_weightSpace {g : G} {a : YDNicholsAlgebra K G V}
    (ha : a ∈ weightSpace K G (YDNicholsAlgebra K G V) g) (b : YDNicholsAlgebra K G V) :
    ydAntipode K G V (a * b) =
      ydAntipode K G V (MonoidAlgebra.single g (1 : K) • b) * ydAntipode K G V a := by
  let comul2 :
      BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) →ₗ[K]
        BraidedTensor K G
          (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
          (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)) :=
    btMidSwap (K := K) (G := G) ∘ₗ
      btMapLin (ydComul K G V).toLinearMap (ydComul K G V).toLinearMap
  let conv2 (f h : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) →ₗ[K]
      YDNicholsAlgebra K G V) :
      BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) →ₗ[K]
        YDNicholsAlgebra K G V :=
    btmulMul ∘ₗ btMapLin f h ∘ₗ comul2
  let ε2 : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) →ₗ[K]
      YDNicholsAlgebra K G V :=
    (Algebra.linearMap K (YDNicholsAlgebra K G V)).comp
      (LinearMap.mul' K K ∘ₗ TensorProduct.map (ydCounit K G V).toLinearMap
        (ydCounit K G V).toLinearMap ∘ₗ
        (BraidedTensor.toTensorEquiv K G (YDNicholsAlgebra K G V)
          (YDNicholsAlgebra K G V)).toLinearMap)
  have hε2 : ∀ x y : YDNicholsAlgebra K G V, ε2 (BraidedTensor.btmul x y) =
      algebraMap K (YDNicholsAlgebra K G V) (ydCounit K G V x * ydCounit K G V y) :=
    fun _ _ ↦ rfl
  let L : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) →ₗ[K]
      YDNicholsAlgebra K G V := ydAntipode K G V ∘ₗ btmulMul
  let R : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) →ₗ[K]
      YDNicholsAlgebra K G V :=
    btmulMul ∘ₗ btMapLin (ydAntipode K G V) (ydAntipode K G V) ∘ₗ btSwap
  have hmul_comul2 :
      ∀ x : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
      btMapLin (btmulMul (K := K) (G := G)) (btmulMul (K := K) (G := G)) (comul2 x) =
        ydComul K G V (btmulMul x) := by
    have hstep : ∀ z₁ z₂ : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
        btMapLin (btmulMul (K := K) (G := G)) (btmulMul (K := K) (G := G))
          (btMidSwap (K := K) (G := G) (BraidedTensor.btmul z₁ z₂)) = z₁ * z₂ := fun z₁ z₂ ↦ by
      induction z₁ using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, add_mul, h₁, h₂]
      | btmul_case a₁ a₂ =>
        induction z₂ using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [BraidedTensor.btmul_add, map_add, mul_add, h₁, h₂]
        | btmul_case b₁ b₂ =>
          rw [← weightDecomposition_sum (R := K) (G := G) a₂, Finsupp.sum,
            BraidedTensor.btmul_sum, BraidedTensor.sum_btmul, map_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [weightDecomposition_apply]
          have ha₂ := weightProj_mem_weightSpace (R := K) (G := G) k a₂
          rw [btMidSwap_btmul_of_mem_weightSpace ha₂ a₁ b₁ b₂, btMapLin_btmul, btmulMul_btmul,
            btmulMul_btmul, BraidedTensor.btmul_mul_btmul_of_mem_weightSpace ha₂]
    intro x
    induction x using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case x y =>
      dsimp only [comul2]
      rw [LinearMap.comp_apply, btMapLin_btmul, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, btmulMul_btmul, map_mul, hstep]
  have hL_inv : conv2 L btmulMul = ε2 := by
    refine BraidedTensor.linearMap_ext fun x y ↦ ?_
    dsimp only [conv2, L]
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    have hcomp : btMapLin (G := G) (ydAntipode K G V ∘ₗ btmulMul (K := K) (G := G))
        (btmulMul (K := K) (G := G)) =
        btMapLin (G := G) (ydAntipode K G V)
            (LinearMap.id (R := K) (M := YDNicholsAlgebra K G V)) ∘ₗ
          btMapLin (G := G) (btmulMul (K := K) (G := G)) (btmulMul (K := K) (G := G)) := by
      simpa [LinearMap.id_comp] using
        btMapLin_comp (G := G) (ydAntipode K G V)
          (LinearMap.id (R := K) (M := YDNicholsAlgebra K G V))
          (btmulMul (K := K) (G := G)) (btmulMul (K := K) (G := G))
    rw [hcomp, LinearMap.comp_apply, hmul_comul2, btmulMul_btmul, ← ydConvAlg_apply]
    have hl := LinearMap.congr_fun (ydAntipode_conv_left (K := K) (G := G) (V := V)) (x * y)
    simpa [hε2] using hl
  have hR_inv : conv2 btmulMul R = ε2 := by
    refine BraidedTensor.linearMap_ext fun x y ↦ ?_
    dsimp only [conv2, comul2]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, btMapLin_btmul,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]
    have hstep : ∀ z₁ : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
        btmulMul (btMapLin btmulMul R
            (btMidSwap (K := K) (G := G) (BraidedTensor.btmul z₁ (ydComul K G V y)))) =
          ydCounit K G V y • btmulMul (btMapLin LinearMap.id (ydAntipode K G V) z₁) := fun z₁ ↦ by
      induction z₁ using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, smul_add, h₁, h₂]
      | btmul_case a₁ a₂ =>
        rw [← weightDecomposition_sum (R := K) (G := G) a₂, Finsupp.sum,
          BraidedTensor.btmul_sum, BraidedTensor.sum_btmul, map_sum, map_sum, map_sum,
          map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [weightDecomposition_apply]
        have ha₂ := weightProj_mem_weightSpace (R := K) (G := G) k a₂
        set a₂k := weightProj K G (YDNicholsAlgebra K G V) k a₂
        have hinner : ∀ z₂ : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
            btmulMul (btMapLin btmulMul R
              (btMidSwap (K := K) (G := G)
                (BraidedTensor.btmul (BraidedTensor.btmul a₁ a₂k) z₂))) =
              a₁ * (MonoidAlgebra.single k (1 : K) •
                btmulMul (K := K) (G := G) (btMapLin LinearMap.id (ydAntipode K G V) z₂)) *
                ydAntipode K G V a₂k := fun z₂ ↦ by
          induction z₂ using BraidedTensor.inductionOn with
          | add_case _ _ h₁ h₂ =>
            simp only [BraidedTensor.btmul_add, map_add, smul_add, mul_add, add_mul, h₁, h₂]
          | btmul_case b₁ b₂ =>
            rw [btMidSwap_btmul_of_mem_weightSpace ha₂ a₁ b₁ b₂, btMapLin_btmul, btmulMul_btmul,
              btmulMul_btmul]
            dsimp only [R]
            rw [LinearMap.comp_apply, LinearMap.comp_apply, btSwap_btmul_of_mem_weightSpace ha₂,
              btMapLin_btmul, btmulMul_btmul, ydAntipode_single_one_smul, btMapLin_btmul,
              btmulMul_btmul, LinearMap.id_apply, IsYDAlgebra.smul_mul]
            simp only [mul_assoc]
        rw [hinner (ydComul K G V y), ← ydConvAlg_apply]
        have hr := LinearMap.congr_fun (ydAntipode_conv_right (K := K) (G := G) (V := V)) y
        rw [hr, ydUnitCounitAlg_apply, Algebra.algebraMap_eq_smul_one, single_one_smul_smul,
          IsYDAlgebra.smul_one, mul_smul_comm, mul_one, smul_mul_assoc, btMapLin_btmul,
          btmulMul_btmul, LinearMap.id_apply]
    rw [hstep (ydComul K G V x), ← ydConvAlg_apply]
    have hr := LinearMap.congr_fun (ydAntipode_conv_right (K := K) (G := G) (V := V)) x
    rw [hr, ydUnitCounitAlg_apply, hε2, Algebra.smul_def, ← map_mul, mul_comm (ydCounit K G V y)]
  have hL_unit : conv2 L ε2 = L := by
    refine BraidedTensor.linearMap_ext fun x y ↦ ?_
    have hstep : ∀ z₁ z₂ : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
        btmulMul (btMapLin L ε2 (btMidSwap (K := K) (G := G) (BraidedTensor.btmul z₁ z₂))) =
          L (BraidedTensor.btmul
            (BraidedTensor.counitRight (ydCounit K G V)
              (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb) z₁)
            (BraidedTensor.counitRight (ydCounit K G V)
              (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb) z₂)) := fun z₁ z₂ ↦ by
      induction z₁ using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ =>
        simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
      | btmul_case a₁ a₂ =>
        induction z₂ using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ =>
          simp only [BraidedTensor.btmul_add, map_add, h₁, h₂]
        | btmul_case b₁ b₂ =>
          rw [← weightDecomposition_sum (R := K) (G := G) a₂, Finsupp.sum,
            BraidedTensor.btmul_sum, BraidedTensor.sum_btmul, map_sum, map_sum, map_sum,
            map_sum, BraidedTensor.sum_btmul, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [weightDecomposition_apply]
          have ha₂ := weightProj_mem_weightSpace (R := K) (G := G) k a₂
          rw [btMidSwap_btmul_of_mem_weightSpace ha₂ a₁ b₁ b₂, btMapLin_btmul, btmulMul_btmul,
            hε2, BraidedTensor.counitRight_btmul, BraidedTensor.counitRight_btmul]
          by_cases hk : k = 1
          · subst hk
            rw [single_one_one_smul, ← Algebra.commutes, ← Algebra.smul_def,
              BraidedTensor.smul_btmul, BraidedTensor.btmul_smul, map_smul, map_smul, smul_smul,
              mul_comm]
          · simp [ydCounit_eq_zero_of_mem_weightSpace hk ha₂]
    dsimp only [conv2, comul2]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, btMapLin_btmul,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hstep, counitRight_ydComul,
      counitRight_ydComul]
  have hR_unit : conv2 ε2 R = R := by
    refine BraidedTensor.linearMap_ext fun x y ↦ ?_
    have hstep : ∀ z₁ z₂ : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
        btmulMul (btMapLin ε2 R (btMidSwap (K := K) (G := G) (BraidedTensor.btmul z₁ z₂))) =
          R (BraidedTensor.btmul
            (BraidedTensor.counitLeft (ydCounit K G V)
              (ydCounit_single_one_smul (K := K) (G := G)) z₁)
            (BraidedTensor.counitLeft (ydCounit K G V)
              (ydCounit_single_one_smul (K := K) (G := G)) z₂)) := fun z₁ z₂ ↦ by
      induction z₁ using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ =>
        simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
      | btmul_case a₁ a₂ =>
        induction z₂ using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ =>
          simp only [BraidedTensor.btmul_add, map_add, h₁, h₂]
        | btmul_case b₁ b₂ =>
          rw [← weightDecomposition_sum (R := K) (G := G) a₂, Finsupp.sum,
            BraidedTensor.btmul_sum, BraidedTensor.sum_btmul, map_sum, map_sum, map_sum,
            map_sum, BraidedTensor.sum_btmul, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [weightDecomposition_apply]
          have ha₂ := weightProj_mem_weightSpace (R := K) (G := G) k a₂
          rw [btMidSwap_btmul_of_mem_weightSpace ha₂ a₁ b₁ b₂, btMapLin_btmul, btmulMul_btmul,
            hε2, ydCounit_single_one_smul, BraidedTensor.counitLeft_btmul,
            BraidedTensor.counitLeft_btmul, ← Algebra.smul_def, BraidedTensor.smul_btmul,
            BraidedTensor.btmul_smul, map_smul, map_smul, smul_smul]
    dsimp only [conv2, comul2]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, btMapLin_btmul,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hstep, counitLeft_ydComul,
      counitLeft_ydComul]
  have hcomul2_coassoc :
      (btAssoc K G
        (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
        (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
        (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))).toLinearMap ∘ₗ
        btMapLin comul2 LinearMap.id ∘ₗ comul2 =
        btMapLin LinearMap.id comul2 ∘ₗ comul2 :=
    btMidSwap_coassoc (ydComul K G V).toLinearMap
      (fun g x ↦ ydComul_single_one_smul g x) (fun _ _ h ↦ ydComul_mem_weightSpace h)
      (fun x ↦ btAssoc_btMapLin_ydComul x)
  have hassoc : conv2 (conv2 L btmulMul) R = conv2 L (conv2 btmulMul R) := by
    let mul3L : BraidedTensor K G
        (BraidedTensor K G
          (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
          (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)))
        (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)) →ₗ[K]
        YDNicholsAlgebra K G V :=
      btmulMul ∘ₗ btMapLin (btmulMul ∘ₗ btMapLin L btmulMul) R
    let mul3R : BraidedTensor K G
        (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
        (BraidedTensor K G
          (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
          (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))) →ₗ[K]
        YDNicholsAlgebra K G V :=
      btmulMul ∘ₗ btMapLin L (btmulMul ∘ₗ btMapLin btmulMul R)
    have hmul3 : mul3R ∘ₗ (btAssoc K G
        (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
        (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
        (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))).toLinearMap =
        mul3L := by
      refine BraidedTensor.linearMap_ext fun uv w ↦ ?_
      induction uv using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
      | btmul_case u v =>
        dsimp only [mul3R, mul3L]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, btAssoc_btmul,
          btMapLin_btmul, btmulMul_btmul, mul_assoc]
    have h1 : btMapLin (G := G) (conv2 L btmulMul) R =
        btMapLin (G := G) (btmulMul ∘ₗ btMapLin L btmulMul) R ∘ₗ
          btMapLin (G := G) comul2 LinearMap.id := by
      simpa [conv2, LinearMap.comp_assoc] using
        btMapLin_comp (G := G) (btmulMul ∘ₗ btMapLin L btmulMul) R comul2 LinearMap.id
    have h2 : btMapLin (G := G) L (conv2 btmulMul R) =
        btMapLin (G := G) L (btmulMul ∘ₗ btMapLin btmulMul R) ∘ₗ
          btMapLin (G := G) LinearMap.id comul2 := by
      simpa [conv2, LinearMap.comp_assoc] using
        btMapLin_comp (G := G) L (btmulMul ∘ₗ btMapLin btmulMul R) LinearMap.id comul2
    refine LinearMap.ext fun z ↦ ?_
    change btmulMul (btMapLin (conv2 L btmulMul) R (comul2 z)) =
      btmulMul (btMapLin L (conv2 btmulMul R) (comul2 z))
    rw [h1, h2]
    have hco := LinearMap.congr_fun hcomul2_coassoc z
    have hm := LinearMap.congr_fun hmul3 (btMapLin comul2 LinearMap.id (comul2 z))
    dsimp only [mul3L, mul3R] at hm
    simp only [LinearMap.comp_apply] at hco hm ⊢
    rw [← hm, hco]
  have hLR : L = R := by
    rw [← hL_unit, ← hR_inv, ← hassoc, hL_inv, hR_unit]
  have h1 := LinearMap.congr_fun hLR (BraidedTensor.btmul a b)
  simpa [L, R, btSwap_btmul_of_mem_weightSpace ha] using h1

omit [Group G] in
private theorem btAssoc_symm_btMapLin_btAssoc {A B C D : Type*}
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    [AddCommMonoid C] [Module K C] [AddCommMonoid D] [Module K D]
    (a : A) (b : B) (c : C) (d : D) :
    (btAssoc K G A B (BraidedTensor K G C D)).symm
      (btMapLin LinearMap.id (btAssoc K G B C D).toLinearMap
        (BraidedTensor.btmul a (BraidedTensor.btmul (BraidedTensor.btmul b c) d))) =
      BraidedTensor.btmul (BraidedTensor.btmul a b) (BraidedTensor.btmul c d) := rfl

omit [Group G] in
private theorem btAssoc_btMapLin_symm_undo {A B C D : Type*}
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    [AddCommMonoid C] [Module K C] [AddCommMonoid D] [Module K D]
    (w : BraidedTensor K G (BraidedTensor K G A B) (BraidedTensor K G C D)) :
    (btAssoc K G A B (BraidedTensor K G C D)).symm
      (btMapLin LinearMap.id (btAssoc K G B C D).toLinearMap
        (btMapLin LinearMap.id (btAssoc K G B C D).symm.toLinearMap
          (btAssoc K G A B (BraidedTensor K G C D) w))) = w := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case u v =>
    induction u using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
    | btmul_case a b =>
      induction v using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [BraidedTensor.btmul_add, map_add, h₁, h₂]
      | btmul_case c d => rfl

omit [Group G] in
private theorem btAssoc_btMapLin_id_right {A B C D : Type*}
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    [AddCommMonoid C] [Module K C] [AddCommMonoid D] [Module K D]
    (f : C →ₗ[K] D) (z : BraidedTensor K G (BraidedTensor K G A B) C) :
    btAssoc K G A B D (btMapLin LinearMap.id f z) =
      btMapLin LinearMap.id (btMapLin LinearMap.id f) (btAssoc K G A B C z) := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case u c =>
    induction u using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
    | btmul_case _ _ => rfl

private theorem ydComul_ydAntipode_coact {A : Type*} [Ring A] [Algebra K A]
    [Module (MonoidAlgebra K G) A] [IsScalarTower K (MonoidAlgebra K G) A]
    [TauCeti.Comodule K (MonoidAlgebra K G) A] [YetterDrinfeldModule K G A] [IsYDAlgebra K G A]
    (S : A →ₗ[K] A) (hS : ∀ g a, a ∈ weightSpace K G A g → S a ∈ weightSpace K G A g)
    (b₁ b₄ : A) (z : BraidedTensor K G A A) :
    btmulMul (K := K) (G := G)
      (btMapLin LinearMap.id (btSwap (K := K) (G := G) ∘ₗ btMapLin S S)
        ((btAssoc K G A A (BraidedTensor K G A A)).symm.toLinearMap
          (btMapLin LinearMap.id (btAssoc K G A A A).toLinearMap
            (BraidedTensor.btmul b₁ (BraidedTensor.btmul z b₄))))) =
      TensorProduct.lift (LinearMap.mk₂ K
        (fun (y : A) (r : MonoidAlgebra K G) ↦ BraidedTensor.btmul (b₁ * (r • S b₄)) y)
        (fun y₁ y₂ r ↦ BraidedTensor.btmul_add _ y₁ y₂)
        (fun c y r ↦ BraidedTensor.btmul_smul c _ y)
        (fun y r₁ r₂ ↦ by rw [add_smul, mul_add, BraidedTensor.add_btmul])
        (fun c y r ↦ by rw [smul_assoc, mul_smul_comm, BraidedTensor.smul_btmul]))
        (((btmulMul (K := K) (G := G) ∘ₗ btMapLin LinearMap.id S).rTensor (MonoidAlgebra K G))
          (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) z)) := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ =>
    simp only [BraidedTensor.add_btmul, BraidedTensor.btmul_add, map_add, h₁, h₂]
  | btmul_case b₂ b₃ =>
    rw [← weightDecomposition_sum (R := K) (G := G) b₂,
      ← weightDecomposition_sum (R := K) (G := G) b₃, Finsupp.sum, Finsupp.sum,
      BraidedTensor.sum_btmul_sum, BraidedTensor.sum_btmul, BraidedTensor.btmul_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [BraidedTensor.sum_btmul, BraidedTensor.btmul_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightDecomposition_apply, weightDecomposition_apply]
    have hb₂ := weightProj_mem_weightSpace (R := K) (G := G) l b₂
    have hb₃ := weightProj_mem_weightSpace (R := K) (G := G) k b₃
    have hS₃ := hS k _ hb₃
    rw [LinearEquiv.coe_toLinearMap, btAssoc_symm_btMapLin_btAssoc, btMapLin_btmul,
      LinearMap.id_apply, LinearMap.comp_apply, btMapLin_btmul,
      btSwap_btmul_of_mem_weightSpace hS₃, btmulMul_btmul,
      BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hb₂, ← mul_smul,
      MonoidAlgebra.single_mul_single, one_mul,
      mem_weightSpace.mp (BraidedTensor.btmul_mem_weightSpace hb₂ hb₃), LinearMap.rTensor_tmul,
      LinearMap.comp_apply, btMapLin_btmul, btmulMul_btmul, LinearMap.id_apply,
      TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- Braided anti-comultiplicativity of `ydAntipode`:
`Δ(S b) = btSwap ((S ⊗ S)(Δ b))`. -/
theorem ydComul_ydAntipode (b : YDNicholsAlgebra K G V) :
    ydComul K G V (ydAntipode K G V b) =
      btSwap (K := K) (G := G)
        (btMapLin (ydAntipode K G V) (ydAntipode K G V) (ydComul K G V b)) := by
  let L : YDNicholsAlgebra K G V →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) :=
    (ydComul K G V).toLinearMap ∘ₗ ydAntipode K G V
  let R : YDNicholsAlgebra K G V →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) :=
    btSwap (K := K) (G := G) ∘ₗ btMapLin (ydAntipode K G V) (ydAntipode K G V) ∘ₗ
      (ydComul K G V).toLinearMap
  have hL : ydConvAlg L (ydComul K G V).toLinearMap =
      ydUnitCounitAlg K G V
        (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)) := by
    change ydConvAlg ((ydComul K G V).toLinearMap ∘ₗ ydAntipode K G V)
      ((ydComul K G V).toLinearMap ∘ₗ LinearMap.id) = _
    rw [← ydConvAlg_algHom_comp (ydComul K G V) (ydAntipode K G V) LinearMap.id,
      ydAntipode_conv_left]
    ext x; simp
  have hR : ydConvAlg (ydComul K G V).toLinearMap R =
      ydUnitCounitAlg K G V
        (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)) := by
    let Ψ : BraidedTensor K G (YDNicholsAlgebra K G V)
        (BraidedTensor K G
          (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
          (YDNicholsAlgebra K G V)) →ₗ[K]
        BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V) :=
      btmulMul (K := K) (G := G) ∘ₗ
        btMapLin LinearMap.id
          (btSwap (K := K) (G := G) ∘ₗ btMapLin (ydAntipode K G V) (ydAntipode K G V)) ∘ₗ
        (btAssoc K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)
          (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))).symm.toLinearMap ∘ₗ
        btMapLin LinearMap.id
          (btAssoc K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)
            (YDNicholsAlgebra K G V)).toLinearMap
    have h4 : ∀ x : YDNicholsAlgebra K G V,
        btMapLin LinearMap.id
            (btAssoc K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)
              (YDNicholsAlgebra K G V)).symm.toLinearMap
            (btAssoc K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)
              (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
              (btMapLin (ydComul K G V).toLinearMap (ydComul K G V).toLinearMap
                (ydComul K G V x))) =
          btMapLin LinearMap.id (btMapLin (ydComul K G V).toLinearMap LinearMap.id)
            (btMapLin LinearMap.id (ydComul K G V).toLinearMap (ydComul K G V x)) :=
      fun x ↦ by
        have hsplit : btMapLin (ydComul K G V).toLinearMap (ydComul K G V).toLinearMap
            (ydComul K G V x) =
            btMapLin LinearMap.id (ydComul K G V).toLinearMap
              (btMapLin (ydComul K G V).toLinearMap LinearMap.id (ydComul K G V x)) := by
          simpa using LinearMap.congr_fun
            (btMapLin_comp LinearMap.id (ydComul K G V).toLinearMap
              (ydComul K G V).toLinearMap LinearMap.id) (ydComul K G V x)
        rw [hsplit, btAssoc_btMapLin_id_right, btAssoc_btMapLin_ydComul x]
        have hstep : ∀ u : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
            btMapLin LinearMap.id
                (btAssoc K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)
                  (YDNicholsAlgebra K G V)).symm.toLinearMap
                (btMapLin LinearMap.id (btMapLin LinearMap.id (ydComul K G V).toLinearMap)
                  (btMapLin LinearMap.id (ydComul K G V).toLinearMap u)) =
              btMapLin LinearMap.id (btMapLin (ydComul K G V).toLinearMap LinearMap.id)
                (btMapLin LinearMap.id (ydComul K G V).toLinearMap u) :=
          fun u ↦ by
            induction u using BraidedTensor.inductionOn with
            | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
            | btmul_case b₁ y =>
              rw [btMapLin_btmul, btMapLin_btmul, btMapLin_btmul, btMapLin_btmul,
                LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply,
                LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply]
              congr 1
              exact (btAssoc K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)
                (YDNicholsAlgebra K G V)).symm_apply_eq.mpr (btAssoc_btMapLin_ydComul y).symm
        exact hstep (ydComul K G V x)
    have hΨ_Δ : ∀ (b₁ c b₄ : YDNicholsAlgebra K G V),
        Ψ (BraidedTensor.btmul b₁ (BraidedTensor.btmul (ydComul K G V c) b₄)) =
          ydCounit K G V c • BraidedTensor.btmul (b₁ * ydAntipode K G V b₄) 1 := fun b₁ c b₄ ↦ by
      rw [← weightDecomposition_sum (R := K) (G := G) c, Finsupp.sum, map_sum,
        BraidedTensor.sum_btmul, BraidedTensor.btmul_sum, map_sum, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [weightDecomposition_apply]
      have hcg := weightProj_mem_weightSpace (R := K) (G := G) g c
      dsimp only [Ψ]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        ydComul_ydAntipode_coact (ydAntipode K G V) (fun _ _ h ↦ ydAntipode_mem_weightSpace h),
        mem_weightSpace.mp (ydComul_mem_weightSpace hcg), LinearMap.rTensor_tmul,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.comp_apply, ← ydConvAlg_apply]
      have hr := LinearMap.congr_fun (ydAntipode_conv_right (K := K) (G := G) (V := V))
        (weightProj K G (YDNicholsAlgebra K G V) g c)
      rw [hr, ydUnitCounitAlg_apply]
      by_cases hg : g = 1
      · subst hg
        rw [single_one_one_smul, Algebra.algebraMap_eq_smul_one, BraidedTensor.btmul_smul]
      · rw [ydCounit_eq_zero_of_mem_weightSpace hg hcg, map_zero, BraidedTensor.btmul_zero,
          zero_smul]
    have hΨ_mid : ∀ (b₁ : YDNicholsAlgebra K G V)
        (w : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)),
        Ψ (BraidedTensor.btmul b₁ (btMapLin (ydComul K G V).toLinearMap LinearMap.id w)) =
          BraidedTensor.btmul (b₁ * ydAntipode K G V (BraidedTensor.counitLeft (ydCounit K G V)
            (ydCounit_single_one_smul (K := K) (G := G)) w)) 1 := fun b₁ w ↦ by
      induction w using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ =>
        simp only [map_add, BraidedTensor.btmul_add, mul_add, BraidedTensor.add_btmul, h₁, h₂]
      | btmul_case c b₄ =>
        rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, hΨ_Δ,
          BraidedTensor.counitLeft_btmul, map_smul, mul_smul_comm, BraidedTensor.smul_btmul]
    have hΨ_outer : ∀ u : BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V),
        Ψ (btMapLin LinearMap.id (btMapLin (ydComul K G V).toLinearMap LinearMap.id)
            (btMapLin LinearMap.id (ydComul K G V).toLinearMap u)) =
          BraidedTensor.btmul (btmulMul (btMapLin LinearMap.id (ydAntipode K G V) u)) 1 :=
      fun u ↦ by
        induction u using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, BraidedTensor.add_btmul, h₁, h₂]
        | btmul_case b₁ y =>
          rw [btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply, LinearMap.id_apply,
            AlgHom.toLinearMap_apply, hΨ_mid, counitLeft_ydComul, btMapLin_btmul, btmulMul_btmul,
            LinearMap.id_apply]
    refine LinearMap.ext fun x ↦ ?_
    rw [ydConvAlg_apply]
    have hRcomp : btMapLin (G := G) (ydComul K G V).toLinearMap R =
        btMapLin (G := G) LinearMap.id
            (btSwap (K := K) (G := G) ∘ₗ btMapLin (ydAntipode K G V) (ydAntipode K G V)) ∘ₗ
          btMapLin (G := G) (ydComul K G V).toLinearMap (ydComul K G V).toLinearMap := by
      simpa [R, LinearMap.comp_assoc] using btMapLin_comp (G := G) LinearMap.id
        (btSwap (K := K) (G := G) ∘ₗ btMapLin (ydAntipode K G V) (ydAntipode K G V))
        (ydComul K G V).toLinearMap (ydComul K G V).toLinearMap
    rw [hRcomp, LinearMap.comp_apply]
    have hundo : btmulMul (K := K) (G := G) (btMapLin LinearMap.id
        (btSwap (K := K) (G := G) ∘ₗ btMapLin (ydAntipode K G V) (ydAntipode K G V))
        (btMapLin (ydComul K G V).toLinearMap (ydComul K G V).toLinearMap (ydComul K G V x))) =
        Ψ (btMapLin LinearMap.id
          (btAssoc K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)
            (YDNicholsAlgebra K G V)).symm.toLinearMap
          (btAssoc K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V)
            (BraidedTensor K G (YDNicholsAlgebra K G V) (YDNicholsAlgebra K G V))
            (btMapLin (ydComul K G V).toLinearMap (ydComul K G V).toLinearMap
              (ydComul K G V x)))) := by
      dsimp only [Ψ]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, btAssoc_btMapLin_symm_undo]
    rw [hundo, h4, hΨ_outer, ← ydConvAlg_apply]
    have hr := LinearMap.congr_fun (ydAntipode_conv_right (K := K) (G := G) (V := V)) x
    rw [hr, ydUnitCounitAlg_apply, ydUnitCounitAlg_apply, BraidedTensor.algebraMap_apply]
  exact LinearMap.congr_fun (ydConvAlg_unique hL hR) b

end ConvolutionAndAntipode

end NicholsAlgebra
