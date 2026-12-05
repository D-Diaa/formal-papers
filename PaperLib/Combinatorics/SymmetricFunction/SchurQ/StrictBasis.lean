module

public import PaperLib.Combinatorics.SymmetricFunction.SchurQ.Algebra

import PaperLib.Combinatorics.SymmetricFunction.SkewJacobiTrudi
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Strict Partition Bases, Rational Odd Generators, and Skew Schur $Q$-Functions

Building on `SchurQ.SchurQAlg` (`PaperLib.Combinatorics.SymmetricFunction.SchurQ.Algebra`), this
module establishes the graded strict-partition basis of $\Omega_R$ over **every** commutative ring
`R`, the rational polynomial presentation $\Omega_{\mathbb{Q}} \simeq_{\mathbb{Q}}
\mathbb{Q}[q_1, q_3, \dots]$ contrasted with $\mathbb{Z}[q_1, q_3, \dots] \subsetneq
\Omega_{\mathbb{Z}}$, and skew Schur $Q$-functions in $\Omega_R$ via `Nat.Partition.distincts`,
Glaisher's `Nat.Partition.card_odds_eq_card_distincts`, and universal integer coordinate lifting.

## Main declarations

- `SchurQ.degreeSubmodule`, `SchurQ.qStrictBasisDegree`, `SchurQ.qStrictBasis`,
  `SchurQ.degreeSubmodule_isInternal`, `SchurQ.toSym_injective_rat`, `SchurQ.toSym_injective_int`,
  `SchurQ.schurQSubalgebraEquiv`, `SchurQ.instIsDomainInt`, `SchurQ.instCharZeroInt`
- `SchurQ.oddPolyAlgHom`, `SchurQ.oddMonomialWeight`, `SchurQ.oddSpecEquiv`, `SchurQ.oddSpecHom`,
  `SchurQ.mem_range_oddPolyAlgHom_iff`, `SchurQ.qGen_two_notMem_range_oddPolyAlgHom`
- `SchurQ.skewSchurQ`, `SchurQ.skewSchurQ_transpose`, `SchurQ.skewSchurQ_eq_det_qGen`,
  `SchurQ.skewSchurQ_map`, `SchurQ.toSym_skewSchurQ`, `SchurQ.specialization_toSym_skewSchurQ`
-/

public section

namespace SchurQ

open TauCeti DirectSum Finset MvPolynomial
open Nat.Partition (distincts odds)
open YoungDiagram (ofPartition)

/-! ### Part 3: Graded structure and strict partition basis over every commutative ring `R` -/

section DegreeSubmodule

variable (R : Type*) [CommRing R]

/-- **The degree-$n$ homogeneous component** of `SchurQAlg R`: image of $\Lambda_R^n$ under
`thetaHom R`. -/
noncomputable def degreeSubmodule (n : ℕ) : Submodule R (SchurQAlg R) :=
  Submodule.map
    ((thetaHom R).toLinearMap.comp (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n)) ⊤

/-- Definitional expansion of `SchurQ.degreeSubmodule`. -/
theorem degreeSubmodule_def (n : ℕ) :
    degreeSubmodule R n = Submodule.map ((thetaHom R).toLinearMap.comp
      (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n)) ⊤ := (rfl)

variable {R}

theorem mem_degreeSubmodule_iff {n : ℕ} {x : SchurQAlg R} :
    x ∈ degreeSubmodule R n ↔ ∃ f : stableSymmetricSubmodule R n,
      thetaHom R (DirectSum.of _ n f) = x := by
  simp only [degreeSubmodule_def, Submodule.mem_map, Submodule.mem_top, true_and,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]; rfl

/-- Every generator `qGen R n` belongs to `degreeSubmodule R n`. -/
theorem qGen_mem_degreeSubmodule (n : ℕ) : qGen R n ∈ degreeSubmodule R n :=
  mem_degreeSubmodule_iff.mpr ⟨stableHsymm R n, (qGen_def R n).symm⟩

/-- Every partition product `qPartition R μ` ($\mu \vdash n$) belongs to `degreeSubmodule R n`. -/
theorem qPartition_mem_degreeSubmodule {n : ℕ} (μ : n.Partition) :
    qPartition R μ ∈ degreeSubmodule R n :=
  mem_degreeSubmodule_iff.mpr ⟨stableHsymmPart R μ, thetaHom_of_stableHsymmPart R μ⟩

/-- Graded multiplication: $\Omega_R^m \cdot \Omega_R^n \subseteq \Omega_R^{m+n}$. -/
theorem mul_mem_degreeSubmodule {m n : ℕ} {x y : SchurQAlg R}
    (hx : x ∈ degreeSubmodule R m) (hy : y ∈ degreeSubmodule R n) :
    x * y ∈ degreeSubmodule R (m + n) := by
  obtain ⟨f, rfl⟩ := mem_degreeSubmodule_iff.mp hx; obtain ⟨g, rfl⟩ := mem_degreeSubmodule_iff.mp hy
  exact mem_degreeSubmodule_iff.mpr ⟨stableSymmetricMul R m n f g, by
    rw [← map_mul, DirectSum.of_mul_of]; rfl⟩

/-- For `x ∈ degreeSubmodule R n`, `toSym R x` vanishes in every degree `m ≠ n`. -/
theorem toSym_mem_degreeSubmodule_apply_ne {n m : ℕ} (hmn : m ≠ n) {x : SchurQAlg R}
    (hx : x ∈ degreeSubmodule R n) : toSym R x m = 0 := by
  obtain ⟨f, rfl⟩ := mem_degreeSubmodule_iff.mp hx
  rw [toSym_thetaHom, thetaEndo_of_eq_of n f, DirectSum.of_eq_of_ne _ _ _ hmn]

end DegreeSubmodule

section StrictBasis

/-- `qPartition R μ` packaged as a member of `degreeSubmodule R n`. -/
noncomputable def qPartitionDeg (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    degreeSubmodule R n := ⟨qPartition R μ, qPartition_mem_degreeSubmodule μ⟩

/-- Definitional expansion of `SchurQ.qPartitionDeg`. -/
theorem qPartitionDeg_def (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    qPartitionDeg R μ = ⟨qPartition R μ, qPartition_mem_degreeSubmodule μ⟩ := (rfl)

@[simp, grind =] theorem coe_qPartitionDeg (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    (qPartitionDeg R μ : SchurQAlg R) = qPartition R μ := (rfl)

private def partSumSq {n : ℕ} (μ : n.Partition) : ℕ := (μ.parts.map fun a ↦ a ^ 2).sum

private lemma multiset_sumSq_le_sq_sum (s : Multiset ℕ) :
    (s.map fun a ↦ a ^ 2).sum ≤ s.sum ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, add_sq]
    linarith [Nat.zero_le (2 * a * s.sum)]

private lemma partSumSq_le {n : ℕ} (μ : n.Partition) : partSumSq μ ≤ n ^ 2 :=
  (multiset_sumSq_le_sq_sum μ.parts).trans (by rw [μ.parts_sum])

/-- **Spanning by strict partitions over every commutative ring `R`**: every `qPartition R μ` lies
in the `R`-span of `{qPartition R ν | ν ∈ Nat.Partition.distincts n}`. -/
theorem qPartition_mem_span_distincts (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    qPartition R μ ∈ Submodule.span R ((qPartition R) '' (distincts n : Set n.Partition)) := by
  suffices ∀ k : ℕ, ∀ μ : n.Partition, n ^ 2 - partSumSq μ = k →
      qPartition R μ ∈ Submodule.span R ((qPartition R) '' (distincts n : Set n.Partition)) from
    this (n ^ 2 - partSumSq μ) μ rfl
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro μ hμk
    by_cases hnd : μ.parts.Nodup
    · exact Submodule.subset_span ⟨μ, Finset.mem_coe.mpr (by simpa [distincts] using hnd), rfl⟩
    · have hex : ∃ m, 2 ≤ μ.parts.count m := by
        rw [Multiset.nodup_iff_count_le_one] at hnd; push Not at hnd; exact hnd
      obtain ⟨m, hm2⟩ := hex
      have hm_mem : m ∈ μ.parts := Multiset.count_pos.mp (by omega)
      have hm_pos : 1 ≤ m := μ.parts_pos hm_mem
      have hm_mem2 : m ∈ μ.parts.erase m :=
        Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
      let rest : Multiset ℕ := (μ.parts.erase m).erase m
      have hparts : μ.parts = m ::ₘ m ::ₘ rest := by
        rw [Multiset.cons_erase hm_mem2, Multiset.cons_erase hm_mem]
      have hrest_pos : ∀ a ∈ rest, 0 < a := fun a ha ↦
        μ.parts_pos (Multiset.erase_subset _ _ (Multiset.erase_subset _ _ ha))
      have hrest_sum : m + (m + rest.sum) = n := by simpa [hparts] using μ.parts_sum
      have hsq_μ : partSumSq μ = 2 * m ^ 2 + (rest.map fun a ↦ a ^ 2).sum := by
        rw [partSumSq, hparts, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
          Multiset.sum_cons]; ring
      have hqμ : qPartition R μ = qGen R m ^ 2 * (rest.map (qGen R)).prod := by
        rw [qPartition_def, hparts, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
          Multiset.prod_cons, sq, mul_assoc]
      rw [hqμ, qGen_sq R hm_pos, smul_mul_assoc, add_mul, Finset.sum_mul]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
      · rw [← Nat.cast_smul_eq_nsmul R, smul_mul_assoc]; refine Submodule.smul_mem _ (2 : R) ?_
        let μ₀ : n.Partition := ⟨(2 * m) ::ₘ rest, fun {a} ha ↦ by
          rcases Multiset.mem_cons.mp ha with rfl | ha' <;> [omega; exact hrest_pos a ha'],
          by simp; omega⟩
        have hlt : n ^ 2 - partSumSq μ₀ < k := by
          have hsq0 : partSumSq μ₀ = (2 * m) ^ 2 + (rest.map fun a ↦ a ^ 2).sum := by
            simp [partSumSq, μ₀]
          have := partSumSq_le μ₀; have hgt : partSumSq μ < partSumSq μ₀ := by nlinarith
          omega
        rw [← show qPartition R μ₀ = qGen R (2 * m) * (rest.map (qGen R)).prod by
          simp [qPartition_def, μ₀]]
        exact ih _ hlt μ₀ rfl
      · refine Submodule.sum_mem _ fun r hr ↦ ?_
        simp only [mem_Ico] at hr; rw [← Nat.cast_smul_eq_nsmul R, smul_mul_assoc, smul_mul_assoc]
        refine Submodule.smul_mem _ (2 : R) (Submodule.smul_mem _ ((-1 : R) ^ r) ?_)
        let μr : n.Partition := ⟨r ::ₘ (2 * m - r) ::ₘ rest, fun {a} ha ↦ by
          rcases Multiset.mem_cons.mp ha with rfl | ha'
          · omega
          · rcases Multiset.mem_cons.mp ha' with rfl | ha'' <;> [omega; exact hrest_pos a ha''],
          by simp; omega⟩
        have hlt : n ^ 2 - partSumSq μr < k := by
          have hsqr : partSumSq μr = r ^ 2 + (2 * m - r) ^ 2 + (rest.map fun a ↦ a ^ 2).sum := by
            simp [partSumSq, μr, add_assoc]
          have := partSumSq_le μr; have hsub : 2 * m = r + (2 * m - r) := by omega
          have hgt : 2 * m ^ 2 < r ^ 2 + (2 * m - r) ^ 2 := by nlinarith
          omega
        rw [← show qPartition R μr = qGen R r * qGen R (2 * m - r) * (rest.map (qGen R)).prod by
          simp [qPartition_def, μr, mul_assoc]]
        exact ih _ hlt μr rfl

/-- In degree $n$, `degreeSubmodule R n` is spanned by strict partitions
`{qPartitionDeg R μ | μ ∈ Nat.Partition.distincts n}` over every commutative ring `R`. -/
theorem span_distincts_eq_top (R : Type*) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range fun μ : distincts n ↦ qPartitionDeg R μ.1) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, hx⟩ -; obtain ⟨f, rfl⟩ := mem_degreeSubmodule_iff.mp hx
  have hmem : thetaHom R (DirectSum.of _ n f) ∈
      Submodule.span R ((qPartition R) '' (distincts n : Set n.Partition)) := by
    rw [← (stableHsymmBasis R n).sum_repr f, map_sum, map_sum]
    refine Submodule.sum_mem _ fun μ _ ↦ ?_
    rw [stableHsymmBasis_apply, DirectSum.of_smul, map_smul, thetaHom_of_stableHsymmPart]
    exact Submodule.smul_mem _ _ (qPartition_mem_span_distincts R μ)
  have him : (Submodule.span R (Set.range fun μ : distincts n ↦ qPartitionDeg R μ.1)).map
      (degreeSubmodule R n).subtype =
      Submodule.span R ((qPartition R) '' (distincts n : Set n.Partition)) := by
    rw [Submodule.map_span, ← Set.range_comp]; congr 1; ext y
    simp only [Set.mem_range, Function.comp_def, Submodule.coe_subtype, coe_qPartitionDeg,
      Set.mem_image, Finset.mem_coe, Subtype.exists, exists_prop]
  rw [← him] at hmem; obtain ⟨⟨y, hy⟩, hy_mem, hy_eq⟩ := Submodule.mem_map.mp hmem
  exact (Subtype.ext hy_eq : ⟨y, hy⟩ = ⟨thetaHom R (DirectSum.of _ n f), hx⟩) ▸ hy_mem

private noncomputable def toSymDeg (R : Type*) [CommRing R] (n : ℕ) :
    degreeSubmodule R n →ₗ[R] stableSymmetricSubmodule R n :=
  (DirectSum.component R ℕ (fun m ↦ stableSymmetricSubmodule R m) n).comp
    ((toSym R).toLinearMap.comp (degreeSubmodule R n).subtype)

private lemma toSymDeg_apply {R : Type*} [CommRing R] {n : ℕ} (x : degreeSubmodule R n) :
    toSymDeg R n x = toSym R x.1 n := rfl

private lemma degree_proj_eq_zero {R : Type*} [CommRing R] {y : SymmetricFunction R}
    (hy : toSym R (thetaHom R y) = 0) (n : ℕ) :
    toSym R (thetaHom R (DirectSum.of _ n (y n))) n = 0 := by
  have h0 := congrArg (fun z : SymmetricFunction R ↦ z n) hy
  rw [toSym_thetaHom, thetaEndo_degree, DirectSum.zero_apply] at h0
  rw [toSym_thetaHom]; exact h0

private lemma map_finset_sum {R S ι : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Finset ι) (g : ι → SchurQAlg R) :
    SchurQAlg.map f (∑ i ∈ s, g i) = ∑ i ∈ s, SchurQAlg.map f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact RingHom.map_zero (SchurQAlg.map f)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, RingHom.map_add (SchurQAlg.map f), ih]

private lemma linearEquiv_map_sum {R M N ι : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) (s : Finset ι) (g : ι → M) :
    e (∑ i ∈ s, g i) = ∑ i ∈ s, e (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, e.map_add, ih]

private lemma linearIndependent_of_span_le_span_of_card_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → V} {b : κ → V} (hu : LinearIndependent K u)
    (hle : Submodule.span K (Set.range u) ≤ Submodule.span K (Set.range b))
    (hcard : Fintype.card ι = Fintype.card κ) : LinearIndependent K b := by
  let g : (κ →₀ K) →ₗ[K] V := Finsupp.linearCombination K b
  have hlo : Fintype.card ι ≤ Module.finrank K (LinearMap.range g) := by
    rw [Finsupp.range_linearCombination K, ← finrank_span_eq_card hu]
    exact Submodule.finrank_mono hle
  have hdom : Module.finrank K (κ →₀ K) = Fintype.card κ := by rw [Module.finrank_finsupp_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  have hker0 : Module.finrank K (LinearMap.ker g) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)

private lemma toSymDeg_rat_comp_distincts_linearIndependent (n : ℕ) :
    LinearIndependent ℚ (fun μ : distincts n ↦ toSymDeg ℚ n (qPartitionDeg ℚ μ.1)) := by
  have hspan_range : Submodule.span ℚ
      (Set.range fun μ : distincts n ↦ toSymDeg ℚ n (qPartitionDeg ℚ μ.1)) =
      LinearMap.range (toSymDeg ℚ n) := by
    change Submodule.span ℚ (Set.range (toSymDeg ℚ n ∘ fun μ : distincts n ↦ qPartitionDeg ℚ μ.1))
      = _; rw [Set.range_comp, ← Submodule.map_span, span_distincts_eq_top, Submodule.map_top]
  have hodd_mem (ρ : odds n) : stablePsumPartBases ℚ ρ.1 ∈ LinearMap.range (toSymDeg ℚ n) := by
    refine ⟨⟨((2 : ℚ) ^ ρ.1.parts.card)⁻¹ •
        thetaHom ℚ (DirectSum.of _ n (stablePsumPartBases ℚ ρ.1)),
      Submodule.smul_mem _ _ (mem_degreeSubmodule_iff.mpr ⟨_, rfl⟩)⟩, ?_⟩
    change toSym ℚ (((2 : ℚ) ^ ρ.1.parts.card)⁻¹ •
      thetaHom ℚ (DirectSum.of _ n (stablePsumPartBases ℚ ρ.1))) n = _
    rw [map_smul, toSym_thetaHom, thetaEndo_of_stablePsumPart_of_mem_odds ρ.2, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)), one_smul, DirectSum.of_eq_same]
  have hu_li : LinearIndependent ℚ (fun ρ : odds n ↦ stablePsumPartBases ℚ ρ.1) := by
    have hcomp := (stablePsumBasis ℚ n).linearIndependent.comp
      (Subtype.val : odds n → n.Partition) Subtype.val_injective
    convert hcomp using 1; ext ρ; simp [stablePsumBasis_apply]
  have : Module.Finite ℚ (stableSymmetricSubmodule ℚ n) := .of_basis (stablePsumBasis ℚ n)
  exact linearIndependent_of_span_le_span_of_card_eq hu_li
    (by rw [hspan_range, Submodule.span_le]; rintro _ ⟨ρ, rfl⟩; exact hodd_mem ρ)
    (by simpa [Fintype.card_coe] using Nat.Partition.card_odds_eq_card_distincts n)

private lemma toSymDeg_rat_injective (n : ℕ) : Function.Injective (toSymDeg ℚ n) := by
  let b := Module.Basis.mk
    ((toSymDeg_rat_comp_distincts_linearIndependent n).of_comp (toSymDeg ℚ n))
    (span_distincts_eq_top ℚ n).ge
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot, ← b.sum_repr x]
  have hlin : ∑ μ : distincts n, b.repr x μ • toSymDeg ℚ n (qPartitionDeg ℚ μ.1) = 0 := by
    calc ∑ μ, b.repr x μ • toSymDeg ℚ n (qPartitionDeg ℚ μ.1)
        = toSymDeg ℚ n (∑ μ, b.repr x μ • b μ) := by simp [b, map_sum, map_smul]
      _ = toSymDeg ℚ n x := by rw [b.sum_repr]
      _ = 0 := hx
  have h0 := Fintype.linearIndependent_iff.mp
    (toSymDeg_rat_comp_distincts_linearIndependent n) (fun μ ↦ b.repr x μ) hlin
  exact Finset.sum_eq_zero fun μ _ ↦ by rw [h0 μ, zero_smul]

/-- Over $\mathbb{Q}$, `toSym ℚ : SchurQAlg ℚ →ₐ[ℚ] SymmetricFunction ℚ` is injective. -/
theorem toSym_injective_rat : Function.Injective (toSym ℚ) := by
  rw [injective_iff_map_eq_zero]; intro x hx; obtain ⟨y, rfl⟩ := thetaHom_surjective ℚ x
  classical
  rw [← DirectSum.sum_support_of y, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ congrArg Subtype.val <|
    toSymDeg_rat_injective n (a₁ := ⟨thetaHom ℚ (DirectSum.of _ n (y n)),
      mem_degreeSubmodule_iff.mpr ⟨_, rfl⟩⟩) (a₂ := 0)
      (by simpa [toSymDeg_apply] using degree_proj_eq_zero hx n)

private lemma qPartitionDeg_int_linearIndependent (n : ℕ) :
    LinearIndependent ℤ (fun μ : distincts n ↦ qPartitionDeg ℤ μ.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hval : ∑ μ : distincts n, c μ • qPartition ℤ μ.1 = 0 := by
    simpa [Submodule.coe_sum] using congrArg Subtype.val hc
  have hm := congrArg (SchurQAlg.map (Int.castRingHom ℚ)) hval
  rw [map_zero, map_finset_sum (Int.castRingHom ℚ)] at hm
  have hdeg : ∑ μ : distincts n, (c μ : ℚ) • qPartitionDeg ℚ μ.1 = 0 := Subtype.ext <| by
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hm]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [SetLike.val_smul, coe_qPartitionDeg, SchurQAlg.map_smul, SchurQAlg.map_qPartition]; rfl
  have hli := (toSymDeg_rat_comp_distincts_linearIndependent n).of_comp (toSymDeg ℚ n)
  exact fun μ ↦ Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hdeg μ)

private noncomputable def qStrictBasisDegreeInt (n : ℕ) :
    Module.Basis (distincts n) ℤ (degreeSubmodule ℤ n) :=
  Module.Basis.mk (qPartitionDeg_int_linearIndependent n) (span_distincts_eq_top ℤ n).ge

private lemma map_intCast_rat_eq_zero_of_deg {n : ℕ} {x : degreeSubmodule ℤ n}
    (hx : SchurQAlg.map (Int.castRingHom ℚ) x.1 = 0) : x = 0 := by
  have hx' : SchurQAlg.map (Int.castRingHom ℚ)
      (∑ μ : distincts n, (qStrictBasisDegreeInt n).repr x μ • qPartition ℤ μ.1) = 0 := by
    have h1 : (∑ μ : distincts n,
        (qStrictBasisDegreeInt n).repr x μ • qStrictBasisDegreeInt n μ : degreeSubmodule ℤ n).1 =
        ∑ μ : distincts n, (qStrictBasisDegreeInt n).repr x μ • qPartition ℤ μ.1 := by
      simp [qStrictBasisDegreeInt]
    rw [← h1, (qStrictBasisDegreeInt n).sum_repr x]; exact hx
  rw [map_finset_sum (Int.castRingHom ℚ)] at hx'
  have hq : ∑ μ : distincts n, ((qStrictBasisDegreeInt n).repr x μ : ℚ) • qPartitionDeg ℚ μ.1 = 0 :=
    Subtype.ext <| by
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hx']
      exact Finset.sum_congr rfl fun μ _ ↦ by
        rw [SetLike.val_smul, coe_qPartitionDeg, SchurQAlg.map_smul, SchurQAlg.map_qPartition]; rfl
  have hli := (toSymDeg_rat_comp_distincts_linearIndependent n).of_comp (toSymDeg ℚ n)
  have h0 := Fintype.linearIndependent_iff.mp hli _ hq
  have hrepr0 : (qStrictBasisDegreeInt n).repr x = 0 :=
    Finsupp.ext fun μ ↦ Int.cast_eq_zero.mp (h0 μ)
  rw [← (qStrictBasisDegreeInt n).sum_repr x]
  simp only [hrepr0, Finsupp.zero_apply, zero_smul, Finset.sum_const_zero]

/-- Over $\mathbb{Z}$, `toSym ℤ : SchurQAlg ℤ →ₐ[ℤ] SymmetricFunction ℤ` is injective. -/
theorem toSym_injective_int : Function.Injective (toSym ℤ) := by
  rw [injective_iff_map_eq_zero]; intro x hx; obtain ⟨y, rfl⟩ := thetaHom_surjective ℤ x
  classical
  rw [← DirectSum.sum_support_of y, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hdeg := degree_proj_eq_zero hx n
  have hsym0 : toSym ℤ (thetaHom ℤ (DirectSum.of _ n (y n))) = 0 := by
    rw [toSym_thetaHom, thetaEndo_of_eq_of n (y n)]
    rw [toSym_thetaHom] at hdeg; rw [hdeg, map_zero]
  have hmap0 : SchurQAlg.map (Int.castRingHom ℚ) (thetaHom ℤ (DirectSum.of _ n (y n))) = 0 :=
    toSym_injective_rat (by rw [toSym_map, hsym0, map_zero, map_zero])
  exact congrArg Subtype.val (map_intCast_rat_eq_zero_of_deg
    (x := ⟨thetaHom ℤ (DirectSum.of _ n (y n)), mem_degreeSubmodule_iff.mpr ⟨_, rfl⟩⟩) hmap0)

/-- Base change `SchurQAlg ℤ →+* SchurQAlg ℚ` is injective. -/
theorem map_intCast_rat_injective : Function.Injective (SchurQAlg.map (Int.castRingHom ℚ)) :=
  fun _ _ hxy ↦ toSym_injective_int <|
    symMap_injective (f := Int.castRingHom ℚ) Int.cast_injective <| by
      rw [← toSym_map, ← toSym_map, hxy]

/-! #### Integer coordinate lifting: `qStrictBasis R` over EVERY commutative ring `R` -/

private noncomputable def intCoord (n : ℕ) (lam : n.Partition) (μ : distincts n) : ℤ :=
  (qStrictBasisDegreeInt n).repr (qPartitionDeg ℤ lam) μ

private lemma intCoord_of_distinct {n : ℕ} (μ ν : distincts n) :
    intCoord n μ.1 ν = if μ = ν then 1 else 0 := by
  have hb : qStrictBasisDegreeInt n μ = qPartitionDeg ℤ μ.1 := by simp [qStrictBasisDegreeInt]
  rw [intCoord, ← hb, Module.Basis.repr_self, Finsupp.single_apply]

private noncomputable def coordDegSym (R : Type*) [CommRing R] (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] ((Σ k : ℕ, distincts k) →₀ R) :=
  (stableHsymmBasis R n).constr R fun lam ↦
    ∑ μ : distincts n, (intCoord n lam μ : R) • Finsupp.single ⟨n, μ⟩ (1 : R)

private noncomputable def coordSym (R : Type*) [CommRing R] :
    SymmetricFunction R →ₗ[R] ((Σ k : ℕ, distincts k) →₀ R) :=
  DirectSum.toModule R ℕ _ (coordDegSym R)

private lemma coordSym_of (R : Type*) [CommRing R] (n : ℕ) (f : stableSymmetricSubmodule R n) :
    coordSym R (DirectSum.of _ n f) = coordDegSym R n f := by
  change coordSym R (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n f) = _
  rw [coordSym, DirectSum.toModule_lof]

private lemma coordSym_of_stableHsymmPart (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    coordSym R (DirectSum.of _ n (stableHsymmPart R lam)) =
      ∑ μ : distincts n, (intCoord n lam μ : R) • Finsupp.single ⟨n, μ⟩ (1 : R) := by
  rw [coordSym_of, coordDegSym, ← stableHsymmBasis_apply, Module.Basis.constr_basis]

private lemma coordSym_symMap_intCast (R : Type*) [CommRing R] (z : SymmetricFunction ℤ) :
    coordSym R (symMap (Int.castRingHom R) z) =
      Finsupp.mapRange (Int.castRingHom R) (map_zero _) (coordSym ℤ z) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Finsupp.mapRange_add (fun a b ↦ map_add _ a b), hx, hy]
  | of n f =>
    rw [← (stableHsymmBasis ℤ n).sum_repr f, map_sum, map_sum (symMap (Int.castRingHom R)),
      map_sum, map_sum]; ext ⟨k, ν⟩
    simp only [Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Int.coe_castRingHom, Int.cast_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [stableHsymmBasis_apply, DirectSum.of_smul, symMap_smul, map_smul, map_smul,
      symMap_of_stableHsymmPart, coordSym_of_stableHsymmPart, coordSym_of_stableHsymmPart]
    simp only [Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, smul_eq_mul,
      Int.coe_castRingHom, Int.cast_mul, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by split_ifs <;> simp

private lemma coordSym_int_eq_zero_of_thetaHom_eq_zero {z : SymmetricFunction ℤ}
    (hz : thetaHom ℤ z = 0) : coordSym ℤ z = 0 := by
  have hto : toSym ℤ (thetaHom ℤ z) = 0 := by rw [hz, map_zero]
  classical
  rw [← DirectSum.sum_support_of z, map_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hdeg : thetaHom ℤ (DirectSum.of _ n (z n)) = 0 := by
    apply toSym_injective_int; rw [map_zero, toSym_thetaHom, thetaEndo_of_eq_of n (z n)]
    have h0 := degree_proj_eq_zero hto n; rw [toSym_thetaHom] at h0; rw [h0, map_zero]
  rw [coordSym_of]; conv_lhs => rw [← (stableHsymmBasis ℤ n).sum_repr (z n)]
  rw [map_sum]; ext ⟨k, ν⟩
  simp only [map_smul, coordDegSym, Module.Basis.constr_basis, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, Finsupp.zero_apply]
  by_cases hkn : k = n
  · subst hkn
    let xdeg : degreeSubmodule ℤ k :=
      ⟨thetaHom ℤ (DirectSum.of _ k (z k)), mem_degreeSubmodule_iff.mpr ⟨_, rfl⟩⟩
    have hvec : xdeg = ∑ lam : k.Partition,
        (stableHsymmBasis ℤ k).repr (z k) lam • qPartitionDeg ℤ lam := by
      apply Subtype.ext; change thetaHom ℤ (DirectSum.of _ k (z k)) = _
      conv_lhs => rw [← (stableHsymmBasis ℤ k).sum_repr (z k)]
      simp [map_sum, DirectSum.of_smul]
    have hx0 : xdeg = 0 := Subtype.ext hdeg
    have hrepr : (qStrictBasisDegreeInt k).repr
        (∑ lam, (stableHsymmBasis ℤ k).repr (z k) lam • qPartitionDeg ℤ lam) ν = 0 := by
      rw [← hvec, hx0, ((qStrictBasisDegreeInt k).repr).map_zero, Finsupp.zero_apply]
    rw [linearEquiv_map_sum (qStrictBasisDegreeInt k).repr, Finsupp.finsetSum_apply] at hrepr
    refine (Finset.sum_congr rfl fun lam _ ↦ ?_).trans hrepr
    rw [((qStrictBasisDegreeInt k).repr).map_smul, Finsupp.smul_apply, smul_eq_mul]
    refine congrArg (((stableHsymmBasis ℤ k).repr (z k) lam) * ·) ?_
    change ∑ μ : distincts k,
        intCoord k lam μ * (if (⟨k, μ⟩ : Σ m, distincts m) = ⟨k, ν⟩ then (1 : ℤ) else 0) =
      intCoord k lam ν; simp
  · refine Finset.sum_eq_zero fun lam _ ↦ mul_eq_zero_of_right _ <|
      Finset.sum_eq_zero fun μ _ ↦ by
        have : (⟨n, μ⟩ : Σ m, distincts m) ≠ ⟨k, ν⟩ := fun h ↦ hkn (congrArg Sigma.fst h).symm
        simp [this]

private lemma coordSym_eulerIdeal_eq_zero (R : Type*) [CommRing R]
    {x : SymmetricFunction R} (hx : x ∈ eulerIdeal R) : coordSym R x = 0 := by
  have hmul_gen (k : ℕ) (ν : k.Partition) (m : ℕ) :
      coordSym R (DirectSum.of _ k (stableHsymmPart R ν) * eulerForm R (2 * (m + 1))) = 0 := by
    let z : SymmetricFunction ℤ :=
      DirectSum.of _ k (stableHsymmPart ℤ ν) * eulerForm ℤ (2 * (m + 1))
    have hmap : symMap (Int.castRingHom R) z =
        DirectSum.of _ k (stableHsymmPart R ν) * eulerForm R (2 * (m + 1)) := by
      rw [map_mul, symMap_of_stableHsymmPart, symMap_eulerForm]
    have hz : thetaHom ℤ z = 0 := by
      rw [map_mul, thetaHom_def, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (eulerForm_mem_eulerIdeal ℤ (by omega)), mul_zero]
    rw [← hmap, coordSym_symMap_intCast, coordSym_int_eq_zero_of_thetaHom_eq_zero hz,
      Finsupp.mapRange_zero]
  have hmul (y : SymmetricFunction R) (m : ℕ) :
      coordSym R (y * eulerForm R (2 * (m + 1))) = 0 := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
    | of k f =>
      rw [← (stableHsymmBasis R k).sum_repr f, map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [stableHsymmBasis_apply, DirectSum.of_smul, smul_mul_assoc, map_smul, hmul_gen k ν m,
        smul_zero]
  rw [eulerIdeal_def] at hx
  have hall : ∀ a : SymmetricFunction R, coordSym R (a * x) = 0 := by
    refine Submodule.span_induction (fun y hy a ↦ ?_) (fun a ↦ by simp)
      (fun y₁ y₂ _ _ h₁ h₂ a ↦ by rw [mul_add, map_add, h₁ a, h₂ a, add_zero])
      (fun y z _ hz a ↦ by change coordSym R (a * (y * z)) = 0; rw [← mul_assoc]; exact hz (a * y))
      hx
    obtain ⟨m, rfl⟩ := hy; exact hmul a m
  simpa [one_mul] using hall 1

private noncomputable def coordQ (R : Type*) [CommRing R] :
    SchurQAlg R →ₗ[R] ((Σ n : ℕ, distincts n) →₀ R) :=
  Submodule.liftQ ((eulerIdeal R).restrictScalars R) (coordSym R) fun _ hx ↦
    LinearMap.mem_ker.mpr (coordSym_eulerIdeal_eq_zero R hx)

private lemma coordQ_thetaHom (R : Type*) [CommRing R] (x : SymmetricFunction R) :
    coordQ R (thetaHom R x) = coordSym R x := by
  rw [thetaHom_def, Ideal.Quotient.mkₐ_eq_mk]; rfl

private lemma coordQ_qPartition_distinct (R : Type*) [CommRing R] (i : Σ n : ℕ, distincts n) :
    coordQ R (qPartition R i.2.1) = Finsupp.single i (1 : R) := by
  rcases i with ⟨n, μ₀⟩
  rw [← thetaHom_of_stableHsymmPart, coordQ_thetaHom, coordSym_of_stableHsymmPart]; ext ⟨k, ν⟩
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases hkn : n = k
  · subst hkn
    have hterm (μ : distincts n) :
        (intCoord n μ₀.1 μ : R) * (if (⟨n, μ⟩ : Σ m, distincts m) = ⟨n, ν⟩ then (1 : R) else 0) =
          if μ = ν then (intCoord n μ₀.1 μ : R) else 0 := by
      by_cases h : μ = ν <;> simp [h]
    rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      intCoord_of_distinct]
    by_cases h : μ₀ = ν <;> simp [h]
  · have hne (μ : distincts n) : (⟨n, μ⟩ : Σ m, distincts m) ≠ ⟨k, ν⟩ :=
      fun h ↦ hkn (congrArg Sigma.fst h)
    simp [hne]

private lemma coordQ_apply_ne_of_mem_degreeSubmodule {R : Type*} [CommRing R] {n k : ℕ}
    (hkn : k ≠ n) {x : SchurQAlg R} (hx : x ∈ degreeSubmodule R n) (μ : distincts k) :
    coordQ R x ⟨k, μ⟩ = 0 := by
  obtain ⟨f, rfl⟩ := mem_degreeSubmodule_iff.mp hx
  rw [coordQ_thetaHom, ← (stableHsymmBasis R n).sum_repr f, map_sum, map_sum,
    Finsupp.finsetSum_apply]; refine Finset.sum_eq_zero fun lam _ ↦ ?_
  rw [stableHsymmBasis_apply, DirectSum.of_smul, map_smul, coordSym_of_stableHsymmPart,
    Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ν _ ↦ ?_)
  have : (⟨n, ν⟩ : Σ m, distincts m) ≠ ⟨k, μ⟩ := fun h ↦ hkn (congrArg Sigma.fst h).symm
  simp [this]

/-- Over EVERY commutative ring $R$, the strict-partition products $\{q_\mu\}$ are globally
$R$-linearly independent in `SchurQAlg R`. -/
theorem linearIndependent_qPartition_distincts (R : Type*) [CommRing R] :
    LinearIndependent R (fun i : Σ n : ℕ, distincts n ↦ qPartition R i.2.1) := by
  rw [linearIndependent_iff']; intro s g hg i hi
  have hc := congrArg (fun x ↦ coordQ R x i) hg
  rw [map_zero, Finsupp.zero_apply, map_sum, Finsupp.finsetSum_apply] at hc
  simpa [map_smul, coordQ_qPartition_distinct, Finsupp.single_apply, sum_ite_eq', hi] using hc

/-- **Strict-partition global basis of `SchurQAlg R`** over EVERY commutative ring $R$:
$\{q_\mu \mid n \in \mathbb{N},\; \mu \vdash n \text{ strict}\}$ is an $R$-basis of $\Omega_R$. -/
noncomputable def qStrictBasis (R : Type*) [CommRing R] :
    Module.Basis (Σ n : ℕ, distincts n) R (SchurQAlg R) :=
  Module.Basis.mk (linearIndependent_qPartition_distincts R) <| by
    intro x _; obtain ⟨y, rfl⟩ := thetaHom_surjective R x
    classical
    rw [← DirectSum.sum_support_of y, map_sum]; refine Submodule.sum_mem _ fun n _ ↦ ?_
    rw [← (stableHsymmBasis R n).sum_repr (y n), map_sum, map_sum]
    refine Submodule.sum_mem _ fun lam _ ↦ ?_
    rw [stableHsymmBasis_apply, DirectSum.of_smul, map_smul, thetaHom_of_stableHsymmPart]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ (qPartition_mem_span_distincts R lam))
    rintro _ ⟨μ, hμ, rfl⟩; exact ⟨⟨n, ⟨μ, Finset.mem_coe.mp hμ⟩⟩, rfl⟩

@[simp, grind =] theorem qStrictBasis_apply (R : Type*) [CommRing R] (i : Σ n : ℕ, distincts n) :
    qStrictBasis R i = qPartition R i.2.1 := by simp [qStrictBasis]

/-- **Degree-$n$ strict-partition basis of `degreeSubmodule R n`** over every commutative ring. -/
noncomputable def qStrictBasisDegree (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (distincts n) R (degreeSubmodule R n) :=
  Module.Basis.mk
    (by
      have hli : LinearIndependent R (fun μ : distincts n ↦ qPartition R μ.1) :=
        (linearIndependent_qPartition_distincts R).comp
          (fun μ : distincts n ↦ (⟨n, μ⟩ : Σ k, distincts k)) (fun _ _ h ↦ by cases h; rfl)
      exact hli.of_comp (degreeSubmodule R n).subtype)
    (span_distincts_eq_top R n).ge

@[simp, grind =] theorem coe_qStrictBasisDegree_apply (R : Type*) [CommRing R] (n : ℕ)
    (μ : distincts n) : (qStrictBasisDegree R n μ : SchurQAlg R) = qPartition R μ.1 := by
  simp [qStrictBasisDegree]

/-- **Graded direct-sum decomposition of `SchurQAlg R`** over EVERY commutative ring $R$:
$\Omega_R = \bigoplus_{n \in \mathbb{N}} \Omega_R^n$. -/
theorem degreeSubmodule_isInternal (R : Type*) [CommRing R] :
    DirectSum.IsInternal (degreeSubmodule R) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]; refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]; intro n; rw [Submodule.disjoint_def]; intro x hx hy
    have hzero : coordQ R x = 0 := by
      ext ⟨k, μ⟩
      by_cases hkn : k = n
      · subst hkn
        have hker : (⨆ j, ⨆ (_ : j ≠ k), degreeSubmodule R j) ≤
            LinearMap.ker ((Finsupp.lapply (⟨k, μ⟩ : Σ m, distincts m)).comp (coordQ R)) :=
          iSup₂_le fun j hj y hyj ↦ coordQ_apply_ne_of_mem_degreeSubmodule hj.symm hyj μ
        exact LinearMap.mem_ker.mp (hker hy)
      · exact coordQ_apply_ne_of_mem_degreeSubmodule hkn hx μ
    rw [← (qStrictBasis R).linearCombination_repr x, Finsupp.linearCombination_apply,
      Finsupp.sum] at hzero ⊢
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi0 := congrArg (fun f ↦ f i) hzero
    rw [map_sum, Finsupp.finsetSum_apply, Finsupp.zero_apply] at hi0
    have : (qStrictBasis R).repr x i = 0 := by
      simpa [map_smul, qStrictBasis_apply, coordQ_qPartition_distinct, Finsupp.single_apply,
        Finset.sum_ite_eq', hi] using hi0
    rw [this, zero_smul]
  · rw [eq_top_iff]; intro x _; obtain ⟨y, rfl⟩ := thetaHom_surjective R x
    classical
    rw [← DirectSum.sum_support_of y, map_sum]
    exact Submodule.sum_mem _ fun n _ ↦
      Submodule.mem_iSup_of_mem n (mem_degreeSubmodule_iff.mpr ⟨y n, rfl⟩)

/-- Over $\mathbb{Z}$, `SchurQAlg ℤ` is algebra-isomorphic to `(thetaEndo ℤ).range`. -/
noncomputable def schurQSubalgebraEquiv : SchurQAlg ℤ ≃ₐ[ℤ] (thetaEndo ℤ).range :=
  AlgEquiv.ofBijective
    ((toSym ℤ).codRestrict (thetaEndo ℤ).range fun x ↦ by
      obtain ⟨y, rfl⟩ := thetaHom_surjective ℤ x; exact ⟨y, (toSym_thetaHom ℤ y).symm⟩)
    ⟨fun _ _ hxy ↦ toSym_injective_int (congrArg Subtype.val hxy),
      fun ⟨_, y, rfl⟩ ↦ ⟨thetaHom ℤ y, Subtype.ext (toSym_thetaHom ℤ y)⟩⟩

/-- Coercion of `schurQSubalgebraEquiv x` to `SymmetricFunction ℤ` equals `toSym ℤ x`. -/
@[simp, grind =] theorem coe_schurQSubalgebraEquiv_apply (x : SchurQAlg ℤ) :
    (schurQSubalgebraEquiv x : SymmetricFunction ℤ) = toSym ℤ x := by
  rw [schurQSubalgebraEquiv]; rfl

/-- Over any nontrivial commutative ring `R`, `SchurQAlg R` is nontrivial (`1 ≠ 0`). -/
instance instNontrivial {R : Type*} [CommRing R] [Nontrivial R] : Nontrivial (SchurQAlg R) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have hmem : Nat.Partition.indiscrete 0 ∈ distincts 0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have : (Nat.Partition.indiscrete 0).parts = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
      have := (Nat.Partition.indiscrete 0).parts_pos ha
      have := Multiset.le_sum_of_mem ha
      have := (Nat.Partition.indiscrete 0).parts_sum; omega
    rw [this]; exact Multiset.nodup_zero
  let i₀ : Σ n : ℕ, distincts n := ⟨0, ⟨.indiscrete 0, hmem⟩⟩
  have h1 := congrArg (fun x ↦ coordQ R x i₀) h
  rw [← qPartition_zero R i₀.2.1, coordQ_qPartition_distinct, map_zero, Finsupp.single_eq_same,
    Finsupp.zero_apply] at h1
  exact one_ne_zero h1

/-- `SchurQAlg ℤ` is an integral domain. -/
instance instIsDomainInt : IsDomain (SchurQAlg ℤ) :=
  Function.Injective.isDomain
    ((SymmetricFunction.hsymmAlgEquiv ℤ).symm.toRingHom.comp (toSym ℤ).toRingHom)
    ((SymmetricFunction.hsymmAlgEquiv ℤ).symm.injective.comp toSym_injective_int)

/-- `SchurQAlg ℤ` has characteristic zero. -/
instance instCharZeroInt : CharZero (SchurQAlg ℤ) :=
  ⟨fun _ _ h ↦ by
    have h' := congrArg
      ((SymmetricFunction.hsymmAlgEquiv ℤ).symm.toRingHom.comp (toSym ℤ).toRingHom) h
    simp only [map_natCast] at h'; exact Nat.cast_injective h'⟩

end StrictBasis

/-! ### Part 4: Odd-generator polynomial ring `ℚ[q_1, q_3, ...]` vs `ℤ[q_1, q_3, ...]` -/

section OddGenerators

/-- The $R$-algebra map $R[X_0, X_1, \dots] \to \Omega_R$ sending $X_k \mapsto q_{2k+1}$. -/
noncomputable def oddPolyAlgHom (R : Type*) [CommRing R] : MvPolynomial ℕ R →ₐ[R] SchurQAlg R :=
  MvPolynomial.aeval fun k ↦ qGen R (2 * k + 1)

/-- Definitional expansion of `SchurQ.oddPolyAlgHom`. -/
theorem oddPolyAlgHom_def (R : Type*) [CommRing R] :
    oddPolyAlgHom R = MvPolynomial.aeval fun k ↦ qGen R (2 * k + 1) := (rfl)

@[simp, grind =] theorem oddPolyAlgHom_X (R : Type*) [CommRing R] (k : ℕ) :
    oddPolyAlgHom R (X k) = qGen R (2 * k + 1) := MvPolynomial.aeval_X _ k

/-- Base-change naturality of `oddPolyAlgHom` under `SchurQAlg.map` and `MvPolynomial.map`. -/
theorem map_oddPolyAlgHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial ℕ R) :
    SchurQAlg.map f (oddPolyAlgHom R p) = oddPolyAlgHom S (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, SchurQAlg.map_smul, map_one]
  | add p q hp hq =>
    rw [map_add (oddPolyAlgHom R), RingHom.map_add (SchurQAlg.map f), map_add (MvPolynomial.map f),
      map_add (oddPolyAlgHom S), hp, hq]
  | mul_X p k hp =>
    rw [map_mul (oddPolyAlgHom R), RingHom.map_mul (SchurQAlg.map f), map_mul (MvPolynomial.map f),
      map_mul (oddPolyAlgHom S), hp, oddPolyAlgHom_X, MvPolynomial.map_X, oddPolyAlgHom_X,
      SchurQAlg.map_qGen]

/-- Weighted degree $\sum_k (2k + 1) m_k$ of $m : \mathbb{N} \to_0 \mathbb{N}$. -/
def oddMonomialWeight (m : ℕ →₀ ℕ) : ℕ := m.sum fun k e ↦ (2 * k + 1) * e

/-- Definitional expansion of `SchurQ.oddMonomialWeight`. -/
theorem oddMonomialWeight_def (m : ℕ →₀ ℕ) :
    oddMonomialWeight m = m.sum fun k e ↦ (2 * k + 1) * e := (rfl)

@[simp] theorem oddMonomialWeight_zero : oddMonomialWeight 0 = 0 := by simp [oddMonomialWeight_def]

@[simp] theorem oddMonomialWeight_single (k e : ℕ) :
    oddMonomialWeight (Finsupp.single k e) = (2 * k + 1) * e := by simp [oddMonomialWeight_def]

private noncomputable def oddMonomialToPartition {n : ℕ} (m : ℕ →₀ ℕ)
    (hm : oddMonomialWeight m = n) : odds n :=
  ⟨⟨∑ k ∈ m.support, Multiset.replicate (m k) (2 * k + 1), by
    intro a ha; rw [Multiset.mem_sum] at ha; obtain ⟨k, _, hak⟩ := ha
    rw [(Multiset.mem_replicate.mp hak).2]; omega, by
    rw [← hm, oddMonomialWeight_def, Finsupp.sum]
    induction m.support using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, Multiset.sum_add, Multiset.sum_replicate,
        smul_eq_mul, mul_comm (m k), ih]⟩, by
    rw [odds, Nat.Partition.restricted, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a ha ↦ ?_⟩
    rw [Multiset.mem_sum] at ha; obtain ⟨k, _, hak⟩ := ha
    rw [(Multiset.mem_replicate.mp hak).2]; exact Nat.not_even_iff_odd.mpr ⟨k, rfl⟩⟩

private lemma oddMonomialToPartition_injective {n : ℕ} {m₁ m₂ : ℕ →₀ ℕ}
    (h₁ : oddMonomialWeight m₁ = n) (h₂ : oddMonomialWeight m₂ = n)
    (heq : oddMonomialToPartition m₁ h₁ = oddMonomialToPartition m₂ h₂) : m₁ = m₂ := by
  have hp := congrArg (fun x : odds n ↦ x.1.parts) heq; ext k
  have hc := congrArg (Multiset.count (2 * k + 1)) hp
  have hcount (m : ℕ →₀ ℕ) (hm : oddMonomialWeight m = n) :
      Multiset.count (2 * k + 1) (oddMonomialToPartition m hm).1.parts = m k := by
    change Multiset.count (2 * k + 1) (∑ j ∈ m.support, Multiset.replicate (m j) (2 * j + 1)) = m k
    rw [Multiset.count_sum']
    by_cases hk : k ∈ m.support
    · rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by rw [Multiset.count_replicate, ite_eq_right (by omega)])
        (fun h ↦ absurd hk h)]; simp
    · rw [Finsupp.notMem_support_iff.mp hk]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
      rw [Multiset.count_replicate, ite_eq_right (by omega)]
  rwa [hcount m₁ h₁, hcount m₂ h₂] at hc

private lemma oddPolyAlgHom_monomial_eq_qPartition (R : Type*) [CommRing R] {n : ℕ}
    (m : ℕ →₀ ℕ) (hm : oddMonomialWeight m = n) :
    oddPolyAlgHom R (monomial m (1 : R)) = qPartition R (oddMonomialToPartition m hm).1 := by
  rw [oddPolyAlgHom_def, MvPolynomial.aeval_monomial, map_one, one_mul, qPartition_def]
  change m.prod (fun k e ↦ qGen R (2 * k + 1) ^ e) =
    (Multiset.map (qGen R) (∑ k ∈ m.support, Multiset.replicate (m k) (2 * k + 1))).prod
  rw [Finsupp.prod]; induction m.support using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, ih]

private lemma oddPolyAlgHom_rat_surjective : Function.Surjective (oddPolyAlgHom ℚ) := by
  have hgen : ∀ n : ℕ, qGen ℚ n ∈ (oddPolyAlgHom ℚ).range := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · rw [qGen_zero]; exact one_mem _
      · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨k, rfl⟩
        · have hm1 : 1 ≤ m := by omega
          rw [show n = 2 * m by omega]
          have h1 := congrArg (fun x : SchurQAlg ℚ ↦ ((-1 : ℚ) ^ (m + 1)) • x) (qGen_sq ℚ hm1)
          rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h1
          have heq : qGen ℚ (2 * m) =
              (1 / 2 : ℚ) • (((-1 : ℚ) ^ (m + 1)) • qGen ℚ m ^ 2 -
                ∑ r ∈ Ico 1 m, 2 • (((-1 : ℚ) ^ r) • (qGen ℚ r * qGen ℚ (2 * m - r)))) := by
            have h2 : 2 • qGen ℚ (2 * m) = ((-1 : ℚ) ^ (m + 1)) • qGen ℚ m ^ 2 -
                ∑ r ∈ Ico 1 m, 2 • (((-1 : ℚ) ^ r) • (qGen ℚ r * qGen ℚ (2 * m - r))) := by
              rw [h1]; abel
            rw [← h2, two_nsmul, ← two_smul ℚ, smul_smul]; norm_num
          rw [heq]
          refine Subalgebra.smul_mem _ (Subalgebra.sub_mem _
            (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (ih m (by omega)) 2) _)
            (Subalgebra.sum_mem _ fun r hr ↦ ?_)) _
          simp only [mem_Ico] at hr
          exact Subalgebra.nsmul_mem _ (Subalgebra.smul_mem _
            (Subalgebra.mul_mem _ (ih r (by omega)) (ih (2 * m - r) (by omega))) _) 2
        · exact ⟨X k, oddPolyAlgHom_X ℚ k⟩
  intro x; obtain ⟨y, rfl⟩ := thetaHom_surjective ℚ x
  obtain ⟨p, rfl⟩ := (SymmetricFunction.hsymmAlgEquiv ℚ).surjective y
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨C a, by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes]⟩
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨q₁, hq₁⟩ := h₁; obtain ⟨q₂, hq₂⟩ := h₂
    exact ⟨q₁ + q₂, by rw [map_add, map_add, map_add, hq₁, hq₂]⟩
  | mul_X p₁ k h₁ =>
    obtain ⟨q₁, hq₁⟩ := h₁; obtain ⟨q₂, hq₂⟩ := hgen (k + 1)
    change oddPolyAlgHom ℚ q₂ = qGen ℚ (k + 1) at hq₂
    exact ⟨q₁ * q₂, by
      rw [map_mul, map_mul, map_mul, hq₁, hq₂]; congr 1
      rw [SymmetricFunction.hsymmAlgEquiv_apply, SymmetricFunction.hsymmAlgHom_X, ← qGen_def]⟩

private lemma toSym_oddPolyAlgHom_apply_deg (p : MvPolynomial ℕ ℚ) (n : ℕ) :
    toSym ℚ (oddPolyAlgHom ℚ p) n =
      toSym ℚ (∑ m ∈ p.support.filter (fun u ↦ oddMonomialWeight u = n),
        p.coeff m • oddPolyAlgHom ℚ (monomial m (1 : ℚ))) n := by
  have hp : oddPolyAlgHom ℚ p =
      ∑ m ∈ p.support, p.coeff m • oddPolyAlgHom ℚ (monomial m (1 : ℚ)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : p.coeff m • monomial m (1 : ℚ) = monomial m (p.coeff m) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [← h1, map_smul]
  rw [hp, map_sum, map_sum, DirectSum.sum_apply, DirectSum.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hwm : oddMonomialWeight m = n
  · rw [ite_eq_left hwm]
  · rw [ite_eq_right hwm, map_smul, DirectSum.smul_apply,
      oddPolyAlgHom_monomial_eq_qPartition ℚ m rfl,
      toSym_mem_degreeSubmodule_apply_ne (Ne.symm hwm) (qPartition_mem_degreeSubmodule _),
      smul_zero]

private lemma oddPolyAlgHom_filter_eq_of_mem_deg {p : MvPolynomial ℕ ℚ} {n : ℕ}
    (hp : oddPolyAlgHom ℚ p ∈ degreeSubmodule ℚ n) :
    oddPolyAlgHom ℚ p =
      ∑ m ∈ p.support.filter (fun u ↦ oddMonomialWeight u = n),
        p.coeff m • oddPolyAlgHom ℚ (monomial m (1 : ℚ)) := by
  apply toSym_injective_rat; refine DirectSum.ext fun k ↦ ?_
  by_cases hkn : k = n
  · subst hkn; exact toSym_oddPolyAlgHom_apply_deg p k
  · rw [toSym_mem_degreeSubmodule_apply_ne hkn hp, map_sum, DirectSum.sum_apply]
    refine (Finset.sum_eq_zero fun m hm ↦ ?_).symm
    have hwm := (Finset.mem_filter.mp hm).2
    rw [map_smul, DirectSum.smul_apply, oddPolyAlgHom_monomial_eq_qPartition ℚ m hwm,
      toSym_mem_degreeSubmodule_apply_ne hkn (qPartition_mem_degreeSubmodule _), smul_zero]

private lemma qPartitionDeg_odds_linearIndependent_rat (n : ℕ) :
    LinearIndependent ℚ (fun ρ : odds n ↦ qPartitionDeg ℚ ρ.1) := by
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range fun ρ : odds n ↦ qPartitionDeg ℚ ρ.1) := by
    intro ⟨x, hx⟩ _; obtain ⟨p, rfl⟩ := oddPolyAlgHom_rat_surjective x
    let S := p.support.filter fun m ↦ oddMonomialWeight m = n
    have hdeg_eq : (⟨oddPolyAlgHom ℚ p, hx⟩ : degreeSubmodule ℚ n) =
        ∑ m ∈ S.attach, p.coeff m.1 • qPartitionDeg ℚ
          (oddMonomialToPartition m.1 (Finset.mem_filter.mp m.2).2).1 := by
      apply Subtype.ext; change oddPolyAlgHom ℚ p = _
      rw [Submodule.coe_sum, oddPolyAlgHom_filter_eq_of_mem_deg hx, ← Finset.sum_attach S]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [SetLike.val_smul, coe_qPartitionDeg,
          oddPolyAlgHom_monomial_eq_qPartition ℚ m.1 (Finset.mem_filter.mp m.2).2]
    rw [hdeg_eq]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨oddMonomialToPartition m.1 (Finset.mem_filter.mp m.2).2, rfl⟩)
  have : Module.Finite ℚ (degreeSubmodule ℚ n) := Module.Finite.of_basis (qStrictBasisDegree ℚ n)
  exact linearIndependent_of_span_le_span_of_card_eq (qStrictBasisDegree ℚ n).linearIndependent
    (le_trans le_top hspan)
    (by simpa [Fintype.card_coe] using (Nat.Partition.card_odds_eq_card_distincts n).symm)

private lemma oddPolyAlgHom_rat_injective : Function.Injective (oddPolyAlgHom ℚ) := by
  rw [injective_iff_map_eq_zero]; intro p hp; ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hm : m ∈ p.support
  · let n := oddMonomialWeight m
    let S := p.support.filter fun u ↦ oddMonomialWeight u = n
    have hdeg0 : ∑ u ∈ S, p.coeff u • oddPolyAlgHom ℚ (monomial u (1 : ℚ)) = 0 :=
      (oddPolyAlgHom_filter_eq_of_mem_deg (hp.symm ▸ zero_mem _)).symm.trans hp
    let f : odds n → ℚ := fun ρ ↦ ∑ u ∈ S.attach,
      if oddMonomialToPartition u.1 (Finset.mem_filter.mp u.2).2 = ρ then p.coeff u.1 else 0
    have hf_sum : ∑ ρ : odds n, f ρ • qPartitionDeg ℚ ρ.1 = 0 := by
      apply Subtype.ext; rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      refine Eq.trans ?_ hdeg0
      simp only [f, Finset.sum_smul, Submodule.coe_sum, SetLike.val_smul, coe_qPartitionDeg]
      rw [Finset.sum_comm, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [oddPolyAlgHom_monomial_eq_qPartition ℚ u.1 (Finset.mem_filter.mp u.2).2]; simp [ite_smul]
    have hf0 := Fintype.linearIndependent_iff.mp
      (qPartitionDeg_odds_linearIndependent_rat n) f hf_sum (oddMonomialToPartition m rfl)
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨hm, rfl⟩
    have hf_eq : f (oddMonomialToPartition m rfl) = p.coeff m := by
      dsimp only [f]
      rw [Finset.sum_eq_single (⟨m, hmS⟩ : {u // u ∈ S})
        (fun u _ hne ↦ ite_eq_right fun heq ↦ hne (Subtype.ext
          (oddMonomialToPartition_injective _ _ heq)))
        (fun h ↦ absurd (Finset.mem_attach S ⟨m, hmS⟩) h)]; simp
    exact hf_eq ▸ hf0
  · exact MvPolynomial.notMem_support_iff.mp hm

private noncomputable def oddPolyAlgEquiv : MvPolynomial ℕ ℚ ≃ₐ[ℚ] SchurQAlg ℚ :=
  AlgEquiv.ofBijective (oddPolyAlgHom ℚ) ⟨oddPolyAlgHom_rat_injective, oddPolyAlgHom_rat_surjective⟩

/-- **Rational isomorphism with the odd-generator polynomial ring**:
$\Omega_{\mathbb{Q}} \simeq_{\mathbb{Q}} \mathbb{Q}[X_0, X_1, \dots]$ ($q_{2k+1} \mapsto X_k$). -/
noncomputable def oddSpecEquiv : SchurQAlg ℚ ≃ₐ[ℚ] MvPolynomial ℕ ℚ := oddPolyAlgEquiv.symm

@[simp, grind =] theorem oddSpecEquiv_symm_apply (p : MvPolynomial ℕ ℚ) :
    oddSpecEquiv.symm p = oddPolyAlgHom ℚ p := (rfl)

@[simp, grind =] theorem oddSpecEquiv_oddPolyAlgHom (p : MvPolynomial ℕ ℚ) :
    oddSpecEquiv (oddPolyAlgHom ℚ p) = p := oddPolyAlgEquiv.symm_apply_apply p

@[simp, grind =] theorem oddPolyAlgHom_oddSpecEquiv (x : SchurQAlg ℚ) :
    oddPolyAlgHom ℚ (oddSpecEquiv x) = x := oddPolyAlgEquiv.apply_symm_apply x

@[simp, grind =] theorem oddSpecEquiv_qGen_odd (k : ℕ) :
    oddSpecEquiv (qGen ℚ (2 * k + 1)) = MvPolynomial.X k := by
  rw [← oddPolyAlgHom_X ℚ k, oddSpecEquiv_oddPolyAlgHom]

/-- **Injective embedding** $\Omega_{\mathbb{Z}} \hookrightarrow \mathbb{Q}[X_0, X_1, \dots]$. -/
noncomputable def oddSpecHom : SchurQAlg ℤ →+* MvPolynomial ℕ ℚ :=
  oddSpecEquiv.toRingHom.comp (SchurQAlg.map (Int.castRingHom ℚ))

/-- Definitional expansion of `SchurQ.oddSpecHom`. -/
theorem oddSpecHom_def :
    oddSpecHom = oddSpecEquiv.toRingHom.comp (SchurQAlg.map (Int.castRingHom ℚ)) := (rfl)

/-- `oddSpecHom` is injective. -/
theorem oddSpecHom_injective : Function.Injective oddSpecHom :=
  oddSpecEquiv.injective.comp map_intCast_rat_injective

@[simp, grind =] theorem oddSpecHom_oddPolyAlgHom (p : MvPolynomial ℕ ℤ) :
    oddSpecHom (oddPolyAlgHom ℤ p) = MvPolynomial.map (Int.castRingHom ℚ) p := by
  change oddSpecEquiv (SchurQAlg.map (Int.castRingHom ℚ) (oddPolyAlgHom ℤ p)) = _
  rw [map_oddPolyAlgHom, oddSpecEquiv_oddPolyAlgHom]

/-- **Exact characterization of $\mathbb{Z}[q_1, q_3, \dots] \subset \Omega_{\mathbb{Z}}$**:
$x \in \mathbb{Z}[q_1, q_3, \dots]$ iff every coefficient of `oddSpecHom x` is an integer. -/
theorem mem_range_oddPolyAlgHom_iff (x : SchurQAlg ℤ) :
    x ∈ Set.range (oddPolyAlgHom ℤ) ↔ ∀ m, ∃ z : ℤ, (oddSpecHom x).coeff m = (z : ℚ) := by
  classical
  constructor
  · rintro ⟨p, rfl⟩ m
    exact ⟨p.coeff m, by rw [oddSpecHom_oddPolyAlgHom, MvPolynomial.coeff_map]; rfl⟩
  · intro h
    let q := oddSpecHom x
    let z : (ℕ →₀ ℕ) → ℤ := fun m ↦ Classical.choose (h m)
    have hz (m : ℕ →₀ ℕ) : (z m : ℚ) = q.coeff m := (Classical.choose_spec (h m)).symm
    let p : MvPolynomial ℕ ℤ := ∑ m ∈ q.support, MvPolynomial.monomial m (z m)
    refine ⟨p, oddSpecHom_injective ?_⟩; rw [oddSpecHom_oddPolyAlgHom]; ext m
    rw [MvPolynomial.coeff_map, show p.coeff m = ∑ u ∈ q.support, if u = m then z u else 0 by
      simp [p, MvPolynomial.coeff_monomial]]
    by_cases hm : m ∈ q.support
    · rw [Finset.sum_ite_eq' q.support m z, ite_eq_left hm]; exact hz m
    · rw [Finset.sum_ite_eq' q.support m z, ite_eq_right hm, map_zero,
        MvPolynomial.notMem_support_iff.mp hm]

/-- Concrete identity: `oddSpecHom (qGen ℤ 2) = (1 / 2) • X 0 ^ 2`. -/
theorem oddSpecHom_qGen_two :
    oddSpecHom (qGen ℤ 2) = (1 / 2 : ℚ) • MvPolynomial.X 0 ^ 2 := by
  have hsq := qGen_sq ℚ (m := 1) le_rfl
  simp only [Nat.reduceAdd, Nat.reduceMul, Ico_self, sum_empty, add_zero, one_pow, even_two,
    Even.neg_pow, one_smul] at hsq
  have hq := congrArg oddSpecEquiv hsq
  rw [map_pow, show (1 : ℕ) = 2 * 0 + 1 from rfl, oddSpecEquiv_qGen_odd, map_nsmul, two_nsmul,
    ← two_smul ℚ] at hq
  have hval := congrArg (fun a : MvPolynomial ℕ ℚ ↦ (1 / 2 : ℚ) • a) hq.symm
  change oddSpecEquiv (SchurQAlg.map (Int.castRingHom ℚ) (qGen ℤ 2)) = _
  rw [SchurQAlg.map_qGen]; simpa [smul_smul] using hval

/-- Negative separation witness: `qGen ℤ 2` does NOT belong to `Set.range (oddPolyAlgHom ℤ)`. -/
theorem qGen_two_notMem_range_oddPolyAlgHom :
    qGen ℤ 2 ∉ Set.range (oddPolyAlgHom ℤ) := by
  rw [mem_range_oddPolyAlgHom_iff]; push Not; refine ⟨Finsupp.single 0 2, fun z hz ↦ ?_⟩
  rw [oddSpecHom_qGen_two, MvPolynomial.coeff_smul, smul_eq_mul,
    show (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) ^ 2 =
      MvPolynomial.monomial (Finsupp.single 0 2) 1 by simp [MvPolynomial.X_pow_eq_monomial],
    MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one] at hz
  have h3 : (1 : ℤ) = 2 * z := Int.cast_injective (α := ℚ) (by push_cast; linarith)
  omega

end OddGenerators

/-! ### Part 5: Skew Schur $Q$-functions in `SchurQAlg R` and concrete witnesses -/

section SkewSchurQ

variable (R : Type*) [CommRing R]

/-- **The skew Schur $Q$-function** $Q_{\mathrm{outer}/\mathrm{inner}} :=
\theta(s_{\mathrm{outer}/\mathrm{inner}}) \in \Omega_R$. -/
noncomputable def skewSchurQ (inner outer : YoungDiagram) : SchurQAlg R :=
  thetaHom R (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer))

/-- Definitional expansion of `SchurQ.skewSchurQ`. -/
theorem skewSchurQ_def (inner outer : YoungDiagram) :
    skewSchurQ R inner outer =
      thetaHom R (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer)) := (rfl)

/-- When `inner` is not contained in `outer`, `skewSchurQ R inner outer` vanishes. -/
theorem skewSchurQ_eq_zero_of_not_le {inner outer : YoungDiagram} (h : ¬ inner ≤ outer) :
    skewSchurQ R inner outer = 0 := by
  rw [skewSchurQ_def, SymmetricFunction.of_stableSkewSchur_eq_zero_of_not_le h, map_zero]

@[simp, grind =] theorem skewSchurQ_self (μ : YoungDiagram) : skewSchurQ R μ μ = 1 := by
  rw [skewSchurQ_def, SymmetricFunction.of_stableSkewSchur_self, map_one]

/-- `skewSchurQ R inner outer` is homogeneous of degree `outer.card - inner.card`. -/
theorem skewSchurQ_mem_degreeSubmodule (inner outer : YoungDiagram) :
    skewSchurQ R inner outer ∈ degreeSubmodule R (outer.card - inner.card) :=
  mem_degreeSubmodule_iff.mpr ⟨stableSkewSchur R inner outer, rfl⟩

/-- **Transpose invariance of skew Schur $Q$-functions**. -/
@[simp, grind =] theorem skewSchurQ_transpose (inner outer : YoungDiagram) :
    skewSchurQ R inner.transpose outer.transpose = skewSchurQ R inner outer := by
  rw [skewSchurQ_def, skewSchurQ_def, ← SymmetricFunction.omega_of_stableSkewSchur, thetaHom_omega]

/-- Image of `skewSchurQ R inner outer` under `toSym R`. -/
theorem toSym_skewSchurQ (inner outer : YoungDiagram) [DecidablePred (inner ≤ ·)] :
    toSym R (skewSchurQ R inner outer) =
      ∑ ν ∈ outer.subdiagrams.filter (inner ≤ ·),
        (DirectSum.of _ (ν.transpose.card - inner.transpose.card)
          (stableSkewSchur R inner.transpose ν.transpose) : SymmetricFunction R) *
        DirectSum.of _ (outer.card - ν.card) (stableSkewSchur R ν outer) := by
  rw [skewSchurQ_def, toSym_thetaHom, thetaEndo_of_stableSkewSchur]

/-- Specialization of `toSym R (skewSchurQ R inner outer)` to `Fin N`. -/
theorem specialization_toSym_skewSchurQ (N : ℕ) (inner outer : YoungDiagram)
    [DecidablePred (inner ≤ ·)] :
    SymmetricFunction.specialization R N (toSym R (skewSchurQ R inner outer)) =
      ∑ ν ∈ outer.subdiagrams.filter (inner ≤ ·),
        skewSchurPoly N R inner.transpose ν.transpose * skewSchurPoly N R ν outer := by
  rw [skewSchurQ_def, toSym_thetaHom, specialization_thetaEndo_of_stableSkewSchur]

/-- Single-row straight shape `⊥ → ofPartition (indiscrete n)` yields `qGen R n`. -/
@[simp] theorem skewSchurQ_bot_indiscrete (n : ℕ) :
    skewSchurQ R ⊥ (ofPartition (.indiscrete n)) = qGen R n := by
  rw [skewSchurQ_def, qGen_def]; congr 1
  exact SymmetricFunction.ext_specialization fun d ↦ by
    rw [SymmetricFunction.specialization_of_stableSkewSchur, SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stableHsymm, skewSchurPoly_bot]
    have h1 := schurPoly_eq_rename (σ := Fin d) (R := R) (.indiscrete n)
    rw [rename_diagramSchurPoly] at h1; rw [← h1, schurPoly_indiscrete]

private noncomputable def stableHsymmInt (m : ℤ) : SymmetricFunction R :=
  if 0 ≤ m then DirectSum.of _ m.toNat (stableHsymm R m.toNat) else 0

private lemma specialization_stableHsymmInt (d : ℕ) (m : ℤ) :
    SymmetricFunction.specialization R d (stableHsymmInt R m) = hsymmInt (Fin d) R m := by
  by_cases hm : 0 ≤ m
  · simp [stableHsymmInt, hm]
  · simp [stableHsymmInt, hm, hsymmInt_of_neg (not_le.mp hm)]

private lemma thetaHom_stableHsymmInt (m : ℤ) :
    thetaHom R (stableHsymmInt R m) = qGenInt R m := by
  by_cases hm : 0 ≤ m
  · simp [stableHsymmInt, hm, qGen_def]
  · simp [stableHsymmInt, hm, not_le.mp hm]

/-- **Stable skew Jacobi–Trudi identity in `SchurQAlg R`**: for `inner.colLen 0 ≤ r` and
`outer.colLen 0 ≤ r`, $Q_{\mathrm{outer}/\mathrm{inner}} = \det(q_{\mathrm{outer}_i - i -
(\mathrm{inner}_j - j)})$. -/
theorem skewSchurQ_eq_det_qGen (inner outer : YoungDiagram) {r : ℕ}
    (hinner : inner.colLen 0 ≤ r) (houter : outer.colLen 0 ≤ r) :
    skewSchurQ R inner outer =
      (Matrix.of fun i j : Fin r ↦
        qGenInt R ((outer.rowLen i : ℤ) - (i : ℕ) - ((inner.rowLen j : ℤ) - (j : ℕ)))).det := by
  have hsym : DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer) =
      (Matrix.of fun i j : Fin r ↦ stableHsymmInt R
        ((outer.rowLen i : ℤ) - (i : ℕ) - ((inner.rowLen j : ℤ) - (j : ℕ)))).det :=
    SymmetricFunction.ext_specialization fun d ↦ by
      rw [SymmetricFunction.specialization_of_stableSkewSchur,
        skewSchurPoly_eq_det_hsymmInt d R inner outer hinner houter, AlgHom.map_det]
      congr 1; ext i j; simp [specialization_stableHsymmInt]
  rw [skewSchurQ_def, hsym, AlgHom.map_det]
  congr 1; ext i j; simp [thetaHom_stableHsymmInt]

/-- Nested-shape form of `skewSchurQ_eq_det_qGen` for `inner ≤ outer` and `outer.colLen 0 ≤ r`. -/
theorem skewSchurQ_eq_det_qGen_of_le {inner outer : YoungDiagram} (hle : inner ≤ outer) {r : ℕ}
    (houter : outer.colLen 0 ≤ r) :
    skewSchurQ R inner outer =
      (Matrix.of fun i j : Fin r ↦
        qGenInt R ((outer.rowLen i : ℤ) - (i : ℕ) - ((inner.rowLen j : ℤ) - (j : ℕ)))).det := by
  have hcol : inner.colLen 0 ≤ outer.colLen 0 := by
    by_contra hlt; push Not at hlt
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp
      (hle (YoungDiagram.mem_iff_lt_colLen.mpr hlt)))
  exact skewSchurQ_eq_det_qGen R inner outer (hcol.trans houter) houter

/-- Concrete $2 \times 2$ witness: on the ribbon $(2, 1)/(1)$,
$Q_{(2,1)/(1)} = q_1^2 = 2 q_2$ over every commutative ring `R`. -/
theorem skewSchurQ_ones_one_singletonSecondRow_one :
    skewSchurQ R (ofPartition (.ones 1)) (ofPartition (.singletonSecondRow 1)) = 2 • qGen R 2 := by
  have hinner : (ofPartition (.ones 1)).colLen 0 ≤ 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts]; simp
  have houter : (ofPartition (.singletonSecondRow 1)).colLen 0 ≤ 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.singletonSecondRow_parts]; simp
  rw [skewSchurQ_eq_det_qGen R _ _ hinner houter, Matrix.det_fin_two]
  have hi0 : (ofPartition (.ones 1)).rowLen 0 = 1 := by rw [YoungDiagram.rowLen_ofPartition]; simp
  have hi1 : (ofPartition (.ones 1)).rowLen 1 = 0 := by rw [YoungDiagram.rowLen_ofPartition]; simp
  have ho0 : (ofPartition (.singletonSecondRow 1)).rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.sort_parts_singletonSecondRow]; rfl
  have ho1 : (ofPartition (.singletonSecondRow 1)).rowLen 1 = 1 := by
    rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.sort_parts_singletonSecondRow]; rfl
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hi0, hi1, ho0, ho1]
  have hneg : ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) - (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) < 0 := by omega
  have h1a : ((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = (1 : ℕ) := by omega
  have h1b : ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) - (((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (1 : ℕ) := by omega
  rw [qGenInt_of_neg R hneg, h1a, h1b, qGenInt_natCast, mul_zero, sub_zero, ← sq, qGen_sq R le_rfl]
  simp

end SkewSchurQ

/-- Base-change compatibility of `skewSchurQ` under `SchurQAlg.map`. -/
@[simp, grind =] theorem skewSchurQ_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (inner outer : YoungDiagram) :
    SchurQAlg.map f (skewSchurQ R inner outer) = skewSchurQ S inner outer := by
  rw [skewSchurQ_def, skewSchurQ_def, SchurQAlg.map_thetaHom, symMap_of_stableSkewSchur]

/-! ### Concrete positive and negative witnesses -/

/-- Over any nontrivial commutative ring `R`, `qGen R 1 ≠ 0` in `SchurQAlg R`. -/
theorem qGen_one_ne_zero {R : Type*} [CommRing R] [Nontrivial R] : qGen R 1 ≠ 0 := by
  have hmem : Nat.Partition.indiscrete 1 ∈ distincts 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Nat.Partition.indiscrete_parts one_ne_zero]; exact Multiset.nodup_singleton 1⟩
  let i₁ : Σ n : ℕ, distincts n := ⟨1, ⟨.indiscrete 1, hmem⟩⟩
  intro h; have hc := congrArg (fun x ↦ coordQ R x i₁) h
  have hq : qPartition R i₁.2.1 = qGen R 1 := by simp [qPartition_def, i₁]
  rw [← hq, coordQ_qPartition_distinct, map_zero, Finsupp.single_eq_same, Finsupp.zero_apply] at hc
  exact one_ne_zero hc

/-- Separation witness in characteristic $2$: `qGen (ZMod 2) 1 ≠ 0`, yet
`toSym (ZMod 2) (qGen (ZMod 2) 1) = 0`, so `toSym (ZMod 2)` fails to be injective. -/
theorem toSym_zmod_two_not_injective :
    qGen (ZMod 2) 1 ≠ 0 ∧ toSym (ZMod 2) (qGen (ZMod 2) 1) = 0 ∧
      ¬ Function.Injective (toSym (ZMod 2)) := by
  have hne : qGen (ZMod 2) 1 ≠ 0 := qGen_one_ne_zero
  have hzero : toSym (ZMod 2) (qGen (ZMod 2) 1) = 0 := by
    rw [qGen_def, toSym_thetaHom, thetaEndo_of_stableHsymm,
      show antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))]
    simp only [stableEsymm_zero, stableHsymm_zero, SymmetricFunction.of_stableSymmetricOne,
      one_mul, mul_one]
    have h1 : stableEsymm (ZMod 2) 1 = stableHsymm (ZMod 2) 1 :=
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)
    rw [h1, ← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2) 2,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_smul]
  exact ⟨hne, hzero, fun hinj ↦ hne (hinj (hzero.trans (map_zero _).symm))⟩

end SchurQ
