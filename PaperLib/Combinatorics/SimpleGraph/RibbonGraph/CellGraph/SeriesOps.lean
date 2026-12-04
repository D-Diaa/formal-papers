module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.LaurentOperators

import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.EdgeContraction
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Formal Power-Series Operators and Unstable Identities for Cell-Graph Enumeration

This module builds the `MvPowerSeries` infrastructure for higher-genus Catalan cell-graph
generating series under standard Lean axioms: coordinate-substitution homomorphisms, the formal
divided-difference series merging operator, injectivity of Catalan evaluation, Euler-derivative
uniqueness, and the unstable `(0, 1)` and `(0, 2)` generating-series identities.

## Main definitions

* `PaperLib.CellGraph.pairZeroSuccMap`, `PaperLib.CellGraph.mapVarsSeries`: coordinate-renaming
  endomorphisms on `MvPowerSeries (Fin n) ℚ`.
* `PaperLib.CellGraph.mergeSeries`: formal divided-difference merging operator on multivariate
  power series.

## Main results

* `PaperLib.CellGraph.mul_sub_X_mergeSeries`, `PaperLib.CellGraph.mul_X_sub_X_cancel`:
  cleared-denominator merging identity and linear-factor cancellation.
* `PaperLib.CellGraph.constantCoeff_catalanTUnitUnivar`,
  `PaperLib.CellGraph.evalLaurentInSeries_injective`,
  `PaperLib.CellGraph.coeff_evalLaurentInSeries_zero_of_evalVar_negOne`,
  `PaperLib.CellGraph.eq_of_eulerDerivSeries_eq_of_zero`: injectivity of Catalan evaluation and
  Euler-derivative uniqueness.
* `PaperLib.CellGraph.eulerDerivSeries_cellGraphGenSeries_zero_one`,
  `PaperLib.CellGraph.coeff_two_X_mul_catalanZSeries_mul`,
  `PaperLib.CellGraph.eulerDerivSeries_cellGraphGenSeries_zero_two`: closed unstable `(0, 1)` and
  `(0, 2)` generating-series identities.

## References

* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315.
-/

public section

open Finset

namespace PaperLib.CellGraph

/-! ### 1. Variable-Mapping Operators on `MvPowerSeries` and Cancellation Helpers -/

/-- Index map `Fin 2 → Fin (r + 2)` sending `0 ↦ 0` and `1 ↦ k.succ`. -/
def pairZeroSuccMap {r : ℕ} (k : Fin (r + 1)) : Fin 2 → Fin (r + 2) := ![0, k.succ]

/-- `pairZeroSuccMap k 0 = 0`. -/
@[simp] theorem pairZeroSuccMap_zero {r : ℕ} (k : Fin (r + 1)) : pairZeroSuccMap k 0 = 0 := by
  rw [pairZeroSuccMap]; rfl

/-- `pairZeroSuccMap k 1 = k.succ`. -/
@[simp] theorem pairZeroSuccMap_one {r : ℕ} (k : Fin (r + 1)) : pairZeroSuccMap k 1 = k.succ := by
  rw [pairZeroSuccMap]; rfl

/-- `pairZeroSuccMap k` is injective. -/
theorem pairZeroSuccMap_injective {r : ℕ} (k : Fin (r + 1)) :
    Function.Injective (pairZeroSuccMap k) := by
  intro a b hab; fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab (Fin.succ_ne_zero k).symm
  · exact absurd hab (Fin.succ_ne_zero k)
  · rfl

/-- Coordinate substitution `MvPowerSeries (Fin a) ℚ →ₐ[ℚ] MvPowerSeries (Fin b) ℚ` along any
index map `φ : Fin a → Fin b`, sending `X i ↦ X (φ i)`. -/
noncomputable def mapVarsSeries {a b : ℕ} (φ : Fin a → Fin b) :
    MvPowerSeries (Fin a) ℚ →ₐ[ℚ] MvPowerSeries (Fin b) ℚ :=
  MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero
    fun i ↦ MvPowerSeries.constantCoeff_X (φ i))

/-- `mapVarsSeries φ` maps `MvPowerSeries.X i` to `MvPowerSeries.X (φ i)`. -/
@[simp] theorem mapVarsSeries_X {a b : ℕ} (φ : Fin a → Fin b) (i : Fin a) :
    mapVarsSeries φ (MvPowerSeries.X i) = MvPowerSeries.X (φ i) := by
  rw [mapVarsSeries, MvPowerSeries.substAlgHom_X]

private lemma prod_X_map_eq_monomial {a b : ℕ} (φ : Fin a → Fin b) (d : Fin a →₀ ℕ) :
    d.prod (fun s k ↦ (MvPowerSeries.X (φ s) : MvPowerSeries (Fin b) ℚ) ^ k) =
      MvPowerSeries.monomial (Finsupp.mapDomain φ d) 1 := by
  rw [Finsupp.prod, Finsupp.mapDomain, Finsupp.sum]
  induction d.support using Finset.cons_induction with
  | empty => simp [MvPowerSeries.monomial_zero_eq_C]
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih]
    have hpow : (MvPowerSeries.X (φ i) : MvPowerSeries (Fin b) ℚ) ^ (d i) =
        MvPowerSeries.monomial (Finsupp.single (φ i) (d i)) 1 := by
      induction d i with
      | zero => simp [MvPowerSeries.monomial_zero_eq_C]
      | succ k ihk =>
        rw [pow_succ, ihk, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
          ← Finsupp.single_add, mul_one]
    rw [hpow, MvPowerSeries.monomial_mul_monomial, mul_one]

private lemma prod_X_pow_eq_monomial {n : ℕ} (e : Fin n →₀ ℕ) :
    ∏ i : Fin n, (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) ^ (e i) =
      MvPowerSeries.monomial e 1 := by
  have h1 := prod_X_map_eq_monomial (id : Fin n → Fin n) e
  rw [Finsupp.mapDomain_id] at h1; rw [← h1, Finsupp.prod]
  exact (Finset.prod_subset (Finset.subset_univ _)
    fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]).symm

private lemma coeff_mapVarsSeries_finsum {a b : ℕ} (φ : Fin a → Fin b)
    (f : MvPowerSeries (Fin a) ℚ) (e : Fin b →₀ ℕ) :
    MvPowerSeries.coeff e (mapVarsSeries φ f) =
      finsum fun d : Fin a →₀ ℕ ↦
        if Finsupp.mapDomain φ d = e then MvPowerSeries.coeff d f else 0 := by
  have hsub : MvPowerSeries.HasSubst (fun i : Fin a ↦ (MvPowerSeries.X (φ i) :
      MvPowerSeries (Fin b) ℚ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ MvPowerSeries.constantCoeff_X (φ i)
  rw [mapVarsSeries, MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst hsub]
  congr 1; ext d
  rw [prod_X_map_eq_monomial, MvPowerSeries.coeff_monomial, smul_eq_mul]
  by_cases h : Finsupp.mapDomain φ d = e
  · simp [h]
  · simp [h, Ne.symm h]

/-- Coefficient formula for `mapVarsSeries φ f` when `φ` is injective. -/
theorem coeff_mapVarsSeries_injective {a b : ℕ} {φ : Fin a → Fin b}
    (hφ : Function.Injective φ) (f : MvPowerSeries (Fin a) ℚ) (e : Fin b →₀ ℕ) :
    MvPowerSeries.coeff e (mapVarsSeries φ f) =
      @ite _ (∀ j, j ∉ Set.range φ → e j = 0) (Classical.propDecidable _)
        (MvPowerSeries.coeff (e.comapDomain φ hφ.injOn) f) 0 := by
  rw [coeff_mapVarsSeries_finsum]
  split_ifs with h0
  · have hmap : Finsupp.mapDomain φ (e.comapDomain φ hφ.injOn) = e := by
      ext j; by_cases hj : j ∈ Set.range φ
      · rcases hj with ⟨i, rfl⟩
        rw [Finsupp.mapDomain_apply_of_injective hφ, Finsupp.comapDomain_apply]
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hj, h0 j hj]
    rw [finsum_eq_single _ (e.comapDomain φ hφ.injOn)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmap h]
    · intro d hd; exact ite_eq_right_iff.mpr fun heq ↦
        absurd (Finsupp.mapDomain_injective hφ (heq.trans hmap.symm)) hd
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦
      ite_eq_right_iff.mpr fun heq ↦ absurd (fun j hj ↦ ?_) h0
    rw [← heq]; exact Finsupp.mapDomain_of_notMem_range _ _ hj

private lemma mapDomain_diagMap_nat {m : ℕ} (d : Fin (m + 2) →₀ ℕ) :
    Finsupp.mapDomain diagMap d 0 = d 0 + d 1 ∧
      ∀ j : Fin m, Finsupp.mapDomain diagMap d j.succ = d j.succ.succ := by
  have hsum : ∀ k : Fin (m + 1), Finsupp.mapDomain diagMap d k =
      ∑ a : Fin (m + 2), if diagMap a = k then d a else 0 := fun k ↦ by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
      Finset.sum_subset (Finset.subset_univ d.support) fun a _ ha ↦ by
        simp [Finsupp.notMem_support_iff.mp ha]]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [Finsupp.single_apply]
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [hsum, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ x : Fin m,
        (if diagMap x.succ.succ = (0 : Fin (m + 1)) then d x.succ.succ else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp
    have hd1 : diagMap (1 : Fin (m + 2)) = 0 := diagMap_succ 0
    rw [hrest, add_zero]; simp [hd1]
  · rw [hsum, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [diagMap_zero, diagMap_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj; simp [(Fin.succ_injective _).ne hxj]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Coefficient formula for `mapVarsSeries diagMap f`. -/
theorem coeff_mapVarsSeries_diagMap {m : ℕ} (f : MvPowerSeries (Fin (m + 2)) ℚ)
    (e : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (mapVarsSeries diagMap f) =
      ∑ ab ∈ Finset.antidiagonal (e 0),
        MvPowerSeries.coeff
          (Finsupp.equivFunOnFinite.symm
            (Fin.cons ab.1 (Fin.cons ab.2 (fun j : Fin m ↦ e j.succ)))) f := by
  let splitE : ℕ × ℕ → Fin (m + 2) →₀ ℕ := fun ab ↦
    Finsupp.equivFunOnFinite.symm (Fin.cons ab.1 (Fin.cons ab.2 (fun j : Fin m ↦ e j.succ)))
  rw [coeff_mapVarsSeries_finsum,
    finsum_eq_sum_of_support_subset _ (s := (Finset.antidiagonal (e 0)).image splitE)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      have hmd : Finsupp.mapDomain diagMap (splitE ab) = e := by
        ext i; cases i using Fin.cases with
        | zero => rw [(mapDomain_diagMap_nat _).1]; exact hab
        | succ j => rw [(mapDomain_diagMap_nat _).2]; rfl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmd h]
    · intro ab₁ _ ab₂ _ heq
      exact Prod.ext (congrArg (fun x : Fin (m + 2) →₀ ℕ ↦ x 0) heq)
        (congrArg (fun x : Fin (m + 2) →₀ ℕ ↦ x 1) heq)
  · intro d hd
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hd
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(d 0, d 1), Finset.mem_antidiagonal.mpr
      (by rw [← (mapDomain_diagMap_nat d).1, hd.1]), ?_⟩
    ext i; cases i using Fin.cases with
    | zero => rfl
    | succ i' =>
      cases i' using Fin.cases with
      | zero => rfl
      | succ j => change e j.succ = d j.succ.succ; rw [← hd.1, (mapDomain_diagMap_nat d).2]

/-- `mapVarsSeries φ` maps a univariate power series in coordinate `i` to coordinate `φ i`. -/
@[simp] theorem mapVarsSeries_toMvPowerSeries {a b : ℕ} (φ : Fin a → Fin b)
    (p : PowerSeries ℚ) (i : Fin a) :
    mapVarsSeries φ (p.toMvPowerSeries i) = p.toMvPowerSeries (φ i) := by
  ext e; rw [coeff_mapVarsSeries_finsum, PowerSeries.coeff_toMvPowerSeries]
  by_cases he : e = Finsupp.single (φ i) (e (φ i))
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h, finsum_eq_single _ (Finsupp.single i (e (φ i)))]
    · have hmd : Finsupp.mapDomain φ (Finsupp.single i (e (φ i))) = e := by
        rw [Finsupp.mapDomain_single, ← he]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmd h, PowerSeries.coeff_toMvPowerSeries]; simp
    · intro d hd; by_cases hmd : Finsupp.mapDomain φ d = e
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmd h, PowerSeries.coeff_toMvPowerSeries,
          ite_eq_right_iff]
        intro hsingle; exfalso; apply hd
        have hlen : d i = e (φ i) := by
          have := congrArg (fun x : Fin b →₀ ℕ ↦ x (φ i)) hmd
          rw [hsingle, Finsupp.mapDomain_single, Finsupp.single_eq_same] at this; exact this
        rw [hsingle, hlen]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hmd
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    split_ifs with hmd
    · rw [PowerSeries.coeff_toMvPowerSeries, ite_eq_right_iff]
      intro hsingle; exfalso; apply he
      rw [← hmd, hsingle, Finsupp.mapDomain_single, Finsupp.single_eq_same]
    · rfl

/-- `mapVarsSeries φ` maps `catalanZSeries i` to `catalanZSeries (φ i)`. -/
@[simp] theorem mapVarsSeries_catalanZSeries {a b : ℕ} (φ : Fin a → Fin b) (i : Fin a) :
    mapVarsSeries φ (catalanZSeries i) = catalanZSeries (φ i) :=
  mapVarsSeries_toMvPowerSeries φ catalanOddSeries i

/-- `mapVarsSeries φ` maps `catalanTUnit i` to `catalanTUnit (φ i)`. -/
@[simp] theorem mapVarsSeries_catalanTUnit {a b : ℕ} (φ : Fin a → Fin b) (i : Fin a) :
    mapVarsSeries φ (catalanTUnit i : MvPowerSeries (Fin a) ℚ) =
      (catalanTUnit (φ i) : MvPowerSeries (Fin b) ℚ) :=
  mapVarsSeries_toMvPowerSeries φ (catalanTUnitUnivar : PowerSeries ℚ) i

/-- `mapVarsSeries φ` maps `(catalanTUnit i)⁻¹` to `(catalanTUnit (φ i))⁻¹`. -/
@[simp] theorem mapVarsSeries_catalanTUnit_inv {a b : ℕ} (φ : Fin a → Fin b) (i : Fin a) :
    mapVarsSeries φ (((catalanTUnit i)⁻¹ : (MvPowerSeries (Fin a) ℚ)ˣ) :
        MvPowerSeries (Fin a) ℚ) =
      (((catalanTUnit (φ i))⁻¹ : (MvPowerSeries (Fin b) ℚ)ˣ) : MvPowerSeries (Fin b) ℚ) :=
  mapVarsSeries_toMvPowerSeries φ ((catalanTUnitUnivar⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) i

private lemma mapVarsSeries_evalLaurentInSeries_single {a b : ℕ} (φ : Fin a → Fin b)
    (e : Fin a →₀ ℤ) (c : ℚ) :
    mapVarsSeries φ (evalLaurentInSeries (AddMonoidAlgebra.single e c)) =
      evalLaurentInSeries (AddMonoidAlgebra.single (Finsupp.mapDomain φ e) c) := by
  rw [evalLaurentInSeries_single, evalLaurentInSeries_single,
    map_mul, AlgHom.commutes, map_prod]
  congr 1
  have hzpow : ∀ (i : Fin a) (k : ℤ),
      mapVarsSeries φ ((catalanTUnit i ^ k : (MvPowerSeries (Fin a) ℚ)ˣ) :
        MvPowerSeries (Fin a) ℚ) =
      ((catalanTUnit (φ i) ^ k : (MvPowerSeries (Fin b) ℚ)ˣ) : MvPowerSeries (Fin b) ℚ) := by
    intro i k; cases k with
    | ofNat d => simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow,
        mapVarsSeries_catalanTUnit]
    | negSucc d => simp only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, map_pow,
        mapVarsSeries_catalanTUnit_inv]
  simp only [hzpow]
  have hsum_j : ∀ j : Fin b, Finsupp.mapDomain φ e j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin a ↦ φ i = j), e i := fun j ↦ by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
      Finset.sum_subset (Finset.subset_univ e.support) fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi], Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Finsupp.single_apply]
  have hzsum : ∀ (u : (MvPowerSeries (Fin b) ℚ)ˣ) (s : Finset (Fin a)),
      ((u ^ (∑ i ∈ s, e i) : (MvPowerSeries (Fin b) ℚ)ˣ) : MvPowerSeries (Fin b) ℚ) =
        ∏ i ∈ s, ((u ^ (e i) : (MvPowerSeries (Fin b) ℚ)ˣ) : MvPowerSeries (Fin b) ℚ) := by
    intro u s; induction s using Finset.cons_induction with
    | empty => simp
    | cons x s _ ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add, Units.val_mul, ih]
  symm; simp_rw [hsum_j, hzsum]
  have hcongr : ∀ j : Fin b,
      ∏ i ∈ Finset.univ.filter (fun i : Fin a ↦ φ i = j),
        ((catalanTUnit j ^ (e i) : (MvPowerSeries (Fin b) ℚ)ˣ) : MvPowerSeries (Fin b) ℚ) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin a ↦ φ i = j),
        ((catalanTUnit (φ i) ^ (e i) : (MvPowerSeries (Fin b) ℚ)ˣ) : MvPowerSeries (Fin b) ℚ) :=
    fun j ↦ Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  simp_rw [hcongr]
  exact Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i : Fin a ↦ ((catalanTUnit (φ i) ^ (e i) : (MvPowerSeries (Fin b) ℚ)ˣ) :
      MvPowerSeries (Fin b) ℚ))

/-- `mapVarsSeries` compatibility with `insertZeroVar`. -/
theorem mapVarsSeries_evalLaurentInSeries_insertZeroVar {m : ℕ} (k : Fin (m + 1))
    (F : LaurentPoly m) :
    mapVarsSeries k.succAbove (evalLaurentInSeries F) =
      evalLaurentInSeries (insertZeroVar k F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e c =>
    rw [insertZeroVar_single]; exact mapVarsSeries_evalLaurentInSeries_single k.succAbove e c

/-- `mapVarsSeries` compatibility with `substZeroTo`. -/
theorem mapVarsSeries_evalLaurentInSeries_substZeroTo {m : ℕ} (p : Fin (m + 2))
    (F : LaurentPoly (m + 1)) :
    mapVarsSeries (substZeroMap p) (evalLaurentInSeries F) =
      evalLaurentInSeries (substZeroTo p F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e c =>
    rw [substZeroTo_single]; exact mapVarsSeries_evalLaurentInSeries_single (substZeroMap p) e c

/-- `mapVarsSeries` compatibility with `subsetEmbed`. -/
theorem mapVarsSeries_evalLaurentInSeries_subsetEmbed {m : ℕ} (I : Finset (Fin m))
    (F : LaurentPoly (I.card + 1)) :
    mapVarsSeries (subsetEmbedMap I) (evalLaurentInSeries F) =
      evalLaurentInSeries (subsetEmbed I F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e c =>
    rw [subsetEmbed_single]; exact mapVarsSeries_evalLaurentInSeries_single (subsetEmbedMap I) e c

/-- `mapVarsSeries` compatibility with `diagFirstTwo`. -/
theorem mapVarsSeries_evalLaurentInSeries_diagFirstTwo {m : ℕ} (F : LaurentPoly (m + 2)) :
    mapVarsSeries diagMap (evalLaurentInSeries F) = evalLaurentInSeries (diagFirstTwo F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e c =>
    rw [diagFirstTwo_single]; exact mapVarsSeries_evalLaurentInSeries_single diagMap e c

/-- `mapVarsSeries` compatibility with `permVarsLaurent`. -/
theorem mapVarsSeries_evalLaurentInSeries_permVarsLaurent {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : LaurentPoly n) :
    mapVarsSeries σ (evalLaurentInSeries F) = evalLaurentInSeries (permVarsLaurent σ F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e c =>
    rw [permVarsLaurent_single]
    have hdom : Finsupp.domCongr σ e = Finsupp.mapDomain σ e := by
      ext j; simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
    rw [hdom]; exact mapVarsSeries_evalLaurentInSeries_single σ e c

private lemma coeff_monomial_one_mul {n : ℕ} (e e₀ : Fin n →₀ ℕ) (U : MvPowerSeries (Fin n) ℚ) :
    MvPowerSeries.coeff e₀ (MvPowerSeries.monomial e 1 * U) =
      if e ≤ e₀ then MvPowerSeries.coeff (e₀ - e) U else 0 := by
  rw [MvPowerSeries.coeff_mul]
  by_cases hle : e ≤ e₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, Finset.sum_eq_single (e, e₀ - e)]
    · simp
    · intro pq hpq hne; rw [Finset.mem_antidiagonal] at hpq
      by_cases hp : pq.1 = e
      · exfalso; apply hne; refine Prod.ext hp ?_; ext i
        have := congrArg (fun x : Fin n →₀ ℕ ↦ x i) hpq
        rw [hp] at this; simp only [Finsupp.add_apply, Finsupp.tsub_apply] at this ⊢; omega
      · rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h hp, zero_mul]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle)) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_; rw [Finset.mem_antidiagonal] at hpq
    rw [MvPowerSeries.coeff_monomial]; split_ifs with hp
    · exfalso; apply hle; intro i
      have := congrArg (fun x : Fin n →₀ ℕ ↦ x i) hpq
      rw [hp] at this; simp only [Finsupp.add_apply] at this; omega
    · exact zero_mul _

private lemma coeff_X_mul_eq {n : ℕ} (i : Fin n) (f : MvPowerSeries (Fin n) ℚ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X i * f) =
      if 0 < e i then MvPowerSeries.coeff (e - Finsupp.single i 1) f else 0 := by
  rw [MvPowerSeries.X, coeff_monomial_one_mul]
  have hiff : Finsupp.single i 1 ≤ e ↔ 0 < e i :=
    ⟨fun h ↦ by have := h i; simp at this; omega, fun h j ↦ by
      simp only [Finsupp.single_apply]; split_ifs with hj
      · subst hj; omega
      · omega⟩
  simp [hiff]

private noncomputable def mergeExp {r : ℕ} (k : Fin (r + 1)) (e : Fin (r + 2) →₀ ℕ) :
    Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Fin.cons (e 0 + e k.succ - 2) (fun j : Fin r ↦ e (k.succ.succAbove j.succ)))

/-- Formal series merging operator `mergeSeries k A` in `MvPowerSeries (Fin (r + 2)) ℚ`, whose
`e`-th coefficient for `e 0 > 0, e k.succ > 0` equals the `(e 0 + e k.succ - 2, e_{\neq 0, k+1})`-th
coefficient of `A`. -/
noncomputable def mergeSeries {r : ℕ} (k : Fin (r + 1)) (A : MvPowerSeries (Fin (r + 1)) ℚ) :
    MvPowerSeries (Fin (r + 2)) ℚ :=
  fun e ↦ if 0 < e 0 ∧ 0 < e k.succ then MvPowerSeries.coeff (mergeExp k e) A else 0

/-- Coefficient formula for `mergeSeries k A`. -/
theorem coeff_mergeSeries {r : ℕ} (k : Fin (r + 1)) (A : MvPowerSeries (Fin (r + 1)) ℚ)
    (e : Fin (r + 2) →₀ ℕ) :
    MvPowerSeries.coeff e (mergeSeries k A) =
      if 0 < e 0 ∧ 0 < e k.succ then
        MvPowerSeries.coeff
          (Finsupp.equivFunOnFinite.symm
            (Fin.cons (e 0 + e k.succ - 2) (fun j : Fin r ↦ e (k.succ.succAbove j.succ)))) A
      else 0 := by
  change (if 0 < e 0 ∧ 0 < e k.succ then MvPowerSeries.coeff (mergeExp k e) A else 0) = _; rfl

private lemma single_add_single_le_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℕ)
    (e : Fin n →₀ ℕ) :
    Finsupp.single i a + Finsupp.single j b ≤ e ↔ a ≤ e i ∧ b ≤ e j := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hi, hj⟩ x ↦ ?_⟩
  · have h1 := h i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij,
      add_zero] at h1
    exact h1
  · have h2 := h j
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij.symm,
      zero_add] at h2
    exact h2
  · by_cases hxi : x = i
    · subst hxi; simp [Finsupp.single_eq_of_ne hij, hi]
    · by_cases hxj : x = j
      · subst hxj; simp [Finsupp.single_eq_of_ne hij.symm, hj]
      · simp [Finsupp.single_eq_of_ne hxi, Finsupp.single_eq_of_ne hxj]

/-- Cleared-denominator identity for `mergeSeries k A`:
`(u_0 - u_{k+1}) * mergeSeries k A =
u_0 * u_{k+1} * (u_0 * mapVarsSeries (k+1).succAbove A -
  u_{k+1} * mapVarsSeries (substZeroMap (k+1)) A)`. -/
theorem mul_sub_X_mergeSeries {r : ℕ} (k : Fin (r + 1)) (A : MvPowerSeries (Fin (r + 1)) ℚ) :
    (MvPowerSeries.X 0 - MvPowerSeries.X k.succ) * mergeSeries k A =
      MvPowerSeries.X 0 * MvPowerSeries.X k.succ *
        (MvPowerSeries.X 0 * mapVarsSeries k.succ.succAbove A -
         MvPowerSeries.X k.succ * mapVarsSeries (substZeroMap k.succ) A) := by
  have hsucc0 : k.succ.succAbove (0 : Fin (r + 1)) = 0 := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)]; rfl
  have hne : (0 : Fin (r + 2)) ≠ k.succ := (Fin.succ_ne_zero k).symm
  have hne_s : ∀ j : Fin r, k.succ.succAbove j.succ ≠ 0 := fun j ↦ by
    rw [← hsucc0]; exact k.succ.succAbove_right_injective.ne (Fin.succ_ne_zero j)
  let s0 : Fin (r + 2) →₀ ℕ := Finsupp.single 0 1
  let sk : Fin (r + 2) →₀ ℕ := Finsupp.single k.succ 1
  let s02 : Fin (r + 2) →₀ ℕ := Finsupp.single 0 2
  let sk2 : Fin (r + 2) →₀ ℕ := Finsupp.single k.succ 2
  have hs0_k : s0 k.succ = 0 := Finsupp.single_eq_of_ne hne.symm
  have hsk_0 : sk 0 = 0 := Finsupp.single_eq_of_ne hne
  have hs02_k : s02 k.succ = 0 := Finsupp.single_eq_of_ne hne.symm
  have hsk2_0 : sk2 0 = 0 := Finsupp.single_eq_of_ne hne
  have hs0_j : ∀ j : Fin r, s0 (k.succ.succAbove j.succ) = 0 := fun j ↦
    Finsupp.single_eq_of_ne (hne_s j)
  have hsk_j : ∀ j : Fin r, sk (k.succ.succAbove j.succ) = 0 := fun j ↦
    Finsupp.single_eq_of_ne (Fin.succAbove_ne k.succ j.succ)
  have hs02_j : ∀ j : Fin r, s02 (k.succ.succAbove j.succ) = 0 := fun j ↦
    Finsupp.single_eq_of_ne (hne_s j)
  have hsk2_j : ∀ j : Fin r, sk2 (k.succ.succAbove j.succ) = 0 := fun j ↦
    Finsupp.single_eq_of_ne (Fin.succAbove_ne k.succ j.succ)
  ext e
  have hR1_eq : MvPowerSeries.X (0 : Fin (r + 2)) * MvPowerSeries.X k.succ *
      (MvPowerSeries.X 0 * mapVarsSeries k.succ.succAbove A) =
      MvPowerSeries.monomial (s02 + sk) 1 * mapVarsSeries k.succ.succAbove A := by
    rw [← mul_assoc, mul_right_comm (MvPowerSeries.X 0) (MvPowerSeries.X k.succ),
      MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, mul_one, mul_one]
    congr 2; rw [← Finsupp.single_add]
  have hR2_eq : MvPowerSeries.X (0 : Fin (r + 2)) * MvPowerSeries.X k.succ *
      (MvPowerSeries.X k.succ * mapVarsSeries (substZeroMap k.succ) A) =
      MvPowerSeries.monomial (s0 + sk2) 1 * mapVarsSeries (substZeroMap k.succ) A := by
    rw [← mul_assoc, MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, mul_one, mul_one]
    congr 2; rw [add_assoc, ← Finsupp.single_add]
  rw [sub_mul, map_sub, mul_sub, map_sub, hR1_eq, hR2_eq, coeff_X_mul_eq, coeff_X_mul_eq,
    coeff_monomial_one_mul, coeff_monomial_one_mul]
  have hle1 : (s02 + sk ≤ e) ↔ 2 ≤ e 0 ∧ 1 ≤ e k.succ := single_add_single_le_iff hne 2 1 e
  have hle2 : (s0 + sk2 ≤ e) ↔ 1 ≤ e 0 ∧ 2 ≤ e k.succ := single_add_single_le_iff hne 1 2 e
  have hnot1 : (∀ j, j ∉ Set.range k.succ.succAbove → (e - (s02 + sk)) j = 0) ↔ e k.succ ≤ 1 := by
    refine ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
    · have h1 := h k.succ (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne k.succ j hj)
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, hs02_k,
        show sk k.succ = 1 from Finsupp.single_eq_same, zero_add] at h1
      omega
    · have hjk : j = k.succ := by
        by_contra hne'; obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hne'; exact hj ⟨y, rfl⟩
      subst hjk
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, hs02_k,
        show sk k.succ = 1 from Finsupp.single_eq_same, zero_add]
      omega
  have hnot2 : (∀ j, j ∉ Set.range (substZeroMap k.succ) → (e - (s0 + sk2)) j = 0) ↔ e 0 ≤ 1 := by
    refine ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
    · have h0not : (0 : Fin (r + 2)) ∉ Set.range (substZeroMap k.succ) := by
        rintro ⟨u, hu⟩; cases u using Fin.cases with
        | zero => rw [substZeroMap_zero] at hu; exact hne hu.symm
        | succ j => rw [substZeroMap_succ] at hu; exact hne_s j hu
      have h1 := h 0 h0not
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, hsk2_0,
        show s0 0 = 1 from Finsupp.single_eq_same, add_zero] at h1
      omega
    · have hj0 : j = 0 := by
        by_contra hne0; by_cases hjk : j = k.succ
        · subst hjk; exact hj ⟨0, substZeroMap_zero k.succ⟩
        · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hjk
          cases y using Fin.cases with
          | zero => exact hne0 hsucc0
          | succ l => exact hj ⟨l.succ, substZeroMap_succ k.succ l⟩
      subst hj0
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, hsk2_0,
        show s0 0 = 1 from Finsupp.single_eq_same, add_zero]
      omega
  have hL0 : (if 0 < e 0 then MvPowerSeries.coeff (e - s0) (mergeSeries k A) else 0) =
      if 2 ≤ e 0 ∧ 1 ≤ e k.succ then MvPowerSeries.coeff (mergeExp k (e - s0)) A else 0 := by
    have hsub : (e - s0) 0 = e 0 - 1 ∧ (e - s0) k.succ = e k.succ :=
      ⟨by simp [s0], by simp [Finsupp.tsub_apply, hs0_k]⟩
    by_cases h : 2 ≤ e 0 ∧ 1 ≤ e k.succ
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (show 0 < e 0 by omega) h',
        ite_eq_left_iff.mpr fun h' ↦ absurd h h', coeff_mergeSeries]
      exact ite_eq_left_iff.mpr fun h' ↦ absurd ⟨by omega, by omega⟩ h'
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; split_ifs with h0
      · rw [coeff_mergeSeries]; exact ite_eq_right_iff.mpr fun h' ↦ absurd ⟨by omega, by omega⟩ h
      · rfl
  have hLk : (if 0 < e k.succ then MvPowerSeries.coeff (e - sk) (mergeSeries k A) else 0) =
      if 1 ≤ e 0 ∧ 2 ≤ e k.succ then MvPowerSeries.coeff (mergeExp k (e - sk)) A else 0 := by
    have hsub : (e - sk) 0 = e 0 ∧ (e - sk) k.succ = e k.succ - 1 :=
      ⟨by simp [Finsupp.tsub_apply, hsk_0], by simp [sk]⟩
    by_cases h : 1 ≤ e 0 ∧ 2 ≤ e k.succ
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (show 0 < e k.succ by omega) h',
        ite_eq_left_iff.mpr fun h' ↦ absurd h h', coeff_mergeSeries]
      exact ite_eq_left_iff.mpr fun h' ↦ absurd ⟨by omega, by omega⟩ h'
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; split_ifs with hk
      · rw [coeff_mergeSeries]; exact ite_eq_right_iff.mpr fun h' ↦ absurd ⟨by omega, by omega⟩ h
      · rfl
  have hR1 : (if s02 + sk ≤ e then
        MvPowerSeries.coeff (e - (s02 + sk)) (mapVarsSeries k.succ.succAbove A) else 0) =
      if 2 ≤ e 0 ∧ e k.succ = 1 then MvPowerSeries.coeff (mergeExp k (e - s0)) A else 0 := by
    by_cases h : 2 ≤ e 0 ∧ e k.succ = 1
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (hle1.mpr ⟨h.1, by omega⟩) h',
        ite_eq_left_iff.mpr fun h' ↦ absurd h h',
        coeff_mapVarsSeries_injective k.succ.succAbove_right_injective]
      split_ifs with hn
      · refine congrArg (fun x ↦ MvPowerSeries.coeff x A) ?_
        ext i; cases i using Fin.cases with
        | zero =>
          change (e - (s02 + sk)) (k.succ.succAbove 0) = (e - s0) 0 + (e - s0) k.succ - 2
          rw [hsucc0]; simp only [Finsupp.tsub_apply, Finsupp.add_apply, hs0_k, hsk_0,
            show s02 0 = 2 from Finsupp.single_eq_same,
            show s0 0 = 1 from Finsupp.single_eq_same]; omega
        | succ j =>
          change (e - (s02 + sk)) (k.succ.succAbove j.succ) = (e - s0) (k.succ.succAbove j.succ)
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, hs0_j j, hsk_j j, hs02_j j]
      · exact absurd (hnot1.mpr (by omega)) hn
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; split_ifs with hle
      · rw [coeff_mapVarsSeries_injective k.succ.succAbove_right_injective]
        split_ifs with hn
        · exact absurd ⟨(hle1.mp hle).1, by have := hnot1.mp hn; have := (hle1.mp hle).2; omega⟩ h
        · rfl
      · rfl
  have hR2 : (if s0 + sk2 ≤ e then
        MvPowerSeries.coeff (e - (s0 + sk2)) (mapVarsSeries (substZeroMap k.succ) A) else 0) =
      if e 0 = 1 ∧ 2 ≤ e k.succ then MvPowerSeries.coeff (mergeExp k (e - sk)) A else 0 := by
    by_cases h : e 0 = 1 ∧ 2 ≤ e k.succ
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (hle2.mpr ⟨by omega, h.2⟩) h',
        ite_eq_left_iff.mpr fun h' ↦ absurd h h',
        coeff_mapVarsSeries_injective (substZeroMap_injective k.succ)]
      split_ifs with hn
      · refine congrArg (fun x ↦ MvPowerSeries.coeff x A) ?_
        ext i; cases i using Fin.cases with
        | zero =>
          change (e - (s0 + sk2)) (substZeroMap k.succ 0) = (e - sk) 0 + (e - sk) k.succ - 2
          rw [substZeroMap_zero]; simp only [Finsupp.tsub_apply, Finsupp.add_apply, hs0_k, hsk_0,
            show sk2 k.succ = 2 from Finsupp.single_eq_same,
            show sk k.succ = 1 from Finsupp.single_eq_same]; omega
        | succ j =>
          change (e - (s0 + sk2)) (substZeroMap k.succ j.succ) = (e - sk) (k.succ.succAbove j.succ)
          rw [substZeroMap_succ]; simp only [Finsupp.tsub_apply, Finsupp.add_apply, hs0_j j,
            hsk_j j, hsk2_j j]
      · exact absurd (hnot2.mpr (by omega)) hn
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; split_ifs with hle
      · rw [coeff_mapVarsSeries_injective (substZeroMap_injective k.succ)]
        split_ifs with hn
        · exact absurd ⟨by have := hnot2.mp hn; have := (hle2.mp hle).1; omega, (hle2.mp hle).2⟩ h
        · rfl
      · rfl
  rw [hL0, hLk, hR1, hR2]
  by_cases h02 : 2 ≤ e 0 <;> by_cases hk2 : 2 ≤ e k.succ
  · have hmeq : mergeExp k (e - s0) = mergeExp k (e - sk) := by
      ext i; cases i using Fin.cases with
      | zero =>
        change (e - s0) 0 + (e - s0) k.succ - 2 = (e - sk) 0 + (e - sk) k.succ - 2
        simp only [Finsupp.tsub_apply, hs0_k, hsk_0, show s0 0 = 1 from Finsupp.single_eq_same,
          show sk k.succ = 1 from Finsupp.single_eq_same]; omega
      | succ j =>
        change (e - s0) (k.succ.succAbove j.succ) = (e - sk) (k.succ.succAbove j.succ)
        simp only [Finsupp.tsub_apply, hs0_j j, hsk_j j]
    simp [h02, hk2, show 1 ≤ e 0 by omega, show 1 ≤ e k.succ by omega, show e 0 ≠ 1 by omega,
      show e k.succ ≠ 1 by omega, hmeq]
  · by_cases hk1 : e k.succ = 1
    · simp [h02, hk1]
    · simp [h02, hk2, hk1, show ¬ (1 ≤ e k.succ) by omega]
  · by_cases h01 : e 0 = 1
    · simp [hk2, h01]
    · simp [h02, hk2, h01, show ¬ (1 ≤ e 0) by omega]
  · simp [h02, hk2]

/-- Cancellation of `MvPowerSeries.X i - MvPowerSeries.X j` (`i ≠ j`) in
`MvPowerSeries (Fin n) ℚ`. -/
theorem mul_X_sub_X_cancel {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {f g : MvPowerSeries (Fin n) ℚ}
    (h : (MvPowerSeries.X i - MvPowerSeries.X j) * f =
      (MvPowerSeries.X i - MvPowerSeries.X j) * g) : f = g := by
  suffices ∀ h0 : MvPowerSeries (Fin n) ℚ,
      (MvPowerSeries.X i - MvPowerSeries.X j) * h0 = 0 → h0 = 0 by
    exact sub_eq_zero.mp (this (f - g) (by rw [mul_sub, h, sub_self]))
  intro h0 hz
  let si : Fin n →₀ ℕ := Finsupp.single i 1
  let sj : Fin n →₀ ℕ := Finsupp.single j 1
  have hsi_i : si i = 1 := Finsupp.single_eq_same
  have hsi_j : si j = 0 := Finsupp.single_eq_of_ne hij.symm
  have hsj_j : sj j = 1 := Finsupp.single_eq_same
  suffices ∀ k : ℕ, ∀ e : Fin n →₀ ℕ, e j = k → MvPowerSeries.coeff e h0 = 0 by
    ext e; exact this (e j) e rfl
  intro k; induction k with
  | zero =>
    intro e hej
    have hc := congrArg (MvPowerSeries.coeff (e + si)) hz
    rw [sub_mul, map_sub, map_zero, coeff_X_mul_eq, coeff_X_mul_eq] at hc
    change (if 0 < (e + si) i then MvPowerSeries.coeff (e + si - si) h0 else 0) -
      (if 0 < (e + si) j then MvPowerSeries.coeff (e + si - sj) h0 else 0) = 0 at hc
    have hsub : e + si - si = e := by
      ext a; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
    simp only [Finsupp.add_apply, hsi_i, hsi_j, hej, add_zero, Nat.zero_lt_succ, lt_self_iff_false,
      ↓reduceIte, sub_zero, hsub] at hc
    exact hc
  | succ k ih =>
    intro e hej
    have hc := congrArg (MvPowerSeries.coeff (e + si)) hz
    rw [sub_mul, map_sub, map_zero, coeff_X_mul_eq, coeff_X_mul_eq] at hc
    change (if 0 < (e + si) i then MvPowerSeries.coeff (e + si - si) h0 else 0) -
      (if 0 < (e + si) j then MvPowerSeries.coeff (e + si - sj) h0 else 0) = 0 at hc
    have hsub : e + si - si = e := by
      ext a; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
    have hprev : MvPowerSeries.coeff (e + si - sj) h0 = 0 :=
      ih _ (by simp [Finsupp.tsub_apply, Finsupp.add_apply, hsi_j, hsj_j, hej])
    simp only [Finsupp.add_apply, hsi_i, hsi_j, hej, add_zero, Nat.zero_lt_succ, ↓reduceIte,
      hsub, hprev, sub_zero] at hc
    exact hc

/-! ### 2. Injectivity of `evalLaurentInSeries`, Boundary Vanishing, and Euler Uniqueness -/

/-- Constant terms of the univariate spectral unit `catalanTUnitUnivar` and its inverse are `-1`. -/
theorem constantCoeff_catalanTUnitUnivar :
    PowerSeries.constantCoeff (catalanTUnitUnivar : PowerSeries ℚ) = -1 ∧
      PowerSeries.constantCoeff
        ((catalanTUnitUnivar⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = -1 := by
  have h1 := congrArg PowerSeries.constantCoeff mul_catalanTUnitUnivar.1
  have h2 := congrArg PowerSeries.constantCoeff mul_catalanTUnitUnivar.2
  simp only [map_mul, map_sub, map_add, map_neg, map_one, constantCoeff_catalanOddSeries, sub_zero,
    add_zero, one_mul] at h1 h2
  exact ⟨h1, h2⟩

private lemma catalanTUnitUnivar_add_one_factor :
    ∃ ρ : PowerSeries ℚ,
      (catalanTUnitUnivar : PowerSeries ℚ) + 1 = PowerSeries.X * ρ ∧
        PowerSeries.constantCoeff ρ = -2 := by
  set σ : PowerSeries ℚ := (catalanTUnitUnivar : PowerSeries ℚ) + 1
  have hrel : (1 - catalanOddSeries) * σ = (-2 : ℚ) • catalanOddSeries := by
    have h2 : (1 - catalanOddSeries) * σ =
        (1 - catalanOddSeries) * (catalanTUnitUnivar : PowerSeries ℚ) + (1 - catalanOddSeries) := by
      dsimp only [σ]; ring
    rw [h2, mul_catalanTUnitUnivar.1, Algebra.smul_def, map_neg, map_ofNat]; ring
  have hc0 : PowerSeries.coeff 0 σ = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_one,
      constantCoeff_catalanTUnitUnivar.1]; ring
  have hc1 : PowerSeries.coeff 1 σ = -2 := by
    have h := congrArg (PowerSeries.coeff 1) hrel
    have hant1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    rw [PowerSeries.coeff_mul, hant1, Finset.sum_pair (by decide)] at h
    have hz1 : PowerSeries.coeff 1 catalanOddSeries = 1 := by
      simpa [catalan_zero] using coeff_catalanOddSeries_odd 0
    simp only [map_sub, PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_catalanOddSeries, sub_zero, one_mul, hc0, mul_zero, add_zero, map_smul,
      smul_eq_mul, hz1, mul_one] at h
    exact h
  refine ⟨PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) σ, ?_, ?_⟩
  · ext k; cases k with
    | zero => simp [hc0]
    | succ k => rw [mul_comm, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; exact hc1

private lemma aeval_catalanTUnit_add_one_eq_zero {n : ℕ} {H : MvPolynomial (Fin n) ℚ}
    (hH : MvPolynomial.aeval (fun i ↦ (catalanTUnit i : MvPowerSeries (Fin n) ℚ) + 1) H = 0) :
    H = 0 := by
  classical
  by_contra hHne
  obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_min_image H.support (fun e ↦ ∑ i : Fin n, e i)
    (MvPolynomial.support_nonempty.mpr hHne)
  obtain ⟨ρ, hσ_eq, hρ0⟩ := catalanTUnitUnivar_add_one_factor
  let s : Fin n → MvPowerSeries (Fin n) ℚ := fun i ↦ (catalanTUnit i : MvPowerSeries (Fin n) ℚ) + 1
  have hs_eq : ∀ i : Fin n, s i = MvPowerSeries.X i * ρ.toMvPowerSeries i := fun i ↦ by
    simpa [s, catalanTUnit, map_add, map_one, map_mul] using
      congrArg (PowerSeries.toMvPowerSeries (R := ℚ) i) hσ_eq
  have hprod_s : ∀ e : Fin n →₀ ℕ, e.prod (fun i k ↦ s i ^ k) =
      MvPowerSeries.monomial e 1 * ∏ i : Fin n, (ρ.toMvPowerSeries i) ^ (e i) := fun e ↦ by
    rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ e.support)
      fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]]
    simp only [hs_eq, mul_pow, Finset.prod_mul_distrib, prod_X_pow_eq_monomial]
  have hconst_U : ∀ e : Fin n →₀ ℕ,
      MvPowerSeries.constantCoeff (∏ i : Fin n, (ρ.toMvPowerSeries i) ^ (e i)) =
        ∏ i : Fin n, (-2 : ℚ) ^ (e i) := fun e ↦ by
    rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_toMvPowerSeries]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hρ0]
  have hcoeff := congrArg (MvPowerSeries.coeff e₀) hH
  rw [map_zero, MvPolynomial.as_sum H, map_sum, map_sum] at hcoeff
  have hsum_eq : ∑ x ∈ H.support, MvPowerSeries.coeff e₀
        (MvPolynomial.aeval s (MvPolynomial.monomial x (H.coeff x))) =
      MvPowerSeries.coeff e₀ (MvPolynomial.aeval s (MvPolynomial.monomial e₀ (H.coeff e₀))) := by
    refine Finset.sum_eq_single e₀ (fun e he hne_e ↦ ?_) (fun hnot ↦ absurd he₀ hnot)
    rw [MvPolynomial.aeval_monomial, hprod_s e, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, map_smul, coeff_monomial_one_mul]
    have hnle : ¬ (e ≤ e₀) := fun hle ↦ hne_e <| by
      have hsum_eq' : ∑ i : Fin n, e i = ∑ i : Fin n, e₀ i :=
        le_antisymm (Finset.sum_le_sum fun i _ ↦ hle i) (hmin e he)
      ext i; exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum_eq' i (Finset.mem_univ i)
    simp [hnle]
  rw [hsum_eq, MvPolynomial.aeval_monomial, hprod_s e₀, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, map_smul, coeff_monomial_one_mul,
    ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, tsub_self,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hconst_U e₀, smul_eq_mul] at hcoeff
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp he₀)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (by norm_num)) hcoeff

/-- **Injectivity of spectral Catalan series evaluation**: the `ℚ`-algebra homomorphism
`evalLaurentInSeries : LaurentPoly n →ₐ[ℚ] MvPowerSeries (Fin n) ℚ` is injective. -/
theorem evalLaurentInSeries_injective {n : ℕ} :
    Function.Injective (evalLaurentInSeries (n := n)) := by
  classical
  rw [injective_iff_map_eq_zero]; intro F hF
  let N : ℕ := F.coeff.support.sup expAbsDeg
  let M : LaurentPoly n := ∏ i : Fin n, laurentVar i ^ N
  let Minv : LaurentPoly n := ∏ i : Fin n, laurentInvVar i ^ N
  have hM : Minv * M = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by rw [← mul_pow, laurentInvVar_mul_laurentVar, one_pow]
  let G : LaurentPoly n := M * F
  have hGnonneg : ∀ e ∈ G.coeff.support, ∀ i : Fin n, 0 ≤ e i := by
    intro e he i
    have hM_eq : M = AddMonoidAlgebra.single (∑ j : Fin n, Finsupp.single j (N : ℤ)) 1 := by
      have hp : ∀ a : Fin n, laurentVar a ^ N =
          AddMonoidAlgebra.single (Finsupp.single a (N : ℤ)) 1 := fun a ↦ by
        induction N with
        | zero => simp [AddMonoidAlgebra.one_def]
        | succ k ihk =>
          rw [pow_succ, ihk, laurentVar_eq_single, AddMonoidAlgebra.single_mul_single,
            ← Finsupp.single_add, mul_one]; norm_cast
      have h1 : ∀ s : Finset (Fin n), ∏ j ∈ s, laurentVar j ^ N =
          AddMonoidAlgebra.single (∑ j ∈ s, Finsupp.single j (N : ℤ)) 1 := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp [AddMonoidAlgebra.one_def]
        | cons a s _ ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih, hp a, AddMonoidAlgebra.single_mul_single,
            mul_one]
      exact h1 Finset.univ
    open Pointwise in
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset M F he)
    rw [hM_eq, AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at ha; subst ha
    have hle1 : (b i).natAbs ≤ expAbsDeg b := by
      rw [expAbsDeg_eq_sum]
      exact Finset.single_le_sum (f := fun j : Fin n ↦ (b j).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    have hle : (b i).natAbs ≤ N := le_trans hle1 (Finset.le_sup (f := expAbsDeg) hb)
    have hsum_i : (∑ j : Fin n, Finsupp.single j (N : ℤ)) i = (N : ℤ) := by
      have hgen : ∀ s : Finset (Fin n),
          (∑ j ∈ s, Finsupp.single j (N : ℤ)) i = if i ∈ s then (N : ℤ) else 0 := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih =>
          rw [Finset.sum_cons, Finsupp.add_apply, ih, Finsupp.single_apply]
          by_cases hix : x = i
          · subst hix; simp [hx]
          · simp [hix, Ne.symm hix]
      simp [hgen Finset.univ]
    rw [Finsupp.add_apply, hsum_i]; omega
  let P : MvPolynomial (Fin n) ℚ :=
    ∑ e ∈ G.coeff.support, MvPolynomial.monomial (e.mapRange Int.toNat rfl) (G.coeff e)
  have hP_eval : MvPolynomial.aeval (fun i ↦ (catalanTUnit i : MvPowerSeries (Fin n) ℚ)) P = 0 := by
    have hG0 : evalLaurentInSeries G = 0 := by simp [G, hF]
    rw [← hG0, map_sum]; conv_rhs => rw [laurentPoly_eq_sum_single G, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [MvPolynomial.aeval_monomial, evalLaurentInSeries_single]; congr 1
    rw [Finsupp.prod, ← Finset.prod_subset (Finset.subset_univ _)]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finsupp.mapRange_apply]
      have hcast : ((e i).toNat : ℤ) = e i := Int.toNat_of_nonneg (hGnonneg e he i)
      conv_rhs => rw [← hcast]
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    · intro i _ hi; rw [Finsupp.notMem_support_iff, Finsupp.mapRange_apply] at hi
      have hnn := hGnonneg e he i; have hi0 : e i = 0 := by omega
      simp [hi0]
  let shiftSub : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.X i - 1
  have hH0 : shiftSub P = 0 := aeval_catalanTUnit_add_one_eq_zero <| by
    have hcomp : (MvPolynomial.aeval fun i ↦ (catalanTUnit i : MvPowerSeries (Fin n) ℚ) + 1).comp
        shiftSub = MvPolynomial.aeval (fun i ↦ (catalanTUnit i : MvPowerSeries (Fin n) ℚ)) := by
      ext i; simp [shiftSub]
    simpa [AlgHom.comp_apply, hP_eval] using AlgHom.congr_fun hcomp P
  have hP0 : P = 0 := by
    have hcomp : (MvPolynomial.aeval fun i : Fin n ↦ MvPolynomial.X i + 1).comp shiftSub =
        AlgHom.id ℚ (MvPolynomial (Fin n) ℚ) := by ext i; simp [shiftSub]
    have h1 := AlgHom.congr_fun hcomp P
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at h1; rw [← h1, hH0, map_zero]
  have hG_zero : G = 0 := by
    ext e; by_cases he : e ∈ G.coeff.support
    · exfalso
      have hce := congrArg (fun q : MvPolynomial (Fin n) ℚ ↦ q.coeff (e.mapRange Int.toNat rfl)) hP0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hce
      have hsum_e : ∑ x ∈ G.coeff.support, (MvPolynomial.monomial (x.mapRange Int.toNat rfl)
            (G.coeff x)).coeff (e.mapRange Int.toNat rfl) = G.coeff e := by
        rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · intro a ha hne; rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]; intro hmap
          exfalso; apply hne; ext i; have h1 := congrArg (fun x : Fin n →₀ ℕ ↦ x i) hmap
          simp only [Finsupp.mapRange_apply] at h1
          have hna := hGnonneg a ha i; have hne' := hGnonneg e he i; omega
        · intro hnot; exact absurd he hnot
      rw [hsum_e] at hce; exact Finsupp.mem_support_iff.mp he hce
    · exact Finsupp.notMem_support_iff.mp he
  calc F = Minv * M * F := by rw [hM, one_mul]
    _ = Minv * G := by rw [mul_assoc]
    _ = 0 := by rw [hG_zero, mul_zero]

private noncomputable def evalZeroVarSeries {m : ℕ} :
    MvPowerSeries (Fin (m + 1)) ℚ →ₐ[ℚ] MvPowerSeries (Fin m) ℚ :=
  MvPowerSeries.substAlgHom (a := Fin.cases (0 : MvPowerSeries (Fin m) ℚ) fun j ↦ MvPowerSeries.X j)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      cases i using Fin.cases with | zero => simp | succ j => exact MvPowerSeries.constantCoeff_X j)

private lemma coeff_evalZeroVarSeries {m : ℕ} (f : MvPowerSeries (Fin (m + 1)) ℚ)
    (a : Fin m →₀ ℕ) :
    MvPowerSeries.coeff a (evalZeroVarSeries f) =
      MvPowerSeries.coeff (Finsupp.mapDomain Fin.succ a) f := by
  let vec : Fin (m + 1) → MvPowerSeries (Fin m) ℚ := Fin.cases 0 fun j ↦ MvPowerSeries.X j
  have hsub : MvPowerSeries.HasSubst vec := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
    cases i using Fin.cases with
    | zero => simp [vec]
    | succ j => exact MvPowerSeries.constantCoeff_X j
  rw [evalZeroVarSeries, MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst hsub]
  let tgt : Fin (m + 1) →₀ ℕ := Finsupp.mapDomain Fin.succ a
  have hprod : ∀ d : Fin (m + 1) →₀ ℕ, d.prod (fun s k ↦ vec s ^ k) =
      if d 0 = 0 then MvPowerSeries.monomial (d.comapDomain Fin.succ (Fin.succ_injective m).injOn) 1
      else 0 := fun d ↦ by
    by_cases h0 : d 0 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, Finsupp.prod,
        Finset.prod_subset (Finset.subset_univ d.support) fun s _ hs ↦ by
          simp [Finsupp.notMem_support_iff.mp hs],
        Fin.prod_univ_succ, show vec 0 = 0 from rfl, h0, pow_zero, one_mul,
        ← prod_X_pow_eq_monomial]; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, Finsupp.prod,
        ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.mpr h0),
        show vec 0 = 0 from rfl, zero_pow h0, zero_mul]
  rw [finsum_eq_single _ tgt]
  · have h0 : tgt 0 = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj)
    have hc : tgt.comapDomain Fin.succ (Fin.succ_injective m).injOn = a := by
      ext j; simp [tgt, Finsupp.comapDomain_apply,
        Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)]
    rw [hprod tgt, ite_eq_left_iff.mpr fun h ↦ absurd h0 h, hc, MvPowerSeries.coeff_monomial]
    simp [tgt]
  · intro d hd; rw [hprod d]; split_ifs with h0
    · rw [MvPowerSeries.coeff_monomial]; split_ifs with hc
      · exfalso; apply hd; ext i; cases i using Fin.cases with
        | zero =>
          rw [h0, Finsupp.mapDomain_of_notMem_range _ _
            (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj)]
        | succ j =>
          rw [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m), hc,
            Finsupp.comapDomain_apply]
      · simp
    · simp

private lemma evalZeroVarSeries_evalLaurentInSeries {m : ℕ} (F : LaurentPoly (m + 1)) :
    evalZeroVarSeries (evalLaurentInSeries F) = evalLaurentInSeries (laurentEvalVar 0 (-1) F) := by
  have ht0_gen : ∀ p : PowerSeries ℚ, PowerSeries.constantCoeff p = -1 →
      evalZeroVarSeries (m := m) (p.toMvPowerSeries 0) = -1 := fun p hp ↦ by
    ext a; rw [coeff_evalZeroVarSeries, PowerSeries.coeff_toMvPowerSeries, map_neg,
      MvPowerSeries.coeff_one]
    have h0 : (Finsupp.mapDomain Fin.succ a) 0 = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj)
    rw [h0, Finsupp.single_zero]
    by_cases ha : a = 0
    · subst ha; simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hp]
    · have hne : Finsupp.mapDomain Fin.succ a ≠ 0 := fun h ↦
        ha (Finsupp.mapDomain_injective (Fin.succ_injective m) (by simpa using h))
      simp [ha, hne]
  have hts : ∀ (p : PowerSeries ℚ) (j : Fin m),
      evalZeroVarSeries (m := m) (p.toMvPowerSeries j.succ) = p.toMvPowerSeries j := fun p j ↦ by
    ext a; rw [coeff_evalZeroVarSeries, PowerSeries.coeff_toMvPowerSeries,
      PowerSeries.coeff_toMvPowerSeries,
      Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)]
    have hiff : Finsupp.mapDomain Fin.succ a = Finsupp.single j.succ (a j) ↔
        a = Finsupp.single j (a j) := by
      rw [← Finsupp.mapDomain_single]
      exact (Finsupp.mapDomain_injective (Fin.succ_injective m)).eq_iff
    simp [hiff]
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e c =>
    rw [laurentEvalVar_single, evalLaurentInSeries_single, evalLaurentInSeries_single, map_mul,
      AlgHom.commutes, map_prod,
      Fin.prod_univ_succ, map_mul, mul_assoc]; congr 1
    have hneg : evalZeroVarSeries (m := m) ((catalanTUnit 0 ^ (e 0) :
          (MvPowerSeries (Fin (m + 1)) ℚ)ˣ) : MvPowerSeries (Fin (m + 1)) ℚ) =
        algebraMap ℚ (MvPowerSeries (Fin m) ℚ) (((-1 : ℚˣ) ^ (e 0) : ℚˣ) : ℚ) := by
      cases e 0 with
      | ofNat k =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
        have ht0 : evalZeroVarSeries (m := m) ((catalanTUnit 0 :
            (MvPowerSeries (Fin (m + 1)) ℚ)ˣ) : MvPowerSeries (Fin (m + 1)) ℚ) = -1 := by
          rw [catalanTUnit_eq_map]; exact ht0_gen _ constantCoeff_catalanTUnitUnivar.1
        rw [ht0, show ((-1 : ℚˣ) : ℚ) = -1 from rfl, map_neg, map_one]
      | negSucc k =>
        simp only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, map_pow]
        have hti0 : evalZeroVarSeries (m := m)
            (((catalanTUnit 0)⁻¹ : (MvPowerSeries (Fin (m + 1)) ℚ)ˣ) :
              MvPowerSeries (Fin (m + 1)) ℚ) = -1 := by
          rw [catalanTUnit_eq_map]; exact ht0_gen _ constantCoeff_catalanTUnitUnivar.2
        rw [hti0, show (((-1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) = -1 by decide, map_neg, map_one]
    rw [hneg]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Finsupp.comapDomain_apply, show (0 : Fin (m + 1)).succAbove j = j.succ from rfl]
    cases e j.succ with
    | ofNat k =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
      exact congrArg (· ^ k) (hts (catalanTUnitUnivar : PowerSeries ℚ) j)
    | negSucc k =>
      simp only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, map_pow]
      exact congrArg (· ^ (k + 1))
        (hts ((catalanTUnitUnivar⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) j)

/-- **Boundary vanishing at `u_0 = 0`**: if `laurentEvalVar 0 (-1) F = 0`, then every coefficient
of `evalLaurentInSeries F` with `e 0 = 0` vanishes. -/
theorem coeff_evalLaurentInSeries_zero_of_evalVar_negOne {m : ℕ} {F : LaurentPoly (m + 1)}
    (h : laurentEvalVar 0 (-1) F = 0) (e : Fin (m + 1) →₀ ℕ) (he : e 0 = 0) :
    MvPowerSeries.coeff e (evalLaurentInSeries F) = 0 := by
  let a : Fin m →₀ ℕ := e.comapDomain Fin.succ (Fin.succ_injective m).injOn
  have hmap : Finsupp.mapDomain Fin.succ a = e := by
    ext i; cases i using Fin.cases with
    | zero =>
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj),
        he]
    | succ j =>
      rw [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m), Finsupp.comapDomain_apply]
  rw [← hmap, ← coeff_evalZeroVarSeries, evalZeroVarSeries_evalLaurentInSeries, h, map_zero,
    map_zero]

/-- **Euler-derivation uniqueness**: two power series with the same `eulerDerivSeries 0` that
both vanish on all exponents with `e 0 = 0` are equal. -/
theorem eq_of_eulerDerivSeries_eq_of_zero {m : ℕ} {f g : MvPowerSeries (Fin (m + 1)) ℚ}
    (hd : eulerDerivSeries 0 f = eulerDerivSeries 0 g)
    (hf : ∀ e, e 0 = 0 → MvPowerSeries.coeff e f = 0)
    (hg : ∀ e, e 0 = 0 → MvPowerSeries.coeff e g = 0) : f = g := by
  ext e; by_cases h0 : e 0 = 0
  · rw [hf e h0, hg e h0]
  · have hc := congrArg (MvPowerSeries.coeff e) hd
    simp only [coeff_eulerDerivSeries] at hc
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr h0) hc

/-! ### 3. Unstable `(0, 1)` and `(0, 2)` Closed Series Identities -/

private lemma constantCoeff_toMvPowerSeries {n : ℕ} (i : Fin n) (p : PowerSeries ℚ) :
    MvPowerSeries.constantCoeff (p.toMvPowerSeries i) = PowerSeries.constantCoeff p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_toMvPowerSeries]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma isUnit_of_constantCoeff_ne_zero {n : ℕ} {f : MvPowerSeries (Fin n) ℚ}
    (h : MvPowerSeries.constantCoeff f ≠ 0) : IsUnit f :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

private lemma coeff_catalanOddSeries_sq (k : ℕ) :
    PowerSeries.coeff k (catalanOddSeries ^ 2) =
      if 0 < k ∧ k % 2 = 0 then (catalan (k / 2) : ℚ) else 0 := by
  have hmul : PowerSeries.X * catalanOddSeries ^ 2 = catalanOddSeries - PowerSeries.X := by
    have h := catalanOddSeries_eq; linear_combination -h
  have hstep : PowerSeries.coeff k (catalanOddSeries ^ 2) =
      PowerSeries.coeff (k + 1) (catalanOddSeries - PowerSeries.X) := by
    rw [← hmul, mul_comm, PowerSeries.coeff_succ_mul_X]
  rw [hstep, map_sub, PowerSeries.coeff_X]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · cases m with
    | zero =>
      simp only [mul_zero, zero_add, ↓reduceIte, lt_self_iff_false, false_and]
      have h1 := coeff_catalanOddSeries_odd 0
      simp only [mul_zero, zero_add, catalan_zero, Nat.cast_one] at h1
      rw [h1, sub_self]
    | succ m =>
      have hne : 2 * (m + 1) + 1 ≠ 1 := by omega
      have hpos : 0 < 2 * (m + 1) ∧ 2 * (m + 1) % 2 = 0 := by omega
      rw [coeff_catalanOddSeries_odd (m + 1), ite_eq_right_iff.mpr fun h ↦ absurd h hne, sub_zero,
        ite_eq_left_iff.mpr fun h ↦ absurd hpos h, show 2 * (m + 1) / 2 = m + 1 by omega]
  · have hodd : ¬ (0 < 2 * m + 1 ∧ (2 * m + 1) % 2 = 0) := by omega
    have hne : 2 * (m + 1) ≠ 1 := by omega
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, coeff_catalanOddSeries_even,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, sub_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hodd]

/-- **Unstable `(0, 1)` generating series**:
`u_0 ∂_{u_0} F_{0,1}(u_0) = z_0(u_0)^2`. -/
theorem eulerDerivSeries_cellGraphGenSeries_zero_one :
    eulerDerivSeries 0 (cellGraphGenSeries 0 1) = catalanZSeries 0 ^ 2 := by
  ext e
  have he_eq : e = Finsupp.single 0 (e 0) :=
    Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  rw [coeff_eulerDerivSeries, coeff_cellGraphGenSeries, catalanZSeries_eq_toMvPowerSeries,
    ← map_pow, PowerSeries.coeff_toMvPowerSeries, ite_eq_left_iff.mpr fun h ↦ absurd he_eq h,
    coeff_catalanOddSeries_sq]
  by_cases h0 : 0 < e 0
  · have hall : ∀ i : Fin 1, 0 < e i := fun i ↦ by rwa [Subsingleton.elim i 0]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, Fin.prod_univ_one,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    have hfun : (fun i : Fin 1 ↦ e i) = ![e 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    rw [hfun]
    rcases Nat.even_or_odd' (e 0) with ⟨m, hm | hm⟩
    · have hc : 0 < e 0 ∧ e 0 % 2 = 0 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, hm, show 2 * m / 2 = m by omega,
        cellGraphCount_zero_one_even (by omega)]
    · have hc : ¬ (0 < e 0 ∧ e 0 % 2 = 0) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      exact_mod_cast cellGraphCount_of_odd_sum (g := 0) (μ := ![e 0]) ⟨m, by simp [hm]⟩
  · have hnot : ¬ ∀ i : Fin 1, 0 < e i := fun h ↦ h0 (h 0)
    have hc : ¬ (0 < e 0 ∧ e 0 % 2 = 0) := fun h ↦ h0 h.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hc]

/-- Coefficient formula for `2 * u_0 * z_0 * A` when `A` vanishes at `e 0 = 0`:
extracts the genus-0 single-vertex loop-splitting terms (`a = 0` and `1 ≤ a < e 0 - 2`). -/
theorem coeff_two_X_mul_catalanZSeries_mul {n : ℕ} {A : MvPowerSeries (Fin (n + 1)) ℚ}
    (hA : ∀ d, d 0 = 0 → MvPowerSeries.coeff d A = 0) (e : Fin (n + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (2 * MvPowerSeries.X 0 * catalanZSeries 0 * A) =
      if 2 < e 0 then
        2 * MvPowerSeries.coeff (e - Finsupp.single 0 2) A +
        2 * ∑ a ∈ Finset.Ico 1 (e 0 - 2),
          (cellGraphCount 0 ![a] : ℚ) * MvPowerSeries.coeff (e - Finsupp.single 0 (a + 2)) A
      else 0 := by
  have hXz : (2 : MvPowerSeries (Fin (n + 1)) ℚ) * MvPowerSeries.X 0 * catalanZSeries 0 =
      ((2 : ℚ) • (PowerSeries.X * catalanOddSeries)).toMvPowerSeries 0 := by
    rw [catalanZSeries_eq_toMvPowerSeries, map_smul, map_mul, Algebra.smul_def, map_ofNat,
      mul_assoc]
    simp
  rw [hXz, MvPowerSeries.coeff_mul]
  have hcoeff_u : ∀ k : ℕ, PowerSeries.coeff k ((2 : ℚ) • (PowerSeries.X * catalanOddSeries)) =
      if 2 ≤ k then if k = 2 then 2 else 2 * (cellGraphCount 0 ![k - 2] : ℚ) else 0 := fun k ↦ by
    rw [map_smul, smul_eq_mul]
    cases k with
    | zero => simp
    | succ k =>
      rw [mul_comm PowerSeries.X _, PowerSeries.coeff_succ_mul_X]
      cases k with
      | zero => simp [coeff_catalanOddSeries_even 0]
      | succ k =>
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (show 2 ≤ k + 1 + 1 by omega) h]
        cases k with
        | zero => simp [coeff_catalanOddSeries_odd 0, catalan_zero]
        | succ k =>
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            show k + 1 + 1 + 1 - 2 = k + 1 by omega]
          rcases Nat.even_or_odd' (k + 1) with ⟨m, hm | hm⟩
          · rw [show k + 1 + 1 = 2 * m + 1 by omega, coeff_catalanOddSeries_odd m, hm,
              cellGraphCount_zero_one_even (by omega)]
          · rw [show k + 1 + 1 = 2 * (m + 1) by omega, coeff_catalanOddSeries_even (m + 1),
              mul_zero, cellGraphCount_of_odd_sum (g := 0) (μ := ![k + 1]) ⟨m, by simp [hm]⟩,
              Nat.cast_zero, mul_zero]
  let φ : ℕ → (Fin (n + 1) →₀ ℕ) × (Fin (n + 1) →₀ ℕ) :=
    fun k ↦ (Finsupp.single 0 k, e - Finsupp.single 0 k)
  have hsum_range : ∑ p ∈ Finset.antidiagonal e,
      MvPowerSeries.coeff p.1 (((2 : ℚ) • (PowerSeries.X * catalanOddSeries)).toMvPowerSeries 0) *
        MvPowerSeries.coeff p.2 A =
      ∑ k ∈ Finset.Ico 2 (e 0),
        PowerSeries.coeff k ((2 : ℚ) • (PowerSeries.X * catalanOddSeries)) *
          MvPowerSeries.coeff (e - Finsupp.single 0 k) A := by
    rw [← Finset.sum_subset (s₁ := (Finset.Ico 2 (e 0)).image φ) (fun p hp ↦ ?_)
      (fun p hp hnot ↦ ?_), Finset.sum_image (fun a _ b _ hab ↦ by
        simpa [φ] using congrArg (fun x ↦ x.1 0) hab)]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [PowerSeries.coeff_toMvPowerSeries]; simp [φ]
    · rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      rw [Finset.mem_Ico] at hk; rw [Finset.mem_antidiagonal]
      ext i; by_cases hi : i = 0
      · subst hi; simp [φ]; omega
      · simp only [φ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi,
          Nat.sub_zero, zero_add]
    · rw [Finset.mem_antidiagonal] at hp; rw [PowerSeries.coeff_toMvPowerSeries]
      split_ifs with hp1
      · by_cases hk2 : 2 ≤ p.1 0
        · by_cases hlt : p.1 0 < e 0
          · exfalso; apply hnot; refine Finset.mem_image.mpr ⟨p.1 0, Finset.mem_Ico.mpr ⟨hk2, hlt⟩,
              Prod.ext hp1.symm ?_⟩
            ext i; have hadd := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i) hp
            rw [Finsupp.add_apply] at hadd; rw [Finsupp.tsub_apply, ← hadd, hp1]; simp
          · have hp20 : p.2 0 = 0 := by
              have hadd := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f 0) hp
              rw [Finsupp.add_apply] at hadd; omega
            rw [hA p.2 hp20, mul_zero]
        · rw [hcoeff_u, ite_eq_right_iff.mpr fun h ↦ absurd h hk2, zero_mul]
      · rw [zero_mul]
  rw [hsum_range]
  by_cases h2 : 2 < e 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    have hsplit : Finset.Ico 2 (e 0) = insert 2 (Finset.Ico 3 (e 0)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), hcoeff_u 2,
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 2) (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun a ha ↦ ⟨a + 2, by rw [Finset.mem_Ico] at ha ⊢; omega, by omega⟩) (fun k hk ↦ ?_)
    rw [Finset.mem_Ico] at hk
    rw [hcoeff_u k, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show k - 2 + 2 = k by omega, mul_assoc]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, Finset.Ico_eq_empty (by omega), Finset.sum_empty]

private lemma one_sub_two_X_z_mul_G02 :
    (1 - 2 * MvPowerSeries.X 0 * catalanZSeries 0) *
      eulerDerivSeries 0 (cellGraphGenSeries 0 2) =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 +
        mergeSeries (r := 0) 0 (eulerDerivSeries 0 (cellGraphGenSeries 0 1)) := by
  set G02 : MvPowerSeries (Fin 2) ℚ := eulerDerivSeries 0 (cellGraphGenSeries 0 2)
  have hG02_zero : ∀ d : Fin 2 →₀ ℕ, d 0 = 0 → MvPowerSeries.coeff d G02 = 0 := fun d hd ↦ by
    simp [G02, coeff_eulerDerivSeries, hd]
  have hG02_pos : ∀ d : Fin 2 →₀ ℕ, 0 < d 0 → 0 < d 1 →
      MvPowerSeries.coeff d G02 = (cellGraphCount 0 (fun i ↦ d i) : ℚ) / (d 1 : ℚ) := by
    intro d h0 h1
    have hall : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> assumption
    rw [coeff_eulerDerivSeries, coeff_cellGraphGenSeries, ite_eq_left_iff.mpr fun h ↦ absurd hall h,
      Fin.prod_univ_two]
    have hd0 : (d 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
    have hd1 : (d 1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
    field_simp [hd0, hd1]
  ext e
  rw [sub_mul, one_mul, map_sub, coeff_two_X_mul_catalanZSeries_mul hG02_zero, map_add,
    coeff_mergeSeries, show MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X 1 =
      MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) by
        rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul],
    MvPowerSeries.coeff_monomial]
  have he11 : e = Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ↔ e 0 = 1 ∧ e 1 = 1 :=
    ⟨fun h ↦ ⟨by rw [h]; simp, by rw [h]; simp⟩,
      fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩
  by_cases h0 : 0 < e 0
  · by_cases h1 : 0 < e 1
    · have h1s : 0 < e (Fin.succ (0 : Fin 1)) := h1
      simp only [h0, h1s, and_self, ↓reduceIte]
      by_cases hbase : e 0 = 1 ∧ e 1 = 1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), sub_zero, hG02_pos e h0 h1,
          ite_eq_left_iff.mpr fun h ↦ absurd (he11.mpr hbase) h]
        have hmu : (fun i : Fin 2 ↦ e i) = ![1, 1] := by
          ext i; fin_cases i <;> simp [hbase.1, hbase.2]
        have hm0 :
            (Finsupp.equivFunOnFinite.symm
              (Fin.cons (e 0 + e (Fin.succ (0 : Fin 1)) - 2)
                fun j : Fin 0 ↦ e ((Fin.succ (0 : Fin 1)).succAbove j.succ))) (0 : Fin 1) = 0 := by
          change e 0 + e 1 - 2 = 0; omega
        rw [hmu, cellGraphCount_zero_one_one, hbase.2, Nat.cast_one, div_one,
          coeff_eulerDerivSeries, hm0, Nat.cast_zero, zero_mul, add_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (he11.mp h) hbase, zero_add, hG02_pos e h0 h1]
        have hrec := cellGraphCount_rec 0 (fun i : Fin 2 ↦ e i)
          (fun i ↦ by fin_cases i <;> assumption) (by intro h; exact absurd h.2.1 (by decide))
          (by rintro ⟨_, _, h0', h1'⟩; exact hbase ⟨h0', h1'⟩)
        have hmerge : (∑ k : Fin 1, e k.succ * cellGraphCount 0 (mergeProfile (fun i ↦ e i) k)) =
            e 1 * cellGraphCount 0 ![e 0 + e 1 - 2] := by
          rw [Fin.sum_univ_one]; congr 1
          exact congrArg (cellGraphCount 0) (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)
        have hupd : Function.update (fun i : Fin 2 ↦ e i) 0 (e 0 - 2) =
            fun i : Fin 2 ↦ (e - Finsupp.single (0 : Fin 2) (2 : ℕ)) i := by
          ext i; fin_cases i <;> simp
        have hsplit : ∑ a ∈ Finset.Ico 1 (e 0 - 2), ∑ g₁ ∈ Finset.range 1,
            ∑ I : Finset (Fin 1),
              cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) *
                cellGraphCount (0 - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) =
            2 * ∑ a ∈ Finset.Ico 1 (e 0 - 2),
              cellGraphCount 0 ![a] *
                cellGraphCount 0 (fun i : Fin 2 ↦ (e - Finsupp.single (0 : Fin 2) (a + 2)) i) := by
          have hsub_emp : ∀ x : ℕ, cellGraphCount 0 (subProfile (fun i ↦ e i) x ∅) =
              cellGraphCount 0 ![x] := fun x ↦ by
            rw [← cellGraphCount_comp_equiv 0 _
              (finCongr (by simp : (∅ : Finset (Fin 1)).card + 1 = 1)).symm]
            congr 1; funext i; rw [Subsingleton.elim i 0]; rfl
          have hsub_top : ∀ x : ℕ, cellGraphCount 0 (subProfile (fun i ↦ e i) x {0}) =
              cellGraphCount 0 ![x, e 1] := fun x ↦ by
            rw [← cellGraphCount_comp_equiv 0 _
              (finCongr (by simp : ({0} : Finset (Fin 1)).card + 1 = 2)).symm]
            congr 1; funext i; fin_cases i
            · rfl
            · change subProfile (fun i ↦ e i) x {0} (Fin.succ ⟨0, by simp⟩) = e 1
              rw [subProfile_succ, Subsingleton.elim (({0} : Finset (Fin 1)).orderEmbOfFin rfl _) 0]
              rfl
          have hI : ∀ a : ℕ, ∑ I : Finset (Fin 1),
              cellGraphCount 0 (subProfile (fun i ↦ e i) a I) *
                cellGraphCount 0 (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) =
              cellGraphCount 0 ![a] * cellGraphCount 0 ![e 0 - 2 - a, e 1] +
              cellGraphCount 0 ![a, e 1] * cellGraphCount 0 ![e 0 - 2 - a] := fun a ↦ by
            rw [show (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} by decide,
              Finset.sum_pair (by decide), show (∅ : Finset (Fin 1))ᶜ = {0} by decide,
              show ({0} : Finset (Fin 1))ᶜ = ∅ by decide, hsub_emp, hsub_top, hsub_top, hsub_emp]
          simp_rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, hI, Finset.sum_add_distrib]
          have hsym : ∑ a ∈ Finset.Ico 1 (e 0 - 2),
              cellGraphCount 0 ![a, e 1] * cellGraphCount 0 ![e 0 - 2 - a] =
              ∑ a ∈ Finset.Ico 1 (e 0 - 2),
                cellGraphCount 0 ![a] * cellGraphCount 0 ![e 0 - 2 - a, e 1] :=
            Finset.sum_bij (fun a _ ↦ e 0 - 2 - a)
              (fun a ha ↦ by rw [Finset.mem_Ico] at ha ⊢; omega)
              (fun a₁ ha₁ a₂ ha₂ heq ↦ by rw [Finset.mem_Ico] at ha₁ ha₂; omega)
              (fun b hb ↦ ⟨e 0 - 2 - b, by rw [Finset.mem_Ico] at hb ⊢; omega,
                by rw [Finset.mem_Ico] at hb; omega⟩)
              (fun a ha ↦ by
                rw [Finset.mem_Ico] at ha
                rw [show e 0 - 2 - (e 0 - 2 - a) = a by omega, mul_comm])
          rw [hsym, ← two_mul]; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
          congr 2; funext i; fin_cases i <;> simp; omega
        rw [hmerge, hupd, hsplit,
          ite_eq_right_iff.mpr fun (h : 2 < e 0 ∧ 1 ≤ 0) ↦ absurd h.2 (by decide),
          add_zero] at hrec
        have he1_ne : (e 1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
        have hm_val : MvPowerSeries.coeff
            (Finsupp.equivFunOnFinite.symm
              (Fin.cons (e 0 + e (Fin.succ (0 : Fin 1)) - 2)
                fun j : Fin 0 ↦ e ((Fin.succ (0 : Fin 1)).succAbove j.succ)))
            (eulerDerivSeries 0 (cellGraphGenSeries 0 1)) =
            (cellGraphCount 0 ![e 0 + e 1 - 2] : ℚ) := by
          have hall1 : ∀ i : Fin 1, 0 <
              (Finsupp.equivFunOnFinite.symm
                (Fin.cons (e 0 + e (Fin.succ (0 : Fin 1)) - 2)
                  fun j : Fin 0 ↦ e ((Fin.succ (0 : Fin 1)).succAbove j.succ))) i := fun i ↦ by
            rw [Subsingleton.elim i 0]
            change 0 < e 0 + e 1 - 2; omega
          rw [coeff_eulerDerivSeries, coeff_cellGraphGenSeries,
            ite_eq_left_iff.mpr fun h ↦ absurd hall1 h, Fin.prod_univ_one,
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hall1 0).ne')]
          congr 2; funext i; fin_cases i; rfl
        rw [hm_val]
        by_cases h2 : 2 < e 0
        · simp only [h2, ↓reduceIte] at hrec ⊢
          have hG_sub2 : MvPowerSeries.coeff (e - Finsupp.single 0 2) G02 =
              (cellGraphCount 0 (fun i : Fin 2 ↦ (e - Finsupp.single (0 : Fin 2) (2 : ℕ)) i) : ℚ) /
                (e 1 : ℚ) := by
            rw [hG02_pos _ (by simp; omega) (by simp; omega)]; simp
          have hG_suba : ∀ a ∈ Finset.Ico 1 (e 0 - 2),
              MvPowerSeries.coeff (e - Finsupp.single 0 (a + 2)) G02 =
                (cellGraphCount 0 (fun i : Fin 2 ↦ (e - Finsupp.single (0 : Fin 2) (a + 2)) i) :
                  ℚ) / (e 1 : ℚ) := fun a ha ↦ by
            rw [Finset.mem_Ico] at ha; rw [hG02_pos _ (by simp; omega) (by simp; omega)]; simp
          rw [hG_sub2, Finset.sum_congr rfl fun a ha ↦ by rw [hG_suba a ha, ← mul_div_assoc],
            ← Finset.sum_div, hrec]
          push_cast; field_simp [he1_ne]; ring
        · simp only [h2, ↓reduceIte, add_zero] at hrec ⊢
          rw [hrec]; push_cast; field_simp [he1_ne]; ring
    · have hG0 : ∀ k : ℕ, MvPowerSeries.coeff (e - Finsupp.single 0 k) G02 = 0 := fun k ↦ by
        rw [coeff_eulerDerivSeries, coeff_cellGraphGenSeries,
          ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h 1) h1, mul_zero]
      have h1s : ¬ (0 < e (Fin.succ (0 : Fin 1))) := h1
      have hne11 : e ≠ Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 := fun h ↦
        h1 (by rw [(he11.mp h).2]; omega)
      simp only [h1s, and_false, ↓reduceIte, hne11, add_zero,
        show MvPowerSeries.coeff e G02 = 0 by simpa using hG0 0]
      split_ifs
      · simp only [hG0, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
      · simp
  · have hne11 : e ≠ Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 := fun h ↦
      h0 (by rw [(he11.mp h).1]; omega)
    rw [hG02_zero e (by omega)]
    simp [h0, hne11, show ¬ (2 < e 0) by omega]

/-- **Unstable `(0, 2)` closed series identity**:
`(1 - z_0 z_1)(1 - z_0^2) (u_0 ∂_{u_0} F_{0,2}) = z_0 (1 + z_0^2) z_1`. -/
theorem eulerDerivSeries_cellGraphGenSeries_zero_two :
    (1 - catalanZSeries 0 * catalanZSeries 1) * (1 - catalanZSeries 0 ^ 2) *
      eulerDerivSeries 0 (cellGraphGenSeries 0 2) =
      catalanZSeries 0 * (1 + catalanZSeries 0 ^ 2) * catalanZSeries 1 := by
  set u₀ : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  set u₁ : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  set z₀ : MvPowerSeries (Fin 2) ℚ := catalanZSeries 0
  set z₁ : MvPowerSeries (Fin 2) ℚ := catalanZSeries 1
  set G02 : MvPowerSeries (Fin 2) ℚ := eulerDerivSeries 0 (cellGraphGenSeries 0 2)
  have hz0 : z₀ = u₀ * (1 + z₀ ^ 2) := catalanZSeries_eq 0
  have hz1 : z₁ = u₁ * (1 + z₁ ^ 2) := catalanZSeries_eq 1
  have h1 : (u₀ - u₁) * (1 - 2 * u₀ * z₀) * G02 = u₀ * u₁ * (z₀ - z₁) := by
    have hbase := congrArg ((u₀ - u₁) * ·) one_sub_two_X_z_mul_G02
    rw [mul_add, show u₀ - u₁ = MvPowerSeries.X 0 - MvPowerSeries.X (0 : Fin 1).succ from rfl,
      mul_sub_X_mergeSeries, eulerDerivSeries_cellGraphGenSeries_zero_one] at hbase
    have hm0 : mapVarsSeries ((0 : Fin 1).succ.succAbove) (catalanZSeries 0 ^ 2) = z₀ ^ 2 := by
      rw [map_pow, mapVarsSeries_catalanZSeries]; rfl
    have hm1 : mapVarsSeries (substZeroMap (0 : Fin 1).succ) (catalanZSeries 0 ^ 2) = z₁ ^ 2 := by
      rw [map_pow, mapVarsSeries_catalanZSeries, substZeroMap_zero]; rfl
    rw [hm0, hm1] at hbase
    calc (u₀ - u₁) * (1 - 2 * u₀ * z₀) * G02
        = (u₀ - u₁) * ((1 - 2 * u₀ * z₀) * G02) := by ring
      _ = (u₀ - u₁) * (u₀ * u₁) + u₀ * u₁ * (u₀ * z₀ ^ 2 - u₁ * z₁ ^ 2) := hbase
      _ = u₀ * u₁ * (u₀ * (1 + z₀ ^ 2) - u₁ * (1 + z₁ ^ 2)) := by ring
      _ = u₀ * u₁ * (z₀ - z₁) := by rw [← hz0, ← hz1]
  have h2 : (u₀ - u₁) * (((1 + z₀ ^ 2) * (1 + z₁ ^ 2)) * ((1 - z₀ * z₁) * (1 - z₀ ^ 2) * G02)) =
      (u₀ - u₁) * (((1 + z₀ ^ 2) * (1 + z₁ ^ 2)) * (z₀ * (1 + z₀ ^ 2) * z₁)) := by
    have hdiff : (1 + z₀ ^ 2) * (1 + z₁ ^ 2) * (u₀ - u₁) = (z₀ - z₁) * (1 - z₀ * z₁) := by
      linear_combination (1 + z₁ ^ 2) * (-hz0) - (1 + z₀ ^ 2) * (-hz1)
    have hfac : (1 + z₀ ^ 2) * (1 - 2 * u₀ * z₀) = 1 - z₀ ^ 2 := by linear_combination 2 * z₀ * hz0
    calc (u₀ - u₁) * (((1 + z₀ ^ 2) * (1 + z₁ ^ 2)) * ((1 - z₀ * z₁) * (1 - z₀ ^ 2) * G02))
        = (1 + z₀ ^ 2) * (1 + z₁ ^ 2) * (1 - z₀ * z₁) *
            ((1 + z₀ ^ 2) * ((u₀ - u₁) * (1 - 2 * u₀ * z₀) * G02)) := by rw [← hfac]; ring
      _ = (1 + z₀ ^ 2) * (1 + z₁ ^ 2) * (1 - z₀ * z₁) *
            ((1 + z₀ ^ 2) * (u₀ * u₁ * (z₀ - z₁))) := by rw [h1]
      _ = (1 + z₀ ^ 2) * (u₀ * (1 + z₀ ^ 2)) * (u₁ * (1 + z₁ ^ 2)) *
            ((z₀ - z₁) * (1 - z₀ * z₁)) := by ring
      _ = (1 + z₀ ^ 2) * z₀ * z₁ * ((1 + z₀ ^ 2) * (1 + z₁ ^ 2) * (u₀ - u₁)) := by
          rw [← hz0, ← hz1, ← hdiff]
      _ = (u₀ - u₁) * (((1 + z₀ ^ 2) * (1 + z₁ ^ 2)) * (z₀ * (1 + z₀ ^ 2) * z₁)) := by ring
  have h3 := mul_X_sub_X_cancel (by decide : (0 : Fin 2) ≠ 1) h2
  have hu : IsUnit ((1 + z₀ ^ 2) * (1 + z₁ ^ 2)) :=
    isUnit_of_constantCoeff_ne_zero (by
      simp [z₀, z₁, catalanZSeries_eq_toMvPowerSeries, constantCoeff_toMvPowerSeries])
  exact hu.mul_left_cancel h3

end PaperLib.CellGraph
