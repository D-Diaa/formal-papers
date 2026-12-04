module

public import PaperLib.Combinatorics.SymmetricFunction.QuasisymmetricFunction.Basic
public import PaperLib.Combinatorics.SymmetricFunction.Omega
public import Mathlib.Data.Int.ModEq

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import TauCeti.GroupTheory.Perm.Partition

/-!
# Power-Sum Symmetric Power Series, Stable Isomorphism, and Involution Parity

This module develops the power-sum symmetric formal power series `p_n` and `p_μ` and the
elementary symmetric power series `e_n` inside `MvPowerSeries ℕ+ R`, Pólya's fiber-constant and
cycle-invariant monomial summation identities together with principal specialization `ζ`, the
canonical `R`-algebra isomorphism `Θ_R : TauCeti.SymmetricFunction R ≃ₐ[R] boundedSymmSubalgebra R`,
the transported involution `ω` and Hopf antipode `S`, properness of the `p`-integral subalgebra
`ℤ[p₁, p₂, …] ⊊ boundedSymmSubalgebra ℤ` via `e₂ ∉ ℤ[p₁, p₂, …]`, and the mod-`2` parity
invariance `ζ(ω(F)) ≡ ζ(F) [ZMOD 2]` on `ℤ[p₁, p₂, …]`.

## Main declarations

- **Power-sum and elementary symmetric series**: `PaperLib.MvPowerSeries.powerSumSeries`,
  `PaperLib.MvPowerSeries.powerSumPartSeries`, `PaperLib.MvPowerSeries.elemSymmSeries`,
  `PaperLib.MvPowerSeries.elemSymmSeries_two`, `PaperLib.MvPowerSeries.coeff_elemSymmSeries`.
- **Principal specialization and Pólya sums**:
  `PaperLib.MvPowerSeries.zetaBounded_powerSumSeries`,
  `PaperLib.MvPowerSeries.zetaAlgHom_powerSumSeries`,
  `PaperLib.MvPowerSeries.zetaBounded_powerSumPartSeries`,
  `PaperLib.MvPowerSeries.zetaAlgHom_powerSumPartSeries`,
  `PaperLib.MvPowerSeries.lsum_prod_X_of_fiber_const`,
  `PaperLib.MvPowerSeries.lsum_prod_X_perm_invariant`.
- **Graded-limit isomorphism, `ω`, `S`, and `p`-integrality**:
  `PaperLib.MvPowerSeries.symmPowerSeriesEquiv`,
  `PaperLib.MvPowerSeries.symmPowerSeriesEquiv_of_stablePsum`,
  `PaperLib.MvPowerSeries.symmPowerSeriesEquiv_of_stablePsumPart`,
  `PaperLib.MvPowerSeries.symmPowerSeriesEquiv_of_stableEsymm`,
  `PaperLib.MvPowerSeries.omegaSeries`, `PaperLib.MvPowerSeries.antipodeSeries`,
  `PaperLib.MvPowerSeries.pPositiveSubsemiring`, `PaperLib.MvPowerSeries.pIntegralSubalgebra`,
  `PaperLib.MvPowerSeries.not_elemSymmTwo_mem_pIntegralSubalgebra`,
  `PaperLib.MvPowerSeries.zeta_omegaSeries_mod_two`.
-/

public section

namespace PaperLib.MvPowerSeries

open _root_.MvPowerSeries
open Finset Finsupp

private theorem weight_one_eq_degree {σ : Type*} (m : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) m = m.degree := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]

private theorem isHomogeneous_of_degree {σ R : Type*} [Semiring R] {f : MvPowerSeries σ R}
    {n : ℕ} (h : ∀ m : σ →₀ ℕ, coeff m f ≠ 0 → m.degree = n) : IsHomogeneous f n :=
  fun {m} hm ↦ (weight_one_eq_degree m).trans (h m hm)

section PowerSumAndElemSeries

/-- The `n`-th power-sum symmetric formal power series `p_n = ∑_{i ∈ ℕ+} X_i^n` for `n ≠ 0`,
and `0` for `n = 0`. -/
@[expose]
noncomputable def powerSumSeries (R : Type*) [CommSemiring R] (n : ℕ) : MvPowerSeries ℕ+ R :=
  if n = 0 then 0 else lsum fun i : ℕ+ ↦ (X i : MvPowerSeries ℕ+ R) ^ n

/-- Unfolding lemma for `PaperLib.MvPowerSeries.powerSumSeries`. -/
theorem powerSumSeries_def (R : Type*) [CommSemiring R] (n : ℕ) :
    powerSumSeries R n =
      if n = 0 then 0 else lsum fun i : ℕ+ ↦ (X i : MvPowerSeries ℕ+ R) ^ n := rfl

/-- At degree `0`, `powerSumSeries R 0 = 0`. -/
@[simp]
theorem powerSumSeries_zero (R : Type*) [CommSemiring R] : powerSumSeries R 0 = 0 := by
  rw [powerSumSeries_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- For `n ≠ 0`, `powerSumSeries R n` is the locally finite sum `∑_{i ∈ ℕ+} X_i^n`. -/
theorem powerSumSeries_of_ne_zero (R : Type*) [CommSemiring R] {n : ℕ} (hn : n ≠ 0) :
    powerSumSeries R n = lsum fun i : ℕ+ ↦ (X i : MvPowerSeries ℕ+ R) ^ n := by
  rw [powerSumSeries_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- For `n ≠ 0`, the monomial family `(X i ^ n)_{i ∈ ℕ+}` is locally finite. -/
theorem summableFamily_powerSumSeries (R : Type*) [CommSemiring R] {n : ℕ} (hn : n ≠ 0) :
    SummableFamily (fun i : ℕ+ ↦ (X i : MvPowerSeries ℕ+ R) ^ n) := by
  intro m
  have hinj : Function.Injective (fun i : ℕ+ ↦ Finsupp.single i n) :=
    fun _ _ h ↦ (Finsupp.single_left_inj hn).mp h
  refine ((Set.finite_singleton m).preimage hinj.injOn).subset fun i hi ↦ ?_
  classical
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff] at hi ⊢
  change coeff m ((X i : MvPowerSeries ℕ+ R) ^ n) ≠ 0 at hi
  rw [X_pow_eq, coeff_monomial] at hi
  by_contra hne
  exact hi (ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)

/-- Coefficient formula for `powerSumSeries R n` when `n ≠ 0`. -/
@[simp]
theorem coeff_powerSumSeries_of_ne_zero (R : Type*) [CommSemiring R] {n : ℕ} (hn : n ≠ 0)
    (m : ℕ+ →₀ ℕ) :
    coeff m (powerSumSeries R n) = if ∃ i ∈ m.support, m = Finsupp.single i n then 1 else 0 := by
  classical
  rw [powerSumSeries_of_ne_zero R hn, coeff_lsum]
  by_cases h : ∃ i ∈ m.support, m = Finsupp.single i n
  · obtain ⟨i, _, hi⟩ := h
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨i, hi ▸ (by simp [hn]), hi⟩ hnot,
      finsum_eq_single _ i]
    · rw [hi, X_pow_eq, coeff_monomial_same]
    · intro j hj
      rw [X_pow_eq, coeff_monomial, ite_eq_right_iff]
      intro hmj
      exact absurd ((Finsupp.single_left_inj hn).mp (hi.symm.trans hmj)) (Ne.symm hj)
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
    rw [X_pow_eq, coeff_monomial, ite_eq_right_iff]
    exact fun hmi ↦ False.elim (h ⟨i, by rw [hmi]; simp [hn], hmi⟩)

/-- The coefficient of `X_i^n` in `powerSumSeries R n` (`n ≠ 0`) is `1`. -/
theorem coeff_powerSumSeries_single (R : Type*) [CommSemiring R] {n : ℕ} (hn : n ≠ 0)
    (i : ℕ+) : coeff (Finsupp.single i n) (powerSumSeries R n) = 1 := by simp [hn]

/-- `powerSumSeries R n` is homogeneous of degree `n`. -/
theorem isHomogeneous_powerSumSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    IsHomogeneous (powerSumSeries R n) n := by
  refine isHomogeneous_of_degree fun m hm ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp at hm
  · rw [coeff_powerSumSeries_of_ne_zero R hn] at hm
    split_ifs at hm with h
    · obtain ⟨i, _, rfl⟩ := h; exact Finsupp.degree_single i n
    · exact False.elim (hm rfl)

/-- `powerSumSeries R n` is bounded-degree symmetric. -/
theorem isSymmetric_powerSumSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    IsBoundedSymm (powerSumSeries R n) := by
  rw [isSymmetric_def]
  refine ⟨IsHomogeneous.hasBoundedDegree (isHomogeneous_powerSumSeries R n), fun σ m ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [coeff_powerSumSeries_of_ne_zero R hn, coeff_powerSumSeries_of_ne_zero R hn]
    have heqv : (∃ i ∈ (m.embDomain σ.toEmbedding).support,
        m.embDomain σ.toEmbedding = Finsupp.single i n) ↔
        (∃ j ∈ m.support, m = Finsupp.single j n) := by
      constructor
      · rintro ⟨i, _, hi⟩
        have hmi : m.embDomain σ.toEmbedding =
            (Finsupp.single (σ.symm i) n).embDomain σ.toEmbedding := by
          rw [hi, Finsupp.embDomain_single]; simp
        have hm_eq := Finsupp.embDomain_injective σ.toEmbedding hmi
        exact ⟨σ.symm i, by rw [hm_eq]; simp [hn], hm_eq⟩
      · rintro ⟨j, _, hj⟩
        exact ⟨σ j, by rw [hj, Finsupp.embDomain_single]; simp [hn],
          by rw [hj, Finsupp.embDomain_single]; rfl⟩
    simp only [heqv]

/-- `powerSumSeries R n` belongs to `boundedSymmSubalgebra R`. -/
theorem powerSumSeries_mem_symmetricSubalgebra (R : Type*) [CommSemiring R] (n : ℕ) :
    powerSumSeries R n ∈ boundedSymmSubalgebra R :=
  isSymmetric_powerSumSeries R n

/-- Ring homomorphisms preserve `powerSumSeries`. -/
theorem map_powerSumSeries {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (n : ℕ) : _root_.MvPowerSeries.map φ (powerSumSeries R n) = powerSumSeries S n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [powerSumSeries_of_ne_zero R hn, powerSumSeries_of_ne_zero S hn,
      map_lsum φ (summableFamily_powerSumSeries R hn)]
    congr 1; funext i; rw [map_pow, map_X]

/-- Power-sum symmetric formal power series `p_μ = ∏_{k ∈ μ} p_k` indexed by a partition `μ`. -/
@[expose]
noncomputable def powerSumPartSeries (R : Type*) [CommSemiring R] {n : ℕ} (μ : n.Partition) :
    MvPowerSeries ℕ+ R :=
  (μ.parts.map (powerSumSeries R)).prod

/-- Unfolding lemma for `PaperLib.MvPowerSeries.powerSumPartSeries`. -/
theorem powerSumPartSeries_def (R : Type*) [CommSemiring R] {n : ℕ} (μ : n.Partition) :
    powerSumPartSeries R μ = (μ.parts.map (powerSumSeries R)).prod := rfl

/-- For the unique partition `μ` of `0`, `powerSumPartSeries R μ = 1`. -/
@[simp]
theorem powerSumPartSeries_zero (R : Type*) [CommSemiring R] (μ : (0 : ℕ).Partition) :
    powerSumPartSeries R μ = 1 := by
  have h0 : μ.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun k hk ↦
    (μ.parts_pos hk).not_ge (μ.parts_sum ▸ Multiset.le_sum_of_mem hk)
  rw [powerSumPartSeries_def, h0, Multiset.map_zero, Multiset.prod_zero]

/-- For `n ≠ 0`, `powerSumPartSeries R (Nat.Partition.indiscrete n) = powerSumSeries R n`. -/
@[simp]
theorem powerSumPartSeries_indiscrete (R : Type*) [CommSemiring R] {n : ℕ} (hn : n ≠ 0) :
    powerSumPartSeries R (Nat.Partition.indiscrete n) = powerSumSeries R n := by
  rw [powerSumPartSeries_def, Nat.Partition.indiscrete_parts hn, Multiset.map_singleton,
    Multiset.prod_singleton]

private theorem isHomogeneous_multiset_prod {σ R : Type*} [CommSemiring R]
    (f : ℕ → MvPowerSeries σ R) (hf : ∀ k, IsHomogeneous (f k) k) (s : Multiset ℕ) :
    IsHomogeneous (s.map f).prod s.sum := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero]
    refine isHomogeneous_of_degree fun m hm ↦ ?_
    classical
    rw [coeff_one] at hm; split_ifs at hm with hm0
    · simp [hm0]
    · exact False.elim (hm rfl)
  | cons k s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact IsHomogeneous.mul (hf k) ih

/-- `powerSumPartSeries R μ` is homogeneous of degree `n`. -/
theorem isHomogeneous_powerSumPartSeries (R : Type*) [CommSemiring R] {n : ℕ}
    (μ : n.Partition) : IsHomogeneous (powerSumPartSeries R μ) n := by
  rw [powerSumPartSeries_def]
  exact (congrArg (IsHomogeneous (μ.parts.map (powerSumSeries R)).prod) μ.parts_sum).mp
    (isHomogeneous_multiset_prod (powerSumSeries R) (isHomogeneous_powerSumSeries R) μ.parts)

/-- `powerSumPartSeries R μ` belongs to `boundedSymmSubalgebra R`. -/
theorem powerSumPartSeries_mem_symmetricSubalgebra (R : Type*) [CommSemiring R] {n : ℕ}
    (μ : n.Partition) : powerSumPartSeries R μ ∈ boundedSymmSubalgebra R := by
  rw [powerSumPartSeries_def]
  refine (boundedSymmSubalgebra R).multiset_prod_mem fun p hp ↦ ?_
  obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hp
  exact powerSumSeries_mem_symmetricSubalgebra R k

/-- `powerSumPartSeries R μ` is bounded-degree symmetric. -/
theorem isSymmetric_powerSumPartSeries (R : Type*) [CommSemiring R] {n : ℕ} (μ : n.Partition) :
    IsBoundedSymm (powerSumPartSeries R μ) :=
  (mem_symmetricSubalgebra_iff _).mp (powerSumPartSeries_mem_symmetricSubalgebra R μ)

/-- Ring homomorphisms preserve `powerSumPartSeries`. -/
theorem map_powerSumPartSeries {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {n : ℕ} (μ : n.Partition) :
    _root_.MvPowerSeries.map φ (powerSumPartSeries R μ) = powerSumPartSeries S μ := by
  rw [powerSumPartSeries_def, powerSumPartSeries_def, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ map_powerSumSeries φ k)

/-- The `n`-th elementary symmetric formal power series
`e_n = ∑_{i_1 < ⋯ < i_n} X_{i_1} ⋯ X_{i_n}` in `MvPowerSeries ℕ+ R`. -/
@[expose]
noncomputable def elemSymmSeries (R : Type*) [CommSemiring R] (n : ℕ) : MvPowerSeries ℕ+ R :=
  lsum fun i : Fin n ↪o ℕ+ ↦ ∏ r : Fin n, (X (i r) : MvPowerSeries ℕ+ R)

/-- Unfolding lemma for `PaperLib.MvPowerSeries.elemSymmSeries`. -/
theorem elemSymmSeries_def (R : Type*) [CommSemiring R] (n : ℕ) :
    elemSymmSeries R n =
      lsum fun i : Fin n ↪o ℕ+ ↦ ∏ r : Fin n, (X (i r) : MvPowerSeries ℕ+ R) := rfl

/-- The monomial family defining `elemSymmSeries R n` is locally finite. -/
theorem summableFamily_elemSymmSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    SummableFamily (fun i : Fin n ↪o ℕ+ ↦ ∏ r : Fin n, (X (i r) : MvPowerSeries ℕ+ R)) := by
  simpa using summableFamily_smul_prod_X (R := R) (V := Fin n)
    (fun i : Fin n ↪o ℕ+ ↦ (i : Fin n → ℕ+)) RelEmbedding.coe_fn_injective (fun _ ↦ (1 : R))

/-- At degree `0`, `elemSymmSeries R 0 = 1`. -/
@[simp]
theorem elemSymmSeries_zero (R : Type*) [CommSemiring R] : elemSymmSeries R 0 = 1 := by
  have : Unique (Fin 0 ↪o ℕ+) :=
    ⟨⟨RelEmbedding.ofIsEmpty _ _⟩, fun i ↦ RelEmbedding.ext fun r ↦ Fin.elim0 r⟩
  rw [elemSymmSeries_def, lsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  simp

private theorem pnatSeqWeight_orderEmb {n : ℕ} (i : Fin n ↪o ℕ+) (j : ℕ+) :
    pnatSeqWeight i j = if j ∈ Set.range i then 1 else 0 := by
  classical
  rw [pnatSeqWeight_apply]
  split_ifs with hj
  · obtain ⟨r₀, hr₀⟩ := hj
    rw [Finset.card_eq_one]
    refine ⟨r₀, Finset.ext fun r ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ i.injective (h.trans hr₀.symm), fun h ↦ h ▸ hr₀⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun r _ hr ↦ hj ⟨r, hr⟩

/-- Coefficient formula for `elemSymmSeries R n`: `[X^m](e_n)` is `1` if `m` is squarefree of
total degree `n`, and `0` otherwise. -/
@[simp]
theorem coeff_elemSymmSeries (R : Type*) [CommSemiring R] (n : ℕ) (m : ℕ+ →₀ ℕ) :
    coeff m (elemSymmSeries R n) =
      if (∀ j ∈ m.support, m j ≤ 1) ∧ m.degree = n then 1 else 0 := by
  classical
  rw [elemSymmSeries_def, coeff_lsum]
  by_cases hm : (∀ j ∈ m.support, m j ≤ 1) ∧ m.degree = n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have hcard : m.support.card = n := by
      rw [← hm.2, Finsupp.degree_apply, Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun j hj ↦
        (le_antisymm (hm.1 j hj) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))).symm
    let i₀ : Fin n ↪o ℕ+ := m.support.orderEmbOfFin hcard
    have hi₀_wt : pnatSeqWeight i₀ = m := by
      ext j
      rw [pnatSeqWeight_orderEmb]
      split_ifs with hj
      · obtain ⟨r, hr⟩ := hj
        have hmem : j ∈ m.support := hr ▸ Finset.orderEmbOfFin_mem m.support hcard r
        exact (le_antisymm (hm.1 j hmem)
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))).symm
      · by_contra hne
        obtain ⟨r, hr⟩ := (m.support.orderIsoOfFin hcard).surjective
          ⟨j, Finsupp.mem_support_iff.mpr (Ne.symm hne)⟩
        exact hj ⟨r, congrArg Subtype.val hr⟩
    rw [finsum_eq_single _ i₀]
    · rw [prod_X_eq_monomial_pnatSeqWeight, hi₀_wt, coeff_monomial_same]
    · intro i hi
      rw [prod_X_eq_monomial_pnatSeqWeight, coeff_monomial, ite_eq_right_iff]
      intro hmi
      refine False.elim (hi (Finset.orderEmbOfFin_unique' hcard fun r ↦ ?_))
      rw [Finsupp.mem_support_iff, hmi, pnatSeqWeight_orderEmb,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨r, rfl⟩ h]
      exact one_ne_zero
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
    rw [prod_X_eq_monomial_pnatSeqWeight, coeff_monomial, ite_eq_right_iff]
    intro hmi
    refine False.elim (hm ⟨fun j _ ↦ ?_, ?_⟩)
    · rw [hmi, pnatSeqWeight_orderEmb]; split_ifs <;> omega
    · rw [hmi, degree_pnatSeqWeight, Fintype.card_fin]

/-- Explicit double-sum expansion `e_2 = ∑_{1 ≤ i < j} X_i X_j`. -/
theorem elemSymmSeries_two (R : Type*) [CommSemiring R] :
    elemSymmSeries R 2 =
      lsum fun p : { p : ℕ+ × ℕ+ // p.1 < p.2 } ↦
        (X p.1.1 : MvPowerSeries ℕ+ R) * X p.1.2 := by
  let e : { p : ℕ+ × ℕ+ // p.1 < p.2 } ≃ (Fin 2 ↪o ℕ+) :=
    { toFun p := OrderEmbedding.ofStrictMono ![p.1.1, p.1.2] fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [p.2]
      invFun i := ⟨(i 0, i 1), i.strictMono (by decide : (0 : Fin 2) < 1)⟩
      left_inv p := by ext <;> rfl
      right_inv i := RelEmbedding.ext fun r ↦ by fin_cases r <;> rfl }
  rw [elemSymmSeries_def, ← lsum_equiv e]
  congr 1; funext p
  rw [Fin.prod_univ_two]; rfl

/-- `[X_1 X_2](e_2) = 1`. -/
theorem coeff_elemSymmSeries_single_one_two (R : Type*) [CommSemiring R] :
    coeff (Finsupp.single 1 1 + Finsupp.single 2 1) (elemSymmSeries R 2) = 1 := by
  rw [coeff_elemSymmSeries, ite_eq_left_iff.mpr]
  intro hnot; refine False.elim (hnot ⟨fun j _ ↦ ?_, ?_⟩)
  · simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · exact False.elim ((by decide : (1 : ℕ+) ≠ 2) (h1.trans h2.symm))
    all_goals simp
  · rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- `elemSymmSeries R n` is homogeneous of degree `n`. -/
theorem isHomogeneous_elemSymmSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    IsHomogeneous (elemSymmSeries R n) n := by
  refine isHomogeneous_of_degree fun m hm ↦ ?_
  rw [coeff_elemSymmSeries] at hm
  split_ifs at hm with h
  · exact h.2
  · exact False.elim (hm rfl)

/-- `elemSymmSeries R n` is bounded-degree symmetric. -/
theorem isSymmetric_elemSymmSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    IsBoundedSymm (elemSymmSeries R n) := by
  rw [isSymmetric_def]
  refine ⟨IsHomogeneous.hasBoundedDegree (isHomogeneous_elemSymmSeries R n), fun σ m ↦ ?_⟩
  rw [coeff_elemSymmSeries, coeff_elemSymmSeries]
  have hdeg : (m.embDomain σ.toEmbedding).degree = m.degree := by
    rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.support_embDomain, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ Finsupp.embDomain_apply_self σ.toEmbedding m j
  have hle : (∀ j ∈ (m.embDomain σ.toEmbedding).support, m.embDomain σ.toEmbedding j ≤ 1) ↔
      (∀ j ∈ m.support, m j ≤ 1) := by
    simp only [Finsupp.support_embDomain, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h j hj
      have h1 := h (σ j) ⟨j, hj, rfl⟩
      rwa [show σ j = σ.toEmbedding j from rfl, Finsupp.embDomain_apply_self] at h1
    · rintro h _ ⟨j, hj, rfl⟩
      rw [show σ j = σ.toEmbedding j from rfl, Finsupp.embDomain_apply_self]
      exact h j hj
  rw [hdeg]; simp only [hle]

/-- `elemSymmSeries R n` belongs to `boundedSymmSubalgebra R`. -/
theorem elemSymmSeries_mem_symmetricSubalgebra (R : Type*) [CommSemiring R] (n : ℕ) :
    elemSymmSeries R n ∈ boundedSymmSubalgebra R :=
  isSymmetric_elemSymmSeries R n

/-- Ring homomorphisms preserve `elemSymmSeries`. -/
theorem map_elemSymmSeries {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (n : ℕ) : _root_.MvPowerSeries.map φ (elemSymmSeries R n) = elemSymmSeries S n := by
  rw [elemSymmSeries_def, map_lsum φ (summableFamily_elemSymmSeries R n), elemSymmSeries_def]
  congr 1; funext i
  rw [map_prod]
  exact Finset.prod_congr rfl fun r _ ↦ map_X φ (i r)

end PowerSumAndElemSeries

section PolyaAndZeta

/-- Principal evaluation of `powerSumSeries R n` (`n ≠ 0`) is `1`. -/
theorem zetaBounded_powerSumSeries (R : Type*) [CommSemiring R] {n : ℕ} (hn : n ≠ 0) :
    zetaBounded (powerSumSeries R n) = 1 := by
  change (∑ᶠ k : ℕ, coeff (Finsupp.single 1 k) (powerSumSeries R n)) = 1
  rw [finsum_eq_single _ n]
  · exact coeff_powerSumSeries_single R hn 1
  · intro k hk
    rw [coeff_powerSumSeries_of_ne_zero R hn, ite_eq_right_iff]
    rintro ⟨i, hi_supp, hi_eq⟩
    have hi1 : i = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hi_supp)
    subst hi1
    exact False.elim (hk (by simpa using DFunLike.congr_fun hi_eq 1))

/-- Principal specialization `ζ(p_n) = 1` for `n ≠ 0`. -/
@[simp]
theorem zetaAlgHom_powerSumSeries (R : Type*) [CommSemiring R] {n : ℕ} (hn : n ≠ 0) :
    zetaAlgHom R
        ⟨powerSumSeries R n, (powerSumSeries_mem_symmetricSubalgebra R n).isQuasisymmetric⟩ =
      1 :=
  zetaBounded_powerSumSeries R hn

/-- Principal specialization `ζ(p_μ) = 1` for every partition `μ`. -/
@[simp]
theorem zetaAlgHom_powerSumPartSeries (R : Type*) [CommSemiring R] {n : ℕ} (μ : n.Partition) :
    zetaAlgHom R
        ⟨powerSumPartSeries R μ,
          (powerSumPartSeries_mem_symmetricSubalgebra R μ).isQuasisymmetric⟩ =
      1 := by
  let ps : ℕ → quasisymmetricSubalgebra R := fun k ↦
    ⟨powerSumSeries R k, (isSymmetric_powerSumSeries R k).isQuasisymmetric⟩
  have hprod : (⟨powerSumPartSeries R μ,
      (powerSumPartSeries_mem_symmetricSubalgebra R μ).isQuasisymmetric⟩ :
      quasisymmetricSubalgebra R) = (μ.parts.map ps).prod := by
    refine Subtype.ext ?_
    conv_rhs => rw [← Subalgebra.val_apply, map_multiset_prod, Multiset.map_map]
    exact powerSumPartSeries_def R μ
  rw [hprod, map_multiset_prod, Multiset.map_map]
  refine Multiset.prod_eq_one fun x hx ↦ ?_
  obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
  exact zetaAlgHom_powerSumSeries R (μ.parts_pos hk).ne'

/-- Principal evaluation `zetaBounded (powerSumPartSeries R μ) = 1` for every partition `μ`. -/
theorem zetaBounded_powerSumPartSeries (R : Type*) [CommSemiring R] {n : ℕ} (μ : n.Partition) :
    zetaBounded (powerSumPartSeries R μ) = 1 :=
  zetaAlgHom_powerSumPartSeries R μ

/-- Pólya's fiber-constant monomial sum identity: summing `∏ v, X (f v)` over all maps
`f : V → ℕ+` constant on the fibers of a surjection `π : V → K` equals `∏ k : K, p_{|π⁻¹(k)|}`. -/
theorem lsum_prod_X_of_fiber_const (R : Type*) [CommSemiring R] {V K : Type*}
    [Fintype V] [Fintype K] [DecidableEq K] (π : V → K) (hπ : Function.Surjective π) :
    lsum (fun f : { f : V → ℕ+ // ∀ u v, π u = π v → f u = f v } ↦
      ∏ v : V, (X (f.1 v) : MvPowerSeries ℕ+ R)) =
      ∏ k : K, powerSumSeries R (Fintype.card { v : V // π v = k }) := by
  classical
  have hcard_ne : ∀ k : K, Fintype.card { v : V // π v = k } ≠ 0 := fun k ↦
    let ⟨v, hv⟩ := hπ k
    @Fintype.card_ne_zero _ _ ⟨⟨v, hv⟩⟩
  have hpow : (∏ k : K, powerSumSeries R (Fintype.card { v : V // π v = k })) =
      ∏ k ∈ (Finset.univ : Finset K),
        lsum (fun a : ℕ+ ↦ (X a : MvPowerSeries ℕ+ R) ^ Fintype.card { v : V // π v = k }) :=
    Finset.prod_congr rfl fun k _ ↦ powerSumSeries_of_ne_zero R (hcard_ne k)
  rw [hpow, (prod_lsum (Finset.univ : Finset K) (fun _ ↦ ℕ+)
    (fun k a ↦ (X a : MvPowerSeries ℕ+ R) ^ Fintype.card { v : V // π v = k })
    fun k _ ↦ summableFamily_powerSumSeries R (hcard_ne k)).2]
  let e : { f : V → ℕ+ // ∀ u v, π u = π v → f u = f v } ≃
      (∀ _ : (Finset.univ : Finset K), ℕ+) :=
    { toFun f k := f.1 (hπ k.1).choose
      invFun g := ⟨fun v ↦ g ⟨π v, Finset.mem_univ _⟩, fun u v h ↦ by simp [h]⟩
      left_inv f := Subtype.ext (funext fun v ↦ f.2 _ _ (hπ (π v)).choose_spec)
      right_inv g := funext fun k ↦ congrArg g (Subtype.ext (hπ k.1).choose_spec) }
  rw [← lsum_equiv e]
  congr 1; funext f
  have hfactor : (∏ v : V, (X (f.1 v) : MvPowerSeries ℕ+ R)) =
      ∏ k : K, (X (e f ⟨k, Finset.mem_univ k⟩) : MvPowerSeries ℕ+ R) ^
        Fintype.card { v : V // π v = k } := by
    rw [← Fintype.prod_equiv (Equiv.sigmaFiberEquiv π)
      (fun p ↦ (X (f.1 p.2.1) : MvPowerSeries ℕ+ R)) _ (fun _ ↦ rfl), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hconst : ∀ v : { v : V // π v = k },
        (X (f.1 v.1) : MvPowerSeries ℕ+ R) = X (e f ⟨k, Finset.mem_univ k⟩) := fun v ↦
      congrArg X (f.2 v.1 (hπ k).choose (v.2.trans (hπ k).choose_spec.symm))
    rw [Finset.prod_congr rfl fun v _ ↦ hconst v, Finset.prod_const, Finset.card_univ]
  rw [hfactor]
  exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ ↦ rfl).symm

/-- Cycle-invariant Pólya monomial sum identity: summing `∏ v, X (f v)` over `σ`-invariant
maps `f : V → ℕ+` (`f ∘ σ = f`) equals `powerSumPartSeries R σ.partition`. -/
theorem lsum_prod_X_perm_invariant (R : Type*) [CommSemiring R] {V : Type*}
    [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    lsum (fun f : { f : V → ℕ+ // f ∘ σ = f } ↦ ∏ v : V, (X (f.1 v) : MvPowerSeries ℕ+ R)) =
      powerSumPartSeries R σ.partition := by
  have hdef : σ.fullCycleType = σ.partition.parts := Equiv.Perm.fullCycleType_def σ
  classical
  let π : V → Quotient (Equiv.Perm.SameCycle.setoid σ) := Quotient.mk _
  let e : { f : V → ℕ+ // f ∘ σ = f } ≃ { f : V → ℕ+ // ∀ u v, π u = π v → f u = f v } :=
    Equiv.subtypeEquivRight fun f ↦
      ⟨fun hf u v huv ↦ Equiv.Perm.SameCycle.apply_eq_of_apply_eq (Quotient.exact huv)
          (congrFun hf),
        fun hf ↦ funext fun v ↦
          hf (σ v) v (Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr
            (Equiv.Perm.SameCycle.refl σ v)))⟩
  rw [← lsum_equiv e.symm]
  have hcon : (fun f : { f : V → ℕ+ // ∀ u v, π u = π v → f u = f v } ↦
      ∏ v : V, (X ((e.symm f).1 v) : MvPowerSeries ℕ+ R)) =
      fun f ↦ ∏ v : V, (X (f.1 v) : MvPowerSeries ℕ+ R) := funext fun _ ↦ rfl
  rw [hcon, lsum_prod_X_of_fiber_const R π Quotient.mk_surjective]
  have hparts : σ.partition.parts =
      (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid σ))).val.map
        fun k ↦ Fintype.card { v : V // π v = k } := by
    rw [← hdef, Equiv.Perm.fullCycleType_eq_map_card_filter σ π
      fun x y ↦ (@Quotient.eq _ (Equiv.Perm.SameCycle.setoid σ) x y).symm]
    refine Multiset.map_congr (congrArg Finset.val (Finset.ext fun q ↦ ?_)) fun k _ ↦ ?_
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact Quotient.exists_rep q
    · rw [Fintype.card_subtype]; exact congrArg Finset.card (Finset.ext fun _ ↦ by simp)
  rw [powerSumPartSeries_def, hparts, Multiset.map_map, ← Finset.prod_eq_multiset_prod]; rfl

end PolyaAndZeta

section StableIsomorphism

private def pnatSuccEmb (d : ℕ) : Fin d ↪ ℕ+ :=
  ⟨fun r ↦ r.1.succPNat,
    fun _ _ h ↦ Fin.ext (Nat.succ_inj.mp (by simpa using congrArg PNat.val h))⟩

private theorem pnatSuccEmb_apply (d : ℕ) (r : Fin d) : (pnatSuccEmb d r : ℕ) = r.1 + 1 := rfl

private theorem mem_range_pnatSuccEmb (d : ℕ) (s : ℕ+) :
    s ∈ Set.range (pnatSuccEmb d) ↔ (s : ℕ) ≤ d := by
  constructor
  · rintro ⟨r, rfl⟩; rw [pnatSuccEmb_apply]; exact r.2
  · intro hs
    have hpos : 0 < (s : ℕ) := s.pos
    refine ⟨⟨(s : ℕ) - 1, by omega⟩, PNat.eq ?_⟩
    change ((s : ℕ) - 1) + 1 = (s : ℕ); omega

private noncomputable def truncPNat (d : ℕ) (m : ℕ+ →₀ ℕ) : Fin d →₀ ℕ :=
  m.comapDomain (pnatSuccEmb d) (pnatSuccEmb d).injective.injOn

private theorem truncPNat_apply (d : ℕ) (m : ℕ+ →₀ ℕ) (r : Fin d) :
    truncPNat d m r = m (pnatSuccEmb d r) := rfl

private theorem truncPNat_embDomain (d : ℕ) (e : Fin d →₀ ℕ) :
    truncPNat d (e.embDomain (pnatSuccEmb d)) = e :=
  Finsupp.comapDomain_embDomain (pnatSuccEmb d) e

private theorem embDomain_pnatSuccEmb_truncPNat {d : ℕ} {m : ℕ+ →₀ ℕ}
    (hm : ∀ s ∈ m.support, (s : ℕ) ≤ d) :
    (truncPNat d m).embDomain (pnatSuccEmb d) = m :=
  Finsupp.embDomain_comapDomain fun s hs ↦ (mem_range_pnatSuccEmb d s).mpr (hm s hs)

private theorem degree_embDomain_pnatSuccEmb (d : ℕ) (e : Fin d →₀ ℕ) :
    (e.embDomain (pnatSuccEmb d)).degree = e.degree := by
  rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.support_embDomain, Finset.sum_map]
  exact Finset.sum_congr rfl fun r _ ↦ Finsupp.embDomain_apply_self (pnatSuccEmb d) e r

private theorem degree_truncPNat {d : ℕ} {m : ℕ+ →₀ ℕ} (hm : ∀ s ∈ m.support, (s : ℕ) ≤ d) :
    (truncPNat d m).degree = m.degree := by
  conv_rhs => rw [← embDomain_pnatSuccEmb_truncPNat hm]
  exact (degree_embDomain_pnatSuccEmb d (truncPNat d m)).symm

private theorem truncPNat_succ {d : ℕ} {m : ℕ+ →₀ ℕ} (hm : ∀ s ∈ m.support, (s : ℕ) ≤ d) :
    truncPNat (d + 1) m = (truncPNat d m).mapDomain Fin.castSucc := by
  ext i
  rw [truncPNat_apply]
  induction i using Fin.lastCases with
  | last =>
    rw [Finsupp.mapDomain_of_notMem_range]
    · by_contra hne
      have hle := hm (pnatSuccEmb (d + 1) (Fin.last d)) (Finsupp.mem_support_iff.mpr hne)
      rw [pnatSuccEmb_apply, Fin.val_last] at hle; omega
    · rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj
  | cast j =>
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective d)]; rfl

private theorem coeff_aeval_snoc_zero {R : Type*} [CommSemiring R] (d : ℕ)
    (p : MvPolynomial (Fin (d + 1)) R) (u : Fin d →₀ ℕ) :
    (MvPolynomial.aeval
        (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0) p).coeff u =
      p.coeff (u.mapDomain Fin.castSucc) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial v r =>
    have hmap (w : Fin d →₀ ℕ) (i : Fin (d + 1)) :
        Finsupp.mapDomain Fin.castSucc w i = Fin.lastCases 0 (fun j ↦ w j) i :=
      Fin.lastCases
        (by rw [Fin.lastCases_last, Finsupp.mapDomain_of_notMem_range]
            rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj)
        (fun j ↦ by
          rw [Fin.lastCases_castSucc,
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective d)]) i
    by_cases hv : v (Fin.last d) = 0
    · have hv_eq : v = Finsupp.mapDomain Fin.castSucc
          (v.comapDomain Fin.castSucc (Fin.castSucc_injective d).injOn) := by
        ext i; rw [hmap]
        induction i using Fin.lastCases with
        | last => rw [Fin.lastCases_last, hv]
        | cast j => rw [Fin.lastCases_castSucc]; rfl
      rw [hv_eq, ← MvPolynomial.rename_monomial, MvPolynomial.aeval_rename,
        show Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0 ∘ Fin.castSucc =
          MvPolynomial.X from funext fun j ↦ Fin.snoc_castSucc _ _ j,
        MvPolynomial.aeval_X_left_apply,
        MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective d)]
    · rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finset.prod_eq_zero (Finset.mem_univ (Fin.last d))
          (by rw [Fin.snoc_last, zero_pow hv]),
        mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial,
        eq_comm, ite_eq_right_iff]
      intro heq; simpa [hmap, hv] using DFunLike.congr_fun heq (Fin.last d)
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq]

private theorem specialization_coeff_truncPNat_le {R : Type*} [CommSemiring R]
    (x : TauCeti.SymmetricFunction R) {d₀ d : ℕ} (hle : d₀ ≤ d) {m : ℕ+ →₀ ℕ}
    (hm : ∀ s ∈ m.support, (s : ℕ) ≤ d₀) :
    (TauCeti.SymmetricFunction.specialization R d x).coeff (truncPNat d m) =
      (TauCeti.SymmetricFunction.specialization R d₀ x).coeff (truncPNat d₀ m) := by
  induction d, hle using Nat.le_induction with
  | base => rfl
  | succ k hdk ih =>
    rw [truncPNat_succ fun s hs ↦ (hm s hs).trans hdk, ← coeff_aeval_snoc_zero,
      TauCeti.SymmetricFunction.aeval_snoc_zero_specialization, ih]

private noncomputable def symmToSeriesFun {R : Type*} [CommSemiring R]
    (x : TauCeti.SymmetricFunction R) : MvPowerSeries ℕ+ R :=
  fun m ↦ (TauCeti.SymmetricFunction.specialization R (m.support.sup PNat.val) x).coeff
    (m.comapDomain (fun r : Fin (m.support.sup PNat.val) ↦ r.1.succPNat)
      fun _ _ _ _ h ↦ Fin.ext (Nat.succ_inj.mp (by simpa using congrArg PNat.val h)))

private theorem coeff_symmToSeriesFun_of_le {R : Type*} [CommSemiring R]
    (x : TauCeti.SymmetricFunction R) {m : ℕ+ →₀ ℕ} {d : ℕ}
    (hm : ∀ s ∈ m.support, (s : ℕ) ≤ d) :
    coeff m (symmToSeriesFun x) =
      (TauCeti.SymmetricFunction.specialization R d x).coeff (truncPNat d m) :=
  (specialization_coeff_truncPNat_le x (Finset.sup_le hm)
    fun _ hs ↦ Finset.le_sup (f := PNat.val) hs).symm

private theorem isHomogeneous_symmToSeriesFun_of {R : Type*} [CommSemiring R] (n : ℕ)
    (f : TauCeti.stableSymmetricSubmodule R n) :
    IsHomogeneous (symmToSeriesFun (DirectSum.of _ n f)) n := by
  refine isHomogeneous_of_degree fun m hm ↦ ?_
  rw [coeff_symmToSeriesFun_of_le _ fun _ hs ↦ Finset.le_sup (f := PNat.val) hs,
    TauCeti.SymmetricFunction.specialization_of] at hm
  by_contra hdeg; apply hm
  have hhom : ((TauCeti.stableSymmetricProj R n (m.support.sup PNat.val) f :
      MvPolynomial (Fin (m.support.sup PNat.val)) R)).IsHomogeneous n :=
    (TauCeti.mem_symmetricHomogeneousSubmodule.mp (Subtype.prop _)).2
  exact hhom.coeff_eq_zero (by
    rw [degree_truncPNat fun _ hs ↦ Finset.le_sup (f := PNat.val) hs]; exact hdeg)

private theorem specialization_isSymmetric {R : Type*} [CommSemiring R] (d : ℕ)
    (x : TauCeti.SymmetricFunction R) :
    (TauCeti.SymmetricFunction.specialization R d x).IsSymmetric := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f =>
    rw [TauCeti.SymmetricFunction.specialization_of]
    exact (TauCeti.mem_symmetricHomogeneousSubmodule.mp (Subtype.prop _)).1
  | add x y hx hy => rw [map_add]; exact hx.add hy

private theorem isSymmetric_symmToSeriesFun {R : Type*} [CommSemiring R]
    (x : TauCeti.SymmetricFunction R) : IsBoundedSymm (symmToSeriesFun x) := by
  have hbdd : HasBoundedDegree (symmToSeriesFun x) := by
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, fun m _ ↦ by simp [symmToSeriesFun]⟩
    | of n f => exact IsHomogeneous.hasBoundedDegree (isHomogeneous_symmToSeriesFun_of n f)
    | add a b ha hb =>
      have hadd : symmToSeriesFun (a + b) = symmToSeriesFun a + symmToSeriesFun b := by
        ext m
        change (TauCeti.SymmetricFunction.specialization R _ (a + b)).coeff _ =
          (TauCeti.SymmetricFunction.specialization R _ a).coeff _ +
            (TauCeti.SymmetricFunction.specialization R _ b).coeff _
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [hadd]
      exact hasBoundedDegree_add ha hb
  refine ⟨hbdd, fun σ m ↦ ?_⟩
  let d := max (m.support.sup PNat.val) ((m.embDomain σ.toEmbedding).support.sup PNat.val)
  have hm1 : ∀ s ∈ m.support, (s : ℕ) ≤ d :=
    fun s hs ↦ (Finset.le_sup (f := PNat.val) hs).trans (le_max_left _ _)
  have hm2 : ∀ s ∈ (m.embDomain σ.toEmbedding).support, (s : ℕ) ≤ d :=
    fun s hs ↦ (Finset.le_sup (f := PNat.val) hs).trans (le_max_right _ _)
  rw [coeff_symmToSeriesFun_of_le x hm2, coeff_symmToSeriesFun_of_le x hm1]
  let S : Finset (Fin d) := (truncPNat d m).support
  have hmem_emb : ∀ r : S, (σ (pnatSuccEmb d r.1) : ℕ) ≤ d := fun r ↦ by
    have hr : m (pnatSuccEmb d r.1) ≠ 0 := by
      have hr' : r.1 ∈ (truncPNat d m).support := r.2
      simpa [truncPNat_apply] using Finsupp.mem_support_iff.mp hr'
    refine hm2 _ (Finsupp.mem_support_iff.mpr ?_)
    rwa [show σ (pnatSuccEmb d r.1) = σ.toEmbedding (pnatSuccEmb d r.1) from rfl,
      Finsupp.embDomain_apply_self]
  let b : S → Fin d := fun r ↦ ⟨(σ (pnatSuccEmb d r.1) : ℕ) - 1, by
    have hpos := (σ (pnatSuccEmb d r.1)).pos; have hle := hmem_emb r; omega⟩
  have hb_inj : Function.Injective b := fun r₁ r₂ h ↦ by
    apply Subtype.ext; apply (pnatSuccEmb d).injective; apply σ.injective; apply PNat.eq
    have h1 := (σ (pnatSuccEmb d r₁.1)).pos
    have h2 := (σ (pnatSuccEmb d r₂.1)).pos
    have hv := congrArg Fin.val h
    change (σ (pnatSuccEmb d r₁.1) : ℕ) - 1 = (σ (pnatSuccEmb d r₂.1) : ℕ) - 1 at hv; omega
  obtain ⟨τ, hτ⟩ :=
    Equiv.Perm.exists_extending_pair (fun r : S ↦ r.1) b Subtype.val_injective hb_inj
  have hτ_emb : ∀ r ∈ (truncPNat d m).support, pnatSuccEmb d (τ r) = σ (pnatSuccEmb d r) :=
    fun r hr ↦ PNat.eq <| by
      have hval := congrArg Fin.val (hτ ⟨r, hr⟩)
      change (τ r).1 = (σ (pnatSuccEmb d r) : ℕ) - 1 at hval
      have hpos := (σ (pnatSuccEmb d r)).pos
      change (τ r).1 + 1 = (σ (pnatSuccEmb d r) : ℕ); omega
  have htrunc_eq : truncPNat d (m.embDomain σ.toEmbedding) = (truncPNat d m).mapDomain τ := by
    have hemb : ((truncPNat d m).mapDomain τ).embDomain (pnatSuccEmb d) =
        m.embDomain σ.toEmbedding := by
      rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain]
      calc ((truncPNat d m).mapDomain τ).mapDomain (pnatSuccEmb d)
          = (truncPNat d m).mapDomain (pnatSuccEmb d ∘ τ) := Finsupp.mapDomain_comp.symm
        _ = (truncPNat d m).mapDomain (σ ∘ pnatSuccEmb d) := Finsupp.mapDomain_congr hτ_emb
        _ = ((truncPNat d m).mapDomain (pnatSuccEmb d)).mapDomain σ := Finsupp.mapDomain_comp
        _ = m.mapDomain σ.toEmbedding := by
          rw [← Finsupp.embDomain_eq_mapDomain, embDomain_pnatSuccEmb_truncPNat hm1]; rfl
    rw [← hemb, truncPNat_embDomain]
  rw [htrunc_eq]
  conv_lhs => rw [← specialization_isSymmetric d x τ,
    MvPolynomial.coeff_rename_mapDomain τ τ.injective]

private noncomputable def degFinset (d n : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Finsupp.finite_of_degree_le (σ := Fin d) n).subset
    (t := { e : Fin d →₀ ℕ | e.degree = n }) fun _ h ↦ le_of_eq h).toFinset

private theorem mem_degFinset {d n : ℕ} {e : Fin d →₀ ℕ} :
    e ∈ degFinset d n ↔ e.degree = n :=
  Set.Finite.mem_toFinset _

private noncomputable def restrictPoly {R : Type*} [CommSemiring R]
    (F : MvPowerSeries ℕ+ R) (n d : ℕ) : MvPolynomial (Fin d) R :=
  ∑ e ∈ degFinset d n, MvPolynomial.monomial e (coeff (e.embDomain (pnatSuccEmb d)) F)

private theorem coeff_restrictPoly {R : Type*} [CommSemiring R]
    (F : MvPowerSeries ℕ+ R) (n d : ℕ) (u : Fin d →₀ ℕ) :
    (restrictPoly F n d).coeff u =
      if u.degree = n then coeff (u.embDomain (pnatSuccEmb d)) F else 0 := by
  classical
  rw [restrictPoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hu : u.degree = n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h,
      Finset.sum_eq_single u (fun e _ he ↦ ite_eq_right_iff.mpr fun h ↦ absurd h he)
        (fun hnot ↦ absurd (mem_degFinset.mpr hu) hnot),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    refine Finset.sum_eq_zero fun e he ↦ ite_eq_right_iff.mpr fun heu ↦ ?_
    exact absurd (heu ▸ mem_degFinset.mp he) hu

private theorem restrictPoly_mem_symmetricHomogeneous {R : Type*} [CommSemiring R]
    {F : MvPowerSeries ℕ+ R} (hF : IsBoundedSymm F) (n d : ℕ) :
    restrictPoly F n d ∈ TauCeti.symmetricHomogeneousSubmodule (Fin d) R n := by
  rw [TauCeti.mem_symmetricHomogeneousSubmodule]
  refine ⟨fun τ ↦ ?_, MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦
      MvPolynomial.isHomogeneous_monomial _ (mem_degFinset.mp he)⟩
  ext u
  have hu : u = (u.embDomain τ.symm.toEmbedding).mapDomain τ := by
    refine Eq.symm ?_
    change (u.embDomain τ.symm.toEmbedding).mapDomain τ.toEmbedding = u
    rw [← Finsupp.embDomain_eq_mapDomain, ← Finsupp.embDomain_trans_apply]
    have hid : τ.symm.toEmbedding.trans τ.toEmbedding = Function.Embedding.refl _ := by
      ext r; simp
    rw [hid, Finsupp.embDomain_refl, id]
  conv_lhs => rw [hu]
  rw [MvPolynomial.coeff_rename_mapDomain _ τ.injective, coeff_restrictPoly, coeff_restrictPoly]
  have hdeg : (u.embDomain τ.symm.toEmbedding).degree = u.degree := by
    rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.support_embDomain, Finset.sum_map]
    exact Finset.sum_congr rfl fun r _ ↦ Finsupp.embDomain_apply_self _ _ r
  rw [hdeg]
  split_ifs with h
  · let σ : Equiv.Perm ℕ+ := τ.viaEmbedding (pnatSuccEmb d)
    have hcomb : ((u.embDomain τ.symm.toEmbedding).embDomain (pnatSuccEmb d)).embDomain
        σ.toEmbedding = u.embDomain (pnatSuccEmb d) := by
      rw [← Finsupp.embDomain_trans_apply, ← Finsupp.embDomain_trans_apply]
      congr 1; ext r
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      change σ (pnatSuccEmb d (τ.symm r)) = pnatSuccEmb d r
      rw [Equiv.Perm.viaEmbedding_apply, τ.apply_symm_apply]
    have hsym := hF.2 σ ((u.embDomain τ.symm.toEmbedding).embDomain (pnatSuccEmb d))
    rw [hcomb] at hsym; exact hsym.symm
  · rfl

private theorem aeval_snoc_zero_restrictPoly {R : Type*} [CommSemiring R]
    (F : MvPowerSeries ℕ+ R) (n d : ℕ) :
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0)
        (restrictPoly F n (d + 1)) =
      restrictPoly F n d := by
  ext u
  rw [coeff_aeval_snoc_zero, coeff_restrictPoly, coeff_restrictPoly]
  let castEmb : Fin d ↪ Fin (d + 1) := ⟨Fin.castSucc, Fin.castSucc_injective d⟩
  have hdeg : (u.mapDomain Fin.castSucc).degree = u.degree :=
    Finsupp.degree_mapDomain Fin.castSucc u
  have hemb : (u.mapDomain Fin.castSucc).embDomain (pnatSuccEmb (d + 1)) =
      u.embDomain (pnatSuccEmb d) := by
    change (u.mapDomain castEmb).embDomain (pnatSuccEmb (d + 1)) = _
    rw [← Finsupp.embDomain_eq_mapDomain, ← Finsupp.embDomain_trans_apply]
    rfl
  rw [hdeg, hemb]

private noncomputable def restrictStable {R : Type*} [CommSemiring R]
    (F : boundedSymmSubalgebra R) (n : ℕ) : TauCeti.stableSymmetricSubmodule R n :=
  ⟨fun d ↦ ⟨restrictPoly F.1 n d, restrictPoly_mem_symmetricHomogeneous F.2 n d⟩,
    TauCeti.mem_stableSymmetricSubmodule.mpr fun d ↦ aeval_snoc_zero_restrictPoly F.1 n d⟩

private theorem coe_stableSymmetricProj_restrictStable {R : Type*} [CommSemiring R]
    (F : boundedSymmSubalgebra R) (n d : ℕ) :
    (TauCeti.stableSymmetricProj R n d (restrictStable F n) : MvPolynomial (Fin d) R) =
      restrictPoly F.1 n d := by
  rw [restrictStable, TauCeti.stableSymmetricProj_mk]

private noncomputable def seriesToSymmFun {R : Type*} [CommSemiring R]
    (F : boundedSymmSubalgebra R) : TauCeti.SymmetricFunction R :=
  ∑ n ∈ Finset.range (Classical.choose F.2.1 + 1), DirectSum.of _ n (restrictStable F n)

private theorem seriesToSymmFun_apply {R : Type*} [CommSemiring R]
    (F : boundedSymmSubalgebra R) (n : ℕ) :
    seriesToSymmFun F n = restrictStable F n := by
  rw [seriesToSymmFun, DirectSum.sum_apply]
  by_cases hn : n ≤ Classical.choose F.2.1
  · rw [Finset.sum_eq_single n (fun k _ hkn ↦ DirectSum.of_eq_of_ne _ _ _ hkn.symm)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hnot),
      DirectSum.of_eq_same]
  · have hlt : Classical.choose F.2.1 < n := Nat.lt_of_not_ge hn
    rw [Finset.sum_eq_zero]
    · refine (TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_).symm
      rw [coe_stableSymmetricProj_restrictStable, map_zero, Submodule.coe_zero]
      ext u
      rw [coeff_restrictPoly, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hu
      · refine Classical.choose_spec F.2.1 (u.embDomain (pnatSuccEmb d)) ?_
        rw [degree_embDomain_pnatSuccEmb, hu]; exact hlt
      · rfl
    · intro k hk
      exact DirectSum.of_eq_of_ne _ _ _
        (Nat.ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_of_lt hlt)))

private theorem symmToSeriesFun_mul {R : Type*} [CommSemiring R]
    (x y : TauCeti.SymmetricFunction R) :
    symmToSeriesFun (x * y) = symmToSeriesFun x * symmToSeriesFun y := by
  classical
  ext m
  let d := m.support.sup PNat.val
  have hm : ∀ s ∈ m.support, (s : ℕ) ≤ d := fun s hs ↦ Finset.le_sup (f := PNat.val) hs
  have hsub : ∀ p ∈ Finset.antidiagonal m,
      (∀ s ∈ p.1.support, (s : ℕ) ≤ d) ∧ (∀ s ∈ p.2.support, (s : ℕ) ≤ d) := by
    intro p hp
    have hadd : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    exact ⟨fun s hs ↦ hm s (Finsupp.support_mono (hadd ▸ le_self_add) hs),
      fun s hs ↦ hm s (Finsupp.support_mono (hadd ▸ le_add_self) hs)⟩
  rw [coeff_symmToSeriesFun_of_le _ hm, map_mul, MvPolynomial.coeff_mul, coeff_mul]
  refine (Finset.sum_bij (fun p _ ↦ (truncPNat d p.1, truncPNat d p.2)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_antidiagonal, ← Finset.mem_antidiagonal.mp hp, truncPNat, truncPNat, truncPNat,
      Finsupp.comapDomain_add_of_injective (pnatSuccEmb d).injective]
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
    have h1' := congrArg (Finsupp.embDomain (pnatSuccEmb d)) h1
    have h2' := congrArg (Finsupp.embDomain (pnatSuccEmb d)) h2
    rw [embDomain_pnatSuccEmb_truncPNat (hsub p₁ hp₁).1,
      embDomain_pnatSuccEmb_truncPNat (hsub p₂ hp₂).1] at h1'
    rw [embDomain_pnatSuccEmb_truncPNat (hsub p₁ hp₁).2,
      embDomain_pnatSuccEmb_truncPNat (hsub p₂ hp₂).2] at h2'
    exact Prod.ext h1' h2'
  · intro q hq
    refine ⟨(q.1.embDomain (pnatSuccEmb d), q.2.embDomain (pnatSuccEmb d)), ?_, ?_⟩
    · rw [Finset.mem_antidiagonal, ← Finsupp.embDomain_add, Finset.mem_antidiagonal.mp hq,
        embDomain_pnatSuccEmb_truncPNat hm]
    · exact Prod.ext (truncPNat_embDomain d q.1) (truncPNat_embDomain d q.2)
  · intro p hp
    dsimp only
    rw [coeff_symmToSeriesFun_of_le x (hsub p hp).1,
      coeff_symmToSeriesFun_of_le y (hsub p hp).2]

/-- Canonical `R`-algebra isomorphism
`Θ_R : TauCeti.SymmetricFunction R ≃ₐ[R] boundedSymmSubalgebra R`. -/
@[expose]
noncomputable def symmPowerSeriesEquiv (R : Type*) [CommSemiring R] :
    TauCeti.SymmetricFunction R ≃ₐ[R] boundedSymmSubalgebra R where
  toFun x :=
    ⟨fun m ↦ (TauCeti.SymmetricFunction.specialization R (m.support.sup PNat.val) x).coeff
        (m.comapDomain (fun r : Fin (m.support.sup PNat.val) ↦ r.1.succPNat)
          fun _ _ _ _ h ↦ Fin.ext (Nat.succ_inj.mp (by simpa using congrArg PNat.val h))),
      by exact isSymmetric_symmToSeriesFun x⟩
  invFun F :=
    ∑ n ∈ Finset.range (Classical.choose F.2.1 + 1), DirectSum.of _ n
      ⟨fun d ↦ ⟨∑ e ∈ ((Finsupp.finite_of_degree_le (σ := Fin d) n).subset
            (t := { e : Fin d →₀ ℕ | e.degree = n }) fun _ h ↦ le_of_eq h).toFinset,
          MvPolynomial.monomial e (coeff (e.embDomain ⟨fun r : Fin d ↦ r.1.succPNat,
            fun _ _ h ↦ Fin.ext (Nat.succ_inj.mp (by simpa using congrArg PNat.val h))⟩) F.1),
          by exact restrictPoly_mem_symmetricHomogeneous F.2 n d⟩,
        by exact TauCeti.mem_stableSymmetricSubmodule.mpr fun d ↦
            aeval_snoc_zero_restrictPoly F.1 n d⟩
  left_inv x := by
    refine DirectSum.ext fun n ↦ TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
    change (TauCeti.stableSymmetricProj R n d
        (seriesToSymmFun ⟨symmToSeriesFun x, isSymmetric_symmToSeriesFun x⟩ n) :
        MvPolynomial (Fin d) R) = _
    rw [seriesToSymmFun_apply, coe_stableSymmetricProj_restrictStable]
    ext u; rw [coeff_restrictPoly]
    by_cases hu : u.degree = n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, coeff_symmToSeriesFun_of_le x fun s hs ↦ by
        rw [Finsupp.mem_support_iff] at hs
        by_contra hnot
        exact hs (Finsupp.embDomain_of_notMem_range _ _ _
          ((mem_range_pnatSuccEmb d s).not.mpr hnot)),
        truncPNat_embDomain]
      have hcomp := congrArg (fun p : MvPolynomial (Fin d) R ↦ p.coeff u)
        (TauCeti.SymmetricFunction.homogeneousComponent_specialization n d x)
      rw [MvPolynomial.coeff_homogeneousComponent,
        ite_eq_left_iff.mpr fun h ↦ absurd hu h] at hcomp
      exact hcomp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
      have hhom :
          ((TauCeti.stableSymmetricProj R n d (x n) : MvPolynomial (Fin d) R)).IsHomogeneous n :=
        (TauCeti.mem_symmetricHomogeneousSubmodule.mp (Subtype.prop _)).2
      exact (hhom.coeff_eq_zero hu).symm
  right_inv F := by
    refine Subtype.ext ?_; ext m
    let d := m.support.sup PNat.val
    let n := m.degree
    have hm : ∀ s ∈ m.support, (s : ℕ) ≤ d := fun s hs ↦ Finset.le_sup (f := PNat.val) hs
    change coeff m (symmToSeriesFun (seriesToSymmFun F)) = coeff m F.1
    rw [coeff_symmToSeriesFun_of_le _ hm]
    have hcomp := congrArg (fun p : MvPolynomial (Fin d) R ↦ p.coeff (truncPNat d m))
      (TauCeti.SymmetricFunction.homogeneousComponent_specialization n d (seriesToSymmFun F))
    have hdeg : (truncPNat d m).degree = n := degree_truncPNat hm
    rw [MvPolynomial.coeff_homogeneousComponent,
      ite_eq_left_iff.mpr fun h ↦ absurd hdeg h] at hcomp
    rw [hcomp, seriesToSymmFun_apply, coe_stableSymmetricProj_restrictStable, coeff_restrictPoly,
      ite_eq_left_iff.mpr fun h ↦ absurd hdeg h, embDomain_pnatSuccEmb_truncPNat hm]
  map_mul' x y := by exact Subtype.ext (symmToSeriesFun_mul x y)
  map_add' x y := by
    refine Subtype.ext ?_; ext m
    change coeff m (symmToSeriesFun (x + y)) =
      coeff m (symmToSeriesFun x) + coeff m (symmToSeriesFun y)
    have hm : ∀ s ∈ m.support, (s : ℕ) ≤ m.support.sup PNat.val :=
      fun s hs ↦ Finset.le_sup (f := PNat.val) hs
    rw [coeff_symmToSeriesFun_of_le (x + y) hm, map_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_symmToSeriesFun_of_le x hm, coeff_symmToSeriesFun_of_le y hm]
  commutes' r := by
    refine Subtype.ext ?_; ext m
    have hm : ∀ s ∈ m.support, (s : ℕ) ≤ m.support.sup PNat.val :=
      fun s hs ↦ Finset.le_sup (f := PNat.val) hs
    change coeff m (symmToSeriesFun (algebraMap R (TauCeti.SymmetricFunction R) r)) =
      coeff m (algebraMap R (MvPowerSeries ℕ+ R) r)
    rw [coeff_symmToSeriesFun_of_le _ hm, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C, ← c_eq_algebraMap]
    have h0 : truncPNat (m.support.sup PNat.val) m = 0 ↔ m = 0 :=
      ⟨fun h ↦ by rw [← embDomain_pnatSuccEmb_truncPNat hm, h, Finsupp.embDomain_zero],
        fun h ↦ by subst h; ext i; rfl⟩
    classical
    split_ifs with h
    · rw [h0.mp h.symm, coeff_zero_C]
    · exact (coeff_C_of_ne_zero (fun hm0 ↦ h (h0.mpr hm0).symm) r).symm

/-- Coefficient formula for `symmPowerSeriesEquiv R x` in variables `1, …, d`. -/
theorem coeff_symmPowerSeriesEquiv_of_le {R : Type*} [CommSemiring R]
    (x : TauCeti.SymmetricFunction R) {m : ℕ+ →₀ ℕ} {d : ℕ}
    (hm : ∀ s ∈ m.support, (s : ℕ) ≤ d) :
    coeff m (symmPowerSeriesEquiv R x : MvPowerSeries ℕ+ R) =
      (TauCeti.SymmetricFunction.specialization R d x).coeff
        (m.comapDomain (fun r : Fin d ↦ r.1.succPNat)
          fun _ _ _ _ h ↦ Fin.ext (Nat.succ_inj.mp (by simpa using congrArg PNat.val h))) :=
  coeff_symmToSeriesFun_of_le x hm

private theorem coeff_symmPowerSeriesEquiv_truncPNat {R : Type*} [CommSemiring R]
    (x : TauCeti.SymmetricFunction R) {m : ℕ+ →₀ ℕ} {d : ℕ}
    (hm : ∀ s ∈ m.support, (s : ℕ) ≤ d) :
    coeff m (symmPowerSeriesEquiv R x : MvPowerSeries ℕ+ R) =
      (TauCeti.SymmetricFunction.specialization R d x).coeff (truncPNat d m) :=
  coeff_symmToSeriesFun_of_le x hm

/-- `symmPowerSeriesEquiv R` sends `TauCeti.stablePsum R hn` to `powerSumSeries R n`. -/
theorem symmPowerSeriesEquiv_of_stablePsum (R : Type*) [CommSemiring R] {n : ℕ} (hn : n ≠ 0) :
    (symmPowerSeriesEquiv R (DirectSum.of _ n (TauCeti.stablePsum R hn)) : MvPowerSeries ℕ+ R) =
      powerSumSeries R n := by
  classical
  ext m
  let d := m.support.sup PNat.val
  have hm : ∀ s ∈ m.support, (s : ℕ) ≤ d := fun s hs ↦ Finset.le_sup (f := PNat.val) hs
  rw [coeff_symmPowerSeriesEquiv_truncPNat _ hm, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stablePsum, MvPolynomial.psum, MvPolynomial.coeff_sum,
    coeff_powerSumSeries_of_ne_zero R hn]
  have heqv : (∃ r : Fin d, truncPNat d m = Finsupp.single r n) ↔
      (∃ i ∈ m.support, m = Finsupp.single i n) := by
    constructor
    · rintro ⟨r, hr⟩
      have hmr : m = Finsupp.single (pnatSuccEmb d r) n := by
        rw [← embDomain_pnatSuccEmb_truncPNat hm, hr, Finsupp.embDomain_single]
      exact ⟨pnatSuccEmb d r, by rw [hmr]; simp [hn], hmr⟩
    · rintro ⟨i, hi, hmi⟩
      obtain ⟨r, hr⟩ := (mem_range_pnatSuccEmb d i).mpr (hm i hi)
      refine ⟨r, Finsupp.embDomain_injective (pnatSuccEmb d) ?_⟩
      rw [embDomain_pnatSuccEmb_truncPNat hm, Finsupp.embDomain_single, hr, hmi]
  by_cases h : ∃ i ∈ m.support, m = Finsupp.single i n
  · obtain ⟨r, hr⟩ := heqv.mpr h
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot,
      Finset.sum_eq_single r
        (fun r' _ hr' ↦ by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
          intro hrr'
          exact absurd ((Finsupp.single_left_inj hn).mp (hr.symm.trans hrr'.symm)) hr'.symm)
        (fun hnot ↦ absurd (Finset.mem_univ r) hnot),
      MvPolynomial.X_pow_eq_monomial, hr, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    exact fun hr ↦ False.elim (h (heqv.mp ⟨r, hr.symm⟩))

/-- `symmPowerSeriesEquiv R` sends `TauCeti.stablePsumPartBases R μ` to `powerSumPartSeries R μ`. -/
theorem symmPowerSeriesEquiv_of_stablePsumPart (R : Type*) [CommSemiring R] {n : ℕ}
    (μ : n.Partition) :
    (symmPowerSeriesEquiv R (DirectSum.of _ n (TauCeti.stablePsumPartBases R μ)) :
      MvPowerSeries ℕ+ R) = powerSumPartSeries R μ := by
  rw [TauCeti.SymmetricFunction.of_stablePsumPart_bases, map_multiset_prod,
    ← Subalgebra.val_apply, map_multiset_prod, Multiset.map_map, Multiset.map_pmap,
    powerSumPartSeries_def]
  refine congrArg Multiset.prod ?_
  have hcon : Multiset.pmap (fun k hk ↦
      (symmPowerSeriesEquiv R (DirectSum.of _ k (TauCeti.stablePsum R
        (Nat.pos_iff_ne_zero.mp hk))) : MvPowerSeries ℕ+ R))
      μ.parts (fun _ hk ↦ μ.parts_pos hk) =
      Multiset.pmap (fun k _ ↦ powerSumSeries R k) μ.parts (fun _ hk ↦ μ.parts_pos hk) :=
    Multiset.pmap_congr μ.parts fun k _ hk₁ _ ↦
      symmPowerSeriesEquiv_of_stablePsum R (Nat.pos_iff_ne_zero.mp hk₁)
  exact hcon.trans (Multiset.pmap_eq_map (fun k : ℕ ↦ 0 < k) (powerSumSeries R) μ.parts
    fun _ hk ↦ μ.parts_pos hk)

private theorem sum_single_one_apply {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι) :
    (∑ k ∈ s, Finsupp.single k (1 : ℕ)) r = if r ∈ s then 1 else 0 := by
  rw [Finset.sum_apply']
  by_cases hr : r ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h,
      Finset.sum_eq_single r (fun k _ hk ↦ Finsupp.single_eq_of_ne hk.symm)
        (fun hnot ↦ absurd hr hnot), Finsupp.single_eq_same]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    exact Finset.sum_eq_zero fun k hk ↦ Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hk hr).symm

/-- `symmPowerSeriesEquiv R` sends `TauCeti.stableEsymm R n` to `elemSymmSeries R n`. -/
theorem symmPowerSeriesEquiv_of_stableEsymm (R : Type*) [CommSemiring R] (n : ℕ) :
    (symmPowerSeriesEquiv R (DirectSum.of _ n (TauCeti.stableEsymm R n)) : MvPowerSeries ℕ+ R) =
      elemSymmSeries R n := by
  classical
  ext m
  let d := m.support.sup PNat.val
  have hm : ∀ s ∈ m.support, (s : ℕ) ≤ d := fun s hs ↦ Finset.le_sup (f := PNat.val) hs
  rw [coeff_symmPowerSeriesEquiv_truncPNat _ hm, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableEsymm, MvPolynomial.esymm_eq_sum_monomial,
    MvPolynomial.coeff_sum, coeff_elemSymmSeries]
  set u := truncPNat d m
  have hu_deg : u.degree = m.degree := degree_truncPNat hm
  have hu_le1 : (∀ r : Fin d, u r ≤ 1) ↔ (∀ j ∈ m.support, m j ≤ 1) := by
    constructor
    · intro h j hj; obtain ⟨r, hr⟩ := (mem_range_pnatSuccEmb d j).mpr (hm j hj)
      rw [← hr]; exact h r
    · intro h r
      by_cases hr : pnatSuccEmb d r ∈ m.support
      · exact h _ hr
      · rw [truncPNat_apply, Finsupp.notMem_support_iff.mp hr]; exact Nat.zero_le 1
  by_cases hcond : (∀ j ∈ m.support, m j ≤ 1) ∧ m.degree = n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    have hu1 : ∀ r : Fin d, u r ≤ 1 := hu_le1.mpr hcond.1
    have hcard : u.support.card = n := by
      rw [← hcond.2, ← hu_deg, Finsupp.degree_apply, Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun r hr ↦
        (le_antisymm (hu1 r) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr))).symm
    have hsum_u : ∑ r ∈ u.support, Finsupp.single r (1 : ℕ) = u := by
      ext r; rw [sum_single_one_apply]
      split_ifs with hr
      · exact (le_antisymm (hu1 r) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr))).symm
      · exact (Finsupp.notMem_support_iff.mp hr).symm
    rw [Finset.sum_eq_single u.support]
    · rw [MvPolynomial.coeff_monomial, hsum_u, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro t ht htu
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro htu_sum
      refine False.elim (htu (Finset.ext fun r ↦ ?_))
      rw [Finsupp.mem_support_iff, ← htu_sum, sum_single_one_apply]
      split_ifs with hr <;> simp [hr]
    · exact fun hnot ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro ht_eq
    refine False.elim (hcond ⟨hu_le1.mp fun r ↦ ?_, hu_deg.symm.trans ?_⟩)
    · rw [← ht_eq, sum_single_one_apply]; split_ifs <;> decide
    · rw [← ht_eq, map_sum]; simp_rw [Finsupp.degree_single]
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.mem_powersetCard.mp ht).2

/-- `symmPowerSeriesEquiv R` maps degree-`n` elements to degree-`n` homogeneous series. -/
theorem isHomogeneous_symmPowerSeriesEquiv_of {R : Type*} [CommSemiring R] (n : ℕ)
    (f : TauCeti.stableSymmetricSubmodule R n) :
    IsHomogeneous (symmPowerSeriesEquiv R (DirectSum.of _ n f) : MvPowerSeries ℕ+ R) n :=
  isHomogeneous_symmToSeriesFun_of n f

/-- `(symmPowerSeriesEquiv R).symm` sends homogeneous series of degree `n` into the degree-`n`
summand of `TauCeti.SymmetricFunction R`. -/
theorem symmPowerSeriesEquiv_symm_apply_ne_of_isHomogeneous {R : Type*} [CommSemiring R]
    {n k : ℕ} (F : boundedSymmSubalgebra R) (hF : IsHomogeneous F.1 n) (hk : k ≠ n) :
    ((symmPowerSeriesEquiv R).symm F) k = 0 := by
  change (seriesToSymmFun F) k = 0
  rw [seriesToSymmFun_apply]
  refine TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  rw [coe_stableSymmetricProj_restrictStable, map_zero, Submodule.coe_zero]
  ext u
  rw [coeff_restrictPoly, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hu
  · refine IsHomogeneous.coeff_eq_zero hF ?_
    rw [degree_embDomain_pnatSuccEmb, hu]; exact hk
  · rfl

/-- Homogeneous degree-`n` series invert under `(symmPowerSeriesEquiv R).symm` to a single
`DirectSum.of _ n` summand. -/
theorem symmPowerSeriesEquiv_symm_of_isHomogeneous {R : Type*} [CommSemiring R] {n : ℕ}
    (F : boundedSymmSubalgebra R) (hF : IsHomogeneous F.1 n) :
    (symmPowerSeriesEquiv R).symm F =
      DirectSum.of _ n (((symmPowerSeriesEquiv R).symm F) n) := by
  refine DirectSum.ext fun k ↦ ?_
  rcases eq_or_ne k n with rfl | hk
  · exact (DirectSum.of_eq_same (β := fun m ↦ TauCeti.stableSymmetricSubmodule R m) k _).symm
  · rw [symmPowerSeriesEquiv_symm_apply_ne_of_isHomogeneous F hF hk,
      DirectSum.of_eq_of_ne (β := fun m ↦ TauCeti.stableSymmetricSubmodule R m) n k _ hk]

private theorem symmPowerSeriesEquiv_symm_eq_of {R : Type*} [CommSemiring R] {n : ℕ}
    (f : TauCeti.stableSymmetricSubmodule R n) (F : MvPowerSeries ℕ+ R)
    (hF : F ∈ boundedSymmSubalgebra R)
    (h : (symmPowerSeriesEquiv R (DirectSum.of _ n f) : MvPowerSeries ℕ+ R) = F) :
    (symmPowerSeriesEquiv R).symm ⟨F, hF⟩ = DirectSum.of _ n f :=
  (AlgEquiv.symm_apply_eq _).mpr (Subtype.ext h.symm)

/-- Fundamental involution `ω` on `boundedSymmSubalgebra R`, transported from
`TauCeti.SymmetricFunction.omega R`. -/
@[expose]
noncomputable def omegaSeries (R : Type*) [CommRing R] :
    boundedSymmSubalgebra R ≃ₐ[R] boundedSymmSubalgebra R :=
  (symmPowerSeriesEquiv R).symm.trans
    ((TauCeti.SymmetricFunction.omega R).trans (symmPowerSeriesEquiv R))

/-- Unfolding lemma for `PaperLib.MvPowerSeries.omegaSeries`. -/
theorem omegaSeries_def (R : Type*) [CommRing R] :
    omegaSeries R = (symmPowerSeriesEquiv R).symm.trans
      ((TauCeti.SymmetricFunction.omega R).trans (symmPowerSeriesEquiv R)) := rfl

/-- Evaluation formula for `PaperLib.MvPowerSeries.omegaSeries`. -/
theorem omegaSeries_apply (R : Type*) [CommRing R] (F : boundedSymmSubalgebra R) :
    omegaSeries R F =
      symmPowerSeriesEquiv R
        (TauCeti.SymmetricFunction.omega R ((symmPowerSeriesEquiv R).symm F)) := rfl

/-- `omegaSeries R` is an involution: `ω(ω(F)) = F`. -/
@[simp]
theorem omegaSeries_omegaSeries (R : Type*) [CommRing R] (F : boundedSymmSubalgebra R) :
    omegaSeries R (omegaSeries R F) = F := by simp [omegaSeries_apply]

/-- The inverse of `omegaSeries R` is `omegaSeries R` itself. -/
@[simp]
theorem omegaSeries_symm (R : Type*) [CommRing R] : (omegaSeries R).symm = omegaSeries R :=
  AlgEquiv.ext fun F ↦ (omegaSeries R).injective (by simp)

/-- Action of `omegaSeries` on `p_n` (`n ≠ 0`): `ω(p_n) = (-1)^{n - 1} p_n`. -/
theorem omegaSeries_powerSumSeries (R : Type*) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    omegaSeries R ⟨powerSumSeries R n, powerSumSeries_mem_symmetricSubalgebra R n⟩ =
      (-1 : R) ^ (n - 1) • ⟨powerSumSeries R n, powerSumSeries_mem_symmetricSubalgebra R n⟩ := by
  refine Subtype.ext ?_
  rw [omegaSeries_apply, symmPowerSeriesEquiv_symm_eq_of _ _ _
    (symmPowerSeriesEquiv_of_stablePsum R hn), TauCeti.SymmetricFunction.omega_of_stablePsum,
    map_smul, Subalgebra.coe_smul, symmPowerSeriesEquiv_of_stablePsum R hn]; rfl

/-- Coerced power-series form of `omegaSeries_powerSumSeries`. -/
theorem coe_omegaSeries_powerSumSeries (R : Type*) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    (omegaSeries R ⟨powerSumSeries R n, powerSumSeries_mem_symmetricSubalgebra R n⟩ :
      MvPowerSeries ℕ+ R) = (-1 : R) ^ (n - 1) • powerSumSeries R n :=
  congrArg Subtype.val (omegaSeries_powerSumSeries R hn)

/-- Action of `omegaSeries` on `p_μ`: `ω(p_μ) = (-1)^{n - ℓ(μ)} p_μ`. -/
theorem omegaSeries_powerSumPartSeries (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    omegaSeries R ⟨powerSumPartSeries R μ, powerSumPartSeries_mem_symmetricSubalgebra R μ⟩ =
      (-1 : R) ^ (n - μ.parts.card) •
        ⟨powerSumPartSeries R μ, powerSumPartSeries_mem_symmetricSubalgebra R μ⟩ := by
  refine Subtype.ext ?_
  rw [omegaSeries_apply, symmPowerSeriesEquiv_symm_eq_of _ _ _
    (symmPowerSeriesEquiv_of_stablePsumPart R μ),
    TauCeti.SymmetricFunction.omega_of_stablePsumPart, map_smul, Subalgebra.coe_smul,
    symmPowerSeriesEquiv_of_stablePsumPart R μ]; rfl

/-- Coerced power-series form of `omegaSeries_powerSumPartSeries`. -/
theorem coe_omegaSeries_powerSumPartSeries (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    (omegaSeries R ⟨powerSumPartSeries R μ, powerSumPartSeries_mem_symmetricSubalgebra R μ⟩ :
      MvPowerSeries ℕ+ R) = (-1 : R) ^ (n - μ.parts.card) • powerSumPartSeries R μ :=
  congrArg Subtype.val (omegaSeries_powerSumPartSeries R μ)

/-- Hopf algebra antipode `S` on `boundedSymmSubalgebra R`, transported from
`TauCeti.SymmetricFunction.antipodeAlgEquiv R`. -/
@[expose]
noncomputable def antipodeSeries (R : Type*) [CommRing R] :
    boundedSymmSubalgebra R ≃ₐ[R] boundedSymmSubalgebra R :=
  (symmPowerSeriesEquiv R).symm.trans
    ((TauCeti.SymmetricFunction.antipodeAlgEquiv R).trans (symmPowerSeriesEquiv R))

/-- Unfolding lemma for `PaperLib.MvPowerSeries.antipodeSeries`. -/
theorem antipodeSeries_def (R : Type*) [CommRing R] :
    antipodeSeries R = (symmPowerSeriesEquiv R).symm.trans
      ((TauCeti.SymmetricFunction.antipodeAlgEquiv R).trans (symmPowerSeriesEquiv R)) := rfl

/-- Evaluation formula for `PaperLib.MvPowerSeries.antipodeSeries`. -/
theorem antipodeSeries_apply (R : Type*) [CommRing R] (F : boundedSymmSubalgebra R) :
    antipodeSeries R F =
      symmPowerSeriesEquiv R
        (TauCeti.SymmetricFunction.antipodeAlgEquiv R ((symmPowerSeriesEquiv R).symm F)) := rfl

/-- `antipodeSeries R` is an involution: `S(S(F)) = F`. -/
@[simp]
theorem antipodeSeries_antipodeSeries (R : Type*) [CommRing R] (F : boundedSymmSubalgebra R) :
    antipodeSeries R (antipodeSeries R F) = F := by simp [antipodeSeries_apply]

/-- The inverse of `antipodeSeries R` is `antipodeSeries R` itself. -/
@[simp]
theorem antipodeSeries_symm (R : Type*) [CommRing R] :
    (antipodeSeries R).symm = antipodeSeries R :=
  AlgEquiv.ext fun F ↦ (antipodeSeries R).injective (by simp)

/-- Action of `antipodeSeries` on `p_n` (`n ≠ 0`): `S(p_n) = -p_n`. -/
theorem antipodeSeries_powerSumSeries (R : Type*) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    antipodeSeries R ⟨powerSumSeries R n, powerSumSeries_mem_symmetricSubalgebra R n⟩ =
      -⟨powerSumSeries R n, powerSumSeries_mem_symmetricSubalgebra R n⟩ := by
  refine Subtype.ext ?_
  rw [antipodeSeries_apply, symmPowerSeriesEquiv_symm_eq_of _ _ _
    (symmPowerSeriesEquiv_of_stablePsum R hn),
    ← TauCeti.SymmetricFunction.antipode_eq_antipodeAlgEquiv,
    TauCeti.SymmetricFunction.antipode_of_stablePsum, map_neg, Subalgebra.coe_neg,
    symmPowerSeriesEquiv_of_stablePsum R hn]; rfl

/-- Coerced power-series form of `antipodeSeries_powerSumSeries`. -/
theorem coe_antipodeSeries_powerSumSeries (R : Type*) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    (antipodeSeries R ⟨powerSumSeries R n, powerSumSeries_mem_symmetricSubalgebra R n⟩ :
      MvPowerSeries ℕ+ R) = -powerSumSeries R n :=
  congrArg Subtype.val (antipodeSeries_powerSumSeries R hn)

/-- Action of `antipodeSeries` on `p_μ`: `S(p_μ) = (-1)^{ℓ(μ)} p_μ`. -/
theorem antipodeSeries_powerSumPartSeries (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    antipodeSeries R ⟨powerSumPartSeries R μ, powerSumPartSeries_mem_symmetricSubalgebra R μ⟩ =
      (-1 : R) ^ μ.parts.card •
        ⟨powerSumPartSeries R μ, powerSumPartSeries_mem_symmetricSubalgebra R μ⟩ := by
  refine Subtype.ext ?_
  rw [antipodeSeries_apply, symmPowerSeriesEquiv_symm_eq_of _ _ _
    (symmPowerSeriesEquiv_of_stablePsumPart R μ),
    ← TauCeti.SymmetricFunction.antipode_eq_antipodeAlgEquiv,
    TauCeti.SymmetricFunction.antipode_of_stablePsumPart, map_smul, Subalgebra.coe_smul,
    symmPowerSeriesEquiv_of_stablePsumPart R μ]; rfl

/-- On a degree-`n` homogeneous symmetric power series `F`, `S(F) = (-1)^n ω(F)`. -/
theorem antipodeSeries_eq_neg_one_pow_omegaSeries (R : Type*) [CommRing R] {n : ℕ}
    {F : boundedSymmSubalgebra R} (hF : IsHomogeneous F.1 n) :
    antipodeSeries R F = (-1 : R) ^ n • omegaSeries R F := by
  have hsymm := symmPowerSeriesEquiv_symm_of_isHomogeneous F hF
  rw [antipodeSeries_apply, omegaSeries_apply]
  conv_lhs => rw [hsymm, TauCeti.SymmetricFunction.antipodeAlgEquiv_of, map_smul]
  rw [← TauCeti.SymmetricFunction.omega_of, ← hsymm]

/-- Subsemiring `ℕ[p₁, p₂, …] ⊆ MvPowerSeries ℕ+ ℤ` of `p`-positive symmetric power series. -/
@[expose]
noncomputable def pPositiveSubsemiring : Subsemiring (MvPowerSeries ℕ+ ℤ) :=
  Subsemiring.closure (Set.range fun n : ℕ+ ↦ powerSumSeries ℤ n.1)

/-- Subalgebra `ℤ[p₁, p₂, …] ⊆ MvPowerSeries ℕ+ ℤ` of `p`-integral symmetric power series. -/
@[expose]
noncomputable def pIntegralSubalgebra : Subalgebra ℤ (MvPowerSeries ℕ+ ℤ) :=
  Algebra.adjoin ℤ (Set.range fun n : ℕ+ ↦ powerSumSeries ℤ n.1)

/-- Every `p`-positive symmetric power series is `p`-integral. -/
theorem pPositiveSubsemiring_le_pIntegralSubalgebra :
    pPositiveSubsemiring ≤ pIntegralSubalgebra.toSubsemiring :=
  Subsemiring.closure_le.mpr (Set.range_subset_iff.mpr fun n ↦ Algebra.subset_adjoin ⟨n, rfl⟩)

/-- Every `p`-integral power series is bounded-degree symmetric. -/
theorem pIntegralSubalgebra_le_symmetricSubalgebra :
    pIntegralSubalgebra ≤ boundedSymmSubalgebra ℤ :=
  Algebra.adjoin_le
    (Set.range_subset_iff.mpr fun n ↦ powerSumSeries_mem_symmetricSubalgebra ℤ n.1)

/-- Every `powerSumSeries ℤ n` belongs to `pPositiveSubsemiring`. -/
theorem powerSumSeries_mem_pPositiveSubsemiring (n : ℕ) :
    powerSumSeries ℤ n ∈ pPositiveSubsemiring := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [powerSumSeries_zero]; exact zero_mem _
  · exact Subsemiring.subset_closure ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩

/-- Every `powerSumPartSeries ℤ μ` belongs to `pPositiveSubsemiring`. -/
theorem powerSumPartSeries_mem_pPositiveSubsemiring {n : ℕ} (μ : n.Partition) :
    powerSumPartSeries ℤ μ ∈ pPositiveSubsemiring := by
  rw [powerSumPartSeries_def]
  exact pPositiveSubsemiring.multiset_prod_mem _ fun p hp ↦ by
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hp
    exact powerSumSeries_mem_pPositiveSubsemiring k

/-- Every `powerSumSeries ℤ n` belongs to `pIntegralSubalgebra`. -/
theorem powerSumSeries_mem_pIntegralSubalgebra (n : ℕ) :
    powerSumSeries ℤ n ∈ pIntegralSubalgebra :=
  pPositiveSubsemiring_le_pIntegralSubalgebra (powerSumSeries_mem_pPositiveSubsemiring n)

/-- Every `powerSumPartSeries ℤ μ` belongs to `pIntegralSubalgebra`. -/
theorem powerSumPartSeries_mem_pIntegralSubalgebra {n : ℕ} (μ : n.Partition) :
    powerSumPartSeries ℤ μ ∈ pIntegralSubalgebra :=
  pPositiveSubsemiring_le_pIntegralSubalgebra (powerSumPartSeries_mem_pPositiveSubsemiring μ)

private theorem antidiagonal_single_one_add_single_two :
    Finset.antidiagonal (Finsupp.single (1 : ℕ+) 1 + Finsupp.single 2 1) =
      {(0, Finsupp.single 1 1 + Finsupp.single 2 1),
       (Finsupp.single 1 1 + Finsupp.single 2 1, 0),
       (Finsupp.single 1 1, Finsupp.single 2 1),
       (Finsupp.single 2 1, Finsupp.single 1 1)} := by
  ext ⟨u, v⟩
  simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · intro huv
    have hval : ∀ j : ℕ+, j ≠ 1 → j ≠ 2 → u j = 0 ∧ v j = 0 := fun j hj1 hj2 ↦ by
      have h := DFunLike.congr_fun huv j
      simp only [Finsupp.add_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h : (1 : ℕ+) = j ↦ absurd h.symm hj1),
        ite_eq_right_iff.mpr (fun h : (2 : ℕ+) = j ↦ absurd h.symm hj2)] at h
      omega
    have h1 : u 1 + v 1 = 1 := by simpa using DFunLike.congr_fun huv 1
    have h2 : u 2 + v 2 = 1 := by simpa using DFunLike.congr_fun huv 2
    have hpair (a b : ℕ) (ha : u 1 = a) (hb : u 2 = b) :
        u = Finsupp.single 1 a + Finsupp.single 2 b ∧
        v = Finsupp.single 1 (1 - a) + Finsupp.single 2 (1 - b) := by
      refine ⟨Finsupp.ext fun j ↦ ?_, Finsupp.ext fun j ↦ ?_⟩
      · by_cases hj1 : j = 1
        · subst hj1; simp [ha]
        · by_cases hj2 : j = 2
          · subst hj2; simp [hb]
          · simp [(hval j hj1 hj2).1, Ne.symm hj1, Ne.symm hj2]
      · by_cases hj1 : j = 1
        · subst hj1; simp; omega
        · by_cases hj2 : j = 2
          · subst hj2; simp; omega
          · simp [(hval j hj1 hj2).2, Ne.symm hj1, Ne.symm hj2]
    rcases (by omega : u 1 = 0 ∨ u 1 = 1) with hu1 | hu1 <;>
      rcases (by omega : u 2 = 0 ∨ u 2 = 1) with hu2 | hu2 <;>
      · obtain ⟨hu, hv⟩ := hpair _ _ hu1 hu2; simp [hu, hv]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [add_comm]

private theorem two_dvd_coeff_single_one_add_single_two_of_mem {f : MvPowerSeries ℕ+ ℤ}
    (hf : f ∈ pIntegralSubalgebra) :
    (2 : ℤ) ∣ coeff (Finsupp.single 1 1 + Finsupp.single 2 1) f := by
  let m₁₂ : ℕ+ →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
  refine Algebra.adjoin_induction (p := fun f _ ↦ (2 : ℤ) ∣ coeff m₁₂ f)
    (fun x hx ↦ ?_) (fun r ↦ ?_) (fun x y _ _ hx hy ↦ ?_) (fun x y hx_mem hy_mem hx hy ↦ ?_) hf
  · obtain ⟨k, rfl⟩ := hx
    have hk0 : k.1 ≠ 0 := k.pos.ne'
    have hcoeff : coeff m₁₂ (powerSumSeries ℤ k.1) = 0 := by
      rw [coeff_powerSumSeries_of_ne_zero ℤ hk0, ite_eq_right_iff]
      rintro ⟨i, _, hi⟩
      have h1 := DFunLike.congr_fun hi 1
      have h2 := DFunLike.congr_fun hi 2
      simp only [m₁₂, Finsupp.add_apply, Finsupp.single_apply] at h1 h2
      by_cases hi1 : i = 1
      · subst hi1; simp at h2
      · simp [hi1] at h1
    rw [hcoeff]; exact dvd_zero _
  · rw [← c_eq_algebraMap, coeff_C_of_ne_zero fun h ↦ by
      have h1 := DFunLike.congr_fun h 1; simp [m₁₂] at h1]
    exact dvd_zero _
  · rw [map_add]; exact dvd_add hx hy
  · have hxs := (mem_symmetricSubalgebra_iff x).mp
      (pIntegralSubalgebra_le_symmetricSubalgebra hx_mem)
    have hys := (mem_symmetricSubalgebra_iff y).mp
      (pIntegralSubalgebra_le_symmetricSubalgebra hy_mem)
    have hswap : ∀ {g : MvPowerSeries ℕ+ ℤ}, IsBoundedSymm g →
        coeff (Finsupp.single 2 1) g = coeff (Finsupp.single 1 1) g := fun hg ↦ by
      simpa [Finsupp.embDomain_single] using hg.2 (Equiv.swap 1 2) (Finsupp.single 1 1)
    have hsum : coeff m₁₂ (x * y) =
        coeff 0 x * coeff m₁₂ y + coeff m₁₂ x * coeff 0 y +
          2 * (coeff (Finsupp.single 1 1) x * coeff (Finsupp.single 1 1) y) := by
      classical
      rw [coeff_mul, show m₁₂ = Finsupp.single (1 : ℕ+) 1 + Finsupp.single 2 1 from rfl,
        antidiagonal_single_one_add_single_two]
      have h0_ne_1 : (0 : ℕ+ →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
        have h1 := DFunLike.congr_fun h 1; simp at h1
      have h0_ne_2 : (0 : ℕ+ →₀ ℕ) ≠ Finsupp.single 2 1 := fun h ↦ by
        have h2 := DFunLike.congr_fun h 2; simp at h2
      have h1_ne_2 : Finsupp.single (1 : ℕ+) 1 ≠ Finsupp.single 2 1 := fun h ↦ by
        have h1 := DFunLike.congr_fun h 1; simp at h1
      rw [Finset.sum_insert (by simp [h0_ne_1, h0_ne_2]),
        Finset.sum_insert (by simp), Finset.sum_pair (by simp [h1_ne_2]),
        hswap hxs, hswap hys]
      ring
    rw [hsum]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left hx _))
      (dvd_mul_right _ _)

/-- Properness of `p`-integrality over `ℤ`: `e₂ ∉ ℤ[p₁, p₂, …]`. -/
theorem not_elemSymmTwo_mem_pIntegralSubalgebra :
    elemSymmSeries ℤ 2 ∉ pIntegralSubalgebra := by
  intro hm
  have hdvd := two_dvd_coeff_single_one_add_single_two_of_mem hm
  rw [coeff_elemSymmSeries_single_one_two ℤ] at hdvd; norm_num at hdvd

/-- Parity invariance of `ζ ∘ ω` on `p`-integral symmetric series:
for every `f ∈ ℤ[p₁, p₂, …]`, `ζ(ω(f)) ≡ ζ(f) [ZMOD 2]`. -/
theorem zeta_omegaSeries_mod_two {f : MvPowerSeries ℕ+ ℤ} (hf : f ∈ pIntegralSubalgebra) :
    (zetaAlgHom ℤ
      ⟨(omegaSeries ℤ ⟨f, pIntegralSubalgebra_le_symmetricSubalgebra hf⟩).1,
       (omegaSeries ℤ ⟨f, pIntegralSubalgebra_le_symmetricSubalgebra hf⟩).2.isQuasisymmetric⟩ :
      ℤ) ≡
      zetaAlgHom ℤ ⟨f, (pIntegralSubalgebra_le_symmetricSubalgebra hf).isQuasisymmetric⟩
        [ZMOD 2] := by
  let q : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let inclAlg : boundedSymmSubalgebra ℤ →ₐ[ℤ] quasisymmetricSubalgebra ℤ :=
    Subalgebra.inclusion (symmetricSubalgebra_le_quasisymmetricSubalgebra ℤ)
  let incl : boundedSymmSubalgebra ℤ →+* quasisymmetricSubalgebra ℤ := inclAlg.toRingHom
  let φ₁ : boundedSymmSubalgebra ℤ →+* ZMod 2 :=
    q.comp ((zetaAlgHom ℤ).toRingHom.comp (incl.comp (omegaSeries ℤ).toRingHom))
  let φ₂ : boundedSymmSubalgebra ℤ →+* ZMod 2 := q.comp ((zetaAlgHom ℤ).toRingHom.comp incl)
  refine (ZMod.intCast_eq_intCast_iff _ _ 2).mp ?_
  let xs : boundedSymmSubalgebra ℤ := ⟨f, pIntegralSubalgebra_le_symmetricSubalgebra hf⟩
  have hlhs :
      (zetaAlgHom ℤ ⟨(omegaSeries ℤ xs).1, (omegaSeries ℤ xs).2.isQuasisymmetric⟩ : ℤ) =
        zetaAlgHom ℤ (incl (omegaSeries ℤ xs)) :=
    congrArg (zetaAlgHom ℤ) (Subtype.ext rfl)
  have hrhs :
      zetaAlgHom ℤ ⟨f, (pIntegralSubalgebra_le_symmetricSubalgebra hf).isQuasisymmetric⟩ =
        zetaAlgHom ℤ (incl xs) :=
    congrArg (zetaAlgHom ℤ) (Subtype.ext rfl)
  change q _ = q _
  rw [hlhs, hrhs]
  change φ₁ xs = φ₂ xs
  refine Algebra.adjoin_induction
    (p := fun g hg ↦
      φ₁ ⟨g, pIntegralSubalgebra_le_symmetricSubalgebra hg⟩ =
        φ₂ ⟨g, pIntegralSubalgebra_le_symmetricSubalgebra hg⟩)
    (fun x hx ↦ ?_) (fun r ↦ ?_)
    (fun x y hx_mem hy_mem hx hy ↦ ?_) (fun x y hx_mem hy_mem hx hy ↦ ?_) hf
  · obtain ⟨k, rfl⟩ := hx
    have hgen (m : ℕ) (hm : m ≠ 0) :
        φ₁ ⟨powerSumSeries ℤ m, powerSumSeries_mem_symmetricSubalgebra ℤ m⟩ =
          φ₂ ⟨powerSumSeries ℤ m, powerSumSeries_mem_symmetricSubalgebra ℤ m⟩ := by
      have hzeta : zetaAlgHom ℤ (inclAlg ⟨powerSumSeries ℤ m,
          powerSumSeries_mem_symmetricSubalgebra ℤ m⟩) = 1 :=
        (congrArg (zetaAlgHom ℤ) (Subtype.ext rfl)).trans (zetaAlgHom_powerSumSeries ℤ hm)
      have h1 : φ₁ ⟨powerSumSeries ℤ m, powerSumSeries_mem_symmetricSubalgebra ℤ m⟩ =
          q ((-1 : ℤ) ^ (m - 1)) := by
        have hcoe : zetaAlgHom ℤ (inclAlg (omegaSeries ℤ ⟨powerSumSeries ℤ m,
            powerSumSeries_mem_symmetricSubalgebra ℤ m⟩)) = (-1 : ℤ) ^ (m - 1) := by
          have h1' : inclAlg (omegaSeries ℤ ⟨powerSumSeries ℤ m,
              powerSumSeries_mem_symmetricSubalgebra ℤ m⟩) =
              algebraMap ℤ (quasisymmetricSubalgebra ℤ) ((-1 : ℤ) ^ (m - 1)) *
                inclAlg ⟨powerSumSeries ℤ m, powerSumSeries_mem_symmetricSubalgebra ℤ m⟩ := by
            refine Subtype.ext ?_
            change (omegaSeries ℤ _).1 = _
            rw [coe_omegaSeries_powerSumSeries ℤ hm, Algebra.smul_def]; rfl
          rw [h1', map_mul, AlgHom.commutes, hzeta, mul_one]; simp
        change q (zetaAlgHom ℤ (inclAlg (omegaSeries ℤ ⟨powerSumSeries ℤ m, _⟩))) = _
        rw [hcoe]
      have h2 : φ₂ ⟨powerSumSeries ℤ m, powerSumSeries_mem_symmetricSubalgebra ℤ m⟩ = q 1 := by
        change q (zetaAlgHom ℤ (inclAlg ⟨powerSumSeries ℤ m, _⟩)) = q 1
        rw [hzeta]
      rw [h1, h2, map_pow, map_neg, map_one, (by decide : (-1 : ZMod 2) = 1), one_pow]
    exact hgen k.1 k.pos.ne'
  · have halg : (⟨algebraMap ℤ (MvPowerSeries ℕ+ ℤ) r,
        pIntegralSubalgebra_le_symmetricSubalgebra (algebraMap_mem _ r)⟩ :
        boundedSymmSubalgebra ℤ) = algebraMap ℤ (boundedSymmSubalgebra ℤ) r := Subtype.ext rfl
    have hinc : incl (algebraMap ℤ (boundedSymmSubalgebra ℤ) r) =
        algebraMap ℤ (quasisymmetricSubalgebra ℤ) r := Subtype.ext rfl
    rw [halg]
    have h1 : φ₁ (algebraMap ℤ (boundedSymmSubalgebra ℤ) r) = q r := by
      change q (zetaAlgHom ℤ (incl (omegaSeries ℤ
        (algebraMap ℤ (boundedSymmSubalgebra ℤ) r)))) = q r
      rw [AlgEquiv.commutes, hinc, AlgHom.commutes]; simp
    have h2 : φ₂ (algebraMap ℤ (boundedSymmSubalgebra ℤ) r) = q r := by
      change q (zetaAlgHom ℤ (incl (algebraMap ℤ (boundedSymmSubalgebra ℤ) r))) = q r
      rw [hinc, AlgHom.commutes]; simp
    exact h1.trans h2.symm
  · rw [show (⟨x + y, pIntegralSubalgebra_le_symmetricSubalgebra (add_mem hx_mem hy_mem)⟩ :
        boundedSymmSubalgebra ℤ) = ⟨x, _⟩ + ⟨y, _⟩ from rfl, map_add, map_add, hx, hy]
  · rw [show (⟨x * y, pIntegralSubalgebra_le_symmetricSubalgebra (mul_mem hx_mem hy_mem)⟩ :
        boundedSymmSubalgebra ℤ) = ⟨x, _⟩ * ⟨y, _⟩ from rfl, map_mul, map_mul, hx, hy]

end StableIsomorphism

end PaperLib.MvPowerSeries
