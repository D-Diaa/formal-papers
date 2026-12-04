module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Serre-Tate Divided-Jet Filtrations and Mahler-Kummer Congruences

This module develops the formal algebraic theory of divided-jet filtrations, invariant
logarithmic derivations, Stirling jet expansions, `p`-depletion transforms, and twisted
`p`-adic Kummer congruences on formal Serre-Tate deformation coordinate rings modeled by
`MvPowerSeries σ R` and `PowerSeries R` over commutative rings `R`.

In the local moduli theory of ordinary abelian varieties and unitary PEL Shimura varieties of
signature `(a, b)`, the formal completion along the ordinary Serre-Tate torus is isomorphic to
a multivariate formal power series ring in `a * b` centered coordinates `u_s = T_s - 1`. Under
the Mahler-Amice correspondence, bounded measures correspond to formal power series whose
divided-jet coefficients at the origin satisfy abstract Kummer congruences across invariant
differential evaluations.

## Main declarations

* `multiBinom`, `dividedJetOp`, `dividedJetOrigin`, `dividedJetIdeal`, `dividedJetQuotEquiv`:
  multi-index binomials, Hasse-Schmidt divided-jet operators, filtration ideals, and jet quotients.
* `unipotentChar`, `univSerreTateDeriv`, `serreTateDeriv`, `serreTateJetOp`, `univMahlerEval`:
  formal unipotent characters, invariant logarithmic derivations, and Mahler evaluations.
* `mahlerPolyEval`, `mahlerJetPairing`, `UnitarySerreTateMeasure`, `pDepletedSeries`, `eulerSeries`:
  Mahler test evaluations, Kummer pairings, unitary spectral measures, and `p`-stabilized series.

## Source correspondence

* N. M. Katz (1981), *Serre-Tate local moduli*, in *Surfaces Algébriques*, Lecture Notes in
  Mathematics, vol. 868, Springer, Section 3, and *p-adic L-functions for CM fields*, Invent.
  Math. **49** (1978), 199-297, Section 4.1.
* E. Eischen (2015), *p-adic differential operators on automorphic forms on unitary groups*,
  J. Number Theory **147**, 1-30, Theorem 1.1, and Ann. Inst. Fourier **62** (2012), 177-225.
-/

@[expose] public section

namespace NumberTheory.ShimuraVarieties.MahlerKummerJets

universe u v

/-! ### Multi-Index Binomials and Hasse-Schmidt Divided-Jet Operators -/

/-- Multi-index binomial coefficient `\prod_s \binom{x_s}{\alpha_s}` evaluated on a coordinate
exponent profile `x : σ → ℕ` and a finitely supported multi-index `α : σ →₀ ℕ`. -/
def multiBinom {σ : Type u} (x : σ → ℕ) (α : σ →₀ ℕ) : ℕ :=
  α.prod fun s k ↦ (x s).choose k

@[scoped simp]
theorem multiBinom_zero {σ : Type u} (x : σ → ℕ) : multiBinom x 0 = 1 :=
  Finsupp.prod_zero_index

theorem multiBinom_single {σ : Type u} (x : σ → ℕ) (s : σ) (k : ℕ) :
    multiBinom x (Finsupp.single s k) = (x s).choose k := by
  rw [multiBinom, Finsupp.prod_single_index]
  exact Nat.choose_zero_right (x s)

theorem multiBinom_self {σ : Type u} (α : σ →₀ ℕ) :
    multiBinom (fun s ↦ α s) α = 1 := by
  rw [multiBinom, Finsupp.prod]
  exact Finset.prod_eq_one fun s _ ↦ Nat.choose_self (α s)

private theorem nat_choose_mul_swap (γ α β : ℕ) :
    (γ + α).choose α * (γ + α + β).choose β =
      (α + β).choose α * (γ + (α + β)).choose (α + β) := by
  have h1 := Nat.choose_mul (n := γ + α + β) (k := γ + α) (s := γ) (Nat.le_add_right γ α)
  rw [show γ + α + β - γ = α + β by omega, show γ + α - γ = α by omega] at h1
  have hc1 : (γ + α).choose γ = (γ + α).choose α := by
    simpa [show γ + α - α = γ by omega] using Nat.choose_symm (Nat.le_add_left α γ)
  have hc2 : (γ + α + β).choose (γ + α) = (γ + α + β).choose β := by
    simpa [show γ + α + β - β = γ + α by omega] using Nat.choose_symm (Nat.le_add_left β (γ + α))
  have hc3 : (γ + α + β).choose γ = (γ + (α + β)).choose (α + β) := by
    simpa [show γ + (α + β) - (α + β) = γ by omega, add_assoc] using
      Nat.choose_symm (Nat.le_add_left (α + β) γ)
  rw [hc1, hc2, hc3] at h1
  linarith

private theorem multiBinom_comp_swap {σ : Type u} (γ α β : σ →₀ ℕ) :
    multiBinom (fun s ↦ (γ + α) s) α * multiBinom (fun s ↦ (γ + α + β) s) β =
      multiBinom (fun s ↦ (α + β) s) α * multiBinom (fun s ↦ (γ + (α + β)) s) (α + β) := by
  classical
  let S : Finset σ := α.support ∪ β.support
  have hz : ∀ n : ℕ, n.choose 0 = 1 := Nat.choose_zero_right
  rw [multiBinom, multiBinom, multiBinom, multiBinom,
    Finsupp.prod_of_support_subset α (s := S) Finset.subset_union_left _ (fun _ _ ↦ hz _),
    Finsupp.prod_of_support_subset β (s := S) Finset.subset_union_right _ (fun _ _ ↦ hz _),
    Finsupp.prod_of_support_subset α (s := S) Finset.subset_union_left _ (fun _ _ ↦ hz _),
    Finsupp.prod_of_support_subset (α + β) (s := S) Finsupp.support_add _ (fun _ _ ↦ hz _),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ ↦ nat_choose_mul_swap (γ s) (α s) (β s)

/-- Hasse-Schmidt divided differential operator `Δ^α` on `MvPowerSeries σ R`, shifting
multi-index exponents by `α` with divided-power binomial multiplicities. -/
noncomputable def dividedJetOp {σ : Type u} (R : Type v) [CommRing R] (α : σ →₀ ℕ) :
    MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f := fun γ ↦ (multiBinom (fun s ↦ (γ + α) s) α : R) * MvPowerSeries.coeff (γ + α) f
  map_add' f g := MvPowerSeries.ext fun γ ↦ by
    simp only [MvPowerSeries.coeff_apply, map_add, mul_add]
    rfl
  map_smul' r f := MvPowerSeries.ext fun γ ↦ by
    simp only [MvPowerSeries.coeff_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    exact mul_left_comm _ r (f (γ + α))

@[scoped simp]
theorem coeff_dividedJetOp {σ : Type u} {R : Type v} [CommRing R]
    (α γ : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    MvPowerSeries.coeff γ (dividedJetOp R α f) =
      (multiBinom (fun s ↦ (γ + α) s) α : R) * MvPowerSeries.coeff (γ + α) f := rfl

@[scoped simp]
theorem dividedJetOp_zero {σ : Type u} {R : Type v} [CommRing R] (f : MvPowerSeries σ R) :
    dividedJetOp R (0 : σ →₀ ℕ) f = f := MvPowerSeries.ext fun γ ↦ by simp [coeff_dividedJetOp]

/-- Divided-jet evaluation `(Δ^α f)(0)` at the Serre-Tate origin `u = 0`. -/
noncomputable def dividedJetOrigin {σ : Type u} (R : Type v) [CommRing R] (α : σ →₀ ℕ) :
    MvPowerSeries σ R →ₗ[R] R :=
  (MvPowerSeries.coeff (0 : σ →₀ ℕ)).comp (dividedJetOp R α)

@[scoped simp]
theorem dividedJetOrigin_eq_coeff {σ : Type u} {R : Type v} [CommRing R]
    (α : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    dividedJetOrigin R α f = MvPowerSeries.coeff α f := by
  change MvPowerSeries.coeff 0 (dividedJetOp R α f) = MvPowerSeries.coeff α f
  rw [coeff_dividedJetOp, zero_add, multiBinom_self, Nat.cast_one, one_mul]

/-- Origin divided-jet evaluation agrees with `MvPowerSeries.constantCoeff` applied to `Δ^α f`. -/
theorem dividedJetOrigin_eq_constantCoeff {σ : Type u} {R : Type v} [CommRing R]
    (α : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    dividedJetOrigin R α f = MvPowerSeries.constantCoeff (dividedJetOp R α f) :=
  MvPowerSeries.coeff_zero_eq_constantCoeff_apply (dividedJetOp R α f)

/-- Semigroup composition law `Δ^α (Δ^β f) = \binom{α + β}{α} Δ^{α + β} f` for Hasse-Schmidt
divided differential operators on Serre-Tate formal power series. -/
theorem dividedJetOp_comp_apply {σ : Type u} {R : Type v} [CommRing R]
    (α β : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    dividedJetOp R α (dividedJetOp R β f) =
      (multiBinom (fun s ↦ (α + β) s) α : R) • dividedJetOp R (α + β) f := by
  ext γ
  rw [coeff_dividedJetOp, coeff_dividedJetOp, map_smul, coeff_dividedJetOp, smul_eq_mul,
    ← mul_assoc, ← Nat.cast_mul, add_assoc]
  have h := multiBinom_comp_swap γ α β
  rw [add_assoc] at h
  rw [h, Nat.cast_mul, mul_assoc]

/-- Commutativity `Δ^α (Δ^β f) = Δ^β (Δ^α f)` of divided-jet differential operators. -/
theorem dividedJetOp_comm {σ : Type u} {R : Type v} [CommRing R]
    (α β : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    dividedJetOp R α (dividedJetOp R β f) = dividedJetOp R β (dividedJetOp R α f) := by
  rw [dividedJetOp_comp_apply, dividedJetOp_comp_apply, add_comm β α]
  congr 2
  classical
  let S : Finset σ := α.support ∪ β.support
  have hz : ∀ s ∈ S, ((α + β) s).choose 0 = 1 := fun _ _ ↦ Nat.choose_zero_right _
  rw [multiBinom, multiBinom,
    Finsupp.prod_of_support_subset α (s := S) Finset.subset_union_left _ hz,
    Finsupp.prod_of_support_subset β (s := S) Finset.subset_union_right _ hz]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  simpa [show α s + β s - β s = α s by omega] using Nat.choose_symm (Nat.le_add_left (β s) (α s))

/-! ### Decreasing Divided-Jet Order Filtration -/

/-- Decreasing Serre-Tate divided-jet order ideal filtration
`J^N R⟦u⟧ = {f | ∀ α, |α| < N → (Δ^α f)(0) = 0}`. -/
noncomputable def dividedJetIdeal (σ : Type u) (R : Type v) [CommRing R] (N : ℕ) :
    Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ α : σ →₀ ℕ, α.degree < N → dividedJetOrigin R α f = 0}
  zero_mem' _ _ := by simp
  add_mem' hf hg α hα := by rw [map_add, hf α hα, hg α hα, add_zero]
  smul_mem' h f hf α hα := by
    classical
    rw [smul_eq_mul, dividedJetOrigin_eq_coeff, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    have hsum : pq.1.degree + pq.2.degree = α.degree := by rw [← map_add, hpq]
    have hz := hf pq.2 (by omega)
    rw [dividedJetOrigin_eq_coeff] at hz
    rw [hz, mul_zero]

theorem mem_dividedJetIdeal_iff {σ : Type u} {R : Type v} [CommRing R]
    {N : ℕ} {f : MvPowerSeries σ R} :
    f ∈ dividedJetIdeal σ R N ↔ ∀ α : σ →₀ ℕ, α.degree < N → dividedJetOrigin R α f = 0 :=
  Iff.rfl

@[scoped simp]
theorem dividedJetIdeal_zero (σ : Type u) (R : Type v) [CommRing R] :
    dividedJetIdeal σ R 0 = ⊤ :=
  Submodule.eq_top_iff'.mpr fun _ _ hα ↦ absurd hα (Nat.not_lt_zero _)

/-- Antitonicity `J^N ≤ J^M` for `M ≤ N` of the Serre-Tate divided-jet filtration. -/
theorem dividedJetIdeal_antitone {σ : Type u} {R : Type v} [CommRing R]
    {M N : ℕ} (hMN : M ≤ N) :
    dividedJetIdeal σ R N ≤ dividedJetIdeal σ R M :=
  fun _ hf α hα ↦ hf α (lt_of_lt_of_le hα hMN)

/-- Multiplicative compatibility `J^M * J^N ≤ J^{M + N}` of the divided-jet filtration. -/
theorem dividedJetIdeal_mul_le (σ : Type u) (R : Type v) [CommRing R] (M N : ℕ) :
    dividedJetIdeal σ R M * dividedJetIdeal σ R N ≤ dividedJetIdeal σ R (M + N) := by
  classical
  refine Ideal.mul_le.mpr fun f hf g hg β hβ ↦ ?_
  rw [dividedJetOrigin_eq_coeff, MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq
  have hsum : pq.1.degree + pq.2.degree = β.degree := by rw [← map_add, hpq]
  by_cases h1 : pq.1.degree < M
  · rw [← dividedJetOrigin_eq_coeff pq.1 f, hf pq.1 h1, zero_mul]
  · rw [← dividedJetOrigin_eq_coeff pq.2 g, hg pq.2 (by omega), mul_zero]

/-! ### Finite-Jet Quotients and Unipotent Serre-Tate Characters -/

private theorem multiBinom_add_eq_sum_antidiagonal {σ : Type u} [DecidableEq σ]
    (x y : σ → ℕ) (α : σ →₀ ℕ) :
    multiBinom (fun s ↦ x s + y s) α =
      ∑ pq ∈ Finset.antidiagonal α, multiBinom x pq.1 * multiBinom y pq.2 := by
  have hmain : ∀ (T : Finset σ) (γ : σ →₀ ℕ), γ.support ⊆ T →
      (∏ t ∈ T, (x t + y t).choose (γ t)) = ∑ pq ∈ Finset.antidiagonal γ,
        (∏ t ∈ T, (x t).choose (pq.1 t)) * (∏ t ∈ T, (y t).choose (pq.2 t)) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro γ hγ
      have hγ0 : γ = 0 := Finsupp.ext fun t ↦ by
        by_contra ht
        exact Finset.notMem_empty t (hγ (Finsupp.mem_support_iff.mpr ht))
      simp [hγ0]
    | insert a U ha ihU =>
      intro γ hγ
      let γU : σ →₀ ℕ := γ.erase a
      have hγU_supp : γU.support ⊆ U := fun t ht ↦ by
        rw [Finsupp.support_erase, Finset.mem_erase] at ht
        exact (Finset.mem_insert.mp (hγ ht.2)).resolve_left ht.1
      have hprod_eq : (∏ t ∈ U, (x t + y t).choose (γ t)) = ∏ t ∈ U, (x t + y t).choose (γU t) :=
        Finset.prod_congr rfl fun t ht ↦ by rw [Finsupp.erase_ne (fun h ↦ ha (by rwa [← h]))]
      rw [Finset.prod_insert ha, hprod_eq, ihU γU hγU_supp, Nat.add_choose_eq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij
        (fun pq _ ↦ ((pq.1 a, pq.2 a), (pq.1.erase a, pq.2.erase a))) ?_ ?_ ?_ ?_
      · intro pq hpq
        rw [Finset.mem_antidiagonal] at hpq
        rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
        refine ⟨by rw [← Finsupp.add_apply, hpq], Finsupp.ext fun t ↦ ?_⟩
        by_cases hta : t = a
        · simp [hta, γU]
        · simp [γU, Finsupp.erase_ne hta, ← Finsupp.add_apply, hpq]
      · intro pq₁ _ pq₂ _ heq
        rcases Prod.mk.inj heq with ⟨hab, he⟩
        rcases Prod.mk.inj hab with ⟨h1a, h2a⟩
        rcases Prod.mk.inj he with ⟨h1e, h2e⟩
        refine Prod.ext (Finsupp.ext fun t ↦ ?_) (Finsupp.ext fun t ↦ ?_)
        · by_cases hta : t = a
          · exact hta ▸ h1a
          · simpa [Finsupp.erase_ne hta] using congrArg (fun f : σ →₀ ℕ ↦ f t) h1e
        · by_cases hta : t = a
          · exact hta ▸ h2a
          · simpa [Finsupp.erase_ne hta] using congrArg (fun f : σ →₀ ℕ ↦ f t) h2e
      · intro ⟨⟨i, j⟩, ⟨pU, qU⟩⟩ hmem
        rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hmem
        rcases hmem with ⟨hij, hpqU⟩
        have hpU_a : pU a = 0 := by
          have hle : pU a ≤ γU a := hpqU ▸ Nat.le_add_right _ _
          have hz : γU a = 0 := Finsupp.erase_same
          omega
        have hqU_a : qU a = 0 := by
          have hle : qU a ≤ γU a := hpqU ▸ Nat.le_add_left _ _
          have hz : γU a = 0 := Finsupp.erase_same
          omega
        refine ⟨(Finsupp.single a i + pU, Finsupp.single a j + qU), ?_, ?_⟩
        · rw [Finset.mem_antidiagonal]
          calc (Finsupp.single a i + pU) + (Finsupp.single a j + qU)
            _ = (Finsupp.single a i + Finsupp.single a j) + (pU + qU) := by abel
            _ = Finsupp.single a (γ a) + γU := by rw [← Finsupp.single_add, hij, hpqU]
            _ = γ := Finsupp.single_add_erase a γ
        · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
          refine ⟨⟨by simp [hpU_a], by simp [hqU_a]⟩, Finsupp.ext fun t ↦ ?_,
            Finsupp.ext fun t ↦ ?_⟩
          · by_cases hta : t = a
            · simp [hta, hpU_a]
            · simp [Finsupp.erase_ne hta]
          · by_cases hta : t = a
            · simp [hta, hqU_a]
            · simp [Finsupp.erase_ne hta]
      · intro pq _
        have he1 : (∏ t ∈ U, (x t).choose (pq.1 t)) = ∏ t ∈ U, (x t).choose ((pq.1.erase a) t) :=
          Finset.prod_congr rfl fun t ht ↦ by
            rw [Finsupp.erase_ne (f := pq.1) (fun h ↦ ha (by rwa [← h]))]
        have he2 : (∏ t ∈ U, (y t).choose (pq.2 t)) = ∏ t ∈ U, (y t).choose ((pq.2.erase a) t) :=
          Finset.prod_congr rfl fun t ht ↦ by
            rw [Finsupp.erase_ne (f := pq.2) (fun h ↦ ha (by rwa [← h]))]
        rw [Finset.prod_insert ha, Finset.prod_insert ha, he1, he2]
        ring
  rw [multiBinom, Finsupp.prod, hmain α.support α Finset.Subset.rfl]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq
  have hsub1 : pq.1.support ⊆ α.support := fun t ht ↦ by
    rw [Finsupp.mem_support_iff] at ht ⊢
    have : pq.1 t + pq.2 t = α t := by rw [← Finsupp.add_apply, hpq]
    omega
  have hsub2 : pq.2.support ⊆ α.support := fun t ht ↦ by
    rw [Finsupp.mem_support_iff] at ht ⊢
    have : pq.1 t + pq.2 t = α t := by rw [← Finsupp.add_apply, hpq]
    omega
  have hz : ∀ t ∈ α.support, ∀ n : ℕ, n.choose 0 = 1 := fun _ _ n ↦ Nat.choose_zero_right n
  rw [multiBinom, multiBinom,
    Finsupp.prod_of_support_subset pq.1 (s := α.support) hsub1 _ (fun t ht ↦ hz t ht _),
    Finsupp.prod_of_support_subset pq.2 (s := α.support) hsub2 _ (fun t ht ↦ hz t ht _)]

/-- Formal unipotent Serre-Tate character series `(1 + u)^x = \sum_α \binom{x}{α} u^α` in
`MvPowerSeries σ R` indexed by an exponent profile `x : σ → ℕ`. -/
def unipotentChar {σ : Type u} (R : Type v) [CommRing R] (x : σ → ℕ) : MvPowerSeries σ R :=
  fun α ↦ (multiBinom x α : R)

@[scoped simp]
theorem coeff_unipotentChar {σ : Type u} {R : Type v} [CommRing R] (x : σ → ℕ) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (unipotentChar R x) = (multiBinom x α : R) := rfl

/-- Divided-jet evaluation `(Δ^α ((1 + u)^x))(0) = \binom{x}{α}` of a formal unipotent
Serre-Tate character at the origin. -/
@[scoped simp]
theorem dividedJetOrigin_unipotentChar {σ : Type u} {R : Type v} [CommRing R]
    (x : σ → ℕ) (α : σ →₀ ℕ) :
    dividedJetOrigin R α (unipotentChar R x) = (multiBinom x α : R) := by
  rw [dividedJetOrigin_eq_coeff, coeff_unipotentChar]

@[scoped simp]
theorem unipotentChar_zero {σ : Type u} (R : Type v) [CommRing R] :
    unipotentChar R (0 : σ → ℕ) = 1 := by
  classical
  ext α
  rw [coeff_unipotentChar, MvPowerSeries.coeff_one]
  by_cases hα : α = 0
  · simp [hα]
  · rw [ite_eq_right hα]
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hα
    unfold multiBinom
    rw [Finsupp.prod, Finset.prod_eq_zero hs]
    · simp
    · exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs))

/-- Character group law `(1 + u)^{x + y} = (1 + u)^x * (1 + u)^y` for formal unipotent
Serre-Tate series. -/
theorem unipotentChar_add {σ : Type u} (R : Type v) [CommRing R] (x y : σ → ℕ) :
    unipotentChar R (x + y) = unipotentChar R x * unipotentChar R y := by
  classical
  ext α
  rw [coeff_unipotentChar, MvPowerSeries.coeff_mul]
  change (multiBinom (fun s ↦ x s + y s) α : R) = _
  rw [multiBinom_add_eq_sum_antidiagonal, Nat.cast_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [Nat.cast_mul, coeff_unipotentChar, coeff_unipotentChar]

/-- Divided-jet Leibniz product formula at the Serre-Tate origin:
`(Δ^α (f * g))(0) = \sum_{β + γ = α} (Δ^β f)(0) * (Δ^γ g)(0)`. -/
theorem dividedJetOrigin_mul {σ : Type u} [DecidableEq σ] {R : Type v} [CommRing R]
    (α : σ →₀ ℕ) (f g : MvPowerSeries σ R) :
    dividedJetOrigin R α (f * g) =
      ∑ pq ∈ Finset.antidiagonal α, dividedJetOrigin R pq.1 f * dividedJetOrigin R pq.2 g := by
  simp only [dividedJetOrigin_eq_coeff, MvPowerSeries.coeff_mul]

/-- Finite set of multi-indices on `Fin d` of total degree strictly below `N`, indexing the
divided-jet quotient `MvPowerSeries (Fin d) R ⧸ dividedJetIdeal (Fin d) R N`. -/
noncomputable def boundedMultiIdx (d N : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin d ↦ Finset.range N).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter fun α ↦ α.degree < N

@[scoped simp]
theorem mem_boundedMultiIdx_iff {d N : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ boundedMultiIdx d N ↔ α.degree < N := by
  rw [boundedMultiIdx, Finset.mem_filter]
  refine ⟨fun h ↦ h.2,
    fun hdeg ↦ ⟨Finset.mem_map.mpr ⟨fun i ↦ α i, ?_, Finsupp.ext fun _ ↦ rfl⟩, hdeg⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hle : α i ≤ α.degree := by
    by_cases hi : i ∈ α.support
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  exact lt_of_le_of_lt hle hdeg

private theorem finsupp_degree_fin {n : ℕ} (γ : Fin n →₀ ℕ) :
    γ.degree = ∑ i : Fin n, γ i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)

/-- Stars-and-bars dimension formula `#(boundedMultiIdx d (m + 1)) = \binom{d + m}{d}` for the
space of divided-jet coordinates of total degree at most `m` in `d` variables. -/
theorem card_boundedMultiIdx_succ (d m : ℕ) :
    (boundedMultiIdx d (m + 1)).card = (d + m).choose d := by
  induction d generalizing m with
  | zero =>
    have heq : boundedMultiIdx 0 (m + 1) = {0} := Finset.ext fun α ↦ by
      rw [mem_boundedMultiIdx_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ Finsupp.ext fun i ↦ IsEmpty.elim inferInstance i, fun h ↦ by simp [h]⟩
    rw [heq, Finset.card_singleton, Nat.choose_zero_right]
  | succ d ih =>
    let S := (Finset.range (m + 1)).sigma fun k ↦ boundedMultiIdx d (m - k + 1)
    have hbij : (boundedMultiIdx (d + 1) (m + 1)).card = S.card := by
      refine Finset.card_bij
        (fun α _ ↦ ⟨α 0, Finsupp.equivFunOnFinite.symm fun j ↦ α j.succ⟩) ?_ ?_ ?_
      · intro α hα
        rw [mem_boundedMultiIdx_iff] at hα
        rw [Finset.mem_sigma, Finset.mem_range, mem_boundedMultiIdx_iff]
        dsimp only
        have hdeg : α.degree = α 0 +
            (Finsupp.equivFunOnFinite.symm fun j : Fin d ↦ α j.succ).degree := by
          rw [finsupp_degree_fin α, finsupp_degree_fin, Fin.sum_univ_succ]
          rfl
        omega
      · intro α₁ _ α₂ _ heq
        rcases Sigma.mk.inj_iff.mp heq with ⟨h0, htail⟩
        have ht := eq_of_heq htail
        exact Finsupp.ext fun i ↦ Fin.cases h0 (fun j ↦ congrArg (fun f : Fin d →₀ ℕ ↦ f j) ht) i
      · intro ⟨k, β⟩ hmem
        rw [Finset.mem_sigma, Finset.mem_range, mem_boundedMultiIdx_iff] at hmem
        dsimp only at hmem
        let α : Fin (d + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.cons k fun j ↦ β j)
        refine ⟨α, ?_, Sigma.ext (by simp [α]) (heq_of_eq (Finsupp.ext fun j ↦ by simp [α]))⟩
        rw [mem_boundedMultiIdx_iff]
        have hsum_α : α.degree = k + β.degree := by
          rw [finsupp_degree_fin α, finsupp_degree_fin β, Fin.sum_univ_succ]
          simp [α]
        omega
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl fun k _ ↦ ih (m - k), ← Finset.sum_flip]
    have hflip : (∑ j ∈ Finset.range (m + 1), (d + (m - (m - j))).choose d) =
        ∑ j ∈ Finset.range (m + 1), (j + d).choose d :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [show d + (m - (m - j)) = j + d by omega]
    rw [hflip, Nat.sum_range_add_choose, show m + d + 1 = d + 1 + m by omega]

/-- Guarded binomial rank formula `#(boundedMultiIdx d N) = \binom{d + N - 1}{d}` for positive
filtration order `1 ≤ N`. -/
theorem card_boundedMultiIdx (d N : ℕ) (hN : 1 ≤ N) :
    (boundedMultiIdx d N).card = (d + (N - 1)).choose d := by
  have hN' : N = (N - 1) + 1 := by omega
  conv_lhs => rw [hN']
  exact card_boundedMultiIdx_succ d (N - 1)

/-- Canonical `R`-linear projection extracting divided-jet evaluations of order `< N` on
`MvPowerSeries (Fin d) R`. -/
noncomputable def dividedJetTruncMap (d N : ℕ) (R : Type v) [CommRing R] :
    MvPowerSeries (Fin d) R →ₗ[R] (boundedMultiIdx d N → R) where
  toFun f α := dividedJetOrigin R α.1 f
  map_add' f g := funext fun _ ↦ map_add _ f g
  map_smul' r f := funext fun _ ↦ map_smul _ r f

/-- Canonical `R`-linear isomorphism between the `N`-th Serre-Tate divided-jet quotient
`MvPowerSeries (Fin d) R ⧸ dividedJetIdeal (Fin d) R N` and `boundedMultiIdx d N → R`. -/
noncomputable def dividedJetQuotEquiv (d N : ℕ) (R : Type v) [CommRing R] :
    (MvPowerSeries (Fin d) R ⧸ dividedJetIdeal (Fin d) R N) ≃ₗ[R]
      (boundedMultiIdx d N → R) := by
  have hker : (dividedJetIdeal (Fin d) R N).restrictScalars R =
      LinearMap.ker (dividedJetTruncMap d N R) := by
    ext f
    simp only [Submodule.restrictScalars_mem, mem_dividedJetIdeal_iff, LinearMap.mem_ker,
      funext_iff, Pi.zero_apply]
    exact ⟨fun hf α ↦ hf α.1 (mem_boundedMultiIdx_iff.mp α.2),
      fun hf α hα ↦ hf ⟨α, mem_boundedMultiIdx_iff.mpr hα⟩⟩
  have hsurj : Function.Surjective (dividedJetTruncMap d N R) := fun v ↦ by
    classical
    let g : MvPowerSeries (Fin d) R :=
      fun α ↦ if h : α ∈ boundedMultiIdx d N then v ⟨α, h⟩ else 0
    refine ⟨g, funext fun ⟨α, hα⟩ ↦ ?_⟩
    change dividedJetOrigin R α g = v ⟨α, hα⟩
    rw [dividedJetOrigin_eq_coeff, MvPowerSeries.coeff_apply]
    change (if h : α ∈ boundedMultiIdx d N then v ⟨α, hα⟩ else 0) = v ⟨α, hα⟩
    split_ifs
    rfl
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    (LinearMap.quotKerEquivOfSurjective (dividedJetTruncMap d N R) hsurj)

/-! ### Invariant Logarithmic Derivations, Stirling Expansions, and Newton-Mahler Inversion -/

private theorem nat_choose_deriv_rec (n k : ℕ) :
    k * n.choose k + (k + 1) * n.choose (k + 1) = n * n.choose k := by
  induction n generalizing k with
  | zero => cases k with | zero => simp | succ _ => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ n k, Nat.choose_succ_succ n (k + 1)]
      linarith [ih k, ih (k + 1)]

/-- Univariate invariant Serre-Tate logarithmic derivation `D = (1 + X) d/dX` on
`PowerSeries R`. -/
noncomputable def univSerreTateDeriv (R : Type v) [CommRing R] :
    Derivation R (PowerSeries R) (PowerSeries R) :=
  (1 + (PowerSeries.X : PowerSeries R)) • PowerSeries.derivative

@[scoped simp]
theorem coeff_univSerreTateDeriv {R : Type v} [CommRing R] (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (univSerreTateDeriv R f) =
      (m : R) * PowerSeries.coeff m f + (m + 1 : R) * PowerSeries.coeff (m + 1) f := by
  change PowerSeries.coeff m ((1 + PowerSeries.X) * PowerSeries.derivative f) = _
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative]
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    simp [mul_comm]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- Iterated univariate Serre-Tate differential jet evaluation `(D^k f)(0)` at the origin,
packaged as an `R`-linear functional on `PowerSeries R`. -/
noncomputable def univDerivOrigin (R : Type v) [CommRing R] (k : ℕ) :
    PowerSeries R →ₗ[R] R :=
  (PowerSeries.coeff 0).comp (((univSerreTateDeriv R).toLinearMap) ^ k)

@[scoped simp]
theorem univDerivOrigin_zero {R : Type v} [CommRing R] (f : PowerSeries R) :
    univDerivOrigin R 0 f = PowerSeries.constantCoeff f :=
  PowerSeries.coeff_zero_eq_constantCoeff_apply f

theorem univDerivOrigin_succ {R : Type v} [CommRing R] (k : ℕ) (f : PowerSeries R) :
    univDerivOrigin R (k + 1) f = univDerivOrigin R k (univSerreTateDeriv R f) := by
  unfold univDerivOrigin
  rw [pow_succ, LinearMap.comp_apply, LinearMap.comp_apply]
  rfl

private theorem coeff_iter_univSerreTateDeriv_monomial {R : Type v} [CommRing R] (k j : ℕ) :
    univDerivOrigin R k ((PowerSeries.X : PowerSeries R) ^ j) =
      (Nat.stirlingSecond k j * j.factorial : R) := by
  induction k generalizing j with
  | zero =>
    rw [univDerivOrigin_zero]
    cases j with | zero => simp | succ _ => simp
  | succ k ih =>
    rw [univDerivOrigin_succ]
    cases j with
    | zero =>
      rw [pow_zero, Derivation.map_one_eq_zero (univSerreTateDeriv R), map_zero]
      simp
    | succ j =>
      have hd : univSerreTateDeriv R ((PowerSeries.X : PowerSeries R) ^ (j + 1)) =
          ((j + 1 : ℕ) : R) • ((PowerSeries.X : PowerSeries R) ^ j +
            (PowerSeries.X : PowerSeries R) ^ (j + 1)) := PowerSeries.ext fun n ↦ by
        rw [coeff_univSerreTateDeriv, map_smul, map_add, smul_eq_mul,
          PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
        by_cases hnj : n = j
        · simp [hnj]
        · by_cases hnj1 : n = j + 1
          · simp [hnj1]
          · rw [ite_eq_right hnj1, ite_eq_right (by omega), ite_eq_right hnj]
            ring
      rw [hd, map_smul, map_add, smul_eq_mul, ih j, ih (j + 1),
        Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast
      ring

private theorem iter_univSerreTateDeriv_vanish_low {R : Type v} [CommRing R] :
    ∀ (k : ℕ) (g : PowerSeries R), (∀ j ≤ k, PowerSeries.coeff j g = 0) →
      univDerivOrigin R k g = 0
  | 0, g, hg => by
    rw [univDerivOrigin_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hg 0 (Nat.le_refl 0)
  | k + 1, g, hg => by
    rw [univDerivOrigin_succ]
    refine iter_univSerreTateDeriv_vanish_low k (univSerreTateDeriv R g) fun j hj ↦ ?_
    rw [coeff_univSerreTateDeriv, hg j (Nat.le_succ_of_le hj), hg (j + 1) (Nat.succ_le_succ hj)]
    ring

/-- Stirling number transition formula expressing the `k`-th invariant differential jet
`(D^k f)(0)` as `\sum_{j = 0}^k S(k, j) j! c_j` in terms of divided-jet coefficients `c_j`. -/
theorem univDerivOrigin_eq_stirling_sum {R : Type v} [CommRing R]
    (k : ℕ) (f : PowerSeries R) :
    univDerivOrigin R k f =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.stirlingSecond k j * j.factorial : R) * PowerSeries.coeff j f := by
  let ftrunc : PowerSeries R :=
    ∑ j ∈ Finset.range (k + 1), PowerSeries.C (PowerSeries.coeff j f) * PowerSeries.X ^ j
  have hdiff : ∀ j ≤ k, PowerSeries.coeff j (f - ftrunc) = 0 := fun j hj ↦ by
    rw [map_sub, map_sum, Finset.sum_eq_single j]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one, sub_self]
    · intro i _ hij
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hij.symm, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  have hz := iter_univSerreTateDeriv_vanish_low k (f - ftrunc) hdiff
  rw [map_sub] at hz
  rw [sub_eq_zero.mp hz, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← PowerSeries.smul_eq_C_mul, map_smul, smul_eq_mul,
    coeff_iter_univSerreTateDeriv_monomial, mul_comm]

/-- Univariate Mahler-binomial evaluation `\mu_f(x) = \sum_{j = 0}^x \binom{x}{j} c_j` of a
formal Serre-Tate series `f : PowerSeries R` at `x : ℕ`. -/
noncomputable def univMahlerEval (R : Type v) [CommRing R] (f : PowerSeries R) (x : ℕ) : R :=
  ∑ j ∈ Finset.range (x + 1), (x.choose j : R) * PowerSeries.coeff j f

@[scoped simp]
theorem univMahlerEval_zero {R : Type v} [CommRing R] (f : PowerSeries R) :
    univMahlerEval R f 0 = PowerSeries.constantCoeff f := by
  simp [univMahlerEval, PowerSeries.coeff_zero_eq_constantCoeff]

private theorem alternating_antidiagonal_choose_sum {R : Type v} [CommRing R] (m : ℕ) :
    (∑ ab ∈ Finset.antidiagonal m, (-1 : R) ^ ab.2 * (m.choose ab.1 : R)) =
      if m = 0 then 1 else 0 := by
  have hsum := Commute.add_pow' (Commute.all (1 : R) (-1 : R)) m
  rw [add_neg_cancel] at hsum
  cases m with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    rw [zero_pow (Nat.succ_ne_zero m)] at hsum
    rw [hsum]
    exact Finset.sum_congr rfl fun ab _ ↦ by rw [one_pow, one_mul, nsmul_eq_mul, mul_comm]

/-- Newton-Mahler finite-difference inversion recovering the `n`-th divided-jet coefficient
`c_n` of `f : PowerSeries R` from its Mahler-binomial evaluations `\mu_f(k)` for `0 ≤ k ≤ n`. -/
theorem univNewtonMahler_inversion {R : Type v} [CommRing R]
    (f : PowerSeries R) (n : ℕ) :
    (∑ kl ∈ Finset.antidiagonal n,
        (-1 : R) ^ kl.2 * (n.choose kl.1 : R) * univMahlerEval R f kl.1) =
      PowerSeries.coeff n f := by
  have hexpand : ∀ kl ∈ Finset.antidiagonal n,
      (-1 : R) ^ kl.2 * (n.choose kl.1 : R) * univMahlerEval R f kl.1 =
        ∑ j ∈ Finset.range (n + 1),
          ((-1 : R) ^ kl.2 * (n.choose kl.1 : R) * (kl.1.choose j : R)) *
            PowerSeries.coeff j f := fun kl hkl ↦ by
    rw [Finset.mem_antidiagonal] at hkl
    unfold univMahlerEval
    have hext : (∑ j ∈ Finset.range (kl.1 + 1), (kl.1.choose j : R) * PowerSeries.coeff j f) =
        ∑ j ∈ Finset.range (n + 1), (kl.1.choose j : R) * PowerSeries.coeff j f := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjnot ↦ ?_
      rw [Finset.mem_range] at hjnot
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    rw [hext, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (∑ kl ∈ Finset.antidiagonal n,
          ((-1 : R) ^ kl.2 * (n.choose kl.1 : R) * (kl.1.choose j : R)) *
            PowerSeries.coeff j f) =
        if j = n then PowerSeries.coeff n f else 0 := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_mul]
    have hinner : (∑ kl ∈ Finset.antidiagonal n,
          (-1 : R) ^ kl.2 * (n.choose kl.1 : R) * (kl.1.choose j : R)) =
        (n.choose j : R) * ∑ ab ∈ Finset.antidiagonal (n - j),
          (-1 : R) ^ ab.2 * ((n - j).choose ab.1 : R) := by
      rw [Finset.mul_sum]
      have hfilt : (∑ kl ∈ Finset.antidiagonal n,
            (-1 : R) ^ kl.2 * (n.choose kl.1 : R) * (kl.1.choose j : R)) =
          ∑ kl ∈ (Finset.antidiagonal n).filter (fun kl ↦ j ≤ kl.1),
            (-1 : R) ^ kl.2 * (n.choose kl.1 : R) * (kl.1.choose j : R) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun kl hkl hnot ↦ ?_
        have hlt : kl.1 < j := Nat.lt_of_not_ge fun hge ↦ hnot (Finset.mem_filter.mpr ⟨hkl, hge⟩)
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
      rw [hfilt]
      refine Finset.sum_bij (fun kl _ ↦ (kl.1 - j, kl.2))
        (fun kl hkl ↦ by
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hkl
          exact Finset.mem_antidiagonal.mpr (by omega))
        (fun kl₁ hkl₁ kl₂ hkl₂ heq ↦ by
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hkl₁ hkl₂
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          exact Prod.ext (by omega) h2)
        (fun ab hab ↦ ⟨(ab.1 + j, ab.2), by
          rw [Finset.mem_antidiagonal] at hab
          exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by omega⟩,
          Prod.ext (by simp) rfl⟩)
        (fun kl hkl ↦ by
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hkl
          have hcast := congrArg (Nat.cast (R := R))
            (Nat.choose_mul (n := n) (k := kl.1) (s := j) hkl.2)
          push_cast at hcast
          linear_combination (-1 : R) ^ kl.2 * hcast)
    rw [hinner, alternating_antidiagonal_choose_sum]
    by_cases hjn : j = n
    · simp [hjn]
    · rw [ite_eq_right (by omega), ite_eq_right hjn, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  simp

/-- Multivariate Serre-Tate derivation `D_s = (1 + u_s) ∂_{u_s}` on `MvPowerSeries σ R`. -/
noncomputable def serreTateDeriv {σ : Type u} (R : Type v) [CommRing R] (s : σ) :
    Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  (1 + (MvPowerSeries.X s : MvPowerSeries σ R)) • MvPowerSeries.pderiv s

@[scoped simp]
theorem coeff_serreTateDeriv {σ : Type u} {R : Type v} [CommRing R]
    (s : σ) (f : MvPowerSeries σ R) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (serreTateDeriv R s f) = (β s : R) * MvPowerSeries.coeff β f +
      (β s + 1 : R) * MvPowerSeries.coeff (β + Finsupp.single s 1) f := by
  classical
  change MvPowerSeries.coeff β
    ((1 + (MvPowerSeries.X s : MvPowerSeries σ R)) * MvPowerSeries.pderiv s f) = _
  rw [add_mul, one_mul, map_add, MvPowerSeries.coeff_pderiv]
  by_cases hβ : β s = 0
  · have hzero : MvPowerSeries.coeff β (MvPowerSeries.X s * MvPowerSeries.pderiv s f) = 0 := by
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      rw [Finset.mem_antidiagonal] at hpq
      have hp1 : pq.1 ≠ Finsupp.single s 1 := fun heq ↦ by
        have hs : pq.1 s + pq.2 s = β s := by rw [← Finsupp.add_apply, hpq]
        rw [heq, Finsupp.single_eq_same, hβ] at hs
        omega
      rw [MvPowerSeries.coeff_X, ite_eq_right hp1, zero_mul]
    rw [hzero, hβ]
    simp [mul_comm]
  · have hle : Finsupp.single s 1 ≤ β := fun t ↦ by
      by_cases hts : t = s
      · subst hts
        rw [Finsupp.single_eq_same]
        exact Nat.pos_of_ne_zero hβ
      · simp [Finsupp.single_eq_of_ne hts]
    have hterm : MvPowerSeries.coeff β (MvPowerSeries.X s * MvPowerSeries.pderiv s f) =
        (β s : R) * MvPowerSeries.coeff β f := by
      rw [MvPowerSeries.coeff_mul,
        Finset.sum_eq_single (Finsupp.single s 1, β - Finsupp.single s 1)]
      · rw [MvPowerSeries.coeff_X, ite_eq_left rfl, one_mul, MvPowerSeries.coeff_pderiv]
        dsimp only
        rw [tsub_add_cancel_of_le hle]
        have hval : ((β - Finsupp.single s 1 : σ →₀ ℕ) s) + 1 = β s := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hβ)
        have hvalR : (((β - Finsupp.single s 1 : σ →₀ ℕ) s : R) + 1) = (β s : R) := by
          have hc := congrArg (Nat.cast (R := R)) hval
          push_cast at hc
          exact hc
        rw [hvalR, mul_comm]
      · intro pq hpq hne
        rw [Finset.mem_antidiagonal] at hpq
        have hp1 : pq.1 ≠ Finsupp.single s 1 := fun heq ↦ hne <| Prod.ext heq <|
          Finsupp.ext fun t ↦ by
            have ht : pq.1 t + pq.2 t = β t := by rw [← Finsupp.add_apply, hpq]
            rw [heq] at ht
            rw [Finsupp.tsub_apply]
            omega
        rw [MvPowerSeries.coeff_X, ite_eq_right hp1, zero_mul]
      · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle)) hnot
    rw [hterm]
    ring

/-- Commutativity `[D_s, D_t] = 0` of invariant Serre-Tate derivations on `MvPowerSeries σ R`. -/
theorem serreTateDeriv_comm {σ : Type u} {R : Type v} [CommRing R]
    (s t : σ) (f : MvPowerSeries σ R) :
    serreTateDeriv R s (serreTateDeriv R t f) = serreTateDeriv R t (serreTateDeriv R s f) := by
  by_cases hst : s = t
  · exact hst ▸ rfl
  · ext β
    simp only [coeff_serreTateDeriv]
    have h1 : ((β + Finsupp.single s 1 : σ →₀ ℕ) t) = β t := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hst), add_zero]
    have h2 : ((β + Finsupp.single t 1 : σ →₀ ℕ) s) = β s := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hst, add_zero]
    rw [h1, h2, show β + Finsupp.single s 1 + Finsupp.single t 1 =
      β + Finsupp.single t 1 + Finsupp.single s 1 by abel]
    ring

/-- Eigenfunction action `D_s ((1 + u)^x) = x_s * (1 + u)^x` of an invariant Serre-Tate
derivation on a formal unipotent character. -/
theorem serreTateDeriv_unipotentChar {σ : Type u} {R : Type v} [CommRing R]
    (s : σ) (x : σ → ℕ) :
    serreTateDeriv R s (unipotentChar R x) = (x s : R) • unipotentChar R x := by
  classical
  ext β
  rw [coeff_serreTateDeriv, map_smul, coeff_unipotentChar, coeff_unipotentChar, smul_eq_mul]
  let U : Finset σ := (β.support ∪ (β + Finsupp.single s 1).support).erase s
  have hsub1 : β.support ⊆ insert s U := fun t ht ↦ by
    by_cases hts : t = s
    · exact hts ▸ Finset.mem_insert_self s U
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hts, Finset.mem_union_left _ ht⟩)
  have hsub2 : (β + Finsupp.single s 1).support ⊆ insert s U := fun t ht ↦ by
    by_cases hts : t = s
    · exact hts ▸ Finset.mem_insert_self s U
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hts, Finset.mem_union_right _ ht⟩)
  have hsU : s ∉ U := Finset.notMem_erase s _
  have hz : ∀ t ∈ insert s U, (x t).choose 0 = 1 := fun _ _ ↦ Nat.choose_zero_right _
  rw [multiBinom, multiBinom, Finsupp.prod_of_support_subset β (s := insert s U) hsub1 _ hz,
    Finsupp.prod_of_support_subset (β + Finsupp.single s 1) (s := insert s U) hsub2 _ hz,
    Finset.prod_insert hsU, Finset.prod_insert hsU]
  have hrest : (∏ t ∈ U, (x t).choose (((β + Finsupp.single s 1 : σ →₀ ℕ) t))) =
      ∏ t ∈ U, (x t).choose (β t) :=
    Finset.prod_congr rfl fun t ht ↦ by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp ht).1, add_zero]
  rw [hrest, show ((β + Finsupp.single s 1 : σ →₀ ℕ) s) = β s + 1 by simp]
  push_cast
  have hrec := congrArg (Nat.cast (R := R)) (nat_choose_deriv_rec (x s) (β s))
  push_cast at hrec
  linear_combination (∏ t ∈ U, ((x t).choose (β t) : R)) * hrec

/-- Commutation of linear endomorphisms induced by `serreTateDeriv`. -/
theorem serreTateDeriv_end_comm {σ : Type u} (R : Type v) [CommRing R] (s t : σ) :
    Commute ((serreTateDeriv R s).toLinearMap) ((serreTateDeriv R t).toLinearMap) :=
  LinearMap.ext fun f ↦ serreTateDeriv_comm s t f

/-- Multi-index Serre-Tate operator `D^α = \prod_s D_s^{\alpha_s}` on `MvPowerSeries σ R`. -/
noncomputable def serreTateJetOp {σ : Type u} (R : Type v) [CommRing R] (α : σ →₀ ℕ) :
    MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
  α.support.noncommProd (fun s ↦ (serreTateDeriv R s).toLinearMap ^ (α s))
    (fun s _ t _ _ ↦ (serreTateDeriv_end_comm R s t).pow_pow (α s) (α t))

/-- Multi-index invariant differential jet evaluation `(D^α f)(0)` at the Serre-Tate origin. -/
noncomputable def serreTateJetOrigin {σ : Type u} (R : Type v) [CommRing R] (α : σ →₀ ℕ) :
    MvPowerSeries σ R →ₗ[R] R :=
  (MvPowerSeries.coeff (0 : σ →₀ ℕ)).comp (serreTateJetOp R α)

/-- Multi-index monomial power `x^α = \prod_s (x_s)^{\alpha_s}` for `x : σ → ℕ` and `α : σ →₀ ℕ`. -/
def multiPow {σ : Type u} (x : σ → ℕ) (α : σ →₀ ℕ) : ℕ :=
  α.prod fun s k ↦ (x s) ^ k

@[scoped simp]
theorem multiPow_zero {σ : Type u} (x : σ → ℕ) : multiPow x 0 = 1 := Finsupp.prod_zero_index

/-- Action `D^α ((1 + u)^x) = x^α • (1 + u)^x` of the multi-index Serre-Tate differential
operator on a formal unipotent character. -/
theorem serreTateJetOp_unipotentChar {σ : Type u} {R : Type v} [CommRing R]
    (α : σ →₀ ℕ) (x : σ → ℕ) :
    serreTateJetOp R α (unipotentChar R x) = (multiPow x α : R) • unipotentChar R x := by
  classical
  let L : σ → Module.End R (MvPowerSeries σ R) := fun s ↦ (serreTateDeriv R s).toLinearMap
  have hpow : ∀ (s : σ) (k : ℕ), ((L s ^ k) (unipotentChar R x)) =
      (((x s) ^ k : ℕ) : R) • unipotentChar R x := fun s k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change L s ((L s ^ k) (unipotentChar R x)) = _
      rw [ih, map_smul]
      change (((x s) ^ k : ℕ) : R) • (serreTateDeriv R s (unipotentChar R x)) = _
      rw [serreTateDeriv_unipotentChar, smul_smul, pow_succ']
      push_cast
      rw [mul_comm]
  have hfin : ∀ (S : Finset σ) (hcomm : (S : Set σ).Pairwise
        (Function.onFun Commute fun s ↦ L s ^ (α s))),
      (S.noncommProd (fun s ↦ L s ^ (α s)) hcomm) (unipotentChar R x) =
        (∏ s ∈ S, (x s) ^ (α s) : R) • unipotentChar R x := fun S ↦ by
    induction S using Finset.induction with
    | empty =>
      intro _
      simp
    | insert a U ha ih =>
      intro hcomm
      have hcommU := hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a U))
      rw [Finset.noncommProd_insert_of_notMem U a (fun s ↦ L s ^ (α s)) hcomm ha]
      change (L a ^ (α a)) ((U.noncommProd (fun s ↦ L s ^ (α s)) hcommU) (unipotentChar R x)) = _
      rw [ih hcommU, map_smul, hpow, smul_smul, Finset.prod_insert ha]
      push_cast
      rw [mul_comm]
  unfold serreTateJetOp multiPow
  rw [Finsupp.prod]
  push_cast
  exact hfin α.support (fun s _ t _ _ ↦ (serreTateDeriv_end_comm R s t).pow_pow (α s) (α t))

/-- Origin evaluation `(D^α ((1 + u)^x))(0) = x^α` of a multi-index Serre-Tate differential
operator on a formal unipotent character. -/
@[scoped simp]
theorem serreTateJetOrigin_unipotentChar {σ : Type u} {R : Type v} [CommRing R]
    (α : σ →₀ ℕ) (x : σ → ℕ) :
    serreTateJetOrigin R α (unipotentChar R x) = (multiPow x α : R) := by
  unfold serreTateJetOrigin
  rw [LinearMap.comp_apply, serreTateJetOp_unipotentChar, map_smul, coeff_unipotentChar,
    multiBinom_zero, Nat.cast_one, smul_eq_mul, mul_one]

/-! ### Twisted Kummer Congruence Equivalence and Clausen-Kummer Binomial Congruences -/

/-- Evaluation `\mathrm{ev}_a(x) = \sum_α a_α \binom{x}{α}` of a finitely supported
Mahler-binomial test combination `a : (σ →₀ ℕ) →₀ R` at an exponent profile `x : σ → ℕ`. -/
def mahlerPolyEval {σ : Type u} {R : Type v} [CommRing R]
    (a : (σ →₀ ℕ) →₀ R) (x : σ → ℕ) : R :=
  a.sum fun α c ↦ c * (multiBinom x α : R)

@[scoped simp]
theorem mahlerPolyEval_single {σ : Type u} {R : Type v} [CommRing R]
    (α : σ →₀ ℕ) (c : R) (x : σ → ℕ) :
    mahlerPolyEval (Finsupp.single α c) x = c * (multiBinom x α : R) := by
  unfold mahlerPolyEval
  exact Finsupp.sum_single_index (by simp)

/-- Divided-jet Mahler-Amice linear pairing `\langle f, a \rangle = \sum_α a_α (Δ^α f)(0)`
between a formal Serre-Tate series `f` and a Mahler test polynomial `a`. -/
noncomputable def mahlerJetPairing {σ : Type u} {R : Type v} [CommRing R]
    (f : MvPowerSeries σ R) (a : (σ →₀ ℕ) →₀ R) : R :=
  a.sum fun α c ↦ c * dividedJetOrigin R α f

@[scoped simp]
theorem mahlerJetPairing_single {σ : Type u} {R : Type v} [CommRing R]
    (f : MvPowerSeries σ R) (α : σ →₀ ℕ) (c : R) :
    mahlerJetPairing f (Finsupp.single α c) = c * dividedJetOrigin R α f := by
  unfold mahlerJetPairing
  exact Finsupp.sum_single_index (by simp)

private theorem multiBinom_eq_zero_of_not_le {σ : Type u} {α β : σ →₀ ℕ} (h : ¬ β ≤ α) :
    multiBinom (fun s ↦ α s) β = 0 := by
  have hex : ∃ s, α s < β s := by
    by_contra hall
    push Not at hall
    exact h hall
  rcases hex with ⟨s, hs⟩
  rw [multiBinom, Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by omega)) (Nat.choose_eq_zero_of_lt hs)

private theorem degree_lt_of_le_of_ne {σ : Type u} {β α : σ →₀ ℕ}
    (hle : β ≤ α) (hne : β ≠ α) : β.degree < α.degree := by
  classical
  have hex : ∃ s, β s < α s := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext fun s ↦ le_antisymm (hle s) (hall s))
  rcases hex with ⟨s₀, hs₀⟩
  have hsub : β.support ⊆ α.support := fun t ht ↦
    Finsupp.mem_support_iff.mpr (Nat.ne_zero_of_lt (lt_of_lt_of_le
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht)) (hle t)))
  rw [Finsupp.degree_apply, Finsupp.degree_apply]
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub)
    (Finset.sum_lt_sum (fun t _ ↦ hle t) ⟨s₀, Finsupp.mem_support_iff.mpr (by omega), hs₀⟩)

private theorem mahlerPolyEval_diag_decomp {σ : Type u} [DecidableEq σ]
    {R : Type v} [CommRing R] (a : (σ →₀ ℕ) →₀ R) (α : σ →₀ ℕ) :
    a α = mahlerPolyEval a (fun s ↦ α s) -
      ∑ β ∈ a.support.filter (fun β ↦ β ≤ α ∧ β ≠ α),
        a β * (multiBinom (fun s ↦ α s) β : R) := by
  rw [mahlerPolyEval, Finsupp.sum]
  have hins : (∑ β ∈ a.support, a β * (multiBinom (fun s ↦ α s) β : R)) =
      ∑ β ∈ insert α a.support, a β * (multiBinom (fun s ↦ α s) β : R) :=
    Finset.sum_subset (Finset.subset_insert _ _) fun β _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
  rw [hins, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self α _),
    multiBinom_self, Nat.cast_one, mul_one, Finset.erase_insert_eq_erase]
  have hfilt : (∑ β ∈ a.support.erase α, a β * (multiBinom (fun s ↦ α s) β : R)) =
      ∑ β ∈ a.support.filter (fun β ↦ β ≤ α ∧ β ≠ α),
        a β * (multiBinom (fun s ↦ α s) β : R) := by
    symm
    refine Finset.sum_subset (fun β hβ ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_filter.mp hβ).2.2, (Finset.mem_filter.mp hβ).1⟩) (fun β hβ hnot ↦ ?_)
    rw [Finset.mem_erase] at hβ
    have hnotle : ¬ β ≤ α := fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hβ.2, hle, hβ.1⟩)
    rw [multiBinom_eq_zero_of_not_le hnotle, Nat.cast_zero, mul_zero]
  rw [hfilt]
  ring

/-- Upper-unitriangular invertibility of the multi-index Mahler-binomial basis modulo an ideal
`I` on the coordinate box `{0, ..., N}^d`: `P_a(x) ∈ I` for all `x ∈ {0, ..., N}^d` if and only
if every Mahler coefficient `a_α` lies in `I`. -/
theorem mahlerPolyEval_mem_ideal_box_iff {d N : ℕ} {R : Type v} [CommRing R]
    (I : Ideal R) (a : (Fin d →₀ ℕ) →₀ R) (hsupp : ∀ α ∈ a.support, ∀ i : Fin d, α i ≤ N) :
    (∀ x : Fin d → ℕ, (∀ i : Fin d, x i ≤ N) → mahlerPolyEval a x ∈ I) ↔
      ∀ α : Fin d →₀ ℕ, a α ∈ I := by
  refine ⟨fun hev ↦ ?_, fun hcoeff x _ ↦ ?_⟩
  · have hdeg : ∀ (m : ℕ) (α : Fin d →₀ ℕ), α.degree = m → a α ∈ I := fun m ↦ by
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro α rfl
        by_cases hα : α ∈ a.support
        · rw [mahlerPolyEval_diag_decomp a α]
          refine I.sub_mem (hev (fun i ↦ α i) (hsupp α hα)) (I.sum_mem fun β hβ ↦ ?_)
          rw [Finset.mem_filter] at hβ
          exact I.mul_mem_right _ (ih β.degree (degree_lt_of_le_of_ne hβ.2.1 hβ.2.2) β rfl)
        · exact Finsupp.notMem_support_iff.mp hα ▸ I.zero_mem
    exact fun α ↦ hdeg α.degree α rfl
  · rw [mahlerPolyEval, Finsupp.sum]
    exact I.sum_mem fun α _ ↦ I.mul_mem_right _ (hcoeff α)

/-- Abstract Kummer congruence equivalence theorem (Katz, Eischen): for an `R`-submodule `M`
of `K` (such as the integral image of `R` or an ideal `I · R`), two formal Serre-Tate series
`f, g : MvPowerSeries σ K` satisfy `(Δ^α (f - g))(0) ∈ M` for all `|α| ≤ N` if and only if every
`R`-integral Mahler test polynomial `a` of degree `≤ N` pairs with `f - g` into `M`. -/
theorem kummer_congruence_submodule_iff {σ : Type u} {R : Type*} {K : Type v}
    [CommRing R] [CommRing K] [Algebra R K] (M : Submodule R K) (N : ℕ)
    (f g : MvPowerSeries σ K) :
    (∀ α : σ →₀ ℕ, α.degree ≤ N → dividedJetOrigin K α (f - g) ∈ M) ↔
      ∀ a : (σ →₀ ℕ) →₀ K, (∀ α ∈ a.support, α.degree ≤ N) →
        (∀ x : σ → ℕ, mahlerPolyEval a x ∈ (algebraMap R K).range) →
          mahlerJetPairing (f - g) a ∈ M := by
  classical
  let A₀ : Subring K := (algebraMap R K).range
  refine ⟨fun hjet a hdeg hev ↦ ?_, fun hpair α hα ↦ ?_⟩
  · have ha_mem : ∀ (m : ℕ) (α : σ →₀ ℕ), α.degree = m → a α ∈ A₀ := fun m ↦ by
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro α rfl
        rw [mahlerPolyEval_diag_decomp a α]
        refine A₀.sub_mem (hev fun s ↦ α s) (A₀.sum_mem fun β hβ ↦ ?_)
        rw [Finset.mem_filter] at hβ
        exact A₀.mul_mem
          (ih β.degree (degree_lt_of_le_of_ne hβ.2.1 hβ.2.2) β rfl) (natCast_mem A₀ _)
    rw [mahlerJetPairing, Finsupp.sum]
    refine M.sum_mem fun α hα ↦ ?_
    rcases ha_mem α.degree α rfl with ⟨r, hr⟩
    rw [← hr, ← Algebra.smul_def]
    exact M.smul_mem r (hjet α (hdeg α hα))
  · let a : (σ →₀ ℕ) →₀ K := Finsupp.single α 1
    have hsupp : ∀ β ∈ a.support, β.degree ≤ N := fun β hβ ↦ by
      have hβα : β = α := by
        by_contra hne
        exact Finsupp.notMem_support_iff.mpr (Finsupp.single_eq_of_ne hne) hβ
      rwa [hβα]
    have hev : ∀ x : σ → ℕ, mahlerPolyEval a x ∈ (algebraMap R K).range := fun x ↦ by
      rw [mahlerPolyEval_single, one_mul]
      exact ⟨multiBinom x α, map_natCast (algebraMap R K) (multiBinom x α)⟩
    have hp := hpair a hsupp hev
    rwa [mahlerJetPairing_single, one_mul] at hp

private theorem one_add_pX_pow_primePow_sub_one_dvd {R : Type v} [CommRing R] (p m : ℕ) :
    ((PowerSeries.C ((p : R) ^ (m + 1))) : PowerSeries R) ∣
      (1 + PowerSeries.C (p : R) * PowerSeries.X) ^ (p ^ m) - 1 := by
  induction m with
  | zero => exact ⟨PowerSeries.X, by simp⟩
  | succ m ih =>
    rcases ih with ⟨H, hH⟩
    rw [Nat.pow_succ, _root_.pow_mul, eq_add_of_sub_eq' hH, add_comm 1, add_pow,
      Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    rw [add_sub_cancel_right]
    refine Finset.dvd_sum fun k _ ↦ ?_
    cases k with
    | zero =>
      refine ⟨H, ?_⟩
      simp only [zero_add, Nat.choose_one_right, pow_succ, map_mul, map_natCast]
      ring
    | succ k =>
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m + 2 ≤ (m + 1) * (k + 2) by nlinarith)
      rw [mul_pow, ← map_pow, ← pow_mul, hd, pow_add ((p : R)) (m + 2) d, map_mul]
      exact ⟨PowerSeries.C ((p : R) ^ d) * H ^ (k + 2) * (p.choose (k + 2) : PowerSeries R),
        by ring⟩

/-- Clausen-Kummer `p`-adic binomial congruence: if `x ≡ y [MOD p ^ m]`, then every formal
coefficient of `(1 + p X)^x - (1 + p X)^y` in `PowerSeries R` is divisible by `p ^ (m + 1)`. -/
theorem clausen_kummer_binomial_congruence {R : Type v} [CommRing R]
    {p m x y : ℕ} (hxy : x ≡ y [MOD p ^ m]) :
    ((PowerSeries.C ((p : R) ^ (m + 1))) : PowerSeries R) ∣
      (1 + PowerSeries.C (p : R) * PowerSeries.X) ^ x -
        (1 + PowerSeries.C (p : R) * PowerSeries.X) ^ y := by
  let U : PowerSeries R := 1 + PowerSeries.C (p : R) * PowerSeries.X
  have hstep : ∀ q : ℕ, (PowerSeries.C ((p : R) ^ (m + 1))) ∣ U ^ (p ^ m * q) - 1 := fun q ↦ by
    rw [pow_mul]
    exact dvd_trans (one_add_pX_pow_primePow_sub_one_dvd p m) (sub_one_dvd_pow_sub_one _ q)
  rcases le_total y x with hyx | hxy_le
  · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hyx).mp hxy.symm
    have hx : x = y + p ^ m * q := by omega
    change PowerSeries.C ((p : R) ^ (m + 1)) ∣ U ^ x - U ^ y
    rw [hx, pow_add U, show U ^ y * U ^ (p ^ m * q) - U ^ y = U ^ y * (U ^ (p ^ m * q) - 1) by ring]
    exact dvd_mul_of_dvd_right (hstep q) (U ^ y)
  · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hxy_le).mp hxy
    have hy : y = x + p ^ m * q := by omega
    change PowerSeries.C ((p : R) ^ (m + 1)) ∣ U ^ x - U ^ y
    rw [hy, pow_add U,
      show U ^ x - U ^ x * U ^ (p ^ m * q) = -(U ^ x * (U ^ (p ^ m * q) - 1)) by ring]
    exact (dvd_mul_of_dvd_right (hstep q) (U ^ x)).neg_right

/-! ### Unitary Serre-Tate Spectral Measures, `p`-Depletion, and CM `L`-Value Stabilization -/

/-- Discrete Serre-Tate spectral measure on the formal deformation torus of unitary signature
`(a, b)`, recording a finite character support, spectral weight function, prime base `p`, and
algebraic Euler-factor twist scalar. -/
structure UnitarySerreTateMeasure (a b : ℕ) (R : Type u) [CommRing R] where
  /-- Finite set of unipotent character multi-indices supporting the spectral measure. -/
  charSupport : Finset (Fin a × Fin b →₀ ℕ)
  /-- Spectral Mahler weight assigned to each multi-index character. -/
  spectralWeight : (Fin a × Fin b →₀ ℕ) → R
  /-- Arithmetic prime base governing `p`-depletion and Kummer congruences. -/
  primeBase : ℕ
  /-- Algebraic Euler-factor twist scalar for `p`-stabilization. -/
  eulerTwist : R

/-- Structural extensionality theorem for `UnitarySerreTateMeasure`. -/
theorem UnitarySerreTateMeasure_ext {a b : ℕ} {R : Type u} [CommRing R]
    {M₁ M₂ : UnitarySerreTateMeasure a b R} (hc : M₁.charSupport = M₂.charSupport)
    (hw : M₁.spectralWeight = M₂.spectralWeight) (hp : M₁.primeBase = M₂.primeBase)
    (he : M₁.eulerTwist = M₂.eulerTwist) : M₁ = M₂ := by
  cases M₁
  cases M₂
  subst hc hw hp he
  rfl

/-- Formal Mahler-Amice series `\sum_{x \in S} w(x) (1 + u)^x` of a Serre-Tate spectral measure. -/
noncomputable def amiceSeries {a b : ℕ} {R : Type u} [CommRing R]
    (M : UnitarySerreTateMeasure a b R) : MvPowerSeries (Fin a × Fin b) R :=
  ∑ x ∈ M.charSupport, M.spectralWeight x • unipotentChar R (fun s ↦ x s)

/-- `p`-depleted Mahler-Amice series supported on characters with `¬ M.primeBase ∣ x.degree`. -/
noncomputable def pDepletedSeries {a b : ℕ} {R : Type u} [CommRing R]
    (M : UnitarySerreTateMeasure a b R) : MvPowerSeries (Fin a × Fin b) R :=
  ∑ x ∈ M.charSupport.filter (fun x ↦ ¬ M.primeBase ∣ x.degree),
    M.spectralWeight x • unipotentChar R (fun s ↦ x s)

/-- Verschiebung `p`-dilation series `\sum_{x \in S} w(x) (1 + u)^{p x}` of `M`. -/
noncomputable def verschiebungSeries {a b : ℕ} {R : Type u} [CommRing R]
    (M : UnitarySerreTateMeasure a b R) : MvPowerSeries (Fin a × Fin b) R :=
  ∑ x ∈ M.charSupport, M.spectralWeight x • unipotentChar R (fun s ↦ M.primeBase * x s)

/-- Euler `p`-stabilized series `f - \chi_p V_p(f)` interpolating `p`-stabilized CM `L`-values. -/
noncomputable def eulerSeries {a b : ℕ} {R : Type u} [CommRing R]
    (M : UnitarySerreTateMeasure a b R) : MvPowerSeries (Fin a × Fin b) R :=
  amiceSeries M - M.eulerTwist • verschiebungSeries M

/-- Admissibility predicate exercising all four data fields of `UnitarySerreTateMeasure`. -/
def IsAdmissibleMeasure {a b : ℕ} {R : Type u} [CommRing R]
    (M : UnitarySerreTateMeasure a b R) : Prop :=
  (∀ x ∈ M.charSupport, ¬ M.primeBase ∣ x.degree) ∧
    M.primeBase.Prime ∧ M.eulerTwist ≠ 0 ∧ ∃ x ∈ M.charSupport, M.spectralWeight x ≠ 0

/-- Divided-jet coefficients at the origin of the `p`-depleted Amice series lie integrally in
`R` and equal `\sum_{p \nmid |x|} w(x) \binom{x}{α}`. -/
theorem dividedJetOrigin_pDepletedSeries {a b : ℕ} {R : Type u} [CommRing R]
    (M : UnitarySerreTateMeasure a b R) (α : Fin a × Fin b →₀ ℕ) :
    dividedJetOrigin R α (pDepletedSeries M) =
      ∑ x ∈ M.charSupport.filter (fun x ↦ ¬ M.primeBase ∣ x.degree),
        M.spectralWeight x * (multiBinom (fun s ↦ x s) α : R) := by
  rw [pDepletedSeries, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, dividedJetOrigin_unipotentChar, smul_eq_mul]

/-- Cyclotomic character identity
`p f^{[p]} = p f - \sum_{r = 0}^{p - 1} \sum_x \zeta^{r |x|} w(x) (1 + u)^x`
realizing `p`-depletion via averaging over `p`-th roots of unity in an integral domain. -/
theorem pDepletedSeries_cyclotomic_sum {a b : ℕ} {R : Type u} [CommRing R] [IsDomain R]
    (M : UnitarySerreTateMeasure a b R) {ζ : R} (hζ : IsPrimitiveRoot ζ M.primeBase) :
    (M.primeBase : R) • pDepletedSeries M = (M.primeBase : R) • amiceSeries M -
      ∑ r ∈ Finset.range M.primeBase, ∑ x ∈ M.charSupport,
        (ζ ^ (r * x.degree) * M.spectralWeight x) • unipotentChar R (fun s ↦ x s) := by
  rw [Finset.sum_comm, pDepletedSeries, amiceSeries, Finset.smul_sum, Finset.smul_sum]
  have hfilt : (∑ x ∈ M.charSupport.filter (fun x ↦ ¬ M.primeBase ∣ x.degree),
        (M.primeBase : R) • (M.spectralWeight x • unipotentChar R (fun s ↦ x s))) =
      ∑ x ∈ M.charSupport, if M.primeBase ∣ x.degree then 0
        else (M.primeBase : R) • (M.spectralWeight x • unipotentChar R (fun s ↦ x s)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hdvd : M.primeBase ∣ x.degree
    · simp [hdvd]
    · simp [hdvd]
  rw [hfilt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcyc : (∑ r ∈ Finset.range M.primeBase, ζ ^ (r * x.degree)) =
      if M.primeBase ∣ x.degree then (M.primeBase : R) else 0 := by
    by_cases hdvd : M.primeBase ∣ x.degree
    · rw [ite_eq_left hdvd]
      rcases hdvd with ⟨q, hq⟩
      have hterm : ∀ r ∈ Finset.range M.primeBase, ζ ^ (r * x.degree) = 1 := fun r _ ↦ by
        rw [hq, ← mul_assoc, mul_comm r M.primeBase, mul_assoc, pow_mul, hζ.pow_eq_one, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]
    · rw [ite_eq_right hdvd]
      have hne1 : ζ ^ x.degree ≠ 1 := fun h1 ↦ hdvd (hζ.dvd_of_pow_eq_one x.degree h1)
      have hmul : (ζ ^ x.degree - 1) * (∑ r ∈ Finset.range M.primeBase, (ζ ^ x.degree) ^ r) =
          0 := by
        rw [mul_comm, geom_sum_mul, ← pow_mul, mul_comm x.degree, pow_mul, hζ.pow_eq_one,
          one_pow, sub_self]
      have hrew : (∑ r ∈ Finset.range M.primeBase, ζ ^ (r * x.degree)) =
          ∑ r ∈ Finset.range M.primeBase, (ζ ^ x.degree) ^ r :=
        Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm, pow_mul]
      rw [hrew, (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)]
  rw [← Finset.sum_smul, ← Finset.sum_mul, hcyc]
  by_cases hdvd : M.primeBase ∣ x.degree
  · simp [hdvd, smul_smul]
  · simp [hdvd]

/-- Euler-factor interpolation identity: evaluating `D^κ` on the `p`-stabilized series at the
Serre-Tate origin multiplies the algebraic moment `D^κ(f)(0)` by `(1 - \chi_p p^{|κ|})`. -/
theorem serreTateJetOrigin_eulerSeries {a b : ℕ} {R : Type u} [CommRing R]
    (M : UnitarySerreTateMeasure a b R) (κ : Fin a × Fin b →₀ ℕ) :
    serreTateJetOrigin R κ (eulerSeries M) =
      (1 - M.eulerTwist * (M.primeBase : R) ^ κ.degree) *
        serreTateJetOrigin R κ (amiceSeries M) := by
  rw [eulerSeries, amiceSeries, verschiebungSeries, map_sub, map_smul, smul_eq_mul,
    map_sum, map_sum]
  have hvert : (∑ x ∈ M.charSupport, serreTateJetOrigin R κ
        (M.spectralWeight x • unipotentChar R (fun s ↦ M.primeBase * x s))) =
      (M.primeBase : R) ^ κ.degree * ∑ x ∈ M.charSupport,
        serreTateJetOrigin R κ (M.spectralWeight x • unipotentChar R (fun s ↦ x s)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, map_smul, serreTateJetOrigin_unipotentChar, serreTateJetOrigin_unipotentChar,
      smul_eq_mul, smul_eq_mul]
    have hpow : multiPow (fun s ↦ M.primeBase * x s) κ =
        M.primeBase ^ κ.degree * multiPow (fun s ↦ x s) κ := by
      rw [multiPow, multiPow, Finsupp.prod, Finsupp.prod, Finsupp.degree_apply,
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ ↦ mul_pow M.primeBase (x s) (κ s)
    have hcast := congrArg (Nat.cast (R := R)) hpow
    push_cast at hcast
    rw [hcast]
    ring
  rw [hvert]
  ring

/-- Eigenfunction evaluation `(D^k ((1 + X)^x))(0) = x^k` for the univariate invariant
Serre-Tate derivation on `PowerSeries R`. -/
@[scoped simp]
theorem univDerivOrigin_one_add_X_pow {R : Type v} [CommRing R] (k x : ℕ) :
    univDerivOrigin R k ((1 + (PowerSeries.X : PowerSeries R)) ^ x) = (x : R) ^ k := by
  induction k with
  | zero => simp [univDerivOrigin_zero]
  | succ k ih =>
    rw [univDerivOrigin_succ]
    have hd : univSerreTateDeriv R ((1 + (PowerSeries.X : PowerSeries R)) ^ x) =
        (x : R) • (1 + (PowerSeries.X : PowerSeries R)) ^ x := by
      cases x with
      | zero => simp [Derivation.map_one_eq_zero]
      | succ x =>
        change (1 + PowerSeries.X) *
          PowerSeries.derivative ((1 + (PowerSeries.X : PowerSeries R)) ^ (x + 1)) = _
        rw [PowerSeries.derivative_pow, map_add, Derivation.map_one_eq_zero,
          PowerSeries.derivative_X, zero_add, mul_one, Nat.add_sub_cancel,
          Algebra.smul_def, map_natCast, pow_succ]
        push_cast
        ring
    rw [hd, map_smul, smul_eq_mul, ih, pow_succ']

/-- Twisted Euler-Kummer differential moment congruence modulo `p^m`: on a `1`-dimensional
`p`-depleted spectral sum `f^{[p]}(u) = \sum_{p \nmid x} w(x) (1 + X)^x`, whenever
`k₁ ≡ k₂ [MOD φ(p^m)]` for prime `p`, `(D^{k₁} f^{[p]})(0) - (D^{k₂} f^{[p]})(0)` is divisible
by `p^m` in `R`. -/
theorem euler_kummer_univ_moment_congruence {R : Type v} [CommRing R]
    {p m k₁ k₂ : ℕ} (hp : p.Prime) (hk : k₁ ≡ k₂ [MOD (p ^ m).totient])
    (S : Finset ℕ) (w : ℕ → R) :
    ((p : R) ^ m) ∣
      univDerivOrigin R k₁
        (∑ x ∈ S.filter (fun x ↦ ¬ p ∣ x), w x • (1 + (PowerSeries.X : PowerSeries R)) ^ x) -
      univDerivOrigin R k₂
        (∑ x ∈ S.filter (fun x ↦ ¬ p ∣ x), w x • (1 + (PowerSeries.X : PowerSeries R)) ^ x) := by
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx
  rw [map_smul, map_smul, univDerivOrigin_one_add_X_pow, univDerivOrigin_one_add_X_pow,
    smul_eq_mul, smul_eq_mul, ← mul_sub]
  apply dvd_mul_of_dvd_right
  have htot : x ^ (p ^ m).totient ≡ 1 [MOD p ^ m] :=
    Nat.ModEq.pow_totient (((hp.coprime_iff_not_dvd.mpr hx.2).symm).pow_right m)
  have hmod : x ^ k₁ ≡ x ^ k₂ [MOD p ^ m] := by
    rcases le_total k₁ k₂ with hle | hle
    · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp hk
      rw [show k₂ = k₁ + (p ^ m).totient * q by omega, pow_add, pow_mul]
      simpa using ((htot.pow q).mul_left (x ^ k₁)).symm
    · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp hk.symm
      rw [show k₁ = k₂ + (p ^ m).totient * q by omega, pow_add, pow_mul]
      simpa using (htot.pow q).mul_left (x ^ k₂)
  obtain ⟨q, hq⟩ := hmod.dvd
  refine ⟨-(q : R), ?_⟩
  have hcr := congrArg (Int.cast (R := R)) hq
  push_cast at hcr
  linear_combination -hcr

/-! ### Closed Ground Producers and Hypothesis-Sharpness Counterexamples -/

/-- Closed ground Serre-Tate spectral measure of unitary signature `(2, 2)` over `ZMod 9` at
prime `3`, supported on non-`3`-divisible character degrees `2` and `4`. -/
noncomputable def sig22Mod9Measure : UnitarySerreTateMeasure 2 2 (ZMod 9) where
  charSupport :=
    {Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1,
     Finsupp.single (0, 1) 2 + Finsupp.single (1, 0) 2}
  spectralWeight α := (α (0, 0) : ZMod 9) + 2 * (α (0, 1) : ZMod 9) + 4
  primeBase := 3
  eulerTwist := 2

/-- Closed ground Serre-Tate spectral measure of unitary signature `(2, 3)` over `ZMod 25` at
prime `5`, supported on non-`5`-divisible character degrees `3` and `4`. -/
noncomputable def sig23Mod25Measure : UnitarySerreTateMeasure 2 3 (ZMod 25) where
  charSupport :=
    {Finsupp.single (0, 0) 2 + Finsupp.single (1, 2) 1,
     Finsupp.single (0, 2) 1 + Finsupp.single (1, 1) 3}
  spectralWeight α := 3 * (α (0, 0) : ZMod 25) + 2 * (α (1, 1) : ZMod 25) + 1
  primeBase := 5
  eulerTwist := 4

/-- Closed ground Serre-Tate spectral measure of unitary signature `(2, 2)` over `ℤ` at prime
`5`, supported on character degrees `2` and `3`. -/
noncomputable def sig22IntMeasure : UnitarySerreTateMeasure 2 2 ℤ where
  charSupport :=
    {Finsupp.single (0, 0) 2,
     Finsupp.single (0, 1) 1 + Finsupp.single (1, 0) 2}
  spectralWeight α := (α (0, 0) : ℤ) - 3 * (α (1, 0) : ℤ) + 2
  primeBase := 5
  eulerTwist := -3

/-- Verification that `sig22Mod9Measure` satisfies all admissibility conditions and exercises
every field of `UnitarySerreTateMeasure`. -/
theorem sig22Mod9Measure_admissible : IsAdmissibleMeasure sig22Mod9Measure := by
  refine ⟨fun x hx ↦ ?_, by decide, by decide,
    ⟨Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1, by simp [sig22Mod9Measure], ?_⟩⟩
  · simp only [sig22Mod9Measure, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · simp
    · simp
  · dsimp only [sig22Mod9Measure]
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide),
      Finsupp.single_eq_of_ne (by decide)]
    decide

/-- Verification that `sig23Mod25Measure` satisfies all admissibility conditions. -/
theorem sig23Mod25Measure_admissible : IsAdmissibleMeasure sig23Mod25Measure := by
  refine ⟨fun x hx ↦ ?_, by decide, by decide,
    ⟨Finsupp.single (0, 0) 2 + Finsupp.single (1, 2) 1, by simp [sig23Mod25Measure], ?_⟩⟩
  · simp only [sig23Mod25Measure, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · simp
    · simp
  · dsimp only [sig23Mod25Measure]
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide),
      Finsupp.single_eq_of_ne (by decide)]
    decide

/-- Verification that `sig22IntMeasure` satisfies all admissibility conditions over `ℤ`. -/
theorem sig22IntMeasure_admissible : IsAdmissibleMeasure sig22IntMeasure := by
  refine ⟨fun x hx ↦ ?_, by decide, by norm_num [sig22IntMeasure],
    ⟨Finsupp.single (0, 0) 2, by simp [sig22IntMeasure], by simp [sig22IntMeasure]⟩⟩
  simp only [sig22IntMeasure, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · simp
  · simp

/-- Closed ground verification of divided-jet filtration membership, truncation projection, and
finite-jet quotient isomorphism in two formal variables over `ℤ`. -/
theorem ground_dividedJet_filtration_int :
    ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ 2 ∈
        dividedJetIdeal (Fin 2) ℤ 2) ∧ (boundedMultiIdx 2 3).card = 6 ∧
      dividedJetTruncMap 2 2 ℤ (unipotentChar ℤ ![3, 2]) ⟨Finsupp.single 0 1, by simp⟩ = 3 ∧
      dividedJetQuotEquiv 2 2 ℤ
        (Ideal.Quotient.mk (dividedJetIdeal (Fin 2) ℤ 2) (unipotentChar ℤ ![3, 2]))
          ⟨0, by simp⟩ = 1 := by
  refine ⟨fun α hα ↦ ?_, ?_, ?_, ?_⟩
  · rw [dividedJetOrigin_eq_coeff, MvPowerSeries.coeff_X_pow]
    exact ite_eq_right fun heq ↦ by simp [heq] at hα
  · rw [card_boundedMultiIdx 2 3 (by decide)]
    decide
  · change dividedJetOrigin ℤ (Finsupp.single (0 : Fin 2) 1) (unipotentChar ℤ ![3, 2]) = 3
    rw [dividedJetOrigin_unipotentChar, multiBinom_single]
    norm_num
  · change dividedJetOrigin ℤ 0 (unipotentChar ℤ ![3, 2]) = 1
    simp

/-- Closed ground evaluations of univariate and multivariate Serre-Tate derivations, Mahler
moments, and Euler-stabilized series on `sig22IntMeasure`. -/
theorem ground_serreTate_moments_int :
    univMahlerEval ℤ (1 + 2 * (PowerSeries.X : PowerSeries ℤ)) 3 = 7 ∧
      univDerivOrigin ℤ 2 ((1 + (PowerSeries.X : PowerSeries ℤ)) ^ 3) = 9 ∧
      serreTateJetOrigin ℤ 0 (eulerSeries sig22IntMeasure) =
        4 * serreTateJetOrigin ℤ 0 (amiceSeries sig22IntMeasure) ∧
      dividedJetOrigin ℤ 0 (pDepletedSeries sig22IntMeasure) =
        dividedJetOrigin ℤ 0 (verschiebungSeries sig22IntMeasure) := by
  refine ⟨?_, ?_, by simpa [sig22IntMeasure] using serreTateJetOrigin_eulerSeries sig22IntMeasure 0,
    ?_⟩
  · rw [univMahlerEval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [PowerSeries.coeff_X]
  · rw [univDerivOrigin_one_add_X_pow]
    norm_num
  · rw [pDepletedSeries, verschiebungSeries, Finset.filter_true_of_mem sig22IntMeasure_admissible.1,
      map_sum, map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by simp

/-- Sharpness counterexample 1 (denominator obstruction for naive monomials vs. Mahler
binomials): the rational polynomial `\frac{1}{2} X (X - 1)` takes integer values on all `x : ℕ`,
yet its leading monomial coefficient `1 / 2` does not lie in `ℤ`. -/
theorem sharpness_monomial_denom_rat :
    (∀ x : ℕ, ∃ z : ℤ,
      (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X - 1)).eval (x : ℚ) = (z : ℚ)) ∧
    ¬ ∃ z : ℤ,
      (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X - 1)).coeff 2 = (z : ℚ) := by
  refine ⟨fun x ↦ ⟨(x.choose 2 : ℤ), ?_⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  · have hdesc := Nat.descFactorial_eq_factorial_mul_choose x 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at hdesc
    have hq := congrArg (Nat.cast (R := ℚ)) hdesc
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C]
    cases x with
    | zero => norm_num
    | succ x =>
      simp only [Nat.add_sub_cancel] at hq
      push_cast at hq ⊢
      linarith
  · rw [show Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X - 1) =
        Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X
        by ring, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ite_eq_left rfl, Polynomial.coeff_X,
      ite_eq_right (by norm_num)] at hz
    have h2 : (2 : ℤ) * z = 1 := by exact_mod_cast (show (2 : ℚ) * (z : ℚ) = 1 by linarith)
    omega

/-- Sharpness counterexample 2 (torsion failure of monomial basis modulo `4`): the quadratic
polynomial `2 X^2 - 2 X` over `ZMod 4` evaluates to `0` everywhere on `ZMod 4`, yet its degree-`2`
monomial coefficient is nonzero (unlike the upper-unitriangular Mahler basis). -/
theorem sharpness_monomial_mod4_torsion :
    (∀ x : ZMod 4, (2 * Polynomial.X ^ 2 - 2 * Polynomial.X : Polynomial (ZMod 4)).eval x = 0) ∧
    (2 * Polynomial.X ^ 2 - 2 * Polynomial.X : Polynomial (ZMod 4)).coeff 2 ≠ 0 := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    fin_cases x
    · decide
    · decide
    · decide
    · decide
  · rw [Polynomial.coeff_sub, show (2 : Polynomial (ZMod 4)) = Polynomial.C 2 from rfl,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_left rfl, Polynomial.coeff_X, ite_eq_right (by norm_num)]
    decide

/-- Sharpness counterexample 3 (failure of Kummer pairing integrality for unbounded Mahler
coefficients): the series `(1 / 5) u_0` over `ℚ` fails `ℤ`-integrality on an integer-valued
Mahler test polynomial. -/
theorem sharpness_nonintegral_mahler_kummer :
    (∀ x : Fin 2 → ℕ, mahlerPolyEval (Finsupp.single (Finsupp.single 0 1) (1 : ℚ)) x ∈
        (algebraMap ℤ ℚ).range) ∧
    mahlerJetPairing (MvPowerSeries.C (1 / 5 : ℚ) * MvPowerSeries.X (0 : Fin 2))
      (Finsupp.single (Finsupp.single 0 1) (1 : ℚ)) ∉ (algebraMap ℤ ℚ).range := by
  refine ⟨fun x ↦ ⟨(multiBinom x (Finsupp.single 0 1) : ℤ), by simp [mahlerPolyEval_single]⟩,
    fun ⟨z, hz⟩ ↦ ?_⟩
  rw [mahlerJetPairing_single, one_mul, dividedJetOrigin_eq_coeff,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, ite_eq_left rfl, mul_one] at hz
  change (z : ℚ) = 1 / 5 at hz
  have h5 : (5 : ℤ) * z = 1 := by exact_mod_cast (show (5 : ℚ) * (z : ℚ) = 1 by linarith)
  omega

/-- Sharpness counterexample 4 (necessity of `p`-depletion in Euler-Kummer congruences and
exactness of the Clausen-Kummer modulus `p^{m + 1}`): without `3`-depletion, `(1 + X)^3`
violates `φ(9)`-periodicity of `D^k` moments modulo `9`, and `(1 + 3 X)^3 - 1` is not divisible
by `27` in `PowerSeries (ZMod 27)`. -/
theorem sharpness_depletion_and_clausen :
    univDerivOrigin (ZMod 9) 1 ((1 + (PowerSeries.X : PowerSeries (ZMod 9))) ^ 3) ≠
      univDerivOrigin (ZMod 9) 7 ((1 + (PowerSeries.X : PowerSeries (ZMod 9))) ^ 3) ∧
    PowerSeries.coeff 1
      ((1 + PowerSeries.C (3 : ZMod 27) * PowerSeries.X) ^ 3 - 1) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [univDerivOrigin_one_add_X_pow, univDerivOrigin_one_add_X_pow]
    decide
  · have hcube : (1 + PowerSeries.C (3 : ZMod 27) * PowerSeries.X) ^ 3 - 1 =
        PowerSeries.C (3 : ZMod 27) * PowerSeries.X *
          (PowerSeries.C 3 + PowerSeries.C 3 * (PowerSeries.C 3 * PowerSeries.X) +
            (PowerSeries.C 3 * PowerSeries.X) ^ 2) := by
      rw [map_ofNat PowerSeries.C 3]
      ring
    rw [hcube, mul_assoc (PowerSeries.C (3 : ZMod 27)), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [map_add, PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_X,
      mul_zero, add_zero, map_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    decide

end NumberTheory.ShimuraVarieties.MahlerKummerJets
