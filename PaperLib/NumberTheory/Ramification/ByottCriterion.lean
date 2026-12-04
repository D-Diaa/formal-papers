/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Ramification.AssociatedOrder
public import PaperLib.NumberTheory.Ramification.Different
public import PaperLib.NumberTheory.Ramification.LowerRamification

import PaperLib.NumberTheory.Ramification.OrbitSpan
import TauCeti.RingTheory.DiscreteValuationRing.Different

/-!
# Hilbert's Valuation Formula, Vinatier's Normal Basis Criterion, and Byott's Theorem

This module establishes Hilbert's counting formula for the different valuation
$v_B(\mathfrak{D}_{B/A})$ of a monogenic Galois extension of discrete valuation rings (both as a
finite-support sum over $i \ge 0$ and as a truncated sum up to any vanishing threshold of the lower
ramification filtration, together with its specialization $v_B(\mathfrak{D}_{B/A}) =
2(|\mathrm{Gal}(L/K)| - 1)$ under weak ramification), proves Vinatier's integral normal basis
criterion for $\mathfrak{p}_B^{1-e}$ over $A[\mathrm{Gal}(M/K)]$ and Byott's associated order
generation theorem $B = \mathfrak{A}_{B/A} \cdot t$ for uniformizers $t \in \mathfrak{p}_B
\setminus \mathfrak{p}_B^2$, and instantiates all three results on the wildly and weakly ramified
dyadic Gaussian localization $\mathbb{Z}[i]_{(1+i)} / \mathbb{Z}_{(2)}$. All results are proved
unconditionally under standard Lean axioms.

## Main results

- `PaperLib.Algebra.exists_forall_lowerRamificationGroup_eq_bot`,
  `PaperLib.Algebra.differentValuation_eq_finsum_card_lowerRamificationGroup_sub_one`,
  `PaperLib.Algebra.differentValuation_eq_sum_range_card_lowerRamificationGroup_sub_one`,
  `PaperLib.Algebra.differentValuation_eq_two_mul_card_sub_one_of_isWeaklyRamified`: eventual
  vanishing of the lower ramification filtration, Hilbert's counting formula for
  $v_B(\mathfrak{D}_{B/A})$, and its weakly ramified specialization.
- `PaperLib.Algebra.exists_unit_trace_of_mem_one_sub_notMem_two_sub`,
  `PaperLib.Algebra.isIntegralNormalBasisGenerator_of_mem_one_sub_notMem_two_sub`: unit-trace
  existence and Vinatier's integral normal basis criterion for $\mathfrak{p}_B^{1-e}$ when
  $v_B(\mathfrak{D}_{B/A}) = 2(e - 1)$.
- `PaperLib.Algebra.isAssociatedOrderGenerator_of_uniformizer`,
  `PaperLib.Algebra.isAssociatedOrderGenerator_of_isWeaklyRamified`: Byott's associated order
  generation criterion for uniformizers $t \in \mathfrak{p}_B \setminus \mathfrak{p}_B^2$ and its
  weakly ramified specialization.
- `PaperLib.GaussianInt.differentValuation_locOneAddI`,
  `PaperLib.GaussianInt.isAssociatedOrderGenerator_locOneAddI`,
  `PaperLib.GaussianInt.isIntegralNormalBasisGenerator_half_oneAddI_locOneAddI`,
  `PaperLib.GaussianInt.not_exists_isIntegralNormalBasisGenerator_locOneAddI`: concrete dyadic
  realizations in $\mathbb{Z}[i]_{(1+i)} / \mathbb{Z}_{(2)}$ computing $v_B(\mathfrak{D}_{B/A}) =
  2$ and showing that $1 + i$ generates $\mathbb{Z}[i]_{(1+i)}$ over its associated order,
  $\frac{1}{2}(1 + i)$ generates $\mathfrak{p}^{-1}$ over $\mathbb{Z}_{(2)}[\mathrm{Gal}]$, and
  $\mathbb{Z}[i]_{(1+i)}$ admits no integral normal basis generator over
  $\mathbb{Z}_{(2)}[\mathrm{Gal}]$.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Publications de l'Université de Nancago VIII, Ch.
  III, §§3--4 & Ch. IV, §§1--2, MR354618.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Ch. II, §10 & Ch. III, §2, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
-/

public section

open scoped nonZeroDivisors

namespace PaperLib

private lemma maximalIdeal_pow_inj {B : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] {m n : ℕ}
    (h : IsLocalRing.maximalIdeal B ^ m = IsLocalRing.maximalIdeal B ^ n) : m = n :=
  le_antisymm
    ((IsDiscreteValuationRing.maximalIdeal_pow_le_maximalIdeal_pow_iff _ _).mp h.symm.le)
    ((IsDiscreteValuationRing.maximalIdeal_pow_le_maximalIdeal_pow_iff _ _).mp h.le)

/-- Over a Noetherian local integral closure $B$ of $A$ in a finite field extension $L/K$, the
lower ramification filtration $(G_i(L/K))_{i \in \mathbb{N}}$ vanishes from some index $N_0$
onward. -/
theorem Algebra.exists_forall_lowerRamificationGroup_eq_bot (A K L B : Type*) [CommRing A]
    [Field K] [Field L] [CommRing B] [Algebra A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [Algebra B L] [Algebra A B] [IsScalarTower A B L] [IsFractionRing A K]
    [IsIntegralClosure B A L] [FiniteDimensional K L] [IsNoetherianRing B] [IsLocalRing B] :
    ∃ N₀ : ℕ, ∀ i : ℕ, N₀ ≤ i → _root_.Algebra.lowerRamificationGroup A K L B i = ⊥ := by
  let _ := IsIntegralClosure.MulSemiringAction A K L B
  have : FaithfulSMul Gal(L/K) B :=
    ⟨fun h ↦ (galRestrict A K L B).injective (AlgEquiv.ext h)⟩
  obtain ⟨N, hN⟩ := TauCeti.IsLocalRing.exists_forall_ramificationGroup_eq_bot Gal(L/K) B
  refine ⟨N.toNat, fun i hi ↦ ?_⟩
  rw [_root_.Algebra.lowerRamificationGroup_eq_ramificationGroup]
  exact hN (i : ℤ) (by omega)

section HilbertValuationFormula

variable (A K L B : Type*) [CommRing A] [Field K] [Field L] [CommRing B]
  [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [Algebra B L] [Algebra A B] [IsScalarTower A B L]
  [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  [IsDomain B] [IsDiscreteValuationRing B] [IsIntegralClosure B A L] [IsFractionRing B L]
  [Module.IsTorsionFree A B] [FiniteDimensional K L] [IsGalois K L]

/-- Hilbert's counting formula for the different valuation: when $B = A[t]$ is monogenic over $A$,
$v_B(\mathfrak{D}_{B/A}) = \sum_{i \ge 0} (|G_i(L/K)| - 1)$. -/
theorem Algebra.differentValuation_eq_finsum_card_lowerRamificationGroup_sub_one {t : B}
    (ht : _root_.Algebra.adjoin A ({t} : Set B) = ⊤) :
    IsDiscreteValuationRing.differentValuation A B =
      ∑ᶠ i : ℕ, (Nat.card (_root_.Algebra.lowerRamificationGroup A K L B i) - 1) := by
  let _ := IsIntegralClosure.MulSemiringAction A K L B
  have : SMulCommClass Gal(L/K) A B :=
    ⟨fun σ a b ↦ map_smul (galRestrict A K L B σ) a b⟩
  have := _root_.Algebra.isInvariant_of_isGalois A K L B
  have : FaithfulSMul Gal(L/K) B :=
    ⟨fun h ↦ (galRestrict A K L B).injective (AlgEquiv.ext h)⟩
  have : FaithfulSMul A L := FaithfulSMul.trans A K L
  have : FaithfulSMul A B := FaithfulSMul.tower_bot A B L
  have h1 := IsDiscreteValuationRing.differentIdeal_eq_maximalIdeal_pow A K L B
  have h2 := TauCeti.differentIdeal_eq_pow_maximalIdeal_of_adjoin_eq_top A B Gal(L/K) ht
  have hval := maximalIdeal_pow_inj (h1.symm.trans h2)
  rw [hval]
  refine finsum_congr fun i ↦ ?_
  rw [← _root_.Algebra.lowerRamificationGroup_eq_ramificationGroup A K L B i]

/-- Truncated Hilbert counting formula: for any threshold $N \in \mathbb{N}$ such that
$G_i(L/K) = \bot$ for all $i \ge N$, $v_B(\mathfrak{D}_{B/A}) =
\sum_{i = 0}^{N - 1} (|G_i(L/K)| - 1)$. -/
theorem Algebra.differentValuation_eq_sum_range_card_lowerRamificationGroup_sub_one {t : B}
    (ht : _root_.Algebra.adjoin A ({t} : Set B) = ⊤) {N : ℕ}
    (hN : ∀ i : ℕ, N ≤ i → _root_.Algebra.lowerRamificationGroup A K L B i = ⊥) :
    IsDiscreteValuationRing.differentValuation A B =
      ∑ i ∈ Finset.range N, (Nat.card (_root_.Algebra.lowerRamificationGroup A K L B i) - 1) := by
  rw [Algebra.differentValuation_eq_finsum_card_lowerRamificationGroup_sub_one A K L B ht,
    finsum_eq_sum_of_support_subset (s := Finset.range N)]
  intro i hi
  by_contra hnot
  rw [Finset.coe_range, Set.mem_Iio, not_lt] at hnot
  rw [Function.mem_support, hN i hnot, Subgroup.card_bot] at hi
  exact hi rfl

/-- In a monogenic weakly ramified Galois extension ($G_1(L/K) = \top$, $G_2(L/K) = \bot$),
$v_B(\mathfrak{D}_{B/A}) = 2(|\mathrm{Gal}(L/K)| - 1)$. -/
theorem Algebra.differentValuation_eq_two_mul_card_sub_one_of_isWeaklyRamified {t : B}
    (ht : _root_.Algebra.adjoin A ({t} : Set B) = ⊤)
    (hG₁ : _root_.Algebra.lowerRamificationGroup A K L B 1 = ⊤)
    (hG₂ : _root_.Algebra.IsWeaklyRamified A K L B) :
    IsDiscreteValuationRing.differentValuation A B = 2 * (Fintype.card Gal(L/K) - 1) :=
  maximalIdeal_pow_inj
    ((IsDiscreteValuationRing.differentIdeal_eq_maximalIdeal_pow A K L B).symm.trans
      (_root_.Algebra.differentIdeal_eq_maximalIdeal_pow_of_isWeaklyRamified A K L B ht hG₁ hG₂))

end HilbertValuationFormula

section ByottVinatierCriteria

open FractionalIdeal IsDiscreteValuationRing IsLocalRing

private local instance instGalSMulCommClass (A K M : Type*) [CommRing A] [Field K] [Field M]
    [Algebra A K] [Algebra K M] [Algebra A M] [IsScalarTower A K M] :
    SMulCommClass Gal(M/K) A M where
  smul_comm g a x := by
    rw [← IsScalarTower.algebraMap_smul K a x, ← IsScalarTower.algebraMap_smul K a (g • x)]
    exact smul_comm g (algebraMap A K a) x

private lemma exists_sub_mem_maximalIdeal_of_adjoin_eq_top {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing B] [Algebra A B] {t : B} (ht : _root_.Algebra.adjoin A ({t} : Set B) = ⊤)
    (htMem : t ∈ maximalIdeal B) (b : B) :
    ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B :=
  _root_.Algebra.adjoin_induction
    (by rintro x rfl; exact ⟨0, by simpa using htMem⟩) (fun a ↦ ⟨a, by simp⟩)
    (fun x y _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦ ⟨a₁ + a₂,
      (by rw [map_add]; ring : x + y - algebraMap A B (a₁ + a₂) =
        (x - algebraMap A B a₁) + (y - algebraMap A B a₂)) ▸
        (maximalIdeal B).add_mem ha₁ ha₂⟩)
    (fun x y _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦ ⟨a₁ * a₂,
      (by rw [map_mul]; ring : x * y - algebraMap A B (a₁ * a₂) =
        (x - algebraMap A B a₁) * y + algebraMap A B a₁ * (y - algebraMap A B a₂)) ▸
        (maximalIdeal B).add_mem ((maximalIdeal B).mul_mem_right y ha₁)
          ((maximalIdeal B).mul_mem_left _ ha₂)⟩)
    (ht.symm ▸ _root_.Algebra.mem_top : b ∈ _root_.Algebra.adjoin A ({t} : Set B))

variable (A K M B : Type*) [CommRing A] [Field K] [Field M] [CommRing B]
  [Algebra A K] [Algebra B M] [Algebra A B] [Algebra K M] [Algebra A M]
  [IsScalarTower A K M] [IsScalarTower A B M]
  [IsDomain A] [IsDiscreteValuationRing A] [IsDomain B] [IsDiscreteValuationRing B]
  [IsFractionRing A K] [IsFractionRing B M] [IsIntegralClosure B A M]
  [Module.IsTorsionFree A B] [FiniteDimensional K M]

/-- When $v_B(\mathfrak{D}_{B/A}) = 2(e - 1)$ and $B = A[t_0]$ ($t_0 \in \mathfrak{p}_B$), every
$\alpha \in \mathfrak{p}_B^{1-e} \setminus \mathfrak{p}_B^{2-e}$ has unit trace in $A^\times$. -/
theorem Algebra.exists_unit_trace_of_mem_one_sub_notMem_two_sub [_root_.Algebra.IsSeparable K M]
    {e : ℕ} (he : 0 < e) (hram : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e)
    (hd : differentValuation A B = 2 * (e - 1))
    {t₀ : B} (ht₀ : _root_.Algebra.adjoin A ({t₀} : Set B) = ⊤) (ht₀Mem : t₀ ∈ maximalIdeal B)
    {α : M} (hαMem : α ∈ (maximalIdeal B : FractionalIdeal B⁰ M) ^ (1 - (e : ℤ)))
    (hαNotMem : α ∉ (maximalIdeal B : FractionalIdeal B⁰ M) ^ (2 - (e : ℤ))) :
    ∃ u : Aˣ, _root_.Algebra.trace K M α = algebraMap A K u := by
  -- Step 1: Express `α` and a trace-`1` element `α₀` in `𝔭_B^{1-e}` over a uniformizer `ϖ`.
  have htr_mem : _root_.Algebra.trace K M α ∈ ((1 : FractionalIdeal A⁰ K)).coeToSubmodule := by
    rw [← map_trace_maximalIdeal_zpow_one_sub A K M B he hram hd]
    exact ⟨α, hαMem, rfl⟩
  obtain ⟨c, hc⟩ := (mem_one_iff _).mp htr_mem
  have h1_mem : (1 : K) ∈ (((maximalIdeal B : FractionalIdeal B⁰ M) ^ (1 - (e : ℤ))
      ).coeToSubmodule.restrictScalars A).map ((_root_.Algebra.trace K M).restrictScalars A) := by
    rw [map_trace_maximalIdeal_zpow_one_sub A K M B he hram hd]
    exact (mem_one_iff _).mpr ⟨1, map_one _⟩
  obtain ⟨α₀, hα₀ : α₀ ∈ (maximalIdeal B : FractionalIdeal B⁰ M) ^ (1 - (e : ℤ)),
    htr₀ : _root_.Algebra.trace K M α₀ = 1⟩ := h1_mem
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible B
  have hϖ0 : algebraMap B M ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap B M) (IsFractionRing.injective B M)).mpr hϖ.ne_zero
  have hαMem' := hαMem
  rw [maximalIdeal_zpow_eq_spanSingleton hϖ (1 - (e : ℤ)), mem_spanSingleton] at hαMem' hα₀
  obtain ⟨b, rfl⟩ := hαMem'
  obtain ⟨b₀, rfl⟩ := hα₀
  have hb_notMem : b ∉ maximalIdeal B := by
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
    rintro ⟨q, rfl⟩
    apply hαNotMem
    rw [maximalIdeal_zpow_eq_spanSingleton hϖ (2 - (e : ℤ)), mem_spanSingleton]
    refine ⟨q, ?_⟩
    rw [_root_.Algebra.smul_def, _root_.Algebra.smul_def, map_mul, mul_comm (algebraMap B M ϖ),
      mul_assoc, ← zpow_one_add₀ hϖ0, (by omega : 1 + (1 - (e : ℤ)) = 2 - (e : ℤ))]
  obtain ⟨u₀, rfl⟩ := notMem_maximalIdeal.mp hb_notMem
  -- Step 2: Approximate `b₀ * u₀⁻¹` modulo `𝔭_B` by `a : A` so `α₀ - a • α ∈ 𝔭_B^{2-e}`.
  obtain ⟨a, ha_sub⟩ := exists_sub_mem_maximalIdeal_of_adjoin_eq_top ht₀ ht₀Mem (b₀ * ↑u₀⁻¹)
  have hdiff : b₀ - algebraMap A B a * u₀ ∈ maximalIdeal B :=
    (by rw [sub_mul, mul_assoc, Units.inv_mul, mul_one] :
      b₀ - algebraMap A B a * u₀ = (b₀ * ↑u₀⁻¹ - algebraMap A B a) * u₀) ▸
      (maximalIdeal B).mul_mem_right _ ha_sub
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hdiff
  obtain ⟨d, hd_eq⟩ := hdiff
  set δ := (b₀ • (algebraMap B M ϖ) ^ (1 - (e : ℤ))) -
    a • ((u₀ : B) • (algebraMap B M ϖ) ^ (1 - (e : ℤ)))
  have ha : δ ∈ (maximalIdeal B : FractionalIdeal B⁰ M) ^ (2 - (e : ℤ)) := by
    rw [maximalIdeal_zpow_eq_spanSingleton hϖ (2 - (e : ℤ)), mem_spanSingleton]
    refine ⟨d, ?_⟩
    have hdM := congrArg (algebraMap B M) hd_eq
    rw [map_sub, map_mul, map_mul] at hdM
    dsimp [δ]
    rw [_root_.Algebra.smul_def, _root_.Algebra.smul_def, _root_.Algebra.smul_def,
      _root_.Algebra.smul_def, IsScalarTower.algebraMap_apply A B M a,
      (by omega : 2 - (e : ℤ) = 1 + (1 - (e : ℤ))), zpow_one_add₀ hϖ0, ← mul_assoc,
      mul_comm (algebraMap B M d), ← hdM]
    ring
  have htr_diff :
      _root_.Algebra.trace K M δ ∈ (maximalIdeal A : FractionalIdeal A⁰ K) ^ (1 : ℤ) := by
    rw [← FractionalIdeal.mem_coeToSubmodule,
      ← map_trace_maximalIdeal_zpow_two_sub A K M B he hram hd]
    exact ⟨_, ha, rfl⟩
  rw [zpow_one, mem_coeIdeal] at htr_diff
  obtain ⟨m, hm_mem, hm_eq⟩ := htr_diff
  have htr_sub : _root_.Algebra.trace K M δ = algebraMap A K (1 - a * c) := by
    dsimp [δ]
    rw [map_sub, htr₀, ← IsScalarTower.algebraMap_smul K a, LinearMap.map_smul,
      ← hc, smul_eq_mul, map_sub, map_one, map_mul]
  have h1_sub : 1 - a * c = m := IsFractionRing.injective A K (hm_eq.trans htr_sub).symm
  have hc_notMem : c ∉ maximalIdeal A := fun hc_mem ↦
    (maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _
      ((by ring : (1 : A) = (1 - a * c) + a * c) ▸ h1_sub ▸
        (maximalIdeal A).add_mem hm_mem ((maximalIdeal A).mul_mem_left a hc_mem)) isUnit_one)
  obtain ⟨u, rfl⟩ := notMem_maximalIdeal.mp hc_notMem
  exact ⟨u, hc.symm⟩

variable [IsGalois K M]

/-- Vinatier's criterion: in a totally ramified Galois $p$-extension $M/K$ with
$v_B(\mathfrak{D}_{B/A}) = 2(e - 1)$ and $B = A[t_0]$ ($t_0 \in \mathfrak{p}_B$), every
$\alpha \in \mathfrak{p}_B^{1-e} \setminus \mathfrak{p}_B^{2-e}$ is an integral normal basis
generator of $\mathfrak{p}_B^{1-e}$ over $A[\mathrm{Gal}(M/K)]$. -/
theorem Algebra.isIntegralNormalBasisGenerator_of_mem_one_sub_notMem_two_sub
    {p : ℕ} [Fact p.Prime] [CharP (A ⧸ maximalIdeal A) p] (hG : IsPGroup p Gal(M/K))
    {e : ℕ} (he : 0 < e) (hram : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e)
    (hd : differentValuation A B = 2 * (e - 1))
    {t₀ : B} (ht₀ : _root_.Algebra.adjoin A ({t₀} : Set B) = ⊤) (ht₀Mem : t₀ ∈ maximalIdeal B)
    {α : M} (hαMem : α ∈ (maximalIdeal B : FractionalIdeal B⁰ M) ^ (1 - (e : ℤ)))
    (hαNotMem : α ∉ (maximalIdeal B : FractionalIdeal B⁰ M) ^ (2 - (e : ℤ))) :
    _root_.Algebra.IsIntegralNormalBasisGenerator A K M
      (((maximalIdeal B : FractionalIdeal B⁰ M) ^ (1 - (e : ℤ))).coeToSubmodule.restrictScalars A)
      α := by
  obtain ⟨u, htr⟩ := Algebra.exists_unit_trace_of_mem_one_sub_notMem_two_sub
    A K M B he hram hd ht₀ ht₀Mem hαMem hαNotMem
  set n : ℤ := 1 - (e : ℤ)
  set In := ((maximalIdeal B : FractionalIdeal B⁰ M) ^ n).coeToSubmodule.restrictScalars A
  -- Step 1: Transport a `Gal(M/K)`-indexed `A`-basis of `B` to `In` and verify `Gal`-stability.
  have : Module.IsTorsionFree A M := Module.IsTorsionFree.trans_faithfulSMul A K M
  have : Module.Free A B := IsIntegralClosure.module_free A K M B
  have : Module.Finite A B := IsIntegralClosure.finite A K M B
  have hcard : Fintype.card (Fin (Module.finrank A B)) = Fintype.card Gal(M/K) := by
    rw [Fintype.card_fin, IsIntegralClosure.rank A K M B, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank K M]
  let bB : Module.Basis Gal(M/K) A B := (Module.finBasis A B).reindex (Fintype.equivOfCardEq hcard)
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible B
  have hϖ0 : algebraMap B M ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap B M) (IsFractionRing.injective B M)).mpr hϖ.ne_zero
  let f : B →ₗ[A] In :=
    { toFun := fun b ↦ ⟨algebraMap B M b * (algebraMap B M ϖ) ^ n, by
        rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
          maximalIdeal_zpow_eq_spanSingleton hϖ n, mem_spanSingleton]
        exact ⟨b, _root_.Algebra.smul_def b _⟩⟩
      map_add' := fun _ _ ↦ by ext; simp [add_mul]
      map_smul' := fun a b ↦ by
        ext
        simp only [RingHom.id_apply, SetLike.val_smul]
        rw [_root_.Algebra.smul_def, _root_.Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply A B M a, mul_assoc] }
  have hbij : Function.Bijective f := by
    refine ⟨fun b₁ b₂ h ↦ IsFractionRing.injective B M
      (mul_right_cancel₀ (zpow_ne_zero n hϖ0) (congrArg Subtype.val h)), fun ⟨x, hx⟩ ↦ ?_⟩
    rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      maximalIdeal_zpow_eq_spanSingleton hϖ n, mem_spanSingleton] at hx
    obtain ⟨b, rfl⟩ := hx
    exact ⟨b, Subtype.ext (_root_.Algebra.smul_def b _).symm⟩
  let b : Module.Basis Gal(M/K) A In := bB.map (LinearEquiv.ofBijective f hbij)
  have hgal (g : Gal(M/K)) {x : M} (hx : x ∈ In) : g x ∈ In := by
    rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule] at hx ⊢
    rw [maximalIdeal_zpow_eq_spanSingleton hϖ n, mem_spanSingleton] at hx
    obtain ⟨b', rfl⟩ := hx
    let σ : B ≃ₐ[A] B := galRestrict A K M B g
    have hσϖ : Irreducible (σ ϖ) := (MulEquiv.irreducible_iff σ.toRingEquiv.toMulEquiv).mpr hϖ
    rw [maximalIdeal_zpow_eq_spanSingleton hσϖ n, mem_spanSingleton]
    refine ⟨σ b', ?_⟩
    rw [_root_.Algebra.smul_def, _root_.Algebra.smul_def, map_mul, map_zpow₀,
      algebraMap_galRestrict_apply (A := A) (K := K) (L := M) (B := B) g b',
      algebraMap_galRestrict_apply (A := A) (K := K) (L := M) (B := B) g ϖ]
  -- Step 2: Check `∑ g, g α ∉ 𝔭_A • In` and apply `p`-group Nakayama orbit spanning.
  have hnot_smul : ∑ g : Gal(M/K), g α ∉ maximalIdeal A • In := fun hmem ↦ by
    have hle : maximalIdeal A • In ≤
        ((maximalIdeal B : FractionalIdeal B⁰ M) ^ (1 : ℤ)).coeToSubmodule.restrictScalars A := by
      refine Submodule.smul_le.mpr fun a ha x hx ↦ ?_
      rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
        (by omega : (1 : ℤ) = (e : ℤ) + n), zpow_add₀ (maximalIdeal_ne_zero M B), zpow_natCast,
        ← coeIdeal_pow, ← hram, ← IsScalarTower.algebraMap_smul B a x, _root_.Algebra.smul_def]
      exact mul_mem_mul ((mem_coeIdeal B⁰).mpr
        ⟨algebraMap A B a, Ideal.mem_map_of_mem (algebraMap A B) ha, rfl⟩) hx
    have hmem1 : ∑ g : Gal(M/K), g α ∈ (maximalIdeal B : FractionalIdeal B⁰ M) :=
      zpow_one (maximalIdeal B : FractionalIdeal B⁰ M) ▸ hle hmem
    have hsum_eq : ∑ g : Gal(M/K), g α = algebraMap B M (algebraMap A B u) := by
      rw [← trace_eq_sum_automorphisms, htr,
        ← IsScalarTower.algebraMap_apply A K M u, IsScalarTower.algebraMap_apply A B M u]
    rw [hsum_eq, mem_coeIdeal] at hmem1
    obtain ⟨b', hb_mem, hb_eq⟩ := hmem1
    rw [IsFractionRing.injective B M hb_eq] at hb_mem
    exact (maximalIdeal.isMaximal B).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hb_mem (u.isUnit.map (algebraMap A B)))
  have hspan : In = Submodule.span A (Set.range fun g : Gal(M/K) ↦ g α) :=
    hG.span_orbit_eq_of_sum_notMem hgal b hαMem hnot_smul
  exact _root_.Algebra.isIntegralNormalBasisGenerator_iff.mpr
    ⟨hspan, b.linearIndependent_of_span_eq hspan⟩

/-- Byott's theorem: in a totally ramified Galois $p$-extension $M/K$ with $e \ge 2$,
$v_B(\mathfrak{D}_{B/A}) = 2(e - 1)$, and $B = A[t_0]$ ($t_0 \in \mathfrak{p}_B$), every
uniformizer $t \in \mathfrak{p}_B \setminus \mathfrak{p}_B^2$ generates $B$ over
$\mathfrak{A}_{B/A}$. -/
theorem Algebra.isAssociatedOrderGenerator_of_uniformizer
    {p : ℕ} [Fact p.Prime] [CharP (A ⧸ maximalIdeal A) p] (hG : IsPGroup p Gal(M/K))
    {e : ℕ} (he : 2 ≤ e) (hram : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e)
    (hd : differentValuation A B = 2 * (e - 1))
    {t₀ : B} (ht₀ : _root_.Algebra.adjoin A ({t₀} : Set B) = ⊤) (ht₀Mem : t₀ ∈ maximalIdeal B)
    {t : B} (htMem : t ∈ maximalIdeal B) (htNotMem : t ∉ maximalIdeal B ^ 2) :
    _root_.Algebra.IsAssociatedOrderGenerator A K M ((1 : Submodule B M).restrictScalars A)
      (algebraMap B M t) := by
  rw [_root_.Algebra.isAssociatedOrderGenerator_iff]
  obtain ⟨π, hπ⟩ := exists_irreducible A
  have hπK : algebraMap A K π ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hπ.ne_zero
  have hπM : algebraMap A M π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A K M π, ne_eq, map_eq_zero]
    exact hπK
  -- Step 1: Apply Vinatier's criterion and unit trace to `π⁻¹ * t ∈ 𝔭_B^{1-e} \ 𝔭_B^{2-e}`.
  have hαMem : (algebraMap A M π)⁻¹ * algebraMap B M t ∈
      (maximalIdeal B : FractionalIdeal B⁰ M) ^ (1 - (e : ℤ)) := by
    rw [inv_mul_mem_maximalIdeal_zpow_iff A M B hram hπ 1, zpow_one]
    exact (mem_coeIdeal B⁰).mpr ⟨t, htMem, rfl⟩
  have hαNotMem : (algebraMap A M π)⁻¹ * algebraMap B M t ∉
      (maximalIdeal B : FractionalIdeal B⁰ M) ^ (2 - (e : ℤ)) := by
    rw [inv_mul_mem_maximalIdeal_zpow_iff A M B hram hπ 2]
    intro h2
    apply htNotMem
    rw [zpow_ofNat, ← coeIdeal_pow, mem_coeIdeal] at h2
    obtain ⟨b, hb_mem, hb_eq⟩ := h2
    rwa [← IsFractionRing.injective B M hb_eq]
  obtain ⟨u, htr⟩ := Algebra.exists_unit_trace_of_mem_one_sub_notMem_two_sub A K M B (by omega)
    hram hd ht₀ ht₀Mem hαMem hαNotMem
  have hspan := (_root_.Algebra.isIntegralNormalBasisGenerator_iff.mp
    (Algebra.isIntegralNormalBasisGenerator_of_mem_one_sub_notMem_two_sub A K M B hG (by omega)
      hram hd ht₀ ht₀Mem hαMem hαNotMem)).1
  set OB : Submodule A M := (1 : Submodule B M).restrictScalars A
  set W : Submodule A M := (_root_.Algebra.associatedOrderSubalgebra A K M OB).toSubmodule.map
    (_root_.Algebra.galoisGroupAlgebraEval A K M (algebraMap B M t))
  -- Step 2: Construct `μ₀ ∈ 𝔄_{B/A}` evaluating on `t` to `1`, placing `1` (hence `A`) in `W`.
  have h1_W : (1 : M) ∈ W := by
    have hmem_order : (∑ g : Gal(M/K), MonoidAlgebra.single g
        (algebraMap A K (↑u⁻¹ : A) * (algebraMap A K π)⁻¹)) ∈
        _root_.Algebra.associatedOrder A K M B := by
      rw [_root_.Algebra.mem_associatedOrder_iff]
      intro b
      rw [_root_.Algebra.galoisGroupAlgebraToEnd_sum_single_apply]
      have htr_b : _root_.Algebra.trace K M (algebraMap B M b) ∈
          (maximalIdeal A : FractionalIdeal A⁰ K) ^ (1 : ℤ) := by
        rw [← FractionalIdeal.mem_coeToSubmodule, ← map_trace_one A K M B he hram hd]
        exact ⟨algebraMap B M b, (mem_one_iff B⁰).mpr ⟨b, rfl⟩, rfl⟩
      rw [maximalIdeal_zpow_eq_spanSingleton hπ 1, zpow_one, mem_spanSingleton] at htr_b
      obtain ⟨c, hc⟩ := htr_b
      rw [_root_.Algebra.smul_def] at hc
      refine ⟨algebraMap A B ((↑u⁻¹ : A) * c), ?_⟩
      rw [← IsScalarTower.algebraMap_apply A B M, IsScalarTower.algebraMap_apply A K M,
        _root_.Algebra.smul_def, ← map_mul, ← hc]
      congr 1
      rw [map_mul, mul_assoc, mul_left_comm (algebraMap A K π)⁻¹, inv_mul_cancel₀ hπK, mul_one]
    refine ⟨_, _root_.Algebra.associatedOrder_def A K M B ▸ hmem_order, ?_⟩
    rw [_root_.Algebra.galoisGroupAlgebraEval_apply,
      _root_.Algebra.galoisGroupAlgebraToEnd_sum_single_apply]
    have htr_t : _root_.Algebra.trace K M (algebraMap B M t) =
        algebraMap A K π * algebraMap A K u := by
      have h1 : algebraMap B M t = (algebraMap A K π) •
          ((algebraMap A M π)⁻¹ * algebraMap B M t) := by
        rw [_root_.Algebra.smul_def, ← IsScalarTower.algebraMap_apply A K M π,
          mul_inv_cancel_left₀ hπM]
      rw [h1, LinearMap.map_smul, htr, smul_eq_mul]
    rw [htr_t, _root_.Algebra.smul_def, ← map_mul, mul_assoc, ← mul_assoc (algebraMap A K π)⁻¹,
      inv_mul_cancel₀ hπK, one_mul, ← map_mul, Units.inv_mul, map_one, map_one]
  -- Step 3: Decompose any `b ∈ B` as `a + (b - a)` with `b - a ∈ 𝔭_B = π • 𝔭_B^{1-e} ⊆ W`.
  refine le_antisymm (fun x hx ↦ ?_)
    (_root_.Algebra.map_galoisGroupAlgebraEval_le (Submodule.mem_one.mpr ⟨t, rfl⟩))
  obtain ⟨b, rfl⟩ := Submodule.mem_one.mp hx
  obtain ⟨a, ha_mem⟩ := exists_sub_mem_maximalIdeal_of_adjoin_eq_top ht₀ ht₀Mem b
  have ha_W : algebraMap B M (algebraMap A B a) ∈ W := by
    rw [← IsScalarTower.algebraMap_apply A B M a, ← mul_one (algebraMap A M a),
      ← _root_.Algebra.smul_def]
    exact W.smul_mem a h1_W
  have hm1 : algebraMap B M (b - algebraMap A B a) ∈
      (maximalIdeal B : FractionalIdeal B⁰ M) ^ (1 : ℤ) := by
    rw [zpow_one]
    exact (mem_coeIdeal B⁰).mpr ⟨b - algebraMap A B a, ha_mem, rfl⟩
  have hminv : (algebraMap A M π)⁻¹ * algebraMap B M (b - algebraMap A B a) ∈
      ((maximalIdeal B : FractionalIdeal B⁰ M) ^ (1 - (e : ℤ))).coeToSubmodule.restrictScalars
        A :=
    (inv_mul_mem_maximalIdeal_zpow_iff A M B hram hπ 1 _).mpr hm1
  rw [hspan] at hminv
  have hmul_W : ∀ y ∈ Submodule.span A
      (Set.range fun g : Gal(M/K) ↦ g ((algebraMap A M π)⁻¹ * algebraMap B M t)),
      algebraMap A M π * y ∈ W := fun y hy ↦ by
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact W.zero_mem)
      (fun y₁ y₂ _ _ ih₁ ih₂ ↦ by rw [mul_add]; exact W.add_mem ih₁ ih₂) (fun r y₁ _ ih₁ ↦ by
        rw [_root_.Algebra.smul_def, mul_left_comm, ← _root_.Algebra.smul_def]
        exact W.smul_mem r ih₁) hy
    rintro _ ⟨g, rfl⟩
    have hgπ : g (algebraMap A M π)⁻¹ = (algebraMap A M π)⁻¹ := by
      rw [map_inv₀, IsScalarTower.algebraMap_apply A K M π, AlgEquiv.commutes]
    dsimp only
    rw [map_mul, hgπ, mul_inv_cancel_left₀ hπM]
    exact ⟨MonoidAlgebra.single g (algebraMap A K 1),
      _root_.Algebra.associatedOrder_def A K M B ▸
        _root_.Algebra.single_algebraMap_mem_associatedOrder (B := B) g (1 : A),
      by simp [_root_.Algebra.galoisGroupAlgebraEval_apply,
        _root_.Algebra.galoisGroupAlgebraToEnd_single_apply]⟩
  have hm_W : algebraMap B M (b - algebraMap A B a) ∈ W := by
    have hmul := hmul_W _ hminv
    rwa [mul_inv_cancel_left₀ hπM] at hmul
  exact (by rw [← map_add, add_sub_cancel] : algebraMap B M b =
    algebraMap B M (algebraMap A B a) + algebraMap B M (b - algebraMap A B a)) ▸
      W.add_mem ha_W hm_W

/-- When $G_1(M/K) = \top$, $G_2(M/K) = \bot$, $|\mathrm{Gal}(M/K)| \ge 2$, and $B = A[t_0]$
($t_0 \in \mathfrak{p}_B$), every uniformizer $t \in \mathfrak{p}_B \setminus \mathfrak{p}_B^2$
generates $B$ over $\mathfrak{A}_{B/A}$. -/
theorem Algebra.isAssociatedOrderGenerator_of_isWeaklyRamified
    {p : ℕ} [Fact p.Prime] [CharP (A ⧸ maximalIdeal A) p] (hG : IsPGroup p Gal(M/K))
    (hcard : 2 ≤ Fintype.card Gal(M/K))
    (hram : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ Fintype.card Gal(M/K))
    (hG₁ : _root_.Algebra.lowerRamificationGroup A K M B 1 = ⊤)
    (hG₂ : _root_.Algebra.IsWeaklyRamified A K M B)
    {t₀ : B} (ht₀ : _root_.Algebra.adjoin A ({t₀} : Set B) = ⊤) (ht₀Mem : t₀ ∈ maximalIdeal B)
    {t : B} (htMem : t ∈ maximalIdeal B) (htNotMem : t ∉ maximalIdeal B ^ 2) :
    _root_.Algebra.IsAssociatedOrderGenerator A K M ((1 : Submodule B M).restrictScalars A)
      (algebraMap B M t) :=
  Algebra.isAssociatedOrderGenerator_of_uniformizer A K M B hG hcard hram
    (Algebra.differentValuation_eq_two_mul_card_sub_one_of_isWeaklyRamified A K M B ht₀ hG₁ hG₂)
    ht₀ ht₀Mem htMem htNotMem

end ByottVinatierCriteria

section GaussianIntExamples

open _root_.GaussianInt

/-- The different valuation of `ℤ[i]_{(1+i)} / ℤ_{(2)}` is `2`. -/
theorem GaussianInt.differentValuation_locOneAddI :
    IsDiscreteValuationRing.differentValuation IntLocTwo LocOneAddI = 2 := by
  have hd := Algebra.differentValuation_eq_two_mul_card_sub_one_of_isWeaklyRamified IntLocTwo
    (FractionRing IntLocTwo) (FractionRing LocOneAddI) LocOneAddI adjoin_locOneAddI_oneAddI_eq_top
    lowerRamificationGroup_locOneAddI_one isWeaklyRamified_locOneAddI
  rwa [card_gal_locOneAddI] at hd

/-- In the dyadic Gaussian localization $\mathbb{Z}[i]_{(1+i)} / \mathbb{Z}_{(2)}$, the uniformizer
$1 + i$ generates $\mathbb{Z}[i]_{(1+i)}$ over its associated order. -/
theorem GaussianInt.isAssociatedOrderGenerator_locOneAddI :
    _root_.Algebra.IsAssociatedOrderGenerator IntLocTwo (FractionRing IntLocTwo)
      (FractionRing LocOneAddI)
      ((1 : Submodule LocOneAddI (FractionRing LocOneAddI)).restrictScalars IntLocTwo)
      (algebraMap LocOneAddI (FractionRing LocOneAddI)
        (algebraMap _root_.GaussianInt LocOneAddI ⟨1, 1⟩)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Algebra.isAssociatedOrderGenerator_of_isWeaklyRamified IntLocTwo (FractionRing IntLocTwo)
    (FractionRing LocOneAddI) LocOneAddI isPGroup_gal_locOneAddI (by rw [card_gal_locOneAddI])
    (card_gal_locOneAddI.symm ▸ map_maximalIdeal_intLocTwo) lowerRamificationGroup_locOneAddI_one
    isWeaklyRamified_locOneAddI adjoin_locOneAddI_oneAddI_eq_top
    oneAddI_mem_maximalIdeal_locOneAddI oneAddI_mem_maximalIdeal_locOneAddI
    oneAddI_notMem_maximalIdeal_sq_locOneAddI

/-- In the dyadic Gaussian localization $\mathbb{Z}[i]_{(1+i)} / \mathbb{Z}_{(2)}$, the element
$\frac{1}{2}(1 + i)$ is an integral normal basis generator of $\mathfrak{p}^{-1}$ over
$\mathbb{Z}_{(2)}[\mathrm{Gal}]$. -/
theorem GaussianInt.isIntegralNormalBasisGenerator_half_oneAddI_locOneAddI :
    _root_.Algebra.IsIntegralNormalBasisGenerator IntLocTwo (FractionRing IntLocTwo)
      (FractionRing LocOneAddI)
      (((IsLocalRing.maximalIdeal LocOneAddI :
          FractionalIdeal LocOneAddI⁰ (FractionRing LocOneAddI)) ^
        (-1 : ℤ)).coeToSubmodule.restrictScalars IntLocTwo)
      ((algebraMap IntLocTwo (FractionRing LocOneAddI) (algebraMap ℤ IntLocTwo 2))⁻¹ *
        algebraMap LocOneAddI (FractionRing LocOneAddI)
          (algebraMap _root_.GaussianInt LocOneAddI ⟨1, 1⟩)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmaxA : IsLocalRing.maximalIdeal IntLocTwo = Ideal.span {algebraMap ℤ IntLocTwo 2} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal
      (Ideal.comap (algebraMap ℤ _root_.GaussianInt) idealOneAddI) IntLocTwo,
      congrArg (Ideal.map (algebraMap ℤ IntLocTwo)) comap_idealOneAddI_eq_span_two,
      Ideal.map_span, Set.image_singleton]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible IntLocTwo
  have h2_irr : Irreducible (algebraMap ℤ IntLocTwo 2) :=
    (Ideal.span_singleton_eq_span_singleton.mp (hπ.maximalIdeal_eq.symm.trans hmaxA)).irreducible hπ
  set t : LocOneAddI := algebraMap _root_.GaussianInt LocOneAddI ⟨1, 1⟩
  have hαMem : (algebraMap IntLocTwo (FractionRing LocOneAddI) (algebraMap ℤ IntLocTwo 2))⁻¹ *
      algebraMap LocOneAddI (FractionRing LocOneAddI) t ∈
      (IsLocalRing.maximalIdeal LocOneAddI :
        FractionalIdeal LocOneAddI⁰ (FractionRing LocOneAddI)) ^ (1 - ((2 : ℕ) : ℤ)) := by
    rw [FractionalIdeal.inv_mul_mem_maximalIdeal_zpow_iff IntLocTwo (FractionRing LocOneAddI)
      LocOneAddI map_maximalIdeal_intLocTwo h2_irr 1, zpow_one]
    exact (FractionalIdeal.mem_coeIdeal LocOneAddI⁰).mpr
      ⟨t, oneAddI_mem_maximalIdeal_locOneAddI, rfl⟩
  have hαNotMem : (algebraMap IntLocTwo (FractionRing LocOneAddI) (algebraMap ℤ IntLocTwo 2))⁻¹ *
      algebraMap LocOneAddI (FractionRing LocOneAddI) t ∉
      (IsLocalRing.maximalIdeal LocOneAddI :
        FractionalIdeal LocOneAddI⁰ (FractionRing LocOneAddI)) ^ (2 - ((2 : ℕ) : ℤ)) := by
    rw [FractionalIdeal.inv_mul_mem_maximalIdeal_zpow_iff IntLocTwo (FractionRing LocOneAddI)
      LocOneAddI map_maximalIdeal_intLocTwo h2_irr 2]
    intro hmem2
    rw [zpow_ofNat, ← FractionalIdeal.coeIdeal_pow, FractionalIdeal.mem_coeIdeal] at hmem2
    obtain ⟨b, hb_mem, hb_eq⟩ := hmem2
    have hbt : b = t := IsFractionRing.injective LocOneAddI (FractionRing LocOneAddI) hb_eq
    rw [hbt] at hb_mem
    exact oneAddI_notMem_maximalIdeal_sq_locOneAddI hb_mem
  exact Algebra.isIntegralNormalBasisGenerator_of_mem_one_sub_notMem_two_sub IntLocTwo
    (FractionRing IntLocTwo) (FractionRing LocOneAddI) LocOneAddI isPGroup_gal_locOneAddI
    Nat.two_pos map_maximalIdeal_intLocTwo GaussianInt.differentValuation_locOneAddI
    adjoin_locOneAddI_oneAddI_eq_top oneAddI_mem_maximalIdeal_locOneAddI hαMem hαNotMem

/-- The wildly ramified dyadic Gaussian localization $\mathbb{Z}[i]_{(1+i)}$ admits no integral
normal basis generator over $\mathbb{Z}_{(2)}[\mathrm{Gal}]$. -/
theorem GaussianInt.not_exists_isIntegralNormalBasisGenerator_locOneAddI :
    ¬ ∃ β : FractionRing LocOneAddI,
      _root_.Algebra.IsIntegralNormalBasisGenerator IntLocTwo (FractionRing IntLocTwo)
        (FractionRing LocOneAddI)
        ((1 : Submodule LocOneAddI (FractionRing LocOneAddI)).restrictScalars IntLocTwo) β := by
  classical
  rintro ⟨β, hβ⟩
  obtain ⟨hspan, hli⟩ := _root_.Algebra.isIntegralNormalBasisGenerator_iff.mp hβ
  -- Step 1: Identify `Gal = {1, τ}` with `τ^2 = 1` and expand `1 = c 1 • β + c τ • τ β`.
  obtain ⟨τ, hτ1⟩ := exists_ne (1 : Gal(FractionRing LocOneAddI/FractionRing IntLocTwo))
  have huniv : ({1, τ} : Finset Gal(FractionRing LocOneAddI/FractionRing IntLocTwo)) =
      Finset.univ :=
    Finset.eq_univ_of_card {1, τ} (by rw [Finset.card_pair hτ1.symm, card_gal_locOneAddI])
  have hτ_sq : τ * τ = 1 := by
    have hmem : τ * τ ∈ ({1, τ} : Finset Gal(FractionRing LocOneAddI/FractionRing IntLocTwo)) :=
      huniv.symm ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact h1
    · exact (hτ1 (mul_right_cancel (Finset.mem_singleton.mp h2))).elim
  have h1_mem : (1 : FractionRing LocOneAddI) ∈
      Submodule.span IntLocTwo
        (Set.range fun g : Gal(FractionRing LocOneAddI/FractionRing IntLocTwo) ↦ g β) :=
    hspan ▸ Submodule.mem_one.mpr ⟨1, map_one _⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun IntLocTwo).mp h1_mem
  rw [← huniv, Finset.sum_pair hτ1.symm, AlgEquiv.one_apply] at hc
  -- Step 2: Apply `τ` and use linear independence to force `c τ = c 1`, so `c 1 • Tr(β) = 1`.
  have hτc := congrArg τ hc
  rw [map_add, ← IsScalarTower.algebraMap_smul (FractionRing IntLocTwo) (c 1),
    ← IsScalarTower.algebraMap_smul (FractionRing IntLocTwo) (c τ), map_smul, map_smul,
    IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, map_one,
    ← AlgEquiv.mul_apply, hτ_sq, AlgEquiv.one_apply, add_comm] at hτc
  have hzero : ∑ g : Gal(FractionRing LocOneAddI/FractionRing IntLocTwo),
      (if g = 1 then c 1 - c τ else c τ - c 1) • g β = 0 := by
    rw [← huniv, Finset.sum_pair hτ1.symm]
    simp only [↓reduceIte, hτ1, AlgEquiv.one_apply, sub_smul]
    calc c 1 • β - c τ • β + (c τ • τ β - c 1 • τ β)
      _ = (c 1 • β + c τ • τ β) - (c τ • β + c 1 • τ β) := by abel
      _ = 0 := by rw [hc, hτc, sub_self]
  have hsub0 : c 1 - c τ = 0 := by
    simpa using Fintype.linearIndependent_iff.mp hli
      (fun g ↦ if g = 1 then c 1 - c τ else c τ - c 1) hzero 1
  have hc_eq : c τ = c 1 := (sub_eq_zero.mp hsub0).symm
  rw [hc_eq] at hc
  have htr_sum : β + τ β = algebraMap (FractionRing IntLocTwo) (FractionRing LocOneAddI)
      (_root_.Algebra.trace (FractionRing IntLocTwo) (FractionRing LocOneAddI) β) := by
    rw [trace_eq_sum_automorphisms, ← huniv, Finset.sum_pair hτ1.symm, AlgEquiv.one_apply]
  have h1_tr : c 1 • _root_.Algebra.trace (FractionRing IntLocTwo) (FractionRing LocOneAddI) β =
      1 := by
    apply (algebraMap (FractionRing IntLocTwo) (FractionRing LocOneAddI)).injective
    rw [map_one, ← IsScalarTower.algebraMap_smul (FractionRing IntLocTwo) (c 1), smul_eq_mul,
      map_mul,
      ← IsScalarTower.algebraMap_apply IntLocTwo (FractionRing IntLocTwo) (FractionRing LocOneAddI),
      ← htr_sum, ← _root_.Algebra.smul_def, smul_add, hc]
  -- Step 3: `β ∈ LocOneAddI` forces `Tr(β) ∈ 2ℤ_{(2)}`, contradicting `c 1 • Tr(β) = 1`.
  have hβ_OB : β ∈ (1 : FractionalIdeal LocOneAddI⁰ (FractionRing LocOneAddI)) := by
    have hmem : β ∈ ((1 : Submodule LocOneAddI (FractionRing LocOneAddI)).restrictScalars
        IntLocTwo) :=
      hspan.symm ▸ Submodule.subset_span ⟨1, AlgEquiv.one_apply β⟩
    obtain ⟨b, hb⟩ := Submodule.mem_one.mp hmem
    exact (FractionalIdeal.mem_one_iff LocOneAddI⁰).mpr ⟨b, hb⟩
  have htr_mem : _root_.Algebra.trace (FractionRing IntLocTwo) (FractionRing LocOneAddI) β ∈
      ((IsLocalRing.maximalIdeal IntLocTwo :
        FractionalIdeal IntLocTwo⁰ (FractionRing IntLocTwo)) ^ (1 : ℤ)).coeToSubmodule := by
    rw [← FractionalIdeal.map_trace_one IntLocTwo (FractionRing IntLocTwo)
      (FractionRing LocOneAddI) LocOneAddI le_rfl map_maximalIdeal_intLocTwo
      GaussianInt.differentValuation_locOneAddI]
    exact ⟨β, hβ_OB, rfl⟩
  have h1_max : (1 : FractionRing IntLocTwo) ∈
      (IsLocalRing.maximalIdeal IntLocTwo :
        FractionalIdeal IntLocTwo⁰ (FractionRing IntLocTwo)) := by
    have hsmul := Submodule.smul_mem _ (c 1) htr_mem
    rwa [h1_tr, zpow_one, FractionalIdeal.mem_coeToSubmodule] at hsmul
  obtain ⟨m, hm_mem, hm_eq⟩ := (FractionalIdeal.mem_coeIdeal IntLocTwo⁰).mp h1_max
  have hm1 : m = 1 :=
    IsFractionRing.injective IntLocTwo (FractionRing IntLocTwo) (hm_eq.trans (map_one _).symm)
  exact (IsLocalRing.maximalIdeal.isMaximal IntLocTwo).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (hm1 ▸ hm_mem) isUnit_one)

end GaussianIntExamples

end PaperLib

end
