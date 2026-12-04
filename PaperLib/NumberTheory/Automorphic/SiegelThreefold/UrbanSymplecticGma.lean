/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Length
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symplectic Generalized Matrix Algebras, Torsion Elimination, and Congruence Equivalence

Develops $4$-block symplectic generalized matrix algebras (GMAs), Jordan--Hölder submodule
bisection, rational continuous cohomology torsion elimination, fiber-product congruence Hecke
algebras, and the bidirectional Urban--Bellaïche--Chenevier two-channel Greenberg equivalence under
standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **Jordan--Hölder Bisection**: `exists_submodule_of_length_eq`, `exists_greenberg_bisection_dMap`.
2. **Symplectic GMAs**: `FourBlockGma`, `IsSymplecticGma`, `SymplecticGmaAntiInvolution`,
   `relIdealCotangent`, `gmaTotalIdeal_eq_pairIdeal_zero_two`, and `congruenceTwoChannelGma`.
3. **Torsion Elimination**: `eq_zero_of_nsmul_eq_zero_contH1`, `HasEndoscopicRibetSelmerLift`, and
   `subsingleton_offDiagQuot_of_endoscopicRibetLift`.
4. **Congruence Equivalence**: `CongruenceHeckeAlgebra`, `congruenceAugCotangentEquiv`,
   `hidaCongruenceIdeal_congruenceHeckeAlgebra_eq_span`, and
   `hasSymplecticGmaGreenbergWitness_iff_length_le_two_mul_cotangent`.

## References

* E. Urban, *Duke Math. J.* **106** (2001), 485–525; *Astérisque* **302** (2005), 151–176.
* J. Bellaïche and G. Chenevier, *Astérisque* **324**, SMF (2009), Section 1.5 and Chapter 8.
* H. Hida, *Ann. Sci. Éc. Norm. Supér.* (4) **19** (1986), 231–273.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press (1987).
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer (2001).
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Springer-Verlag (2009).
-/

public section

noncomputable section

open IsDiscreteValuationRing

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.UrbanSymplecticGma

/-! ### 1. Jordan--Hölder Submodule Bisection and Discrete Valuation Ring Colengths -/

private theorem length_quot_eq_sub {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} {n k : ℕ} (hM : Module.length R M = (n : ℕ∞))
    (hS : Module.length R S = (k : ℕ∞)) :
    Module.length R (M ⧸ S) = ((n - k : ℕ) : ℕ∞) := by
  have hq_lt : Module.length R (M ⧸ S) < ⊤ :=
    lt_of_le_of_lt (Module.length_le_of_surjective S.mkQ S.mkQ_surjective)
      (hM ▸ ENat.natCast_lt_top n)
  have hq_coe : (ENat.toNat (Module.length R (M ⧸ S)) : ℕ∞) = Module.length R (M ⧸ S) :=
    ENat.natCast_toNat hq_lt.ne
  have hadd : Module.length R M = Module.length R S + Module.length R (M ⧸ S) :=
    Module.length_eq_add_of_exact S.subtype S.mkQ (Submodule.subtype_injective S)
      S.mkQ_surjective (LinearMap.exact_subtype_mkQ S)
  rw [hM, hS, ← hq_coe, ← Nat.cast_add] at hadd
  have hnat : n = k + ENat.toNat (Module.length R (M ⧸ S)) := ENat.natCast_inj.mp hadd
  rw [← hq_coe]
  exact congrArg Nat.cast (by omega)

/-- **Jordan--Hölder Submodule Bisection**: for any ring `R`, `R`-module `M` of finite length
`Module.length R M = (n : ℕ∞)`, and `k ≤ n`, there exists `N : Submodule R M` with
`Module.length R N = (k : ℕ∞)` and `Module.length R (M ⧸ N) = ((n - k : ℕ) : ℕ∞)`. -/
theorem exists_submodule_of_length_eq.{u, v} {R : Type u} [Ring R] {M : Type v} [AddCommGroup M]
    [Module R M] {n k : ℕ} (hlen : Module.length R M = (n : ℕ∞)) (hk : k ≤ n) :
    ∃ N : Submodule R M,
      Module.length R N = (k : ℕ∞) ∧ Module.length R (M ⧸ N) = ((n - k : ℕ) : ℕ∞) := by
  suffices hsub : ∀ {n k : ℕ} {M : Type v} [AddCommGroup M] [Module R M],
      Module.length R M = (n : ℕ∞) → k ≤ n → ∃ N : Submodule R M, Module.length R N = (k : ℕ∞) by
    obtain ⟨N, hN⟩ := hsub hlen hk
    exact ⟨N, hN, length_quot_eq_sub hlen hN⟩
  intro n
  induction n with
  | zero =>
    intro k M _ _ _ hk0
    obtain rfl := Nat.eq_zero_of_le_zero hk0
    exact ⟨⊥, Module.length_bot⟩
  | succ m ih =>
    intro k M _ _ hM hk_le
    rcases k with _ | k'
    · exact ⟨⊥, Module.length_bot⟩
    · have hfin : IsFiniteLength R M :=
        Module.length_ne_top_iff.mp (hM ▸ ENat.natCast_ne_top (m + 1))
      obtain ⟨s, hs_head, hs_last⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfin
      have hs_len : s.length = m + 1 :=
        ENat.natCast_inj.mp ((Module.length_compositionSeries s hs_head hs_last).trans hM)
      let S₀ : Submodule R M := s ⟨1, by omega⟩
      have _ : IsSimpleModule R S₀ :=
        isSimpleModule_iff_isAtom.mpr (bot_covBy_iff.mp (hs_head ▸ s.step ⟨0, by omega⟩))
      have hS₀_len : Module.length R S₀ = ((1 : ℕ) : ℕ∞) := by
        simpa only [Nat.cast_one] using Module.length_eq_one R S₀
      have hquot_len : Module.length R (M ⧸ S₀) = (m : ℕ∞) := by
        simpa only [Nat.add_sub_cancel] using length_quot_eq_sub hM hS₀_len
      obtain ⟨Nbar, hNbar⟩ := ih hquot_len (by omega : k' ≤ m)
      let N : Submodule R M := Nbar.comap S₀.mkQ
      have hS₀_le : S₀ ≤ N := fun x hx ↦ by
        change S₀.mkQ x ∈ Nbar
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S₀).mpr hx]
        exact Nbar.zero_mem
      let ι : S₀ →ₗ[R] N := Submodule.inclusion hS₀_le
      let π : N →ₗ[R] Nbar :=
        { toFun := fun x ↦ ⟨S₀.mkQ x.1, x.2⟩
          map_add' := fun x y ↦ Subtype.ext (map_add S₀.mkQ x.1 y.1)
          map_smul' := fun r x ↦ Subtype.ext (map_smul S₀.mkQ r x.1) }
      have hπ_surj : Function.Surjective π := fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx⟩ := S₀.mkQ_surjective y
        have hxN : x ∈ N := by
          change S₀.mkQ x ∈ Nbar
          rwa [hx]
        exact ⟨⟨x, hxN⟩, Subtype.ext hx⟩
      have hexact_N : Function.Exact ι π := fun ⟨x, _⟩ ↦
        ⟨fun h0 ↦ ⟨⟨x, (Submodule.Quotient.mk_eq_zero S₀).mp (congrArg Subtype.val h0)⟩, rfl⟩,
          fun ⟨⟨y, hy⟩, hyeq⟩ ↦ by
            obtain rfl : y = x := congrArg Subtype.val hyeq
            exact Subtype.ext ((Submodule.Quotient.mk_eq_zero S₀).mpr hy)⟩
      refine ⟨N, ?_⟩
      rw [Module.length_eq_add_of_exact ι π (Submodule.inclusion_injective hS₀_le) hπ_surj
        hexact_N, hS₀_len, hNbar, ← Nat.cast_add, add_comm]

/-- **Greenberg Submodule Bisection Linear Map**: for any commutative ring `𝒪`, finite-length
`𝒪`-module `M : Type u`, and `A, B : ℕ∞` with `Module.length 𝒪 M ≤ A + B`, there exists an
`𝒪`-linear map `dMap : M →ₗ[𝒪] W` with `ker` length `≤ A` and `range` length `≤ B`. -/
theorem exists_greenberg_bisection_dMap.{v, u} {𝒪 : Type v} [CommRing 𝒪] {M : Type u}
    [AddCommGroup M] [Module 𝒪 M] (hlen : Module.length 𝒪 M < ⊤) {A B : ℕ∞}
    (hle : Module.length 𝒪 M ≤ A + B) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module 𝒪 W) (dMap : M →ₗ[𝒪] W),
      Module.length 𝒪 (LinearMap.ker dMap) ≤ A ∧ Module.length 𝒪 (LinearMap.range dMap) ≤ B := by
  by_cases hA : A = ⊤
  · refine ⟨M, inferInstance, inferInstance, 0, hA ▸ le_top, ?_⟩
    rw [LinearMap.range_zero, Module.length_bot]
    exact zero_le
  · set n : ℕ := ENat.toNat (Module.length 𝒪 M)
    have hn_coe : Module.length 𝒪 M = (n : ℕ∞) := (ENat.natCast_toNat hlen.ne).symm
    set a : ℕ := ENat.toNat A
    have ha_coe : A = (a : ℕ∞) := (ENat.natCast_toNat hA).symm
    obtain ⟨N, hN_len, hQ_len⟩ := exists_submodule_of_length_eq hn_coe (Nat.min_le_left n a)
    refine ⟨M ⧸ N, inferInstance, inferInstance, N.mkQ, ?_, ?_⟩
    · rw [Submodule.ker_mkQ, hN_len, ha_coe]
      exact ENat.natCast_le_natCast.mpr (Nat.min_le_right n a)
    · rw [LinearMap.range_eq_top.mpr N.mkQ_surjective, Module.length_top, hQ_len]
      by_cases hB : B = ⊤
      · exact hB ▸ le_top
      · have hb_coe : B = (ENat.toNat B : ℕ∞) := (ENat.natCast_toNat hB).symm
        rw [hn_coe, ha_coe, hb_coe, ← Nat.cast_add] at hle
        have hnab := ENat.natCast_le_natCast.mp hle
        rw [hb_coe]
        exact ENat.natCast_le_natCast.mpr (by omega)

/-- Over a discrete valuation ring `𝒪`, the residue field `𝒪 ⧸ maximalIdeal 𝒪` has length `1`. -/
theorem dvr_length_quot_maximalIdeal (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] :
    Module.length 𝒪 (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
  exact Ideal.IsMaximal.out

/-- Over a discrete valuation ring `𝒪`, `𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k` has length `k`. -/
@[simp]
theorem dvr_length_quot_maximalIdeal_pow (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] (k : ℕ) :
    Module.length 𝒪 (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k) = (k : ℕ∞) := by
  set 𝔪 := IsLocalRing.maximalIdeal 𝒪
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Nat.cast_zero]
    exact Module.length_eq_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr rfl)
  | succ k ih =>
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
    have hmax : 𝔪 = Ideal.span {ϖ} := (irreducible_iff_uniformizer ϖ).mp hϖ
    let mulPi : 𝒪 →ₗ[𝒪] (𝒪 ⧸ 𝔪 ^ (k + 1)) :=
      (Ideal.Quotient.mkₐ 𝒪 (𝔪 ^ (k + 1))).toLinearMap.comp (LinearMap.mulLeft 𝒪 ϖ)
    have hker_le : 𝔪 ^ k ≤ LinearMap.ker mulPi := fun x hx ↦ by
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk (𝔪 ^ (k + 1)) (ϖ * x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ']
      exact Ideal.mul_mem_mul (hmax ▸ Ideal.mem_span_singleton_self ϖ) hx
    let f : (𝒪 ⧸ 𝔪 ^ k) →ₗ[𝒪] (𝒪 ⧸ 𝔪 ^ (k + 1)) := Submodule.liftQ (𝔪 ^ k) mulPi hker_le
    have hpow_le : 𝔪 ^ (k + 1) ≤ 𝔪 := Ideal.pow_le_self (Nat.succ_ne_zero k)
    let g : (𝒪 ⧸ 𝔪 ^ (k + 1)) →ₗ[𝒪] (𝒪 ⧸ 𝔪) := Submodule.factor hpow_le
    have hf_inj : Function.Injective f := fun q₁ q₂ hfq ↦ by
      obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      have hdiff : Ideal.Quotient.mk (𝔪 ^ (k + 1)) (ϖ * x₁) =
          Ideal.Quotient.mk (𝔪 ^ (k + 1)) (ϖ * x₂) := hfq
      rw [← sub_eq_zero, ← map_sub, ← mul_sub, Ideal.Quotient.eq_zero_iff_mem, hmax,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdiff
      obtain ⟨y, hy⟩ := hdiff
      have hcancel : x₁ - x₂ = ϖ ^ k * y := mul_left_cancel₀ hϖ.ne_zero (by linear_combination hy)
      have hx_mem : x₁ - x₂ ∈ 𝔪 ^ k := by
        rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact ⟨y, hcancel⟩
      exact Ideal.Quotient.eq.mpr hx_mem
    have hexact : Function.Exact f g := fun q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨fun hgx ↦ ?_, fun ⟨q₀, hq₀⟩ ↦ ?_⟩
      · change Submodule.factor hpow_le ((𝔪 ^ (k + 1)).mkQ x) = 0 at hgx
        rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmax,
          Ideal.mem_span_singleton] at hgx
        obtain ⟨y, rfl⟩ := hgx
        exact ⟨Ideal.Quotient.mk (𝔪 ^ k) y, rfl⟩
      · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q₀
        rw [← hq₀]
        change Ideal.Quotient.mk 𝔪 (ϖ * y) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, hmax]
        exact Ideal.mem_span_singleton.mpr ⟨y, rfl⟩
    rw [Module.length_eq_add_of_exact f g hf_inj (Submodule.factor_surjective hpow_le) hexact,
      ih, dvr_length_quot_maximalIdeal 𝒪, Nat.cast_add, Nat.cast_one]

/-- Every quotient of a discrete valuation ring `𝒪` by a nonzero ideal `J ≠ ⊥` has finite length. -/
theorem dvr_length_quot_ne_bot_lt_top {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {J : Ideal 𝒪} (hJ : J ≠ ⊥) :
    Module.length 𝒪 (𝒪 ⧸ J) < ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  obtain ⟨k, hk⟩ := ideal_eq_span_pow_irreducible hJ hϖ
  have hk_max : J = IsLocalRing.maximalIdeal 𝒪 ^ k := by
    rw [hk, (irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.span_singleton_pow]
  rw [(Submodule.quotEquivOfEq J _ hk_max).length_eq, dvr_length_quot_maximalIdeal_pow 𝒪 k]
  exact ENat.natCast_lt_top k

/-! ### 2. Four-Block Symplectic Generalized Matrix Algebras and Nakayama Collapse -/

/-- Fixed-point-free symplectic index involution `i ↦ 3 - i` on `Fin 4`. -/
@[expose]
def sympDualIdx (i : Fin 4) : Fin 4 := ⟨3 - i.1, by omega⟩

/-- Applying `sympDualIdx` twice is the identity on `Fin 4`. -/
@[simp]
theorem sympDualIdx_sympDualIdx (i : Fin 4) : sympDualIdx (sympDualIdx i) = i := by
  ext
  dsimp only [sympDualIdx]
  omega

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨_ + 4, hi⟩ => absurd hi (by omega)

/-- Peirce block module carrier for a $4 \times 4$ generalized matrix algebra over `R`. -/
structure FourBlockGma.{u} (R : Type u) [CommRing R] where
  /-- Peirce module $B_{i, j}$ at block pair $(i, j)$. -/
  offBlock : Fin 4 → Fin 4 → Type u
  /-- Additive commutative group structure on $B_{i, j}$. -/
  [addCommGroupBlock : ∀ i j, AddCommGroup (offBlock i j)]
  /-- Scalar `R`-module structure on $B_{i, j}$. -/
  [moduleBlock : ∀ i j, Module R (offBlock i j)]
  /-- Finite `R`-generation of each Peirce block $B_{i, j}$. -/
  [finiteBlock : ∀ i j, Module.Finite R (offBlock i j)]
  /-- Bilinear block multiplication $B_{i, k} \times B_{k, j} \to B_{i, j}$. -/
  mulBlock : ∀ i k j, offBlock i k →ₗ[R] offBlock k j →ₗ[R] offBlock i j
  /-- Diagonal trace-idempotent pairing $B_{i, j} \times B_{j, i} \to R$. -/
  diagPairing : ∀ i j, offBlock i j →ₗ[R] offBlock j i →ₗ[R] R

attribute [instance] FourBlockGma.addCommGroupBlock FourBlockGma.moduleBlock
  FourBlockGma.finiteBlock

/-- Two-sided trace ideal $I_{i, j} \subseteq R$ generated by the image of `E.diagPairing i j`. -/
@[expose]
def gmaPairIdeal {R : Type*} [CommRing R] (E : FourBlockGma R) (i j : Fin 4) : Ideal R :=
  Ideal.span {r : R | ∃ (x : E.offBlock i j) (y : E.offBlock j i), E.diagPairing i j x y = r}

/-- Total off-diagonal reducibility ideal $I_{\mathrm{tot}} = \sum_{i \ne j} I_{i, j}$ of `E`. -/
@[expose]
def gmaTotalIdeal {R : Type*} [CommRing R] (E : FourBlockGma R) : Ideal R :=
  ⨆ i : Fin 4, ⨆ j ∈ Finset.univ.erase i, gmaPairIdeal E i j

/-- Reducible two-step path submodule inside $B_{i, j}$ spanned by intermediate products. -/
@[expose]
def gmaReducibleSubmodule {R : Type*} [CommRing R] (E : FourBlockGma R) (i j : Fin 4) :
    Submodule R (E.offBlock i j) :=
  ⨆ k ∈ (Finset.univ.erase i).erase j,
    Submodule.span R
      {w : E.offBlock i j | ∃ (x : E.offBlock i k) (z : E.offBlock k j), E.mulBlock i k j x z = w}

/-- Off-diagonal Ribet extension quotient of $B_{i, j}$ modulo $\mathfrak{m} B_{i, j}$ and
reducible paths. -/
@[expose]
def gmaOffDiagQuot {R : Type*} [CommRing R] (E : FourBlockGma R) (𝔪 : Ideal R)
    (i j : Fin 4) : Type _ :=
  E.offBlock i j ⧸ (𝔪 • (⊤ : Submodule R (E.offBlock i j)) ⊔ gmaReducibleSubmodule E i j)

instance {R : Type*} [CommRing R] (E : FourBlockGma R) (𝔪 : Ideal R) (i j : Fin 4) :
    AddCommGroup (gmaOffDiagQuot E 𝔪 i j) :=
  Submodule.Quotient.addCommGroup
    (𝔪 • (⊤ : Submodule R (E.offBlock i j)) ⊔ gmaReducibleSubmodule E i j)

/-- Associative trace-symmetric symplectic GMA predicate reversing indices via `sympDualIdx`. -/
@[expose]
def IsSymplecticGma {R : Type*} [CommRing R] (E : FourBlockGma R) : Prop :=
  (∀ (i j : Fin 4) (x : E.offBlock i j) (y : E.offBlock j i),
    E.diagPairing i j x y = E.diagPairing j i y x) ∧
  (∀ (i k j : Fin 4) (x : E.offBlock i k) (z : E.offBlock k j) (y : E.offBlock j i),
    E.diagPairing i j (E.mulBlock i k j x z) y = E.diagPairing i k x (E.mulBlock k j i z y) ∧
    E.diagPairing i j (E.mulBlock i k j x z) y = E.diagPairing k j z (E.mulBlock j i k y x)) ∧
  (∀ i j : Fin 4, gmaPairIdeal E (sympDualIdx j) (sympDualIdx i) = gmaPairIdeal E i j)

/-- Symplectic anti-involution carrier mapping $B_{i, j}$ `R`-linearly onto $B_{3 - j, 3 - i}$. -/
@[ext]
structure SymplecticGmaAntiInvolution.{u} {R : Type u} [CommRing R]
    (E_gma : FourBlockGma.{u} R) where
  /-- Symplectic transpose `R`-linear isomorphism $B_{i, j} \simeq_R B_{3 - j, 3 - i}$. -/
  blockEquiv : ∀ i j : Fin 4,
    E_gma.offBlock i j ≃ₗ[R] E_gma.offBlock (sympDualIdx j) (sympDualIdx i)

/-- Compatibility predicate for `SymplecticGmaAntiInvolution` encoding trace symmetry, trace
associativity, pairing invariance, and anti-multiplicativity $\tau(x z) = \tau(z) \tau(x)$. -/
@[expose]
def IsCompatibleSymplecticAntiInvolution.{u} {R : Type u} [CommRing R]
    {E_gma : FourBlockGma.{u} R} (inv : SymplecticGmaAntiInvolution E_gma) : Prop :=
  (∀ (i j : Fin 4) (x : E_gma.offBlock i j) (y : E_gma.offBlock j i),
    E_gma.diagPairing i j x y = E_gma.diagPairing j i y x) ∧
  (∀ (i k j : Fin 4) (x : E_gma.offBlock i k) (z : E_gma.offBlock k j) (y : E_gma.offBlock j i),
    E_gma.diagPairing i j (E_gma.mulBlock i k j x z) y =
      E_gma.diagPairing i k x (E_gma.mulBlock k j i z y) ∧
    E_gma.diagPairing i j (E_gma.mulBlock i k j x z) y =
      E_gma.diagPairing k j z (E_gma.mulBlock j i k y x)) ∧
  (∀ (i j : Fin 4) (x : E_gma.offBlock i j) (y : E_gma.offBlock j i),
    E_gma.diagPairing (sympDualIdx j) (sympDualIdx i)
      (inv.blockEquiv i j x) (inv.blockEquiv j i y) = E_gma.diagPairing i j x y) ∧
  (∀ (i k j : Fin 4) (x : E_gma.offBlock i k) (z : E_gma.offBlock k j),
    inv.blockEquiv i j (E_gma.mulBlock i k j x z) =
      E_gma.mulBlock (sympDualIdx j) (sympDualIdx k) (sympDualIdx i)
        (inv.blockEquiv k j z) (inv.blockEquiv i k x))

/-- Any compatible `SymplecticGmaAntiInvolution` induces `IsSymplecticGma E_gma`. -/
theorem isSymplecticGma_of_antiInvolution.{u} {R : Type u} [CommRing R]
    {E_gma : FourBlockGma.{u} R} {inv : SymplecticGmaAntiInvolution E_gma}
    (hcompat : IsCompatibleSymplecticAntiInvolution inv) : IsSymplecticGma E_gma := by
  refine ⟨hcompat.1, hcompat.2.1, fun i j ↦ congrArg Ideal.span (Set.ext fun r ↦ ⟨?_, ?_⟩)⟩
  · rintro ⟨x', y', hxy'⟩
    refine ⟨(inv.blockEquiv i j).symm x', (inv.blockEquiv j i).symm y', ?_⟩
    rw [← hcompat.2.2.1 i j, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hxy']
  · rintro ⟨x, y, hxy⟩
    exact ⟨inv.blockEquiv i j x, inv.blockEquiv j i y, (hcompat.2.2.1 i j x y).trans hxy⟩

/-- Trace symmetry identifies opposite pair ideals `gmaPairIdeal E i j = gmaPairIdeal E j i`. -/
theorem gmaPairIdeal_symm {R : Type*} [CommRing R] (E : FourBlockGma R)
    (hsymp : IsSymplecticGma E) (i j : Fin 4) : gmaPairIdeal E i j = gmaPairIdeal E j i :=
  congrArg Ideal.span (Set.ext fun _ ↦
    ⟨fun ⟨x, y, hxy⟩ ↦ ⟨y, x, (hsymp.1 j i y x).trans hxy⟩,
     fun ⟨y, x, hyx⟩ ↦ ⟨x, y, (hsymp.1 i j x y).trans hyx⟩⟩)

/-- Symplectic duality equates `I_{2, 3} = I_{0, 1}` and `I_{1, 3} = I_{0, 2}`. -/
theorem gmaPairIdeal_sympDual_corners {R : Type*} [CommRing R] (E : FourBlockGma R)
    (hsymp : IsSymplecticGma E) :
    gmaPairIdeal E 2 3 = gmaPairIdeal E 0 1 ∧ gmaPairIdeal E 1 3 = gmaPairIdeal E 0 2 := by
  have h23 := hsymp.2.2 0 1
  have h13 := hsymp.2.2 0 2
  rw [show sympDualIdx 1 = 2 from Fin.ext rfl, show sympDualIdx 0 = 3 from Fin.ext rfl] at h23
  rw [show sympDualIdx 2 = 1 from Fin.ext rfl, show sympDualIdx 0 = 3 from Fin.ext rfl] at h13
  exact ⟨h23, h13⟩

/-- **Local Nakayama GMA Path-Factorization Bound**: over a Noetherian local ring `(R, 𝔪)`, if
`gmaOffDiagQuot E 𝔪 i j` is subsingleton, then `I_{i, j} ≤ ⨆_{k ∉ {i, j}} (I_{i, k} ⊓ I_{k, j})`. -/
theorem gmaPairIdeal_le_iSup_inf {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (E : FourBlockGma R) (hsymp : IsSymplecticGma E) (i j : Fin 4)
    (hsub : Subsingleton (gmaOffDiagQuot E (IsLocalRing.maximalIdeal R) i j)) :
    gmaPairIdeal E i j ≤
      ⨆ (k : Fin 4) (_ : k ≠ i) (_ : k ≠ j), (gmaPairIdeal E i k ⊓ gmaPairIdeal E k j) := by
  let 𝔪 : Ideal R := IsLocalRing.maximalIdeal R
  let N : Submodule R (E.offBlock i j) := gmaReducibleSubmodule E i j
  let P : Submodule R (E.offBlock i j) := 𝔪 • (⊤ : Submodule R (E.offBlock i j)) ⊔ N
  have htop_le : (⊤ : Submodule R (E.offBlock i j)) ≤ P := fun x _ ↦
    (Submodule.Quotient.mk_eq_zero P).mp
      (@Subsingleton.elim (gmaOffDiagQuot E 𝔪 i j) hsub (Submodule.Quotient.mk x) 0)
  have hnoeth : IsNoetherian R (E.offBlock i j ⧸ N) := inferInstance
  have hle_smul : (⊤ : Submodule R (E.offBlock i j ⧸ N)) ≤
      𝔪 • (⊤ : Submodule R (E.offBlock i j ⧸ N)) := fun q _ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    have hx_mem : N.mkQ x ∈ Submodule.map N.mkQ P :=
      Submodule.mem_map_of_mem (htop_le Submodule.mem_top)
    change N.mkQ x ∈ Submodule.map N.mkQ (𝔪 • (⊤ : Submodule R (E.offBlock i j)) ⊔ N) at hx_mem
    rw [Submodule.map_sup, Submodule.map_smul'', Submodule.mkQ_map_self, sup_bot_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective N)] at hx_mem
    exact hx_mem
  have hbot_quot : (⊤ : Submodule R (E.offBlock i j ⧸ N)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪 _ (hnoeth.noetherian ⊤) hle_smul
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
  have hall_in_N : ∀ x : E.offBlock i j, x ∈ N := fun x ↦
    (Submodule.Quotient.mk_eq_zero N).mp
      ((Submodule.mem_bot (R := R)).mp (hbot_quot ▸ Submodule.mem_top))
  let J : Ideal R :=
    ⨆ (k : Fin 4) (_ : k ≠ i) (_ : k ≠ j), (gmaPairIdeal E i k ⊓ gmaPairIdeal E k j)
  refine Ideal.span_le.mpr fun _ ⟨x, y, hr⟩ ↦ hr ▸ ?_
  have hN_le : N ≤ Submodule.comap ((E.diagPairing i j).flip y) J := by
    refine iSup_le fun k ↦ iSup_le fun hk_mem ↦ Submodule.span_le.mpr fun _ ⟨a, b, hw⟩ ↦ hw ▸ ?_
    change E.diagPairing i j (E.mulBlock i k j a b) y ∈ J
    have hkj : k ≠ j := (Finset.mem_erase.mp hk_mem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk_mem).2).1
    have hleft : E.diagPairing i j (E.mulBlock i k j a b) y ∈ gmaPairIdeal E i k := by
      rw [(hsymp.2.1 i k j a b y).1]
      exact Ideal.subset_span ⟨a, E.mulBlock k j i b y, rfl⟩
    have hright : E.diagPairing i j (E.mulBlock i k j a b) y ∈ gmaPairIdeal E k j := by
      rw [(hsymp.2.1 i k j a b y).2]
      exact Ideal.subset_span ⟨b, E.mulBlock j i k y a, rfl⟩
    have hle : gmaPairIdeal E i k ⊓ gmaPairIdeal E k j ≤ J :=
      le_iSup_of_le k (le_iSup_of_le hki (le_iSup_of_le hkj le_rfl))
    exact hle ⟨hleft, hright⟩
  exact hN_le (hall_in_N x)

/-- **Four-Block Symplectic GMA Total Reducibility Collapse**: over any Noetherian local ring
`(R, 𝔪)`, if `E` is symplectic and the `(0, 1)`, `(0, 3)`, and `(1, 2)` off-diagonal quotients are
subsingleton, then `gmaTotalIdeal E = gmaPairIdeal E 0 2`. -/
theorem gmaTotalIdeal_eq_pairIdeal_zero_two {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (E : FourBlockGma R) (hsymp : IsSymplecticGma E)
    (h01 : Subsingleton (gmaOffDiagQuot E (IsLocalRing.maximalIdeal R) 0 1))
    (h03 : Subsingleton (gmaOffDiagQuot E (IsLocalRing.maximalIdeal R) 0 3))
    (h12 : Subsingleton (gmaOffDiagQuot E (IsLocalRing.maximalIdeal R) 1 2)) :
    gmaTotalIdeal E = gmaPairIdeal E 0 2 := by
  obtain ⟨h23_eq, h13_eq⟩ := gmaPairIdeal_sympDual_corners E hsymp
  have hb01 : gmaPairIdeal E 0 1 ≤ gmaPairIdeal E 0 2 :=
    le_trans (gmaPairIdeal_le_iSup_inf E hsymp 0 1 h01) (iSup_le (fin4_cases
      (iSup_le fun hk0 ↦ absurd rfl hk0) (iSup_le fun _ ↦ iSup_le fun hk1 ↦ absurd rfl hk1)
      (iSup_le fun _ ↦ iSup_le fun _ ↦ inf_le_left)
      (iSup_le fun _ ↦ iSup_le fun _ ↦
        inf_le_right.trans ((gmaPairIdeal_symm E hsymp 3 1).trans h13_eq).le)))
  have hb03 : gmaPairIdeal E 0 3 ≤ gmaPairIdeal E 0 2 :=
    le_trans (gmaPairIdeal_le_iSup_inf E hsymp 0 3 h03) (iSup_le (fin4_cases
      (iSup_le fun hk0 ↦ absurd rfl hk0)
      (iSup_le fun _ ↦ iSup_le fun _ ↦ inf_le_right.trans h13_eq.le)
      (iSup_le fun _ ↦ iSup_le fun _ ↦ inf_le_left)
      (iSup_le fun _ ↦ iSup_le fun hk3 ↦ absurd rfl hk3)))
  have hb12 : gmaPairIdeal E 1 2 ≤ gmaPairIdeal E 0 2 :=
    le_trans (gmaPairIdeal_le_iSup_inf E hsymp 1 2 h12) (iSup_le (fin4_cases
      (iSup_le fun _ ↦ iSup_le fun _ ↦ inf_le_right) (iSup_le fun hk1 ↦ absurd rfl hk1)
      (iSup_le fun _ ↦ iSup_le fun hk2 ↦ absurd rfl hk2)
      (iSup_le fun _ ↦ iSup_le fun _ ↦ inf_le_left.trans h13_eq.le)))
  apply le_antisymm
  · refine iSup_le (fin4_cases ?_ ?_ ?_ ?_)
    · exact iSup_le (fin4_cases (iSup_le fun hv ↦ absurd rfl (Finset.mem_erase.mp hv).1)
        (iSup_le fun _ ↦ hb01) (iSup_le fun _ ↦ le_rfl) (iSup_le fun _ ↦ hb03))
    · exact iSup_le (fin4_cases (iSup_le fun _ ↦ (gmaPairIdeal_symm E hsymp 1 0).le.trans hb01)
        (iSup_le fun hv ↦ absurd rfl (Finset.mem_erase.mp hv).1)
        (iSup_le fun _ ↦ hb12) (iSup_le fun _ ↦ h13_eq.le))
    · exact iSup_le (fin4_cases (iSup_le fun _ ↦ (gmaPairIdeal_symm E hsymp 2 0).le)
        (iSup_le fun _ ↦ (gmaPairIdeal_symm E hsymp 2 1).le.trans hb12)
        (iSup_le fun hv ↦ absurd rfl (Finset.mem_erase.mp hv).1)
        (iSup_le fun _ ↦ h23_eq.le.trans hb01))
    · exact iSup_le (fin4_cases (iSup_le fun _ ↦ (gmaPairIdeal_symm E hsymp 3 0).le.trans hb03)
        (iSup_le fun _ ↦ ((gmaPairIdeal_symm E hsymp 3 1).trans h13_eq).le)
        (iSup_le fun _ ↦ ((gmaPairIdeal_symm E hsymp 3 2).trans h23_eq).le.trans hb01)
        (iSup_le fun hv ↦ absurd rfl (Finset.mem_erase.mp hv).1))
  · have h20 : (2 : Fin 4) ≠ 0 := fun h ↦ by
      have hv : (2 : ℕ) = 0 := congrArg Fin.val h
      omega
    exact le_iSup_of_le 0 (le_iSup_of_le 2
      (le_iSup_of_le (Finset.mem_erase.mpr ⟨h20, Finset.mem_univ _⟩) le_rfl))

/-- Relative ideal cotangent module $J / I J$ realized as `J ⧸ (I • (⊤ : Submodule R₀ J))`. -/
@[expose]
def relIdealCotangent {R₀ : Type*} [CommRing R₀] (I J : Ideal R₀) : Type _ :=
  J ⧸ (I • (⊤ : Submodule R₀ J))

instance {R₀ : Type*} [CommRing R₀] (I J : Ideal R₀) :
    AddCommGroup (relIdealCotangent I J) :=
  Submodule.Quotient.addCommGroup (I • (⊤ : Submodule R₀ J))

instance {𝒪 R₀ : Type*} [CommRing 𝒪] [CommRing R₀] [Algebra 𝒪 R₀] (I J : Ideal R₀) :
    Module 𝒪 (relIdealCotangent I J) :=
  Submodule.Quotient.module' (I • (⊤ : Submodule R₀ J))

/-- When `J = I`, `relIdealCotangent I J` is `𝒪`-linearly isomorphic to `Ideal.Cotangent I`. -/
theorem relIdealCotangentEquivCotangentOfEq (𝒪 : Type*) [CommRing 𝒪] {R₀ : Type*} [CommRing R₀]
    [Algebra 𝒪 R₀] {I J : Ideal R₀} (hJI : J = I) :
    Nonempty (relIdealCotangent I J ≃ₗ[𝒪] Ideal.Cotangent I) := by
  subst hJI
  exact ⟨{ toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ x ↦ Quotient.inductionOn' x fun _ ↦ rfl }⟩

/-- Simultaneous `(0, 2)` and `(1, 3)` pair-ideal collapse when `I_tot = I_{0, 2}`. -/
theorem pairIdeals_eq_ideal_of_total_collapse {R₀ : Type*} [CommRing R₀]
    {I : Ideal R₀} {E_gma : FourBlockGma R₀} (hsymp : IsSymplecticGma E_gma)
    (h02_le : gmaPairIdeal E_gma 0 2 ≤ I) (hI_le : I ≤ gmaTotalIdeal E_gma)
    (htot_eq : gmaTotalIdeal E_gma = gmaPairIdeal E_gma 0 2) :
    gmaPairIdeal E_gma 0 2 = I ∧ gmaPairIdeal E_gma 1 3 = I := by
  have h02 : gmaPairIdeal E_gma 0 2 = I := le_antisymm h02_le (htot_eq ▸ hI_le)
  exact ⟨h02, (gmaPairIdeal_sympDual_corners E_gma hsymp).2.trans h02⟩

/-- Matrix of ideals $(A_{i, j})_{0 \le i, j < 4}$ over `R` assigning `I` to `(0, 2)` and `(1, 3)`,
`⊤` to the diagonal and `(2, 0), (3, 1)`, and `⊥` to all opposite-parity index pairs. -/
@[expose]
def congruenceBlockIdeal {R : Type*} [CommRing R] (I : Ideal R) : Fin 4 → Fin 4 → Ideal R
  | ⟨0, _⟩, ⟨0, _⟩ => ⊤ | ⟨0, _⟩, ⟨1, _⟩ => ⊥ | ⟨0, _⟩, ⟨2, _⟩ => I | ⟨0, _⟩, ⟨3, _⟩ => ⊥
  | ⟨1, _⟩, ⟨0, _⟩ => ⊥ | ⟨1, _⟩, ⟨1, _⟩ => ⊤ | ⟨1, _⟩, ⟨2, _⟩ => ⊥ | ⟨1, _⟩, ⟨3, _⟩ => I
  | ⟨2, _⟩, ⟨0, _⟩ => ⊤ | ⟨2, _⟩, ⟨1, _⟩ => ⊥ | ⟨2, _⟩, ⟨2, _⟩ => ⊤ | ⟨2, _⟩, ⟨3, _⟩ => ⊥
  | ⟨3, _⟩, ⟨0, _⟩ => ⊥ | ⟨3, _⟩, ⟨1, _⟩ => ⊤ | ⟨3, _⟩, ⟨2, _⟩ => ⊥ | ⟨3, _⟩, ⟨3, _⟩ => ⊤
  | ⟨_ + 4, hi⟩, _ => absurd hi (by omega)
  | _, ⟨_ + 4, hj⟩ => absurd hj (by omega)

/-- Symplectic transpose invariance of `congruenceBlockIdeal` under `(i, j) ↦ (3 - j, 3 - i)`. -/
theorem congruenceBlockIdeal_sympDual {R : Type*} [CommRing R] (I : Ideal R) :
    ∀ i j : Fin 4,
      congruenceBlockIdeal I (sympDualIdx j) (sympDualIdx i) = congruenceBlockIdeal I i j
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl
  | ⟨_ + 4, hi⟩, _ => absurd hi (by omega)
  | _, ⟨_ + 4, hj⟩ => absurd hj (by omega)

private theorem mul_mem_of_left_bot {R : Type*} [CommRing R] {J : Ideal R} {x z : R}
    (hx : x ∈ (⊥ : Ideal R)) : x * z ∈ J := by
  rw [(Submodule.mem_bot (R := R)).mp hx, zero_mul]
  exact J.zero_mem

private theorem mul_mem_of_right_bot {R : Type*} [CommRing R] {J : Ideal R} {x z : R}
    (hz : z ∈ (⊥ : Ideal R)) : x * z ∈ J := by
  rw [(Submodule.mem_bot (R := R)).mp hz, mul_zero]
  exact J.zero_mem

/-- Multiplicative closure $A_{i, k} A_{k, j} \subseteq A_{i, j}$ of `congruenceBlockIdeal`. -/
theorem congruenceBlockIdeal_mul_mem {R : Type*} [CommRing R] (I : Ideal R) {x z : R} :
    ∀ (i k j : Fin 4), x ∈ congruenceBlockIdeal I i k →
      z ∈ congruenceBlockIdeal I k j → x * z ∈ congruenceBlockIdeal I i j
  | ⟨0, _⟩, _, ⟨0, _⟩, _, _ | ⟨1, _⟩, _, ⟨1, _⟩, _, _ | ⟨2, _⟩, _, ⟨0, _⟩, _, _
  | ⟨2, _⟩, _, ⟨2, _⟩, _, _ | ⟨3, _⟩, _, ⟨1, _⟩, _, _ | ⟨3, _⟩, _, ⟨3, _⟩, _, _ => Submodule.mem_top
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩, _, hz | ⟨1, _⟩, ⟨1, _⟩, ⟨3, _⟩, _, hz => I.mul_mem_left _ hz
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩, hx, _ | ⟨1, _⟩, ⟨3, _⟩, ⟨3, _⟩, hx, _ => I.mul_mem_right _ hx
  | ⟨0, _⟩, ⟨1, _⟩, _, hx, _ | ⟨0, _⟩, ⟨3, _⟩, _, hx, _ | ⟨1, _⟩, ⟨0, _⟩, _, hx, _
  | ⟨1, _⟩, ⟨2, _⟩, _, hx, _ | ⟨2, _⟩, ⟨1, _⟩, _, hx, _ | ⟨2, _⟩, ⟨3, _⟩, _, hx, _
  | ⟨3, _⟩, ⟨0, _⟩, _, hx, _ | ⟨3, _⟩, ⟨2, _⟩, _, hx, _ => mul_mem_of_left_bot hx
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, hz | ⟨0, _⟩, ⟨0, _⟩, ⟨3, _⟩, _, hz
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, hz | ⟨0, _⟩, ⟨2, _⟩, ⟨3, _⟩, _, hz
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, hz | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, hz
  | ⟨1, _⟩, ⟨3, _⟩, ⟨0, _⟩, _, hz | ⟨1, _⟩, ⟨3, _⟩, ⟨2, _⟩, _, hz
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, hz | ⟨2, _⟩, ⟨0, _⟩, ⟨3, _⟩, _, hz
  | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, hz | ⟨2, _⟩, ⟨2, _⟩, ⟨3, _⟩, _, hz
  | ⟨3, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, hz | ⟨3, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, hz
  | ⟨3, _⟩, ⟨3, _⟩, ⟨0, _⟩, _, hz | ⟨3, _⟩, ⟨3, _⟩, ⟨2, _⟩, _, hz => mul_mem_of_right_bot hz
  | ⟨_ + 4, hi⟩, _, _, _, _ => absurd hi (by omega)
  | _, ⟨_ + 4, hk⟩, _, _, _ => absurd hk (by omega)
  | _, _, ⟨_ + 4, hj⟩, _, _ => absurd hj (by omega)

/-- Canonical Bellaïche--Chenevier two-channel $4$-block ideal-matrix GMA over a Noetherian
commutative ring `R` at ideal `I`. -/
@[expose]
def congruenceTwoChannelGma.{u} (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : FourBlockGma.{u} R where
  offBlock i j := ↥(congruenceBlockIdeal I i j)
  finiteBlock i j := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (congruenceBlockIdeal I i j))
  mulBlock i k j :=
    LinearMap.mk₂ R (fun x z ↦ ⟨x.1 * z.1, congruenceBlockIdeal_mul_mem I i k j x.2 z.2⟩)
      (fun x₁ x₂ z ↦ Subtype.ext (add_mul x₁.1 x₂.1 z.1))
      (fun c x z ↦ Subtype.ext (mul_assoc c x.1 z.1))
      (fun x z₁ z₂ ↦ Subtype.ext (mul_add x.1 z₁.1 z₂.1))
      (fun c x z ↦ Subtype.ext (mul_left_comm x.1 c z.1))
  diagPairing _ _ :=
    LinearMap.mk₂ R (fun x y ↦ x.1 * y.1) (fun x₁ x₂ y ↦ add_mul x₁.1 x₂.1 y.1)
      (fun c x y ↦ mul_assoc c x.1 y.1) (fun x y₁ y₂ ↦ mul_add x.1 y₁.1 y₂.1)
      (fun c x y ↦ mul_left_comm x.1 c y.1)

/-- Diagonal trace pairing of `congruenceTwoChannelGma R I` multiplies underlying ring elements. -/
@[simp]
theorem congruenceTwoChannelGma_diagPairing.{u} {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (i j : Fin 4) (x : (congruenceTwoChannelGma R I).offBlock i j)
    (y : (congruenceTwoChannelGma R I).offBlock j i) :
    (congruenceTwoChannelGma R I).diagPairing i j x y = x.1 * y.1 := rfl

/-- Canonical `SymplecticGmaAntiInvolution` on `congruenceTwoChannelGma R I`. -/
@[expose]
def congruenceTwoChannelAntiInvolution.{u} (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : SymplecticGmaAntiInvolution (congruenceTwoChannelGma R I) where
  blockEquiv i j :=
    LinearEquiv.ofEq (congruenceBlockIdeal I i j)
      (congruenceBlockIdeal I (sympDualIdx j) (sympDualIdx i))
      (congruenceBlockIdeal_sympDual I i j).symm

/-- Compatibility of `congruenceTwoChannelAntiInvolution R I` on `congruenceTwoChannelGma R I`. -/
theorem isCompatibleSymplecticAntiInvolution_congruenceTwoChannel.{u} (R : Type u) [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) :
    IsCompatibleSymplecticAntiInvolution (congruenceTwoChannelAntiInvolution R I) := by
  refine ⟨fun _ _ x y ↦ mul_comm x.1 y.1, fun _ _ _ x z y ↦ ⟨mul_assoc x.1 z.1 y.1, ?_⟩,
    fun _ _ _ _ ↦ rfl, fun _ _ _ x z ↦ Subtype.ext (mul_comm x.1 z.1)⟩
  change (x.1 * z.1) * y.1 = z.1 * (y.1 * x.1)
  ring

private theorem subsingleton_offDiagQuot_congruenceTwoChannel_of_bot.{u} {R : Type u}
    [CommRing R] [IsNoetherianRing R] (I 𝔪 : Ideal R) {i j : Fin 4}
    (hbot : congruenceBlockIdeal I i j = ⊥) :
    Subsingleton (gmaOffDiagQuot (congruenceTwoChannelGma R I) 𝔪 i j) := by
  refine ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ ?_⟩
  have hx0 : x.1 = 0 := (Submodule.mem_bot (R := R)).mp (hbot ▸ x.2)
  have hy0 : y.1 = 0 := (Submodule.mem_bot (R := R)).mp (hbot ▸ y.2)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (hx0.trans hy0.symm))

/-- **Exact Pair Ideals and Total Ideal of `congruenceTwoChannelGma`**: over a Noetherian local ring
`R`, `congruenceTwoChannelGma R I` has `I_{0, 2} = I_{1, 3} = I_tot = I` and subsingleton `(0, 1)`,
`(0, 3)`, `(1, 2)` extension quotients. -/
theorem congruenceTwoChannelGma_pairIdeal_and_totalIdeal.{u} (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R) :
    let E_gma := congruenceTwoChannelGma R I
    let 𝔪 := IsLocalRing.maximalIdeal R
    gmaPairIdeal E_gma 0 2 = I ∧ gmaPairIdeal E_gma 1 3 = I ∧ gmaTotalIdeal E_gma = I ∧
    Subsingleton (gmaOffDiagQuot E_gma 𝔪 0 1) ∧ Subsingleton (gmaOffDiagQuot E_gma 𝔪 0 3) ∧
    Subsingleton (gmaOffDiagQuot E_gma 𝔪 1 2) := by
  let E_gma := congruenceTwoChannelGma R I
  let 𝔪 := IsLocalRing.maximalIdeal R
  have hsymp :=
    isSymplecticGma_of_antiInvolution
      (isCompatibleSymplecticAntiInvolution_congruenceTwoChannel R I)
  have h01 := subsingleton_offDiagQuot_congruenceTwoChannel_of_bot I 𝔪 (i := 0) (j := 1) rfl
  have h03 := subsingleton_offDiagQuot_congruenceTwoChannel_of_bot I 𝔪 (i := 0) (j := 3) rfl
  have h12 := subsingleton_offDiagQuot_congruenceTwoChannel_of_bot I 𝔪 (i := 1) (j := 2) rfl
  have h02 : gmaPairIdeal E_gma 0 2 = I := le_antisymm
    (Ideal.span_le.mpr fun _ ⟨x, y, hr⟩ ↦ hr ▸ I.mul_mem_right y.1 x.2)
    (fun a ha ↦ Ideal.subset_span ⟨⟨a, ha⟩, ⟨1, Submodule.mem_top⟩, mul_one a⟩)
  exact ⟨h02, (gmaPairIdeal_sympDual_corners E_gma hsymp).2.trans h02,
    (gmaTotalIdeal_eq_pairIdeal_zero_two E_gma hsymp h01 h03 h12).trans h02, h01, h03, h12⟩

/-- Block `(0, 2)` pair ideal of `congruenceTwoChannelGma R I` over a Noetherian local ring. -/
@[simp]
theorem gmaPairIdeal_congruenceTwoChannelGma_zero_two.{u} (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R) :
    gmaPairIdeal (congruenceTwoChannelGma R I) 0 2 = I :=
  (congruenceTwoChannelGma_pairIdeal_and_totalIdeal R I).1

/-- Block `(1, 3)` pair ideal of `congruenceTwoChannelGma R I` over a Noetherian local ring. -/
@[simp]
theorem gmaPairIdeal_congruenceTwoChannelGma_one_three.{u} (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R) :
    gmaPairIdeal (congruenceTwoChannelGma R I) 1 3 = I :=
  (congruenceTwoChannelGma_pairIdeal_and_totalIdeal R I).2.1

/-- Total reducibility ideal of `congruenceTwoChannelGma R I` over a Noetherian local ring. -/
@[simp]
theorem gmaTotalIdeal_congruenceTwoChannelGma.{u} (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R) :
    gmaTotalIdeal (congruenceTwoChannelGma R I) = I :=
  (congruenceTwoChannelGma_pairIdeal_and_totalIdeal R I).2.2.1

/-! ### 3. Characteristic-`ℓ` Torsion Elimination of Rational Endoscopic Ribet Lifts -/

/-- Continuous `H¹(G, V)` over a division ring `K` has no nonzero `n`-torsion when `(n : K) ≠ 0`. -/
theorem eq_zero_of_nsmul_eq_zero_contH1 {K G V : Type*} [DivisionRing K]
    [Monoid G] [TopologicalSpace G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [DistribMulAction G V] [ContinuousSMul G V]
    [Module K V] [SMulCommClass G K V] {n : ℕ} (hn : (n : K) ≠ 0)
    {c : TauCeti.ContCohomology.H1 G V} (hc : n • c = 0) : c = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | _ f =>
    rw [← QuotientAddGroup.mk_nsmul] at hc
    obtain ⟨v, hv⟩ := TauCeti.ContCohomology.mem_B1_iff.mp
      (TauCeti.ContCohomology.H1pi_eq_zero_iff.mp hc)
    apply TauCeti.ContCohomology.H1pi_eq_zero_iff.mpr
    refine TauCeti.ContCohomology.mem_B1_iff.mpr ⟨(n : K)⁻¹ • v, fun g ↦ ?_⟩
    have hfg : g • v - v = n • (f : G → V) g := hv g
    rw [smul_comm g (n : K)⁻¹ v, ← smul_sub, hfg, ← Nat.cast_smul_eq_nsmul K n,
      smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- When `(n : R) ∈ 𝔪₀`, scalar multiplication by `n` annihilates `gmaOffDiagQuot E_gma 𝔪₀ i j`. -/
theorem gmaOffDiagQuot_nsmul_eq_zero.{u} {R : Type u} [CommRing R]
    (E_gma : FourBlockGma.{u} R) {𝔪₀ : Ideal R} (i j : Fin 4)
    {n : ℕ} (hn : (n : R) ∈ 𝔪₀) (q : gmaOffDiagQuot E_gma 𝔪₀ i j) : n • q = 0 := by
  refine Quotient.inductionOn' q fun x ↦ ?_
  let P := 𝔪₀ • (⊤ : Submodule R (E_gma.offBlock i j)) ⊔ gmaReducibleSubmodule E_gma i j
  change Submodule.Quotient.mk (p := P) (n • x) = 0
  rw [Submodule.Quotient.mk_eq_zero, ← Nat.cast_smul_eq_nsmul R n x]
  exact Submodule.mem_sup_left (Submodule.smul_mem_smul hn Submodule.mem_top)

/-- An injective additive cocycle map into `(⊥ : AddSubgroup H)` forces `Subsingleton`. -/
theorem subsingleton_offDiagQuot_of_zero_selmerInj.{u} {R : Type u} [CommRing R]
    {H : Type*} [AddCommGroup H] (E_gma : FourBlockGma.{u} R) (𝔪₀ : Ideal R) (i j : Fin 4)
    (cMap : gmaOffDiagQuot E_gma 𝔪₀ i j →+ H) (hinj : Function.Injective cMap)
    (hbot : ∀ q : gmaOffDiagQuot E_gma 𝔪₀ i j, cMap q ∈ (⊥ : AddSubgroup H)) :
    Subsingleton (gmaOffDiagQuot E_gma 𝔪₀ i j) :=
  ⟨fun a b ↦ hinj ((AddSubgroup.mem_bot.mp (hbot a)).trans (AddSubgroup.mem_bot.mp (hbot b)).symm)⟩

/-- **Rational Continuous `H¹` Torsion Elimination**: if `(ℓ : R) ∈ 𝔪₀`, any injective additive
homomorphism from `gmaOffDiagQuot E_gma 𝔪₀ i j` into `H¹(G, V)` of a topological `ℚ_[ℓ]`-vector
space `V` with `G`-equivariant scalar multiplication forces `Subsingleton`. -/
theorem subsingleton_offDiagQuot_of_rationalH1Inj.{u} {R : Type u} [CommRing R]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G V : Type*} [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [DistribMulAction G V] [ContinuousSMul G V] [Module ℚ_[ℓ] V] [SMulCommClass G ℚ_[ℓ] V]
    {E_gma : FourBlockGma.{u} R} {𝔪₀ : Ideal R} {i j : Fin 4} (hℓ_mem : (ℓ : R) ∈ 𝔪₀)
    (liftH1 : gmaOffDiagQuot E_gma 𝔪₀ i j →+ TauCeti.ContCohomology.H1 G V)
    (hinj : Function.Injective liftH1) : Subsingleton (gmaOffDiagQuot E_gma 𝔪₀ i j) := by
  refine subsingleton_of_forall_eq 0 fun q ↦ ?_
  have hc_tor : ℓ • liftH1 q = 0 := by
    rw [← map_nsmul, gmaOffDiagQuot_nsmul_eq_zero E_gma i j hℓ_mem q, map_zero]
  have hc_zero :=
    eq_zero_of_nsmul_eq_zero_contH1 (K := ℚ_[ℓ]) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero) hc_tor
  exact hinj (hc_zero.trans (map_zero liftH1).symm)

/-- Endoscopic Ribet cocycle-lift predicate attaching a continuous `ℚ_[ℓ]`-vector space
representation `V` of `G`, a `TauCeti.ContCohomology.SelmerStructure` `𝓕` on `(G, V)`, and an
injective additive cohomology lift `liftH1 : gmaOffDiagQuot E_gma 𝔪₀ i j →+ H¹(G, V)` landing in
`𝓕.localCondition s` at every index `s`. -/
@[expose]
def HasEndoscopicRibetSelmerLift.{u, v} {R : Type u} [CommRing R]
    (ℓ : ℕ) [Fact ℓ.Prime] (G : Type v) [Monoid G] [TopologicalSpace G]
    (E_gma : FourBlockGma.{u} R) (𝔪₀ : Ideal R) (i j : Fin 4) : Prop :=
  ∃ (V : Type v) (_ : AddCommGroup V) (_ : TopologicalSpace V) (_ : IsTopologicalAddGroup V)
    (_ : DistribMulAction G V) (_ : ContinuousSMul G V) (_ : Module ℚ_[ℓ] V)
    (_ : SMulCommClass G ℚ_[ℓ] V) (ι : Type v) (H : ι → Type v) (_ : ∀ s, Monoid (H s))
    (_ : ∀ s, TopologicalSpace (H s)) (N : ι → Type v) (_ : ∀ s, AddCommGroup (N s))
    (_ : ∀ s, TopologicalSpace (N s)) (_ : ∀ s, IsTopologicalAddGroup (N s))
    (_ : ∀ s, DistribMulAction (H s) (N s)) (_ : ∀ s, ContinuousSMul (H s) (N s))
    (𝓕 : TauCeti.ContCohomology.SelmerStructure G V H N)
    (liftH1 : gmaOffDiagQuot E_gma 𝔪₀ i j →+ TauCeti.ContCohomology.H1 G V),
    Function.Injective liftH1 ∧
    ∀ (q : gmaOffDiagQuot E_gma 𝔪₀ i j) (s : ι),
      𝓕.localization s (liftH1 q) ∈ 𝓕.localCondition s

/-- **Characteristic-`ℓ` Torsion Elimination of Rational Endoscopic Ribet Lifts**: if `(ℓ : R) ∈
𝔪₀`, then `HasEndoscopicRibetSelmerLift ℓ G E_gma 𝔪₀ i j` forces
`Subsingleton (gmaOffDiagQuot E_gma 𝔪₀ i j)`. -/
theorem subsingleton_offDiagQuot_of_endoscopicRibetLift.{u, v} {R : Type u} [CommRing R]
    {ℓ : ℕ} [Fact ℓ.Prime] {G : Type v} [Monoid G] [TopologicalSpace G]
    {E_gma : FourBlockGma.{u} R} {𝔪₀ : Ideal R} {i j : Fin 4} (hℓ_mem : (ℓ : R) ∈ 𝔪₀)
    (hlift : HasEndoscopicRibetSelmerLift ℓ G E_gma 𝔪₀ i j) :
    Subsingleton (gmaOffDiagQuot E_gma 𝔪₀ i j) := by
  rcases hlift with
    ⟨V, hAddV, hTopV, hTGrpV, hActV, hContV, hModV, hCommV, _, _, _, _, _, _, _, _, _, _, _,
      liftH1, hinj, _⟩
  let _ : AddCommGroup V := hAddV
  let _ : TopologicalSpace V := hTopV
  let _ : IsTopologicalAddGroup V := hTGrpV
  let _ : DistribMulAction G V := hActV
  let _ : ContinuousSMul G V := hContV
  let _ : Module ℚ_[ℓ] V := hModV
  let _ : SMulCommClass G ℚ_[ℓ] V := hCommV
  exact subsingleton_offDiagQuot_of_rationalH1Inj hℓ_mem liftH1 hinj

/-- In any local ring `𝒪` module-finite over `ℤ_[ℓ]`, `(ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪`. -/
theorem natCast_ell_mem_maximalIdeal_of_padicAlgebra {ℓ : ℕ} [Fact ℓ.Prime]
    (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪] [Algebra ℤ_[ℓ] 𝒪] [Module.Finite ℤ_[ℓ] 𝒪] :
    (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  let 𝔪p : Ideal ℤ_[ℓ] := IsLocalRing.maximalIdeal ℤ_[ℓ]
  have hℓp : (ℓ : ℤ_[ℓ]) ∈ 𝔪p := by
    dsimp only [𝔪p]
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self (ℓ : ℤ_[ℓ])
  have hle : (⊤ : Submodule ℤ_[ℓ] 𝒪) ≤ 𝔪p • (⊤ : Submodule ℤ_[ℓ] 𝒪) := fun x _ ↦ by
    have hx : x = (ℓ : ℤ_[ℓ]) • (((u⁻¹ : 𝒪ˣ) : 𝒪) * x) := by
      rw [Algebra.smul_def, map_natCast, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
    exact hx ▸ Submodule.smul_mem_smul hℓp Submodule.mem_top
  have hbot : (⊤ : Submodule ℤ_[ℓ] 𝒪) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪p ⊤ Module.Finite.fg_top hle
      (IsLocalRing.ringJacobson_eq_maximalIdeal ℤ_[ℓ]).ge
  exact one_ne_zero ((Submodule.mem_bot (R := ℤ_[ℓ])).mp (hbot ▸ Submodule.mem_top))

/-- In any local `𝒪`-algebra `R₀` admitting `lam₀ : R₀ →ₐ[𝒪] 𝒪` into a module-finite local
`ℤ_[ℓ]`-algebra `𝒪`, `(ℓ : R₀) ∈ IsLocalRing.maximalIdeal R₀`. -/
theorem natCast_ell_mem_maximalIdeal_of_algHom {ℓ : ℕ} [Fact ℓ.Prime]
    {𝒪 R₀ : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] [Algebra ℤ_[ℓ] 𝒪] [Module.Finite ℤ_[ℓ] 𝒪]
    [CommRing R₀] [IsLocalRing R₀] [Algebra 𝒪 R₀] (lam₀ : R₀ →ₐ[𝒪] 𝒪) :
    (ℓ : R₀) ∈ IsLocalRing.maximalIdeal R₀ := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have huO : IsUnit (ℓ : 𝒪) := map_natCast lam₀ ℓ ▸ hu.map lam₀.toRingHom
  have hmem := natCast_ell_mem_maximalIdeal_of_padicAlgebra (ℓ := ℓ) 𝒪
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
  exact hmem huO

/-! ### 4. Augmentation Ideals, Hida Congruence Ideals, and `CongruenceHeckeAlgebra` -/

/-- Augmentation kernel ideal $I_\lambda = \ker(\lambda : R_0 \to \mathcal{O})$. -/
@[expose]
def augmentationIdeal {𝒪 R₀ : Type*} [CommRing 𝒪] [CommRing R₀] [Algebra 𝒪 R₀]
    (lam : R₀ →ₐ[𝒪] 𝒪) : Ideal R₀ := RingHom.ker lam.toRingHom

/-- Membership in `augmentationIdeal lam` is vanishing under `lam`. -/
@[simp]
theorem mem_augmentationIdeal_iff {𝒪 R₀ : Type*} [CommRing 𝒪] [CommRing R₀] [Algebra 𝒪 R₀]
    (lam : R₀ →ₐ[𝒪] 𝒪) (x : R₀) : x ∈ augmentationIdeal lam ↔ lam x = 0 := Iff.rfl

/-- Wiles--Hida congruence ideal $\eta_\lambda = \lambda(\mathrm{Ann}_{R_0}(I_\lambda)) \subseteq
\mathcal{O}$. -/
@[expose]
def hidaCongruenceIdeal {𝒪 R₀ : Type*} [CommRing 𝒪] [CommRing R₀] [Algebra 𝒪 R₀]
    (lam : R₀ →ₐ[𝒪] 𝒪) : Ideal 𝒪 :=
  Ideal.map lam.toRingHom (augmentationIdeal lam).annihilator

/-- Rank-$2$ fiber-product congruence Hecke $\mathcal{O}$-algebra representing pairs
$(x, x + \eta u) \subseteq \mathcal{O} \times \mathcal{O}$ via coordinates `(augVal, cuspSlope)`. -/
@[ext]
structure CongruenceHeckeAlgebra.{u} (𝒪 : Type u) (_η : 𝒪) : Type u where
  /-- Reducible Eisenstein augmentation projection $x \in \mathcal{O}$. -/
  augVal : 𝒪
  /-- Scaled cuspidal congruence slope $u \in \mathcal{O}$ realizing $x + \eta u$. -/
  cuspSlope : 𝒪

namespace CongruenceHeckeAlgebra

section RingAndAlgebra

variable {𝒪 : Type*} [CommRing 𝒪] {η : 𝒪}

instance : Zero (CongruenceHeckeAlgebra 𝒪 η) := ⟨⟨0, 0⟩⟩
instance : One (CongruenceHeckeAlgebra 𝒪 η) := ⟨⟨1, 0⟩⟩
instance : Add (CongruenceHeckeAlgebra 𝒪 η) :=
  ⟨fun a b ↦ ⟨a.augVal + b.augVal, a.cuspSlope + b.cuspSlope⟩⟩
instance : Neg (CongruenceHeckeAlgebra 𝒪 η) := ⟨fun a ↦ ⟨-a.augVal, -a.cuspSlope⟩⟩
instance : Sub (CongruenceHeckeAlgebra 𝒪 η) :=
  ⟨fun a b ↦ ⟨a.augVal - b.augVal, a.cuspSlope - b.cuspSlope⟩⟩
instance : Mul (CongruenceHeckeAlgebra 𝒪 η) :=
  ⟨fun a b ↦ ⟨a.augVal * b.augVal,
    a.augVal * b.cuspSlope + a.cuspSlope * b.augVal + η * a.cuspSlope * b.cuspSlope⟩⟩
instance : SMul ℕ (CongruenceHeckeAlgebra 𝒪 η) := ⟨fun n a ↦ ⟨n • a.augVal, n • a.cuspSlope⟩⟩
instance : SMul ℤ (CongruenceHeckeAlgebra 𝒪 η) := ⟨fun n a ↦ ⟨n • a.augVal, n • a.cuspSlope⟩⟩
instance : NatCast (CongruenceHeckeAlgebra 𝒪 η) := ⟨fun n ↦ ⟨(n : 𝒪), 0⟩⟩
instance : IntCast (CongruenceHeckeAlgebra 𝒪 η) := ⟨fun n ↦ ⟨(n : 𝒪), 0⟩⟩

@[simp] private theorem zero_augVal : (0 : CongruenceHeckeAlgebra 𝒪 η).augVal = 0 := rfl
@[simp] private theorem zero_cuspSlope : (0 : CongruenceHeckeAlgebra 𝒪 η).cuspSlope = 0 := rfl
@[simp] private theorem one_augVal : (1 : CongruenceHeckeAlgebra 𝒪 η).augVal = 1 := rfl
@[simp] private theorem one_cuspSlope : (1 : CongruenceHeckeAlgebra 𝒪 η).cuspSlope = 0 := rfl
@[simp] private theorem add_augVal (a b : CongruenceHeckeAlgebra 𝒪 η) :
    (a + b).augVal = a.augVal + b.augVal := rfl
@[simp] private theorem add_cuspSlope (a b : CongruenceHeckeAlgebra 𝒪 η) :
    (a + b).cuspSlope = a.cuspSlope + b.cuspSlope := rfl
@[simp] private theorem mul_augVal (a b : CongruenceHeckeAlgebra 𝒪 η) :
    (a * b).augVal = a.augVal * b.augVal := rfl

/-- Slope coordinate of multiplication in `CongruenceHeckeAlgebra 𝒪 η`. -/
@[simp]
theorem mul_cuspSlope (a b : CongruenceHeckeAlgebra 𝒪 η) :
    (a * b).cuspSlope =
      a.augVal * b.cuspSlope + a.cuspSlope * b.augVal + η * a.cuspSlope * b.cuspSlope := rfl

instance : CommRing (CongruenceHeckeAlgebra 𝒪 η) where
  add_assoc _ _ _ := CongruenceHeckeAlgebra.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := CongruenceHeckeAlgebra.ext (zero_add _) (zero_add _)
  add_zero _ := CongruenceHeckeAlgebra.ext (add_zero _) (add_zero _)
  nsmul n a := n • a
  nsmul_zero _ := CongruenceHeckeAlgebra.ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ n _ := CongruenceHeckeAlgebra.ext (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul n a := n • a
  zsmul_zero' _ := CongruenceHeckeAlgebra.ext (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' n _ :=
    CongruenceHeckeAlgebra.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ :=
    CongruenceHeckeAlgebra.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := CongruenceHeckeAlgebra.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := CongruenceHeckeAlgebra.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := CongruenceHeckeAlgebra.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  left_distrib _ _ _ := CongruenceHeckeAlgebra.ext (mul_add _ _ _) (by
    simp only [add_augVal, add_cuspSlope, mul_cuspSlope]
    ring)
  right_distrib _ _ _ := CongruenceHeckeAlgebra.ext (add_mul _ _ _) (by
    simp only [add_augVal, add_cuspSlope, mul_cuspSlope]
    ring)
  zero_mul _ := CongruenceHeckeAlgebra.ext (by simp) (by simp)
  mul_zero _ := CongruenceHeckeAlgebra.ext (by simp) (by simp)
  mul_assoc _ _ _ := CongruenceHeckeAlgebra.ext (mul_assoc _ _ _) (by
    simp only [mul_augVal, mul_cuspSlope]
    ring)
  one_mul _ := CongruenceHeckeAlgebra.ext (by simp) (by simp)
  mul_one _ := CongruenceHeckeAlgebra.ext (by simp) (by simp)
  natCast_zero := CongruenceHeckeAlgebra.ext Nat.cast_zero rfl
  natCast_succ n := CongruenceHeckeAlgebra.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := CongruenceHeckeAlgebra.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := CongruenceHeckeAlgebra.ext (Int.cast_negSucc n) neg_zero.symm
  mul_comm _ _ := CongruenceHeckeAlgebra.ext (mul_comm _ _) (by
    simp only [mul_cuspSlope]
    ring)

instance : SMul 𝒪 (CongruenceHeckeAlgebra 𝒪 η) := ⟨fun c a ↦ ⟨c * a.augVal, c * a.cuspSlope⟩⟩

instance : Algebra 𝒪 (CongruenceHeckeAlgebra 𝒪 η) where
  algebraMap :=
    { toFun := fun c ↦ ⟨c, 0⟩, map_one' := rfl, map_zero' := rfl
      map_mul' := fun x y ↦ CongruenceHeckeAlgebra.ext rfl (by
        change 0 = x * 0 + 0 * y + η * 0 * 0
        ring)
      map_add' := fun _ _ ↦ CongruenceHeckeAlgebra.ext rfl (add_zero 0).symm }
  commutes' c a := CongruenceHeckeAlgebra.ext (mul_comm _ _) (by
    change c * a.cuspSlope + 0 * a.augVal + η * 0 * a.cuspSlope =
      a.augVal * 0 + a.cuspSlope * c + η * a.cuspSlope * 0
    ring)
  smul_def' c a := CongruenceHeckeAlgebra.ext rfl (by
    change c * a.cuspSlope = c * a.cuspSlope + 0 * a.augVal + η * 0 * a.cuspSlope
    ring)

@[simp] private theorem algebraMap_augVal (c : 𝒪) :
    (algebraMap 𝒪 (CongruenceHeckeAlgebra 𝒪 η) c).augVal = c := rfl
@[simp] private theorem algebraMap_cuspSlope (c : 𝒪) :
    (algebraMap 𝒪 (CongruenceHeckeAlgebra 𝒪 η) c).cuspSlope = 0 := rfl

omit [CommRing 𝒪] in
private theorem fin2_ext {f g : Fin 2 → 𝒪} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext fun
    | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, hi⟩ => absurd hi (by omega)

private def toFin2LinearEquiv : CongruenceHeckeAlgebra 𝒪 η ≃ₗ[𝒪] (Fin 2 → 𝒪) :=
  { toFun := fun a ↦ ![a.augVal, a.cuspSlope], invFun := fun p ↦ ⟨p 0, p 1⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ fin2_ext rfl rfl
    map_add' := fun _ _ ↦ fin2_ext rfl rfl, map_smul' := fun _ _ ↦ fin2_ext rfl rfl }

instance : Module.Finite 𝒪 (CongruenceHeckeAlgebra 𝒪 η) :=
  Module.Finite.equiv toFin2LinearEquiv.symm

instance : Module.Free 𝒪 (CongruenceHeckeAlgebra 𝒪 η) :=
  Module.Free.of_equiv toFin2LinearEquiv.symm

end RingAndAlgebra

end CongruenceHeckeAlgebra

/-- Reducible Eisenstein augmentation $\lambda : \mathrm{CongruenceHeckeAlgebra}\ \mathcal{O}\ \eta
\to \mathcal{O}$ extracting `augVal`. -/
@[expose]
def congruenceAugHom (𝒪 : Type*) [CommRing 𝒪] (η : 𝒪) :
    CongruenceHeckeAlgebra 𝒪 η →ₐ[𝒪] 𝒪 :=
  { toFun := fun a ↦ a.augVal, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

/-- Evaluation of `congruenceAugHom`. -/
@[simp]
theorem congruenceAugHom_apply {𝒪 : Type*} [CommRing 𝒪] {η : 𝒪}
    (a : CongruenceHeckeAlgebra 𝒪 η) : congruenceAugHom 𝒪 η a = a.augVal := rfl

/-- Cuspidal specialization on `CongruenceHeckeAlgebra 𝒪 η` sending `(x, u)` to $x + \eta u$. -/
@[expose]
def congruenceCuspHom (𝒪 : Type*) [CommRing 𝒪] (η : 𝒪) :
    CongruenceHeckeAlgebra 𝒪 η →ₐ[𝒪] 𝒪 where
  toFun a := a.augVal + η * a.cuspSlope
  map_one' := by simp
  map_mul' _ _ := by
    simp only [CongruenceHeckeAlgebra.mul_augVal, CongruenceHeckeAlgebra.mul_cuspSlope]
    ring
  map_zero' := by simp
  map_add' _ _ := by
    simp only [CongruenceHeckeAlgebra.add_augVal, CongruenceHeckeAlgebra.add_cuspSlope]
    ring
  commutes' _ := by simp

/-- Evaluation of `congruenceCuspHom`. -/
@[simp]
theorem congruenceCuspHom_apply {𝒪 : Type*} [CommRing 𝒪] {η : 𝒪}
    (a : CongruenceHeckeAlgebra 𝒪 η) :
    congruenceCuspHom 𝒪 η a = a.augVal + η * a.cuspSlope := rfl

/-- Over any commutative ring `𝒪`, `(augmentationIdeal (congruenceAugHom 𝒪 η)).annihilator` equals
`RingHom.ker (congruenceCuspHom 𝒪 η).toRingHom`. -/
theorem annihilator_augmentationIdeal_congruenceAugHom (𝒪 : Type*) [CommRing 𝒪]
    (η : 𝒪) : (augmentationIdeal (congruenceAugHom 𝒪 η)).annihilator =
      RingHom.ker (congruenceCuspHom 𝒪 η).toRingHom := by
  ext a
  rw [Submodule.mem_annihilator, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    congruenceCuspHom_apply]
  refine ⟨fun ha ↦ ?_, fun hcusp b hb ↦ ?_⟩
  · have hmul : a * (⟨0, 1⟩ : CongruenceHeckeAlgebra 𝒪 η) = 0 := by
      simpa only [smul_eq_mul] using ha ⟨0, 1⟩ rfl
    simpa only [CongruenceHeckeAlgebra.mul_cuspSlope, CongruenceHeckeAlgebra.zero_cuspSlope,
      mul_one, mul_zero, add_zero] using congrArg CongruenceHeckeAlgebra.cuspSlope hmul
  · have hb0 : b.augVal = 0 := hb
    rw [smul_eq_mul]
    refine CongruenceHeckeAlgebra.ext (by simp [CongruenceHeckeAlgebra.mul_augVal, hb0]) ?_
    change a.augVal * b.cuspSlope + a.cuspSlope * b.augVal + η * a.cuspSlope * b.cuspSlope = 0
    rw [hb0, mul_zero, add_zero,
      show a.augVal * b.cuspSlope + η * a.cuspSlope * b.cuspSlope =
        (a.augVal + η * a.cuspSlope) * b.cuspSlope by ring, hcusp, zero_mul]

/-- **Exact Congruence Ideal of `CongruenceHeckeAlgebra`**: over any commutative ring `𝒪` and
`η : 𝒪`, `hidaCongruenceIdeal (congruenceAugHom 𝒪 η) = Ideal.span {η}`. -/
@[simp]
theorem hidaCongruenceIdeal_congruenceHeckeAlgebra_eq_span (𝒪 : Type*) [CommRing 𝒪]
    (η : 𝒪) : hidaCongruenceIdeal (congruenceAugHom 𝒪 η) = Ideal.span {η} := by
  rw [hidaCongruenceIdeal, annihilator_augmentationIdeal_congruenceAugHom]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_) ?_
  · have hcusp : a.augVal + η * a.cuspSlope = 0 := ha
    change a.augVal ∈ Ideal.span {η}
    exact Ideal.mem_span_singleton.mpr ⟨-a.cuspSlope, by linear_combination hcusp⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have hz_ker : (⟨η, -1⟩ : CongruenceHeckeAlgebra 𝒪 η) ∈
        RingHom.ker (congruenceCuspHom 𝒪 η).toRingHom := by
      change η + η * (-1 : 𝒪) = 0
      ring
    exact Ideal.mem_map_of_mem (congruenceAugHom 𝒪 η).toRingHom hz_ker

/-- Explicit `𝒪`-linear isomorphism identifying the augmentation cotangent module of
`CongruenceHeckeAlgebra 𝒪 η` with `𝒪 ⧸ Ideal.span {η}` via the cuspidal slope coordinate. -/
@[expose]
def congruenceAugCotangentEquiv (𝒪 : Type*) [CommRing 𝒪] (η : 𝒪) :
    Ideal.Cotangent (augmentationIdeal (congruenceAugHom 𝒪 η)) ≃ₗ[𝒪] (𝒪 ⧸ Ideal.span {η}) := by
  let 𝕋 := CongruenceHeckeAlgebra 𝒪 η
  let I : Ideal 𝕋 := augmentationIdeal (congruenceAugHom 𝒪 η)
  let K : Ideal 𝒪 := Ideal.span {η}
  let slopeToO : I →ₗ[𝒪] 𝒪 :=
    { toFun := fun x ↦ x.1.cuspSlope, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let phiI : I →ₗ[𝒪] (𝒪 ⧸ K) := K.mkQ.comp slopeToO
  have hphiI_ker : ((I • ⊤ : Submodule 𝕋 I).restrictScalars 𝒪) ≤ LinearMap.ker phiI :=
    fun z hz ↦ by
      rw [Submodule.restrictScalars_mem] at hz
      rw [LinearMap.mem_ker]
      refine Submodule.smul_induction_on hz (fun t ht y _ ↦ ?_)
        (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero])
      have ht0 : t.augVal = 0 := ht
      have hy0 : y.1.augVal = 0 := y.2
      change K.mkQ (t * y.1).cuspSlope = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        CongruenceHeckeAlgebra.mul_cuspSlope, ht0, hy0, zero_mul, mul_zero, zero_add, zero_add]
      exact Ideal.mem_span_singleton.mpr ⟨t.cuspSlope * y.1.cuspSlope, mul_assoc _ _ _⟩
  let fwd : I.Cotangent →ₗ[𝒪] (𝒪 ⧸ K) :=
    Submodule.liftQ ((I • ⊤ : Submodule 𝕋 I).restrictScalars 𝒪) phiI hphiI_ker
  let injO : 𝒪 →ₗ[𝒪] I :=
    { toFun := fun r ↦ ⟨⟨0, r⟩, rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (CongruenceHeckeAlgebra.ext (zero_add 0).symm rfl)
      map_smul' := fun c _ ↦ Subtype.ext (CongruenceHeckeAlgebra.ext (mul_zero c).symm rfl) }
  let psiO : 𝒪 →ₗ[𝒪] I.Cotangent :=
    { toFun := fun r ↦ I.toCotangent (injO r)
      map_add' := fun r₁ r₂ ↦ by rw [map_add, map_add]
      map_smul' := fun c r ↦ by
        rw [map_smul, RingHom.id_apply, ← IsScalarTower.algebraMap_smul 𝕋 c (injO r), map_smul,
          IsScalarTower.algebraMap_smul 𝕋 c] }
  have hpsiO_ker : K ≤ LinearMap.ker psiO := fun r hr ↦ by
    rw [LinearMap.mem_ker]
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
    change I.toCotangent ⟨⟨0, η * s⟩, rfl⟩ = 0
    rw [Ideal.toCotangent_eq_zero, pow_two]
    change (⟨0, η * s⟩ : 𝕋) ∈ I * I
    have hprod : (⟨0, η * s⟩ : 𝕋) = (⟨0, 1⟩ : 𝕋) * (⟨0, s⟩ : 𝕋) :=
      CongruenceHeckeAlgebra.ext (by simp) (by simp)
    rw [hprod]
    exact Ideal.mul_mem_mul (show (⟨0, 1⟩ : 𝕋) ∈ I from rfl) (show (⟨0, s⟩ : 𝕋) ∈ I from rfl)
  refine { fwd with invFun := Submodule.liftQ K psiO hpsiO_ker,
                    left_inv := fun z ↦ ?_, right_inv := fun q ↦ ?_ }
  · obtain ⟨y, rfl⟩ := I.toCotangent_surjective z
    exact congrArg I.toCotangent (Subtype.ext (CongruenceHeckeAlgebra.ext y.2.symm rfl))
  · obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl

/-- Evaluation of `congruenceAugCotangentEquiv` on a cotangent class. -/
@[simp]
theorem congruenceAugCotangentEquiv_toCotangent {𝒪 : Type*} [CommRing 𝒪] (η : 𝒪)
    (x : augmentationIdeal (congruenceAugHom 𝒪 η)) :
    congruenceAugCotangentEquiv 𝒪 η
        ((augmentationIdeal (congruenceAugHom 𝒪 η)).toCotangent x) =
      Submodule.Quotient.mk x.1.cuspSlope := rfl

/-- Over any Noetherian commutative ring `𝒪`, `CongruenceHeckeAlgebra 𝒪 η` is Noetherian. -/
theorem isNoetherianRing_congruenceHeckeAlgebra (𝒪 : Type*) [CommRing 𝒪] [IsNoetherianRing 𝒪]
    (η : 𝒪) : IsNoetherianRing (CongruenceHeckeAlgebra 𝒪 η) := by
  let 𝕋 := CongruenceHeckeAlgebra 𝒪 η
  have hnoethM : IsNoetherian 𝒪 𝕋 := inferInstance
  refine ⟨fun J ↦ ?_⟩
  obtain ⟨s, hs⟩ := hnoethM.noetherian (J.restrictScalars 𝒪)
  refine ⟨s, le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · have hxO : x ∈ Submodule.span 𝒪 (s : Set 𝕋) := Submodule.subset_span hx
    rwa [hs] at hxO
  · exact (Submodule.span_le.mpr Submodule.subset_span :
      Submodule.span 𝒪 (s : Set 𝕋) ≤ (Submodule.span 𝕋 (s : Set 𝕋)).restrictScalars 𝒪)
        (hs.symm ▸ hx)

/-- Over a local ring `𝒪`, when `η ∈ IsLocalRing.maximalIdeal 𝒪`, `CongruenceHeckeAlgebra 𝒪 η` is
local. -/
theorem isLocalRing_congruenceHeckeAlgebra_of_mem_maximalIdeal {𝒪 : Type*} [CommRing 𝒪]
    [IsLocalRing 𝒪] {η : 𝒪} (hη : η ∈ IsLocalRing.maximalIdeal 𝒪) :
    IsLocalRing (CongruenceHeckeAlgebra 𝒪 η) := by
  let 𝕋 := CongruenceHeckeAlgebra 𝒪 η
  have _ : Nontrivial 𝕋 :=
    ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congrArg CongruenceHeckeAlgebra.augVal h01)⟩⟩
  have hmem_max_iff : ∀ r : 𝒪, r ∈ IsLocalRing.maximalIdeal 𝒪 ↔ ¬ IsUnit r := fun r ↦ by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hunit_iff : ∀ a : 𝕋, IsUnit a ↔ IsUnit a.augVal := fun a ↦ by
    refine ⟨fun ha ↦ ha.map (congruenceAugHom 𝒪 η).toRingHom, ?_⟩
    rintro ⟨ux, hux⟩
    have hy_unit : IsUnit (a.augVal + η * a.cuspSlope) := by
      by_contra hnu
      have hmem_y := (hmem_max_iff _).mpr hnu
      have hmem_x : a.augVal ∈ IsLocalRing.maximalIdeal 𝒪 := by
        have heq : a.augVal = (a.augVal + η * a.cuspSlope) - η * a.cuspSlope := by ring
        rw [heq]
        exact Ideal.sub_mem _ hmem_y (Ideal.mul_mem_right a.cuspSlope _ hη)
      exact (hmem_max_iff _).mp hmem_x ⟨ux, hux⟩
    obtain ⟨uy, huy⟩ := hy_unit
    let b : 𝕋 := ⟨↑ux⁻¹, -((↑uy⁻¹ : 𝒪) * a.cuspSlope * ↑ux⁻¹)⟩
    have hab : a * b = 1 := CongruenceHeckeAlgebra.ext
      (by change a.augVal * ↑ux⁻¹ = 1
          rw [← hux, Units.mul_inv])
      (by change a.augVal * (-((↑uy⁻¹ : 𝒪) * a.cuspSlope * ↑ux⁻¹)) + a.cuspSlope * ↑ux⁻¹ +
              η * a.cuspSlope * (-((↑uy⁻¹ : 𝒪) * a.cuspSlope * ↑ux⁻¹)) = 0
          have hfactor :
              a.augVal * (-((↑uy⁻¹ : 𝒪) * a.cuspSlope * ↑ux⁻¹)) + a.cuspSlope * ↑ux⁻¹ +
                η * a.cuspSlope * (-((↑uy⁻¹ : 𝒪) * a.cuspSlope * ↑ux⁻¹)) =
              -((a.augVal + η * a.cuspSlope) * ↑uy⁻¹) * (a.cuspSlope * ↑ux⁻¹) +
                a.cuspSlope * ↑ux⁻¹ := by ring
          rw [hfactor, ← huy, Units.mul_inv]
          ring)
    exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, rfl⟩
  refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ mem_nonunits_iff.mpr fun hab ↦ ?_
  have ha_m := (hmem_max_iff _).mpr (mt (hunit_iff a).mpr (mem_nonunits_iff.mp ha))
  have hb_m := (hmem_max_iff _).mpr (mt (hunit_iff b).mpr (mem_nonunits_iff.mp hb))
  exact (hmem_max_iff _).mp (Ideal.add_mem _ ha_m hb_m) ((hunit_iff (a + b)).mp hab)

/-! ### 5. Bidirectional Symplectic GMA Equivalence and Congruence Realizations -/

/-- **Bellaïche--Chenevier Two-Channel Greenberg Filtration Cotangent Length Bound**: under
`gmaTotalIdeal E_gma = gmaPairIdeal E_gma 0 2` and `I_{0, 2} ≤ augmentationIdeal lam₀ ≤ I_tot`, any
`𝒪`-linear filtration `dMap : M →ₗ[𝒪] W₁₃` bounded by the `(0, 2)` and `(1, 3)` relative cotangents
satisfies `Module.length 𝒪 M ≤ 2 * Module.length 𝒪 (Ideal.Cotangent (RingHom.ker lam₀.toRingHom))`.
-/
theorem length_le_two_mul_cotangent_of_greenbergFiltration.{u}
    {𝒪 : Type*} [CommRing 𝒪] {R₀ : Type u} [CommRing R₀] [Algebra 𝒪 R₀]
    {lam₀ : R₀ →ₐ[𝒪] 𝒪} {E_gma : FourBlockGma.{u} R₀}
    {M W₁₃ : Type*} [AddCommGroup M] [Module 𝒪 M] [AddCommGroup W₁₃] [Module 𝒪 W₁₃]
    (dMap : M →ₗ[𝒪] W₁₃)
    (hker : Module.length 𝒪 (LinearMap.ker dMap) ≤
      Module.length 𝒪 (relIdealCotangent (augmentationIdeal lam₀) (gmaPairIdeal E_gma 0 2)))
    (hrange : Module.length 𝒪 (LinearMap.range dMap) ≤
      Module.length 𝒪 (relIdealCotangent (augmentationIdeal lam₀) (gmaPairIdeal E_gma 1 3)))
    (hsymp : IsSymplecticGma E_gma) (h02_le : gmaPairIdeal E_gma 0 2 ≤ augmentationIdeal lam₀)
    (haug_le : augmentationIdeal lam₀ ≤ gmaTotalIdeal E_gma)
    (htot_eq : gmaTotalIdeal E_gma = gmaPairIdeal E_gma 0 2) :
    Module.length 𝒪 M ≤
      2 * Module.length 𝒪 (Ideal.Cotangent (RingHom.ker lam₀.toRingHom)) := by
  have hexact : Function.Exact (LinearMap.ker dMap).subtype dMap.rangeRestrict := fun x ↦
    ⟨fun hx ↦ ⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val hx)⟩, rfl⟩,
      fun ⟨⟨_, hy⟩, rfl⟩ ↦ Subtype.ext (LinearMap.mem_ker.mp hy)⟩
  have hlen_add := Module.length_eq_add_of_exact (LinearMap.ker dMap).subtype dMap.rangeRestrict
    (Submodule.subtype_injective (LinearMap.ker dMap))
    (LinearMap.surjective_rangeRestrict dMap) hexact
  obtain ⟨h02_eq, h13_eq⟩ := pairIdeals_eq_ideal_of_total_collapse hsymp h02_le haug_le htot_eq
  obtain ⟨e02⟩ := relIdealCotangentEquivCotangentOfEq 𝒪 h02_eq
  obtain ⟨e13⟩ := relIdealCotangentEquivCotangentOfEq 𝒪 h13_eq
  calc Module.length 𝒪 M
      = Module.length 𝒪 (LinearMap.ker dMap) + Module.length 𝒪 (LinearMap.range dMap) := hlen_add
    _ ≤ Module.length 𝒪 (Ideal.Cotangent (augmentationIdeal lam₀)) +
          Module.length 𝒪 (Ideal.Cotangent (augmentationIdeal lam₀)) :=
        add_le_add (hker.trans_eq e02.length_eq) (hrange.trans_eq e13.length_eq)
    _ = 2 * Module.length 𝒪 (Ideal.Cotangent (RingHom.ker lam₀.toRingHom)) := (two_mul _).symm

/-- Coupled $4$-block symplectic GMA Greenberg witness predicate on `(R₀, lam₀, M)` at prime `ℓ`
and topological group `G`. -/
@[expose]
def HasSymplecticGmaGreenbergWitness.{v, u, w, t}
    {𝒪 : Type v} [CommRing 𝒪] {R₀ : Type u} [CommRing R₀] [IsLocalRing R₀] [Algebra 𝒪 R₀]
    (ℓ : ℕ) [Fact ℓ.Prime] (G : Type w) [Monoid G] [TopologicalSpace G]
    (lam₀ : R₀ →ₐ[𝒪] 𝒪) (M : Type t) [AddCommGroup M] [Module 𝒪 M] : Prop :=
  let 𝔪₀ : Ideal R₀ := IsLocalRing.maximalIdeal R₀
  let I₀ : Ideal R₀ := augmentationIdeal lam₀
  ∃ (E_gma : FourBlockGma.{u} R₀) (inv : SymplecticGmaAntiInvolution E_gma),
    IsCompatibleSymplecticAntiInvolution inv ∧
    (∃ (H₀₁ : Type u) (_ : AddCommGroup H₀₁) (cMap₀₁ : gmaOffDiagQuot E_gma 𝔪₀ 0 1 →+ H₀₁),
      Function.Injective cMap₀₁ ∧
      ∀ q : gmaOffDiagQuot E_gma 𝔪₀ 0 1, cMap₀₁ q ∈ (⊥ : AddSubgroup H₀₁)) ∧
    (¬ Subsingleton (gmaOffDiagQuot E_gma 𝔪₀ 0 3) →
      HasEndoscopicRibetSelmerLift ℓ G E_gma 𝔪₀ 0 3) ∧
    (¬ Subsingleton (gmaOffDiagQuot E_gma 𝔪₀ 1 2) →
      HasEndoscopicRibetSelmerLift ℓ G E_gma 𝔪₀ 1 2) ∧
    (gmaTotalIdeal E_gma = gmaPairIdeal E_gma 0 2 →
      gmaPairIdeal E_gma 0 2 ≤ I₀ ∧ I₀ ≤ gmaTotalIdeal E_gma ∧
      ∃ (W₁₃ : Type t) (_ : AddCommGroup W₁₃) (_ : Module 𝒪 W₁₃) (dMap : M →ₗ[𝒪] W₁₃),
        Module.length 𝒪 (LinearMap.ker dMap) ≤
          Module.length 𝒪 (relIdealCotangent I₀ (gmaPairIdeal E_gma 0 2)) ∧
        Module.length 𝒪 (LinearMap.range dMap) ≤
          Module.length 𝒪 (relIdealCotangent I₀ (gmaPairIdeal E_gma 1 3)))

/-- **Bidirectional Urban--Bellaïche--Chenevier Two-Channel Symplectic GMA Equivalence**: over any
commutative ring `𝒪`, local Noetherian `𝒪`-algebra `(R₀, 𝔪₀)` with `(ℓ : R₀) ∈ 𝔪₀`, augmentation
`lam₀ : R₀ →ₐ[𝒪] 𝒪`, and finite-length `𝒪`-module `M`, `HasSymplecticGmaGreenbergWitness ℓ G lam₀ M`
holds iff `Module.length 𝒪 M ≤ 2 * Module.length 𝒪 (Ideal.Cotangent (RingHom.ker lam₀.toRingHom))`.
-/
theorem hasSymplecticGmaGreenbergWitness_iff_length_le_two_mul_cotangent.{v, u, w, t}
    {𝒪 : Type v} [CommRing 𝒪] {R₀ : Type u} [CommRing R₀] [IsNoetherianRing R₀]
    [IsLocalRing R₀] [Algebra 𝒪 R₀] {ℓ : ℕ} [Fact ℓ.Prime] (G : Type w) [Monoid G]
    [TopologicalSpace G] (lam₀ : R₀ →ₐ[𝒪] 𝒪) (hℓ_mem : (ℓ : R₀) ∈ IsLocalRing.maximalIdeal R₀)
    {M : Type t} [AddCommGroup M] [Module 𝒪 M] (hM_lt : Module.length 𝒪 M < ⊤) :
    HasSymplecticGmaGreenbergWitness ℓ G lam₀ M ↔
      Module.length 𝒪 M ≤
        2 * Module.length 𝒪 (Ideal.Cotangent (RingHom.ker lam₀.toRingHom)) := by
  let 𝔪₀ : Ideal R₀ := IsLocalRing.maximalIdeal R₀
  let I₀ : Ideal R₀ := augmentationIdeal lam₀
  constructor
  · rintro ⟨E_gma, inv, hinv, ⟨H₀₁, hAddH₀₁, cMap₀₁, hinj₀₁, hbot₀₁⟩, hlift03, hlift12, hgreen⟩
    let _ : AddCommGroup H₀₁ := hAddH₀₁
    have hsymp : IsSymplecticGma E_gma := isSymplecticGma_of_antiInvolution hinv
    have h01 := subsingleton_offDiagQuot_of_zero_selmerInj E_gma 𝔪₀ 0 1 cMap₀₁ hinj₀₁ hbot₀₁
    have h03 : Subsingleton (gmaOffDiagQuot E_gma 𝔪₀ 0 3) := by
      by_contra hnsub
      exact hnsub (subsingleton_offDiagQuot_of_endoscopicRibetLift hℓ_mem (hlift03 hnsub))
    have h12 : Subsingleton (gmaOffDiagQuot E_gma 𝔪₀ 1 2) := by
      by_contra hnsub
      exact hnsub (subsingleton_offDiagQuot_of_endoscopicRibetLift hℓ_mem (hlift12 hnsub))
    have htot_eq := gmaTotalIdeal_eq_pairIdeal_zero_two E_gma hsymp h01 h03 h12
    obtain ⟨h02_le, haug_le, W₁₃, hAddW, hModW, dMap, hker, hrange⟩ := hgreen htot_eq
    let _ : AddCommGroup W₁₃ := hAddW
    let _ : Module 𝒪 W₁₃ := hModW
    exact length_le_two_mul_cotangent_of_greenbergFiltration dMap hker hrange hsymp h02_le haug_le
      htot_eq
  · intro hlen_le
    let E_gma : FourBlockGma.{u} R₀ := congruenceTwoChannelGma R₀ I₀
    obtain ⟨h02_eq, h13_eq, htot_eq, h01_sub, h03_sub, h12_sub⟩ :=
      congruenceTwoChannelGma_pairIdeal_and_totalIdeal R₀ I₀
    refine ⟨E_gma, congruenceTwoChannelAntiInvolution R₀ I₀,
      isCompatibleSymplecticAntiInvolution_congruenceTwoChannel R₀ I₀,
      ⟨R₀, inferInstance, 0, fun a b _ ↦ @Subsingleton.elim _ h01_sub a b,
        fun _ ↦ AddSubgroup.zero_mem ⊥⟩,
      fun h03 ↦ False.elim (h03 h03_sub), fun h12 ↦ False.elim (h12 h12_sub),
      fun _ ↦ ⟨h02_eq.le, htot_eq.ge, ?_⟩⟩
    obtain ⟨e02⟩ := relIdealCotangentEquivCotangentOfEq 𝒪 h02_eq
    obtain ⟨e13⟩ := relIdealCotangentEquivCotangentOfEq 𝒪 h13_eq
    have hle_sum : Module.length 𝒪 M ≤
        Module.length 𝒪 (relIdealCotangent I₀ (gmaPairIdeal E_gma 0 2)) +
          Module.length 𝒪 (relIdealCotangent I₀ (gmaPairIdeal E_gma 1 3)) := by
      rw [e02.length_eq, e13.length_eq, ← two_mul]
      exact hlen_le
    exact exists_greenberg_bisection_dMap hM_lt hle_sum

/-- **Bidirectional Wiles--Hida Congruence-Ideal Characterization**: when the augmentation cotangent
length equals `Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam₀)`, a coupled witness exists iff
`Module.length 𝒪 M ≤ 2 * Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam₀)`. -/
theorem hasSymplecticGmaGreenbergWitness_iff_length_le_two_mul_hidaCongruenceIdeal.{v, u, w, t}
    {𝒪 : Type v} [CommRing 𝒪] {R₀ : Type u} [CommRing R₀] [IsNoetherianRing R₀]
    [IsLocalRing R₀] [Algebra 𝒪 R₀] {ℓ : ℕ} [Fact ℓ.Prime] (G : Type w) [Monoid G]
    [TopologicalSpace G] (lam₀ : R₀ →ₐ[𝒪] 𝒪) (hℓ_mem : (ℓ : R₀) ∈ IsLocalRing.maximalIdeal R₀)
    (hcot_eq : Module.length 𝒪 (Ideal.Cotangent (RingHom.ker lam₀.toRingHom)) =
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam₀))
    {M : Type t} [AddCommGroup M] [Module 𝒪 M] (hM_lt : Module.length 𝒪 M < ⊤) :
    HasSymplecticGmaGreenbergWitness ℓ G lam₀ M ↔
      Module.length 𝒪 M ≤ 2 * Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam₀) := by
  rw [hasSymplecticGmaGreenbergWitness_iff_length_le_two_mul_cotangent G lam₀ hℓ_mem hM_lt, hcot_eq]

/-- **Bidirectional Equivalence on `CongruenceHeckeAlgebra 𝒪 η`**: over a Noetherian local ring `𝒪`
with `η, (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪`, a finite-length `𝒪`-module `M` admits a witness on
`CongruenceHeckeAlgebra 𝒪 η` iff `Module.length 𝒪 M ≤ 2 * Module.length 𝒪 (𝒪 ⧸ Ideal.span {η})`. -/
theorem hasSymplecticGmaGreenbergWitness_congruenceHeckeAlgebra_iff.{u, w, t}
    {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪] [IsLocalRing 𝒪]
    {ℓ : ℕ} [Fact ℓ.Prime] (G : Type w) [Monoid G] [TopologicalSpace G]
    {η : 𝒪} (hη : η ∈ IsLocalRing.maximalIdeal 𝒪) (hℓO : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪)
    {M : Type t} [AddCommGroup M] [Module 𝒪 M] (hM_lt : Module.length 𝒪 M < ⊤) :
    let _ : IsLocalRing (CongruenceHeckeAlgebra 𝒪 η) :=
      isLocalRing_congruenceHeckeAlgebra_of_mem_maximalIdeal hη
    HasSymplecticGmaGreenbergWitness ℓ G (congruenceAugHom 𝒪 η) M ↔
      Module.length 𝒪 M ≤ 2 * Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) := by
  dsimp only
  let _ : IsNoetherianRing (CongruenceHeckeAlgebra 𝒪 η) :=
    isNoetherianRing_congruenceHeckeAlgebra 𝒪 η
  let _ : IsLocalRing (CongruenceHeckeAlgebra 𝒪 η) :=
    isLocalRing_congruenceHeckeAlgebra_of_mem_maximalIdeal hη
  have hℓT : (ℓ : CongruenceHeckeAlgebra 𝒪 η) ∈
      IsLocalRing.maximalIdeal (CongruenceHeckeAlgebra 𝒪 η) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have huO : IsUnit (ℓ : 𝒪) :=
      map_natCast (congruenceAugHom 𝒪 η) ℓ ▸ hu.map (congruenceAugHom 𝒪 η).toRingHom
    have hmem := hℓO
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
    exact hmem huO
  rw [hasSymplecticGmaGreenbergWitness_iff_length_le_two_mul_cotangent G (congruenceAugHom 𝒪 η)
    hℓT hM_lt]
  change Module.length 𝒪 M ≤
      2 * Module.length 𝒪 (Ideal.Cotangent (augmentationIdeal (congruenceAugHom 𝒪 η))) ↔ _
  rw [(congruenceAugCotangentEquiv 𝒪 η).length_eq]

/-- **Unconditional Depth-`2 * length_𝒪(𝒪 ⧸ (η))` Producer on `CongruenceHeckeAlgebra 𝒪 η`**: over
any discrete valuation ring `𝒪` with `(ℓ : 𝒪) ∈ maximalIdeal 𝒪` and nonzero `η ∈ maximalIdeal 𝒪`,
every `M` with `Module.length 𝒪 M ≤ 2 * Module.length 𝒪 (𝒪 ⧸ Ideal.span {η})` admits a witness. -/
theorem hasSymplecticGmaGreenbergWitness_congruenceHeckeAlgebra_of_length_le_two_mul_span.{u, w, t}
    {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {ℓ : ℕ} [Fact ℓ.Prime] (G : Type w) [Monoid G] [TopologicalSpace G]
    {η : 𝒪} (hη_mem : η ∈ IsLocalRing.maximalIdeal 𝒪) (hη_ne : η ≠ 0)
    (hℓO : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪) {M : Type t} [AddCommGroup M] [Module 𝒪 M]
    (hlen_le : Module.length 𝒪 M ≤ 2 * Module.length 𝒪 (𝒪 ⧸ Ideal.span {η})) :
    let _ : IsLocalRing (CongruenceHeckeAlgebra 𝒪 η) :=
      isLocalRing_congruenceHeckeAlgebra_of_mem_maximalIdeal hη_mem
    HasSymplecticGmaGreenbergWitness ℓ G (congruenceAugHom 𝒪 η) M := by
  dsimp only
  have hspan_ne : Ideal.span {η} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact hη_ne
  have hquot_lt := dvr_length_quot_ne_bot_lt_top hspan_ne
  have htwo_lt : 2 * Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) < ⊤ := by
    rw [two_mul]
    exact ENat.add_lt_top.mpr ⟨hquot_lt, hquot_lt⟩
  exact (hasSymplecticGmaGreenbergWitness_congruenceHeckeAlgebra_iff G hη_mem hℓO
    (lt_of_le_of_lt hlen_le htwo_lt)).mpr hlen_le

/-- **Unconditional Depth-`2 e_{𝒪/ℤ_ℓ}` and Depth-`2` Realizations on
`CongruenceHeckeAlgebra 𝒪 (ℓ : 𝒪)`**: over any discrete valuation ring `𝒪` finite and free over
`ℤ_[ℓ]`, every `M` with `Module.length 𝒪 M ≤ 2 * Module.length 𝒪 (𝒪 ⧸ Ideal.span {(ℓ : 𝒪)})` (and
in particular `Module.length 𝒪 M ≤ 2`) admits a coupled symplectic GMA Greenberg witness. -/
theorem hasSymplecticGmaGreenbergWitness_congruenceHeckeAlgebra_span_ell.{u, w, t}
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Algebra ℤ_[ℓ] 𝒪] [Module.Finite ℤ_[ℓ] 𝒪] [Module.Free ℤ_[ℓ] 𝒪]
    (G : Type w) [Monoid G] [TopologicalSpace G] {M : Type t} [AddCommGroup M] [Module 𝒪 M] :
    let hℓO := natCast_ell_mem_maximalIdeal_of_padicAlgebra (ℓ := ℓ) 𝒪
    let _ : IsLocalRing (CongruenceHeckeAlgebra 𝒪 (ℓ : 𝒪)) :=
      isLocalRing_congruenceHeckeAlgebra_of_mem_maximalIdeal hℓO
    (Module.length 𝒪 M ≤ 2 * Module.length 𝒪 (𝒪 ⧸ Ideal.span {(ℓ : 𝒪)}) →
      HasSymplecticGmaGreenbergWitness ℓ G (congruenceAugHom 𝒪 (ℓ : 𝒪)) M) ∧
    (Module.length 𝒪 M ≤ 2 →
      HasSymplecticGmaGreenbergWitness ℓ G (congruenceAugHom 𝒪 (ℓ : 𝒪)) M) := by
  classical
  dsimp only
  have hℓO := natCast_ell_mem_maximalIdeal_of_padicAlgebra (ℓ := ℓ) 𝒪
  let b := Module.Free.chooseBasis ℤ_[ℓ] 𝒪
  have h1_ne : b.repr (1 : 𝒪) ≠ 0 :=
    fun h0 ↦ one_ne_zero (b.repr.injective (h0.trans (map_zero b.repr).symm))
  obtain ⟨i₀, hi₀_mem⟩ := Finsupp.support_nonempty_iff.mpr h1_ne
  have hi₀ : b.repr (1 : 𝒪) i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀_mem
  have hℓ_ne : (ℓ : 𝒪) ≠ 0 := fun h0 ↦ by
    have hsmul : (ℓ : ℤ_[ℓ]) • (1 : 𝒪) = 0 := by
      rw [Algebra.smul_def, map_natCast, h0, zero_mul]
    have hcoord := congrArg (fun v ↦ b.repr v i₀) hsmul
    simp only [map_smul, map_zero, Finsupp.coe_smul, Finsupp.coe_zero, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at hcoord
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hℓ.out.ne_zero) hi₀ hcoord
  have hspan : Module.length 𝒪 M ≤ 2 * Module.length 𝒪 (𝒪 ⧸ Ideal.span {(ℓ : 𝒪)}) →
      @HasSymplecticGmaGreenbergWitness.{u, u, w, t} 𝒪 _ (CongruenceHeckeAlgebra 𝒪 (ℓ : 𝒪)) _
        (isLocalRing_congruenceHeckeAlgebra_of_mem_maximalIdeal hℓO) _ ℓ _ G _ _
        (congruenceAugHom 𝒪 (ℓ : 𝒪)) M _ _ := fun hle ↦
    hasSymplecticGmaGreenbergWitness_congruenceHeckeAlgebra_of_length_le_two_mul_span G
      hℓO hℓ_ne hℓO hle
  refine ⟨hspan, fun hle2 ↦ hspan (hle2.trans ?_)⟩
  have hspan_le : Ideal.span {(ℓ : 𝒪)} ≤ IsLocalRing.maximalIdeal 𝒪 :=
    (Ideal.span_singleton_le_iff_mem (IsLocalRing.maximalIdeal 𝒪)).mpr hℓO
  have hge1 : (1 : ℕ∞) ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {(ℓ : 𝒪)}) := by
    rw [← dvr_length_quot_maximalIdeal 𝒪]
    exact Module.length_le_of_surjective (Submodule.factor hspan_le)
      (Submodule.factor_surjective hspan_le)
  calc (2 : ℕ∞) = 2 * 1 := (mul_one 2).symm
    _ ≤ 2 * Module.length 𝒪 (𝒪 ⧸ Ideal.span {(ℓ : 𝒪)}) := mul_le_mul_right hge1 2

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.UrbanSymplecticGma

end
