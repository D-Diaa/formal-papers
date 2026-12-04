/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ShimuraVarieties.SiegelModular
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principal Siegel Congruence Subgroups, Minkowski Rigidity, and Siegel Threefold Weight Factors

For a finite index type `I` (corresponding to genus `g = Fintype.card I`), this module develops the
arithmetic level structure of the integral symplectic group `TauCeti.GLSymplectic I ℤ`, Minkowski's
torsion-freeness theorem for congruent integral matrices at level `N ≥ 3`, the unconditional free
action of `Γ_I(N)` on the Siegel upper half-space `Matrix.SiegelUpperHalfSpace I` for `N ≥ 3`, and
the complex uniformization and vector-valued automorphic weight factors of the genus-`2` Siegel
modular threefold `𝒜_{2, N}(ℂ)` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `siegelModHom`: reduction homomorphism `Sp_{2I}(ℤ) →* Sp_{2I}(ℤ/Nℤ)` modulo `N`.
* `principalSiegelCongruenceSubgroup`: principal Siegel congruence subgroup
  `Γ_I(N) ≤ Sp_{2I}(ℤ)` consisting of integral symplectic matrices congruent entrywise to `1`
  modulo `N`.
* `siegelQuotientModHom`, `siegelQuotientToMatrixMod`: canonical group homomorphism and matrix
  embedding of `Sp_{2I}(ℤ) ⧸ Γ_I(N)` into `Sp_{2I}(ℤ/Nℤ)` and `Matrix (I ⊕ I) (I ⊕ I) (ZMod N)`.
* `SiegelThreefoldComplexPts`, `uniformizeSiegelThreefold`, `siegelLevelProj`: complex analytic
  points `Γ_2(N) \ 𝔥_2` of the genus-`2` Siegel modular threefold, canonical uniformization map,
  and level-transition projections along `N₁ ∣ N₂`.
* `gl2SymDetEnd`, `siegelWeightSpectrumEquiv`, `siegelWeightFactor`, `siegelWeightEquiv`:
  polynomial representation `Sym^{k₁ - k₂}(ℂ²) ⊗ det^{k₂}` of `GL_2(ℂ)` on homogeneous polynomial
  fibers `Fin (k₁ - k₂ + 1) → ℂ` and the associated genus-`2` automorphic weight factor.
* `slashSiegel`, `IsSiegelModularSection`: vector-valued weight-`(k₁, k₂)` right slash operator
  and modularity predicate at principal congruence level `N`.

## Main results

* `ker_siegelModHom`, `instNormalPrincipalSiegelCongruenceSubgroup`,
  `principalSiegelCongruenceSubgroup_antitone_of_dvd`, `principalSiegelCongruenceSubgroup_lcm`:
  kernel characterization, normality, divisibility anti-monotonicity, and `lcm` intersection law.
* `card_quotient_principalSiegelCongruenceSubgroup_le`,
  `card_quotient_principalSiegelCongruenceSubgroup_fin_two_le`,
  `finiteIndex_principalSiegelCongruenceSubgroup`: finite index and explicit quotient cardinality
  bounds `≤ N ^ (2 * |I|) ^ 2` (specializing to `N ^ 16` in genus `2`) for `1 ≤ N`.
* `eq_one_of_pow_eq_one_of_dvd_sub_one`, `neg_one_sq_eq_one_glSymplectic`: Minkowski's theorem
  proving that any finite-order integer matrix congruent to `1` modulo `N ≥ 3` equals `1`, together
  with sharpness at `N = 2` (`-1`) and `N = 1` (`symJ`).
* `smul_eq_self_iff_eq_one_of_three_le`, `stabilizer_principalSiegelCongruenceSubgroup_eq_bot`:
  unconditional free action of `Γ_I(N)` on `Matrix.SiegelUpperHalfSpace I` for `N ≥ 3`.
* `siegelWeightFactor_one`, `siegelWeightFactor_mul`, `finrank_siegelWeightFiber`,
  `slashSiegel_mul`, `isSiegelModularSection_iff_slashSiegel_eq`: identity normalization, exact
  `1`-cocycle associativity, fiber dimension `k₁ - k₂ + 1`, and right-slash characterization of
  vector-valued Siegel modular sections.

## References

* H. Minkowski, *Zur Theorie der positiven quadratischen Formen*, J. Reine Angew. Math. **101**
  (1887), 196–202, doi:10.1515/crll.1887.101.196.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-662-02632-8,
  MR1083353, Zbl 0744.14031.
* R. Weissauer, *Endoscopy for GSp(4) and the Cohomology of Siegel Modular Threefolds*, Lecture
  Notes in Mathematics **1968**, Springer-Verlag, Berlin, 2009,
  doi:10.1007/978-3-540-89306-6.
-/

public section

noncomputable section

open Matrix BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.PrincipallyPolarizedModuli

/-! ### 1. Principal Siegel Congruence Subgroups and Quotient Cardinality Bounds -/

section CongruenceSubgroup

/-- Scoped distributive negation on `TauCeti.GLSymplectic I R` induced by `-1 ∈ Sp_{2I}(R)`. -/
scoped instance instHasDistribNegGLSymplectic {I R : Type*} [DecidableEq I] [Fintype I]
    [CommRing R] : HasDistribNeg (TauCeti.GLSymplectic I R) where
  neg γ := ⟨-(γ : GL (I ⊕ I) R), by
    rw [TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup, Units.val_neg]
    exact SymplecticGroup.neg_mem (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp γ.2)⟩
  neg_neg γ := Subtype.ext (neg_neg (γ : GL (I ⊕ I) R))
  neg_mul γ₁ γ₂ := Subtype.ext (neg_mul (γ₁ : GL (I ⊕ I) R) (γ₂ : GL (I ⊕ I) R))
  mul_neg γ₁ γ₂ := Subtype.ext (mul_neg (γ₁ : GL (I ⊕ I) R) (γ₂ : GL (I ⊕ I) R))

/-- Underlying matrix of `-γ` in `TauCeti.GLSymplectic I R` is the entrywise negation. -/
@[simp]
theorem coe_neg_glSymplectic {I R : Type*} [DecidableEq I] [Fintype I] [CommRing R]
    (γ : TauCeti.GLSymplectic I R) :
    (((-γ : TauCeti.GLSymplectic I R) : GL (I ⊕ I) R) : Matrix (I ⊕ I) (I ⊕ I) R) =
      -(((γ : GL (I ⊕ I) R) : Matrix (I ⊕ I) (I ⊕ I) R)) := by
  rfl

variable (I : Type*) [Fintype I] [DecidableEq I]

/-- Reduction homomorphism `Sp_{2I}(ℤ) →* Sp_{2I}(ℤ/Nℤ)` modulo `N`. -/
def siegelModHom (N : ℕ) :
    TauCeti.GLSymplectic I ℤ →* TauCeti.GLSymplectic I (ZMod N) :=
  TauCeti.GLSymplectic.map I (Int.castRingHom (ZMod N))

/-- Entrywise evaluation of `siegelModHom I N` as integer reduction modulo `N`. -/
@[simp]
theorem coe_siegelModHom_apply (N : ℕ) (γ : TauCeti.GLSymplectic I ℤ) (a b : I ⊕ I) :
    (((siegelModHom I N γ : TauCeti.GLSymplectic I (ZMod N)) : GL (I ⊕ I) (ZMod N)) :
        Matrix (I ⊕ I) (I ⊕ I) (ZMod N)) a b =
      ((((γ : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ) a b : ℤ) : ZMod N) := by
  simp [siegelModHom]

private lemma mem_ker_siegelModHom_iff (N : ℕ) (γ : TauCeti.GLSymplectic I ℤ) :
    γ ∈ (siegelModHom I N).ker ↔
      ∀ a b : I ⊕ I, (N : ℤ) ∣
        ((((γ : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ) a b) -
          (1 : Matrix (I ⊕ I) (I ⊕ I) ℤ) a b) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h a b
    have hab := congrArg (fun g : TauCeti.GLSymplectic I (ZMod N) ↦
      (((g : GL (I ⊕ I) (ZMod N)) : Matrix (I ⊕ I) (I ⊕ I) (ZMod N)) a b)) h
    rw [coe_siegelModHom_apply, Subgroup.coe_one, Units.val_one] at hab
    have hone : ((1 : Matrix (I ⊕ I) (I ⊕ I) (ZMod N)) a b) =
        (((1 : Matrix (I ⊕ I) (I ⊕ I) ℤ) a b : ℤ) : ZMod N) := by
      rcases eq_or_ne a b with rfl | hne
      · simp
      · simp [Matrix.one_apply_ne hne]
    rw [hone, ← sub_eq_zero, ← Int.cast_sub] at hab
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hab
  · intro h
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (h a b)
    rw [Int.cast_sub, sub_eq_zero] at hdvd
    change (((siegelModHom I N γ : TauCeti.GLSymplectic I (ZMod N)) : GL (I ⊕ I) (ZMod N)) :
        Matrix (I ⊕ I) (I ⊕ I) (ZMod N)) a b =
      (1 : Matrix (I ⊕ I) (I ⊕ I) (ZMod N)) a b
    rw [coe_siegelModHom_apply, hdvd]
    rcases eq_or_ne a b with rfl | hne
    · simp
    · simp [Matrix.one_apply_ne hne]

/-- Principal Siegel congruence subgroup `Γ_I(N) ≤ Sp_{2I}(ℤ)` consisting of integral symplectic
matrices whose underlying `(I ⊕ I) × (I ⊕ I)` integer matrix is entrywise congruent to `1` modulo
`N`. -/
def principalSiegelCongruenceSubgroup (N : ℕ) : Subgroup (TauCeti.GLSymplectic I ℤ) :=
  (siegelModHom I N).ker.copy
    {γ | ∀ a b : I ⊕ I, (N : ℤ) ∣
      ((((γ : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ) a b) -
        (1 : Matrix (I ⊕ I) (I ⊕ I) ℤ) a b)}
    (Set.ext fun γ ↦ (mem_ker_siegelModHom_iff I N γ).symm)

variable {I}

/-- Entrywise divisibility characterization of membership in
`principalSiegelCongruenceSubgroup I N`. -/
theorem mem_principalSiegelCongruenceSubgroup_iff {N : ℕ} {γ : TauCeti.GLSymplectic I ℤ} :
    γ ∈ principalSiegelCongruenceSubgroup I N ↔
      ∀ a b : I ⊕ I, (N : ℤ) ∣
        ((((γ : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ) a b) -
          (1 : Matrix (I ⊕ I) (I ⊕ I) ℤ) a b) := by
  rfl

/-- Entrywise congruence projection for `γ ∈ principalSiegelCongruenceSubgroup I N`. -/
theorem dvd_sub_one_of_mem_principalSiegelCongruenceSubgroup {N : ℕ}
    {γ : TauCeti.GLSymplectic I ℤ} (hγ : γ ∈ principalSiegelCongruenceSubgroup I N)
    (a b : I ⊕ I) :
    (N : ℤ) ∣
      ((((γ : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ) a b) -
        (1 : Matrix (I ⊕ I) (I ⊕ I) ℤ) a b) :=
  hγ a b

/-- The kernel of `siegelModHom I N` coincides with `principalSiegelCongruenceSubgroup I N`. -/
@[simp]
theorem ker_siegelModHom (N : ℕ) :
    (siegelModHom I N).ker = principalSiegelCongruenceSubgroup I N :=
  (Subgroup.copy_eq _ _ _).symm

/-- Reduction modulo `N` is trivial if and only if `γ ∈ principalSiegelCongruenceSubgroup I N`. -/
@[simp]
theorem siegelModHom_eq_one_iff {N : ℕ} {γ : TauCeti.GLSymplectic I ℤ} :
    siegelModHom I N γ = 1 ↔ γ ∈ principalSiegelCongruenceSubgroup I N := by
  rw [← MonoidHom.mem_ker, ker_siegelModHom]

/-- An upper unipotent element `upperUnipotent S hS` lies in `Γ_I(N)` if and only if every entry
of `S` is divisible by `N`. -/
theorem upperUnipotent_mem_principalSiegelCongruenceSubgroup_iff {N : ℕ}
    {S : Matrix I I ℤ} (hS : S.IsSymm) :
    TauCeti.GLSymplectic.upperUnipotent S hS ∈ principalSiegelCongruenceSubgroup I N ↔
      ∀ i j : I, (N : ℤ) ∣ S i j := by
  rw [mem_principalSiegelCongruenceSubgroup_iff]
  constructor
  · intro h i j
    have hij := h (Sum.inl i) (Sum.inr j)
    simpa [TauCeti.GLSymplectic.coe_upperUnipotent] using hij
  · intro h a b
    rw [TauCeti.GLSymplectic.coe_upperUnipotent]
    cases a with
    | inl i =>
      cases b with
      | inl j => simp [Matrix.one_apply]
      | inr j => simpa using h i j
    | inr i =>
      cases b with
      | inl j => simp
      | inr j => simp [Matrix.one_apply]

/-- At level `N = 1`, the principal Siegel congruence subgroup is the full integral symplectic
group `⊤`. -/
@[simp]
theorem principalSiegelCongruenceSubgroup_one_eq_top :
    principalSiegelCongruenceSubgroup I 1 = ⊤ := by
  ext γ
  simp only [mem_principalSiegelCongruenceSubgroup_iff, Subgroup.mem_top, iff_true]
  intro a b
  exact one_dvd _

/-- At level `N = 0`, the principal Siegel congruence subgroup is the trivial subgroup `⊥`. -/
@[simp]
theorem principalSiegelCongruenceSubgroup_zero_eq_bot :
    principalSiegelCongruenceSubgroup I 0 = ⊥ := by
  ext γ
  rw [mem_principalSiegelCongruenceSubgroup_iff, Subgroup.mem_bot]
  constructor
  · intro h
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    have hab := zero_dvd_iff.mp (by simpa using h a b)
    exact sub_eq_zero.mp hab
  · rintro rfl a b
    simp

/-- Normality instance for `principalSiegelCongruenceSubgroup I N` inside `Sp_{2I}(ℤ)`. -/
instance instNormalPrincipalSiegelCongruenceSubgroup (N : ℕ) :
    (principalSiegelCongruenceSubgroup I N).Normal := by
  rw [← ker_siegelModHom]
  infer_instance

/-- Explicit theorem witnessing normality of `principalSiegelCongruenceSubgroup I N`. -/
theorem normal_principalSiegelCongruenceSubgroup (N : ℕ) :
    (principalSiegelCongruenceSubgroup I N).Normal :=
  inferInstance

/-- Divisibility anti-monotonicity: `N₁ ∣ N₂` implies `Γ_I(N₂) ≤ Γ_I(N₁)`. -/
theorem principalSiegelCongruenceSubgroup_antitone_of_dvd {N₁ N₂ : ℕ} (h : N₁ ∣ N₂) :
    principalSiegelCongruenceSubgroup I N₂ ≤ principalSiegelCongruenceSubgroup I N₁ := by
  intro γ hγ a b
  exact dvd_trans (Int.ofNat_dvd.mpr h) (hγ a b)

/-- Intersection law for principal Siegel congruence subgroups:
`Γ_I(lcm(N₁, N₂)) = Γ_I(N₁) ⊓ Γ_I(N₂)`. -/
@[simp]
theorem principalSiegelCongruenceSubgroup_lcm (N₁ N₂ : ℕ) :
    principalSiegelCongruenceSubgroup I (Nat.lcm N₁ N₂) =
      principalSiegelCongruenceSubgroup I N₁ ⊓ principalSiegelCongruenceSubgroup I N₂ := by
  ext γ
  rw [Subgroup.mem_inf, mem_principalSiegelCongruenceSubgroup_iff,
    mem_principalSiegelCongruenceSubgroup_iff, mem_principalSiegelCongruenceSubgroup_iff]
  constructor
  · intro h
    exact ⟨fun a b ↦ dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left N₁ N₂)) (h a b),
      fun a b ↦ dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right N₁ N₂)) (h a b)⟩
  · rintro ⟨h₁, h₂⟩ a b
    exact Int.natCast_dvd.mpr
      (Nat.lcm_dvd (Int.natCast_dvd.mp (h₁ a b)) (Int.natCast_dvd.mp (h₂ a b)))

variable (I) in
/-- Injective group homomorphism `(Sp_{2I}(ℤ) ⧸ Γ_I(N)) →* Sp_{2I}(ℤ/Nℤ)` descended from reduction
modulo `N`. -/
def siegelQuotientModHom (N : ℕ) :
    (TauCeti.GLSymplectic I ℤ ⧸ principalSiegelCongruenceSubgroup I N) →*
      TauCeti.GLSymplectic I (ZMod N) :=
  QuotientGroup.lift (principalSiegelCongruenceSubgroup I N) (siegelModHom I N)
    fun _ hγ ↦ siegelModHom_eq_one_iff.mpr hγ

/-- Evaluation of `siegelQuotientModHom I N` on a coset `QuotientGroup.mk γ`. -/
@[simp]
theorem siegelQuotientModHom_mk (N : ℕ) (γ : TauCeti.GLSymplectic I ℤ) :
    siegelQuotientModHom I N (QuotientGroup.mk γ) = siegelModHom I N γ := by
  rfl

/-- Injectivity of `siegelQuotientModHom I N`. -/
theorem siegelQuotientModHom_injective (N : ℕ) :
    Function.Injective (siegelQuotientModHom I N) := by
  intro x y hxy
  induction x using QuotientGroup.induction_on with | H γ₁ =>
  induction y using QuotientGroup.induction_on with | H γ₂ =>
  rw [QuotientGroup.eq]
  rw [siegelQuotientModHom_mk, siegelQuotientModHom_mk] at hxy
  rw [← siegelModHom_eq_one_iff, map_mul, map_inv, hxy, inv_mul_cancel]

variable (I) in
/-- Canonical embedding of the quotient `Sp_{2I}(ℤ) ⧸ Γ_I(N)` into
`Matrix (I ⊕ I) (I ⊕ I) (ZMod N)`. -/
def siegelQuotientToMatrixMod (N : ℕ)
    (q : TauCeti.GLSymplectic I ℤ ⧸ principalSiegelCongruenceSubgroup I N) :
    Matrix (I ⊕ I) (I ⊕ I) (ZMod N) :=
  ((siegelQuotientModHom I N q : TauCeti.GLSymplectic I (ZMod N)) : GL (I ⊕ I) (ZMod N))

/-- Injectivity of `siegelQuotientToMatrixMod I N` into `(I ⊕ I) × (I ⊕ I)` matrices over
`ZMod N`. -/
theorem siegelQuotientToMatrixMod_injective (N : ℕ) :
    Function.Injective (siegelQuotientToMatrixMod I N) := by
  intro q₁ q₂ hq
  apply siegelQuotientModHom_injective
  apply Subtype.ext
  apply Units.ext
  exact hq

/-- Explicit cardinality bound `Nat.card (Sp_{2I}(ℤ) ⧸ Γ_I(N)) ≤ N ^ (2 * |I|) ^ 2` for `1 ≤ N`. -/
theorem card_quotient_principalSiegelCongruenceSubgroup_le {N : ℕ} (hN : 1 ≤ N) :
    Nat.card (TauCeti.GLSymplectic I ℤ ⧸ principalSiegelCongruenceSubgroup I N) ≤
      N ^ (2 * Fintype.card I) ^ 2 := by
  have _ : NeZero N := ⟨by omega⟩
  have hle := Nat.card_le_card_of_injective (siegelQuotientToMatrixMod I N)
    (siegelQuotientToMatrixMod_injective (I := I) N)
  have hmat : Nat.card (Matrix (I ⊕ I) (I ⊕ I) (ZMod N)) = N ^ (2 * Fintype.card I) ^ 2 := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card ((I ⊕ I) → (I ⊕ I) → ZMod N) = _
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul, Fintype.card_sum,
      ← two_mul, ← sq]
  rwa [hmat] at hle

/-- Finite index of `principalSiegelCongruenceSubgroup I N` in `Sp_{2I}(ℤ)` for `1 ≤ N`. -/
theorem finiteIndex_principalSiegelCongruenceSubgroup {N : ℕ} (hN : 1 ≤ N) :
    (principalSiegelCongruenceSubgroup I N).FiniteIndex := by
  have _ : NeZero N := ⟨by omega⟩
  have _ : Finite (TauCeti.GLSymplectic I ℤ ⧸ principalSiegelCongruenceSubgroup I N) :=
    Finite.of_injective (siegelQuotientToMatrixMod I N)
      (siegelQuotientToMatrixMod_injective (I := I) N)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Subgroup index bound `(principalSiegelCongruenceSubgroup I N).index ≤ N ^ (2 * |I|) ^ 2` for
`1 ≤ N`. -/
theorem index_principalSiegelCongruenceSubgroup_le {N : ℕ} (hN : 1 ≤ N) :
    (principalSiegelCongruenceSubgroup I N).index ≤ N ^ (2 * Fintype.card I) ^ 2 := by
  rw [Subgroup.index]
  exact card_quotient_principalSiegelCongruenceSubgroup_le hN

/-- Genus-`2` specialization: `Nat.card (Sp_4(ℤ) ⧸ Γ_2(N)) ≤ N ^ 16` for `1 ≤ N`. -/
theorem card_quotient_principalSiegelCongruenceSubgroup_fin_two_le {N : ℕ} (hN : 1 ≤ N) :
    Nat.card (TauCeti.GLSymplectic (Fin 2) ℤ ⧸ principalSiegelCongruenceSubgroup (Fin 2) N) ≤
      N ^ 16 := by
  simpa using card_quotient_principalSiegelCongruenceSubgroup_le (I := Fin 2) hN

/-- Genus-`2` index bound: `(principalSiegelCongruenceSubgroup (Fin 2) N).index ≤ N ^ 16` for
`1 ≤ N`. -/
theorem index_principalSiegelCongruenceSubgroup_fin_two_le {N : ℕ} (hN : 1 ≤ N) :
    (principalSiegelCongruenceSubgroup (Fin 2) N).index ≤ N ^ 16 := by
  simpa using index_principalSiegelCongruenceSubgroup_le (I := Fin 2) hN

end CongruenceSubgroup

/-! ### 2. Minkowski--Serre Torsion-Freeness for `N ≥ 3`, Sharpness, and Free Siegel Action -/

section MinkowskiTorsionFree

private lemma four_dvd_or_exists_odd_prime_dvd {N : ℕ} (hN : 3 ≤ N) :
    4 ∣ N ∨ ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ N := by
  by_cases h4 : 4 ∣ N
  · exact Or.inl h4
  · right
    by_cases h2 : 2 ∣ N
    · obtain ⟨m, rfl⟩ := h2
      have hm2 : ¬ (2 ∣ m) := fun hm ↦ h4 (by
        obtain ⟨k, rfl⟩ := hm
        exact ⟨k, by ring⟩)
      have hm_ge : 2 ≤ m := by omega
      refine ⟨m.minFac, Nat.minFac_prime (by omega), ?_, dvd_mul_of_dvd_right m.minFac_dvd 2⟩
      have hq2 := (Nat.minFac_prime (n := m) (by omega)).two_le
      have hne : m.minFac ≠ 2 := fun heq ↦ hm2 (heq ▸ m.minFac_dvd)
      omega
    · refine ⟨N.minFac, Nat.minFac_prime (by omega), ?_, N.minFac_dvd⟩
      have hq2 := (Nat.minFac_prime (n := N) (by omega)).two_le
      have hne : N.minFac ≠ 2 := fun heq ↦ h2 (heq ▸ N.minFac_dvd)
      omega

private lemma dvd_pow_sub_one_of_dvd_sub_one {J : Type*} [Fintype J] [DecidableEq J] {M : ℤ}
    {A : Matrix J J ℤ} (hA : ∀ i j, M ∣ (A i j - (1 : Matrix J J ℤ) i j)) (k : ℕ) :
    ∀ i j, M ∣ ((A ^ k) i j - (1 : Matrix J J ℤ) i j) := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, sub_self]
    exact dvd_zero M
  | succ k ih =>
    intro i j
    have hdecomp : A ^ (k + 1) - 1 = (A ^ k - 1) * A + (A - 1) := by
      rw [pow_succ, sub_mul, Matrix.one_mul, sub_add_sub_cancel]
    have hij := congrFun (congrFun hdecomp i) j
    change (A ^ (k + 1)) i j - (1 : Matrix J J ℤ) i j =
      ((A ^ k - 1) * A) i j + (A i j - (1 : Matrix J J ℤ) i j) at hij
    rw [hij, Matrix.mul_apply]
    refine dvd_add (Finset.dvd_sum fun l _ ↦ ?_) (hA i j)
    exact dvd_mul_of_dvd_left (ih i l) (A l j)

private lemma sum_range_succ_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) {p : ℕ}
    (hp : 2 ≤ p) :
    ∑ m ∈ Finset.range (p + 1), f m = f 0 + f 1 + ∑ m ∈ Finset.Ico 2 (p + 1), f m := by
  have hset : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0 : 0 ∉ insert 1 (Finset.Ico 2 (p + 1)) := by
    simp
  have h1 : 1 ∉ Finset.Ico 2 (p + 1) := by
    simp
  rw [hset, Finset.sum_insert h0, Finset.sum_insert h1, add_assoc]

private lemma matrix_mul_natCast_apply {J : Type*} [Fintype J] [DecidableEq J]
    (X : Matrix J J ℤ) (n : ℕ) (i j : J) :
    (X * (n : Matrix J J ℤ)) i j = X i j * (n : ℤ) := by
  have hn : (n : Matrix J J ℤ) = n • (1 : Matrix J J ℤ) := by simp
  rw [hn, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, nsmul_eq_mul, mul_comm]

private lemma dvd_pow_succ_of_prime_pow_eq_one {J : Type*} [Fintype J] [DecidableEq J]
    {p q v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqv : (3 ≤ q ∧ 1 ≤ v) ∨ (q = 2 ∧ 2 ≤ v))
    {B : Matrix J J ℤ} (hBp : B ^ p = 1)
    (hdvd : ∀ i j, ((q : ℤ) ^ v) ∣ (B i j - (1 : Matrix J J ℤ) i j)) :
    ∀ i j, ((q : ℤ) ^ (v + 1)) ∣ (B i j - (1 : Matrix J J ℤ) i j) := by
  -- Step 1: Write `B = q^v • C + 1` and expand `(q^v • C + 1)^p = 1` via `Commute.add_pow`.
  have hv_pos : 1 ≤ v := by
    rcases hqv with ⟨_, hv⟩ | ⟨_, hv⟩
    · exact hv
    · omega
  let C : Matrix J J ℤ := Matrix.of fun i j ↦ (B i j - (1 : Matrix J J ℤ) i j) / ((q : ℤ) ^ v)
  have hBC_entry : ∀ i j, B i j - (1 : Matrix J J ℤ) i j = (q : ℤ) ^ v * C i j := fun i j ↦
    (Int.mul_ediv_cancel' (hdvd i j)).symm
  have hBC : B = ((q : ℤ) ^ v) • C + 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hBC_entry i j, sub_add_cancel]
  have hexp : (((q : ℤ) ^ v) • C + 1) ^ p = 1 := by rw [← hBC, hBp]
  rw [(Commute.one_right (((q : ℤ) ^ v) • C)).add_pow p, sum_range_succ_two _ hp.two_le] at hexp
  have hf0 : (((q : ℤ) ^ v) • C) ^ 0 * (1 : Matrix J J ℤ) ^ (p - 0) *
      (p.choose 0 : Matrix J J ℤ) = 1 := by
    simp
  have hf1 : (((q : ℤ) ^ v) • C) ^ 1 * (1 : Matrix J J ℤ) ^ (p - 1) *
      (p.choose 1 : Matrix J J ℤ) = (((q : ℤ) ^ v) • C) * (p : Matrix J J ℤ) := by
    simp
  rw [hf0, hf1] at hexp
  intro i j
  have hentry := congrFun (congrFun hexp i) j
  simp only [Matrix.add_apply, Matrix.sum_apply] at hentry
  rw [matrix_mul_natCast_apply, Matrix.smul_apply, smul_eq_mul] at hentry
  have hlin : (q : ℤ) ^ v * C i j * (p : ℤ) =
      - ∑ m ∈ Finset.Ico 2 (p + 1),
          ((((q : ℤ) ^ v) • C) ^ m * (1 : Matrix J J ℤ) ^ (p - m) *
            (p.choose m : Matrix J J ℤ)) i j := by
    linarith
  have hterm : ∀ m,
      ((((q : ℤ) ^ v) • C) ^ m * (1 : Matrix J J ℤ) ^ (p - m) *
        (p.choose m : Matrix J J ℤ)) i j =
        (q : ℤ) ^ (v * m) * (p.choose m : ℤ) * (C ^ m) i j := by
    intro m
    rw [one_pow, Matrix.mul_one, smul_pow, ← pow_mul, matrix_mul_natCast_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  -- Step 2: Compare `q`-adic divisibility of the linear term against higher binomial terms.
  have hqv_ne : (q : ℤ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hC_dvd : (q : ℤ) ∣ C i j := by
    by_cases hpq : p = q
    · subst hpq
      have hsum_dvd : ((p : ℤ) ^ (v + 2)) ∣
          - ∑ m ∈ Finset.Ico 2 (p + 1),
              ((((p : ℤ) ^ v) • C) ^ m * (1 : Matrix J J ℤ) ^ (p - m) *
                (p.choose m : Matrix J J ℤ)) i j := by
        refine dvd_neg.mpr (Finset.dvd_sum fun m hm ↦ ?_)
        rw [hterm m]
        rw [Finset.mem_Ico] at hm
        refine dvd_mul_of_dvd_left ?_ ((C ^ m) i j)
        by_cases hmp : m = p
        · subst hmp
          refine dvd_mul_of_dvd_left (pow_dvd_pow (m : ℤ) ?_) (m.choose m : ℤ)
          rcases hqv with ⟨hp3, _⟩ | ⟨rfl, hv2⟩
          · nlinarith
          · omega
        · have hmlt : m < p := by omega
          have hch : (p : ℤ) ∣ (p.choose m : ℤ) :=
            Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) hmlt)
          have hpow : (p : ℤ) ^ (v + 1) ∣ (p : ℤ) ^ (v * m) :=
            pow_dvd_pow (p : ℤ) (by nlinarith)
          have hmul := mul_dvd_mul hpow hch
          rwa [← pow_succ] at hmul
      rw [← hlin] at hsum_dvd
      have hrew : (p : ℤ) ^ v * C i j * (p : ℤ) = (p : ℤ) ^ (v + 1) * C i j := by
        rw [pow_succ]
        ring
      rw [hrew, show v + 2 = (v + 1) + 1 from rfl, pow_succ'] at hsum_dvd
      have hqv1_ne : (p : ℤ) ^ (v + 1) ≠ 0 :=
        pow_ne_zero (v + 1) (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hmul' : (p : ℤ) ^ (v + 1) * (p : ℤ) ∣ (p : ℤ) ^ (v + 1) * C i j := by
        rwa [mul_comm (p : ℤ)] at hsum_dvd
      exact (mul_dvd_mul_iff_left hqv1_ne).mp hmul'
    · have hsum_dvd : ((q : ℤ) ^ (v + 1)) ∣
          - ∑ m ∈ Finset.Ico 2 (p + 1),
              ((((q : ℤ) ^ v) • C) ^ m * (1 : Matrix J J ℤ) ^ (p - m) *
                (p.choose m : Matrix J J ℤ)) i j := by
        refine dvd_neg.mpr (Finset.dvd_sum fun m hm ↦ ?_)
        rw [hterm m]
        rw [Finset.mem_Ico] at hm
        refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ (p.choose m : ℤ)) ((C ^ m) i j)
        exact pow_dvd_pow (q : ℤ) (by nlinarith)
      rw [← hlin] at hsum_dvd
      have hmul' : (q : ℤ) ^ v * (q : ℤ) ∣ (q : ℤ) ^ v * ((p : ℤ) * C i j) := by
        rw [← pow_succ]
        convert hsum_dvd using 1
        ring
      have hpC : (q : ℤ) ∣ (p : ℤ) * C i j := (mul_dvd_mul_iff_left hqv_ne).mp hmul'
      have hpC_nat : q ∣ p * (C i j).natAbs := by
        have h1 : q ∣ ((p : ℤ) * C i j).natAbs := Int.natCast_dvd.mp hpC
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
      rcases hq.dvd_mul.mp hpC_nat with hqp | hqC
      · exfalso
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
      · exact Int.natCast_dvd.mpr hqC
  rw [hBC_entry i j, pow_succ]
  exact mul_dvd_mul_left ((q : ℤ) ^ v) hC_dvd

private lemma eq_one_of_prime_pow_eq_one_of_dvd_sub_one {J : Type*} [Fintype J] [DecidableEq J]
    {N p : ℕ} (hN : 3 ≤ N) (hp : p.Prime) {B : Matrix J J ℤ}
    (hBp : B ^ p = 1) (hdvd : ∀ i j, (N : ℤ) ∣ (B i j - (1 : Matrix J J ℤ) i j)) :
    B = 1 := by
  have ⟨q, v₀, hq, hqv₀, hdvd₀⟩ : ∃ q v₀ : ℕ, q.Prime ∧
      ((3 ≤ q ∧ 1 ≤ v₀) ∨ (q = 2 ∧ 2 ≤ v₀)) ∧
      ∀ i j, ((q : ℤ) ^ v₀) ∣ (B i j - (1 : Matrix J J ℤ) i j) := by
    rcases four_dvd_or_exists_odd_prime_dvd hN with h4 | ⟨q, hq, hq3, hqN⟩
    · refine ⟨2, 2, Nat.prime_two, Or.inr ⟨rfl, le_rfl⟩, fun i j ↦ ?_⟩
      exact dvd_trans (by simpa using Int.ofNat_dvd.mpr h4) (hdvd i j)
    · refine ⟨q, 1, hq, Or.inl ⟨hq3, le_rfl⟩, fun i j ↦ ?_⟩
      simpa only [pow_one] using dvd_trans (Int.ofNat_dvd.mpr hqN) (hdvd i j)
  have hall : ∀ k : ℕ, ∀ i j : J, ((q : ℤ) ^ (v₀ + k)) ∣ (B i j - (1 : Matrix J J ℤ) i j) := by
    intro k
    induction k with
    | zero => exact hdvd₀
    | succ k ih =>
      have hqv_k : (3 ≤ q ∧ 1 ≤ v₀ + k) ∨ (q = 2 ∧ 2 ≤ v₀ + k) := by
        rcases hqv₀ with ⟨hq3, hv⟩ | ⟨hq2, hv⟩
        · exact Or.inl ⟨hq3, by omega⟩
        · exact Or.inr ⟨hq2, by omega⟩
      exact dvd_pow_succ_of_prime_pow_eq_one hp hq hqv_k hBp ih
  ext i j
  by_contra hne
  have hsub_ne : B i j - (1 : Matrix J J ℤ) i j ≠ 0 := sub_ne_zero.mpr hne
  let K : ℕ := (B i j - (1 : Matrix J J ℤ) i j).natAbs + 1
  have hle := Int.natAbs_le_of_dvd_ne_zero (hall K i j) hsub_ne
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hle
  have hlt : K < q ^ (v₀ + K) :=
    lt_of_lt_of_le (Nat.lt_pow_self hq.one_lt) (Nat.pow_le_pow_right hq.pos (Nat.le_add_left K v₀))
  omega

/-- **Minkowski's Torsion-Freeness Theorem**: for any finite index type `J`, integer matrix
`A : Matrix J J ℤ`, modulus `3 ≤ N`, and positive exponent `1 ≤ r`, if `A ^ r = 1` and `A` is
congruent to `1` entrywise modulo `N`, then `A = 1`. -/
theorem eq_one_of_pow_eq_one_of_dvd_sub_one {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℤ} {N r : ℕ} (hN : 3 ≤ N) (hr : 1 ≤ r) (hpow : A ^ r = 1)
    (hdvd : ∀ i j, (N : ℤ) ∣ (A i j - (1 : Matrix J J ℤ) i j)) : A = 1 := by
  induction r using Nat.strong_induction_on generalizing A with
  | ind r ih =>
    rcases (show 1 ≤ r from hr).eq_or_lt with rfl | hr2
    · simpa using hpow
    · let p := r.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm_eq⟩ := r.minFac_dvd
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm_eq
          omega
        · exact hpos
      have hm_lt : m < r := by
        have hp2 := hp.two_le
        nlinarith
      have hpow_m : (A ^ m) ^ p = 1 := by
        rw [← pow_mul, mul_comm, ← hm_eq, hpow]
      have hdvd_m := dvd_pow_sub_one_of_dvd_sub_one hdvd m
      have hAm : A ^ m = 1 := eq_one_of_prime_pow_eq_one_of_dvd_sub_one hN hp hpow_m hdvd_m
      exact ih m hm_lt hm_pos hAm hdvd

/-- **Neatness / Torsion-Freeness of `Γ_I(N)` for `N ≥ 3`**: every finite-order element of
`principalSiegelCongruenceSubgroup I N` with `3 ≤ N` is equal to `1`. -/
theorem eq_one_of_isOfFinOrder_of_mem_principalSiegelCongruenceSubgroup
    {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} (hN : 3 ≤ N)
    {γ : TauCeti.GLSymplectic I ℤ} (hfin : IsOfFinOrder γ)
    (hγ : γ ∈ principalSiegelCongruenceSubgroup I N) : γ = 1 := by
  obtain ⟨r, hr, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hMpow : (((γ : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ)) ^ r = 1 := by
    have hc := congrArg (fun g : TauCeti.GLSymplectic I ℤ ↦
      (((g : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ))) hpow
    simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one, Units.val_one]
      using hc
  have hM1 := eq_one_of_pow_eq_one_of_dvd_sub_one hN hr hMpow hγ
  apply Subtype.ext
  apply Units.ext
  exact hM1

/-- **Sharpness at `N = 2` (congruence membership)**: `-1 ∈ principalSiegelCongruenceSubgroup I 2`
for every finite index type `I`. -/
@[simp]
theorem neg_one_mem_principalSiegelCongruenceSubgroup_two
    {I : Type*} [Fintype I] [DecidableEq I] :
    (-1 : TauCeti.GLSymplectic I ℤ) ∈ principalSiegelCongruenceSubgroup I 2 := by
  intro a b
  rw [coe_neg_glSymplectic, Subgroup.coe_one, Units.val_one]
  rcases eq_or_ne a b with rfl | hne
  · simp
  · simp [Matrix.one_apply_ne hne]

/-- **Sharpness at `N = 2` (order `2` involution)**: `(-1)^2 = 1` in `TauCeti.GLSymplectic I ℤ`. -/
theorem neg_one_sq_eq_one_glSymplectic {I : Type*} [Fintype I] [DecidableEq I] :
    (-1 : TauCeti.GLSymplectic I ℤ) ^ 2 = 1 := by
  rw [sq, neg_one_mul, neg_neg]

/-- **Sharpness at `N = 2` (nontriviality)**: `-1 ≠ 1` in `TauCeti.GLSymplectic (Fin 2) ℤ`,
showing that `Γ_2(2)` contains nontrivial `2`-torsion. -/
theorem neg_one_ne_one_glSymplectic_fin_two :
    (-1 : TauCeti.GLSymplectic (Fin 2) ℤ) ≠ 1 := by
  intro h
  have h00 := congrArg (fun g : TauCeti.GLSymplectic (Fin 2) ℤ ↦
    (((g : GL (Fin 2 ⊕ Fin 2) ℤ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)
      (Sum.inl 0) (Sum.inl 0))) h
  simp at h00

/-- **Sharpness at `N = 1` (isotropy of `imagOne`)**: the standard symplectic element
`GLSymplectic.symJ I ℤ` fixes `SiegelUpperHalfSpace.imagOne`. -/
@[simp]
theorem symJ_smul_imagOne {I : Type*} [Fintype I] [DecidableEq I] :
    TauCeti.GLSymplectic.symJ I ℤ •
      (Matrix.SiegelUpperHalfSpace.imagOne : Matrix.SiegelUpperHalfSpace I) =
      Matrix.SiegelUpperHalfSpace.imagOne :=
  MulAction.mem_stabilizer_iff.mp TauCeti.Hodge.StandardWeightOne.symJ_mem_stabilizer_imagOne

/-- **Sharpness at `N = 1` in genus `2`**: `GLSymplectic.symJ (Fin 2) ℤ ∈ Γ_2(1)` is a nontrivial
element fixing `SiegelUpperHalfSpace.imagOne`. -/
theorem symJ_mem_one_and_fixes_imagOne_fin_two :
    TauCeti.GLSymplectic.symJ (Fin 2) ℤ ∈ principalSiegelCongruenceSubgroup (Fin 2) 1 ∧
      TauCeti.GLSymplectic.symJ (Fin 2) ℤ •
        (Matrix.SiegelUpperHalfSpace.imagOne : Matrix.SiegelUpperHalfSpace (Fin 2)) =
        Matrix.SiegelUpperHalfSpace.imagOne ∧
      TauCeti.GLSymplectic.symJ (Fin 2) ℤ ≠ 1 := by
  refine ⟨by simp, symJ_smul_imagOne, ?_⟩
  intro h
  have h00 := congrArg (fun g : TauCeti.GLSymplectic (Fin 2) ℤ ↦
    (((g : GL (Fin 2 ⊕ Fin 2) ℤ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)
      (Sum.inl 0) (Sum.inl 0))) h
  simp [TauCeti.GLSymplectic.coe_symJ, Matrix.J] at h00

/-- **Unconditional Free Action on Siegel Space (`N ≥ 3`)**: for every `3 ≤ N`,
`τ : Matrix.SiegelUpperHalfSpace I`, and `γ : principalSiegelCongruenceSubgroup I N`,
`(γ : TauCeti.GLSymplectic I ℤ) • τ = τ ↔ γ = 1`. -/
theorem smul_eq_self_iff_eq_one_of_three_le {I : Type*} [Fintype I] [DecidableEq I]
    {N : ℕ} (hN : 3 ≤ N) (τ : Matrix.SiegelUpperHalfSpace I)
    {γ : principalSiegelCongruenceSubgroup I N} :
    (γ : TauCeti.GLSymplectic I ℤ) • τ = τ ↔ γ = 1 := by
  constructor
  · intro hfix
    have hstab : (γ : TauCeti.GLSymplectic I ℤ) ∈
        MulAction.stabilizer (TauCeti.GLSymplectic I ℤ) τ :=
      MulAction.mem_stabilizer_iff.mpr hfix
    let gStab : MulAction.stabilizer (TauCeti.GLSymplectic I ℤ) τ := ⟨γ.1, hstab⟩
    obtain ⟨r, hr, hpow_stab⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite gStab)
    have hpow : (γ : TauCeti.GLSymplectic I ℤ) ^ r = 1 := by
      simpa using congrArg Subtype.val hpow_stab
    have hfin : IsOfFinOrder (γ : TauCeti.GLSymplectic I ℤ) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hr, hpow⟩
    exact Subtype.ext (eq_one_of_isOfFinOrder_of_mem_principalSiegelCongruenceSubgroup hN hfin γ.2)
  · rintro rfl
    exact one_smul _ τ

/-- Unbundled free-action corollary: for `3 ≤ N` and `γ ∈ principalSiegelCongruenceSubgroup I N`,
`γ • τ = τ ↔ γ = 1`. -/
theorem smul_eq_self_iff_eq_one_of_mem_principalSiegelCongruenceSubgroup
    {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} (hN : 3 ≤ N)
    (τ : Matrix.SiegelUpperHalfSpace I) {γ : TauCeti.GLSymplectic I ℤ}
    (hγ : γ ∈ principalSiegelCongruenceSubgroup I N) :
    γ • τ = τ ↔ γ = 1 := by
  have h := smul_eq_self_iff_eq_one_of_three_le hN τ (γ := ⟨γ, hγ⟩)
  exact h.trans Subtype.ext_iff

/-- Triviality of the point stabilizer in `principalSiegelCongruenceSubgroup I N` for `3 ≤ N`. -/
@[simp]
theorem stabilizer_principalSiegelCongruenceSubgroup_eq_bot
    {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} (hN : 3 ≤ N)
    (τ : Matrix.SiegelUpperHalfSpace I) :
    MulAction.stabilizer (principalSiegelCongruenceSubgroup I N) τ = ⊥ := by
  ext γ
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  exact smul_eq_self_iff_eq_one_of_three_le hN τ

end MinkowskiTorsionFree

/-! ### 3. Genus-`2` Siegel Modular Threefold Quotients and Vector-Valued Weight Factors -/

section SiegelThreefoldAndWeights

/-- Complex analytic points `𝒜_{2, N}(ℂ) = Γ_2(N) \ 𝔥_2` of the genus-`2` Siegel modular threefold
at principal congruence level `N`. -/
def SiegelThreefoldComplexPts (N : ℕ) : Type :=
  MulAction.orbitRel.Quotient (principalSiegelCongruenceSubgroup (Fin 2) N)
    (Matrix.SiegelUpperHalfSpace (Fin 2))

/-- Canonical complex analytic uniformization map `𝔥_2 → 𝒜_{2, N}(ℂ)`. -/
def uniformizeSiegelThreefold (N : ℕ) (τ : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    SiegelThreefoldComplexPts N :=
  Quotient.mk (MulAction.orbitRel (principalSiegelCongruenceSubgroup (Fin 2) N)
    (Matrix.SiegelUpperHalfSpace (Fin 2))) τ

/-- Nonemptiness of `SiegelThreefoldComplexPts N`, witnessed by the uniformization of `imagOne`. -/
instance instNonemptySiegelThreefoldComplexPts (N : ℕ) :
    Nonempty (SiegelThreefoldComplexPts N) :=
  ⟨uniformizeSiegelThreefold N Matrix.SiegelUpperHalfSpace.imagOne⟩

/-- Surjectivity of `uniformizeSiegelThreefold N`. -/
theorem uniformizeSiegelThreefold_surjective (N : ℕ) :
    Function.Surjective (uniformizeSiegelThreefold N) :=
  fun q ↦ Quotient.inductionOn q fun τ ↦ ⟨τ, rfl⟩

/-- `Γ_2(N)`-invariance of `uniformizeSiegelThreefold N`. -/
@[simp]
theorem uniformizeSiegelThreefold_smul {N : ℕ}
    (γ : principalSiegelCongruenceSubgroup (Fin 2) N)
    (τ : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    uniformizeSiegelThreefold N ((γ : TauCeti.GLSymplectic (Fin 2) ℤ) • τ) =
      uniformizeSiegelThreefold N τ :=
  Quotient.sound ⟨γ, rfl⟩

/-- Two period matrices have equal images in `𝒜_{2, N}(ℂ)` if and only if they lie in the same
`Γ_2(N)`-orbit. -/
theorem uniformizeSiegelThreefold_eq_iff {N : ℕ}
    {τ₁ τ₂ : Matrix.SiegelUpperHalfSpace (Fin 2)} :
    uniformizeSiegelThreefold N τ₁ = uniformizeSiegelThreefold N τ₂ ↔
      ∃ γ ∈ principalSiegelCongruenceSubgroup (Fin 2) N, γ • τ₂ = τ₁ := by
  constructor
  · intro h
    obtain ⟨⟨γ, hγ⟩, h'⟩ := Quotient.exact h
    exact ⟨γ, hγ, h'⟩
  · rintro ⟨γ, hγ, h⟩
    exact Quotient.sound ⟨⟨γ, hγ⟩, h⟩

/-- Level-transition projection `𝒜_{2, N₂}(ℂ) → 𝒜_{2, N₁}(ℂ)` attached to `N₁ ∣ N₂`. -/
def siegelLevelProj {N₁ N₂ : ℕ} (h : N₁ ∣ N₂)
    (x : SiegelThreefoldComplexPts N₂) : SiegelThreefoldComplexPts N₁ :=
  Quotient.liftOn x (uniformizeSiegelThreefold N₁) fun _ τ₂ hrel ↦ by
    obtain ⟨⟨γ, hγ⟩, rfl⟩ := hrel
    exact uniformizeSiegelThreefold_smul
      ⟨γ, principalSiegelCongruenceSubgroup_antitone_of_dvd h hγ⟩ τ₂

/-- Compatibility of `siegelLevelProj` with `uniformizeSiegelThreefold`. -/
@[simp]
theorem siegelLevelProj_uniformize {N₁ N₂ : ℕ} (h : N₁ ∣ N₂)
    (τ : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    siegelLevelProj h (uniformizeSiegelThreefold N₂ τ) = uniformizeSiegelThreefold N₁ τ := by
  rfl

/-- Elementwise functorial identity law `siegelLevelProj h x = x` for `h : N ∣ N`. -/
@[simp]
theorem siegelLevelProj_self {N : ℕ} (h : N ∣ N) (x : SiegelThreefoldComplexPts N) :
    siegelLevelProj h x = x := by
  obtain ⟨τ, rfl⟩ := uniformizeSiegelThreefold_surjective N x
  rfl

/-- Point-free functorial identity law `siegelLevelProj (dvd_refl N) = id`. -/
theorem siegelLevelProj_id (N : ℕ) :
    siegelLevelProj (dvd_refl N) =
      (id : SiegelThreefoldComplexPts N → SiegelThreefoldComplexPts N) :=
  funext (siegelLevelProj_self (dvd_refl N))

/-- Elementwise functorial composition law for `siegelLevelProj` along `N₁ ∣ N₂` and `N₂ ∣ N₃`. -/
@[simp]
theorem siegelLevelProj_apply_comp {N₁ N₂ N₃ : ℕ} (h₁₂ : N₁ ∣ N₂) (h₂₃ : N₂ ∣ N₃)
    (x : SiegelThreefoldComplexPts N₃) :
    siegelLevelProj h₁₂ (siegelLevelProj h₂₃ x) = siegelLevelProj (dvd_trans h₁₂ h₂₃) x := by
  obtain ⟨τ, rfl⟩ := uniformizeSiegelThreefold_surjective N₃ x
  rfl

/-- Point-free functorial composition law for `siegelLevelProj`. -/
theorem siegelLevelProj_comp {N₁ N₂ N₃ : ℕ} (h₁₂ : N₁ ∣ N₂) (h₂₃ : N₂ ∣ N₃) :
    siegelLevelProj h₁₂ ∘ siegelLevelProj h₂₃ = siegelLevelProj (dvd_trans h₁₂ h₂₃) :=
  funext (siegelLevelProj_apply_comp h₁₂ h₂₃)

/-- Surjectivity of `siegelLevelProj h` for every divisibility relation `N₁ ∣ N₂`. -/
theorem siegelLevelProj_surjective {N₁ N₂ : ℕ} (h : N₁ ∣ N₂) :
    Function.Surjective (siegelLevelProj h) := by
  intro y
  obtain ⟨τ, rfl⟩ := uniformizeSiegelThreefold_surjective N₁ y
  exact ⟨uniformizeSiegelThreefold N₂ τ, rfl⟩

private def tupleOnesCount {r : ℕ} (α : Fin r → Fin 2) : Fin (r + 1) :=
  ⟨(Finset.univ.filter fun t : Fin r ↦ α t = 1).card,
    Nat.lt_succ_of_le (le_trans (Finset.card_le_univ _) (by simp))⟩

private def canonicalTuple {r : ℕ} (j : Fin (r + 1)) : Fin r → Fin 2 :=
  fun t ↦ if t.val < j.val then 1 else 0

private lemma tupleOnesCount_comp_perm {r : ℕ} (α : Fin r → Fin 2) (σ : Equiv.Perm (Fin r)) :
    tupleOnesCount (α ∘ σ) = tupleOnesCount α := by
  apply Fin.ext
  change (Finset.univ.filter fun t : Fin r ↦ α (σ t) = 1).card =
    (Finset.univ.filter fun t : Fin r ↦ α t = 1).card
  refine Finset.card_bij (fun t _ ↦ σ t) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_univ _, ht.2⟩
  · intro t₁ _ t₂ _ h
    exact σ.injective h
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa using hb.2⟩

private lemma tupleOnesCount_canonicalTuple {r : ℕ} (j : Fin (r + 1)) :
    tupleOnesCount (canonicalTuple j) = j := by
  apply Fin.ext
  change (Finset.univ.filter fun t : Fin r ↦ canonicalTuple j t = 1).card = j.val
  have hj : j.val ≤ r := Nat.le_of_lt_succ j.isLt
  have hfilter : (Finset.univ.filter fun t : Fin r ↦ canonicalTuple j t = 1) =
      (Finset.univ.filter fun t : Fin r ↦ t.val < j.val) := by
    ext t
    simp [canonicalTuple]
  rw [hfilter]
  have hcard_fin : j.val = (Finset.univ : Finset (Fin j.val)).card := by simp
  conv_rhs => rw [hcard_fin]
  symm
  refine Finset.card_bij (fun (b : Fin j.val) (_ : b ∈ Finset.univ) ↦
      (⟨b.val, lt_of_lt_of_le b.isLt hj⟩ : Fin r)) ?_ ?_ ?_
  · intro b _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, b.isLt⟩
  · intro b₁ _ b₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
  · intro t ht
    rw [Finset.mem_filter] at ht
    exact ⟨⟨t.val, ht.2⟩, Finset.mem_univ _, rfl⟩

private lemma fin_two_eq_zero_of_ne_one {x : Fin 2} (hx : x ≠ 1) : x = 0 := by
  ext
  change x.val = 0
  have hx1 : x.val ≠ 1 := fun h ↦ hx (Fin.ext h)
  omega

private lemma exists_perm_of_tupleOnesCount_eq {r : ℕ} {α β : Fin r → Fin 2}
    (h : tupleOnesCount α = tupleOnesCount β) :
    ∃ σ : Equiv.Perm (Fin r), β = α ∘ σ := by
  let pβ : Fin r → Prop := fun t ↦ β t = 1
  let pα : Fin r → Prop := fun t ↦ α t = 1
  have hcard_finset : (Finset.univ.filter pβ).card = (Finset.univ.filter pα).card :=
    (congrArg Fin.val h).symm
  have hcard1 : Fintype.card {t : Fin r // pβ t} = Fintype.card {t : Fin r // pα t} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hcard_finset]
  have hcard0 : Fintype.card {t : Fin r // ¬ pβ t} = Fintype.card {t : Fin r // ¬ pα t} := by
    have hb := Fintype.card_subtype_compl pβ
    have ha := Fintype.card_subtype_compl pα
    omega
  let e₁ : {t : Fin r // pβ t} ≃ {t : Fin r // pα t} := Fintype.equivOfCardEq hcard1
  let e₀ : {t : Fin r // ¬ pβ t} ≃ {t : Fin r // ¬ pα t} := Fintype.equivOfCardEq hcard0
  let σ : Equiv.Perm (Fin r) :=
    (Equiv.sumCompl pβ).symm.trans ((Equiv.sumCongr e₁ e₀).trans (Equiv.sumCompl pα))
  refine ⟨σ, funext fun t ↦ ?_⟩
  change β t = α (σ t)
  by_cases ht : pβ t
  · have hσ : σ t = (e₁ ⟨t, ht⟩).val := by
      change Equiv.sumCompl pα (Equiv.sumCongr e₁ e₀ ((Equiv.sumCompl pβ).symm t)) = _
      rw [Equiv.sumCompl_symm_apply_of_pos ht]
      rfl
    have hα : α (e₁ ⟨t, ht⟩).val = 1 := (e₁ ⟨t, ht⟩).property
    have hβ : β t = 1 := ht
    rw [hβ, hσ, hα]
  · have hσ : σ t = (e₀ ⟨t, ht⟩).val := by
      change Equiv.sumCompl pα (Equiv.sumCongr e₁ e₀ ((Equiv.sumCompl pβ).symm t)) = _
      rw [Equiv.sumCompl_symm_apply_of_neg ht]
      rfl
    have hα : α (e₀ ⟨t, ht⟩).val ≠ 1 := (e₀ ⟨t, ht⟩).property
    have hβ : β t ≠ 1 := ht
    rw [fin_two_eq_zero_of_ne_one hβ, hσ, fin_two_eq_zero_of_ne_one hα]

private def tensorEnd (r : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Fin r → Fin 2) → ℂ) →ₗ[ℂ] ((Fin r → Fin 2) → ℂ) where
  toFun F α := ∑ β : Fin r → Fin 2, (∏ t : Fin r, M (α t) (β t)) * F β
  map_add' F G := by
    funext α
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    funext α
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    ring

private lemma tensorEnd_one (r : ℕ) :
    tensorEnd r (1 : Matrix (Fin 2) (Fin 2) ℂ) = LinearMap.id := by
  apply LinearMap.ext
  intro F
  funext α
  change (∑ β : Fin r → Fin 2, (∏ t : Fin r, (1 : Matrix (Fin 2) (Fin 2) ℂ) (α t) (β t)) * F β) =
    F α
  rw [Finset.sum_eq_single α]
  · have hprod : (∏ t : Fin r, (1 : Matrix (Fin 2) (Fin 2) ℂ) (α t) (α t)) = 1 := by
      simp
    rw [hprod, one_mul]
  · intro β _ hβα
    have hex : ∃ t : Fin r, α t ≠ β t := by
      by_contra hall
      push Not at hall
      exact hβα (funext hall).symm
    obtain ⟨t₀, ht₀⟩ := hex
    have hzero : (∏ t : Fin r, (1 : Matrix (Fin 2) (Fin 2) ℂ) (α t) (β t)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t₀) (Matrix.one_apply_ne ht₀)
    rw [hzero, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ α))

private lemma tensorEnd_mul (r : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorEnd r (M * N) = (tensorEnd r M).comp (tensorEnd r N) := by
  apply LinearMap.ext
  intro F
  funext α
  change (∑ β : Fin r → Fin 2, (∏ t : Fin r, (M * N) (α t) (β t)) * F β) =
    ∑ γ : Fin r → Fin 2, (∏ t : Fin r, M (α t) (γ t)) *
      (∑ β : Fin r → Fin 2, (∏ t : Fin r, N (γ t) (β t)) * F β)
  have hlhs : ∀ β : Fin r → Fin 2,
      (∏ t : Fin r, (M * N) (α t) (β t)) * F β =
        ∑ γ : Fin r → Fin 2,
          (∏ t : Fin r, M (α t) (γ t)) * ((∏ t : Fin r, N (γ t) (β t)) * F β) := by
    intro β
    have hps : (∏ t : Fin r, (M * N) (α t) (β t)) =
        ∑ γ : Fin r → Fin 2, ∏ t : Fin r, (M (α t) (γ t) * N (γ t) (β t)) := by
      simp only [Matrix.mul_apply]
      exact Fintype.prod_sum fun t c ↦ M (α t) c * N c (β t)
    rw [hps, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.prod_mul_distrib, mul_assoc]
  simp_rw [hlhs, Finset.mul_sum]
  exact Finset.sum_comm

private lemma tensorEnd_perm_invariant {r : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ)
    {F : (Fin r → Fin 2) → ℂ}
    (hF : ∀ (σ : Equiv.Perm (Fin r)) (β : Fin r → Fin 2), F (β ∘ σ) = F β)
    (σ : Equiv.Perm (Fin r)) (α : Fin r → Fin 2) :
    tensorEnd r M F (α ∘ σ) = tensorEnd r M F α := by
  change (∑ β : Fin r → Fin 2, (∏ t : Fin r, M (α (σ t)) (β t)) * F β) =
    ∑ β : Fin r → Fin 2, (∏ t : Fin r, M (α t) (β t)) * F β
  let e : (Fin r → Fin 2) ≃ (Fin r → Fin 2) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2))
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hprod : (∏ t : Fin r, M (α (σ t)) (e β t)) = ∏ s : Fin r, M (α s) (β s) := by
    have h1 : (∏ t : Fin r, M (α (σ t)) (e β t)) = ∏ t : Fin r, M (α (σ t)) (β (σ t)) := by
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp [e, Equiv.arrowCongr]
    rw [h1]
    exact Equiv.prod_comp (σ : Fin r ≃ Fin r) fun s ↦ M (α s) (β s)
  have hFσ : F (e β) = F β := by
    change F (β ∘ σ) = F β
    exact hF σ β
  rw [hprod, hFσ]

private def symPolyToTensor (r : ℕ) :
    (Fin (r + 1) → ℂ) →ₗ[ℂ] ((Fin r → Fin 2) → ℂ) where
  toFun v α := v (tupleOnesCount α)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def tensorToSymPoly (r : ℕ) :
    ((Fin r → Fin 2) → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ) where
  toFun F j := F (canonicalTuple j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma tensorToSymPoly_symPolyToTensor (r : ℕ) (v : Fin (r + 1) → ℂ) :
    tensorToSymPoly r (symPolyToTensor r v) = v := by
  funext j
  exact congrArg v (tupleOnesCount_canonicalTuple j)

private lemma symPolyToTensor_tensorToSymPoly_of_perm_invariant {r : ℕ}
    {F : (Fin r → Fin 2) → ℂ}
    (hF : ∀ (σ : Equiv.Perm (Fin r)) (β : Fin r → Fin 2), F (β ∘ σ) = F β) :
    symPolyToTensor r (tensorToSymPoly r F) = F := by
  funext α
  change F (canonicalTuple (tupleOnesCount α)) = F α
  have hcnt : tupleOnesCount (canonicalTuple (tupleOnesCount α)) = tupleOnesCount α :=
    tupleOnesCount_canonicalTuple (tupleOnesCount α)
  obtain ⟨σ, hσ⟩ := exists_perm_of_tupleOnesCount_eq hcnt
  conv_rhs => rw [hσ]
  exact (hF σ (canonicalTuple (tupleOnesCount α))).symm

/-- Polynomial `GL_2(ℂ)`-endomorphism `Sym^r(ℂ²) ⊗ det^k` on homogeneous polynomial fibers
`Fin (r + 1) → ℂ`. -/
def gl2SymDetEnd (r k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ) :=
  (M.det ^ k) • ((tensorToSymPoly r).comp ((tensorEnd r M).comp (symPolyToTensor r)))

/-- Identity normalization `gl2SymDetEnd r k 1 = id`. -/
@[simp]
theorem gl2SymDetEnd_one (r k : ℕ) :
    gl2SymDetEnd r k (1 : Matrix (Fin 2) (Fin 2) ℂ) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp only [gl2SymDetEnd, Matrix.det_one, one_pow, one_smul, LinearMap.comp_apply,
    tensorEnd_one, LinearMap.id_apply, tensorToSymPoly_symPolyToTensor]

/-- Multiplicativity `gl2SymDetEnd r k (M * N) = gl2SymDetEnd r k M ∘ₗ gl2SymDetEnd r k N`. -/
theorem gl2SymDetEnd_mul (r k : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    gl2SymDetEnd r k (M * N) = (gl2SymDetEnd r k M).comp (gl2SymDetEnd r k N) := by
  have hcomp : ∀ v : Fin (r + 1) → ℂ,
      symPolyToTensor r (tensorToSymPoly r (tensorEnd r N (symPolyToTensor r v))) =
        tensorEnd r N (symPolyToTensor r v) := by
    intro v
    refine symPolyToTensor_tensorToSymPoly_of_perm_invariant (tensorEnd_perm_invariant N ?_)
    intro τ γ
    change v (tupleOnesCount (γ ∘ τ)) = v (tupleOnesCount γ)
    rw [tupleOnesCount_comp_perm]
  apply LinearMap.ext
  intro v
  funext j
  simp only [gl2SymDetEnd, LinearMap.smul_apply, LinearMap.comp_apply, Pi.smul_apply,
    smul_eq_mul, map_smul, Matrix.det_mul, mul_pow, hcomp v, ← LinearMap.comp_apply (tensorEnd r M),
    ← tensorEnd_mul]
  ring

/-- Degree-zero (`r = 0`) specialization: `gl2SymDetEnd 0 k M` acts as scalar multiplication by
`M.det ^ k`. -/
@[simp]
theorem gl2SymDetEnd_zero_apply (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 1 → ℂ) :
    gl2SymDetEnd 0 k M v = (M.det ^ k) • v := by
  funext j
  have hj0 : j = 0 := Fin.ext (by omega)
  subst hj0
  simp only [gl2SymDetEnd, LinearMap.smul_apply, LinearMap.comp_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  change ∑ β : Fin 0 → Fin 2,
      (∏ t : Fin 0, M (canonicalTuple 0 t) (β t)) * v (tupleOnesCount β) = v 0
  rw [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  exact congrArg v (Fin.ext (by omega))

/-- Bijection between homogeneous polynomial indices `Fin (k₁ - k₂ + 1)` and weight exponents
`{d : ℕ // k₂ ≤ d ∧ d ≤ k₁}` for dominant weight `(k₁, k₂)` (`k₂ ≤ k₁`). -/
def siegelWeightSpectrumEquiv {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) :
    Fin (k₁ - k₂ + 1) ≃ {d : ℕ // k₂ ≤ d ∧ d ≤ k₁} where
  toFun j := ⟨k₂ + j.val, Nat.le_add_right k₂ j.val, by
    have hj := j.isLt
    omega⟩
  invFun d := ⟨d.1 - k₂, by
    have hd := d.2
    omega⟩
  left_inv j := by
    ext
    simp
  right_inv d := by
    ext
    have hd := d.2.1
    simp [Nat.add_sub_of_le hd]

private def spectrumPull {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) :
    (Fin (k₁ - k₂ + 1) → ℂ) →ₗ[ℂ] ({d : ℕ // k₂ ≤ d ∧ d ≤ k₁} → ℂ) where
  toFun v d := v ((siegelWeightSpectrumEquiv hk).symm d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def spectrumPush {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) :
    ({d : ℕ // k₂ ≤ d ∧ d ≤ k₁} → ℂ) →ₗ[ℂ] (Fin (k₁ - k₂ + 1) → ℂ) where
  toFun w j := w (siegelWeightSpectrumEquiv hk j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Genus-`2` algebraic automorphic weight factor `ρ_{k₁, k₂}(J(g, τ))` acting on homogeneous
polynomial fibers `Fin (k₁ - k₂ + 1) → ℂ` (`Sym^{k₁ - k₂}(ℂ²) ⊗ det^{k₂}`) for dominant weight
`k₂ ≤ k₁`. -/
def siegelWeightFactor (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (g : TauCeti.GLSymplectic (Fin 2) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    (Fin (k₁ - k₂ + 1) → ℂ) →ₗ[ℂ] (Fin (k₁ - k₂ + 1) → ℂ) :=
  (gl2SymDetEnd (k₁ - k₂) k₂
    (Matrix.SiegelUpperHalfSpace.automorphyFactor g τ : Matrix (Fin 2) (Fin 2) ℂ)).comp
    ((spectrumPush hk).comp (spectrumPull hk))

/-- Identification of `siegelWeightFactor k₁ k₂ hk g τ` with `gl2SymDetEnd (k₁ - k₂) k₂` evaluated
at `automorphyFactor g τ`. -/
theorem siegelWeightFactor_eq_gl2SymDetEnd (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (g : TauCeti.GLSymplectic (Fin 2) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    siegelWeightFactor k₁ k₂ hk g τ =
      gl2SymDetEnd (k₁ - k₂) k₂
        (Matrix.SiegelUpperHalfSpace.automorphyFactor g τ : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply LinearMap.ext
  intro v
  have hcomp : spectrumPush hk (spectrumPull hk v) = v := by
    funext j
    exact congrArg v ((siegelWeightSpectrumEquiv hk).symm_apply_apply j)
  simp only [siegelWeightFactor, LinearMap.comp_apply, hcomp]

/-- Identity normalization `siegelWeightFactor k₁ k₂ hk 1 τ = id`. -/
@[simp]
theorem siegelWeightFactor_one (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (τ : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    siegelWeightFactor k₁ k₂ hk 1 τ = LinearMap.id := by
  rw [siegelWeightFactor_eq_gl2SymDetEnd, Matrix.SiegelUpperHalfSpace.automorphyFactor_one,
    Units.val_one, gl2SymDetEnd_one]

/-- Exact `1`-cocycle associativity law for `siegelWeightFactor` along
`Matrix.SiegelUpperHalfSpace.automorphyFactor_mul`:
`ρ_{k₁, k₂}(J(g₁ * g₂, τ)) = ρ_{k₁, k₂}(J(g₁, g₂ • τ)) ∘ₗ ρ_{k₁, k₂}(J(g₂, τ))`. -/
theorem siegelWeightFactor_mul (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (g₁ g₂ : TauCeti.GLSymplectic (Fin 2) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    siegelWeightFactor k₁ k₂ hk (g₁ * g₂) τ =
      (siegelWeightFactor k₁ k₂ hk g₁ (g₂ • τ)).comp (siegelWeightFactor k₁ k₂ hk g₂ τ) := by
  rw [siegelWeightFactor_eq_gl2SymDetEnd, siegelWeightFactor_eq_gl2SymDetEnd,
    siegelWeightFactor_eq_gl2SymDetEnd, Matrix.SiegelUpperHalfSpace.automorphyFactor_mul,
    Units.val_mul, gl2SymDetEnd_mul]

/-- Complex dimension (`Module.finrank ℂ`) of the homogeneous polynomial weight fiber
`Fin (k₁ - k₂ + 1) → ℂ` equals `k₁ - k₂ + 1`. -/
theorem finrank_siegelWeightFiber (k₁ k₂ : ℕ) :
    Module.finrank ℂ (Fin (k₁ - k₂ + 1) → ℂ) = k₁ - k₂ + 1 :=
  Module.finrank_fin_fun ℂ

/-- Scalar-weight specialization (`k₁ = k₂ = k`): `siegelWeightFactor k k le_rfl g τ` acts by
scalar multiplication with `det(J(g, τ)) ^ k`. -/
theorem siegelWeightFactor_diag_apply (k : ℕ)
    (g : TauCeti.GLSymplectic (Fin 2) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin 2))
    (v : Fin (k - k + 1) → ℂ) :
    siegelWeightFactor k k le_rfl g τ v =
      ((Matrix.SiegelUpperHalfSpace.automorphyFactor g τ : Matrix (Fin 2) (Fin 2) ℂ).det ^ k) •
        v := by
  rw [siegelWeightFactor_eq_gl2SymDetEnd]
  let h0 : k - k = 0 := Nat.sub_self k
  revert v
  rw [h0]
  intro v
  exact gl2SymDetEnd_zero_apply k _ v

/-- Bundled `ℂ`-linear equivalence `ρ_{k₁, k₂}(J(g, τ))` on `Fin (k₁ - k₂ + 1) → ℂ` with explicit
inverse `ρ_{k₁, k₂}(J(g⁻¹, g • τ))`. -/
def siegelWeightEquiv (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (g : TauCeti.GLSymplectic (Fin 2) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    (Fin (k₁ - k₂ + 1) → ℂ) ≃ₗ[ℂ] (Fin (k₁ - k₂ + 1) → ℂ) :=
  LinearEquiv.ofLinearMap
    (siegelWeightFactor k₁ k₂ hk g τ)
    (siegelWeightFactor k₁ k₂ hk g⁻¹ (g • τ))
    (by
      have h := siegelWeightFactor_mul k₁ k₂ hk g g⁻¹ (g • τ)
      rw [mul_inv_cancel, inv_smul_smul, siegelWeightFactor_one] at h
      exact h.symm)
    (by
      have h := siegelWeightFactor_mul k₁ k₂ hk g⁻¹ g τ
      rw [inv_mul_cancel, siegelWeightFactor_one] at h
      exact h.symm)

/-- Forward evaluation of `siegelWeightEquiv` agrees with `siegelWeightFactor`. -/
@[simp]
theorem siegelWeightEquiv_apply (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (g : TauCeti.GLSymplectic (Fin 2) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin 2))
    (v : Fin (k₁ - k₂ + 1) → ℂ) :
    siegelWeightEquiv k₁ k₂ hk g τ v = siegelWeightFactor k₁ k₂ hk g τ v := by
  rfl

/-- Inverse evaluation of `siegelWeightEquiv` agrees with `siegelWeightFactor` at `(g⁻¹, g • τ)`. -/
@[simp]
theorem siegelWeightEquiv_symm_apply (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (g : TauCeti.GLSymplectic (Fin 2) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin 2))
    (v : Fin (k₁ - k₂ + 1) → ℂ) :
    (siegelWeightEquiv k₁ k₂ hk g τ).symm v = siegelWeightFactor k₁ k₂ hk g⁻¹ (g • τ) v := by
  rfl

/-- Right weight-`(k₁, k₂)` slash operator `(f |[k₁, k₂] g)(τ) = ρ_{k₁, k₂}(J(g, τ))⁻¹ (f (g • τ))`
on vector-valued functions `𝔥_2 → (Fin (k₁ - k₂ + 1) → ℂ)`. -/
def slashSiegel (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (g : TauCeti.GLSymplectic (Fin 2) ℝ)
    (f : Matrix.SiegelUpperHalfSpace (Fin 2) → (Fin (k₁ - k₂ + 1) → ℂ))
    (τ : Matrix.SiegelUpperHalfSpace (Fin 2)) : Fin (k₁ - k₂ + 1) → ℂ :=
  (siegelWeightEquiv k₁ k₂ hk g τ).symm (f (g • τ))

/-- Identity law `slashSiegel k₁ k₂ hk 1 f = f`. -/
@[simp]
theorem slashSiegel_one (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (f : Matrix.SiegelUpperHalfSpace (Fin 2) → (Fin (k₁ - k₂ + 1) → ℂ)) :
    slashSiegel k₁ k₂ hk 1 f = f := by
  funext τ
  simp [slashSiegel]

/-- Contravariant right-action composition law
`slashSiegel k₁ k₂ hk (g₁ * g₂) f = slashSiegel k₁ k₂ hk g₂ (slashSiegel k₁ k₂ hk g₁ f)`. -/
theorem slashSiegel_mul (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (g₁ g₂ : TauCeti.GLSymplectic (Fin 2) ℝ)
    (f : Matrix.SiegelUpperHalfSpace (Fin 2) → (Fin (k₁ - k₂ + 1) → ℂ)) :
    slashSiegel k₁ k₂ hk (g₁ * g₂) f =
      slashSiegel k₁ k₂ hk g₂ (slashSiegel k₁ k₂ hk g₁ f) := by
  funext τ
  have hinv : (g₁ * g₂)⁻¹ = g₂⁻¹ * g₁⁻¹ := DivisionMonoid.mul_inv_rev g₁ g₂
  simp only [slashSiegel, siegelWeightEquiv_symm_apply, hinv, mul_smul]
  have h := LinearMap.congr_fun
    (siegelWeightFactor_mul k₁ k₂ hk g₂⁻¹ g₁⁻¹ (g₁ • g₂ • τ)) (f (g₁ • g₂ • τ))
  have hsmul : g₁⁻¹ • g₁ • g₂ • τ = g₂ • τ := inv_smul_smul g₁ (g₂ • τ)
  rw [hsmul] at h
  exact h

/-- Predicate characterizing vector-valued Siegel modular sections of weight `(k₁, k₂)` (`k₂ ≤ k₁`)
and principal congruence level `N`: `f (γ • τ) = ρ_{k₁, k₂}(J(γ, τ)) (f τ)` for all `γ ∈ Γ_2(N)`. -/
def IsSiegelModularSection (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) (N : ℕ)
    (f : Matrix.SiegelUpperHalfSpace (Fin 2) → (Fin (k₁ - k₂ + 1) → ℂ)) : Prop :=
  ∀ γ ∈ principalSiegelCongruenceSubgroup (Fin 2) N,
    ∀ τ : Matrix.SiegelUpperHalfSpace (Fin 2),
      f (γ • τ) =
        siegelWeightFactor k₁ k₂ hk (TauCeti.GLSymplectic.map (Fin 2) (Int.castRingHom ℝ) γ) τ
          (f τ)

/-- Right-slash characterization: `f` satisfies `IsSiegelModularSection k₁ k₂ hk N f` if and only
if `slashSiegel k₁ k₂ hk γ_ℝ f = f` for every `γ ∈ Γ_2(N)`. -/
theorem isSiegelModularSection_iff_slashSiegel_eq (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) (N : ℕ)
    (f : Matrix.SiegelUpperHalfSpace (Fin 2) → (Fin (k₁ - k₂ + 1) → ℂ)) :
    IsSiegelModularSection k₁ k₂ hk N f ↔
      ∀ γ ∈ principalSiegelCongruenceSubgroup (Fin 2) N,
        slashSiegel k₁ k₂ hk (TauCeti.GLSymplectic.map (Fin 2) (Int.castRingHom ℝ) γ) f = f := by
  constructor
  · intro hf γ hγ
    funext τ
    rw [slashSiegel, LinearEquiv.symm_apply_eq, siegelWeightEquiv_apply]
    exact hf γ hγ τ
  · intro hf γ hγ τ
    have hτ := congrFun (hf γ hγ) τ
    rw [slashSiegel, LinearEquiv.symm_apply_eq, siegelWeightEquiv_apply] at hτ
    exact hτ

/-- The identically zero map is a Siegel modular section for every dominant weight and level. -/
@[simp]
theorem isSiegelModularSection_zero (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) (N : ℕ) :
    IsSiegelModularSection k₁ k₂ hk N 0 := by
  intro _ _ _
  simp

/-- Pointwise sums of Siegel modular sections of weight `(k₁, k₂)` and level `N` remain Siegel
modular sections. -/
theorem IsSiegelModularSection.add {k₁ k₂ N : ℕ} {hk : k₂ ≤ k₁}
    {f₁ f₂ : Matrix.SiegelUpperHalfSpace (Fin 2) → (Fin (k₁ - k₂ + 1) → ℂ)}
    (hf₁ : IsSiegelModularSection k₁ k₂ hk N f₁)
    (hf₂ : IsSiegelModularSection k₁ k₂ hk N f₂) :
    IsSiegelModularSection k₁ k₂ hk N (f₁ + f₂) := by
  intro γ hγ τ
  simp only [Pi.add_apply, hf₁ γ hγ τ, hf₂ γ hγ τ, map_add]

/-- Complex scalar multiples of Siegel modular sections of weight `(k₁, k₂)` and level `N` remain
Siegel modular sections. -/
theorem IsSiegelModularSection.smul {k₁ k₂ N : ℕ} {hk : k₂ ≤ k₁} (c : ℂ)
    {f : Matrix.SiegelUpperHalfSpace (Fin 2) → (Fin (k₁ - k₂ + 1) → ℂ)}
    (hf : IsSiegelModularSection k₁ k₂ hk N f) :
    IsSiegelModularSection k₁ k₂ hk N (c • f) := by
  intro γ hγ τ
  simp only [Pi.smul_apply, hf γ hγ τ, map_smul]

/-- Level-refinement functoriality for modular sections: if `N₁ ∣ N₂`, every Siegel modular section
at level `N₁` is also a Siegel modular section at level `N₂`. -/
theorem IsSiegelModularSection.of_dvd {k₁ k₂ N₁ N₂ : ℕ} {hk : k₂ ≤ k₁} (hdvd : N₁ ∣ N₂)
    {f : Matrix.SiegelUpperHalfSpace (Fin 2) → (Fin (k₁ - k₂ + 1) → ℂ)}
    (hf : IsSiegelModularSection k₁ k₂ hk N₁ f) :
    IsSiegelModularSection k₁ k₂ hk N₂ f :=
  fun γ hγ τ ↦ hf γ (principalSiegelCongruenceSubgroup_antitone_of_dvd hdvd hγ) τ

end SiegelThreefoldAndWeights

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.PrincipallyPolarizedModuli
