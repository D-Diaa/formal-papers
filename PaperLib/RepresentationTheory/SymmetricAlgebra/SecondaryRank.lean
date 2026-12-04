module

public import PaperLib.RepresentationTheory.SymmetricAlgebra.Hironaka
public import TauCeti.RepresentationTheory.Dual

import Mathlib.RingTheory.MvPolynomial.Expand
import TauCeti.LinearAlgebra.Charpoly.FixedSubmodule
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.RepresentationTheory.SymmetricAlgebra.Degrees
import TauCeti.RepresentationTheory.SymmetricAlgebra.FaithfulImage
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Secondary-Invariant Rank Formulas and Characteristic-Zero Hironaka Decompositions

In characteristic zero, combining the formal weighted Hilbert series of a homogeneous Hironaka
basis with Molien's invariant-series formula determines the rank of any finite secondary basis of
`hP.invariantsSubmodule` over `Algebra.adjoin K (Set.range P)` from the primary degrees `d` and the
effective group order `Nat.card (Set.range ρ)` (equivalently `Fintype.card G / Nat.card ρ.ker`).
This module proves the characteristic-zero secondary-invariant rank identities, establishes
unconditional primary-and-secondary Hironaka decompositions for any finite-group representation and
its contragredient `ρ.dual`, and constructs concrete faithful (`C₂` acting by `-I₂` on `ℚ²`,
secondary rank `2 > 1`) and non-faithful (`S₃` acting by sign on `ℚ`, `#S₃ = 6 ∤ 2` while
`#(range ρ) = 2`) witnesses over `ℚ` under standard Lean axioms.

## Main declarations

- `Representation.IsPrimaryInvariantSystem.rank_mul_card_eq_card_ker_mul_prod`,
  `Representation.IsPrimaryInvariantSystem.rank_mul_card_range_eq_prod`,
  `Representation.IsPrimaryInvariantSystem.rank_mul_card_eq_prod_of_injective`,
  `Representation.IsPrimaryInvariantSystem.card_dvd_prod_of_injective`,
  `Representation.IsPrimaryInvariantSystem.rank_eq_prod_div_card_of_injective`: characteristic-zero
  secondary-invariant rank and divisibility formulas in kernel, effective-image, and faithful forms.
- `Representation.exists_hironaka_decomposition`,
  `Representation.exists_dual_hironaka_decomposition`: unconditional characteristic-zero primary
  invariant systems and homogeneous secondary bases with exact rank formulas for `ρ` and `ρ.dual`.
- `Representation.cyclicTwoNegPlaneRat`, `Representation.cyclicTwoNegPlanePrimary`,
  `Representation.isPrimaryInvariantSystem_cyclicTwoNegPlane`,
  `Representation.rank_cyclicTwoNegPlane_eq_two`,
  `Representation.cyclicTwoNegPlaneSecondaryBasis`: faithful `C₂`-action on `ℚ²` with primary
  invariants `(x₀², x₁²)` and homogeneous secondary basis `(1, x₀ x₁)` of rank `2`.
- `Representation.permThreeSignLineRat`, `Representation.permThreeSignLinePrimary`,
  `Representation.isPrimaryInvariantSystem_permThreeSignLine`,
  `Representation.adjoin_permThreeSignLinePrimary_eq`,
  `Representation.permThreeSignLineSecondaryBasis`,
  `Representation.rank_permThreeSignLine_eq_one`,
  `Representation.not_card_dvd_prod_permThreeSignLine`: non-faithful `S₃` sign action on `ℚ`
  separating effective image order `#(range ρ) = 2` from ambient group order `#S₃ = 6`.
-/

public section

open SymmetricAlgebra TauCeti.SymmetricAlgebra

namespace Representation

/-! ### 1. Secondary-Invariant Rank Formula and Unconditional Hironaka Decompositions -/

section RankAndExistence

private lemma natCard_ker_mul_natCard_range {R G M : Type*} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup M] [Module R M] (ρ : Representation R G M) :
    Nat.card ρ.ker * Nat.card (Set.range ρ) = Fintype.card G := by
  have hker_eq : ρ.asGroupHom.ker = ρ.ker := by
    ext g; rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Units.ext_iff]; rfl
  let uval : (M →ₗ[R] M)ˣ → (M →ₗ[R] M) := Units.val
  have himg : uval '' (ρ.asGroupHom.range : Set (M →ₗ[R] M)ˣ) = Set.range ρ := by
    ext f; constructor
    · rintro ⟨_, ⟨g, hg⟩, rfl⟩; exact ⟨g, congrArg Units.val hg⟩
    · rintro ⟨g, rfl⟩; exact ⟨ρ.asGroupHom g, ⟨g, rfl⟩, rfl⟩
  have hcard_gl : Nat.card ρ.asGroupHom.range = Nat.card (Set.range ρ) := by
    change Nat.card (ρ.asGroupHom.range : Set (M →ₗ[R] M)ˣ) = Nat.card (Set.range ρ)
    rw [← himg]; exact Nat.card_congr (Equiv.Set.image uval _ fun _ _ h ↦ Units.ext h)
  have hidx : ρ.asGroupHom.ker.index = Nat.card ρ.asGroupHom.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ.asGroupHom).toEquiv
  rw [← hcard_gl, ← hidx, ← hker_eq, Subgroup.card_mul_index, Nat.card_eq_fintype_card]

namespace IsPrimaryInvariantSystem

section RankFormula

private noncomputable abbrev substOneSubPS (K : Type*) [CommRing K] :
    Polynomial K →ₐ[K] PowerSeries K :=
  Polynomial.aeval ((1 : PowerSeries K) - PowerSeries.X)

variable {K G M ι κ : Type*} [Field K] [CharZero K] [Group G] [Fintype G] [AddCommGroup M]
  [Module K M] [FiniteDimensional K M] [Fintype ι] [Fintype κ]
  {ρ : Representation K G M} {P : ι → SymmetricAlgebra K M} {d : ι → ℕ}

/-- **Secondary-invariant rank formula (with kernel order):** over a field `K` of characteristic
zero, `Fintype.card κ * Fintype.card G = Nat.card ρ.ker * ∏ i, d i`. -/
theorem rank_mul_card_eq_card_ker_mul_prod (hP : ρ.IsPrimaryInvariantSystem P d)
    (S : Module.Basis κ (Algebra.adjoin K (Set.range P)) hP.invariantsSubmodule) :
    Fintype.card κ * Fintype.card G = Nat.card ρ.ker * ∏ i, d i := by
  classical
  have : Invertible (Fintype.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨m, e, S₀, hS₀⟩ := hP.exists_homogeneous_basis_invariants
  have hcard_κ : Fintype.card κ = m := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (S.indexEquiv S₀)
  rw [hcard_κ]; set n := Module.finrank K M; have hcard_ι : Fintype.card ι = n := hP.card_eq_finrank
  let rev (g : G) : Polynomial K := (ρ g).charpoly.reverse
  let fixDim (g : G) : ℕ := Module.finrank K (ρ g).fixedSubmodule
  let ψ := substOneSubPS K; let u : PowerSeries K := PowerSeries.X
  have hps_id : (∑ g : G, (rev g : PowerSeries K)⁻¹) * ∏ i, (1 - u ^ d i) =
      (Fintype.card G : PowerSeries K) * ∑ j : Fin m, u ^ e j := by
    have hsmul := congrArg (fun f : PowerSeries K ↦ (Fintype.card G : K) • f)
      ρ.mk_finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_eq_sum_inv_reverse_charpoly
    rw [smul_smul, mul_invOf_self, one_smul] at hsmul
    have hmul := congrArg (· * ∏ i, (1 - u ^ d i)) hsmul.symm
    rwa [Algebra.smul_mul_assoc, hP.mk_finrank_invariants_mul_prod_one_sub_X_pow S₀ hS₀,
      Algebra.smul_def, map_natCast] at hmul
  have hc0_ne : ∀ h : G, PowerSeries.constantCoeff (rev h : PowerSeries K) ≠ 0 := fun h ↦ by
    simp [rev, Polynomial.coeff_zero_reverse, (LinearMap.charpoly_monic (ρ h)).leadingCoeff]
  have hpoly_id : (∑ g : G, ∏ h ∈ Finset.univ.erase g, rev h) * ∏ i, (1 - Polynomial.X ^ d i) =
      ((Fintype.card G : Polynomial K) * ∑ j : Fin m, Polynomial.X ^ e j) * ∏ h : G, rev h := by
    apply Polynomial.coe_injective K
    simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_sum, map_prod, map_sub,
      map_one, map_pow, map_natCast]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    have hsum_inv : (∑ g : G, ∏ h ∈ Finset.univ.erase g, (rev h : PowerSeries K)) =
        (∑ g : G, (rev g : PowerSeries K)⁻¹) * ∏ h : G, (rev h : PowerSeries K) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun g _ ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g), ← mul_assoc,
          PowerSeries.inv_mul_cancel _ (hc0_ne g), one_mul]
    rw [hsum_inv, mul_right_comm, hps_id]
  have hG_ne : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hss : ∀ g : G, Module.End.IsFinitelySemisimple (ρ g) := fun g ↦
    (Module.End.isSemisimple_of_pow_eq_one hG_ne
      (by rw [← map_pow, pow_card_eq_one, map_one])).isFinitelySemisimple
  choose R hR hR1 using fun g : G ↦ (hss g).exists_reverse_charpoly_eq_one_sub_X_pow_mul
  have hb_ne : ∀ g : G, PowerSeries.constantCoeff (ψ (R g)) ≠ 0 := fun g ↦ by
    simpa only [ψ, substOneSubPS, PowerSeries.constantCoeff_polynomial_aeval, map_sub, map_one,
      PowerSeries.constantCoeff_X, sub_zero] using hR1 g
  have hsubst : ∀ g : G, ψ (rev g) = u ^ fixDim g * ψ (R g) := fun g ↦ by
    dsimp only [ψ, substOneSubPS, rev, fixDim, u]
    rw [hR g, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X, sub_sub_cancel]
  have hprod_ne : (∏ h : G, ψ (rev h)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ ↦ by
    rw [hsubst h]
    exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) fun h0 ↦ hb_ne h (by rw [h0, map_zero])
  set A_ps : PowerSeries K := ∑ g : G, u ^ (n - fixDim g) * (ψ (R g))⁻¹
  have hA_mul : A_ps * ∏ h : G, ψ (rev h) =
      u ^ n * ∑ g : G, ∏ h ∈ Finset.univ.erase g, ψ (rev h) := by
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hle : fixDim g ≤ n := Submodule.finrank_le _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g), hsubst g]
    calc u ^ (n - fixDim g) * (ψ (R g))⁻¹ *
          ((u ^ fixDim g * ψ (R g)) * ∏ h ∈ Finset.univ.erase g, ψ (rev h))
        = (u ^ (n - fixDim g) * u ^ fixDim g) * ((ψ (R g))⁻¹ * ψ (R g)) *
            ∏ h ∈ Finset.univ.erase g, ψ (rev h) := by ring
      _ = u ^ n * ∏ h ∈ Finset.univ.erase g, ψ (rev h) := by
        rw [← pow_add, Nat.sub_add_cancel hle, PowerSeries.inv_mul_cancel _ (hb_ne g), mul_one]
  have hsubst_poly := congrArg ψ hpoly_id; dsimp only [ψ, substOneSubPS] at hsubst_poly
  simp only [map_mul, map_sum, map_prod, map_sub, map_one, map_pow, map_natCast,
    Polynomial.aeval_X] at hsubst_poly
  have hXn_eq : A_ps * ∏ i, (1 - (1 - u) ^ d i) =
      ((Fintype.card G : PowerSeries K) * ∑ j : Fin m, (1 - u) ^ e j) * u ^ n :=
    mul_right_cancel₀ hprod_ne <| by rw [mul_right_comm A_ps, hA_mul, mul_assoc, hsubst_poly]; ring
  set Geom : PowerSeries K := ∏ i : ι, ∑ r ∈ Finset.range (d i), (1 - u) ^ r
  have hfactor : (∏ i : ι, (1 - (1 - u) ^ d i)) = u ^ n * Geom := by
    have h1 : ∀ i : ι, (1 - (1 - u) ^ d i) = u * ∑ r ∈ Finset.range (d i), (1 - u) ^ r := fun i ↦ by
      rw [← mul_neg_geom_sum (1 - u) (d i), sub_sub_cancel]
    simp_rw [h1]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_ι]
  have hAS_eq : A_ps * Geom = (Fintype.card G : PowerSeries K) * ∑ j : Fin m, (1 - u) ^ e j :=
    mul_left_cancel₀ (pow_ne_zero n PowerSeries.X_ne_zero) <| by
      rw [← mul_assoc, mul_comm (u ^ n) A_ps, mul_assoc, ← hfactor, hXn_eq, mul_comm]
  have hfix_ker : ∀ g ∈ ρ.ker, (ρ g).fixedSubmodule = ⊤ := fun g hg ↦ by
    have hg1 : ρ g = 1 := hg; ext v; simp [hg1]
  have hR_one : ∀ g ∈ ρ.ker, R g = 1 := fun g hg ↦ by
    have hmul_R := hR g
    rw [hfix_ker g hg, finrank_top, MonoidHom.mem_ker.mp hg, LinearMap.charpoly_one,
      Polynomial.reverse_X_sub_one_pow] at hmul_R
    exact (mul_left_cancel₀ (pow_ne_zero n Polynomial.one_sub_X_ne_zero)
      ((mul_one _).trans hmul_R)).symm
  have hconst_A : PowerSeries.constantCoeff A_ps = (Nat.card ρ.ker : K) := by
    rw [map_sum]
    have hterm : ∀ g : G, PowerSeries.constantCoeff (u ^ (n - fixDim g) * (ψ (R g))⁻¹) =
        if g ∈ ρ.ker then 1 else 0 := fun g ↦ by
      by_cases hg : g ∈ ρ.ker
      · dsimp only [fixDim]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hg hnot), hfix_ker g hg, finrank_top,
          Nat.sub_self, pow_zero, one_mul, hR_one g hg, map_one, inv_one, map_one]
      · have hlt : fixDim g < n := lt_of_le_of_ne (Submodule.finrank_le _) fun heq ↦ hg <| by
          have htop : (ρ g).fixedSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq heq
          rw [MonoidHom.mem_ker]; ext v
          exact LinearMap.mem_fixedSubmodule_iff.mp (htop ▸ Submodule.mem_top)
        rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hg, map_mul, map_pow]; dsimp only [u]
        rw [PowerSeries.constantCoeff_X, zero_pow (Nat.sub_pos_of_lt hlt).ne', zero_mul]
    simp_rw [hterm]; rw [Finset.sum_boole, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hconst_Geom : PowerSeries.constantCoeff Geom = ∏ i : ι, (d i : K) := by
    dsimp only [Geom, u]; rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [map_sum]; simp
  have hconst_rhs : PowerSeries.constantCoeff
      ((Fintype.card G : PowerSeries K) * ∑ j : Fin m, (1 - u) ^ e j) =
      (Fintype.card G : K) * (m : K) := by dsimp only [u]; rw [map_mul, map_natCast, map_sum]; simp
  have hconst_eq := congrArg PowerSeries.constantCoeff hAS_eq
  rw [map_mul, hconst_A, hconst_Geom, hconst_rhs] at hconst_eq
  have hcast : ((m * Fintype.card G : ℕ) : K) = ((Nat.card ρ.ker * ∏ i, d i : ℕ) : K) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, mul_comm (m : K), ← hconst_eq]
  exact Nat.cast_inj.mp hcast

omit [Fintype G] in
/-- **Secondary-invariant rank formula (effective image order):**
`Fintype.card κ * Nat.card (Set.range ρ) = ∏ i, d i`. -/
theorem rank_mul_card_range_eq_prod [Finite G] (hP : ρ.IsPrimaryInvariantSystem P d)
    (S : Module.Basis κ (Algebra.adjoin K (Set.range P)) hP.invariantsSubmodule) :
    Fintype.card κ * Nat.card (Set.range ρ) = ∏ i, d i := by
  have : Fintype G := Fintype.ofFinite G; have hker_prod := hP.rank_mul_card_eq_card_ker_mul_prod S
  refine Nat.mul_left_cancel (Nat.card_pos (α := ρ.ker)) ?_
  calc Nat.card ρ.ker * (Fintype.card κ * Nat.card (Set.range ρ))
      = Fintype.card κ * (Nat.card ρ.ker * Nat.card (Set.range ρ)) := by ring
    _ = Fintype.card κ * Fintype.card G := by rw [natCard_ker_mul_natCard_range ρ]
    _ = Nat.card ρ.ker * ∏ i, d i := hker_prod

/-- For a faithful representation `ρ` in characteristic zero, `Fintype.card κ * Fintype.card G`
equals `∏ i, d i`. -/
theorem rank_mul_card_eq_prod_of_injective (hP : ρ.IsPrimaryInvariantSystem P d)
    (hρ : Function.Injective ρ)
    (S : Module.Basis κ (Algebra.adjoin K (Set.range P)) hP.invariantsSubmodule) :
    Fintype.card κ * Fintype.card G = ∏ i, d i := by
  have h := hP.rank_mul_card_eq_card_ker_mul_prod S
  rwa [(MonoidHom.ker_eq_bot_iff ρ).mpr hρ, Subgroup.card_bot, one_mul] at h

/-- For a faithful representation `ρ` in characteristic zero, `#G` divides `∏ i, d i`. -/
theorem card_dvd_prod_of_injective (hP : ρ.IsPrimaryInvariantSystem P d)
    (hρ : Function.Injective ρ) : Fintype.card G ∣ ∏ i, d i := by
  have : Invertible (Fintype.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨m, _, S₀, _⟩ := hP.exists_homogeneous_basis_invariants
  exact ⟨m, by rw [mul_comm, ← Fintype.card_fin m, hP.rank_mul_card_eq_prod_of_injective hρ S₀]⟩

/-- For a faithful representation `ρ` in characteristic zero, every finite secondary basis `S` has
cardinality `(∏ i, d i) / Fintype.card G`. -/
theorem rank_eq_prod_div_card_of_injective (hP : ρ.IsPrimaryInvariantSystem P d)
    (hρ : Function.Injective ρ)
    (S : Module.Basis κ (Algebra.adjoin K (Set.range P)) hP.invariantsSubmodule) :
    Fintype.card κ = (∏ i, d i) / Fintype.card G :=
  Nat.eq_div_of_mul_eq_left Fintype.card_ne_zero (hP.rank_mul_card_eq_prod_of_injective hρ S)

end RankFormula

end IsPrimaryInvariantSystem

/-- **Unconditional Hironaka decomposition in characteristic zero:** every finite-dimensional
representation `ρ` of a finite group `G` over a characteristic-zero field `K` admits a primary
invariant system `(P, d)` indexed by `Fin (Module.finrank K M)` and a homogeneous secondary basis
`S` of rank `m` with `m * Nat.card (Set.range ρ) = ∏ i, d i`. -/
theorem exists_hironaka_decomposition {K G M : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (ρ : Representation K G M) :
    ∃ (P : Fin (Module.finrank K M) → SymmetricAlgebra K M)
      (d : Fin (Module.finrank K M) → ℕ)
      (hP : ρ.IsPrimaryInvariantSystem P d) (m : ℕ) (e : Fin m → ℕ)
      (S : Module.Basis (Fin m) (Algebra.adjoin K (Set.range P)) hP.invariantsSubmodule),
      (∀ j, (S j : SymmetricAlgebra K M) ∈ homogeneousSubmodule K M (e j)) ∧
        m * Nat.card (Set.range ρ) = ∏ i, d i ∧
        m * Fintype.card G = Nat.card ρ.ker * ∏ i, d i := by
  have : Invertible (Fintype.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨P, d, hP⟩ := ρ.exists_isPrimaryInvariantSystem_of_charZero
  obtain ⟨m, e, S, hS⟩ := hP.exists_homogeneous_basis_invariants
  exact ⟨P, d, hP, m, e, S, hS,
    by simpa only [Fintype.card_fin] using
      IsPrimaryInvariantSystem.rank_mul_card_range_eq_prod (G := G) hP S,
    by simpa only [Fintype.card_fin] using hP.rank_mul_card_eq_card_ker_mul_prod S⟩

/-- **Unconditional contragredient Hironaka decomposition in characteristic zero:** `ρ.dual` on
`Module.Dual K V` admits a primary invariant system indexed by `Fin (Module.finrank K V)` and a
homogeneous secondary basis of rank `m` with `m * Nat.card (Set.range ρ) = ∏ i, d i`. -/
theorem exists_dual_hironaka_decomposition {K G V : Type*} [Field K] [CharZero K] [Group G]
    [Fintype G] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V) :
    ∃ (P : Fin (Module.finrank K V) → SymmetricAlgebra K (Module.Dual K V))
      (d : Fin (Module.finrank K V) → ℕ)
      (hP : ρ.dual.IsPrimaryInvariantSystem P d) (m : ℕ) (e : Fin m → ℕ)
      (S : Module.Basis (Fin m) (Algebra.adjoin K (Set.range P)) hP.invariantsSubmodule),
      (∀ j, (S j : SymmetricAlgebra K (Module.Dual K V)) ∈
        homogeneousSubmodule K (Module.Dual K V) (e j)) ∧
        m * Nat.card (Set.range ρ) = ∏ i, d i ∧
        m * Fintype.card G = Nat.card ρ.ker * ∏ i, d i := by
  obtain ⟨P₀, d₀, hP₀, _⟩ := ρ.dual.exists_hironaka_decomposition
  let eqvFin : Fin (Module.finrank K V) ≃ Fin (Module.finrank K (Module.Dual K V)) :=
    finCongr Subspace.dual_finrank_eq.symm
  have hP := hP₀.reindex eqvFin
  have hker_eq : ρ.dual.ker = ρ.ker := by ext g; simp [MonoidHom.mem_ker]
  have : Invertible (Fintype.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨m', e', S', hS'⟩ := hP.exists_homogeneous_basis_invariants
  have hm_ker : m' * Fintype.card G = Nat.card ρ.ker * ∏ i, (d₀ ∘ eqvFin) i := by
    simpa only [Fintype.card_fin, hker_eq] using hP.rank_mul_card_eq_card_ker_mul_prod S'
  have hm_range : m' * Nat.card (Set.range ρ) = ∏ i, (d₀ ∘ eqvFin) i :=
    Nat.mul_left_cancel Nat.card_pos <| calc
      Nat.card ρ.ker * (m' * Nat.card (Set.range ρ))
        = m' * (Nat.card ρ.ker * Nat.card (Set.range ρ)) := by ring
      _ = m' * Fintype.card G := by rw [natCard_ker_mul_natCard_range ρ]
      _ = Nat.card ρ.ker * ∏ i, (d₀ ∘ eqvFin) i := hm_ker
  exact ⟨P₀ ∘ eqvFin, d₀ ∘ eqvFin, hP, m', e', S', hS', hm_range, hm_ker⟩

end RankAndExistence

/-! ### 2. Concrete Witnesses over `ℚ` -/

section ConcreteWitnesses

private lemma isPrimary_sq_basis {G M κ : Type*} [Group G] [AddCommGroup M] [Module ℚ M]
    [FiniteDimensional ℚ M] [Finite κ] (ρ : Representation ℚ G M) (b : Module.Basis κ ℚ M)
    (hinv : ∀ i, ι ℚ M (b i) ^ 2 ∈ ρ.symmetricAlgebraInvariants) :
    ρ.IsPrimaryInvariantSystem (fun i ↦ ι ℚ M (b i) ^ 2) (fun _ ↦ 2) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ; rw [isPrimaryInvariantSystem_iff_isIntegral]
  let P : κ → SymmetricAlgebra ℚ M := fun i ↦ ι ℚ M (b i) ^ 2
  let eqv := SymmetricAlgebra.equivMvPolynomial b
  refine ⟨fun _ ↦ by decide, hinv,
    fun i ↦ SetLike.pow_mem_graded 2 (ι_mem_homogeneousSubmodule ℚ M (b i)), ?_, ?_⟩
  · rw [AlgebraicIndependent]
    have hcomp : eqv.toAlgHom.comp (MvPolynomial.aeval P) = MvPolynomial.expand 2 := by
      ext i; simp [eqv, P]
    exact Function.Injective.of_comp (f := eqv) <| by
      change Function.Injective (eqv.toAlgHom.comp (MvPolynomial.aeval P))
      rw [hcomp]; exact MvPolynomial.expand_injective (by decide)
  · set R₀ := Algebra.adjoin ℚ (Set.range P)
    have hint_term : ∀ (v : M) (i : κ), IsIntegral R₀ (b.repr v i • ι ℚ M (b i)) := fun v i ↦ by
      rw [show b.repr v i • ι ℚ M (b i) = algebraMap ℚ R₀ (b.repr v i) • ι ℚ M (b i) from rfl]
      exact IsIntegral.smul _ ⟨Polynomial.X ^ 2 -
        Polynomial.C ⟨P i, Algebra.subset_adjoin ⟨i, rfl⟩⟩,
        Polynomial.monic_X_pow_sub_C _ (by decide), by simp [P]⟩
    have hint_gen : ∀ v : M, IsIntegral R₀ (ι ℚ M v) := fun v ↦ by
      rw [← b.sum_repr v, map_sum]
      have hfin : ∀ s : Finset κ, IsIntegral R₀ (∑ i ∈ s, ι ℚ M (b.repr v i • b i)) := fun s ↦
        Finset.induction_on s isIntegral_zero fun i s hi ih ↦ by
          rw [Finset.sum_insert hi, map_smul]; exact (hint_term v i).add ih
      exact hfin Finset.univ
    refine ⟨fun p ↦ ?_⟩
    have hp_mem : p ∈ Algebra.adjoin ℚ (Set.range (ι ℚ M)) :=
      SymmetricAlgebra.adjoin_range_ι ℚ M ▸ Algebra.mem_top
    exact Algebra.adjoin_induction (fun _ ⟨v, hv⟩ ↦ hv ▸ hint_gen v)
      (fun r ↦ by
        rw [show algebraMap ℚ (SymmetricAlgebra ℚ M) r =
          algebraMap R₀ (SymmetricAlgebra ℚ M) (algebraMap ℚ R₀ r) from rfl]
        exact isIntegral_algebraMap)
      (fun _ _ _ _ hx hy ↦ hx.add hy) (fun _ _ _ _ hx hy ↦ hx.mul hy) hp_mem

private lemma forall_multiplicative_zmod_two {P : Multiplicative (ZMod 2) → Prop} (h0 : P 1)
    (h1 : P (Multiplicative.ofAdd 1)) (g : Multiplicative (ZMod 2)) : P g := by
  rcases Multiplicative.toAdd.surjective g with ⟨ag, rfl⟩; fin_cases ag
  · exact h0
  · exact h1

/-- Faithful representation of `Multiplicative (ZMod 2)` on `Fin 2 → ℚ` acting by `-I₂`. -/
def cyclicTwoNegPlaneRat : Representation ℚ (Multiplicative (ZMod 2)) (Fin 2 → ℚ) where
  toFun g := ((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) • LinearMap.id
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp; ring

/-- Action formula for `Representation.cyclicTwoNegPlaneRat`. -/
@[simp, grind =] theorem cyclicTwoNegPlaneRat_apply (g : Multiplicative (ZMod 2)) (v : Fin 2 → ℚ) :
    cyclicTwoNegPlaneRat g v = ((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) • v := (rfl)

/-- `cyclicTwoNegPlaneRat` is faithful (`Function.Injective`). -/
theorem cyclicTwoNegPlaneRat_injective : Function.Injective cyclicTwoNegPlaneRat := by
  refine forall_multiplicative_zmod_two ?_ ?_
  · refine forall_multiplicative_zmod_two (fun _ ↦ rfl) fun hgh ↦ ?_
    have h1 := congrFun (LinearMap.congr_fun hgh (fun _ ↦ 1)) 0
    norm_num [cyclicTwoNegPlaneRat_apply, TauCeti.cyclicTwoSign_ofAdd_one] at h1
  · refine forall_multiplicative_zmod_two (fun hgh ↦ ?_) (fun _ ↦ rfl)
    have h1 := congrFun (LinearMap.congr_fun hgh (fun _ ↦ 1)) 0
    norm_num [cyclicTwoNegPlaneRat_apply, TauCeti.cyclicTwoSign_ofAdd_one] at h1

/-- Primary invariant family `(x₀², x₁²)` for `cyclicTwoNegPlaneRat` on `Fin 2 → ℚ`. -/
noncomputable def cyclicTwoNegPlanePrimary : Fin 2 → SymmetricAlgebra ℚ (Fin 2 → ℚ) :=
  fun i ↦ ι ℚ (Fin 2 → ℚ) (Pi.basisFun ℚ (Fin 2) i) ^ 2

/-- Defining formula for `Representation.cyclicTwoNegPlanePrimary`. -/
theorem cyclicTwoNegPlanePrimary_def (i : Fin 2) :
    cyclicTwoNegPlanePrimary i = ι ℚ (Fin 2 → ℚ) (Pi.basisFun ℚ (Fin 2) i) ^ 2 := (rfl)

/-- `(x₀², x₁²)` of uniform degree `2` is a primary invariant system for `cyclicTwoNegPlaneRat`. -/
theorem isPrimaryInvariantSystem_cyclicTwoNegPlane :
    cyclicTwoNegPlaneRat.IsPrimaryInvariantSystem cyclicTwoNegPlanePrimary (fun _ ↦ 2) :=
  isPrimary_sq_basis cyclicTwoNegPlaneRat (Pi.basisFun ℚ (Fin 2)) fun i ↦ by
    rw [mem_symmetricAlgebraInvariants]; refine forall_multiplicative_zmod_two (by simp) ?_
    simp [symmetricAlgebra_apply, TauCeti.cyclicTwoSign_ofAdd_one]

/-- Every finite secondary basis of `cyclicTwoNegPlaneRat` over `ℚ[x₀², x₁²]` has rank `2 > 1`. -/
theorem rank_cyclicTwoNegPlane_eq_two {κ : Type*} [Fintype κ]
    (S : Module.Basis κ (Algebra.adjoin ℚ (Set.range cyclicTwoNegPlanePrimary))
      isPrimaryInvariantSystem_cyclicTwoNegPlane.invariantsSubmodule) :
    Fintype.card κ = 2 := by
  rw [isPrimaryInvariantSystem_cyclicTwoNegPlane.rank_eq_prod_div_card_of_injective
    cyclicTwoNegPlaneRat_injective S]
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
  rw [hcard]; norm_num

private noncomputable def cyclicTwoNegPlaneSecondaryVec :
    Fin 2 → isPrimaryInvariantSystem_cyclicTwoNegPlane.invariantsSubmodule :=
  ![⟨1, (isPrimaryInvariantSystem_cyclicTwoNegPlane.mem_invariantsSubmodule 1).mpr
      cyclicTwoNegPlaneRat.symmetricAlgebraInvariants.one_mem⟩,
    ⟨ι ℚ (Fin 2 → ℚ) (Pi.basisFun ℚ (Fin 2) 0) * ι ℚ (Fin 2 → ℚ) (Pi.basisFun ℚ (Fin 2) 1), by
      rw [isPrimaryInvariantSystem_cyclicTwoNegPlane.mem_invariantsSubmodule,
        mem_symmetricAlgebraInvariants]; refine forall_multiplicative_zmod_two (by simp) ?_
      simp [symmetricAlgebra_apply, TauCeti.cyclicTwoSign_ofAdd_one]⟩]

private theorem cyclicTwoNegPlaneSecondaryVec_li_and_span :
    LinearIndependent (Algebra.adjoin ℚ (Set.range cyclicTwoNegPlanePrimary))
        cyclicTwoNegPlaneSecondaryVec ∧
      Submodule.span (Algebra.adjoin ℚ (Set.range cyclicTwoNegPlanePrimary))
        (Set.range cyclicTwoNegPlaneSecondaryVec) = ⊤ := by
  classical
  let hP := isPrimaryInvariantSystem_cyclicTwoNegPlane
  let R₀ := Algebra.adjoin ℚ (Set.range cyclicTwoNegPlanePrimary)
  let b := Pi.basisFun ℚ (Fin 2); let x₀ := ι ℚ (Fin 2 → ℚ) (b 0); let x₁ := ι ℚ (Fin 2 → ℚ) (b 1)
  have hx0_sq : x₀ ^ 2 ∈ R₀ := Algebra.subset_adjoin ⟨0, rfl⟩
  have hx1_sq : x₁ ^ 2 ∈ R₀ := Algebra.subset_adjoin ⟨1, rfl⟩
  let Svec := cyclicTwoNegPlaneSecondaryVec
  let σ : SymmetricAlgebra ℚ (Fin 2 → ℚ) →ₐ[ℚ] SymmetricAlgebra ℚ (Fin 2 → ℚ) :=
    SymmetricAlgebra.map ℚ (b.constr ℚ ![b 0, -b 1])
  have hσ_x0 : σ x₀ = x₀ := by simp [σ, x₀, b]
  have hσ_x1 : σ x₁ = -x₁ := by simp [σ, x₁, b]
  have hσ_R₀ : ∀ r ∈ R₀, σ r = r := fun r hr ↦ Algebra.adjoin_induction
    (fun _ ⟨i, hi⟩ ↦ by
      subst hi; fin_cases i
      · change σ (x₀ ^ 2) = x₀ ^ 2; rw [map_pow, hσ_x0]
      · change σ (x₁ ^ 2) = x₁ ^ 2; rw [map_pow, hσ_x1, neg_sq])
    (AlgHom.commutes σ) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb])
    (fun _ _ _ _ ha hb ↦ by rw [map_mul, ha, hb]) hr
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc
    have hval : (c 0).1 + (c 1).1 * (x₀ * x₁) = 0 := by
      have hsub := congrArg hP.invariantsSubmodule.subtype hc
      rw [map_zero, Fin.sum_univ_two, map_add] at hsub
      change ((c 0 • Svec 0 : hP.invariantsSubmodule) : SymmetricAlgebra ℚ (Fin 2 → ℚ)) +
        ((c 1 • Svec 1 : hP.invariantsSubmodule) : SymmetricAlgebra ℚ (Fin 2 → ℚ)) = 0 at hsub
      rw [hP.coe_smul_invariantsSubmodule, hP.coe_smul_invariantsSubmodule] at hsub
      simpa [Svec, cyclicTwoNegPlaneSecondaryVec, x₀, x₁, b] using hsub
    have hσ_val : (c 0).1 - (c 1).1 * (x₀ * x₁) = 0 := by
      have h0 := congrArg σ hval
      rw [map_add, map_mul, map_mul, map_zero, hσ_R₀ _ (c 0).2, hσ_R₀ _ (c 1).2,
        hσ_x0, hσ_x1, mul_neg, mul_neg, ← sub_eq_add_neg] at h0; exact h0
    have hc0_two : (2 : ℚ) • (c 0).1 = 0 := by rw [two_smul]; linear_combination hval + hσ_val
    have hc0 : (c 0).1 = 0 := (smul_eq_zero.mp hc0_two).resolve_left two_ne_zero
    have hx01_ne : x₀ * x₁ ≠ 0 := fun hzero ↦ by
      have h := congrArg (SymmetricAlgebra.equivMvPolynomial b) hzero
      rw [map_mul, map_zero] at h
      simp [x₀, x₁] at h
    have hc1 : (c 1).1 = 0 :=
      (mul_eq_zero.mp (by rwa [hc0, zero_add] at hval)).resolve_right hx01_ne
    intro i; fin_cases i <;> [exact Subtype.ext hc0; exact Subtype.ext hc1]
  · let Span4 (q : SymmetricAlgebra ℚ (Fin 2 → ℚ)) : Prop :=
      ∃ a b₁ c₁ d₁ : R₀, q = a.1 + b₁.1 * x₀ + c₁.1 * x₁ + d₁.1 * (x₀ * x₁)
    have hspan_full : ∀ p : SymmetricAlgebra ℚ (Fin 2 → ℚ), Span4 p := fun p ↦ by
      have hp_mem : p ∈ Algebra.adjoin ℚ (Set.range (ι ℚ (Fin 2 → ℚ))) :=
        SymmetricAlgebra.adjoin_range_ι ℚ (Fin 2 → ℚ) ▸ Algebra.mem_top
      exact Algebra.adjoin_induction
        (fun _ ⟨v, hv⟩ ↦ by
          subst hv; have hv_sum : v = v 0 • b 0 + v 1 • b 1 := by ext i; fin_cases i <;> simp [b]
          refine ⟨0, algebraMap ℚ R₀ (v 0), algebraMap ℚ R₀ (v 1), 0, ?_⟩
          conv_lhs => rw [hv_sum, map_add, map_smul, map_smul]
          change v 0 • x₀ + v 1 • x₁ = _; simp [Algebra.smul_def])
        (fun r ↦ ⟨algebraMap ℚ R₀ r, 0, 0, 0, by simp⟩)
        (fun _ _ _ _ ⟨a₁, b₁, c₁, d₁, h₁⟩ ⟨a₂, b₂, c₂, d₂, h₂⟩ ↦
          ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, by rw [h₁, h₂]; push_cast; ring⟩)
        (fun _ _ _ _ ⟨a₁, b₁, c₁, d₁, h₁⟩ ⟨a₂, b₂, c₂, d₂, h₂⟩ ↦
          ⟨a₁ * a₂ + b₁ * b₂ * ⟨x₀ ^ 2, hx0_sq⟩ + c₁ * c₂ * ⟨x₁ ^ 2, hx1_sq⟩ +
              d₁ * d₂ * ⟨x₀ ^ 2, hx0_sq⟩ * ⟨x₁ ^ 2, hx1_sq⟩,
            a₁ * b₂ + b₁ * a₂ + (c₁ * d₂ + d₁ * c₂) * ⟨x₁ ^ 2, hx1_sq⟩,
            a₁ * c₂ + c₁ * a₂ + (b₁ * d₂ + d₁ * b₂) * ⟨x₀ ^ 2, hx0_sq⟩,
            a₁ * d₂ + d₁ * a₂ + b₁ * c₂ + c₁ * b₂, by rw [h₁, h₂]; push_cast; ring⟩)
        hp_mem
    refine eq_top_iff.mpr fun ⟨p, hp⟩ _ ↦ ?_; obtain ⟨a, b₁, c₁, d₁, hp_eq⟩ := hspan_full p
    have hp_inv : p ∈ cyclicTwoNegPlaneRat.symmetricAlgebraInvariants :=
      (hP.mem_invariantsSubmodule p).mp hp
    let τ := SymmetricAlgebra.map ℚ (cyclicTwoNegPlaneRat (Multiplicative.ofAdd 1))
    have hτ_p : τ p = p := (cyclicTwoNegPlaneRat.symmetricAlgebra_apply _ p).symm.trans <|
      (cyclicTwoNegPlaneRat.mem_symmetricAlgebraInvariants p).mp hp_inv (Multiplicative.ofAdd 1)
    have hτ_R₀ : ∀ r : R₀, τ r.1 = r.1 := fun r ↦
      (cyclicTwoNegPlaneRat.symmetricAlgebra_apply _ r.1).symm.trans <|
        (cyclicTwoNegPlaneRat.mem_symmetricAlgebraInvariants r.1).mp
          (hP.adjoin_le_invariants r.2) (Multiplicative.ofAdd 1)
    have hτ_x0 : τ x₀ = -x₀ := by simp [τ, x₀, TauCeti.cyclicTwoSign_ofAdd_one]
    have hτ_x1 : τ x₁ = -x₁ := by simp [τ, x₁, TauCeti.cyclicTwoSign_ofAdd_one]
    have hτ_eq : p = a.1 - b₁.1 * x₀ - c₁.1 * x₁ + d₁.1 * (x₀ * x₁) := by
      have h := congrArg τ hp_eq; rw [hτ_p, map_add, map_add, map_add, map_mul, map_mul, map_mul,
        map_mul, hτ_R₀ a, hτ_R₀ b₁, hτ_R₀ c₁, hτ_R₀ d₁, hτ_x0, hτ_x1] at h; linear_combination h
    have hp_even : p = a.1 * 1 + d₁.1 * (x₀ * x₁) := by
      have h2 : (2 : ℚ) • p = (2 : ℚ) • (a.1 * 1 + d₁.1 * (x₀ * x₁)) := by
        rw [two_smul, two_smul]; linear_combination hp_eq + hτ_eq
      simpa [smul_smul] using congrArg ((2⁻¹ : ℚ) • ·) h2
    have hsub_eq : (⟨p, hp⟩ : hP.invariantsSubmodule) = a • Svec 0 + d₁ • Svec 1 :=
      Subtype.ext <| by
        rw [Submodule.coe_add, hP.coe_smul_invariantsSubmodule, hP.coe_smul_invariantsSubmodule]
        exact hp_even
    rw [hsub_eq]
    exact add_mem (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ d₁ (Submodule.subset_span ⟨1, rfl⟩))

/-- Explicit homogeneous secondary basis `(1, x₀ x₁)` of degrees `(0, 2)` for
`cyclicTwoNegPlaneRat` over `ℚ[x₀², x₁²]`, witnessing non-polynomial secondary rank `2 > 1`. -/
noncomputable def cyclicTwoNegPlaneSecondaryBasis :
    Module.Basis (Fin 2) (Algebra.adjoin ℚ (Set.range cyclicTwoNegPlanePrimary))
      isPrimaryInvariantSystem_cyclicTwoNegPlane.invariantsSubmodule :=
  Module.Basis.mk cyclicTwoNegPlaneSecondaryVec_li_and_span.1
    cyclicTwoNegPlaneSecondaryVec_li_and_span.2.ge

/-- Homogeneous degrees `(0, 2)` of `cyclicTwoNegPlaneSecondaryBasis`. -/
theorem cyclicTwoNegPlaneSecondaryBasis_mem_homogeneous (j : Fin 2) :
    (cyclicTwoNegPlaneSecondaryBasis j : SymmetricAlgebra ℚ (Fin 2 → ℚ)) ∈
      homogeneousSubmodule ℚ (Fin 2 → ℚ) (![0, 2] j) := by
  rw [cyclicTwoNegPlaneSecondaryBasis, Module.Basis.mk_apply]; fin_cases j
  · exact SetLike.GradedOne.one_mem (A := homogeneousSubmodule ℚ (Fin 2 → ℚ))
  · exact SetLike.GradedMul.mul_mem
      (ι_mem_homogeneousSubmodule ℚ (Fin 2 → ℚ) (Pi.basisFun ℚ (Fin 2) 0))
      (ι_mem_homogeneousSubmodule ℚ (Fin 2 → ℚ) (Pi.basisFun ℚ (Fin 2) 1))

/-- Non-faithful sign representation of `Equiv.Perm (Fin 3)` on `ℚ` (`#S₃ = 6`, `#image = 2`,
`#ker = 3`). -/
def permThreeSignLineRat : Representation ℚ (Equiv.Perm (Fin 3)) ℚ :=
  ofLinearCharacter ((Units.map (Int.castRingHom ℚ).toMonoidHom).comp Equiv.Perm.sign)

/-- Action formula for `Representation.permThreeSignLineRat`. -/
@[simp, grind =] theorem permThreeSignLineRat_apply (σ : Equiv.Perm (Fin 3)) (q : ℚ) :
    permThreeSignLineRat σ q = ((Equiv.Perm.sign σ : ℤ) : ℚ) * q := by simp [permThreeSignLineRat]

/-- `permThreeSignLineRat` is not faithful (`¬ Function.Injective`). -/
theorem permThreeSignLineRat_not_injective : ¬Function.Injective permThreeSignLineRat := by
  intro hinj; let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc_sign : Equiv.Perm.sign c = 1 := by decide
  have hc_eq : permThreeSignLineRat c = permThreeSignLineRat 1 :=
    LinearMap.ext fun q ↦ by simp [permThreeSignLineRat_apply, hc_sign]
  exact absurd (congrFun (congrArg DFunLike.coe (hinj hc_eq)) 0) (by decide)

/-- Kernel cardinality `#(ker permThreeSignLineRat) = 3`. -/
theorem natCard_ker_permThreeSignLineRat : Nat.card permThreeSignLineRat.ker = 3 := by
  have hmem : ∀ σ : Equiv.Perm (Fin 3), σ ∈ permThreeSignLineRat.ker ↔ Equiv.Perm.sign σ = 1 :=
    fun σ ↦ ⟨fun h ↦ by
      have h1 : ((Equiv.Perm.sign σ : ℤ) : ℚ) * 1 = 1 := by
        simpa [permThreeSignLineRat_apply] using LinearMap.congr_fun h 1
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · exact hs
      · exfalso; rw [hs] at h1; norm_num at h1,
    fun h ↦ LinearMap.ext fun q ↦ by simp [permThreeSignLineRat_apply, h]⟩
  let _fk : Fintype permThreeSignLineRat.ker := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.subtypeEquivRight hmem)]; decide

/-- Effective image order `#(range permThreeSignLineRat) = 2`. -/
theorem natCard_range_permThreeSignLineRat : Nat.card (Set.range permThreeSignLineRat) = 2 := by
  have hlagrange := natCard_ker_mul_natCard_range permThreeSignLineRat
  have hS3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rw [natCard_ker_permThreeSignLineRat, hS3] at hlagrange; omega

/-- Primary invariant family `(x²)` of degree `2` for `permThreeSignLineRat` on `ℚ`. -/
noncomputable def permThreeSignLinePrimary : Fin 1 → SymmetricAlgebra ℚ ℚ := fun _ ↦ ι ℚ ℚ 1 ^ 2

/-- Defining formula for `Representation.permThreeSignLinePrimary`. -/
theorem permThreeSignLinePrimary_def (i : Fin 1) : permThreeSignLinePrimary i = ι ℚ ℚ 1 ^ 2 :=
  (rfl)

/-- `(x²)` of degree `2` is a primary invariant system for `permThreeSignLineRat`. -/
theorem isPrimaryInvariantSystem_permThreeSignLine :
    permThreeSignLineRat.IsPrimaryInvariantSystem permThreeSignLinePrimary (fun _ ↦ 2) := by
  have hb : (fun i : Fin 1 ↦ ι ℚ ℚ (Module.Basis.singleton (Fin 1) ℚ i) ^ 2) =
      permThreeSignLinePrimary := by ext i; simp [permThreeSignLinePrimary_def]
  rw [← hb]; exact isPrimary_sq_basis permThreeSignLineRat (Module.Basis.singleton (Fin 1) ℚ)
    fun i ↦ by
      rw [mem_symmetricAlgebraInvariants]; intro σ
      rw [symmetricAlgebra_apply, map_pow, SymmetricAlgebra.map_apply_ι]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [permThreeSignLineRat_apply, hs]

/-- The invariant subalgebra `Sym_ℚ(ℚ)^{S₃}` under `permThreeSignLineRat` equals `ℚ[x²]`. -/
theorem adjoin_permThreeSignLinePrimary_eq :
    Algebra.adjoin ℚ (Set.range permThreeSignLinePrimary) =
      permThreeSignLineRat.symmetricAlgebraInvariants := by
  let R₀ := Algebra.adjoin ℚ (Set.range permThreeSignLinePrimary); let x := ι ℚ ℚ 1
  have hx_sq : x ^ 2 ∈ R₀ := Algebra.subset_adjoin ⟨0, rfl⟩
  have hspan2 : ∀ p : SymmetricAlgebra ℚ ℚ, ∃ a b : R₀, p = a.1 + b.1 * x := fun p ↦ by
    have hp_mem : p ∈ Algebra.adjoin ℚ (Set.range (ι ℚ ℚ)) :=
      SymmetricAlgebra.adjoin_range_ι ℚ ℚ ▸ Algebra.mem_top
    exact Algebra.adjoin_induction
      (fun _ ⟨v, hv⟩ ↦ ⟨0, algebraMap ℚ R₀ v, by
        subst hv; conv_lhs => rw [show v = v • (1 : ℚ) by simp, map_smul]
        simp [x, Algebra.smul_def]⟩)
      (fun r ↦ ⟨algebraMap ℚ R₀ r, 0, by simp⟩)
      (fun _ _ _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦ ⟨a₁ + a₂, b₁ + b₂, by rw [h₁, h₂]; push_cast; ring⟩)
      (fun _ _ _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦
        ⟨a₁ * a₂ + b₁ * b₂ * ⟨x ^ 2, hx_sq⟩, a₁ * b₂ + b₁ * a₂, by rw [h₁, h₂]; push_cast; ring⟩)
      hp_mem
  refine le_antisymm isPrimaryInvariantSystem_permThreeSignLine.adjoin_le_invariants fun p hp ↦ ?_
  obtain ⟨a, b, hp_eq⟩ := hspan2 p
  let τ := SymmetricAlgebra.map ℚ (permThreeSignLineRat (Equiv.swap 0 1))
  have hτ_p : τ p = p := (permThreeSignLineRat.symmetricAlgebra_apply _ p).symm.trans <|
    (permThreeSignLineRat.mem_symmetricAlgebraInvariants p).mp hp (Equiv.swap 0 1)
  have hτ_R₀ : ∀ r : R₀, τ r.1 = r.1 := fun r ↦
    (permThreeSignLineRat.symmetricAlgebra_apply _ r.1).symm.trans <|
      (permThreeSignLineRat.mem_symmetricAlgebraInvariants r.1).mp
        (isPrimaryInvariantSystem_permThreeSignLine.adjoin_le_invariants r.2) (Equiv.swap 0 1)
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have hτ_x : τ x = -x := by simp [τ, x, permThreeSignLineRat_apply, hsign]
  have hτ_eq : p = a.1 - b.1 * x := by
    have h := congrArg τ hp_eq
    rw [hτ_p, map_add, map_mul, hτ_R₀ a, hτ_R₀ b, hτ_x] at h; linear_combination h
  have hp_a : p = a.1 := by
    have h2 : (2 : ℚ) • p = (2 : ℚ) • a.1 := by
      rw [two_smul, two_smul]; linear_combination hp_eq + hτ_eq
    simpa [smul_smul] using congrArg ((2⁻¹ : ℚ) • ·) h2
  exact hp_a ▸ a.2

private noncomputable def permThreeSignLineSecondaryVec :
    Fin 1 → isPrimaryInvariantSystem_permThreeSignLine.invariantsSubmodule :=
  fun _ ↦ ⟨1, (isPrimaryInvariantSystem_permThreeSignLine.mem_invariantsSubmodule 1).mpr
    permThreeSignLineRat.symmetricAlgebraInvariants.one_mem⟩

/-- Explicit homogeneous secondary basis `(1)` of degree `0` for `permThreeSignLineRat` over
`ℚ[x²]`, witnessing `Sym_ℚ(ℚ)^{S₃} = ℚ[x²]` of rank `1 = 2 / #(range permThreeSignLineRat)`. -/
noncomputable def permThreeSignLineSecondaryBasis :
    Module.Basis (Fin 1) (Algebra.adjoin ℚ (Set.range permThreeSignLinePrimary))
      isPrimaryInvariantSystem_permThreeSignLine.invariantsSubmodule :=
  Module.Basis.mk (v := permThreeSignLineSecondaryVec)
    (Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      fin_cases i
      have hval : (c 0).1 * 1 = 0 := by
        have hsub :=
          congrArg isPrimaryInvariantSystem_permThreeSignLine.invariantsSubmodule.subtype hc
        rw [map_zero, Fin.sum_univ_one] at hsub
        exact (isPrimaryInvariantSystem_permThreeSignLine.coe_smul_invariantsSubmodule (c 0)
          (permThreeSignLineSecondaryVec 0)).symm.trans hsub
      exact Subtype.ext (by simpa using hval))
    (eq_top_iff.mpr fun ⟨p, hp⟩ _ ↦ by
      have hp_inv : p ∈ permThreeSignLineRat.symmetricAlgebraInvariants :=
        (isPrimaryInvariantSystem_permThreeSignLine.mem_invariantsSubmodule p).mp hp
      have hp' : p ∈ Algebra.adjoin ℚ (Set.range permThreeSignLinePrimary) :=
        adjoin_permThreeSignLinePrimary_eq.symm ▸ hp_inv
      have heq : (⟨p, hp⟩ : isPrimaryInvariantSystem_permThreeSignLine.invariantsSubmodule) =
          (⟨p, hp'⟩ : Algebra.adjoin ℚ (Set.range permThreeSignLinePrimary)) •
            permThreeSignLineSecondaryVec 0 :=
        Subtype.ext <| by
          rw [isPrimaryInvariantSystem_permThreeSignLine.coe_smul_invariantsSubmodule]
          exact (mul_one p).symm
      exact heq ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)).ge

/-- Every entry of `permThreeSignLineSecondaryBasis` coerces to `1`. -/
@[simp, grind =] theorem coe_permThreeSignLineSecondaryBasis (j : Fin 1) :
    (permThreeSignLineSecondaryBasis j : SymmetricAlgebra ℚ ℚ) = 1 := by
  rw [permThreeSignLineSecondaryBasis, Module.Basis.mk_apply, permThreeSignLineSecondaryVec]

/-- Homogeneous degree `0` of `permThreeSignLineSecondaryBasis`. -/
theorem permThreeSignLineSecondaryBasis_mem_homogeneous (j : Fin 1) :
    (permThreeSignLineSecondaryBasis j : SymmetricAlgebra ℚ ℚ) ∈ homogeneousSubmodule ℚ ℚ 0 := by
  rw [coe_permThreeSignLineSecondaryBasis]
  exact SetLike.GradedOne.one_mem (A := homogeneousSubmodule ℚ ℚ)

/-- Every finite secondary basis of `permThreeSignLineRat` over `ℚ[x²]` has rank
`1 = 2 / #(range permThreeSignLineRat)`. -/
theorem rank_permThreeSignLine_eq_one {κ : Type*} [Fintype κ]
    (S : Module.Basis κ (Algebra.adjoin ℚ (Set.range permThreeSignLinePrimary))
      isPrimaryInvariantSystem_permThreeSignLine.invariantsSubmodule) :
    Fintype.card κ = 1 := by
  have h := IsPrimaryInvariantSystem.rank_mul_card_range_eq_prod
    isPrimaryInvariantSystem_permThreeSignLine S
  rw [natCard_range_permThreeSignLineRat] at h; have : (∏ _ : Fin 1, (2 : ℕ)) = 2 := by norm_num
  omega

/-- Sharpness of the effective-group-order divisor: for non-faithful `permThreeSignLineRat`, the
ambient group order `#S₃ = 6` does not divide `∏ i, d i = 2`, and `(∏ i, d i) / #S₃ ≠ 1` both in
`ℕ` and in `ℚ`. -/
theorem not_card_dvd_prod_permThreeSignLine :
    ¬(Fintype.card (Equiv.Perm (Fin 3)) ∣ ∏ _ : Fin 1, (2 : ℕ)) ∧
      (∏ _ : Fin 1, (2 : ℕ)) / Fintype.card (Equiv.Perm (Fin 3)) ≠ 1 ∧
      ((∏ _ : Fin 1, (2 : ℚ)) / (Fintype.card (Equiv.Perm (Fin 3)) : ℚ)) ≠ 1 := by
  have hS3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rw [hS3]; refine ⟨by norm_num, by norm_num, by push_cast; norm_num⟩

end ConcreteWitnesses

end Representation

end
