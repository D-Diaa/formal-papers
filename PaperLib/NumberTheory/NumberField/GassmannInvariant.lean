/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NumberField.ArithmeticEquivalence
public import PaperLib.NumberTheory.NumberField.RootDiscriminant

import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.GroupTheory.AlmostConjugate.GassmannPair
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LineHyperplane
import TauCeti.NumberTheory.NumberField.Discriminant.FixedField

/-!
# Discriminant and Archimedean Invariants of Gassmann Pairs

This module establishes the discriminant, archimedean signature, unit-rank, and zeta-residue
invariants preserved by almost conjugacy and arithmetic equivalence of algebraic number fields,
together with general and concrete realizations of non-isomorphic arithmetically equivalent
extensions via Gassmann subgroup pairs:

- **Relative and absolute discriminant invariants over arbitrary base fields $K$**: equal relative
  discriminant ideals $\mathfrak{d}_{E_1/K} = \mathfrak{d}_{E_2/K}$ via lower ramification groups
  and double-coset summation, equal relative root discriminant factors, equal root discriminants
  $\mathrm{rd}(E_1) = \mathrm{rd}(E_2)$, and equal absolute discriminant magnitudes
  $|\Delta_{E_1}| = |\Delta_{E_2}|$.
- **Archimedean, signed-discriminant, and residue invariants over $\mathbb{Q}$**: equal real-place
  counts $r_1(E_1) = r_1(E_2)$ (via complex conjugation fixed cosets), equal complex-place counts
  $r_2(E_1) = r_2(E_2)$, equal Dirichlet unit ranks, equal signed discriminants
  $\Delta_{E_1} = \Delta_{E_2}$, equal Dedekind zeta residues at $s = 1$, and
  $h_{E_1} R_{E_1} / w_{E_1} = h_{E_2} R_{E_2} / w_{E_2}$.
- **Gassmann-pair realizations and concrete witnesses**: Galois conjugacy characterization of
  $K$-isomorphism between intermediate fields, construction of non-isomorphic locally splitting
  equivalent and arithmetically equivalent intermediate fields from any Gassmann pair in
  $\mathrm{Gal}(M / K)$ (instantiated to $S_{16}$ and $\mathrm{GL}_n(\mathbb{F}_q)$ for $n \ge 3$),
  and concrete positive and negative witnesses on $X^3 - 2$ and $\mathbb{Q}(i)$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `PaperLib.NumberTheory.NumberField.relDiscr_eq_of_almostConjugate`,
  `PaperLib.NumberTheory.NumberField.relRootDiscr_eq_of_almostConjugate`,
  `PaperLib.NumberTheory.NumberField.rootDiscr_eq_of_almostConjugate`,
  `PaperLib.NumberTheory.NumberField.natAbs_discr_eq_of_almostConjugate`:
  discriminant invariants preserved over arbitrary base number fields $K$.
- `PaperLib.NumberTheory.NumberField.dedekindZeta_residue_eq_of_isArithmeticallyEquivalent`,
  `PaperLib.NumberTheory.NumberField.nrRealPlaces_eq_of_almostConjugate`,
  `PaperLib.NumberTheory.NumberField.nrComplexPlaces_eq_of_almostConjugate`,
  `PaperLib.NumberTheory.NumberField.units_rank_eq_of_almostConjugate`,
  `PaperLib.NumberTheory.NumberField.discr_eq_of_almostConjugate`,
  `PaperLib.NumberTheory.NumberField.dedekindZeta_residue_eq_of_almostConjugate`, and
`PaperLib.NumberTheory.NumberField.classNumber_mul_regulator_div_torsionOrder_eq_of_almostConjugate`
  (archimedean, signed-discriminant, unit-rank, and class-number-regulator invariants over
  $\mathbb{Q}$).
- `PaperLib.NumberTheory.NumberField.nonempty_algEquiv_iff_exists_conj_smul_fixingSubgroup_eq`,
`PaperLib.NumberTheory.NumberField.exists_nonisomorphic_locallySplittingEquivalent_of_gassmann_pair`
  and
`PaperLib.NumberTheory.NumberField.exists_nonisomorphic_arithmeticallyEquivalent_of_gassmann_pair`,
  `PaperLib.NumberTheory.NumberField.exists_nonisomorphic_locallySplittingEquivalent_of_gal_perm16`,
  `PaperLib.NumberTheory.NumberField.exists_nonisomorphic_arithmeticallyEquivalent_of_gal_perm16`,
`PaperLib.NumberTheory.NumberField.exists_nonisomorphic_locallySplittingEquivalent_of_gal_equiv_gl`,
  `PaperLib.NumberTheory.NumberField.exists_nonisomorphic_arithmeticallyEquivalent_of_gal_equiv_gl`,
  `PaperLib.NumberTheory.NumberField.exists_ne_arithmeticallyEquivalent_X_pow_three_sub_two`,
  `PaperLib.NumberTheory.NumberField.not_isLocallySplittingEquivalent_rat_cyclotomicField_four`,
  `PaperLib.NumberTheory.NumberField.not_isArithmeticallyEquivalent_rat_cyclotomicField_four`:
  Gassmann-pair realizations and concrete witnesses.

## References

* F. Gassmann, *Bemerkungen zu der vorstehenden Arbeit von Hurwitz*, Math. Z. (1926).
* R. Perlis, *On the equation $\zeta_K(s) = \zeta_{K'}(s)$*, Journal of Number Theory (1977).
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Springer-Verlag, Berlin, Ch. I (§§8–9), Ch. III (§2), Ch. VII (§5),
  ISBN 3-540-65399-6, doi:10.1007/978-3-662-03983-0.
* [J.-P. Serre, *Corps locaux*][serre1968] (1968), 2nd ed., Publications de l'Université de
  Nancago No. VIII, Hermann, Paris, Ch. III–IV, MR354618.
* [G. J. Janusz, *Algebraic Number Fields*][janusz1996] (1996), 2nd ed., Graduate Studies in
  Mathematics 7, American Mathematical Society, Providence, RI, ISBN 0-8218-0429-4, Zbl 0854.11001.

## Tags

Gassmann pair, almost conjugate subgroups, arithmetic equivalence, relative discriminant,
root discriminant, Dedekind zeta residue
-/

public section

open IsDedekindDomain (HeightOneSpectrum)
open IntermediateField MulAction _root_.NumberField _root_.NumberField.InfinitePlace Polynomial
open scoped NumberField Pointwise Real Topology

namespace PaperLib.NumberTheory.NumberField

/-! ### Relative and absolute discriminant invariants over arbitrary base fields -/

section ArbitraryBaseDiscriminant

private lemma card_conj_smul_inf_eq_of_doubleCosetMk_eq {G : Type*} [Group G]
    {H D J : Subgroup G} (hDJ : ∀ d ∈ D, MulAut.conj d • J = J)
    {σ σ₀ : G} (hmk : DoubleCoset.mk H D σ = DoubleCoset.mk H D σ₀) :
    Nat.card (MulAut.conj σ • J ⊓ H : Subgroup G) =
      Nat.card (MulAut.conj σ₀ • J ⊓ H : Subgroup G) := by
  obtain ⟨h₀, hh₀, d₀, hd₀, rfl⟩ :=
    DoubleCoset.mem_doubleCoset.mp ((TauCeti.doubleCosetMk_eq_mk_iff_mem H D σ₀ σ).mp hmk)
  rw [map_mul, map_mul, mul_smul, mul_smul, hDJ d₀ hd₀]
  have hh_smul : MulAut.conj h₀⁻¹ • H = H := Subgroup.conj_smul_eq_self_of_mem (H.inv_mem hh₀)
  let S : Subgroup G := MulAut.conj h₀ • (MulAut.conj σ₀ • J) ⊓ H
  have heq_sub : (MulAut.conj h₀⁻¹ • S : Subgroup G) = MulAut.conj σ₀ • J ⊓ H := by
    dsimp only [S]
    have hinv : MulAut.conj h₀⁻¹ = (MulAut.conj h₀)⁻¹ :=
      map_inv (MulAut.conj : G →* MulAut G) h₀
    rw [Subgroup.smul_inf, hh_smul, hinv, inv_smul_smul]
  exact (Nat.card_congr (Subgroup.equivSMul (MulAut.conj h₀⁻¹) S).toEquiv).trans
    (congrArg (fun T : Subgroup G ↦ Nat.card T) heq_sub)

private lemma sum_natCard_conj_smul_inf_eq {G : Type*} [Group G] [Fintype G]
    (H J : Subgroup G) :
    ∑ σ : G, Nat.card (MulAut.conj σ • J ⊓ H : Subgroup G) =
      by
        classical
        exact ∑ u : J, Nat.card H * Nat.card (fixedBy (G ⧸ H) u.1) := by
  classical
  simp_rw [Subgroup.natCard_mul_natCard_fixedBy]
  have h1 : ∀ σ : G, Nat.card (MulAut.conj σ • J ⊓ H : Subgroup G) =
      Fintype.card {u : J // σ * u.1 * σ⁻¹ ∈ H} := fun σ ↦ by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨⟨σ⁻¹ * x.1 * σ, by
          have hx : x.1 ∈ MulAut.conj σ • J := x.2.1
          rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
            MulAut.conj_inv_apply] at hx⟩, by
          have hx2 : x.1 ∈ H := x.2.2
          convert hx2 using 1; group⟩
        invFun := fun u ↦ ⟨σ * u.1 * σ⁻¹, Subgroup.mem_inf.mpr ⟨by
          rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
            MulAut.conj_inv_apply]
          convert u.1.2 using 1; group, u.2⟩⟩
        left_inv := fun x ↦ Subtype.ext (by dsimp only; group)
        right_inv := fun u ↦ Subtype.ext (Subtype.ext (by dsimp only; group)) }
  have h2 : ∀ u : J, Nat.card {x : G // x⁻¹ * u.1 * x ∈ H} =
      Fintype.card {σ : G // σ * u.1 * σ⁻¹ ∈ H} := fun u ↦ by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr ((Equiv.inv G).subtypeEquiv fun x ↦ by simp)
  simp_rw [h1, h2, ← Fintype.card_sigma]
  exact Fintype.card_congr
    { toFun := fun ⟨σ, u, hσu⟩ ↦ ⟨u, σ, hσu⟩
      invFun := fun ⟨u, σ, hσu⟩ ↦ ⟨σ, u, hσu⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private lemma sum_doubleCoset_mul_finsum {G : Type*} [Group G] [Fintype G]
    (H D : Subgroup G) (f : ℕ → Subgroup G) (hf : ∀ i, ∀ d ∈ D, MulAut.conj d • f i = f i)
    (N : ℕ) (hN : ∀ i, N ≤ i → f i = ⊥)
    [Fintype (DoubleCoset.Quotient (H : Set G) (D : Set G))] :
    (by
      classical
      exact ∑ q : DoubleCoset.Quotient (H : Set G) (D : Set G),
        Nat.card H * H.relIndex (MulAut.conj (Quotient.out q) • D) *
          ∑ᶠ i : ℕ, (Nat.card (f i) -
            Nat.card (MulAut.conj (Quotient.out q) • f i ⊓ H : Subgroup G))) =
      Nat.card H * ∑ᶠ i : ℕ, (by
        classical
        exact ∑ u : f i, (H.index - Nat.card (fixedBy (G ⧸ H) u.1))) := by
  classical
  -- Step 1: Expand each double-coset summand over the elements of that double coset in `G`.
  have hterm (q : DoubleCoset.Quotient (H : Set G) (D : Set G)) :
      Nat.card H * H.relIndex (MulAut.conj (Quotient.out q) • D) *
        ∑ᶠ i : ℕ, (Nat.card (f i) -
          Nat.card (MulAut.conj (Quotient.out q) • f i ⊓ H : Subgroup G)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : G ↦ DoubleCoset.mk H D σ = q),
        ∑ᶠ i : ℕ, (Nat.card (f i) - Nat.card (MulAut.conj σ • f i ⊓ H : Subgroup G)) := by
    let σ₀ : G := Quotient.out q
    have hq : DoubleCoset.mk H D σ₀ = q := DoubleCoset.out_eq' q
    have hcard_dc : Nat.card H * H.relIndex (MulAut.conj σ₀ • D) =
        (Finset.univ.filter (fun σ : G ↦ DoubleCoset.mk H D σ = q)).card := by
      rw [← TauCeti.card_doubleCoset_eq_card_mul_relIndex σ₀ D H, Nat.card_eq_fintype_card,
        Fintype.card_ofFinset]
      congr 1
      ext σ
      rw [Finset.mem_filter, Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [← hq, TauCeti.doubleCosetMk_eq_mk_iff_mem]
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : G ↦ DoubleCoset.mk H D σ = q),
        ∑ᶠ i : ℕ, (Nat.card (f i) - Nat.card (MulAut.conj σ • f i ⊓ H : Subgroup G)) =
        ∑ᶠ i : ℕ, (Nat.card (f i) - Nat.card (MulAut.conj σ₀ • f i ⊓ H : Subgroup G)) := by
      intro σ hσ
      have hmk : DoubleCoset.mk H D σ = DoubleCoset.mk H D σ₀ :=
        (Finset.mem_filter.mp hσ).2.trans hq.symm
      refine finsum_congr fun i ↦ ?_
      rw [card_conj_smul_inf_eq_of_doubleCosetMk_eq (hf i) hmk]
    change Nat.card H * H.relIndex (MulAut.conj σ₀ • D) * _ = _
    rw [hcard_dc, ← smul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_congr rfl hconst).symm
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q,
    ← Finset.sum_biUnion (fun q₁ _ q₂ _ hne ↦ Finset.disjoint_left.mpr fun σ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
  have hbiU : Finset.univ.biUnion (fun q : DoubleCoset.Quotient (H : Set G) (D : Set G) ↦
      Finset.univ.filter (fun σ : G ↦ DoubleCoset.mk H D σ = q)) = Finset.univ := by
    ext σ; simp
  rw [hbiU]
  -- Step 2: Truncate both `finsum`s to `Finset.range N` and exchange the finite sums.
  have hsupp1 : ∀ σ : G, (Function.support fun i : ℕ ↦
      Nat.card (f i) - Nat.card (MulAut.conj σ • f i ⊓ H : Subgroup G)) ⊆ Finset.range N := by
    intro σ i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    apply hi
    rw [hN i (Nat.le_of_not_lt hge), Subgroup.smul_bot, bot_inf_eq]
    simp
  have hsupp2 : (Function.support fun i : ℕ ↦
      ∑ u : f i, (H.index - Nat.card (fixedBy (G ⧸ H) u.1))) ⊆ Finset.range N := by
    intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    apply hi
    have hbot := hN i (Nat.le_of_not_lt hge)
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hu1 : u.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ u.2)
    have hfix1 : fixedBy (G ⧸ H) u.1 = Set.univ := by rw [hu1]; ext x; simp
    rw [hfix1, Nat.card_univ, Subgroup.index, tsub_self]
  rw [Finset.sum_congr rfl fun σ _ ↦ finsum_eq_sum_of_support_subset _ (hsupp1 σ),
    finsum_eq_sum_of_support_subset _ hsupp2, Finset.sum_comm, Finset.mul_sum]
  -- Step 3: Compare each `i`-th term via double counting on `G` and `G ⧸ H`.
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : ∀ σ : G, Nat.card (MulAut.conj σ • f i ⊓ H : Subgroup G) ≤ Nat.card (f i) := by
    intro σ
    calc Nat.card (MulAut.conj σ • f i ⊓ H : Subgroup G)
        ≤ Nat.card (MulAut.conj σ • f i : Subgroup G) :=
          Nat.card_le_card_of_injective (Subgroup.inclusion inf_le_left)
            (Subgroup.inclusion_injective inf_le_left)
      _ = Nat.card (f i) := Nat.card_congr (Subgroup.equivSMul (MulAut.conj σ) _).toEquiv.symm
  have hle2 : ∀ u : f i, Nat.card H * Nat.card (fixedBy (G ⧸ H) u.1) ≤ Nat.card H * H.index :=
    fun u ↦ Nat.mul_le_mul_left _ (by
      rw [Subgroup.index, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le _)
  rw [Finset.sum_tsub_distrib _ fun σ _ ↦ hle σ, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card, ← Subgroup.card_mul_index H, Finset.mul_sum]
  simp_rw [Nat.mul_sub_left_distrib]
  rw [Finset.sum_tsub_distrib _ fun u _ ↦ hle2 u, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm (Nat.card (f i)), mul_assoc]
  congr 1
  exact sum_natCard_conj_smul_inf_eq H (f i)

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra K M] [IsGalois K M]

private lemma card_inertia_mul_card_mul_multiplicity_relDiscr_fixedField
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 M))
    [w.asIdeal.LiesOver v.asIdeal] (H : Subgroup (M ≃ₐ[K] M)) :
    Nat.card (w.asIdeal.inertia (M ≃ₐ[K] M)) * Nat.card H *
      multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 K) (𝓞 ↥(fixedField H))) =
      by
        classical
        exact Nat.card H * ∑ᶠ i : ℕ, ∑ u : w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i,
          (H.index - Nat.card (fixedBy ((M ≃ₐ[K] M) ⧸ H) u.1)) := by
  classical
  let D : Subgroup (M ≃ₐ[K] M) := stabilizer (M ≃ₐ[K] M) w.asIdeal
  let I : Subgroup (M ≃ₐ[K] M) := w.asIdeal.inertia (M ≃ₐ[K] M)
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set (M ≃ₐ[K] M)) (D : Set (M ≃ₐ[K] M)))
  -- Step 1: Express the relative discriminant valuation as a double-coset sum.
  have hsum := TauCeti.NumberField.multiplicity_relDiscr_fixedField_eq_sum K M v w H
    Quotient.out DoubleCoset.out_eq'
  rw [finsum_eq_sum_of_fintype (f := fun q :
    DoubleCoset.Quotient (H : Set (M ≃ₐ[K] M)) (D : Set (M ≃ₐ[K] M)) ↦ _)] at hsum
  rw [mul_comm (Nat.card I), mul_assoc, hsum, Finset.mul_sum, Finset.mul_sum]
  -- Step 2: Clear the relative inertia and different denominators inside each double coset.
  have hlhs_q (q : DoubleCoset.Quotient (H : Set (M ≃ₐ[K] M)) (D : Set (M ≃ₐ[K] M))) :
      Nat.card H * (Nat.card I *
        ((H.relIndex (MulAut.conj (Quotient.out q) • D) /
          H.relIndex (MulAut.conj (Quotient.out q) • I)) *
          ((∑ᶠ i : ℕ, (Nat.card (w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i) -
            Nat.card (MulAut.conj (Quotient.out q) •
              w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i ⊓ H : Subgroup (M ≃ₐ[K] M)))) /
              Nat.card (MulAut.conj (Quotient.out q) • I ⊓ H : Subgroup (M ≃ₐ[K] M))))) =
      Nat.card H * H.relIndex (MulAut.conj (Quotient.out q) • D) *
        ∑ᶠ i : ℕ, (Nat.card (w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i) -
          Nat.card (MulAut.conj (Quotient.out q) •
            w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i ⊓ H : Subgroup (M ≃ₐ[K] M))) := by
    let σ₀ : M ≃ₐ[K] M := Quotient.out q
    let wσ : HeightOneSpectrum (𝓞 M) :=
      ⟨σ₀ • w.asIdeal, inferInstance, fun hb ↦
        w.ne_bot ((smul_left_cancel_iff σ₀).mp (hb.trans (Ideal.smul_bot σ₀).symm))⟩
    let E := fixedField H
    let _ : IsScalarTower K ↥E M := E.isScalarTower_mid'
    let _ : IsGalois ↥E M := IsGalois.of_fixed_field M H
    have hc (J : Subgroup (M ≃ₐ[K] M)) :
        Nat.card (MulAut.conj σ₀ • J : Subgroup (M ≃ₐ[K] M)) = Nat.card J := by
      simpa only [MulEquiv.coe_mapSubgroup, MulEquiv.toMonoidHom_eq_coe,
        TauCeti.map_conj_eq_conj_smul] using Subgroup.card_mapSubgroup J (MulAut.conj σ₀)
    have hrelD : H.relIndex (MulAut.conj σ₀ • D) =
        (wσ.asIdeal.under (𝓞 ↥E)).ramificationIdx (𝓞 K) *
          (wσ.asIdeal.under (𝓞 ↥E)).inertiaDeg (𝓞 K) := by
      have h1 := Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex
        (K := K) (Q := wσ.asIdeal) H
      simpa only [wσ, D, stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe,
        TauCeti.map_conj_eq_conj_smul] using h1.symm
    have hrelI : H.relIndex (MulAut.conj σ₀ • I) =
        (wσ.asIdeal.under (𝓞 ↥E)).ramificationIdx (𝓞 K) := by
      have h1 := Ideal.ramificationIdx_under_fixedField_eq_relIndex (K := K) (Q := wσ.asIdeal) H
      simpa only [wσ, I, Ideal.inertia_smul, MulEquiv.toMonoidHom_eq_coe,
        TauCeti.map_conj_eq_conj_smul] using h1.symm
    have hcardI : Nat.card (MulAut.conj σ₀ • I ⊓ H : Subgroup (M ≃ₐ[K] M)) =
        wσ.asIdeal.ramificationIdx (𝓞 ↥E) := by
      have h1 : Nat.card (wσ.asIdeal.inertia (M ≃ₐ[K] M) ⊓ H : Subgroup (M ≃ₐ[K] M)) =
          wσ.asIdeal.ramificationIdx (𝓞 ↥E) := by
        rw [← Ideal.card_inertia_fixedField_eq_card_inf,
          Ideal.card_inertia_eq_ramificationIdx (𝓞 ↥E) (M ≃ₐ[↥E] M)]
      simpa only [wσ, I, Ideal.inertia_smul, MulEquiv.toMonoidHom_eq_coe,
        TauCeti.map_conj_eq_conj_smul] using h1
    have hdiff : ∑ᶠ i : ℕ, (Nat.card (w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i) -
        Nat.card (MulAut.conj σ₀ • w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i ⊓ H :
          Subgroup (M ≃ₐ[K] M))) =
        wσ.asIdeal.ramificationIdx (𝓞 ↥E) *
          multiplicity (wσ.under (𝓞 ↥E)).asIdeal (differentIdeal (𝓞 K) (𝓞 ↥E)) := by
      have h1 := wσ.ramificationIdx_mul_multiplicity_differentIdeal_fixedField H
      simpa only [wσ, Ideal.ramificationGroup_smul, MulEquiv.toMonoidHom_eq_coe,
        TauCeti.map_conj_eq_conj_smul, hc] using h1.symm
    have hI_prod : Nat.card I =
        H.relIndex (MulAut.conj σ₀ • I) *
          Nat.card (MulAut.conj σ₀ • I ⊓ H : Subgroup (M ≃ₐ[K] M)) := by
      rw [← hc I, inf_comm, ← Subgroup.relIndex_mul_card]
    change Nat.card H * (Nat.card I *
      ((H.relIndex (MulAut.conj σ₀ • D) / H.relIndex (MulAut.conj σ₀ • I)) *
        ((∑ᶠ i : ℕ, (Nat.card (w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i) -
          Nat.card (MulAut.conj σ₀ • w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i ⊓ H :
            Subgroup (M ≃ₐ[K] M)))) /
            Nat.card (MulAut.conj σ₀ • I ⊓ H : Subgroup (M ≃ₐ[K] M))))) = _
    rw [hI_prod, hrelD, hrelI, hcardI, hdiff,
      Nat.mul_div_cancel_left _ (Ideal.ramificationIdx_pos (𝓞 K) _),
      Nat.mul_div_cancel_left _ (Ideal.ramificationIdx_pos (𝓞 ↥E) _)]
    ring
  rw [Finset.sum_congr rfl fun q _ ↦ hlhs_q q]
  -- Step 3: Pass from the double-coset sum to coset fixed-point counts.
  let _ : FaithfulSMul (M ≃ₐ[K] M) (𝓞 M) := IsGaloisGroup.faithful (𝓞 K)
  obtain ⟨N, hN⟩ := Ideal.exists_forall_ramificationGroup_eq_bot
    (G := M ≃ₐ[K] M) w.isPrime.ne_top
  refine sum_doubleCoset_mul_finsum H D (w.asIdeal.ramificationGroup (M ≃ₐ[K] M))
    (fun i d hd ↦ ?_) N hN
  rw [← TauCeti.map_conj_eq_conj_smul, ← Ideal.ramificationGroup_smul,
    mem_stabilizer_iff.mp hd]

/-- **Invariance of the relative discriminant ideal**: if `E₁, E₂` have almost-conjugate fixing
subgroups in `Gal(M / K)`, then `relDiscr (𝓞 K) (𝓞 E₁) = relDiscr (𝓞 K) (𝓞 E₂)`. -/
theorem relDiscr_eq_of_almostConjugate {E₁ E₂ : IntermediateField K M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    TauCeti.relDiscr (𝓞 K) (𝓞 E₁) = TauCeti.relDiscr (𝓞 K) (𝓞 E₂) := by
  classical
  rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity
      (TauCeti.relDiscr_ne_bot (A := 𝓞 K) (B := 𝓞 E₁)),
    ← Ideal.finprod_heightOneSpectrum_pow_multiplicity
      (TauCeti.relDiscr_ne_bot (A := 𝓞 K) (B := 𝓞 E₂))]
  refine finprod_congr fun v ↦ congrArg (v.asIdeal ^ ·) ?_
  obtain ⟨⟨Q, hQprime, hQover⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 M)))
  let w : HeightOneSpectrum (𝓞 M) :=
    ⟨Q, hQprime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have : w.asIdeal.LiesOver v.asIdeal := hQover
  have hcardH : Nat.card E₁.fixingSubgroup = Nat.card E₂.fixingSubgroup := h.natCard_eq
  have hidxH : E₁.fixingSubgroup.index = E₂.fixingSubgroup.index := h.index_eq
  have hfix : ∀ g : M ≃ₐ[K] M,
      Nat.card (fixedBy ((M ≃ₐ[K] M) ⧸ E₁.fixingSubgroup) g) =
        Nat.card (fixedBy ((M ≃ₐ[K] M) ⧸ E₂.fixingSubgroup) g) :=
    Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq.mp h
  have hm1 : multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 K) (𝓞 E₁)) =
      multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 K) (𝓞 ↥(fixedField E₁.fixingSubgroup))) :=
    congrArg (fun F : IntermediateField K M ↦
      multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 K) (𝓞 F)))
        (IsGalois.fixedField_fixingSubgroup E₁).symm
  have hm2 : multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 K) (𝓞 E₂)) =
      multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 K) (𝓞 ↥(fixedField E₂.fixingSubgroup))) :=
    congrArg (fun F : IntermediateField K M ↦
      multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 K) (𝓞 F)))
        (IsGalois.fixedField_fixingSubgroup E₂).symm
  rw [hm1, hm2]
  have hk1 := card_inertia_mul_card_mul_multiplicity_relDiscr_fixedField v w E₁.fixingSubgroup
  have hk2 := card_inertia_mul_card_mul_multiplicity_relDiscr_fixedField v w E₂.fixingSubgroup
  rw [hcardH] at hk1
  have hrhs : Nat.card E₂.fixingSubgroup *
      ∑ᶠ i : ℕ, ∑ u : w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i,
        (E₁.fixingSubgroup.index - Nat.card (fixedBy ((M ≃ₐ[K] M) ⧸ E₁.fixingSubgroup) u.1)) =
      Nat.card E₂.fixingSubgroup *
      ∑ᶠ i : ℕ, ∑ u : w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i,
        (E₂.fixingSubgroup.index - Nat.card (fixedBy ((M ≃ₐ[K] M) ⧸ E₂.fixingSubgroup) u.1)) := by
    rw [hidxH]
    congr 1
    refine finsum_congr fun i ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hfix u.1]
  have hpos : 0 < Nat.card (w.asIdeal.inertia (M ≃ₐ[K] M)) * Nat.card E₂.fixingSubgroup :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos (hk1.trans (hrhs.trans hk2.symm))

/-- Intermediate fields with almost-conjugate fixing subgroups in `Gal(M / K)` have equal relative
root discriminant factors `relRootDiscr K E₁ = relRootDiscr K E₂`. -/
theorem relRootDiscr_eq_of_almostConjugate {E₁ E₂ : IntermediateField K M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    relRootDiscr K E₁ = relRootDiscr K E₂ := by
  rw [relRootDiscr_def, relRootDiscr_def, relDiscr_eq_of_almostConjugate h,
    finrank_rat_eq_of_almostConjugate h]

/-- Intermediate fields with almost-conjugate fixing subgroups in `Gal(M / K)` have equal root
discriminants `rootDiscr E₁ = rootDiscr E₂`. -/
theorem rootDiscr_eq_of_almostConjugate {E₁ E₂ : IntermediateField K M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    rootDiscr E₁ = rootDiscr E₂ := by
  rw [rootDiscr_eq_mul_relRootDiscr K E₁, rootDiscr_eq_mul_relRootDiscr K E₂,
    relRootDiscr_eq_of_almostConjugate h]

/-- Intermediate fields with almost-conjugate fixing subgroups in `Gal(M / K)` have equal absolute
discriminant magnitudes `|Δ_{E₁}| = |Δ_{E₂}|`. -/
theorem natAbs_discr_eq_of_almostConjugate {E₁ E₂ : IntermediateField K M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    (discr E₁).natAbs = (discr E₂).natAbs := by
  rw [natAbs_discr_eq_pow_mul_absNorm_relDiscr K E₁,
    natAbs_discr_eq_pow_mul_absNorm_relDiscr K E₂,
    finrank_eq_of_almostConjugate h, relDiscr_eq_of_almostConjugate h]

end ArbitraryBaseDiscriminant

/-! ### Archimedean, signed-discriminant, and zeta-residue invariants over `ℚ` -/

section OverRat

/-- Arithmetically equivalent number fields have identical Dedekind zeta residues at `s = 1`. -/
theorem dedekindZeta_residue_eq_of_isArithmeticallyEquivalent
    {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (h : IsArithmeticallyEquivalent E₁ E₂) :
    dedekindZeta_residue E₁ = dedekindZeta_residue E₂ := by
  have ht1 := tendsto_sub_one_mul_dedekindZeta_nhdsGT E₁
  have ht2 : Filter.Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * dedekindZeta E₁ s)
      (𝓝[>] 1) (𝓝 (dedekindZeta_residue E₂ : ℂ)) := by
    refine (tendsto_sub_one_mul_dedekindZeta_nhdsGT E₂).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [isArithmeticallyEquivalent_iff.mp h s (by simpa using hs)]
  exact Complex.ofReal_injective (tendsto_nhds_unique ht1 ht2)

variable {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]

private lemma nrRealPlaces_eq_natCard_fixedBy_complexConjugationAt
    (w : InfinitePlace M) (hw : w.IsRamified ℚ) (E : IntermediateField ℚ M) :
    nrRealPlaces E =
      Nat.card (fixedBy ((M ≃ₐ[ℚ] M) ⧸ E.fixingSubgroup)
        (TauCeti.NumberField.complexConjugationAt ℚ w hw)) := by
  classical
  let c := TauCeti.NumberField.complexConjugationAt ℚ w hw
  have hc_conj : ComplexEmbedding.IsConj w.embedding c :=
    TauCeti.NumberField.isConj_complexConjugationAt ℚ w hw
  rw [← card_real_embeddings E, Nat.card_eq_fintype_card]
  let toEmb : (M ≃ₐ[ℚ] M) ⧸ E.fixingSubgroup → (E →+* ℂ) :=
    Quotient.lift (fun σ ↦ (w.embedding.comp σ.toRingEquiv.toRingHom).comp (algebraMap E M))
      fun σ₁ σ₂ hσ ↦ by
        ext x
        obtain ⟨h₀, rfl⟩ : ∃ h₀ : E.fixingSubgroup, σ₂ = σ₁ * h₀ :=
          ⟨⟨σ₁⁻¹ * σ₂, QuotientGroup.leftRel_apply.mp hσ⟩, by simp⟩
        change w.embedding (σ₁ x.1) = w.embedding ((σ₁ * h₀.1) x.1)
        rw [AlgEquiv.mul_apply,
          (IntermediateField.mem_fixingSubgroup_iff E h₀.1).mp h₀.2 x.1 x.2]
  have hbij : Function.Bijective toEmb := by
    refine (Fintype.bijective_iff_injective_and_card toEmb).mpr ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using QuotientGroup.induction_on with | H σ₁ => ?_
      induction q₂ using QuotientGroup.induction_on with | H σ₂ => ?_
      have hcomp : (w.embedding.comp σ₁.toRingEquiv.toRingHom).comp (algebraMap E M) =
          (w.embedding.comp σ₂.toRingEquiv.toRingHom).comp (algebraMap E M) := hq
      obtain ⟨τ, hτ⟩ := _root_.NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
        (k := E) (w.embedding.comp σ₁.toRingEquiv.toRingHom)
        (w.embedding.comp σ₂.toRingEquiv.toRingHom) hcomp
      have hσ_eq : ∀ y : M, σ₁ (τ.symm y) = σ₂ y := fun y ↦
        w.embedding.injective (RingHom.congr_fun hτ y)
      rw [QuotientGroup.eq, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h1 : (σ₁⁻¹ * σ₂) x = τ.symm x := by
        apply σ₁.injective
        simp [hσ_eq x]
      rw [h1]
      exact τ.symm.commutes ⟨x, hx⟩
    · rw [Embeddings.card E ℂ, Fintype.card_eq_nat_card, ← Subgroup.index,
        ← IntermediateField.finrank_eq_fixingSubgroup_index]
  let e := Equiv.ofBijective toEmb hbij
  have hreal : ∀ q : (M ≃ₐ[ℚ] M) ⧸ E.fixingSubgroup,
      q ∈ fixedBy ((M ≃ₐ[ℚ] M) ⧸ E.fixingSubgroup) c ↔ ComplexEmbedding.IsReal (e q) := by
    intro q
    induction q using QuotientGroup.induction_on with | H σ => ?_
    rw [mem_fixedBy, TauCeti.smul_quotientGroup_mk_eq_self_iff,
      IntermediateField.mem_fixingSubgroup_iff, ComplexEmbedding.isReal_iff, RingHom.ext_iff]
    constructor
    · intro hfix x
      have hcx : c (σ x.1) = σ x.1 := by
        have := congrArg σ (hfix x.1 x.2)
        simpa [mul_assoc] using this
      change star (w.embedding (σ x.1)) = w.embedding (σ x.1)
      rw [← hc_conj.eq (σ x.1), hcx]
    · intro hconj x hx
      have h1 : star (w.embedding (σ x)) = w.embedding (σ x) := hconj ⟨x, hx⟩
      rw [← hc_conj.eq (σ x)] at h1
      have h2 : c (σ x) = σ x := w.embedding.injective h1
      apply σ.injective
      simpa [mul_assoc] using h2
  exact (Fintype.card_congr (e.subtypeEquiv hreal)).symm

/-- Over `ℚ`, intermediate fields with almost-conjugate fixing subgroups in `Gal(M / ℚ)` have
equal numbers of real infinite places `r₁(E₁) = r₁(E₂)`. -/
theorem nrRealPlaces_eq_of_almostConjugate {E₁ E₂ : IntermediateField ℚ M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    nrRealPlaces E₁ = nrRealPlaces E₂ := by
  by_cases htr : IsTotallyReal M
  · have htr1 : IsTotallyReal E₁ := IsTotallyReal.of_algebra E₁ M
    have htr2 : IsTotallyReal E₂ := IsTotallyReal.of_algebra E₂ M
    rw [← IsTotallyReal.finrank E₁, ← IsTotallyReal.finrank E₂,
      finrank_rat_eq_of_almostConjugate h]
  · rw [isTotallyReal_iff, not_forall] at htr
    obtain ⟨w, hw⟩ := htr
    rw [not_isReal_iff_isComplex] at hw
    have hw_ram : w.IsRamified ℚ :=
      isRamified_iff.mpr ⟨hw, IsTotallyReal.isReal (w.comap (algebraMap ℚ M))⟩
    rw [nrRealPlaces_eq_natCard_fixedBy_complexConjugationAt w hw_ram E₁,
      nrRealPlaces_eq_natCard_fixedBy_complexConjugationAt w hw_ram E₂]
    exact Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq.mp h
      (TauCeti.NumberField.complexConjugationAt ℚ w hw_ram)

/-- Over `ℚ`, intermediate fields with almost-conjugate fixing subgroups in `Gal(M / ℚ)` have
equal numbers of complex infinite places `r₂(E₁) = r₂(E₂)`. -/
theorem nrComplexPlaces_eq_of_almostConjugate {E₁ E₂ : IntermediateField ℚ M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    nrComplexPlaces E₁ = nrComplexPlaces E₂ := by
  have h1 := card_add_two_mul_card_eq_rank E₁
  have h2 := card_add_two_mul_card_eq_rank E₂
  have hr1 := nrRealPlaces_eq_of_almostConjugate h
  have hdeg := finrank_rat_eq_of_almostConjugate h
  omega

/-- Over `ℚ`, intermediate fields with almost-conjugate fixing subgroups in `Gal(M / ℚ)` have
equal Dirichlet unit ranks `Units.rank E₁ = Units.rank E₂`. -/
theorem units_rank_eq_of_almostConjugate {E₁ E₂ : IntermediateField ℚ M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    Units.rank E₁ = Units.rank E₂ := by
  have hcard1 := card_eq_nrRealPlaces_add_nrComplexPlaces E₁
  have hcard2 := card_eq_nrRealPlaces_add_nrComplexPlaces E₂
  have hr1 := nrRealPlaces_eq_of_almostConjugate h
  have hr2 := nrComplexPlaces_eq_of_almostConjugate h
  change Fintype.card (InfinitePlace E₁) - 1 = Fintype.card (InfinitePlace E₂) - 1
  rw [hcard1, hcard2, hr1, hr2]

/-- Over `ℚ`, intermediate fields with almost-conjugate fixing subgroups in `Gal(M / ℚ)` have
equal signed discriminants `discr E₁ = discr E₂`. -/
theorem discr_eq_of_almostConjugate {E₁ E₂ : IntermediateField ℚ M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    discr E₁ = discr E₂ := by
  rw [← Int.sign_mul_natAbs (discr E₁), ← Int.sign_mul_natAbs (discr E₂),
    sign_discr E₁, sign_discr E₂, nrComplexPlaces_eq_of_almostConjugate h,
    natAbs_discr_eq_of_almostConjugate h]

/-- Over `ℚ`, intermediate fields with almost-conjugate fixing subgroups in `Gal(M / ℚ)` have
equal Dedekind zeta residues at `s = 1`. -/
theorem dedekindZeta_residue_eq_of_almostConjugate {E₁ E₂ : IntermediateField ℚ M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    dedekindZeta_residue E₁ = dedekindZeta_residue E₂ :=
  dedekindZeta_residue_eq_of_isArithmeticallyEquivalent
    ((almostConjugate_iff_isArithmeticallyEquivalent E₁ E₂).mp h)

/-- Over `ℚ`, intermediate fields with almost-conjugate fixing subgroups in `Gal(M / ℚ)` satisfy
`h_{E₁} R_{E₁} / w_{E₁} = h_{E₂} R_{E₂} / w_{E₂}`. -/
theorem classNumber_mul_regulator_div_torsionOrder_eq_of_almostConjugate
    {E₁ E₂ : IntermediateField ℚ M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    (classNumber E₁ : ℝ) * Units.regulator E₁ / (Units.torsionOrder E₁ : ℝ) =
      (classNumber E₂ : ℝ) * Units.regulator E₂ / (Units.torsionOrder E₂ : ℝ) := by
  have hres := dedekindZeta_residue_eq_of_almostConjugate h
  rw [dedekindZeta_residue_def, dedekindZeta_residue_def,
    nrRealPlaces_eq_of_almostConjugate h, nrComplexPlaces_eq_of_almostConjugate h,
    discr_eq_of_almostConjugate h] at hres
  have hcpos : (0 : ℝ) < 2 ^ nrRealPlaces E₂ * (2 * π) ^ nrComplexPlaces E₂ := by positivity
  have hdpos : (0 : ℝ) < Real.sqrt |(discr E₂ : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero E₂)))
  have h1 : ∀ (c x n t d : ℝ), (c * x * n) / (t * d) = (c / d) * (n * x / t) := fun c x n t d ↦ by
    rw [div_mul_div_comm]
    congr 1 <;> ring
  rw [h1, h1] at hres
  exact mul_left_cancel₀ (div_ne_zero hcpos.ne' hdpos.ne') hres

end OverRat

/-! ### Non-isomorphic arithmetically equivalent extensions and concrete witnesses -/

section GassmannPairsAndWitnesses

/-- Two intermediate fields `E₁, E₂` of a finite Galois extension `M / K` are `K`-isomorphic if
and only if their fixing subgroups `Gal(M / E₁)` and `Gal(M / E₂)` are conjugate in `Gal(M / K)`. -/
theorem nonempty_algEquiv_iff_exists_conj_smul_fixingSubgroup_eq
    {K M : Type*} [Field K] [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (E₁ E₂ : IntermediateField K M) :
    Nonempty (E₁ ≃ₐ[K] E₂) ↔
      ∃ σ : M ≃ₐ[K] M, MulAut.conj σ • E₁.fixingSubgroup = E₂.fixingSubgroup := by
  constructor
  · rintro ⟨ι⟩
    let σ : M ≃ₐ[K] M := ι.liftNormal M
    have hmap : E₁.map (σ : M →ₐ[K] M) = E₂ := by
      ext x
      rw [IntermediateField.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hcomm : σ (algebraMap E₁ M ⟨y, hy⟩) = algebraMap E₂ M (ι ⟨y, hy⟩) :=
          ι.liftNormal_commutes M ⟨y, hy⟩
        exact hcomm ▸ (ι ⟨y, hy⟩).2
      · intro hx
        let y : E₁ := ι.symm ⟨x, hx⟩
        refine ⟨y.1, y.2, ?_⟩
        have hcomm : σ (algebraMap E₁ M y) = algebraMap E₂ M (ι y) :=
          ι.liftNormal_commutes M y
        simpa [y] using hcomm
    exact ⟨σ, by rw [← IsGalois.map_fixingSubgroup E₁ σ, hmap]⟩
  · rintro ⟨σ, hσ⟩
    have hmap : E₁.map (σ : M →ₐ[K] M) = E₂ := by
      rw [← IsGalois.fixedField_fixingSubgroup (E₁.map (σ : M →ₐ[K] M)),
        ← IsGalois.fixedField_fixingSubgroup E₂, IsGalois.map_fixingSubgroup, hσ]
    exact ⟨(IntermediateField.intermediateFieldMap σ E₁).trans (IntermediateField.equivOfEq hmap)⟩

/-- **General Gassmann-pair realization over `K`**: whenever `Gal(M / K) ≃* Γ` and `Γ` contains
a Gassmann pair `H₁, H₂` of non-conjugate almost-conjugate subgroups, `M / K` contains
non-`K`-isomorphic intermediate fields `E₁, E₂` that are locally splitting equivalent over `K`
with equal degrees, normal closures, relative discriminants, and root discriminants. -/
theorem exists_nonisomorphic_locallySplittingEquivalent_of_gassmann_pair
    {K M Γ : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] [Group Γ]
    (e : (M ≃ₐ[K] M) ≃* Γ) {H₁ H₂ : Subgroup Γ}
    (hac : H₁.AlmostConjugate H₂) (hnconj : ¬ ∃ τ : Γ, MulAut.conj τ • H₁ = H₂) :
    ∃ E₁ E₂ : IntermediateField K M,
      E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup ∧
      IsLocallySplittingEquivalent K E₁ E₂ ∧
      Module.finrank K E₁ = Module.finrank K E₂ ∧
      normalClosure K E₁ M = normalClosure K E₂ M ∧
      TauCeti.relDiscr (𝓞 K) (𝓞 E₁) = TauCeti.relDiscr (𝓞 K) (𝓞 E₂) ∧
      rootDiscr E₁ = rootDiscr E₂ ∧
      ¬ Nonempty (E₁ ≃ₐ[K] E₂) := by
  let G₁ := H₁.comap (e : (M ≃ₐ[K] M) →* Γ)
  let G₂ := H₂.comap (e : (M ≃ₐ[K] M) →* Γ)
  let E₁ : IntermediateField K M := fixedField G₁
  let E₂ : IntermediateField K M := fixedField G₂
  have hacE : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_fixedField, IntermediateField.fixingSubgroup_fixedField]
    exact hac.comap e
  have hniso : ¬ Nonempty (E₁ ≃ₐ[K] E₂) := by
    rw [nonempty_algEquiv_iff_exists_conj_smul_fixingSubgroup_eq,
      IntermediateField.fixingSubgroup_fixedField, IntermediateField.fixingSubgroup_fixedField]
    rintro ⟨σ, hσ⟩
    rw [← TauCeti.map_conj_eq_conj_smul] at hσ
    obtain ⟨τ, hτ⟩ := (Subgroup.exists_map_conj_comap_eq_iff e H₁ H₂).mp ⟨σ, hσ⟩
    rw [TauCeti.map_conj_eq_conj_smul] at hτ
    exact hnconj ⟨τ, hτ⟩
  exact ⟨E₁, E₂, hacE, isLocallySplittingEquivalent_of_almostConjugate hacE,
    finrank_eq_of_almostConjugate hacE, normalClosure_eq_of_almostConjugate hacE,
    relDiscr_eq_of_almostConjugate hacE, rootDiscr_eq_of_almostConjugate hacE, hniso⟩

/-- **General Gassmann-pair realization over `ℚ`**: whenever `Gal(M / ℚ) ≃* Γ` and `Γ` contains
a Gassmann pair `H₁, H₂` of non-conjugate almost-conjugate subgroups, `M / ℚ` contains
intermediate fields `E₁, E₂` that are locally splitting equivalent over `ℚ` and arithmetically
equivalent with equal continued Dedekind zeta functions, signed discriminants, and archimedean
signatures `(r₁, r₂)`, yet are neither `ℚ`-algebra isomorphic nor ring isomorphic. -/
theorem exists_nonisomorphic_arithmeticallyEquivalent_of_gassmann_pair
    {M Γ : Type*} [Field M] [NumberField M] [IsGalois ℚ M] [Group Γ]
    (e : (M ≃ₐ[ℚ] M) ≃* Γ) {H₁ H₂ : Subgroup Γ}
    (hac : H₁.AlmostConjugate H₂) (hnconj : ¬ ∃ τ : Γ, MulAut.conj τ • H₁ = H₂) :
    ∃ E₁ E₂ : IntermediateField ℚ M,
      IsLocallySplittingEquivalent ℚ E₁ E₂ ∧
      IsArithmeticallyEquivalent E₁ E₂ ∧
      TauCeti.LFunctions.dedekindZetaC E₁ = TauCeti.LFunctions.dedekindZetaC E₂ ∧
      discr E₁ = discr E₂ ∧
      nrRealPlaces E₁ = nrRealPlaces E₂ ∧
      nrComplexPlaces E₁ = nrComplexPlaces E₂ ∧
      ¬ Nonempty (E₁ ≃ₐ[ℚ] E₂) ∧
      ¬ Nonempty (E₁ ≃+* E₂) := by
  obtain ⟨E₁, E₂, hacE, hloc, -, -, -, -, hniso⟩ :=
    exists_nonisomorphic_locallySplittingEquivalent_of_gassmann_pair e hac hnconj
  have harith := (almostConjugate_iff_isArithmeticallyEquivalent E₁ E₂).mp hacE
  exact ⟨E₁, E₂, hloc, harith, dedekindZetaC_eq_of_isArithmeticallyEquivalent harith,
    discr_eq_of_almostConjugate hacE, nrRealPlaces_eq_of_almostConjugate hacE,
    nrComplexPlaces_eq_of_almostConjugate hacE, hniso,
    fun ⟨φ⟩ ↦ hniso ⟨AlgEquiv.ofRingEquiv (f := φ) fun q ↦ by simp⟩⟩

/-- **`S₁₆` Gassmann-pair realization over `K`**: whenever `Gal(M / K) ≃* Equiv.Perm (Fin 16)`,
`M / K` admits non-`K`-isomorphic locally splitting equivalent intermediate fields. -/
theorem exists_nonisomorphic_locallySplittingEquivalent_of_gal_perm16
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M]
    (he : Nonempty ((M ≃ₐ[K] M) ≃* Equiv.Perm (Fin 16))) :
    ∃ E₁ E₂ : IntermediateField K M,
      IsLocallySplittingEquivalent K E₁ E₂ ∧
      TauCeti.relDiscr (𝓞 K) (𝓞 E₁) = TauCeti.relDiscr (𝓞 K) (𝓞 E₂) ∧
      rootDiscr E₁ = rootDiscr E₂ ∧
      ¬ Nonempty (E₁ ≃ₐ[K] E₂) := by
  obtain ⟨e⟩ := he
  obtain ⟨H₁, H₂, -, -, hac, hnconj⟩ := TauCeti.exists_S16_gassmann_pair
  obtain ⟨E₁, E₂, -, hloc, -, -, hrel, hrd, hniso⟩ :=
    exists_nonisomorphic_locallySplittingEquivalent_of_gassmann_pair e hac
      fun ⟨τ, hτ⟩ ↦ hnconj ⟨τ, by rwa [TauCeti.map_conj_eq_conj_smul]⟩
  exact ⟨E₁, E₂, hloc, hrel, hrd, hniso⟩

/-- **`S₁₆` Gassmann-pair realization over `ℚ`**: whenever `Gal(M / ℚ) ≃* Equiv.Perm (Fin 16)`,
`M / ℚ` admits non-isomorphic arithmetically equivalent intermediate fields sharing the same
Dedekind zeta function, signed discriminant, and `(r₁, r₂)` signature. -/
theorem exists_nonisomorphic_arithmeticallyEquivalent_of_gal_perm16
    {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    (he : Nonempty ((M ≃ₐ[ℚ] M) ≃* Equiv.Perm (Fin 16))) :
    ∃ E₁ E₂ : IntermediateField ℚ M,
      IsLocallySplittingEquivalent ℚ E₁ E₂ ∧
      IsArithmeticallyEquivalent E₁ E₂ ∧
      TauCeti.LFunctions.dedekindZetaC E₁ = TauCeti.LFunctions.dedekindZetaC E₂ ∧
      discr E₁ = discr E₂ ∧
      nrRealPlaces E₁ = nrRealPlaces E₂ ∧
      nrComplexPlaces E₁ = nrComplexPlaces E₂ ∧
      ¬ Nonempty (E₁ ≃ₐ[ℚ] E₂) ∧
      ¬ Nonempty (E₁ ≃+* E₂) := by
  obtain ⟨e⟩ := he
  obtain ⟨H₁, H₂, -, -, hac, hnconj⟩ := TauCeti.exists_S16_gassmann_pair
  exact exists_nonisomorphic_arithmeticallyEquivalent_of_gassmann_pair e hac
    fun ⟨τ, hτ⟩ ↦ hnconj ⟨τ, by rwa [TauCeti.map_conj_eq_conj_smul]⟩

/-- **`GLₙ(𝔽_q)` Gassmann-pair realization over `K`** (`n ≥ 3`): whenever `Gal(M / K)` is
isomorphic to `GL n Fq` for a finite field `Fq` and finite index type `n` with `3 ≤ |n|`,
the coordinate-line and coordinate-hyperplane stabilizers cut out non-`K`-isomorphic locally
splitting equivalent intermediate fields of `M / K`. -/
theorem exists_nonisomorphic_locallySplittingEquivalent_of_gal_equiv_gl
    {K M Fq n : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] [Field Fq] [Finite Fq] [Fintype n] [DecidableEq n]
    (hn : 3 ≤ Fintype.card n)
    (he : Nonempty ((M ≃ₐ[K] M) ≃* Matrix.GeneralLinearGroup n Fq)) :
    ∃ E₁ E₂ : IntermediateField K M,
      IsLocallySplittingEquivalent K E₁ E₂ ∧
      TauCeti.relDiscr (𝓞 K) (𝓞 E₁) = TauCeti.relDiscr (𝓞 K) (𝓞 E₂) ∧
      rootDiscr E₁ = rootDiscr E₂ ∧
      ¬ Nonempty (E₁ ≃ₐ[K] E₂) := by
  classical
  obtain ⟨e⟩ := he
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  let i := hne.some
  obtain ⟨E₁, E₂, -, hloc, -, -, hrel, hrd, hniso⟩ :=
    exists_nonisomorphic_locallySplittingEquivalent_of_gassmann_pair e
      (TauCeti.almostConjugate_lineStabilizer_hyperplaneStabilizer (K := Fq) i)
      fun ⟨τ, hτ⟩ ↦ TauCeti.conj_smul_lineStabilizer_ne_hyperplaneStabilizer hn i i τ hτ
  exact ⟨E₁, E₂, hloc, hrel, hrd, hniso⟩

/-- **`GLₙ(𝔽_q)` Gassmann-pair realization over `ℚ`** (`n ≥ 3`): whenever `Gal(M / ℚ)` is
isomorphic to `GL n Fq` for a finite field `Fq` and finite index type `n` with `3 ≤ |n|`,
`M / ℚ` admits non-isomorphic arithmetically equivalent intermediate fields sharing the same
Dedekind zeta function, signed discriminant, and `(r₁, r₂)` signature. -/
theorem exists_nonisomorphic_arithmeticallyEquivalent_of_gal_equiv_gl
    {M Fq n : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    [Field Fq] [Finite Fq] [Fintype n] [DecidableEq n]
    (hn : 3 ≤ Fintype.card n)
    (he : Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.GeneralLinearGroup n Fq)) :
    ∃ E₁ E₂ : IntermediateField ℚ M,
      IsLocallySplittingEquivalent ℚ E₁ E₂ ∧
      IsArithmeticallyEquivalent E₁ E₂ ∧
      TauCeti.LFunctions.dedekindZetaC E₁ = TauCeti.LFunctions.dedekindZetaC E₂ ∧
      discr E₁ = discr E₂ ∧
      nrRealPlaces E₁ = nrRealPlaces E₂ ∧
      nrComplexPlaces E₁ = nrComplexPlaces E₂ ∧
      ¬ Nonempty (E₁ ≃ₐ[ℚ] E₂) ∧
      ¬ Nonempty (E₁ ≃+* E₂) := by
  classical
  obtain ⟨e⟩ := he
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  let i := hne.some
  exact exists_nonisomorphic_arithmeticallyEquivalent_of_gassmann_pair e
    (TauCeti.almostConjugate_lineStabilizer_hyperplaneStabilizer (K := Fq) i)
    fun ⟨τ, hτ⟩ ↦ TauCeti.conj_smul_lineStabilizer_ne_hyperplaneStabilizer hn i i τ hτ

/-- **Positive non-vacuity witness on nontrivial number fields**: in the degree-`6` `S₃` splitting
field `M` of `X ^ 3 - 2 ∈ ℚ[X]`, there exist two distinct (incomparable) degree-`3` intermediate
fields `E₁ ≠ E₂` that are both locally splitting equivalent over `ℚ` and arithmetically
equivalent. -/
theorem exists_ne_arithmeticallyEquivalent_X_pow_three_sub_two :
    let M := (X ^ 3 - 2 : ℚ[X]).SplittingField
    ∃ E₁ E₂ : IntermediateField ℚ M,
      E₁ ≠ E₂ ∧ ¬ (E₁ ≤ E₂) ∧ ¬ (E₂ ≤ E₁) ∧
      IsLocallySplittingEquivalent ℚ E₁ E₂ ∧ IsArithmeticallyEquivalent E₁ E₂ := by
  let f : ℚ[X] := X ^ 3 - 2
  let M := f.SplittingField
  have : IsGalois ℚ M :=
    IsGalois.of_separable_splitting_field TauCeti.irreducible_X_pow_three_sub_two.separable
  obtain ⟨E, E', hspl, _, h21⟩ :=
    exists_splittingPrimeSet_eq_and_incomparable_X_pow_three_sub_two
  have hnot_norm : ¬ Normal ℚ E := fun _ ↦ h21 ((bauer_le_iff_subset E' E).mpr hspl.symm.subset)
  rw [normal_iff_forall_map_eq' (F := ℚ) (K := E) (L := M), not_forall] at hnot_norm
  obtain ⟨σ, hσ⟩ := hnot_norm
  let ι : E ≃ₐ[ℚ] ↥(E.map (σ : M →ₐ[ℚ] M)) := IntermediateField.intermediateFieldMap σ E
  have hfin : Module.finrank ℚ E = Module.finrank ℚ ↥(E.map (σ : M →ₐ[ℚ] M)) :=
    ι.toLinearEquiv.finrank_eq
  exact ⟨E, E.map (σ : M →ₐ[ℚ] M), Ne.symm hσ,
    fun hle ↦ hσ (eq_of_le_of_finrank_eq hle hfin).symm,
    fun hle ↦ hσ (eq_of_le_of_finrank_eq hle hfin.symm),
    isLocallySplittingEquivalent_of_algEquiv ι, isArithmeticallyEquivalent_of_algEquiv ι⟩

/-- **Negative separation witness**: `ℚ` and `ℚ(i) = CyclotomicField 4 ℚ` are not locally
splitting equivalent over `ℚ`. -/
theorem not_isLocallySplittingEquivalent_rat_cyclotomicField_four :
    ¬ IsLocallySplittingEquivalent ℚ ℚ (CyclotomicField 4 ℚ) := by
  let M := CyclotomicField 4 ℚ
  have : IsCyclotomicExtension {4} ℚ M := CyclotomicField.isCyclotomicExtension 4 ℚ
  have : IsGalois ℚ M := IsCyclotomicExtension.isGalois {4} ℚ M
  intro h
  have hbot_top : IsLocallySplittingEquivalent ℚ
      (⊥ : IntermediateField ℚ M) (⊤ : IntermediateField ℚ M) :=
    (isLocallySplittingEquivalent_of_algEquiv (IntermediateField.botEquiv ℚ M)).trans
      (h.trans (isLocallySplittingEquivalent_of_algEquiv IntermediateField.topEquiv.symm))
  have hac := (almostConjugate_iff_isLocallySplittingEquivalent
    (⊥ : IntermediateField ℚ M) (⊤ : IntermediateField ℚ M)).mpr hbot_top
  have hdeg := finrank_rat_eq_of_almostConjugate hac
  have hbot : Module.finrank ℚ (⊥ : IntermediateField ℚ M) = 1 :=
    (IntermediateField.botEquiv ℚ M).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  have htop : Module.finrank ℚ (⊤ : IntermediateField ℚ M) = 2 := by
    rw [IntermediateField.topEquiv.toLinearEquiv.finrank_eq,
      IsCyclotomicExtension.finrank M (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
    decide
  omega

/-- **Negative separation witness**: `ℚ` and `ℚ(i) = CyclotomicField 4 ℚ` are not arithmetically
equivalent. -/
theorem not_isArithmeticallyEquivalent_rat_cyclotomicField_four :
    ¬ IsArithmeticallyEquivalent ℚ (CyclotomicField 4 ℚ) :=
  fun h ↦ not_isLocallySplittingEquivalent_rat_cyclotomicField_four
    (isLocallySplittingEquivalent_rat_of_isArithmeticallyEquivalent h)

end GassmannPairsAndWitnesses

end PaperLib.NumberTheory.NumberField
