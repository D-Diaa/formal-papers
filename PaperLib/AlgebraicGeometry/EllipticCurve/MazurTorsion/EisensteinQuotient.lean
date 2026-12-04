/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.AlgebraicGeometry.EllipticCurve.MazurTorsion.ModularJacobian

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Eisenstein Kernel, Descent Rank-Zero Criterion, and Formal Immersion Criteria

This module develops algebraic, descent, and formal `q`-expansion foundations associated with
Mazur's Eisenstein quotient at prime level `p`:

1. **Algebraic Eisenstein kernel and quotient**: Given an abstract Hecke algebra `H` of level `p`
   with Eisenstein ideal `I = eisensteinIdeal p H`, defines the Eisenstein kernel
   `γ_I = ⋂ k, I ^ k` and the quotient module `M ⧸ (γ_I • ⊤)` for any `H.carrier`-module `M`,
   together with the concrete cuspidal model `(eisensteinHeckeAlgebra p).carrier` of order
   `cuspidalOrder p` and the primality characterization `1 < cuspidalOrder p ↔ 11 ≤ p ∧ p ≠ 13`
   for primes `p ≥ 5`.
2. **Descent rank-zero criterion**: For any finitely generated abelian group `A` and positive
   integer `m`, proves `|A / m A| = m ^ finrank ℤ A * |A[m]|`. Consequently, a descent bound
   `|A / m A| ≤ |A[m]|` or an injection `A / m A ↪ S` into a finite type `S` with `|S| ≤ |A[m]|`
   for some `m ≥ 2` forces `Finite A`. (In arithmetic geometry, this is the abstract group-theoretic
   step applied to Mordell-Weil groups such as `J^(p)(ℚ)`.)
3. **Formal `q`-expansion Hecke operators and formal immersion criteria**: Defines the prime-index
   weight-2 Hecke operator `T_r` (for prime `r`, via `a_n ↦ a_{rn} + r a_{n/r}` when `r ∣ n`) and
   the `U_p` operator (`a_n ↦ a_{pn}`) on `PowerSeries R`, proves their eigenform identities on the
   level-`p` Eisenstein `q`-expansion, shows every nonzero cusp-vanishing Hecke-invariant submodule
   contains a series with `coeff 1 g ≠ 0`, deduces jet-level surjectivity over a field, and
   proves injectivity of truncated evaluation on mod-`ℓ` residue disks in `ℤ`.
4. **Abstract reduction diagrams**: Defines `ModularReductionDiagram X_Q X_Fl J_Q J_Fl` modelling
   an Abel-Jacobi map compatible with reduction maps modulo `ℓ`, together with a two-cusp witness
   `cuspidalReductionDiagram p`, establishing non-cuspidal separation and cardinality bounds from
   residue-disk injectivity or bounded fibers.

Every declaration in this module is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `eisensteinKernel`, `EisensteinQuotientModule`, `eisensteinQuotientMk`: the Eisenstein kernel
  ideal and Eisenstein quotient module of a `HeckeAlgebra p`-module.
- `heckeOpPowerSeries`, `uOpPowerSeries`, `eisensteinQExpansion`, `evalTrunc`: formal
  `q`-expansion Hecke operators, level-`p` Eisenstein `q`-expansion, and truncated evaluation.
- `ModularReductionDiagram`, `cuspidalReductionDiagram`: abstract reduction squares and the
  cuspidal witness.

## Main results

- `eisensteinQuotient_cuspidal_card`, `cuspidalOrder_gt_one_iff_prime`
- `card_quot_mulByNat_eq_pow_mul_card_ker`, `mordellWeil_finite_of_descent_bound`,
  `mordellWeil_finite_of_selmer_bound`
- `heckeOpPowerSeries_eisensteinQExpansion`, `exists_coeff_one_ne_zero_of_hecke_invariant`,
  `formalImmersion_jet_surjective`, `formalImmersion_injective_on_residueDisk`
- `noncuspidal_reduction_ne_cusp`, `rationalPoints_card_le_of_formalImmersion`,
  `rationalPoints_card_le_of_bounded_fibers`

## References

- B. Mazur, *Modular curves and the Eisenstein ideal*, Publications Mathématiques de l'IHÉS **47**
  (1977), 33–186, DOI `10.1007/BF02684339`.
-/

namespace PaperLib.AlgebraicGeometry.EllipticCurve.MazurTorsion.EisensteinQuotient

open PaperLib.AlgebraicGeometry.EllipticCurve.MazurTorsion.ModularJacobian

/-! ### Section 1: The Eisenstein Kernel and Eisenstein Quotient -/

/-- The Eisenstein kernel ideal `γ_I = ⋂_{k ≥ 0} I^k` inside a Hecke algebra `H` of level `p`. -/
public def eisensteinKernel (p : ℕ) (H : HeckeAlgebra p) : Ideal H.carrier :=
  ⨅ k : ℕ, (eisensteinIdeal p H) ^ k

/-- Unfolding identity for `eisensteinKernel`. -/
public theorem eisensteinKernel_def (p : ℕ) (H : HeckeAlgebra p) :
    eisensteinKernel p H = ⨅ k : ℕ, (eisensteinIdeal p H) ^ k := by
  rfl

/-- Membership characterization for `eisensteinKernel`. -/
public theorem mem_eisensteinKernel_iff (p : ℕ) (H : HeckeAlgebra p) {x : H.carrier} :
    x ∈ eisensteinKernel p H ↔ ∀ k : ℕ, x ∈ (eisensteinIdeal p H) ^ k := by
  simp [eisensteinKernel]

/-- The Eisenstein kernel `γ_I` is contained in the Eisenstein ideal `I`. -/
public lemma eisensteinKernel_le_eisensteinIdeal (p : ℕ) (H : HeckeAlgebra p) :
    eisensteinKernel p H ≤ eisensteinIdeal p H := by
  exact (iInf_le (fun k : ℕ => (eisensteinIdeal p H) ^ k) 1).trans_eq (pow_one _)

/-- For the cuspidal Eisenstein Hecke algebra, the Eisenstein kernel is trivial (`⊥`). -/
@[simp]
public lemma eisensteinKernel_eisensteinHeckeAlgebra (p : ℕ) :
    eisensteinKernel p (eisensteinHeckeAlgebra p) = ⊥ := by
  rw [← le_bot_iff, ← eisensteinIdeal_eisensteinHeckeAlgebra p]
  exact eisensteinKernel_le_eisensteinIdeal p (eisensteinHeckeAlgebra p)

/-- The Eisenstein quotient `M / γ_I M` of a Hecke module `M` over `H`. -/
public abbrev EisensteinQuotientModule (p : ℕ) (H : HeckeAlgebra p) (M : Type*)
    [AddCommGroup M] [Module H.carrier M] : Type _ :=
  M ⧸ (eisensteinKernel p H • (⊤ : Submodule H.carrier M))

/-- The canonical projection `M →ₗ[H.carrier] EisensteinQuotientModule p H M`. -/
public def eisensteinQuotientMk (p : ℕ) (H : HeckeAlgebra p) (M : Type*)
    [AddCommGroup M] [Module H.carrier M] :
    M →ₗ[H.carrier] EisensteinQuotientModule p H M :=
  Submodule.mkQ (eisensteinKernel p H • (⊤ : Submodule H.carrier M))

/-- Evaluation formula for `eisensteinQuotientMk`. -/
public theorem eisensteinQuotientMk_apply (p : ℕ) (H : HeckeAlgebra p) (M : Type*)
    [AddCommGroup M] [Module H.carrier M] (m : M) :
    eisensteinQuotientMk p H M m = Submodule.Quotient.mk m := by
  rfl

/-- Kernel characterization of `eisensteinQuotientMk`. -/
@[simp]
public theorem eisensteinQuotientMk_eq_zero (p : ℕ) (H : HeckeAlgebra p) (M : Type*)
    [AddCommGroup M] [Module H.carrier M] (m : M) :
    eisensteinQuotientMk p H M m = 0 ↔
      m ∈ eisensteinKernel p H • (⊤ : Submodule H.carrier M) := by
  exact Submodule.Quotient.mk_eq_zero _

/-- Surjectivity of `eisensteinQuotientMk`. -/
public theorem eisensteinQuotientMk_surjective (p : ℕ) (H : HeckeAlgebra p) (M : Type*)
    [AddCommGroup M] [Module H.carrier M] :
    Function.Surjective (eisensteinQuotientMk p H M) := by
  exact Submodule.Quotient.mk_surjective _

/-- Every element of `γ_I` annihilates the Eisenstein quotient `M / γ_I M`. -/
public lemma eisensteinKernel_smul_eq_zero (p : ℕ) (H : HeckeAlgebra p) (M : Type*)
    [AddCommGroup M] [Module H.carrier M]
    {x : H.carrier} (hx : x ∈ eisensteinKernel p H)
    (m : EisensteinQuotientModule p H M) : x • m = 0 := by
  obtain ⟨m₀, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul hx Submodule.mem_top

/-- Every element of `γ_I` annihilates the Eisenstein torsion submodule `M[I]`. -/
public lemma eisensteinKernel_annihilates_eisensteinTorsion (p : ℕ) (H : HeckeAlgebra p) (M : Type*)
    [AddCommGroup M] [Module H.carrier M]
    {x : H.carrier} (hx : x ∈ eisensteinKernel p H)
    {m : M} (hm : m ∈ eisensteinTorsion p H M) : x • m = 0 := by
  exact hm x (eisensteinKernel_le_eisensteinIdeal p H hx)

/-- Concrete witness: the Eisenstein quotient of the cuspidal Eisenstein Hecke module
`(eisensteinHeckeAlgebra p).carrier` has cardinality equal to `cuspidalOrder p`. -/
public theorem eisensteinQuotient_cuspidal_card (p : ℕ) :
    Nat.card (EisensteinQuotientModule p (eisensteinHeckeAlgebra p)
      (eisensteinHeckeAlgebra p).carrier) = cuspidalOrder p := by
  have hbot : eisensteinKernel p (eisensteinHeckeAlgebra p) •
      (⊤ : Submodule (eisensteinHeckeAlgebra p).carrier
        (eisensteinHeckeAlgebra p).carrier) = ⊥ := by
    rw [eisensteinKernel_eisensteinHeckeAlgebra, Submodule.bot_smul]
  rw [Nat.card_congr (Submodule.quotEquivOfEqBot _ hbot).toEquiv]
  exact natCard_cuspidalSubgroup p

/-- For a prime `p ≥ 5`, `1 < cuspidalOrder p` holds if and only if `p ≥ 11` and `p ≠ 13`. -/
public theorem cuspidalOrder_gt_one_iff_prime (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    1 < cuspidalOrder p ↔ 11 ≤ p ∧ p ≠ 13 := by
  have hpos : 0 < cuspidalOrder p := cuspidalOrder_pos p (by omega)
  have hone := cuspidalOrder_eq_one_iff_prime p hp hp5
  have hsmall : p < 11 → p = 5 ∨ p = 7 := by
    intro hlt
    interval_cases p
    · exact Or.inl rfl
    · norm_num at hp
    · exact Or.inr rfl
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
  constructor
  · intro hgt
    have hne : ¬ (p = 5 ∨ p = 7 ∨ p = 13) := by
      rw [← hone]
      omega
    refine ⟨?_, fun h13 => hne (Or.inr (Or.inr h13))⟩
    by_contra hlt
    push Not at hlt
    rcases hsmall hlt with rfl | rfl
    · exact hne (Or.inl rfl)
    · exact hne (Or.inr (Or.inl rfl))
  · rintro ⟨h11, h13⟩
    have hne : cuspidalOrder p ≠ 1 := by
      intro h
      rw [hone] at h
      omega
    omega

/-- Every prime `p ≥ 11` with `p ≠ 13` admits a prime divisor `q ∣ cuspidalOrder p`. -/
public lemma exists_prime_dvd_cuspidalOrder (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p)
    (hp13 : p ≠ 13) :
    ∃ q : ℕ, q.Prime ∧ q ∣ cuspidalOrder p := by
  have h : 1 < cuspidalOrder p :=
    (cuspidalOrder_gt_one_iff_prime p hp (by omega)).mpr ⟨hp11, hp13⟩
  exact Nat.exists_prime_and_dvd (ne_of_gt h)

/-! ### Section 2: Descent Rank-Zero Criterion for Finitely Generated Abelian Groups -/

/-- For a finite additive commutative group `T`, `|T / m T| = |T[m]|`. -/
public lemma card_quot_mulByNat_eq_card_ker_finite (T : Type*) [AddCommGroup T] [Finite T]
    (m : ℕ) :
    Nat.card (T ⧸ AddMonoidHom.range (nsmulAddMonoidHom m : T →+ T)) =
      Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom m : T →+ T)) := by
  set f : T →+ T := nsmulAddMonoidHom m
  have h1 : f.range.index * Nat.card f.range = Nat.card T := AddSubgroup.index_mul_card f.range
  have h2 : f.ker.index * Nat.card f.ker = Nat.card T := AddSubgroup.index_mul_card f.ker
  have h3 : Nat.card (T ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  change f.range.index = Nat.card f.ker
  change f.ker.index = Nat.card f.range at h3
  nlinarith

/-- For a free abelian group `Fin r → ℤ` and `0 < m`, `|(Fin r → ℤ) / m (Fin r → ℤ)| = m ^ r`. -/
public lemma card_quot_mulByNat_free (r m : ℕ) (hm : 0 < m) :
    Nat.card ((Fin r → ℤ) ⧸
      AddMonoidHom.range (nsmulAddMonoidHom m : (Fin r → ℤ) →+ (Fin r → ℤ))) = m ^ r := by
  have : NeZero m := ⟨hm.ne'⟩
  let φ : (Fin r → ℤ) →+ (Fin r → ZMod m) :=
    { toFun := fun f i => (f i : ZMod m)
      map_zero' := by ext i; simp
      map_add' := fun f g => by ext i; simp }
  have hsurj : Function.Surjective φ := fun g =>
    ⟨fun i => ((g i).val : ℤ), by ext i; simp [φ]⟩
  have hker : (nsmulAddMonoidHom m : (Fin r → ℤ) →+ (Fin r → ℤ)).range = φ.ker := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      ext i
      simp [φ]
    · intro hf
      refine ⟨fun i => f i / m, ?_⟩
      ext i
      have hi : (m : ℤ) ∣ f i := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact congr_fun hf i
      simpa using Int.mul_ediv_cancel' hi
  rw [hker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- For a finitely generated abelian group `A` and `0 < m`,
`|A / m A| = m ^ finrank ℤ A * |A[m]|`. -/
public lemma card_quot_mulByNat_eq_pow_mul_card_ker (A : Type*) [AddCommGroup A]
    [Module.Finite ℤ A] (m : ℕ) (hm : 0 < m) :
    Nat.card (A ⧸ AddMonoidHom.range (nsmulAddMonoidHom m : A →+ A)) =
      m ^ Module.finrank ℤ A *
        Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom m : A →+ A)) := by
  obtain ⟨r, ι, _, p, hp, e, ⟨eA⟩⟩ := Module.equiv_free_prod_directSum ℤ A
  let F := Fin r → ℤ
  let T := DirectSum ι (fun i => ℤ ⧸ (ℤ ∙ p i ^ e i))
  let eFT : A ≃ₗ[ℤ] F × T :=
    eA.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).prodCongr (LinearEquiv.refl ℤ T))
  have hT_fin : Finite T := by
    have : ∀ i : ι, Finite (ℤ ⧸ (ℤ ∙ p i ^ e i)) := fun i => by
      have hne : (p i ^ e i).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (pow_ne_zero (e i) (hp i).ne_zero)
      have : NeZero (p i ^ e i).natAbs := ⟨hne⟩
      exact Finite.of_equiv (ZMod (p i ^ e i).natAbs)
        (Int.quotientSpanEquivZMod (p i ^ e i)).symm.toEquiv
    exact Finite.of_equiv (∀ i : ι, ℤ ⧸ (ℤ ∙ p i ^ e i)) DFinsupp.equivFunOnFintype.symm
  have hFT_rank : Module.rank ℤ (F × T) = Module.rank ℤ F := by
    refine le_antisymm ?_
      (LinearMap.rank_le_of_injective (LinearMap.inl ℤ F T) (fun _ _ h => (Prod.ext_iff.mp h).1))
    rw [Module.rank_def]
    refine ciSup_le fun ⟨s, hs⟩ => ?_
    have hs_fst : LinearIndependent ℤ (fun v : s => v.1.1) := by
      rw [linearIndependent_iff]
      intro l hl
      let y : F × T := Finsupp.linearCombination ℤ ((↑) : s → F × T) l
      have hy1 : y.1 = 0 := by
        have hmap := LinearMap.map_finsupp_linearCombination (g := ((↑) : s → F × T))
          (LinearMap.fst ℤ F T) l
        simpa [y] using hmap.trans hl
      let k : ℕ := addOrderOf y.2
      have hk_pos : 0 < k := (isOfFinAddOrder_of_finite y.2).addOrderOf_pos
      have hky : (k : ℤ) • y = 0 := by
        refine Prod.ext ?_ ?_
        · simp [hy1]
        · change (k : ℤ) • y.2 = 0
          rw [natCast_zsmul]
          exact addOrderOf_nsmul_eq_zero y.2
      have hkl : Finsupp.linearCombination ℤ ((↑) : s → F × T) ((k : ℤ) • l) = 0 := by
        rw [map_smul]
        exact hky
      have hkl0 : (k : ℤ) • l = 0 := (linearIndependent_iff.mp hs) _ hkl
      ext v
      have hv : (k : ℤ) * l v = 0 := by
        simpa using DFunLike.congr_fun hkl0 v
      exact (mul_eq_zero.mp hv).resolve_left (Int.ofNat_ne_zero.mpr hk_pos.ne')
    exact hs_fst.cardinal_le_rank
  have hfinrank : Module.finrank ℤ A = r := by
    rw [eFT.finrank_eq]
    have hEq : Module.finrank ℤ (F × T) = Module.finrank ℤ F := by
      simp [Module.finrank, hFT_rank]
    rw [hEq, Module.finrank_fin_fun]
  let R_A := (nsmulAddMonoidHom m : A →+ A).range
  let R_F := (nsmulAddMonoidHom m : F →+ F).range
  let R_T := (nsmulAddMonoidHom m : T →+ T).range
  let toQ : A ⧸ R_A →+ (F ⧸ R_F) × (T ⧸ R_T) :=
    QuotientAddGroup.lift R_A
      (((QuotientAddGroup.mk' R_F).comp
        ((AddMonoidHom.fst F T).comp eFT.toAddEquiv.toAddMonoidHom)).prod
       ((QuotientAddGroup.mk' R_T).comp
        ((AddMonoidHom.snd F T).comp eFT.toAddEquiv.toAddMonoidHom)))
      (by
        rintro a ⟨x, rfl⟩
        change (QuotientAddGroup.mk (eFT (m • x)).1, QuotientAddGroup.mk (eFT (m • x)).2) = (0, 0)
        refine Prod.ext ?_ ?_
        · rw [QuotientAddGroup.eq_zero_iff]
          exact ⟨(eFT x).1, by simp⟩
        · rw [QuotientAddGroup.eq_zero_iff]
          exact ⟨(eFT x).2, by simp⟩)
  let invQ : (F ⧸ R_F) × (T ⧸ R_T) →+ A ⧸ R_A :=
    (QuotientAddGroup.lift R_F
      ((QuotientAddGroup.mk' R_A).comp
        (eFT.symm.toAddEquiv.toAddMonoidHom.comp (AddMonoidHom.inl F T)))
      (by
        rintro f ⟨f', rfl⟩
        change QuotientAddGroup.mk (eFT.symm (m • f', 0)) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨eFT.symm (f', 0), by simp [← map_nsmul]⟩)).coprod
    (QuotientAddGroup.lift R_T
      ((QuotientAddGroup.mk' R_A).comp
        (eFT.symm.toAddEquiv.toAddMonoidHom.comp (AddMonoidHom.inr F T)))
      (by
        rintro t ⟨t', rfl⟩
        change QuotientAddGroup.mk (eFT.symm (0, m • t')) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨eFT.symm (0, t'), by simp [← map_nsmul]⟩))
  let e_quot : (A ⧸ R_A) ≃ (F ⧸ R_F) × (T ⧸ R_T) :=
    { toFun := toQ
      invFun := invQ
      left_inv := fun q => QuotientAddGroup.induction_on q fun a => by
        change QuotientAddGroup.mk (eFT.symm ((eFT a).1, 0)) +
          QuotientAddGroup.mk (eFT.symm (0, (eFT a).2)) = QuotientAddGroup.mk a
        rw [← QuotientAddGroup.mk_add, ← map_add]
        simp
      right_inv := fun ⟨qf, qt⟩ =>
        QuotientAddGroup.induction_on qf fun f =>
          QuotientAddGroup.induction_on qt fun t => by
            change toQ (QuotientAddGroup.mk (eFT.symm (f, 0)) +
              QuotientAddGroup.mk (eFT.symm (0, t))) =
              (QuotientAddGroup.mk f, QuotientAddGroup.mk t)
            rw [← QuotientAddGroup.mk_add, ← map_add]
            simp [toQ] }
  let e_ker :
      (nsmulAddMonoidHom m : A →+ A).ker ≃ (nsmulAddMonoidHom m : T →+ T).ker :=
    { toFun := fun ⟨a, ha⟩ => ⟨(eFT a).2, by
        have ha' : m • a = 0 := ha
        change m • (eFT a).2 = 0
        have h : (eFT (m • a)).2 = m • (eFT a).2 := congrArg Prod.snd (map_nsmul eFT m a)
        rw [← h, ha', map_zero, Prod.snd_zero]⟩
      invFun := fun ⟨t, ht⟩ => ⟨eFT.symm (0, t), by
        change m • eFT.symm (0, t) = 0
        rw [← map_nsmul]
        have ht' : m • t = 0 := ht
        simp [ht']⟩
      left_inv := fun ⟨a, ha⟩ => by
        ext
        have ha' : m • a = 0 := ha
        have h1 : m • (eFT a).1 = 0 := by
          have h : (eFT (m • a)).1 = m • (eFT a).1 := congrArg Prod.fst (map_nsmul eFT m a)
          rw [← h, ha', map_zero, Prod.fst_zero]
        have hf0 : (eFT a).1 = 0 := by
          ext i
          have hi : m • (eFT a).1 i = 0 := congrFun h1 i
          rw [nsmul_eq_mul] at hi
          exact (mul_eq_zero.mp hi).resolve_left (Int.ofNat_ne_zero.mpr hm.ne')
        have hpair : (0, (eFT a).2) = eFT a := Prod.ext hf0.symm rfl
        change eFT.symm (0, (eFT a).2) = a
        rw [hpair, eFT.symm_apply_apply]
      right_inv := fun ⟨t, ht⟩ => by ext; simp }
  rw [Nat.card_congr e_quot, Nat.card_prod, card_quot_mulByNat_free r m hm,
    card_quot_mulByNat_eq_card_ker_finite T m, hfinrank, Nat.card_congr e_ker]

/-- A finitely generated abelian group of `ℤ`-rank zero is finite. -/
public lemma finite_of_finrank_eq_zero (A : Type*) [AddCommGroup A] [Module.Finite ℤ A]
    (hr : Module.finrank ℤ A = 0) : Finite A := by
  have htors : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
    intro x
    by_contra h
    push Not at h
    have hli : LinearIndependent ℤ (fun _ : Unit => x) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rcases i with ⟨⟩
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hg
      by_contra hr0
      have hpos : 0 < (g ()).natAbs := Int.natAbs_pos.mpr hr0
      have hnx : (g ()).natAbs • x = 0 := by
        rcases Int.natAbs_eq (g ()) with h1 | h1
        · simpa [← natCast_zsmul, ← h1] using hg
        · have : -(((g ()).natAbs : ℤ) • x) = 0 := by
            rw [← neg_smul, ← h1]
            exact hg
          simpa [← natCast_zsmul] using neg_eq_zero.mp this
      exact h (g ()).natAbs hpos hnx
    have hle : Fintype.card Unit ≤ Module.finrank ℤ A := hli.fintype_card_le_finrank
    simp [hr] at hle
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := A)
  choose n hn_pos hn_zero using htors
  let N : ℕ := ∏ x ∈ s, n x
  have hN : 0 < N := Finset.prod_pos fun x _ => hn_pos x
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hNx : ∀ x ∈ s, N • x = 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hx
    dsimp only [N]
    rw [hk, mul_nsmul, hn_zero x, smul_zero]
  refine Finite.of_surjective (fun c : s → ZMod N => ∑ x : s, (c x).val • (x : A)) ?_
  intro a
  have ha : a ∈ Submodule.span ℤ (s : Set A) := hs.symm ▸ Submodule.mem_top
  obtain ⟨g, -, rfl⟩ := Submodule.mem_span_finset.mp ha
  refine ⟨fun x => (g x.1 : ZMod N), ?_⟩
  rw [← Finset.sum_coe_sort s (fun x => g x • x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hdvd : (N : ℤ) ∣ g x.1 - ((g x.1 : ZMod N).val : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simp)
  obtain ⟨k, hk⟩ := hdvd
  have hg : g x.1 = ((g x.1 : ZMod N).val : ℤ) + k * (N : ℤ) := by linarith
  conv_rhs => rw [hg]
  rw [add_smul, mul_smul, natCast_zsmul, natCast_zsmul, hNx x.1 x.2, smul_zero, add_zero]

/-- **Descent Rank-Zero Theorem**: If `A` is a finitely generated abelian group
and `|A / m A| ≤ |A[m]|` for some integer `m ≥ 2`, then `A` is finite. -/
public theorem mordellWeil_finite_of_descent_bound (A : Type*) [AddCommGroup A] [Module.Finite ℤ A]
    (m : ℕ) (hm : 2 ≤ m)
    (hbound : Nat.card (A ⧸ AddMonoidHom.range (nsmulAddMonoidHom m : A →+ A)) ≤
      Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom m : A →+ A))) :
    Finite A := by
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  have : Finite (AddMonoidHom.ker (nsmulAddMonoidHom m : A →+ A)) := by
    let S : Submodule ℤ A := (AddMonoidHom.ker (nsmulAddMonoidHom m : A →+ A)).toIntSubmodule
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian S
    let f : (s → ZMod m) → AddMonoidHom.ker (nsmulAddMonoidHom m : A →+ A) := fun g =>
      ⟨∑ x : s, (g x).val • (x : A), by
        rw [AddMonoidHom.mem_ker]
        change m • (∑ x : s, (g x).val • (x : A)) = 0
        rw [Finset.smul_sum]
        apply Finset.sum_eq_zero
        intro x _
        rw [smul_comm]
        have hx : (x : A) ∈ S := hs ▸ Submodule.subset_span x.2
        have hmx : m • (x : A) = 0 := hx
        rw [hmx, smul_zero]⟩
    refine Finite.of_surjective f (fun y => ?_)
    have hy : (y : A) ∈ Submodule.span ℤ (s : Set A) := hs.symm ▸ y.2
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hy
    refine ⟨fun x => (c x : ZMod m), Subtype.ext ?_⟩
    change ∑ x : s, ((c x : ZMod m).val) • (x : A) = (y : A)
    rw [← hc, ← Finset.sum_coe_sort s (fun x => c x • x)]
    apply Finset.sum_congr rfl
    intro x _
    have hx : (x : A) ∈ S := hs ▸ Submodule.subset_span x.2
    have hmx : m • (x : A) = 0 := hx
    have hmod : (((c x : ZMod m).val : ℤ) : ZMod m) = (c x : ZMod m) := by
      simp
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod
    have hce : c x = ((c x : ZMod m).val : ℤ) + k * (m : ℤ) := by linarith
    conv_rhs => rw [hce]
    rw [add_smul, mul_smul, natCast_zsmul, natCast_zsmul, hmx, smul_zero, add_zero]
  have hpos : 0 < Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom m : A →+ A)) := Nat.card_pos
  rw [card_quot_mulByNat_eq_pow_mul_card_ker A m hm0] at hbound
  have hpow : m ^ Module.finrank ℤ A ≤ 1 := by
    exact Nat.le_of_mul_le_mul_right (by simpa using hbound) hpos
  have hr : Module.finrank ℤ A = 0 := by
    by_contra hne
    have hle : m ≤ m ^ Module.finrank ℤ A := Nat.le_self_pow hne m
    omega
  exact finite_of_finrank_eq_zero A hr

/-- **Descent Finiteness via an Injective Selmer Map**: If `A` is a finitely generated abelian
group admitting, for some integer `m ≥ 2`, an injection `A / m A ↪ S` into a finite type `S`
with `|S| ≤ |A[m]|`, then `A` is finite. -/
public theorem mordellWeil_finite_of_selmer_bound
    (A : Type*) [AddCommGroup A] [Module.Finite ℤ A]
    (S : Type*) [Finite S]
    (m : ℕ) (hm : 2 ≤ m)
    (kummer : (A ⧸ AddMonoidHom.range (nsmulAddMonoidHom m : A →+ A)) → S)
    (hkummer : Function.Injective kummer)
    (hselmer : Nat.card S ≤ Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom m : A →+ A))) :
    Finite A :=
  mordellWeil_finite_of_descent_bound A m hm
    ((Nat.card_le_card_of_injective kummer hkummer).trans hselmer)

/-! ### Section 3: Hecke Operators on `q`-Expansions and Formal Immersion at `∞` -/

/-- The prime-index weight-2 Hecke operator `T_r` acting on formal `q`-expansions
`PowerSeries R` by `a_n ↦ a_{rn} + r a_{n/r}` (for `r ∣ n`, and `a_{rn}` otherwise).
Note that this formula represents the standard weight-2 Hecke operator `T_r` specifically when
`r` is prime (not composite `r`, where `T_r` sums over `d ∣ gcd(r, n)`, and away from the level
`p`). -/
public noncomputable def heckeOpPowerSeries {R : Type*} [CommRing R] (r : ℕ) (f : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun n =>
    PowerSeries.coeff (r * n) f +
      if r ∣ n then (r : R) * PowerSeries.coeff (n / r) f else 0

/-- Unfolding identity for `heckeOpPowerSeries`. -/
public theorem heckeOpPowerSeries_def {R : Type*} [CommRing R] (r : ℕ) (f : PowerSeries R) :
    heckeOpPowerSeries r f = PowerSeries.mk fun n =>
      PowerSeries.coeff (r * n) f +
        if r ∣ n then (r : R) * PowerSeries.coeff (n / r) f else 0 := by
  rfl

/-- Coefficient formula for `heckeOpPowerSeries`. -/
@[simp]
public theorem coeff_heckeOpPowerSeries {R : Type*} [CommRing R] (r n : ℕ)
    (f : PowerSeries R) :
    PowerSeries.coeff n (heckeOpPowerSeries r f) =
      PowerSeries.coeff (r * n) f +
        if r ∣ n then (r : R) * PowerSeries.coeff (n / r) f else 0 := by
  simp [heckeOpPowerSeries]

/-- `heckeOpPowerSeries` sends `0` to `0`. -/
@[simp]
public theorem heckeOpPowerSeries_zero {R : Type*} [CommRing R] (r : ℕ) :
    heckeOpPowerSeries r (0 : PowerSeries R) = 0 := by
  ext n
  simp

/-- Additivity of `heckeOpPowerSeries`. -/
public theorem heckeOpPowerSeries_add {R : Type*} [CommRing R] (r : ℕ)
    (f g : PowerSeries R) :
    heckeOpPowerSeries r (f + g) = heckeOpPowerSeries r f + heckeOpPowerSeries r g := by
  ext n
  simp only [coeff_heckeOpPowerSeries, map_add]
  split_ifs <;> ring

/-- Scalar linearity of `heckeOpPowerSeries`. -/
public theorem heckeOpPowerSeries_smul {R : Type*} [CommRing R] (r : ℕ) (c : R)
    (f : PowerSeries R) :
    heckeOpPowerSeries r (c • f) = c • heckeOpPowerSeries r f := by
  ext n
  simp only [coeff_heckeOpPowerSeries, map_smul, smul_eq_mul]
  split_ifs <;> ring

/-- The `U_p` operator `∑ a_{pn} q^n` acting on formal `q`-expansions `PowerSeries R`. -/
public noncomputable def uOpPowerSeries {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.coeff (p * n) f

/-- Unfolding identity for `uOpPowerSeries`. -/
public theorem uOpPowerSeries_def {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) :
    uOpPowerSeries p f = PowerSeries.mk fun n => PowerSeries.coeff (p * n) f := by
  rfl

/-- Coefficient formula for `uOpPowerSeries`. -/
@[simp]
public theorem coeff_uOpPowerSeries {R : Type*} [CommRing R] (p n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (uOpPowerSeries p f) = PowerSeries.coeff (p * n) f := by
  simp [uOpPowerSeries]

/-- `uOpPowerSeries` sends `0` to `0`. -/
@[simp]
public theorem uOpPowerSeries_zero {R : Type*} [CommRing R] (p : ℕ) :
    uOpPowerSeries p (0 : PowerSeries R) = 0 := by
  ext n
  simp

/-- Additivity of `uOpPowerSeries`. -/
public theorem uOpPowerSeries_add {R : Type*} [CommRing R] (p : ℕ) (f g : PowerSeries R) :
    uOpPowerSeries p (f + g) = uOpPowerSeries p f + uOpPowerSeries p g := by
  ext n
  simp

/-- Scalar linearity of `uOpPowerSeries`. -/
public theorem uOpPowerSeries_smul {R : Type*} [CommRing R] (p : ℕ) (c : R) (f : PowerSeries R) :
    uOpPowerSeries p (c • f) = c • uOpPowerSeries p f := by
  ext n
  simp

/-- The prime-to-`p` divisor sum `σ_1^(p)(n) = ∑_{d ∣ n, p ∤ d} d`. -/
public def primeToDivisorSum (p n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => ¬ p ∣ d), d

/-- Unfolding identity for `primeToDivisorSum`. -/
public theorem primeToDivisorSum_def (p n : ℕ) :
    primeToDivisorSum p n = ∑ d ∈ n.divisors.filter (fun d => ¬ p ∣ d), d := by
  rfl

/-- `primeToDivisorSum p 0 = 0`. -/
@[simp]
public theorem primeToDivisorSum_zero (p : ℕ) : primeToDivisorSum p 0 = 0 := by
  simp [primeToDivisorSum]

/-- The formal `q`-expansion `∑_{n ≥ 1} σ_1^(p)(n) q^n` of the weight-2 Eisenstein series
of level `p` (with constant term removed). -/
public def eisensteinQExpansion (p : ℕ) (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun n => if n = 0 then 0 else (primeToDivisorSum p n : R)

/-- Unfolding identity for `eisensteinQExpansion`. -/
public theorem eisensteinQExpansion_def (p : ℕ) (R : Type*) [CommRing R] :
    eisensteinQExpansion p R =
      PowerSeries.mk fun n => if n = 0 then 0 else (primeToDivisorSum p n : R) := by
  rfl

/-- The constant coefficient of `eisensteinQExpansion p R` vanishes. -/
@[simp]
public theorem constantCoeff_eisensteinQExpansion (p : ℕ) (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (eisensteinQExpansion p R) = 0 := by
  simp [eisensteinQExpansion]

/-- The zero-th coefficient of `eisensteinQExpansion p R` vanishes. -/
@[simp]
public theorem coeff_eisensteinQExpansion_zero (p : ℕ) (R : Type*) [CommRing R] :
    PowerSeries.coeff 0 (eisensteinQExpansion p R) = 0 := by
  simp [eisensteinQExpansion]

/-- Coefficient formula for `eisensteinQExpansion` at positive indices `n ≠ 0`. -/
public theorem coeff_eisensteinQExpansion_of_ne_zero (p : ℕ) (R : Type*) [CommRing R]
    {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (eisensteinQExpansion p R) = (primeToDivisorSum p n : R) := by
  simp [eisensteinQExpansion, hn]

/-- `U_p` fixes the level-`p` Eisenstein `q`-expansion. -/
public lemma uOpPowerSeries_eisensteinQExpansion {R : Type*} [CommRing R] (p : ℕ)
    (hp : p.Prime) :
    uOpPowerSeries p (eisensteinQExpansion p R) = eisensteinQExpansion p R := by
  ext n
  simp only [coeff_uOpPowerSeries]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hpn : p * n ≠ 0 := mul_ne_zero hp.ne_zero hn
    rw [coeff_eisensteinQExpansion_of_ne_zero p R hpn,
      coeff_eisensteinQExpansion_of_ne_zero p R hn]
    congr 1
    simp only [primeToDivisorSum]
    congr 1
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, hpn, hn, ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hd, hnd⟩
      exact ⟨(hp.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_left hd, hnd⟩
    · rintro ⟨hd, hnd⟩
      exact ⟨dvd_mul_of_dvd_right hd p, hnd⟩

/-- For every prime `r ≠ p`, `T_r` acts on the level-`p` Eisenstein `q`-expansion as `r + 1`. -/
public lemma heckeOpPowerSeries_eisensteinQExpansion {R : Type*} [CommRing R] (p r : ℕ)
    (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p) :
    heckeOpPowerSeries r (eisensteinQExpansion p R) =
      ((r + 1 : ℕ) : R) • eisensteinQExpansion p R := by
  ext n
  simp only [heckeOpPowerSeries, eisensteinQExpansion, PowerSeries.coeff_mk, map_smul, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hrn : r * n ≠ 0 := mul_ne_zero hr.ne_zero hn
  have hpr : ¬ p ∣ r := fun h => hrp ((hr.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one).symm
  have hnat : primeToDivisorSum p (r * n) +
      (if r ∣ n then r * primeToDivisorSum p (n / r) else 0) =
      (r + 1) * primeToDivisorSum p n := by
    let S : ℕ → Finset ℕ := fun m => m.divisors.filter (fun d => ¬ p ∣ d)
    let A := S n
    let B := (S n).image (r * ·)
    have h_union : A ∪ B = S (r * n) := by
      ext d
      simp only [A, B, S, Finset.mem_union, Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro (⟨⟨hdn, _⟩, hpd⟩ | ⟨d', ⟨⟨hd'n, _⟩, hpd'⟩, rfl⟩)
        · exact ⟨⟨dvd_mul_of_dvd_right hdn r, hrn⟩, hpd⟩
        · exact ⟨⟨Nat.mul_dvd_mul_left r hd'n, hrn⟩, fun h => (hp.dvd_mul.mp h).elim hpr hpd'⟩
      · rintro ⟨⟨hdrn, _⟩, hpd⟩
        by_cases hrd : r ∣ d
        · right
          obtain ⟨d', rfl⟩ := hrd
          refine ⟨d', ⟨⟨(Nat.mul_dvd_mul_iff_left hr.pos).mp hdrn, hn⟩, ?_⟩, rfl⟩
          exact fun h => hpd (dvd_mul_of_dvd_right h r)
        · left
          have hcop : Nat.Coprime d r := (hr.coprime_iff_not_dvd.mpr hrd).symm
          exact ⟨⟨hcop.dvd_of_dvd_mul_left hdrn, hn⟩, hpd⟩
    have h_sum_B : ∑ d ∈ B, d = r * primeToDivisorSum p n := by
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hr.ne_zero h), ← Finset.mul_sum]
      rfl
    have h_inter : ∑ d ∈ A ∩ B, d = if r ∣ n then r * primeToDivisorSum p (n / r) else 0 := by
      split_ifs with hdvd
      · have hdiv : n / r ≠ 0 := fun h => hn (by rw [← Nat.mul_div_cancel' hdvd, h, mul_zero])
        have hAB : A ∩ B = (S (n / r)).image (r * ·) := by
          ext d
          simp only [A, B, S, Finset.mem_inter, Finset.mem_filter, Nat.mem_divisors,
            Finset.mem_image]
          constructor
          · rintro ⟨⟨⟨hdn, _⟩, _⟩, ⟨d', ⟨_, hpd'⟩, rfl⟩⟩
            refine ⟨d', ⟨⟨?_, hdiv⟩, hpd'⟩, rfl⟩
            rw [← Nat.mul_dvd_mul_iff_left hr.pos, Nat.mul_div_cancel' hdvd]
            exact hdn
          · rintro ⟨d', ⟨⟨hd'div, _⟩, hpd'⟩, rfl⟩
            have hd'n : r * d' ∣ n := by
              rw [← Nat.mul_div_cancel' hdvd]
              exact Nat.mul_dvd_mul_left r hd'div
            exact ⟨⟨⟨hd'n, hn⟩, fun h => (hp.dvd_mul.mp h).elim hpr hpd'⟩,
              ⟨d', ⟨⟨dvd_trans (dvd_mul_left d' r) hd'n, hn⟩, hpd'⟩, rfl⟩⟩
        rw [hAB, Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hr.ne_zero h),
          ← Finset.mul_sum]
        rfl
      · have hAB : A ∩ B = ∅ := by
          ext d
          simp only [A, B, S, Finset.mem_inter, Finset.mem_filter, Nat.mem_divisors,
            Finset.mem_image, Finset.notMem_empty, iff_false]
          rintro ⟨⟨⟨hdn, _⟩, _⟩, ⟨d', _, rfl⟩⟩
          exact hdvd (dvd_trans (dvd_mul_right r d') hdn)
        rw [hAB, Finset.sum_empty]
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := id)
    simp only [id_eq] at h
    rw [h_union, h_inter, h_sum_B] at h
    change primeToDivisorSum p (r * n) +
      (if r ∣ n then r * primeToDivisorSum p (n / r) else 0) =
      primeToDivisorSum p n + r * primeToDivisorSum p n at h
    linarith
  have hcast := congrArg (Nat.cast : ℕ → R) hnat
  by_cases hdvd : r ∣ n
  · have hdiv : n / r ≠ 0 := fun h => hn (by rw [← Nat.mul_div_cancel' hdvd, h, mul_zero])
    simp only [hrn, hn, hdvd, hdiv, ↓reduceIte] at hcast ⊢
    push_cast at hcast ⊢
    exact hcast
  · simp only [hrn, hn, hdvd, ↓reduceIte, add_zero] at hcast ⊢
    push_cast at hcast ⊢
    exact hcast

/-- **Cotangent Nonvanishing at `∞` (Formal Immersion Criterion)**:
Let `p` be a prime and `V` a nonzero `R`-submodule of cusp-vanishing formal `q`-expansions
closed under `U_p` and `T_r` for all primes `r ≠ p`. Then `V` contains an element whose
first Fourier coefficient `a_1` is nonzero. -/
public theorem exists_coeff_one_ne_zero_of_hecke_invariant {R : Type*} [CommRing R]
    (p : ℕ) (hp : p.Prime) (V : Submodule R (PowerSeries R))
    (hcusp : ∀ f ∈ V, PowerSeries.constantCoeff f = 0)
    (hUp : ∀ f ∈ V, uOpPowerSeries p f ∈ V)
    (hTr : ∀ r : ℕ, r.Prime → r ≠ p → ∀ f ∈ V, heckeOpPowerSeries r f ∈ V)
    (hne : V ≠ ⊥) :
    ∃ g ∈ V, PowerSeries.coeff 1 g ≠ 0 := by
  by_contra h
  push Not at h
  have hall : ∀ n : ℕ, ∀ f ∈ V, PowerSeries.coeff n f = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro f hf
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hcusp f hf
      rcases eq_or_ne n 1 with rfl | hn1
      · exact h f hf
      by_cases hpn : p ∣ n
      · rcases hpn with ⟨k, rfl⟩
        have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
        have hk : k < p * k := lt_mul_of_one_lt_left hk0 hp.one_lt
        have hcoeff := ih k hk (uOpPowerSeries p f) (hUp f hf)
        simpa only [coeff_uOpPowerSeries] using hcoeff
      · set r := n.minFac
        have hr : r.Prime := Nat.minFac_prime hn1
        have hrn : r ∣ n := Nat.minFac_dvd n
        have hrp : r ≠ p := fun heq => hpn (heq ▸ hrn)
        obtain ⟨k, hk_eq⟩ := hrn
        have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; rw [hk_eq] at hn0; simp at hn0)
        have hk : k < n := by rw [hk_eq]; exact lt_mul_of_one_lt_left hk0 hr.one_lt
        have hcoeff := ih k hk (heckeOpPowerSeries r f) (hTr r hr hrp f hf)
        simp only [coeff_heckeOpPowerSeries, ← hk_eq] at hcoeff
        have hif : (if r ∣ k then (r : R) * PowerSeries.coeff (k / r) f else 0) = 0 := by
          split_ifs
          · rw [ih (k / r) (lt_of_le_of_lt (Nat.div_le_self k r) hk) f hf, mul_zero]
          · rfl
        rwa [hif, add_zero] at hcoeff
  apply hne
  rw [Submodule.eq_bot_iff]
  intro f hf
  ext n
  simp [hall n f hf]

/-- **Jet-Level Formal Immersion Surjectivity**:
If `g ∈ k⟦X⟧` over a field `k` has `constantCoeff g = 0` and `coeff 1 g ≠ 0`, then for every
jet order `N` and every `f ∈ k⟦X⟧`, there is a polynomial `P ∈ k[X]` such that `P(g)` agrees
with `f` up to order `N` (i.e., `k[X] → k⟦X⟧ / (X^N)` via `X ↦ g` is surjective). -/
public theorem formalImmersion_jet_surjective {k : Type*} [Field k]
    (g : PowerSeries k) (hg0 : PowerSeries.constantCoeff g = 0)
    (hg1 : PowerSeries.coeff 1 g ≠ 0) (N : ℕ) (f : PowerSeries k) :
    ∃ P : Polynomial k, ∀ n < N,
      PowerSeries.coeff n (Polynomial.aeval g P) = PowerSeries.coeff n f := by
  have h0 : PowerSeries.coeff 0 g = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0]
  have hlt : ∀ m n, n < m → PowerSeries.coeff n (g ^ m) = 0 := by
    intro m
    induction m with
    | zero => intro n hn; omega
    | succ m ih =>
      intro n hn
      rw [pow_succ, PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, h0, mul_zero]
      · rw [ih x.1 (by omega), zero_mul]
  have heq : ∀ m, PowerSeries.coeff m (g ^ m) = (PowerSeries.coeff 1 g) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, PowerSeries.coeff_mul]
      rw [Finset.sum_eq_single (m, 1)]
      · rw [ih, pow_succ]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases hx2 : x.2 = 0
        · rw [hx2, h0, mul_zero]
        · by_cases hx2' : x.2 = 1
          · exfalso; apply hne; ext <;> omega
          · rw [hlt m x.1 (by omega), zero_mul]
      · intro hmem
        exfalso; apply hmem
        simp [Finset.mem_antidiagonal]
  induction N with
  | zero => exact ⟨0, fun n hn => by omega⟩
  | succ N ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P + ((PowerSeries.coeff N f - PowerSeries.coeff N (Polynomial.aeval g P)) /
        (PowerSeries.coeff 1 g) ^ N) • Polynomial.X ^ N, fun n hn => ?_⟩
    rw [map_add, map_smul, map_pow, Polynomial.aeval_X, map_add, map_smul, smul_eq_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hltN | rfl
    · rw [hP n hltN, hlt N n hltN, mul_zero, add_zero]
    · rw [heq n, div_mul_cancel₀ _ (pow_ne_zero n hg1)]
      ring

/-- Truncated evaluation `∑_{n < k} a_n u^n` of an integral power series at `u ∈ ℤ`. -/
public noncomputable def evalTrunc (g : PowerSeries ℤ) (k : ℕ) (u : ℤ) : ℤ :=
  ∑ n ∈ Finset.range k, PowerSeries.coeff n g * u ^ n

/-- Unfolding identity for `evalTrunc`. -/
public theorem evalTrunc_def (g : PowerSeries ℤ) (k : ℕ) (u : ℤ) :
    evalTrunc g k u = ∑ n ∈ Finset.range k, PowerSeries.coeff n g * u ^ n := by
  rfl

/-- `evalTrunc g 0 u = 0`. -/
@[simp]
public theorem evalTrunc_zero (g : PowerSeries ℤ) (u : ℤ) : evalTrunc g 0 u = 0 := by
  simp [evalTrunc]

/-- Step relation for `evalTrunc`. -/
public theorem evalTrunc_succ (g : PowerSeries ℤ) (k : ℕ) (u : ℤ) :
    evalTrunc g (k + 1) u = evalTrunc g k u + PowerSeries.coeff k g * u ^ k := by
  simp [evalTrunc, Finset.sum_range_succ]

/-- **Formal Immersion Injectivity on Mod-`ℓ` Residue Disks**:
Let `ℓ` be a prime and `g ∈ ℤ⟦X⟧` a formal power series with `a_0 = 0` and `ℓ ∤ a_1`.
If `u, v ∈ ℓ ℤ` satisfy `g(u) ≡ g(v) (mod ℓ^k)` at every truncation order `k`, then `u = v`. -/
public theorem formalImmersion_injective_on_residueDisk (ℓ : ℕ) (hℓ : ℓ.Prime)
    (g : PowerSeries ℤ) (_hg0 : PowerSeries.constantCoeff g = 0)
    (hg1 : ¬ ((ℓ : ℤ) ∣ PowerSeries.coeff 1 g))
    (u v : ℤ) (hu : (ℓ : ℤ) ∣ u) (hv : (ℓ : ℤ) ∣ v)
    (heq : ∀ k : ℕ, evalTrunc g k u ≡ evalTrunc g k v [ZMOD (ℓ : ℤ) ^ k]) :
    u = v := by
  have hℓ_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hℓ_ne : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hpow_dvd : ∀ (j : ℕ) (a b : ℤ), ¬ ((ℓ : ℤ) ∣ b) →
      (ℓ : ℤ) ^ j ∣ a * b → (ℓ : ℤ) ^ j ∣ a := by
    intro j
    induction j with
    | zero => intro a b _ _; exact one_dvd a
    | succ j ih =>
      intro a b hb hab
      have h1 : (ℓ : ℤ) ∣ a * b :=
        dvd_trans ⟨(ℓ : ℤ) ^ j, by rw [pow_succ']⟩ hab
      have ha : (ℓ : ℤ) ∣ a := (hℓ_int.dvd_or_dvd h1).resolve_right hb
      rcases ha with ⟨w, rfl⟩
      have h2 : (ℓ : ℤ) ^ j ∣ w * b := by
        rw [pow_succ', mul_assoc] at hab
        exact (mul_dvd_mul_iff_left hℓ_ne).mp hab
      rw [pow_succ']
      exact mul_dvd_mul_left (ℓ : ℤ) (ih w b hb h2)
  have hdiv : ∀ k : ℕ, 2 ≤ k → (ℓ : ℤ) ^ k ∣ u - v := by
    intro k hk
    let C : ℤ := ∑ n ∈ Finset.range k,
      PowerSeries.coeff n g * ∑ i ∈ Finset.range n, u ^ i * v ^ (n - 1 - i)
    have hfac : evalTrunc g k u - evalTrunc g k v = (u - v) * C := by
      unfold evalTrunc
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← mul_sub, ← geom_sum₂_mul u v n]
      ring
    have h1_mem : 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hC_split : C = PowerSeries.coeff 1 g +
        ∑ n ∈ (Finset.range k).erase 1,
          PowerSeries.coeff n g * ∑ i ∈ Finset.range n, u ^ i * v ^ (n - 1 - i) := by
      dsimp only [C]
      rw [← Finset.add_sum_erase _ _ h1_mem]
      simp
    have hrem_dvd : (ℓ : ℤ) ∣ ∑ n ∈ (Finset.range k).erase 1,
        PowerSeries.coeff n g * ∑ i ∈ Finset.range n, u ^ i * v ^ (n - 1 - i) := by
      refine Finset.dvd_sum fun n hn => ?_
      have hn1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
      rcases n with _ | _ | n
      · simp
      · exact absurd rfl hn1
      · refine dvd_mul_of_dvd_right (Finset.dvd_sum fun i hi => ?_) _
        rcases i with _ | i
        · refine dvd_mul_of_dvd_right ?_ _
          exact dvd_pow hv (by omega)
        · refine dvd_mul_of_dvd_left ?_ _
          exact dvd_pow hu (Nat.succ_ne_zero i)
    have hC_ndvd : ¬ ((ℓ : ℤ) ∣ C) := by
      intro hC
      rw [hC_split] at hC
      exact hg1 ((dvd_add_left hrem_dvd).mp hC)
    have hdvd_prod : (ℓ : ℤ) ^ k ∣ (u - v) * C := by
      rw [← hfac]
      exact Int.modEq_iff_dvd.mp (heq k).symm
    exact hpow_dvd k (u - v) C hC_ndvd hdvd_prod
  by_contra hne
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
  set m := (u - v).natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hsub
  have hdvd_m : (ℓ : ℤ) ^ (m + 2) ∣ u - v := hdiv (m + 2) (by omega)
  have hnat_dvd : ℓ ^ (m + 2) ∣ m := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_m
    simpa [m] using h1
  have hle : ℓ ^ (m + 2) ≤ m := Nat.le_of_dvd hm_pos hnat_dvd
  have hlt : m + 2 < ℓ ^ (m + 2) := Nat.lt_pow_self hℓ.one_lt
  omega

/-! ### Section 4: Abstract Reduction Diagrams and Point-Counting Bounds -/

/-- An abstract reduction diagram modelling an Abel-Jacobi map (such as `X_0(p) → J^(p)`)
together with compatible reduction maps (e.g. modulo a prime `ℓ ≠ 2, p`). -/
@[ext]
public structure ModularReductionDiagram (X_Q X_Fl J_Q J_Fl : Type*) where
  /-- Abel-Jacobi map on global points `X_Q → J_Q`. -/
  abelJacobi : X_Q → J_Q
  /-- Abel-Jacobi map on reduced points `X_Fl → J_Fl`. -/
  abelJacobiMod : X_Fl → J_Fl
  /-- Reduction map on source points `X_Q → X_Fl`. -/
  redX : X_Q → X_Fl
  /-- Reduction map on target points `J_Q → J_Fl`. -/
  redJ : J_Q → J_Fl
  /-- Compatibility of the Abel-Jacobi map with reduction. -/
  comm : ∀ P : X_Q, redJ (abelJacobi P) = abelJacobiMod (redX P)

/-- Concrete witness: the cuspidal reduction diagram sending the two cusps `{∞, 0}` (`Bool`)
into `CuspidalSubgroup p` via `false ↦ 0` and `true ↦ cuspidalGenerator p`. -/
@[expose, simps]
public def cuspidalReductionDiagram (p : ℕ) :
    ModularReductionDiagram Bool Bool (CuspidalSubgroup p) (CuspidalSubgroup p) where
  abelJacobi b := if b then cuspidalGenerator p else 0
  abelJacobiMod b := if b then cuspidalGenerator p else 0
  redX := id
  redJ := id
  comm _ := rfl

/-- For every prime `p ≥ 11, p ≠ 13`, the cuspidal Abel-Jacobi map separates the two cusps. -/
public lemma cuspidalReductionDiagram_abelJacobi_injective (p : ℕ) (hp : p.Prime)
    (hp11 : 11 ≤ p) (hp13 : p ≠ 13) :
    Function.Injective (cuspidalReductionDiagram p).abelJacobi := by
  have hgt : 1 < cuspidalOrder p :=
    (cuspidalOrder_gt_one_iff_prime p hp (by omega)).mpr ⟨hp11, hp13⟩
  have hne : cuspidalGenerator p ≠ 0 := by
    intro h0
    have hord := addOrderOf_cuspidalGenerator p
    rw [h0, addOrderOf_zero] at hord
    omega
  intro b1 b2 h
  cases b1 <;> cases b2 <;> simp only [cuspidalReductionDiagram_abelJacobi, Bool.false_eq_true,
      ↓reduceIte] at h ⊢
  · exact absurd h.symm hne
  · exact absurd h hne

/-- **Reduction Separation from Residue-Disk Injectivity**:
If `D.redJ` is injective and `D.abelJacobi` is injective on the residue disk over `D.redX cusp`,
then every point `P ≠ cusp` satisfies `D.redX P ≠ D.redX cusp`. -/
public theorem noncuspidal_reduction_ne_cusp
    {X_Q X_Fl J_Q J_Fl : Type*} (D : ModularReductionDiagram X_Q X_Fl J_Q J_Fl)
    (hredJ : Function.Injective D.redJ)
    (cusp : X_Q)
    (himm : ∀ P₁ P₂ : X_Q, D.redX P₁ = D.redX cusp → D.redX P₂ = D.redX cusp →
      D.abelJacobi P₁ = D.abelJacobi P₂ → P₁ = P₂)
    {P : X_Q} (hP : P ≠ cusp) :
    D.redX P ≠ D.redX cusp := by
  intro hred
  have hAJ : D.abelJacobi P = D.abelJacobi cusp :=
    hredJ (by rw [D.comm P, D.comm cusp, hred])
  exact hP (himm P cusp hred rfl hAJ)

/-- **Cardinality Bound via Everywhere Residue-Disk Injectivity**:
If `D.redJ` is injective and `D.abelJacobi` is injective on every `D.redX`-fiber, then `D.redX`
is injective, `X_Q` is finite whenever `X_Fl` is finite, and `|X_Q| ≤ |X_Fl|`. -/
public theorem rationalPoints_card_le_of_formalImmersion
    {X_Q X_Fl J_Q J_Fl : Type*} [Finite X_Fl]
    (D : ModularReductionDiagram X_Q X_Fl J_Q J_Fl)
    (hredJ : Function.Injective D.redJ)
    (himm : ∀ xbar : X_Fl, ∀ P₁ P₂ : X_Q,
      D.redX P₁ = xbar → D.redX P₂ = xbar →
      D.abelJacobi P₁ = D.abelJacobi P₂ → P₁ = P₂) :
    Function.Injective D.redX ∧ Finite X_Q ∧ Nat.card X_Q ≤ Nat.card X_Fl := by
  have hinj : Function.Injective D.redX := by
    intro P₁ P₂ hred
    have hAJ : D.abelJacobi P₁ = D.abelJacobi P₂ :=
      hredJ (by rw [D.comm P₁, D.comm P₂, hred])
    exact himm (D.redX P₂) P₁ P₂ hred rfl hAJ
  exact ⟨hinj, Finite.of_injective D.redX hinj, Nat.card_le_card_of_injective D.redX hinj⟩

/-- **Cardinality Bound via Finite Target and Bounded Fibers**:
If `J_Q` is finite and every fiber of `D.abelJacobi` has cardinality at most `d`, then `X_Q`
is finite and `|X_Q| ≤ d * |J_Q|`. -/
public theorem rationalPoints_card_le_of_bounded_fibers
    {X_Q X_Fl J_Q J_Fl : Type*} [Finite J_Q]
    (D : ModularReductionDiagram X_Q X_Fl J_Q J_Fl) (d : ℕ)
    (hfiber : ∀ y : J_Q,
      Finite {x : X_Q // D.abelJacobi x = y} ∧ Nat.card {x : X_Q // D.abelJacobi x = y} ≤ d) :
    Finite X_Q ∧ Nat.card X_Q ≤ d * Nat.card J_Q := by
  have : ∀ y : J_Q, Finite {x : X_Q // D.abelJacobi x = y} := fun y => (hfiber y).1
  have hfin : Finite X_Q := Finite.of_equiv _ (Equiv.sigmaFiberEquiv D.abelJacobi)
  refine ⟨hfin, ?_⟩
  let : Fintype J_Q := Fintype.ofFinite J_Q
  let : Fintype X_Q := Fintype.ofFinite X_Q
  let : ∀ y : J_Q, Fintype {x : X_Q // D.abelJacobi x = y} := fun y => Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv D.abelJacobi).symm, Fintype.card_sigma]
  calc
    ∑ y : J_Q, Fintype.card {x : X_Q // D.abelJacobi x = y}
      ≤ ∑ _y : J_Q, d := Finset.sum_le_sum fun y _ => by
        rw [← Nat.card_eq_fintype_card]
        exact (hfiber y).2
    _ = d * Fintype.card J_Q := by
        simp [mul_comm]

end PaperLib.AlgebraicGeometry.EllipticCurve.MazurTorsion.EisensteinQuotient
