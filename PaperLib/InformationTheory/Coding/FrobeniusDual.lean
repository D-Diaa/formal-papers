/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import TauCeti.InformationTheory.Coding.EuclideanDual

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Euclidean Code Duality over Quasi-Frobenius Rings and McCoy Matrix Rank

This module develops two foundational pillars of algebraic coding theory over finite commutative
rings and commutative rings with zero divisors, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Wood's finite module duality and Euclidean code duality over quasi-Frobenius rings**:
   For any commutative quasi-Frobenius ring `R` (`[CommRing R] [Ring.IsQuasiFrobenius R]`) and
   any finite `R`-module `M`, the `R`-linear dual `Module.Dual R M` has the same cardinality as
   `M` (`Module.natCard_dual_eq_of_isQuasiFrobenius`). Consequently, when `[Finite R]`, for any
   linear code `C : Submodule R (ι → R)` of finite length `Fintype.card ι`, the product formula
   `|C| * |C.euclideanDual| = |R| ^ |ι|` and the double-dual involution
   `C.euclideanDual.euclideanDual = C` hold, together with injectivity, order reversal,
   intersection-to-sum duality, and a concrete non-field benchmark over `ZMod 4`.
2. **McCoy matrix rank and residue-field rank over local rings**:
   For any matrix `G : Matrix ρ ι R` over a commutative ring `R`, `Matrix.mcCoyRank G` is the
   supremum of sizes `t : ℕ` of `t × t` submatrices of `G` with unit determinant. We establish
   row and column cardinality bounds, attainment of the maximum invertible minor size, transpose
   and equivalence invariance, characterization of full-size rank on square matrices via
   `IsUnit G.det`, agreement with `Matrix.rank` after mapping along any unit-reflecting ring
   homomorphism `π : R →+* F` into a field, specialization to the residue field of a local ring,
   and a concrete benchmark over `ZMod 4`.

## Main definitions

* `Matrix.mcCoyRank`: the McCoy unit-minor determinantal rank of a matrix `G : Matrix ρ ι R` over
  a commutative ring `R`, defined as the supremum of `t : ℕ` for which `G` admits a `t × t`
  submatrix with unit determinant.

## Main results

* `Module.natCard_dual_eq_of_isQuasiFrobenius`: `|Hom_R(M, R)| = |M|` for finite modules over a
  commutative quasi-Frobenius ring (Wood's duality theorem).
* `Submodule.natCard_mul_natCard_euclideanDual_of_isQuasiFrobenius`,
  `Submodule.card_mul_card_euclideanDual_of_isQuasiFrobenius`,
  `Submodule.IsSelfDual.natCard_sq_eq_of_isQuasiFrobenius`: exact cardinality product
  `|C| * |C.euclideanDual| = |R| ^ |ι|` and its `Fintype.card` and self-dual specializations.
* `Submodule.euclideanDual_euclideanDual_of_isQuasiFrobenius`,
  `Submodule.euclideanDual_injective_of_isQuasiFrobenius`,
  `Submodule.euclideanDual_le_euclideanDual_iff_of_isQuasiFrobenius`,
  `Submodule.euclideanDual_inf_of_isQuasiFrobenius`,
  `Submodule.euclideanDual_euclideanDual_span_singleton`,
  `Submodule.euclideanDual_span_two_zero_zmod_four`: double-dual involution, injectivity,
  order reversal, intersection-to-sum duality, and a non-free `ZMod 4` code benchmark.
* `Matrix.mcCoyRank_def`, `Matrix.mcCoyRank_le_natCard_left`,
  `Matrix.mcCoyRank_le_natCard_right`, `Matrix.mcCoyRank_le_card_left`,
  `Matrix.mcCoyRank_le_card_right`, `Matrix.le_mcCoyRank_of_isUnit_det_submatrix`,
  `Matrix.exists_isUnit_det_submatrix_mcCoyRank`: definitional expansion, row/column dimension
  bounds, and attainment of `Matrix.mcCoyRank`.
* `Matrix.mcCoyRank_zero`, `Matrix.mcCoyRank_transpose`, `Matrix.mcCoyRank_submatrix_equiv`,
  `Matrix.mcCoyRank_eq_card_iff_isUnit_det`, `Matrix.mcCoyRank_one`: zero, transpose, equivalence,
  identity, and invertible square-matrix characterizations of McCoy rank.
* `Matrix.mcCoyRank_map_of_isUnit_iff`, `Matrix.mcCoyRank_eq_rank`,
  `Matrix.mcCoyRank_eq_rank_map_of_isUnit_iff`, `Matrix.mcCoyRank_eq_rank_map_residue`,
  `Matrix.mcCoyRank_two_zero_zero_one_zmod_four`: unit-reflecting ring-homomorphism invariance,
  coincidence with `Matrix.rank` over fields and local-ring residue fields, and a `ZMod 4`
  benchmark.

## References

* J. A. Wood, *Duality for modules over finite rings and applications to coding theory*,
  Amer. J. Math. **121** (1999), no. 3, 555–575, `doi:10.1353/ajm.1999.0024`.
* N. H. McCoy, *Rings and Ideals*, Carus Mathematical Monographs, No. 8, Mathematical Association
  of America, 1948, `doi:10.5948/9781614440086`.
* G. H. Norton and A. Sălăgean, *On the Hamming distance of linear codes over a finite chain
  ring*, IEEE Trans. Inform. Theory **46** (2000), no. 3, 1060–1067,
  `doi:10.1109/18.841186`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, ISBN 978-0-521-78280-7.

## Tags

coding theory, quasi-Frobenius ring, Euclidean dual, McCoy rank, residue field
-/

public section

universe u v w

/-! ### Wood's finite module duality over commutative quasi-Frobenius rings -/

namespace Module

section QuasiFrobeniusDual

variable {R : Type u} [CommRing R]

/-- Bijection between `Module.Dual R (R ⧸ I)` and `I.annihilator` sending `f` to `f 1`. -/
private def dualQuotientEquivAnnihilator (I : Ideal R) :
    Module.Dual R (R ⧸ I) ≃ I.annihilator where
  toFun f := ⟨f (Submodule.Quotient.mk 1), Submodule.mem_annihilator.mpr fun r hr ↦ by
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, mul_one, (Submodule.Quotient.mk_eq_zero I).mpr hr, map_zero]⟩
  invFun a := I.liftQ (LinearMap.mulRight R a.1) fun r hr ↦ by
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply, mul_comm]
    exact Submodule.mem_annihilator.mp a.2 r hr
  left_inv f := LinearMap.ext fun x ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I x
    have hr : (Submodule.Quotient.mk r : R ⧸ I) = r • Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [Submodule.liftQ_apply, LinearMap.mulRight_apply, hr, map_smul, smul_eq_mul]
  right_inv a := Subtype.ext <| by
    change (I.liftQ (LinearMap.mulRight R a.1) _) (Submodule.Quotient.mk 1) = a.1
    rw [Submodule.liftQ_apply, LinearMap.mulRight_apply, one_mul]

/-- Equivalence between functionals on `M` vanishing on `S` and `Module.Dual R (M ⧸ S)`. -/
private def kerTransposeSubtypeEquivDualQuotient {M : Type v} [AddCommGroup M] [Module R M]
    (S : Submodule R M) :
    LinearMap.ker (Dual.transpose (R := R) S.subtype) ≃ Module.Dual R (M ⧸ S) where
  toFun f := S.liftQ f.1 fun x hx ↦ LinearMap.congr_fun f.2 ⟨x, hx⟩
  invFun g := ⟨g.comp S.mkQ, LinearMap.ext fun x ↦ by
    change g (Submodule.Quotient.mk x.1) = 0
    rw [(Submodule.Quotient.mk_eq_zero S).mpr x.2, map_zero]⟩
  left_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  right_inv g := LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := S.mkQ_surjective q
    rfl

/-- For a maximal ideal `m` of a commutative quasi-Frobenius ring `R`, the `R`-linear dual of the
simple quotient `R ⧸ m` has the same cardinality as `R ⧸ m`. -/
private theorem natCard_dual_quotient_maximal [Ring.IsQuasiFrobenius R]
    (m : Ideal R) [hm : m.IsMaximal] :
    Nat.card (Module.Dual R (R ⧸ m)) = Nat.card (R ⧸ m) := by
  have hcard₁ : Nat.card (Module.Dual R (R ⧸ m)) = Nat.card m.annihilator :=
    Nat.card_congr (dualQuotientEquivAnnihilator m)
  have hfg : m.FG := IsNoetherian.noetherian m
  have hdouble : m.annihilator.annihilator = m :=
    Ideal.FG.annihilator_annihilator_eq_of_injective hfg
  have hann_ne : m.annihilator ≠ ⊥ := by
    intro hbot
    apply hm.ne_top
    rw [← hdouble, hbot, Submodule.annihilator_bot]
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann_ne
  let K : Ideal R := (Ideal.span ({a} : Set R)).annihilator
  have hmK : m ≤ K := fun x hx ↦ Submodule.mem_annihilator.mpr fun y hy ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    have hax : a * x = 0 := Submodule.mem_annihilator.mp ha_mem x hx
    rw [smul_eq_mul, ← mul_assoc, mul_comm x a, hax, zero_mul]
  have hKne : K ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ K := htop.symm ▸ Submodule.mem_top
    have ha0 := Submodule.mem_annihilator.mp h1 a (Ideal.mem_span_singleton_self a)
    exact ha_ne (by simpa only [smul_eq_mul, one_mul] using ha0)
  have hm_eq : m = K := hm.eq_of_le hKne hmK
  have hann_span : m.annihilator = Ideal.span ({a} : Set R) := by
    rw [hm_eq]
    exact Ideal.annihilator_annihilator_span_singleton_of_injective a
  let φ : R →ₗ[R] R := LinearMap.mulRight R a
  have hker : LinearMap.ker φ = m := by
    rw [hm_eq]
    ext r
    simp only [LinearMap.mem_ker, φ, LinearMap.mulRight_apply, K, Submodule.mem_annihilator,
      Ideal.mem_span_singleton]
    refine ⟨fun hr s hs ↦ ?_, fun hr ↦ hr a dvd_rfl⟩
    obtain ⟨c, rfl⟩ := hs
    rw [smul_eq_mul, ← mul_assoc, hr, zero_mul]
  have hrange : LinearMap.range φ = m.annihilator := by
    rw [hann_span]
    ext y
    simp only [LinearMap.mem_range, φ, LinearMap.mulRight_apply, Ideal.mem_span_singleton]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by rw [← hr, mul_comm]⟩, fun ⟨r, hr⟩ ↦ ⟨r, by rw [hr, mul_comm]⟩⟩
  let e : (R ⧸ m) ≃ₗ[R] m.annihilator :=
    (Submodule.quotEquivOfEq m (LinearMap.ker φ) hker.symm).trans
      ((LinearMap.quotKerEquivRange φ).trans (LinearEquiv.ofEq _ _ hrange))
  exact hcard₁.trans (Nat.card_congr e.symm.toEquiv)

/-- Every nontrivial finite `R`-module `N` contains a nonzero submodule `S ≠ ⊥` isomorphic to
`R ⧸ m` for some maximal ideal `m : Ideal R`. -/
private theorem exists_simple_submodule_iso_quot_maximal {N : Type v} [AddCommGroup N] [Module R N]
    [Finite N] [Nontrivial N] :
    ∃ (S : Submodule R N) (m : Ideal R), S ≠ ⊥ ∧ m.IsMaximal ∧ Nonempty ((R ⧸ m) ≃ₗ[R] S) := by
  classical
  have hex : ∃ k : ℕ, ∃ S : Submodule R N, S ≠ ⊥ ∧ Nat.card S = k :=
    ⟨Nat.card (⊤ : Submodule R N), ⊤, top_ne_bot, rfl⟩
  obtain ⟨S, hSne, hScard⟩ := Nat.find_spec hex
  have hmin : ∀ T : Submodule R N, T ≤ S → T ≠ ⊥ → T = S := fun T hTS hTne ↦
    SetLike.coe_injective ((Set.toFinite (S : Set N)).eq_of_subset_of_card_le hTS
      ((Nat.find_min' hex ⟨T, hTne, rfl⟩).trans_eq' hScard.symm))
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
  let g : R →ₗ[R] N := LinearMap.toSpanSingleton R N x
  have hrange : LinearMap.range g = S := by
    have hspan_le : Submodule.span R ({x} : Set N) ≤ S :=
      (Submodule.span_singleton_le_iff_mem x S).mpr hxS
    have hspan_ne : Submodule.span R ({x} : Set N) ≠ ⊥ := by simp [hx0]
    rw [LinearMap.span_singleton_eq_range R N x] at hspan_le hspan_ne
    exact hmin (LinearMap.range g) hspan_le hspan_ne
  let m : Ideal R := LinearMap.ker g
  have hm : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ hx0 (by simpa [m, g] using h1), fun J r hmJ hrm hrJ ↦ ?_⟩
    have hmap_ne : Submodule.map g J ≠ ⊥ := fun hbot ↦
      hrm ((Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_map_of_mem hrJ))
    have hmap_eq : Submodule.map g J = S :=
      hmin _ (LinearMap.map_le_range.trans hrange.le) hmap_ne
    obtain ⟨s, hsJ, hsx⟩ := Submodule.mem_map.mp (hmap_eq.symm ▸ hxS)
    have h1s : 1 - s ∈ m := by
      rw [LinearMap.mem_ker, map_sub, LinearMap.toSpanSingleton_apply, one_smul, hsx, sub_self]
    simpa only [sub_add_cancel] using J.add_mem (hmJ h1s) hsJ
  exact ⟨S, m, hSne, hm, ⟨(LinearMap.quotKerEquivRange g).trans (LinearEquiv.ofEq _ _ hrange)⟩⟩

/-- **Wood's finite module duality theorem**: over a commutative quasi-Frobenius ring `R`, every
finite `R`-module `M` satisfies `Nat.card (Module.Dual R M) = Nat.card M`. -/
theorem natCard_dual_eq_of_isQuasiFrobenius [Ring.IsQuasiFrobenius R]
    {M : Type v} [AddCommGroup M] [Module R M] [Finite M] :
    Nat.card (Module.Dual R M) = Nat.card M := by
  suffices ∀ (n : ℕ) (N : Type v) [AddCommGroup N] [Module R N] [Finite N],
      Nat.card N = n → Nat.card (Module.Dual R N) = n from
    this (Nat.card M) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N _ _ _ hN
    have hpos : 0 < n := hN ▸ Nat.card_pos
    rcases le_or_gt n 1 with hn1 | hn1
    · have hn_eq : n = 1 := le_antisymm hn1 hpos
      have : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp (by rw [hN, hn_eq])
      have : Unique (Module.Dual R N) := inferInstance
      rw [Nat.card_unique, hn_eq]
    · -- Step 1: Extract a simple nonzero submodule `S ≃ₗ[R] R ⧸ m` for a maximal ideal `m`.
      have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (hN.symm ▸ hn1)
      obtain ⟨S, m, hSne, hm, ⟨eS⟩⟩ := exists_simple_submodule_iso_quot_maximal (R := R) (N := N)
      have hcard_dual_S : Nat.card (Module.Dual R S) = Nat.card S :=
        (Nat.card_congr eS.dualMap.toEquiv).trans
          ((natCard_dual_quotient_maximal m).trans (Nat.card_congr eS.toEquiv))
      -- Step 2: Surjectivity of restriction `N^∨ → S^∨` by self-injectivity of `R`.
      let res : Module.Dual R N →ₗ[R] Module.Dual R S := Dual.transpose S.subtype
      have hres_surj : Function.Surjective res := fun ψ ↦
        (Ring.IsLeftSelfInjective.baer_self (R := R)).extension_property
          S.subtype S.injective_subtype ψ
      have hquot_dual :
          Nat.card (Module.Dual R N ⧸ LinearMap.ker res) = Nat.card (Module.Dual R S) :=
        Nat.card_congr (LinearMap.quotKerEquivOfSurjective res hres_surj).toEquiv
      have hker_dual :
          Nat.card (LinearMap.ker res) = Nat.card (Module.Dual R (N ⧸ S)) :=
        Nat.card_congr (kerTransposeSubtypeEquivDualQuotient S)
      -- Step 3: Apply the induction hypothesis to the strictly smaller quotient `N ⧸ S`.
      have : Finite (N ⧸ S) := Quotient.finite (Submodule.quotientRel S)
      have hmul_N : Nat.card N = Nat.card S * Nat.card (N ⧸ S) :=
        Submodule.card_eq_card_quotient_mul_card S
      have hS_gt1 : 1 < Nat.card S := by
        have : Nontrivial S := S.nontrivial_iff_ne_bot.mpr hSne
        exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      have hQ_lt : Nat.card (N ⧸ S) < n := calc
        Nat.card (N ⧸ S) = 1 * Nat.card (N ⧸ S) := (one_mul _).symm
        _ < Nat.card S * Nat.card (N ⧸ S) := Nat.mul_lt_mul_of_pos_right hS_gt1 Nat.card_pos
        _ = n := hmul_N.symm.trans hN
      have hIH : Nat.card (Module.Dual R (N ⧸ S)) = Nat.card (N ⧸ S) :=
        ih (Nat.card (N ⧸ S)) hQ_lt (N ⧸ S) rfl
      calc
        Nat.card (Module.Dual R N)
            = Nat.card (LinearMap.ker res) *
                Nat.card (Module.Dual R N ⧸ LinearMap.ker res) :=
          Submodule.card_eq_card_quotient_mul_card (LinearMap.ker res)
        _ = Nat.card (N ⧸ S) * Nat.card S := by
          rw [hker_dual, hIH, hquot_dual, hcard_dual_S]
        _ = Nat.card S * Nat.card (N ⧸ S) := mul_comm _ _
        _ = n := hmul_N.symm.trans hN

end QuasiFrobeniusDual

end Module

/-! ### Euclidean code duality over finite commutative quasi-Frobenius rings -/

namespace Submodule

open Matrix

section QuasiFrobeniusCodeDuality

variable {R : Type u} [CommRing R] [Finite R] [Ring.IsQuasiFrobenius R]
  {ι : Type v} [Fintype ι]

/-- Bijection identifying the Euclidean dual `C.euclideanDual` in `ι → R` with the `R`-linear dual
of the quotient module `(ι → R) ⧸ C` via `dotProductEquiv`. -/
private noncomputable def euclideanDualEquivDualQuotient (C : Submodule R (ι → R)) :
    C.euclideanDual ≃ Module.Dual R ((ι → R) ⧸ C) := by
  classical
  let e : (ι → R) ≃ₗ[R] Module.Dual R (ι → R) := dotProductEquiv R ι
  refine
    { toFun := fun y ↦ C.liftQ (e y.1) fun x hx ↦ by
        rw [LinearMap.mem_ker, dotProductEquiv_apply_apply, dotProduct_comm]
        exact mem_euclideanDual.mp y.2 x hx
      invFun := fun φ ↦ ⟨e.symm (φ.comp C.mkQ), mem_euclideanDual.mpr fun x hx ↦ by
        have h := congr($(e.apply_symm_apply (φ.comp C.mkQ)) x)
        rw [dotProductEquiv_apply_apply, dotProduct_comm] at h
        rw [h, LinearMap.comp_apply, mkQ_apply, (Quotient.mk_eq_zero C).mpr hx, map_zero]⟩
      left_inv := fun y ↦ Subtype.ext <| e.injective <| LinearMap.ext fun _ ↦ by
        rw [e.apply_symm_apply]
        rfl
      right_inv := fun φ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := C.mkQ_surjective q
        change C.liftQ (e (e.symm (φ.comp C.mkQ))) _ (Quotient.mk x) = φ (C.mkQ x)
        rw [liftQ_apply, e.apply_symm_apply, LinearMap.comp_apply] }

/-- **Euclidean code cardinality duality over finite commutative quasi-Frobenius rings**: for any
linear code `C : Submodule R (ι → R)`, the cardinalities of `C` and its Euclidean dual multiply to
`|R| ^ |ι|`. -/
theorem natCard_mul_natCard_euclideanDual_of_isQuasiFrobenius (C : Submodule R (ι → R)) :
    Nat.card C * Nat.card C.euclideanDual = Nat.card R ^ Fintype.card ι := by
  have : Finite ((ι → R) ⧸ C) := Quotient.finite (Submodule.quotientRel C)
  have hdual : Nat.card C.euclideanDual = Nat.card ((ι → R) ⧸ C) :=
    (Nat.card_congr (euclideanDualEquivDualQuotient C)).trans
      Module.natCard_dual_eq_of_isQuasiFrobenius
  rw [hdual, ← Submodule.card_eq_card_quotient_mul_card C, Nat.card_pi, Finset.prod_const,
    Finset.card_univ]

/-- **Double-dual involution for Euclidean codes over finite commutative quasi-Frobenius rings**:
taking `Submodule.euclideanDual` twice recovers the original code `C`. -/
theorem euclideanDual_euclideanDual_of_isQuasiFrobenius (C : Submodule R (ι → R)) :
    C.euclideanDual.euclideanDual = C := by
  have hle : C ≤ C.euclideanDual.euclideanDual := le_euclideanDual_comm.mp le_rfl
  have h1 := natCard_mul_natCard_euclideanDual_of_isQuasiFrobenius C
  have h2 := natCard_mul_natCard_euclideanDual_of_isQuasiFrobenius C.euclideanDual
  have hcard : Nat.card C = Nat.card C.euclideanDual.euclideanDual :=
    Nat.mul_right_cancel Nat.card_pos (h1.trans (h2.symm.trans (mul_comm _ _)))
  exact SetLike.coe_injective ((Set.toFinite _).eq_of_subset_of_card_le hle hcard.symm.le).symm

/-- Over a finite commutative quasi-Frobenius ring, `Submodule.euclideanDual` is injective on
linear codes in `ι → R`. -/
theorem euclideanDual_injective_of_isQuasiFrobenius :
    Function.Injective (Submodule.euclideanDual (R := R) (ι := ι)) := fun _ _ h ↦ by
  simpa only [euclideanDual_euclideanDual_of_isQuasiFrobenius] using congrArg euclideanDual h

/-- Over a finite commutative quasi-Frobenius ring, `Submodule.euclideanDual` reverses code
inclusions as an equivalence. -/
theorem euclideanDual_le_euclideanDual_iff_of_isQuasiFrobenius {C D : Submodule R (ι → R)} :
    C.euclideanDual ≤ D.euclideanDual ↔ D ≤ C :=
  ⟨fun h ↦ by
    simpa only [euclideanDual_euclideanDual_of_isQuasiFrobenius] using euclideanDual_antitone h,
   fun h ↦ euclideanDual_antitone h⟩

/-- Over a finite commutative quasi-Frobenius ring, the Euclidean dual of the intersection of two
codes equals the sum of their Euclidean duals. -/
theorem euclideanDual_inf_of_isQuasiFrobenius (C D : Submodule R (ι → R)) :
    (C ⊓ D).euclideanDual = C.euclideanDual ⊔ D.euclideanDual := by
  apply euclideanDual_injective_of_isQuasiFrobenius
  simp only [euclideanDual_euclideanDual_of_isQuasiFrobenius, euclideanDual_sup]

/-- Over a finite commutative quasi-Frobenius ring, the Euclidean double dual of any single-word
span equals that span. -/
theorem euclideanDual_euclideanDual_span_singleton (v : ι → R) :
    (Submodule.span R {v}).euclideanDual.euclideanDual = Submodule.span R {v} :=
  euclideanDual_euclideanDual_of_isQuasiFrobenius (Submodule.span R {v})

/-- Over a finite commutative quasi-Frobenius ring, any Euclidean self-dual code `C` in `ι → R`
satisfies `Nat.card C ^ 2 = Nat.card R ^ Fintype.card ι`. -/
theorem IsSelfDual.natCard_sq_eq_of_isQuasiFrobenius
    {C : Submodule R (ι → R)} (hC : C.IsSelfDual) :
    Nat.card C ^ 2 = Nat.card R ^ Fintype.card ι := by
  rw [sq]
  have h := natCard_mul_natCard_euclideanDual_of_isQuasiFrobenius C
  rwa [hC.euclideanDual_eq] at h

end QuasiFrobeniusCodeDuality

section FintypeCard

/-- `Fintype.card` form of
`Submodule.natCard_mul_natCard_euclideanDual_of_isQuasiFrobenius`. -/
theorem card_mul_card_euclideanDual_of_isQuasiFrobenius
    {R : Type u} [CommRing R] [Fintype R] [Ring.IsQuasiFrobenius R]
    {ι : Type v} [Fintype ι] (C : Submodule R (ι → R)) [Fintype C] [Fintype C.euclideanDual] :
    Fintype.card C * Fintype.card C.euclideanDual = Fintype.card R ^ Fintype.card ι := by
  simpa only [Nat.card_eq_fintype_card] using
    natCard_mul_natCard_euclideanDual_of_isQuasiFrobenius C

end FintypeCard

section ZModFourBenchmark

/-- Non-field benchmark over the quasi-Frobenius ring `ZMod 4`: the zero-divisor code
`C = span {![2, 0]}` in `Fin 2 → ZMod 4` is not free, yet satisfies `Nat.card C = 2`,
`Nat.card C.euclideanDual = 8`, `Nat.card C * Nat.card C.euclideanDual = 16`, and
`C.euclideanDual.euclideanDual = C`. -/
theorem euclideanDual_span_two_zero_zmod_four :
    let C : Submodule (ZMod 4) (Fin 2 → ZMod 4) := Submodule.span (ZMod 4) {![2, 0]}
    Nat.card C = 2 ∧
      Nat.card C.euclideanDual = 8 ∧
      Nat.card C * Nat.card C.euclideanDual = 16 ∧
      C.euclideanDual.euclideanDual = C := by
  dsimp only
  set v : Fin 2 → ZMod 4 := ![2, 0]
  set C : Submodule (ZMod 4) (Fin 2 → ZMod 4) := Submodule.span (ZMod 4) {v}
  have hv0 : v ≠ 0 := fun h ↦ absurd (congrFun h 0) (by decide)
  have hC_set : (C : Set (Fin 2 → ZMod 4)) = {0, v} := by
    ext x
    simp only [C, SetLike.mem_coe, mem_span_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ hx.elim (fun h ↦ ⟨0, h ▸ zero_smul _ _⟩) (fun h ↦ ⟨1, h ▸ one_smul _ _⟩)⟩
    rintro ⟨r, rfl⟩
    revert r
    decide
  have hcardC : Nat.card C = 2 := by
    change Nat.card (C : Set (Fin 2 → ZMod 4)) = 2
    rw [Nat.card_coe_set_eq, hC_set, Set.ncard_pair hv0.symm]
  have hprod : Nat.card C * Nat.card C.euclideanDual = 16 := by
    simpa [Nat.card_zmod] using natCard_mul_natCard_euclideanDual_of_isQuasiFrobenius C
  have hcardDual : Nat.card C.euclideanDual = 8 := by
    have h2 := hprod
    rw [hcardC] at h2
    exact Nat.mul_left_cancel Nat.zero_lt_two h2
  exact ⟨hcardC, hcardDual, hprod, euclideanDual_euclideanDual_of_isQuasiFrobenius C⟩

end ZModFourBenchmark

end Submodule

/-! ### McCoy determinantal matrix rank and residue-field rank over local rings -/

namespace Matrix

section McCoyRank

variable {R : Type u} [CommRing R] {ρ : Type v} {ι : Type w}

/-- Set of sizes `t : ℕ` for which `G` admits an invertible `t × t` submatrix determinant. -/
private def mcCoyMinorSizes (G : Matrix ρ ι R) : Set ℕ :=
  {t : ℕ | ∃ (r : Fin t ↪ ρ) (c : Fin t ↪ ι), IsUnit (G.submatrix r c).det}

private theorem zero_mem_mcCoyMinorSizes (G : Matrix ρ ι R) : 0 ∈ mcCoyMinorSizes G :=
  ⟨Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty, by simp⟩

private theorem mcCoyMinorSizes_nonempty (G : Matrix ρ ι R) : (mcCoyMinorSizes G).Nonempty :=
  ⟨0, zero_mem_mcCoyMinorSizes G⟩

private theorem bddAbove_mcCoyMinorSizes_left [Finite ρ] (G : Matrix ρ ι R) :
    BddAbove (mcCoyMinorSizes G) :=
  ⟨Nat.card ρ, fun _ ⟨r, _, _⟩ ↦ by
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective r r.injective⟩

/-- The **McCoy rank** (determinantal unit-minor rank) of a matrix `G : Matrix ρ ι R` over a
commutative ring `R`: the supremum of all `t : ℕ` for which `G` possesses a `t × t` submatrix with
unit determinant in `R`. -/
noncomputable def mcCoyRank (G : Matrix ρ ι R) : ℕ :=
  sSup {t : ℕ | ∃ (r : Fin t ↪ ρ) (c : Fin t ↪ ι), IsUnit (G.submatrix r c).det}

/-- Definitional expansion of `Matrix.mcCoyRank`. -/
theorem mcCoyRank_def (G : Matrix ρ ι R) :
    G.mcCoyRank =
      sSup {t : ℕ | ∃ (r : Fin t ↪ ρ) (c : Fin t ↪ ι), IsUnit (G.submatrix r c).det} := by
  rfl

/-- The McCoy rank of a matrix with finitely many rows is at most `Nat.card ρ`. -/
theorem mcCoyRank_le_natCard_left [Finite ρ] (G : Matrix ρ ι R) :
    G.mcCoyRank ≤ Nat.card ρ :=
  csSup_le (mcCoyMinorSizes_nonempty G) fun _ ⟨r, _, _⟩ ↦ by
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective r r.injective

/-- The McCoy rank of a matrix with finitely many columns is at most `Nat.card ι`. -/
theorem mcCoyRank_le_natCard_right [Finite ι] (G : Matrix ρ ι R) :
    G.mcCoyRank ≤ Nat.card ι :=
  csSup_le (mcCoyMinorSizes_nonempty G) fun _ ⟨_, c, _⟩ ↦ by
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective c c.injective

/-- `Fintype.card` row bound for `Matrix.mcCoyRank`. -/
theorem mcCoyRank_le_card_left [Fintype ρ] (G : Matrix ρ ι R) :
    G.mcCoyRank ≤ Fintype.card ρ := by
  simpa only [Nat.card_eq_fintype_card] using mcCoyRank_le_natCard_left G

/-- `Fintype.card` column bound for `Matrix.mcCoyRank`. -/
theorem mcCoyRank_le_card_right [Fintype ι] (G : Matrix ρ ι R) :
    G.mcCoyRank ≤ Fintype.card ι := by
  simpa only [Nat.card_eq_fintype_card] using mcCoyRank_le_natCard_right G

/-- Any `t × t` submatrix of `G` with unit determinant witnesses `t ≤ G.mcCoyRank` when
`[Finite ρ]`. -/
theorem le_mcCoyRank_of_isUnit_det_submatrix [Finite ρ] {G : Matrix ρ ι R} {t : ℕ}
    (r : Fin t ↪ ρ) (c : Fin t ↪ ι) (h : IsUnit (G.submatrix r c).det) :
    t ≤ G.mcCoyRank :=
  le_csSup (bddAbove_mcCoyMinorSizes_left G) ⟨r, c, h⟩

/-- When `[Finite ρ]`, `G.mcCoyRank` is attained by an explicit `G.mcCoyRank × G.mcCoyRank`
submatrix of `G` with unit determinant. -/
theorem exists_isUnit_det_submatrix_mcCoyRank [Finite ρ] (G : Matrix ρ ι R) :
    ∃ (r : Fin G.mcCoyRank ↪ ρ) (c : Fin G.mcCoyRank ↪ ι),
      IsUnit (G.submatrix r c).det :=
  Nat.sSup_mem (mcCoyMinorSizes_nonempty G) (bddAbove_mcCoyMinorSizes_left G)

/-- Over a nontrivial commutative ring, the zero matrix has McCoy rank `0`. -/
@[simp]
theorem mcCoyRank_zero [Nontrivial R] : (0 : Matrix ρ ι R).mcCoyRank = 0 := by
  refine Nat.eq_zero_of_le_zero <| csSup_le (mcCoyMinorSizes_nonempty 0) ?_
  rintro (_ | t) ⟨r, c, h⟩
  · exact le_rfl
  · have : Nonempty (Fin (t + 1)) := ⟨0⟩
    have h0 : (0 : Matrix ρ ι R).submatrix r c = 0 := rfl
    rw [h0, det_zero] at h
    exact False.elim (not_isUnit_zero h)

/-- Transposing a matrix preserves its McCoy rank. -/
@[simp]
theorem mcCoyRank_transpose (G : Matrix ρ ι R) : Gᵀ.mcCoyRank = G.mcCoyRank := by
  rw [mcCoyRank_def, mcCoyRank_def]
  congr 1
  ext t
  refine ⟨fun ⟨r, c, h⟩ ↦ ⟨c, r, ?_⟩, fun ⟨r, c, h⟩ ↦ ⟨c, r, ?_⟩⟩
  · have hsub : Gᵀ.submatrix r c = (G.submatrix c r)ᵀ := rfl
    rwa [hsub, det_transpose] at h
  · have hsub : Gᵀ.submatrix c r = (G.submatrix r c)ᵀ := rfl
    rw [hsub, det_transpose]
    exact h

/-- Reindexing rows and columns along equivalences preserves `Matrix.mcCoyRank`. -/
@[simp]
theorem mcCoyRank_submatrix_equiv {ρ' ι' : Type*} (G : Matrix ρ ι R)
    (er : ρ' ≃ ρ) (ec : ι' ≃ ι) :
    (G.submatrix er ec).mcCoyRank = G.mcCoyRank := by
  rw [mcCoyRank_def, mcCoyRank_def]
  congr 1
  ext t
  refine ⟨fun ⟨r, c, h⟩ ↦ ⟨r.trans er.toEmbedding, c.trans ec.toEmbedding, ?_⟩,
    fun ⟨r, c, h⟩ ↦ ⟨r.trans er.symm.toEmbedding, c.trans ec.symm.toEmbedding, ?_⟩⟩
  · rwa [submatrix_submatrix] at h
  · have hsub :
        (G.submatrix er ec).submatrix (r.trans er.symm.toEmbedding) (c.trans ec.symm.toEmbedding) =
          G.submatrix r c := by
      ext i j
      simp
    rwa [hsub]

/-- A finite square matrix `G : Matrix ρ ρ R` has `G.mcCoyRank = Fintype.card ρ` if and only if
`G.det` is a unit in `R`. -/
theorem mcCoyRank_eq_card_iff_isUnit_det [Fintype ρ] [DecidableEq ρ] (G : Matrix ρ ρ R) :
    G.mcCoyRank = Fintype.card ρ ↔ IsUnit G.det := by
  constructor
  · intro hrank
    obtain ⟨r, c, hu⟩ := exists_isUnit_det_submatrix_mcCoyRank G
    have hcard : Fintype.card (Fin G.mcCoyRank) = Fintype.card ρ := by
      rw [Fintype.card_fin, hrank]
    let er : Fin G.mcCoyRank ≃ ρ :=
      Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨r.injective, hcard⟩)
    let ec : Fin G.mcCoyRank ≃ ρ :=
      Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, hcard⟩)
    let σ : Equiv.Perm ρ := er.symm.trans ec
    have hsub : G.submatrix r c = (G.submatrix id σ).submatrix er er := by
      ext i j
      simp [er, ec, σ]
    rw [hsub, det_submatrix_equiv_self er, det_permute'] at hu
    exact (((Units.isUnit (Equiv.Perm.sign σ)).map (Int.castRingHom R)).mul_left_iff).mp hu
  · intro hdet
    refine le_antisymm (mcCoyRank_le_card_left G) ?_
    let e : Fin (Fintype.card ρ) ≃ ρ := (Fintype.equivFin ρ).symm
    refine le_mcCoyRank_of_isUnit_det_submatrix e.toEmbedding e.toEmbedding ?_
    change IsUnit (G.submatrix e e).det
    rwa [det_submatrix_equiv_self e]

/-- The identity matrix on a finite index type `ρ` has McCoy rank `Fintype.card ρ`. -/
@[simp]
theorem mcCoyRank_one [Fintype ρ] [DecidableEq ρ] :
    (1 : Matrix ρ ρ R).mcCoyRank = Fintype.card ρ :=
  (mcCoyRank_eq_card_iff_isUnit_det 1).mpr (by simp)

/-- Mapping a matrix along a unit-reflecting ring homomorphism `π : R →+* S` preserves
`Matrix.mcCoyRank`. -/
theorem mcCoyRank_map_of_isUnit_iff {S : Type*} [CommRing S] (G : Matrix ρ ι R) (π : R →+* S)
    (hπ : ∀ x : R, IsUnit x ↔ IsUnit (π x)) :
    (G.map π).mcCoyRank = G.mcCoyRank := by
  rw [mcCoyRank_def, mcCoyRank_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hπ]

/-- Over a field `F`, `Matrix.mcCoyRank` coincides with `Matrix.rank` for every matrix with
finitely many rows and a `Fintype` column index. -/
@[simp]
theorem mcCoyRank_eq_rank {F : Type u} [Field F] [Finite ρ] [Fintype ι] (A : Matrix ρ ι F) :
    A.mcCoyRank = A.rank := by
  have hset : mcCoyMinorSizes A = Set.Iic A.rank := by
    ext t
    simp only [mcCoyMinorSizes, Set.mem_ofPred_eq, isUnit_iff_ne_zero, Set.mem_Iic,
      le_rank_iff_exists_det_submatrix_ne_zero]
  change sSup (mcCoyMinorSizes A) = A.rank
  rw [hset, csSup_Iic]

/-- **McCoy rank via unit-reflecting field homomorphisms**: for any ring homomorphism
`π : R →+* F` into a field `F` such that `IsUnit x ↔ π x ≠ 0` for all `x : R` (such as the
residue map of a local ring or the constant-coefficient projection of a Galois ring),
`G.mcCoyRank = (G.map π).rank`. -/
theorem mcCoyRank_eq_rank_map_of_isUnit_iff {F : Type*} [Field F] [Finite ρ] [Fintype ι]
    (G : Matrix ρ ι R) (π : R →+* F) (hπ : ∀ x : R, IsUnit x ↔ π x ≠ 0) :
    G.mcCoyRank = (G.map π).rank := by
  rw [← mcCoyRank_eq_rank (G.map π)]
  symm
  exact mcCoyRank_map_of_isUnit_iff G π fun x ↦ (hπ x).trans isUnit_iff_ne_zero.symm

/-- **McCoy rank over local rings equals residue-field rank**: for any matrix `G : Matrix ρ ι R`
over a commutative local ring `R` with `[Finite ρ]` and `[Fintype ι]`, `G.mcCoyRank` equals the
rank of `G.map (IsLocalRing.residue R)` over `IsLocalRing.ResidueField R`. -/
theorem mcCoyRank_eq_rank_map_residue [IsLocalRing R] [Finite ρ] [Fintype ι] (G : Matrix ρ ι R) :
    G.mcCoyRank = (G.map (IsLocalRing.residue R)).rank :=
  mcCoyRank_eq_rank_map_of_isUnit_iff G (IsLocalRing.residue R) fun x ↦ by
    rw [← IsLocalRing.notMem_maximalIdeal, ne_eq, IsLocalRing.residue_eq_zero_iff]

/-- Concrete benchmark on `ZMod 4`: the diagonal matrix `diag(2, 1)` over `ZMod 4` has McCoy rank
`1`, since its `(1, 1)` entry `1` is a unit whereas its `2 × 2` determinant `2` is a zero
divisor. -/
theorem mcCoyRank_two_zero_zero_one_zmod_four :
    (Matrix.of ![![(2 : ZMod 4), 0], ![0, 1]]).mcCoyRank = 1 := by
  set G : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.of ![![(2 : ZMod 4), 0], ![0, 1]]
  have hle : G.mcCoyRank ≤ 2 := by simpa only [Fintype.card_fin] using mcCoyRank_le_card_left G
  have hge : 1 ≤ G.mcCoyRank := by
    let e : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    refine le_mcCoyRank_of_isUnit_det_submatrix e e ?_
    rw [det_fin_one]
    exact isUnit_one
  have hne : G.mcCoyRank ≠ 2 := fun h2 ↦ by
    have hdet : IsUnit G.det := (mcCoyRank_eq_card_iff_isUnit_det G).mp h2
    rw [det_fin_two] at hdet
    exact (by decide : ¬IsUnit ((2 : ZMod 4) * 1 - 0 * 0)) hdet
  omega

end McCoyRank

end Matrix
