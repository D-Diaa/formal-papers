/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MvPolynomial.ApolarBorderCactus

import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Multivariate Catalecticant Maps, Coordinate Matrices, and Rank Lower Bounds

For multivariate polynomials `F : MvPolynomial σ R` over a commutative ring `R` and degrees
`u, d : ℕ`, this module develops the multivariate catalecticant linear operator
`PaperLib.MvPolynomial.catalecticantLinearMap`, its kernel-annihilator identification and
rank–nullity theorem, its coordinate matrix `PaperLib.MvPolynomial.mvCatalecticantMatrix` with
respect to the lexicographically ordered Veronese monomial bases (`TauCeti.veroneseExponent`), the
specialization to the middle catalecticant `Cat(2, 2, 4)` of quaternary quartics, the catalecticant
lower bound on cactus rank and Waring rank over characteristic-zero fields, and concrete rational
witnesses, proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.MvPolynomial.catalecticantLinearMap`: the multivariate catalecticant linear map
  `S_{d - u} →ₗ[R] S_u` sending `g` to the degree-`u` homogeneous component of `diffOp g F`.
- `PaperLib.MvPolynomial.kerCatalecticantLinearMapEquivInf`: canonical `R`-linear equivalence
  between `LinearMap.ker (catalecticantLinearMap F u d)` and `(F^⊥) ⊓ S_{d - u}`.
- `PaperLib.MvPolynomial.homogeneousBasis`: canonical monomial `R`-basis of
  `homogeneousSubmodule (Fin N) R m` indexed by `Fin (TauCeti.veroneseDim N m)`.
- `PaperLib.MvPolynomial.mvCatalecticantMatrix`: coordinate catalecticant matrix representing
  `catalecticantLinearMap F u d` in the Veronese monomial bases.

## Main results

- `PaperLib.MvPolynomial.diffOp_mem_homogeneousSubmodule`,
  `PaperLib.MvPolynomial.ker_catalecticantLinearMap_eq_comap`,
  `PaperLib.MvPolynomial.ker_catalecticantLinearMap_eq_inf`,
  `PaperLib.MvPolynomial.finrank_homogeneousSubmodule_eq_rank_catalecticant_add`: kernel-annihilator
  identification and catalecticant rank–nullity theorem.
- `PaperLib.MvPolynomial.finrank_homogeneousSubmodule_fin`,
  `PaperLib.MvPolynomial.veroneseDim_succ_eq_choose`,
  `PaperLib.MvPolynomial.toMatrix_catalecticantLinearMap`,
  `PaperLib.MvPolynomial.rank_mvCatalecticantMatrix_eq_finrank_range`,
  `PaperLib.MvPolynomial.finrank_range_catalecticant_two_two_four_add`,
  `PaperLib.MvPolynomial.rank_mvCatalecticantMatrix_two_two_four_add`: Veronese dimension identity,
  coordinate matrix representation, matrix-rank equality, and `Cat(2, 2, 4)` specialization.
- `PaperLib.MvPolynomial.hilbertFun_mono_of_isSaturated`,
  `PaperLib.MvPolynomial.hilbertFun_le_of_isZeroDimSatIdeal`,
  `PaperLib.MvPolynomial.finrank_range_catalecticant_le_of_isZeroDimSatIdeal`,
  `PaperLib.MvPolynomial.finrank_range_catalecticant_le_cactusRank`,
  `PaperLib.MvPolynomial.finrank_range_catalecticant_le_waringRank`,
  `PaperLib.MvPolynomial.rank_mvCatalecticantMatrix_le_cactusRank`,
  `PaperLib.MvPolynomial.rank_mvCatalecticantMatrix_le_waringRank`: Hilbert function monotonicity
  for saturated ideals and Sylvester–Macaulay catalecticant lower bounds on cactus rank and Waring
  rank in characteristic zero.
- `PaperLib.MvPolynomial.finrank_range_catalecticant_fermatQuartic_rat`,
  `PaperLib.MvPolynomial.finrank_apolarAnnihilator_two_fermatQuartic_rat`,
  `PaperLib.MvPolynomial.rank_mvCatalecticantMatrix_fermatQuartic_rat`,
  `PaperLib.MvPolynomial.finrank_range_catalecticant_X_zero_pow_four_rat`,
  `PaperLib.MvPolynomial.finrank_apolarAnnihilator_two_X_zero_pow_four_rat`,
  `PaperLib.MvPolynomial.rank_mvCatalecticantMatrix_X_zero_pow_four_rat`: concrete rational
  witnesses for `X₀⁴ + X₁⁴ + X₂⁴ + X₃⁴` (rank `4`, nullity `6`) and `X₀⁴` (rank `1`, nullity `9`).

## References

- A. Iarrobino and V. Kanev, *Power Sums, Gorenstein Algebras, and Determinantal Loci*, Lecture
  Notes in Mathematics, vol. 1721, Springer, Berlin, 1999, doi:10.1007/bfb0093426.
- J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics, vol. 128,
  American Mathematical Society, Providence, RI, 2012, doi:10.1090/gsm/128.
- W. Buczyńska and J. Buczyński, *Secant varieties to high degree Veronese reembeddings,
  catalecticant matrices and smoothable Gorenstein schemes*, J. Algebraic Geom. 23 (2014), 63–90,
  doi:10.1090/s1056-3911-2013-00595-0.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. The Multivariate Catalecticant Linear Map and Rank–Nullity -/

section CatalecticantLinearMap

variable {σ R : Type*} [CommRing R]

/-- For a degree-`d` homogeneous polynomial `F` and `u ≤ d`, applying `diffOp g` for a homogeneous
polynomial `g` of degree `d - u` yields a homogeneous polynomial of degree `u`. -/
theorem diffOp_mem_homogeneousSubmodule {F : MvPolynomial σ R} {u d : ℕ}
    (hF : F ∈ homogeneousSubmodule σ R d) (hud : u ≤ d)
    (g : homogeneousSubmodule σ R (d - u)) :
    diffOp g.1 F ∈ homogeneousSubmodule σ R u := by
  have hhom := isHomogeneous_diffOp ((mem_homogeneousSubmodule (d - u) g.1).mp g.2)
    ((mem_homogeneousSubmodule d F).mp hF) (Nat.sub_le d u)
  rw [Nat.sub_sub_self hud] at hhom
  exact (mem_homogeneousSubmodule u _).mpr hhom

/-- The multivariate catalecticant linear map `S_{d - u} →ₗ[R] S_u` associated to `F`,
sending `g` to the degree-`u` homogeneous component of `diffOp g F` (which equals `diffOp g F`
whenever `F ∈ S_d` and `u ≤ d`). -/
@[expose] noncomputable def catalecticantLinearMap (F : MvPolynomial σ R) (u d : ℕ) :
    homogeneousSubmodule σ R (d - u) →ₗ[R] homogeneousSubmodule σ R u where
  toFun g := ⟨homogeneousComponent u (diffOp g.1 F), homogeneousComponent_mem u _⟩
  map_add' g₁ g₂ := Subtype.ext (by simp)
  map_smul' r g := Subtype.ext (by simp)

/-- Underlying polynomial of `catalecticantLinearMap F u d g`. -/
theorem coe_catalecticantLinearMap_apply (F : MvPolynomial σ R) (u d : ℕ)
    (g : homogeneousSubmodule σ R (d - u)) :
    (catalecticantLinearMap F u d g : MvPolynomial σ R) =
      homogeneousComponent u (diffOp g.1 F) := rfl

/-- Evaluation of `catalecticantLinearMap F u d` when `F ∈ homogeneousSubmodule σ R d` and
`u ≤ d`. -/
@[simp, grind =]
theorem catalecticantLinearMap_apply {F : MvPolynomial σ R} {u d : ℕ}
    (hF : F ∈ homogeneousSubmodule σ R d) (hud : u ≤ d)
    (g : homogeneousSubmodule σ R (d - u)) :
    catalecticantLinearMap F u d g =
      ⟨diffOp g.1 F, diffOp_mem_homogeneousSubmodule hF hud g⟩ := by
  ext1
  rw [coe_catalecticantLinearMap_apply]
  exact homogeneousComponent_eq_self
    ((mem_homogeneousSubmodule u _).mp (diffOp_mem_homogeneousSubmodule hF hud g))

/-- When `F ∈ homogeneousSubmodule σ R d` and `u ≤ d`, the kernel of `catalecticantLinearMap F u d`
equals the comap of `(apolarAnnihilator F).restrictScalars R` along the subtype inclusion of
`homogeneousSubmodule σ R (d - u)`. -/
theorem ker_catalecticantLinearMap_eq_comap {F : MvPolynomial σ R} {u d : ℕ}
    (hF : F ∈ homogeneousSubmodule σ R d) (hud : u ≤ d) :
    LinearMap.ker (catalecticantLinearMap F u d) =
      ((apolarAnnihilator F).restrictScalars R).comap
        (homogeneousSubmodule σ R (d - u)).subtype := by
  ext g
  rw [LinearMap.mem_ker, catalecticantLinearMap_apply hF hud g, Subtype.ext_iff,
    Submodule.coe_zero, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.restrictScalars_mem, mem_apolarAnnihilator_iff]

/-- When `F ∈ homogeneousSubmodule σ R d` and `u ≤ d`, the embedded kernel of
`catalecticantLinearMap F u d` equals
`(apolarAnnihilator F).restrictScalars R ⊓ homogeneousSubmodule σ R (d - u)`. -/
theorem ker_catalecticantLinearMap_eq_inf {F : MvPolynomial σ R} {u d : ℕ}
    (hF : F ∈ homogeneousSubmodule σ R d) (hud : u ≤ d) :
    (LinearMap.ker (catalecticantLinearMap F u d)).map
        (homogeneousSubmodule σ R (d - u)).subtype =
      (apolarAnnihilator F).restrictScalars R ⊓ homogeneousSubmodule σ R (d - u) := by
  ext g
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
    Submodule.mem_inf, Submodule.restrictScalars_mem, mem_apolarAnnihilator_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf_hom, hf_ker, rfl⟩
    have hf_eq : diffOp f F = 0 := by
      have := congrArg Subtype.val hf_ker
      simpa [catalecticantLinearMap_apply hF hud ⟨f, hf_hom⟩] using this
    exact ⟨hf_eq, hf_hom⟩
  · rintro ⟨hg_ap, hg_hom⟩
    refine ⟨g, hg_hom, ?_, rfl⟩
    ext1
    simpa [catalecticantLinearMap_apply hF hud ⟨g, hg_hom⟩] using hg_ap

/-- Canonical `R`-linear equivalence between `LinearMap.ker (catalecticantLinearMap F u d)` and
`(apolarAnnihilator F).restrictScalars R ⊓ homogeneousSubmodule σ R (d - u)`. -/
@[expose] noncomputable def kerCatalecticantLinearMapEquivInf {F : MvPolynomial σ R} {u d : ℕ}
    (hF : F ∈ homogeneousSubmodule σ R d) (hud : u ≤ d) :
    LinearMap.ker (catalecticantLinearMap F u d) ≃ₗ[R]
      ↥((apolarAnnihilator F).restrictScalars R ⊓ homogeneousSubmodule σ R (d - u)) :=
  (Submodule.equivMapOfInjective (homogeneousSubmodule σ R (d - u)).subtype
    (Submodule.subtype_injective _) (LinearMap.ker (catalecticantLinearMap F u d))).trans
    (LinearEquiv.ofEq _ _ (ker_catalecticantLinearMap_eq_inf hF hud))

/-- Underlying polynomial of `kerCatalecticantLinearMapEquivInf hF hud g`. -/
theorem coe_kerCatalecticantLinearMapEquivInf_apply {F : MvPolynomial σ R} {u d : ℕ}
    (hF : F ∈ homogeneousSubmodule σ R d) (hud : u ≤ d)
    (g : LinearMap.ker (catalecticantLinearMap F u d)) :
    (kerCatalecticantLinearMapEquivInf hF hud g : MvPolynomial σ R) = g.1.1 := rfl

/-- **Catalecticant Rank–Nullity Formula**: over a field `K` with `[Finite σ]`, for any
`F ∈ homogeneousSubmodule σ K d` and `u ≤ d`,
`finrank K S_{d - u} = finrank K (range (catalecticantLinearMap F u d)) +
finrank K ((F^⊥) ⊓ S_{d - u})`. -/
theorem finrank_homogeneousSubmodule_eq_rank_catalecticant_add {K : Type*} [Field K] [Finite σ]
    {F : MvPolynomial σ K} {u d : ℕ} (hF : F ∈ homogeneousSubmodule σ K d) (hud : u ≤ d) :
    Module.finrank K (homogeneousSubmodule σ K (d - u)) =
      Module.finrank K (LinearMap.range (catalecticantLinearMap F u d)) +
        Module.finrank K
          ↥((apolarAnnihilator F).restrictScalars K ⊓ homogeneousSubmodule σ K (d - u)) := by
  have hfin : Module.Finite K (homogeneousSubmodule σ K (d - u)) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ K (d - u))
  have hrn := (catalecticantLinearMap F u d).finrank_range_add_finrank_ker
  rw [(kerCatalecticantLinearMapEquivInf hF hud).finrank_eq] at hrn
  exact hrn.symm

end CatalecticantLinearMap

/-! ### 2. Monomial Bases and the Coordinate Catalecticant Matrix -/

section CoordinateMatrix

private noncomputable def veroneseExp (N m : ℕ) (k : Fin (TauCeti.veroneseDim N m)) :
    Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N m k)

private lemma veroneseExp_degree (N m : ℕ) (k : Fin (TauCeti.veroneseDim N m)) :
    (veroneseExp N m k).degree = m := by
  rw [Finsupp.degree_eq_sum]
  simp [veroneseExp, TauCeti.sum_veroneseExponent (N := N) m k]

private lemma veroneseExp_injective (N m : ℕ) : Function.Injective (veroneseExp N m) :=
  Finsupp.equivFunOnFinite.symm.injective.comp (TauCeti.veroneseExponent_injective m)

/-- The canonical monomial `R`-basis of `homogeneousSubmodule (Fin N) R m` indexed by
`Fin (TauCeti.veroneseDim N m)` via `TauCeti.veroneseExponent N m`. -/
@[expose] noncomputable def homogeneousBasis (N m : ℕ) (R : Type*) [CommRing R] :
    Module.Basis (Fin (TauCeti.veroneseDim N m)) R (homogeneousSubmodule (Fin N) R m) :=
  Module.Basis.mk
    (v := fun k ↦
      ⟨monomial (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N m k)) 1,
        (mem_homogeneousSubmodule m _).mpr
          (isHomogeneous_monomial 1 (by
            rw [Finsupp.degree_eq_sum]
            simp [TauCeti.sum_veroneseExponent (N := N) m k]))⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hpoly : (∑ j : Fin (TauCeti.veroneseDim N m),
          monomial (veroneseExp N m j) (c j)) = 0 := by
        have hval := congrArg Subtype.val hc
        simpa [veroneseExp, Submodule.coe_sum, SetLike.val_smul, smul_monomial] using hval
      have hcoeff := congrArg
        (fun p : MvPolynomial (Fin N) R ↦ p.coeff (veroneseExp N m k)) hpoly
      rw [coeff_sum, Finset.sum_eq_single k] at hcoeff
      · simpa using hcoeff
      · intro j _ hjk
        simp [coeff_monomial, (veroneseExp_injective N m).ne hjk]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k)))
    (by
      rintro ⟨f, hf⟩ -
      have hf_hom : f.IsHomogeneous m := (mem_homogeneousSubmodule m f).mp hf
      have hsum : (⟨f, hf⟩ : homogeneousSubmodule (Fin N) R m) =
          ∑ β ∈ f.support.attach, f.coeff β.1 •
            ⟨monomial β.1 1, (mem_homogeneousSubmodule m _).mpr
              (isHomogeneous_monomial 1 (by
                rw [Finsupp.degree_eq_weight_one]
                exact hf_hom (mem_support_iff.mp β.2)))⟩ := by
        ext1
        rw [Submodule.coe_sum]
        simp_rw [SetLike.val_smul, smul_monomial, smul_eq_mul, mul_one]
        conv_lhs => rw [f.as_sum]
        exact (Finset.sum_attach f.support (fun β ↦ monomial β (f.coeff β))).symm
      rw [hsum]
      refine Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ ?_
      have hdeg : ∑ i : Fin N, (Finsupp.equivFunOnFinite β.1) i = m := by
        simpa [Finsupp.degree_eq_sum] using
          (by rw [Finsupp.degree_eq_weight_one]; exact hf_hom (mem_support_iff.mp β.2) :
            β.1.degree = m)
      let k := (TauCeti.veroneseExponentEquiv N m).symm ⟨Finsupp.equivFunOnFinite β.1, hdeg⟩
      refine Submodule.subset_span ⟨k, Subtype.ext ?_⟩
      simp [k])

/-- Evaluation of `homogeneousBasis N m R` on an index `k`. -/
@[simp, grind =]
theorem homogeneousBasis_apply (N m : ℕ) (R : Type*) [CommRing R]
    (k : Fin (TauCeti.veroneseDim N m)) :
    (homogeneousBasis N m R k : MvPolynomial (Fin N) R) =
      monomial (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N m k)) (1 : R) := by
  simp [homogeneousBasis]

/-- Coordinate extraction for `homogeneousBasis N m R` returns the corresponding polynomial
coefficient. -/
@[simp, grind =]
theorem homogeneousBasis_repr_apply (N m : ℕ) (R : Type*) [CommRing R]
    (g : homogeneousSubmodule (Fin N) R m) (k : Fin (TauCeti.veroneseDim N m)) :
    (homogeneousBasis N m R).repr g k =
      g.1.coeff (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N m k)) := by
  have hrepr : g = ∑ j : Fin (TauCeti.veroneseDim N m),
      (homogeneousBasis N m R).repr g j • homogeneousBasis N m R j := by
    simp
  have hval := congrArg (fun x : homogeneousSubmodule (Fin N) R m ↦
    x.1.coeff (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N m k))) hrepr
  simp only [Submodule.coe_sum, SetLike.val_smul, homogeneousBasis_apply, smul_monomial,
    smul_eq_mul, mul_one, coeff_sum, coeff_monomial] at hval
  rw [Finset.sum_eq_single k] at hval
  · simpa using hval.symm
  · intro j _ hjk
    have hinj : (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N m j) : Fin N →₀ ℕ) ≠
        Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N m k) :=
      (veroneseExp_injective N m).ne hjk
    simp [hinj]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Over any field `K`, `Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K m)` equals
`TauCeti.veroneseDim (n + 1) m`. -/
theorem finrank_homogeneousSubmodule_fin (K : Type*) [Field K] (n m : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K m) =
      TauCeti.veroneseDim (n + 1) m := by
  rw [Module.finrank_eq_card_basis (homogeneousBasis (n + 1) m K), Fintype.card_fin]

/-- Combinatorial identity `TauCeti.veroneseDim (n + 1) m = (n + m).choose m`. -/
theorem veroneseDim_succ_eq_choose (n m : ℕ) :
    TauCeti.veroneseDim (n + 1) m = (n + m).choose m := by
  rw [← finrank_homogeneousSubmodule_fin ℚ n m]
  have hbot := hilbertFun_bot ℚ n m
  have hcomap : ((⊥ : Ideal (MvPolynomial (Fin (n + 1)) ℚ)).restrictScalars ℚ).comap
      (homogeneousSubmodule (Fin (n + 1)) ℚ m).subtype = ⊥ := by
    ext x; simp
  change Module.finrank ℚ
      (homogeneousSubmodule (Fin (n + 1)) ℚ m ⧸
        ((⊥ : Ideal (MvPolynomial (Fin (n + 1)) ℚ)).restrictScalars ℚ).comap
          (homogeneousSubmodule (Fin (n + 1)) ℚ m).subtype) =
    (n + m).choose m at hbot
  rw [(Submodule.quotEquivOfEqBot _ hcomap).finrank_eq] at hbot
  exact hbot

/-- The coordinate catalecticant matrix of `F : MvPolynomial (Fin (n + 1)) R` of format
`veroneseDim (n + 1) u × veroneseDim (n + 1) (d - u)`, representing `catalecticantLinearMap F u d`
in the lexicographically ordered Veronese monomial bases. -/
@[expose] noncomputable def mvCatalecticantMatrix (n : ℕ) {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin (n + 1)) R) (u d : ℕ) :
    Matrix (Fin (TauCeti.veroneseDim (n + 1) u))
      (Fin (TauCeti.veroneseDim (n + 1) (d - u))) R :=
  Matrix.of fun i j ↦
    (diffOp (monomial (Finsupp.equivFunOnFinite.symm
      (TauCeti.veroneseExponent (n + 1) (d - u) j)) (1 : R)) F).coeff
      (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent (n + 1) u i))

/-- Entrywise evaluation of `mvCatalecticantMatrix`. -/
theorem mvCatalecticantMatrix_apply (n : ℕ) {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin (n + 1)) R) (u d : ℕ)
    (i : Fin (TauCeti.veroneseDim (n + 1) u))
    (j : Fin (TauCeti.veroneseDim (n + 1) (d - u))) :
    mvCatalecticantMatrix n F u d i j =
      (diffOp (monomial (Finsupp.equivFunOnFinite.symm
        (TauCeti.veroneseExponent (n + 1) (d - u) j)) (1 : R)) F).coeff
        (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent (n + 1) u i)) := rfl

/-- `mvCatalecticantMatrix n F u d` equals `LinearMap.toMatrix` of `catalecticantLinearMap F u d`
with respect to the Veronese monomial bases `homogeneousBasis`. -/
theorem toMatrix_catalecticantLinearMap (n : ℕ) {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin (n + 1)) R) (u d : ℕ) :
    LinearMap.toMatrix (homogeneousBasis (n + 1) (d - u) R) (homogeneousBasis (n + 1) u R)
        (catalecticantLinearMap F u d) =
      mvCatalecticantMatrix n F u d := by
  ext i j
  rw [LinearMap.toMatrix_apply, homogeneousBasis_repr_apply, coe_catalecticantLinearMap_apply,
    homogeneousBasis_apply, coeff_homogeneousComponent, mvCatalecticantMatrix_apply]
  split_ifs with h
  · rfl
  · exact False.elim (h (veroneseExp_degree (n + 1) u i))

/-- **Matrix Rank–Operator Rank Equality**: over any field `K`, the matrix rank of
`mvCatalecticantMatrix n F u d` equals
`Module.finrank K (LinearMap.range (catalecticantLinearMap F u d))`. -/
theorem rank_mvCatalecticantMatrix_eq_finrank_range (n : ℕ) {K : Type*} [Field K]
    (F : MvPolynomial (Fin (n + 1)) K) (u d : ℕ) :
    Matrix.rank (mvCatalecticantMatrix n F u d) =
      Module.finrank K (LinearMap.range (catalecticantLinearMap F u d)) := by
  let b₁ := homogeneousBasis (n + 1) (d - u) K
  let b₂ := homogeneousBasis (n + 1) u K
  let f := catalecticantLinearMap F u d
  have hmul : (mvCatalecticantMatrix n F u d).mulVecLin =
      b₂.equivFun.toLinearMap ∘ₗ f ∘ₗ b₁.equivFun.symm.toLinearMap := by
    rw [← toMatrix_catalecticantLinearMap n F u d]
    ext x i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_apply,
      Module.Basis.equivFun_symm_apply, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [Matrix.rank, hmul, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top]
  exact (Submodule.equivMapOfInjective b₂.equivFun.toLinearMap b₂.equivFun.injective
    (LinearMap.range f)).finrank_eq.symm

/-- **Middle Catalecticant `Cat(2, 2, 4)` Rank–Nullity Identity in 4 Variables**: for any degree-`4`
homogeneous polynomial `F` in 4 variables (`Fin 4`) over a field `K`,
`finrank K (range (catalecticantLinearMap F 2 4)) + finrank K ((F^⊥) ⊓ S_2) = 10`. -/
theorem finrank_range_catalecticant_two_two_four_add {K : Type*} [Field K]
    {F : MvPolynomial (Fin 4) K} (hF : F ∈ homogeneousSubmodule (Fin 4) K 4) :
    Module.finrank K (LinearMap.range (catalecticantLinearMap F 2 4)) +
        Module.finrank K
          ↥((apolarAnnihilator F).restrictScalars K ⊓ homogeneousSubmodule (Fin 4) K 2) = 10 := by
  have hrn := finrank_homogeneousSubmodule_eq_rank_catalecticant_add hF (by decide : 2 ≤ 4)
  have hdim : Module.finrank K (homogeneousSubmodule (Fin 4) K (4 - 2)) = 10 := by
    rw [show (4 - 2 : ℕ) = 2 by rfl, finrank_homogeneousSubmodule_fin,
      veroneseDim_succ_eq_choose 3 2]
    decide
  have hker : Module.finrank K
      ↥((apolarAnnihilator F).restrictScalars K ⊓ homogeneousSubmodule (Fin 4) K (4 - 2)) =
      Module.finrank K
        ↥((apolarAnnihilator F).restrictScalars K ⊓ homogeneousSubmodule (Fin 4) K 2) := rfl
  omega

/-- Matrix-rank form of the middle catalecticant `Cat(2, 2, 4)` rank–nullity identity in 4
variables. -/
theorem rank_mvCatalecticantMatrix_two_two_four_add {K : Type*} [Field K]
    {F : MvPolynomial (Fin 4) K} (hF : F ∈ homogeneousSubmodule (Fin 4) K 4) :
    Matrix.rank (mvCatalecticantMatrix 3 F 2 4) +
        Module.finrank K
          ↥((apolarAnnihilator F).restrictScalars K ⊓ homogeneousSubmodule (Fin 4) K 2) = 10 := by
  rw [rank_mvCatalecticantMatrix_eq_finrank_range]
  exact finrank_range_catalecticant_two_two_four_add hF

end CoordinateMatrix

/-! ### 3. Catalecticant Lower Bounds on Cactus Rank and Waring Rank -/

section LowerBounds

private lemma exists_forall_notMem_subspace_of_finite {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (s : Finset (Submodule K V))
    (hs : ∀ W ∈ s, W ≠ ⊤) : ∃ v : V, ∀ W ∈ s, v ∉ W := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert W s hWs ih =>
    have hs' : ∀ U ∈ s, U ≠ ⊤ := fun U hU ↦ hs U (Finset.mem_insert_of_mem hU)
    obtain ⟨x, hx⟩ := ih hs'
    by_cases hxW : x ∉ W
    · exact ⟨x, fun U hU ↦ (Finset.mem_insert.mp hU).elim (fun h ↦ h ▸ hxW) (hx U)⟩
    · rw [not_not] at hxW
      have hW_ne : W ≠ ⊤ := hs W (Finset.mem_insert_self W s)
      obtain ⟨y, hyW⟩ : ∃ y : V, y ∉ W := by
        by_contra! htop
        exact hW_ne (eq_top_iff.mpr fun z _ ↦ htop z)
      have hfin_bad : ∀ U ∈ s, ({t : K | x + t • y ∈ U} : Set K).Finite := fun U hU ↦ by
        by_cases hex : ∃ t₀ : K, x + t₀ • y ∈ U
        · obtain ⟨t₀, ht₀⟩ := hex
          refine (Set.finite_singleton t₀).subset fun t ht ↦ ?_
          rw [Set.mem_singleton_iff]
          by_contra hne
          have hsub : (t - t₀) • y ∈ U := by
            have heq : (t - t₀) • y = (x + t • y) - (x + t₀ • y) := by
              rw [sub_smul]; abel
            rw [heq]
            exact U.sub_mem ht ht₀
          have hyU : y ∈ U := by
            have heq : y = (t - t₀)⁻¹ • ((t - t₀) • y) := by
              rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
            rw [heq]
            exact U.smul_mem _ hsub
          have hxU : x ∈ U := by
            have heq : x = (x + t₀ • y) - t₀ • y := by abel
            rw [heq]
            exact U.sub_mem ht₀ (U.smul_mem _ hyU)
          exact hx U hU hxU
        · push Not at hex
          rw [show {t : K | x + t • y ∈ U} = ∅ from Set.eq_empty_of_forall_notMem hex]
          exact Set.finite_empty
      have hunion_fin : (insert (0 : K) (⋃ U ∈ s, {t : K | x + t • y ∈ U})).Finite :=
        (Set.Finite.biUnion (Finset.finite_toSet s) hfin_bad).insert 0
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset hunion_fin.toFinset
      rw [Set.Finite.mem_toFinset, Set.mem_insert_iff, Set.mem_iUnion₂, not_or] at ht
      refine ⟨x + t • y, fun U hU ↦ ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hUs
      · intro hmem
        have hty : t • y ∈ U := by
          have heq : t • y = (x + t • y) - x := by abel
          rw [heq]
          exact U.sub_mem hmem hxW
        have hy' : y ∈ U := by
          have heq : y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht.1, one_smul]
          rw [heq]
          exact U.smul_mem _ hty
        exact hyW hy'
      · intro hmem
        exact ht.2 ⟨U, hUs, hmem⟩

attribute [local instance] _root_.MvPolynomial.gradedAlgebra in
private lemma mul_mem_of_forall_X_mul_mem {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) {f : MvPolynomial (Fin (n + 1)) K}
    (hf : ∀ i : Fin (n + 1), X i * f ∈ I) :
    ∀ g ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K), g * f ∈ I := by
  classical
  intro g hg
  have hg0 : g.coeff 0 = 0 := by
    have hcomp0 : (homogeneousComponent 0 g : MvPolynomial (Fin (n + 1)) K) = 0 := by
      rw [← decomposition.decompose'_apply]
      exact hg
    have hc := congrArg (fun p : MvPolynomial (Fin (n + 1)) K ↦ p.coeff 0) hcomp0
    simpa [coeff_homogeneousComponent] using hc
  rw [g.as_sum, Finset.sum_mul]
  refine I.sum_mem fun α hα ↦ ?_
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hα) hg0
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), α i ≠ 0 := by
    by_contra! h
    exact hα0 (Finsupp.ext h)
  have hα_eq : α = (α - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [hji]
  have hmon : monomial α (g.coeff α) * f =
      monomial (α - Finsupp.single i 1) (g.coeff α) * (X i * f) := by
    rw [← mul_assoc, X, monomial_mul_monomial, mul_one, ← hα_eq]
  rw [hmon]
  exact I.mul_mem_left _ (hf i)

attribute [local instance] _root_.MvPolynomial.gradedAlgebra in
private lemma exists_linearForm_regular_of_isSaturated {n : ℕ} {K : Type*} [Field K] [Infinite K]
    {I : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hsat : ∀ x : MvPolynomial (Fin (n + 1)) K,
      (∀ g ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K), g * x ∈ I) →
        x ∈ I) :
    ∃ L : MvPolynomial (Fin (n + 1)) K, L.IsHomogeneous 1 ∧ ∀ f : MvPolynomial (Fin (n + 1)) K,
      L * f ∈ I → f ∈ I := by
  classical
  by_cases htop : I = ⊤
  · subst htop
    exact ⟨X 0, isHomogeneous_X K 0, fun _ _ ↦ Submodule.mem_top⟩
  let S := MvPolynomial (Fin (n + 1)) K
  have _ : IsNoetherianRing S := _root_.MvPolynomial.isNoetherianRing_fin
  have _ : Module.Finite S (S ⧸ I) :=
    Module.Finite.of_surjective (Submodule.mkQ I) (Submodule.mkQ_surjective I)
  have hfin : (associatedPrimes S (S ⧸ I)).Finite := associatedPrimes.finite S (S ⧸ I)
  let subOfPrime : Ideal S → Submodule K (Fin (n + 1) → K) := fun p ↦
    { carrier := {v : Fin (n + 1) → K | linearForm v ∈ p}
      add_mem' := fun {u v} hu hv ↦ by
        have hlin : linearForm (u + v) = linearForm u + linearForm v := by
          simp [linearForm_def, map_add, add_mul, Finset.sum_add_distrib]
        rw [Set.mem_ofPred_eq, hlin]
        exact p.add_mem hu hv
      zero_mem' := by simp [p.zero_mem]
      smul_mem' := fun c v hv ↦ by
        rw [Set.mem_ofPred_eq, linearForm_smul]
        exact p.mul_mem_left _ hv }
  have hne_top : ∀ p ∈ associatedPrimes S (S ⧸ I), subOfPrime p ≠ ⊤ := by
    intro p hp hptop
    obtain ⟨hp_prime, x, rfl⟩ := isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp hp)
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hfI : f ∈ I := by
      refine hsat f (mul_mem_of_forall_X_mul_mem I fun i ↦ ?_)
      have hXi : (X i : S) ∈ (⊥ : Submodule S (S ⧸ I)).colon {Ideal.Quotient.mk I f} := by
        have hmem : Pi.single i (1 : K) ∈ subOfPrime
            ((⊥ : Submodule S (S ⧸ I)).colon {Ideal.Quotient.mk I f}) :=
          hptop ▸ Submodule.mem_top
        have hlin : linearForm (Pi.single i (1 : K) : Fin (n + 1) → K) = X i := by
          rw [linearForm_def, Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            simp [Pi.single_eq_of_ne hji]
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
        simpa [subOfPrime, hlin] using hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [map_mul, ← Ideal.Quotient.algebraMap_eq (R := S) I, ← Algebra.smul_def]
        exact (Submodule.mem_bot S).mp (Submodule.mem_colon_singleton.mp hXi))
    have h0 : (Ideal.Quotient.mk I f : S ⧸ I) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfI
    have hbot : (⊥ : Submodule S (S ⧸ I)).colon {(0 : S ⧸ I)} = ⊤ := by
      ext r
      simp [Submodule.mem_colon_singleton]
    rw [h0, hbot] at hp_prime
    exact hp_prime.ne_top rfl
  let s : Finset (Submodule K (Fin (n + 1) → K)) := hfin.toFinset.image subOfPrime
  have hs : ∀ W ∈ s, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨p, hp, rfl⟩
    exact hne_top p (hfin.mem_toFinset.mp hp)
  obtain ⟨v, hv⟩ := exists_forall_notMem_subspace_of_finite s hs
  refine ⟨linearForm v, isHomogeneous_linearForm v, fun f hfI ↦ ?_⟩
  by_contra hf_not
  have hmk_ne : (Ideal.Quotient.mk I f : S ⧸ I) ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨p, hp_ass, hp_le⟩ :=
    exists_le_isAssociatedPrime_of_isNoetherianRing S (Ideal.Quotient.mk I f) hmk_ne
  have hL_ann : linearForm v ∈ (⊥ : Submodule S (S ⧸ I)).colon {Ideal.Quotient.mk I f} := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    have hmk : Ideal.Quotient.mk I (linearForm v * f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfI
    rw [map_mul, ← Ideal.Quotient.algebraMap_eq (R := S) I, ← Algebra.smul_def] at hmk
    exact hmk
  have hLp : linearForm v ∈ p := hp_le hL_ann
  have hv_mem : v ∈ subOfPrime p := hLp
  exact hv (subOfPrime p)
    (Finset.mem_image_of_mem subOfPrime
      (hfin.mem_toFinset.mpr (AssociatedPrimes.mem_iff.mpr hp_ass)))
    hv_mem

attribute [local instance] _root_.MvPolynomial.gradedAlgebra in
/-- **Hilbert Function Monotonicity for Saturated Ideals**: over an infinite field `K` (in
particular, in characteristic zero), the Hilbert function `m ↦ hilbertFun K n I m` of any
irrelevant-saturated homogeneous ideal `I` is monotonically non-decreasing. -/
theorem hilbertFun_mono_of_isSaturated {n : ℕ} {K : Type*} [Field K] [Infinite K]
    {I : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hsat : ∀ x : MvPolynomial (Fin (n + 1)) K,
      (∀ g ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K), g * x ∈ I) →
        x ∈ I) :
    Monotone (hilbertFun K n I) := by
  obtain ⟨L, hL_hom, hL_reg⟩ := exists_linearForm_regular_of_isSaturated hsat
  refine monotone_nat_of_le_succ fun m ↦ ?_
  let A := homogeneousSubmodule (Fin (n + 1)) K m
  let B := homogeneousSubmodule (Fin (n + 1)) K (m + 1)
  let Im := (I.restrictScalars K).comap A.subtype
  let Im1 := (I.restrictScalars K).comap B.subtype
  let mulL : A →ₗ[K] B :=
    { toFun := fun g ↦ ⟨L * g.1, (mem_homogeneousSubmodule (m + 1) _).mpr
        (by simpa [add_comm] using hL_hom.mul ((mem_homogeneousSubmodule m g.1).mp g.2))⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun c g ↦ Subtype.ext (by simp [smul_eq_C_mul]; ring) }
  let φ : A →ₗ[K] (B ⧸ Im1) := Im1.mkQ.comp mulL
  have hker : LinearMap.ker φ = Im := by
    ext g
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Im1, Im, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.restrictScalars_mem, mulL, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun h ↦ hL_reg g.1 h, fun h ↦ I.mul_mem_left L h⟩
  have hinj : Function.Injective (Im.liftQ φ hker.ge) :=
    LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_liftQ, hker, Submodule.mkQ_map_self])
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- **Eventual-Length Upper Bound on the Hilbert Function**: over an infinite field `K`, every
zero-dimensional saturated homogeneous ideal `I` of eventual length `s` satisfies
`hilbertFun K n I m ≤ s` for all `m : ℕ`. -/
theorem hilbertFun_le_of_isZeroDimSatIdeal {n : ℕ} {K : Type*} [Field K] [Infinite K]
    {I : Ideal (MvPolynomial (Fin (n + 1)) K)} {s : ℕ}
    (hI : IsZeroDimSatIdeal K n I s) (m : ℕ) :
    hilbertFun K n I m ≤ s := by
  obtain ⟨_, hsat, t₀, ht₀⟩ := isZeroDimSatIdeal_iff.mp hI
  calc hilbertFun K n I m
    _ ≤ hilbertFun K n I (max m t₀) := hilbertFun_mono_of_isSaturated hsat (le_max_left m t₀)
    _ = s := ht₀ (max m t₀) (le_max_right m t₀)

/-- **Zero-Dimensional Saturated Apolar Ideal Bound**: over an infinite field `K`, if `F` is
homogeneous of degree `d`, `u ≤ d`, and `I ≤ apolarAnnihilator F` is zero-dimensional saturated of
degree `s`, then `Module.finrank K (LinearMap.range (catalecticantLinearMap F u d)) ≤ s`. -/
theorem finrank_range_catalecticant_le_of_isZeroDimSatIdeal {n : ℕ} {K : Type*} [Field K]
    [Infinite K] {F : MvPolynomial (Fin (n + 1)) K} {u d s : ℕ}
    (hF : F ∈ homogeneousSubmodule (Fin (n + 1)) K d) (hud : u ≤ d)
    {I : Ideal (MvPolynomial (Fin (n + 1)) K)} (hI : IsZeroDimSatIdeal K n I s)
    (hAp : I ≤ apolarAnnihilator F) :
    Module.finrank K (LinearMap.range (catalecticantLinearMap F u d)) ≤ s := by
  let A := homogeneousSubmodule (Fin (n + 1)) K (d - u)
  let I_du := (I.restrictScalars K).comap A.subtype
  have hle : I_du ≤ LinearMap.ker (catalecticantLinearMap F u d) := by
    rw [ker_catalecticantLinearMap_eq_comap hF hud]
    exact Submodule.comap_mono (Submodule.restrictScalars_mono K hAp)
  have hfin : Module.Finite K A :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin (n + 1)) K (d - u))
  calc Module.finrank K (LinearMap.range (catalecticantLinearMap F u d))
    _ = Module.finrank K (A ⧸ LinearMap.ker (catalecticantLinearMap F u d)) :=
        (catalecticantLinearMap F u d).quotKerEquivRange.finrank_eq.symm
    _ ≤ Module.finrank K (A ⧸ I_du) :=
        LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle)
    _ = hilbertFun K n I (d - u) := rfl
    _ ≤ s := hilbertFun_le_of_isZeroDimSatIdeal hI (d - u)

/-- **Catalecticant Lower Bound on Cactus Rank**: over a characteristic-zero field `K`, for any
degree-`d` homogeneous polynomial `F : MvPolynomial (Fin (n + 1)) K` and `u : ℕ`,
`Module.finrank K (LinearMap.range (catalecticantLinearMap F u d)) ≤ cactusRank F d`. -/
theorem finrank_range_catalecticant_le_cactusRank {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {F : MvPolynomial (Fin (n + 1)) K} {u d : ℕ} (hF : F.IsHomogeneous d) :
    Module.finrank K (LinearMap.range (catalecticantLinearMap F u d)) ≤ cactusRank F d := by
  classical
  have _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  by_cases hud : u ≤ d
  · obtain ⟨r, hr⟩ := exists_hasWaringDecomp hF
    let X : Finset (Projectivization K (Fin (n + 1) → K)) :=
      Finset.univ.image fun i ↦ Projectivization.mk K (hr.choose_spec.choose i)
        (hr.choose_spec.choose_spec.1 i)
    have hne : { s : ℕ | F.IsHomogeneous d ∧
        ∃ I : Ideal (MvPolynomial (Fin (n + 1)) K),
          IsZeroDimSatIdeal K n I s ∧ I ≤ apolarAnnihilator F }.Nonempty :=
      ⟨X.card, hF, _, isZeroDimSatIdeal_projPointsIdeal K n X,
        (apolarity_lemma_fin hF hr.choose_spec.choose hr.choose_spec.choose_spec.1).mpr
          ⟨hr.choose, hr.choose_spec.choose_spec.2⟩⟩
    obtain ⟨_, I, hIsat, hIap⟩ := Nat.sInf_mem hne
    rw [← cactusRank_def F d] at hIsat
    exact finrank_range_catalecticant_le_of_isZeroDimSatIdeal
      ((mem_homogeneousSubmodule d F).mpr hF) hud hIsat hIap
  · have hbot : catalecticantLinearMap F u d = 0 := by
      ext1 g
      ext1
      rw [LinearMap.zero_apply, ZeroMemClass.coe_zero, coe_catalecticantLinearMap_apply]
      have hg0 : g.1 = C (g.1.coeff 0) := by
        have hdu : d - u = 0 := by omega
        have hg_hom : g.1.IsHomogeneous 0 :=
          hdu ▸ (mem_homogeneousSubmodule (d - u) g.1).mp g.2
        exact totalDegree_eq_zero_iff_eq_C.mp
          ((totalDegree_zero_iff_isHomogeneous (Fin (n + 1))).mpr hg_hom)
      rw [hg0, diffOp_C, LinearMap.smul_apply, one_apply_eq_self, smul_eq_C_mul,
        homogeneousComponent_of_mem ((mem_homogeneousSubmodule d _).mpr (hF.C_mul (g.1.coeff 0)))]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [hbot, LinearMap.range_zero, finrank_bot]
    exact Nat.zero_le _

/-- **Catalecticant Lower Bound on Waring Rank**: over a characteristic-zero field `K`, for any
degree-`d` homogeneous polynomial `F : MvPolynomial (Fin (n + 1)) K` and `u : ℕ`,
`Module.finrank K (LinearMap.range (catalecticantLinearMap F u d)) ≤ waringRank F d`. -/
theorem finrank_range_catalecticant_le_waringRank {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {F : MvPolynomial (Fin (n + 1)) K} {u d : ℕ} (hF : F.IsHomogeneous d) :
    Module.finrank K (LinearMap.range (catalecticantLinearMap F u d)) ≤ waringRank F d :=
  (finrank_range_catalecticant_le_cactusRank hF).trans (cactusRank_le_waringRank F d)

/-- Matrix-rank form of the catalecticant lower bound on cactus rank. -/
theorem rank_mvCatalecticantMatrix_le_cactusRank {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {F : MvPolynomial (Fin (n + 1)) K} {u d : ℕ} (hF : F.IsHomogeneous d) :
    Matrix.rank (mvCatalecticantMatrix n F u d) ≤ cactusRank F d := by
  rw [rank_mvCatalecticantMatrix_eq_finrank_range]
  exact finrank_range_catalecticant_le_cactusRank hF

/-- Matrix-rank form of the catalecticant lower bound on Waring rank. -/
theorem rank_mvCatalecticantMatrix_le_waringRank {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {F : MvPolynomial (Fin (n + 1)) K} {u d : ℕ} (hF : F.IsHomogeneous d) :
    Matrix.rank (mvCatalecticantMatrix n F u d) ≤ waringRank F d := by
  rw [rank_mvCatalecticantMatrix_eq_finrank_range]
  exact finrank_range_catalecticant_le_waringRank hF

end LowerBounds

/-! ### 4. Concrete Quaternary Quartic Witnesses over `ℚ` -/

section QuaternaryQuarticWitnesses

private lemma isHomogeneous_fermatQuarticRat :
    (X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + X 3 ^ 4 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 4 := by
  refine (((isHomogeneous_X_pow (R := ℚ) 0 4).add (isHomogeneous_X_pow (R := ℚ) 1 4)).add
    (isHomogeneous_X_pow (R := ℚ) 2 4)).add (isHomogeneous_X_pow (R := ℚ) 3 4)

private lemma diffOp_X_mul_X_pow_four_coord (i j k : Fin 4) :
    diffOp (X i * X j : MvPolynomial (Fin 4) ℚ) (X k ^ 4) =
      if i = k ∧ j = k then 12 * X k ^ 2 else 0 := by
  rw [diffOp_mul, mul_apply_eq_comp, diffOp_X, diffOp_X, Derivation.coeFn_coe,
    Derivation.coeFn_coe]
  have hp1 : pderiv j (X k ^ 4 : MvPolynomial (Fin 4) ℚ) =
      if j = k then C 4 * X k ^ 3 else 0 := by
    rw [pderiv_pow, pderiv_X, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, map_ofNat]
      ring
    · have hkj : k ≠ j := fun h ↦ hjk h.symm
      simp [hjk, hkj]
  rw [hp1]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, pderiv_C_mul, pderiv_pow, pderiv_X, Pi.single_apply]
    by_cases hik : i = j
    · subst hik
      simp only [and_self, ↓reduceIte, map_ofNat]
      ring
    · have hji : j ≠ i := fun h ↦ hik h.symm
      simp [hik, hji]
  · simp [hjk]

private lemma diffOp_X_mul_X_fermatQuarticRat (i j : Fin 4) :
    diffOp (X i * X j : MvPolynomial (Fin 4) ℚ)
        (X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + X 3 ^ 4) =
      if i = j then 12 * X i ^ 2 else 0 := by
  simp only [map_add, diffOp_X_mul_X_pow_four_coord]
  fin_cases i <;> fin_cases j <;> simp

private lemma linearIndependent_monomials_fin4 {ι : Type*} (e : ι → (Fin 4 →₀ ℕ))
    (he : Function.Injective e) :
    LinearIndependent ℚ (fun k : ι ↦ monomial (e k) (1 : ℚ)) := by
  rw [linearIndependent_iff']
  intro s c hc k hk
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) ℚ ↦ p.coeff (e k)) hc
  simp only [coeff_sum, coeff_smul, smul_eq_mul, coeff_monomial,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simpa using hcoeff
  · intro j _ hjk
    simp [he.ne hjk]
  · intro hk'
    exact False.elim (hk' hk)

private lemma finrank_apolarAnnihilator_two_ge_of_pairs (F : MvPolynomial (Fin 4) ℚ)
    (pairs : Finset (Fin 4 × Fin 4))
    (hpairs_ap : ∀ p ∈ pairs, diffOp (X p.1 * X p.2 : MvPolynomial (Fin 4) ℚ) F = 0)
    (hpairs_inj : ∀ p ∈ pairs, ∀ q ∈ pairs,
      (fun i : Fin 4 ↦ (if i = p.1 then (1 : ℕ) else 0) + (if i = p.2 then 1 else 0)) =
      (fun i : Fin 4 ↦ (if i = q.1 then (1 : ℕ) else 0) + (if i = q.2 then 1 else 0)) →
      p = q) :
    pairs.card ≤ Module.finrank ℚ
      ↥((apolarAnnihilator F).restrictScalars ℚ ⊓ homogeneousSubmodule (Fin 4) ℚ 2) := by
  let W := (apolarAnnihilator F).restrictScalars ℚ ⊓ homogeneousSubmodule (Fin 4) ℚ 2
  let w : pairs → W := fun p ↦
    ⟨X p.1.1 * X p.1.2,
      ⟨mem_apolarAnnihilator_iff.mpr (hpairs_ap p.1 p.2),
       (mem_homogeneousSubmodule 2 _).mpr
         ((isHomogeneous_X ℚ p.1.1).mul (isHomogeneous_X ℚ p.1.2))⟩⟩
  have hli : LinearIndependent ℚ w := by
    have hinj : Function.Injective
        (fun p : pairs ↦ Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1) := by
      rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
      refine Subtype.ext (hpairs_inj p hp q hq (funext fun i ↦ ?_))
      simpa [Finsupp.add_apply, Finsupp.single_apply, eq_comm] using
        DFunLike.congr_fun heq i
    have hli_poly := linearIndependent_monomials_fin4 _ hinj
    refine LinearIndependent.of_comp W.subtype ?_
    convert hli_poly using 1
    ext p
    simp [w, X, monomial_mul_monomial]
  have hcard := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe] at hcard

/-- **Positive Witness (Fermat Quartic)**: for `F = X₀⁴ + X₁⁴ + X₂⁴ + X₃⁴` over `ℚ`, the middle
catalecticant `Cat(2, 2, 4)` has rank `4`. -/
theorem finrank_range_catalecticant_fermatQuartic_rat :
    Module.finrank ℚ
        (LinearMap.range
          (catalecticantLinearMap (X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + X 3 ^ 4 : MvPolynomial (Fin 4) ℚ)
            2 4)) = 4 := by
  let F : MvPolynomial (Fin 4) ℚ := X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + X 3 ^ 4
  have hF : F ∈ homogeneousSubmodule (Fin 4) ℚ 4 :=
    (mem_homogeneousSubmodule 4 F).mpr isHomogeneous_fermatQuarticRat
  have h4 : 4 ≤ Module.finrank ℚ (LinearMap.range (catalecticantLinearMap F 2 4)) := by
    let v : Fin 4 → LinearMap.range (catalecticantLinearMap F 2 4) := fun i ↦
      ⟨catalecticantLinearMap F 2 4
        ⟨X i * X i, (mem_homogeneousSubmodule 2 _).mpr
          ((isHomogeneous_X ℚ i).mul (isHomogeneous_X ℚ i))⟩,
        LinearMap.mem_range_self _ _⟩
    have hv_val : ∀ i : Fin 4, (v i).1.1 = 12 * X i ^ 2 := fun i ↦ by
      rw [Submodule.coe_mk, coe_catalecticantLinearMap_apply,
        homogeneousComponent_eq_self
          ((mem_homogeneousSubmodule 2 _).mp (diffOp_mem_homogeneousSubmodule hF (by decide : 2 ≤ 4)
            _))]
      exact (diffOp_X_mul_X_fermatQuarticRat i i).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    have hli : LinearIndependent ℚ v := by
      have hinj : Function.Injective (fun i : Fin 4 ↦ Finsupp.single i 2) :=
        fun i j h ↦ (Finsupp.single_left_inj (by decide : 2 ≠ 0)).mp h
      have hli_poly := linearIndependent_monomials_fin4 (fun i : Fin 4 ↦ Finsupp.single i 2) hinj
      have hli_scaled := hli_poly.units_smul (fun _ ↦ Units.mk0 (12 : ℚ) (by decide))
      refine LinearIndependent.of_comp (Submodule.subtype _ |>.comp (Submodule.subtype _)) ?_
      have heq : ⇑((Submodule.subtype _).comp (Submodule.subtype _)) ∘ v =
          (fun _ : Fin 4 ↦ Units.mk0 (12 : ℚ) (by decide)) •
            (fun i : Fin 4 ↦ monomial (Finsupp.single i 2) (1 : ℚ)) := by
        ext i : 1
        dsimp only [Function.comp_apply, LinearMap.coe_comp, Submodule.coe_subtype]
        rw [hv_val, show (12 : MvPolynomial (Fin 4) ℚ) = C 12 from rfl, X_pow_eq_monomial,
          C_mul_monomial]
        change monomial (Finsupp.single i 2) (12 * 1) =
          (Units.mk0 (12 : ℚ) (by decide) : ℚ) • monomial (Finsupp.single i 2) (1 : ℚ)
        rw [smul_monomial, smul_eq_mul, Units.val_mk0]
      rw [heq]
      exact hli_scaled
    simpa using hli.fintype_card_le_finrank
  let pairs : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
  have hpairs_ne : ∀ p ∈ pairs, p.1 ≠ p.2 := by decide
  have hpairs_inj : ∀ p ∈ pairs, ∀ q ∈ pairs,
      (fun i : Fin 4 ↦ (if i = p.1 then (1 : ℕ) else 0) + (if i = p.2 then 1 else 0)) =
      (fun i : Fin 4 ↦ (if i = q.1 then (1 : ℕ) else 0) + (if i = q.2 then 1 else 0)) →
      p = q := by decide
  have h6 : 6 ≤ Module.finrank ℚ
      ↥((apolarAnnihilator F).restrictScalars ℚ ⊓ homogeneousSubmodule (Fin 4) ℚ 2) := by
    have hcard := finrank_apolarAnnihilator_two_ge_of_pairs F pairs
      (fun p hp ↦ by simpa [F, hpairs_ne p hp] using diffOp_X_mul_X_fermatQuarticRat p.1 p.2)
      hpairs_inj
    simpa [show pairs.card = 6 by decide] using hcard
  have hsum := finrank_range_catalecticant_two_two_four_add hF
  change Module.finrank ℚ (LinearMap.range (catalecticantLinearMap F 2 4)) = 4
  omega

/-- For `F = X₀⁴ + X₁⁴ + X₂⁴ + X₃⁴` over `ℚ`, the degree-`2` apolar annihilator `(F^⊥)_2` has
dimension `6`. -/
theorem finrank_apolarAnnihilator_two_fermatQuartic_rat :
    Module.finrank ℚ
        ↥((apolarAnnihilator (X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + X 3 ^ 4 : MvPolynomial (Fin 4) ℚ)
          ).restrictScalars ℚ ⊓ homogeneousSubmodule (Fin 4) ℚ 2) = 6 := by
  have hsum := finrank_range_catalecticant_two_two_four_add
    ((mem_homogeneousSubmodule 4 _).mpr isHomogeneous_fermatQuarticRat)
  have hrank : Module.finrank ℚ
      (LinearMap.range
        (catalecticantLinearMap (X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + X 3 ^ 4 : MvPolynomial (Fin 4) ℚ)
          2 4)) = 4 := finrank_range_catalecticant_fermatQuartic_rat
  omega

/-- Matrix-rank witness for the Fermat quartic:
`Matrix.rank (mvCatalecticantMatrix 3 F 2 4) = 4`. -/
theorem rank_mvCatalecticantMatrix_fermatQuartic_rat :
    Matrix.rank
        (mvCatalecticantMatrix 3
          (X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + X 3 ^ 4 : MvPolynomial (Fin 4) ℚ) 2 4) = 4 := by
  rw [rank_mvCatalecticantMatrix_eq_finrank_range]
  exact finrank_range_catalecticant_fermatQuartic_rat

/-- **Negative Witness (Pure Power)**: for `F = X₀⁴` over `ℚ` in 4 variables, the middle
catalecticant `Cat(2, 2, 4)` has rank `1`. -/
theorem finrank_range_catalecticant_X_zero_pow_four_rat :
    Module.finrank ℚ
        (LinearMap.range
          (catalecticantLinearMap (X 0 ^ 4 : MvPolynomial (Fin 4) ℚ) 2 4)) = 1 := by
  let F : MvPolynomial (Fin 4) ℚ := X 0 ^ 4
  have hF : F ∈ homogeneousSubmodule (Fin 4) ℚ 4 :=
    (mem_homogeneousSubmodule 4 F).mpr (isHomogeneous_X_pow 0 4)
  have h1 : 1 ≤ Module.finrank ℚ (LinearMap.range (catalecticantLinearMap F 2 4)) := by
    have hne : catalecticantLinearMap F 2 4
        ⟨X 0 * X 0, (mem_homogeneousSubmodule 2 _).mpr
          ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 0))⟩ ≠ 0 := by
      intro h0
      have hval := congrArg Subtype.val h0
      rw [coe_catalecticantLinearMap_apply, homogeneousComponent_eq_self
        ((mem_homogeneousSubmodule 2 _).mp (diffOp_mem_homogeneousSubmodule hF (by decide : 2 ≤ 4)
          _)), ZeroMemClass.coe_zero] at hval
      change diffOp (X 0 * X 0 : MvPolynomial (Fin 4) ℚ) (X 0 ^ 4) = 0 at hval
      rw [diffOp_X_mul_X_pow_four_coord, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h] at hval
      have hev := congrArg (eval (fun _ : Fin 4 ↦ (1 : ℚ))) hval
      simp at hev
    rw [Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
    exact ⟨_, LinearMap.mem_range_self _ _, hne⟩
  let pairs : Finset (Fin 4 × Fin 4) :=
    {(1, 1), (2, 2), (3, 3), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
  have hpairs_ne : ∀ p ∈ pairs, ¬ (p.1 = 0 ∧ p.2 = 0) := by decide
  have hpairs_inj : ∀ p ∈ pairs, ∀ q ∈ pairs,
      (fun i : Fin 4 ↦ (if i = p.1 then (1 : ℕ) else 0) + (if i = p.2 then 1 else 0)) =
      (fun i : Fin 4 ↦ (if i = q.1 then (1 : ℕ) else 0) + (if i = q.2 then 1 else 0)) →
      p = q := by decide
  have h9 : 9 ≤ Module.finrank ℚ
      ↥((apolarAnnihilator F).restrictScalars ℚ ⊓ homogeneousSubmodule (Fin 4) ℚ 2) := by
    have hcard := finrank_apolarAnnihilator_two_ge_of_pairs F pairs
      (fun p hp ↦ by simpa [F, hpairs_ne p hp] using diffOp_X_mul_X_pow_four_coord p.1 p.2 0)
      hpairs_inj
    simpa [show pairs.card = 9 by decide] using hcard
  have hsum := finrank_range_catalecticant_two_two_four_add hF
  change Module.finrank ℚ (LinearMap.range (catalecticantLinearMap F 2 4)) = 1
  omega

/-- For `F = X₀⁴` over `ℚ` in 4 variables, the degree-`2` apolar annihilator `(F^⊥)_2` has
dimension `9`. -/
theorem finrank_apolarAnnihilator_two_X_zero_pow_four_rat :
    Module.finrank ℚ
        ↥((apolarAnnihilator (X 0 ^ 4 : MvPolynomial (Fin 4) ℚ)).restrictScalars ℚ ⊓
          homogeneousSubmodule (Fin 4) ℚ 2) = 9 := by
  have hsum := finrank_range_catalecticant_two_two_four_add
    ((mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_X_pow (R := ℚ) 0 4))
  have hrank : Module.finrank ℚ
      (LinearMap.range
        (catalecticantLinearMap (X 0 ^ 4 : MvPolynomial (Fin 4) ℚ) 2 4)) = 1 :=
    finrank_range_catalecticant_X_zero_pow_four_rat
  omega

/-- Matrix-rank witness for `X₀⁴`: `Matrix.rank (mvCatalecticantMatrix 3 (X 0 ^ 4) 2 4) = 1`. -/
theorem rank_mvCatalecticantMatrix_X_zero_pow_four_rat :
    Matrix.rank (mvCatalecticantMatrix 3 (X 0 ^ 4 : MvPolynomial (Fin 4) ℚ) 2 4) = 1 := by
  rw [rank_mvCatalecticantMatrix_eq_finrank_range]
  exact finrank_range_catalecticant_X_zero_pow_four_rat

end QuaternaryQuarticWitnesses

end PaperLib.MvPolynomial
