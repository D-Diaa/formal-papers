module

public import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.QuaternionEndCore
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Basic
public import TauCeti.RingTheory.IntegralOrder.Maximal

import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.IsogenyRankBound
import PaperLib.AlgebraicGeometry.EllipticCurve.SupersingularAut
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Verschiebung.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Maximality of the Integral Endomorphism Order for Supersingular Elliptic Curves

This module proves, under standard Lean axioms, that for every supersingular elliptic curve `E`
over an algebraically closed field `Ω` of prime characteristic `p`:

## Main results

1. **Relative Frobenius divisibility (`p ∣ ψ.inseparableDegree`)** and `p`-divisibility of
   endomorphisms with `p ^ 2 ∣ φ.degree`:
   `PaperLib.WeierstrassCurve.prime_dvd_inseparableDegree_of_isSupersingular`,
   `PaperLib.WeierstrassCurve.exists_factor_relativeFrobenius_of_isSupersingular`, and
   `PaperLib.WeierstrassCurve.exists_hom_p_zsmul_eq_of_isSupersingular_dvd_sq`.
2. **Maximality of `E.endOrder`**:
   `PaperLib.WeierstrassCurve.isMaximalOrder_endOrder_of_isSupersingular` and
   `PaperLib.WeierstrassCurve.deuring_ratEnd_maximalOrder_of_isSupersingular`.

## References

- M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*,
  Abh. Math. Sem. Hansischen Univ. **14** (1941), 197–272.
- W. C. Waterhouse, *Abelian varieties over finite fields*,
  Ann. Sci. École Norm. Sup. (4) **2** (1969), 521–560.
- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics, vol. 288, Springer, 2021.
-/

public section

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

open PaperLib.WeierstrassCurve TauCeti
open scoped TensorProduct

universe u

noncomputable section

private lemma isOrder_endOrder {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime]
    [CharP Ω p] (E : WeierstrassCurve Ω) [E.IsElliptic] (hE : E.IsSupersingular p) :
    TauCeti.IntegralOrder.IsOrder ℚ (endOrder E) := by
  rw [TauCeti.IntegralOrder.isOrder_iff]
  obtain ⟨_, -, -, -⟩ := hom_free_finrank_eq_four_of_isSupersingular E hE
  let eLin : TauCeti.Isogeny.Hom E.toAffine E.toAffine ≃ₗ[ℤ] (endOrder E) :=
    { (endRingEquivEndOrder E).toAddEquiv with
      map_smul' := fun n f ↦ map_zsmul (endRingEquivEndOrder E) n f }
  refine ⟨Module.Finite.equiv eLin, Submodule.eq_top_iff'.mpr fun z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul q φ =>
    rw [show (q ⊗ₜ[ℤ] φ : endAlg E) = q • ((1 : ℚ) ⊗ₜ[ℤ] φ) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ q (Submodule.subset_span ((mem_endOrder_iff E _).mpr ⟨φ, rfl⟩))
  | add x y hx hy => exact Submodule.add_mem _ hx hy

private lemma reducedTrace_and_reducedNorm_mem_int_of_isIntegral {A : Type*} [Ring A] [Algebra ℚ A]
    [Algebra.IsCentral ℚ A] [IsSimpleRing A] [FiniteDimensional ℚ A]
    (hdeg : TauCeti.Algebra.deg ℚ A = 2) {z : A} (hz : IsIntegral ℤ z) :
    TauCeti.Algebra.reducedTrace ℚ A z ∈ (algebraMap ℤ ℚ).range ∧
      TauCeti.Algebra.reducedNorm ℚ A z ∈ (algebraMap ℤ ℚ).range := by
  by_cases hscalar : z ∈ Set.range (algebraMap ℚ A)
  · obtain ⟨q, rfl⟩ := hscalar
    have hq_int : IsIntegral ℤ q := (isIntegral_algHom_iff ((Algebra.ofId ℚ A).restrictScalars ℤ)
      (RingHom.injective (algebraMap ℚ A))).mp (by simpa using hz)
    obtain ⟨k, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    rw [TauCeti.Algebra.reducedTrace_algebraMap, TauCeti.Algebra.reducedNorm_algebraMap, hdeg]
    exact ⟨⟨2 * k, by simp [nsmul_eq_mul]⟩, ⟨k ^ 2, by simp⟩⟩
  · have hq_int : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
    have hdvd : minpoly ℚ z ∣ TauCeti.Algebra.reducedCharpoly ℚ z :=
      TauCeti.Algebra.minpoly_dvd_reducedCharpoly ℚ z
    have hnat : (TauCeti.Algebra.reducedCharpoly ℚ z).natDegree = 2 := by
      rw [TauCeti.Algebra.natDegree_reducedCharpoly, hdeg]
    have hdeg_le : (minpoly ℚ z).natDegree ≤ 2 := by
      rw [← hnat]
      exact Polynomial.natDegree_le_of_dvd hdvd (TauCeti.Algebra.monic_reducedCharpoly ℚ z).ne_zero
    have hdeg_pos : 0 < (minpoly ℚ z).natDegree := minpoly.natDegree_pos hq_int
    have hdeg_ne1 : (minpoly ℚ z).natDegree ≠ 1 := fun h1 ↦ by
      have heq := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
      rw [show (minpoly ℚ z).coeff 1 = 1 from h1 ▸ (minpoly.monic hq_int).leadingCoeff,
        map_one, one_mul] at heq
      have h0 : Polynomial.aeval z (minpoly ℚ z) = 0 := minpoly.aeval ℚ z
      rw [heq, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg,
        ← map_neg] at h0
      exact hscalar ⟨_, h0.symm⟩
    have hdeg2 : (minpoly ℚ z).natDegree = 2 := by omega
    have hmin_eq : minpoly ℚ z = TauCeti.Algebra.reducedCharpoly ℚ z :=
      (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hq_int)
        (TauCeti.Algebra.monic_reducedCharpoly ℚ z) hdvd (by rw [hnat, hdeg2])).symm
    obtain ⟨f, hf_monic, hfz⟩ := hz
    have hdvd_f : minpoly ℚ z ∣ f.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ z (by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map,
        ← IsScalarTower.algebraMap_eq ℤ ℚ A]; exact hfz)
    obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (R := ℤ) ℚ hf_monic hdvd_f
    rw [(minpoly.monic hq_int).leadingCoeff, map_one, mul_one] at hg
    have hred : g.map (algebraMap ℤ ℚ) = TauCeti.Algebra.reducedCharpoly ℚ z := hg.trans hmin_eq
    have htr : TauCeti.Algebra.reducedTrace ℚ A z = (-(g.coeff 1) : ℤ) := by
      have h1 : (1 : ℕ) = TauCeti.Algebra.deg ℚ A - 1 := by omega
      rw [← neg_neg (TauCeti.Algebra.reducedTrace ℚ A z),
        ← TauCeti.Algebra.coeff_reducedCharpoly_deg_sub_one, ← h1, ← hred,
        Polynomial.coeff_map, Int.cast_neg]
      rfl
    have hnm : TauCeti.Algebra.reducedNorm ℚ A z = (g.coeff 0 : ℤ) := by
      have h0 := TauCeti.Algebra.coeff_reducedCharpoly_zero ℚ z
      rw [hdeg, neg_one_sq, one_mul, ← hred, Polynomial.coeff_map] at h0
      exact h0.symm
    exact ⟨⟨-(g.coeff 1), htr.symm⟩, ⟨g.coeff 0, hnm.symm⟩⟩

private lemma polar_degree_zmod_eq_trace_torsionLinearMap {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [DecidableEq Ω] (E : WeierstrassCurve Ω) [E.IsElliptic] {ℓ : ℕ} [NeZero ℓ] (hℓ : (ℓ : Ω) ≠ 0)
    (bT : Module.Basis (Fin 2) (ZMod ℓ) (AddSubgroup.torsionBy E.toAffine.Point (ℓ : ℤ)))
    (α : TauCeti.Isogeny.Hom E.toAffine E.toAffine) :
    ((QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦
      (h.degree : ℤ)) α 1 : ℤ) : ZMod ℓ) =
      (LinearMap.toMatrix bT bT (α.torsionLinearMap ℓ)).trace := by
  let M := LinearMap.toMatrix bT bT (α.torsionLinearMap ℓ)
  have hdet : M.det = (α.degree : ZMod ℓ) := by
    rw [LinearMap.det_toMatrix, TauCeti.Isogeny.Hom.det_torsionLinearMap hℓ]
  have hdet1 : (1 + M).det = ((α + 1).degree : ZMod ℓ) := by
    have hmat : 1 + M = LinearMap.toMatrix bT bT ((1 + α).torsionLinearMap ℓ) := by
      rw [TauCeti.Isogeny.Hom.torsionLinearMap_add, TauCeti.Isogeny.Hom.one_def,
        TauCeti.Isogeny.Hom.torsionLinearMap_id, map_add, LinearMap.toMatrix_id]
    rw [hmat, LinearMap.det_toMatrix, TauCeti.Isogeny.Hom.det_torsionLinearMap hℓ, add_comm 1 α]
  have h2 := Matrix.det_one_add_fin_two M
  rw [hdet, hdet1] at h2
  rw [QuadraticMap.polar, show (1 : TauCeti.Isogeny.Hom E.toAffine E.toAffine).degree = 1 from by
    rw [TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.degree_id]]
  push_cast
  linear_combination h2

private lemma torsionLinearMap_eq_zero_of_dvd_polar {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hE : E.IsSupersingular p) {ℓ : ℕ} [Fact ℓ.Prime] (hℓp : ℓ ≠ p)
    {φ : TauCeti.Isogeny.Hom E.toAffine E.toAffine}
    (hdvd : ∀ ψ : TauCeti.Isogeny.Hom E.toAffine E.toAffine,
      (ℓ : ℤ) ∣ QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦
        (h.degree : ℤ)) (φ * ψ) 1) :
    let _ := Classical.decEq Ω
    φ.torsionLinearMap ℓ = 0 := by
  classical
  have hℓ : (ℓ : Ω) ≠ 0 := fun h0 ↦ hℓp
    ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
      ((CharP.cast_eq_zero_iff Ω p ℓ).mp h0)).symm
  obtain ⟨bT⟩ := E.nonempty_basis_torsionBy ℓ hℓ
  let A := LinearMap.toMatrix bT bT (φ.torsionLinearMap ℓ)
  have hA0 : A = 0 := by
    ext i j
    obtain ⟨ψ, hψ⟩ := end_torsionRepresentation_surjective_of_isSupersingular E hE ℓ hℓ
      ((LinearMap.toMatrix bT bT).symm (Matrix.single j i (1 : ZMod ℓ)))
    have hB : LinearMap.toMatrix bT bT (ψ.torsionLinearMap ℓ) = Matrix.single j i (1 : ZMod ℓ) := by
      rw [← TauCeti.Isogeny.Hom.torsionRepresentation_apply E.toAffine ℓ ψ, hψ]
      exact (LinearMap.toMatrix bT bT).apply_symm_apply _
    have htr : (LinearMap.toMatrix bT bT ((φ * ψ).torsionLinearMap ℓ)).trace = 0 := by
      rw [← polar_degree_zmod_eq_trace_torsionLinearMap E hℓ bT (φ * ψ)]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (hdvd ψ)
    have hAB : LinearMap.toMatrix bT bT ((φ * ψ).torsionLinearMap ℓ) =
        A * Matrix.single j i (1 : ZMod ℓ) := by
      rw [TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.torsionLinearMap_comp,
        LinearMap.toMatrix_comp bT bT bT, hB]
    rw [hAB] at htr
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] using htr
  exact (LinearMap.toMatrix bT bT).injective (by simpa [A] using hA0)

/-- For a supersingular elliptic curve `W₁ / Ω` in characteristic `p`, any isogeny `ψ : W₁ → W₂`
whose degree is divisible by `p` has `p ∣ ψ.inseparableDegree`. -/
theorem prime_dvd_inseparableDegree_of_isSupersingular {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] {W₁ W₂ : WeierstrassCurve Ω} [W₁.IsElliptic] [W₂.IsElliptic]
    (hW₁ : W₁.IsSupersingular p) (ψ : TauCeti.Isogeny W₁.toAffine W₂.toAffine)
    (hdvd : p ∣ ψ.degree) : p ∣ ψ.inseparableDegree := by
  classical
  have hmul := ψ.separableDegree_mul_inseparableDegree
  rw [← hmul] at hdvd
  rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with hsep | hins
  · exfalso
    obtain ⟨r, χ, hχ_sep, hχ_eq⟩ :=
      TauCeti.Isogeny.exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p ψ
    let W₁' : WeierstrassCurve Ω := W₁.map (iterateFrobenius Ω p r)
    have _ : W₁'.IsElliptic := inferInstance
    have hW₁' : W₁'.IsSupersingular p :=
      (TauCeti.Isogeny.isSupersingular_iff
        (TauCeti.Isogeny.iterateRelativeFrobeniusIsogeny p W₁.toAffine r) p).mp hW₁
    have _ : Algebra.IsSeparable (↥χ.fieldPullback.fieldRange) W₁'.toAffine.FunctionField := hχ_sep
    have hcard : Nat.card χ.ker = ψ.separableDegree := by
      rw [TauCeti.Isogeny.card_ker_eq_degree χ,
        TauCeti.Isogeny.degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ_eq]
    have _ : Fintype χ.ker := Fintype.ofFinite χ.ker
    have hcard' : p ∣ Fintype.card χ.ker := by rwa [← Nat.card_eq_fintype_card, hcard]
    obtain ⟨Q, hQ_ord⟩ := exists_prime_addOrderOf_dvd_card p hcard'
    have hQ_ne : (Q : (W₁'.toAffine.baseChange Ω).toAffine.Point) ≠ 0 := fun h0 ↦ by
      have hQ0 : Q = 0 := Subtype.ext h0
      rw [hQ0, addOrderOf_zero] at hQ_ord
      exact (Fact.out : p.Prime).ne_one hQ_ord.symm
    have hQ_tor : p • (Q : (W₁'.toAffine.baseChange Ω).toAffine.Point) = 0 := by
      have hpQ : p • Q = 0 := by
        have h := addOrderOf_nsmul_eq_zero Q
        rwa [hQ_ord] at h
      simpa using congrArg Subtype.val hpQ
    have hbot := (W₁'.isSupersingular_iff_of_isAlgClosed Ω).mp hW₁'
    have hmem : (Q : (W₁'.toAffine.baseChange Ω).toAffine.Point) ∈
        AddSubgroup.torsionBy (W₁'.baseChange Ω).toAffine.Point p :=
      (Submodule.mem_torsionBy_iff _ _).mpr (by simpa [natCast_zsmul] using hQ_tor)
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact hQ_ne hmem
  · exact hins

/-- For a supersingular elliptic curve `W₁ / Ω` in characteristic `p`, any isogeny `ψ : W₁ → W₂`
whose degree is divisible by `p` factors through the relative Frobenius isogeny. -/
theorem exists_factor_relativeFrobenius_of_isSupersingular {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] {W₁ W₂ : WeierstrassCurve Ω}
    [W₁.IsElliptic] [W₂.IsElliptic] (hW₁ : W₁.IsSupersingular p)
    (ψ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) (hdvd : p ∣ ψ.degree) :
    ∃ ψ' : TauCeti.Isogeny (W₁.map (frobenius Ω p)).toAffine W₂.toAffine,
      ψ'.comp (TauCeti.Isogeny.relativeFrobeniusIsogeny p W₁.toAffine) = ψ := by
  have hins := prime_dvd_inseparableDegree_of_isSupersingular hW₁ ψ hdvd
  have hle : ψ.fieldPullback.fieldRange ≤
      (TauCeti.Isogeny.relativeFrobeniusIsogeny p W₁.toAffine).fieldPullback.fieldRange := by
    have h1 := (TauCeti.Isogeny.fieldRange_le_fieldRange_iterateRelativeFrobeniusIsogeny_iff p ψ
      (n := 1)).mpr (by simpa using hins)
    rwa [TauCeti.Isogeny.fieldRange_iterateRelativeFrobeniusIsogeny, pow_one,
      ← TauCeti.Isogeny.fieldRange_relativeFrobeniusIsogeny] at h1
  obtain ⟨ψ', hψ', -⟩ := (TauCeti.Isogeny.existsUnique_comp_eq_iff_fieldRange_le
    (TauCeti.Isogeny.relativeFrobeniusIsogeny p W₁.toAffine) ψ).mpr hle
  exact ⟨ψ', hψ'⟩

/-- Every nonzero endomorphism `φ` of a supersingular elliptic curve `E / Ω` over an
algebraically closed field of characteristic `p` with `p ^ 2 ∣ φ.degree` is divisible by `p`
in `End(E)`. -/
theorem exists_hom_p_zsmul_eq_of_isSupersingular_dvd_sq {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hE : E.IsSupersingular p) {φ : TauCeti.Isogeny.Hom E.toAffine E.toAffine} (hne : φ ≠ 0)
    (hdvd : p ^ 2 ∣ φ.degree) :
    ∃ φ₀ : TauCeti.Isogeny.Hom E.toAffine E.toAffine, φ = (p : ℤ) • φ₀ := by
  obtain ⟨φ_isog, rfl⟩ := (TauCeti.Isogeny.Hom.eq_zero_or_exists_ofIsogeny φ).resolve_left hne
  rw [TauCeti.Isogeny.Hom.degree_ofIsogeny] at hdvd
  obtain ⟨φ₁, hφ₁⟩ := exists_factor_relativeFrobenius_of_isSupersingular hE φ_isog
    (dvd_trans ⟨p, sq p⟩ hdvd)
  let E₁ : WeierstrassCurve Ω := E.map (frobenius Ω p)
  have _ : E₁.IsElliptic := inferInstance
  have hE₁ : E₁.IsSupersingular p :=
    (TauCeti.Isogeny.isSupersingular_iff
      (TauCeti.Isogeny.relativeFrobeniusIsogeny p E.toAffine) p).mp hE
  have hp_dvd₁ : p ∣ φ₁.degree := by
    have hdeg : φ₁.degree * p = φ_isog.degree := by
      rw [← hφ₁, TauCeti.Isogeny.degree_comp, TauCeti.Isogeny.degree_relativeFrobeniusIsogeny]
    rw [← hdeg, sq] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_right (Fact.out : p.Prime).pos hdvd
  obtain ⟨φ₂, hφ₂⟩ := exists_factor_relativeFrobenius_of_isSupersingular hE₁ φ₁ hp_dvd₁
  let V := TauCeti.Isogeny.verschiebungIsogeny p E.toAffine
  obtain ⟨u, hu⟩ := exists_factor_relativeFrobenius_of_isSupersingular hE₁ V (by simp [V])
  have hu_deg : u.degree = 1 := by
    have hdeg : u.degree * p = p := by
      calc u.degree * p
          = u.degree * (TauCeti.Isogeny.relativeFrobeniusIsogeny p E₁.toAffine).degree := by
            rw [TauCeti.Isogeny.degree_relativeFrobeniusIsogeny]
        _ = V.degree := by rw [← TauCeti.Isogeny.degree_comp, hu]
        _ = p := TauCeti.Isogeny.degree_verschiebungIsogeny p E.toAffine
    exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (hdeg.trans (one_mul p).symm)
  obtain ⟨u_inv, hu_inv, -⟩ :=
    TauCeti.Isogeny.exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one u hu_deg
  have hFr₁ : TauCeti.Isogeny.relativeFrobeniusIsogeny p E₁.toAffine = u_inv.comp V := by
    rw [← hu, ← TauCeti.Isogeny.comp_assoc, hu_inv, TauCeti.Isogeny.id_comp]
  refine ⟨TauCeti.Isogeny.Hom.ofIsogeny (φ₂.comp u_inv), ?_⟩
  have hcomp : φ_isog = (φ₂.comp u_inv).comp
      (V.comp (TauCeti.Isogeny.relativeFrobeniusIsogeny p E.toAffine)) := by
    rw [← hφ₁, ← hφ₂, hFr₁, ← TauCeti.Isogeny.comp_assoc φ₂ u_inv V, TauCeti.Isogeny.comp_assoc]
  dsimp only [V] at hcomp
  rw [hcomp, ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
    ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny
      (TauCeti.Isogeny.verschiebungIsogeny p E.toAffine)
      (TauCeti.Isogeny.relativeFrobeniusIsogeny p E.toAffine),
    TauCeti.Isogeny.ofIsogeny_verschiebungIsogeny_comp_ofIsogeny_relativeFrobeniusIsogeny,
    ← natCast_zsmul, TauCeti.Isogeny.Hom.comp_zsmul, TauCeti.Isogeny.Hom.comp_id]

/-- For a supersingular elliptic curve `E / Ω`, `E.endOrder` is a maximal `ℤ`-order in
`E.endAlg`. -/
theorem isMaximalOrder_endOrder_of_isSupersingular {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hE : E.IsSupersingular p) :
    TauCeti.IntegralOrder.IsMaximalOrder ℚ (endOrder E) := by
  classical
  rw [TauCeti.IntegralOrder.isMaximalOrder_iff_maximal]
  refine ⟨isOrder_endOrder E hE, fun Λ hΛ hle z₀ hz₀ ↦ ?_⟩
  by_contra hz₀_not
  let _ := endAlg_isCentral_of_isSupersingular E hE
  let _ := endAlg_isSimpleRing_of_isSupersingular E hE
  let _ := endAlg_finiteDimensional_of_isElliptic E
  have hdeg := endAlg_deg_eq_two_of_isSupersingular E hE
  have hex : ∃ N : ℕ, 0 < N ∧ (N : ℚ) • z₀ ∈ endOrder E := by
    obtain ⟨N, φ, hN, hNφ⟩ := exists_nat_pos_nsmul_eq_tmul E z₀
    exact ⟨N, hN, (mem_endOrder_iff E _).mpr ⟨φ, hNφ.symm⟩⟩
  let N := Nat.find hex
  obtain ⟨hN_pos, hN_mem⟩ := Nat.find_spec hex
  have hN_ne1 : N ≠ 1 := fun h1 ↦ hz₀_not (by
    change (N : ℚ) • z₀ ∈ endOrder E at hN_mem; rwa [h1, Nat.cast_one, one_smul] at hN_mem)
  let ℓ := N.minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime hN_ne1
  have : Fact ℓ.Prime := ⟨hℓ_prime⟩
  have hℓ_dvd : ℓ ∣ N := Nat.minFac_dvd N
  let m := N / ℓ
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hN_pos hℓ_dvd) hℓ_prime.pos
  have hm_lt : m < N := Nat.div_lt_self hN_pos hℓ_prime.one_lt
  have hℓm : ℓ * m = N := Nat.mul_div_cancel' hℓ_dvd
  let z : endAlg E := (m : ℤ) • z₀
  have hz_mem : z ∈ Λ := Λ.zsmul_mem hz₀ (m : ℤ)
  have hz_not : z ∉ endOrder E := fun hzE ↦ by
    have hm_mem : (m : ℚ) • z₀ ∈ endOrder E := by
      rwa [show (m : ℚ) • z₀ = z from by
        dsimp [z]; rw [natCast_zsmul z₀ m, ← Nat.cast_smul_eq_nsmul ℚ m z₀]]
    exact Nat.find_min hex hm_lt ⟨hm_pos, hm_mem⟩
  have hℓz_eq : (ℓ : ℚ) • z = (N : ℚ) • z₀ := by
    dsimp [z]
    rw [natCast_zsmul z₀ m, ← Nat.cast_smul_eq_nsmul ℚ m z₀, smul_smul, ← Nat.cast_mul, hℓm]
  obtain ⟨φ, hφ⟩ := (mem_endOrder_iff E ((ℓ : ℚ) • z)).mp (hℓz_eq ▸ hN_mem)
  have hℓq_ne : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_prime.ne_zero
  have hdiv : ∃ φ₀ : TauCeti.Isogeny.Hom E.toAffine E.toAffine, φ = (ℓ : ℤ) • φ₀ := by
    by_cases hℓp : ℓ = p
    · subst hℓp
      have hz_ne0 : z ≠ 0 := fun h0 ↦ hz_not (h0 ▸ (endOrder E).zero_mem)
      have hφ_ne0 : φ ≠ 0 := fun h0 ↦ hz_ne0 <| smul_right_injective (endAlg E) hℓq_ne <| by
        dsimp only; rw [← hφ, h0, TensorProduct.tmul_zero, smul_zero]
      obtain ⟨n, hn⟩ := (reducedTrace_and_reducedNorm_mem_int_of_isIntegral hdeg
        (hΛ.isIntegral hz_mem)).2
      have hnorm_eq : (ℓ : ℚ) ^ 2 * (n : ℚ) = (φ.degree : ℚ) := by
        calc (ℓ : ℚ) ^ 2 * (n : ℚ)
            = (ℓ : ℚ) ^ 2 * TauCeti.Algebra.reducedNorm ℚ (endAlg E) z := by rw [← hn]; rfl
          _ = TauCeti.Algebra.reducedNorm ℚ (endAlg E) ((ℓ : ℚ) • z) := by
              rw [TauCeti.Algebra.reducedNorm_smul, hdeg]
          _ = (φ.degree : ℚ) := by rw [← hφ, endAlg_reducedNorm_tmul_eq_degree E hdeg φ]
      have hnorm_int : (ℓ : ℤ) ^ 2 * n = (φ.degree : ℤ) := by exact_mod_cast hnorm_eq
      have hn_nonneg : 0 ≤ n := by
        have h0 : (0 : ℚ) ≤ (ℓ : ℚ) ^ 2 * (n : ℚ) := hnorm_eq ▸ Nat.cast_nonneg _
        exact_mod_cast nonneg_of_mul_nonneg_right h0 (pow_pos (Nat.cast_pos.mpr hℓ_prime.pos) 2)
      lift n to ℕ using hn_nonneg
      exact exists_hom_p_zsmul_eq_of_isSupersingular_dvd_sq E hE hφ_ne0
        ⟨n, by exact_mod_cast hnorm_int.symm⟩
    · have hdvd : ∀ ψ : TauCeti.Isogeny.Hom E.toAffine E.toAffine,
          (ℓ : ℤ) ∣ QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦
            (h.degree : ℤ)) (φ * ψ) 1 := fun ψ ↦ by
        obtain ⟨k, hk⟩ := (reducedTrace_and_reducedNorm_mem_int_of_isIntegral hdeg
          (hΛ.isIntegral (Λ.mul_mem hz_mem
            (hle ((mem_endOrder_iff E ((1 : ℚ) ⊗ₜ[ℤ] ψ)).mpr ⟨ψ, rfl⟩))))).1
        have hℓz_mul : (ℓ : ℚ) • (z * ((1 : ℚ) ⊗ₜ[ℤ] ψ)) =
            ((1 : ℚ) ⊗ₜ[ℤ] φ) * ((1 : ℚ) ⊗ₜ[ℤ] ψ) := by
          rw [← smul_mul_assoc (ℓ : ℚ) z ((1 : ℚ) ⊗ₜ[ℤ] ψ), ← hφ]
        have htr_eq : ((ℓ : ℤ) * k : ℚ) =
            ((QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦
              (h.degree : ℤ)) (φ * ψ) 1 : ℤ) : ℚ) := by
          calc ((ℓ : ℤ) * k : ℚ)
              = (ℓ : ℚ) * TauCeti.Algebra.reducedTrace ℚ (endAlg E) (z * ((1 : ℚ) ⊗ₜ[ℤ] ψ)) := by
                rw [← hk]; simp
            _ = TauCeti.Algebra.reducedTrace ℚ (endAlg E) ((ℓ : ℚ) • (z * ((1 : ℚ) ⊗ₜ[ℤ] ψ))) := by
                rw [map_smul, smul_eq_mul]
            _ = TauCeti.Algebra.reducedTrace ℚ (endAlg E)
                  (((1 : ℚ) ⊗ₜ[ℤ] φ) * ((1 : ℚ) ⊗ₜ[ℤ] ψ)) :=
                congrArg (TauCeti.Algebra.reducedTrace ℚ (endAlg E)) hℓz_mul
            _ = _ := by
                rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
                  endAlg_reducedTrace_tmul_eq_polar E hdeg (φ * ψ)]
                simp only [QuadraticMap.polar]; push_cast; rfl
        have hq : ((QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦
            (h.degree : ℤ)) (φ * ψ) 1 : ℤ) : ℚ) = (((ℓ : ℤ) * k : ℤ) : ℚ) := by
          rw [← htr_eq]; push_cast; rfl
        exact ⟨k, Int.cast_injective hq⟩
      have hℓ_omega : (ℓ : Ω) ≠ 0 := fun h0 ↦ hℓp
        ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
          ((CharP.cast_eq_zero_iff Ω p ℓ).mp h0)).symm
      exact exists_zsmul_eq_of_torsionLinearMap_eq_zero hℓ_omega
        (torsionLinearMap_eq_zero_of_dvd_polar E hE hℓp hdvd)
  obtain ⟨φ₀, rfl⟩ := hdiv
  apply hz_not
  exact (mem_endOrder_iff E z).mpr ⟨φ₀, smul_right_injective (endAlg E) hℓq_ne (by
    change (ℓ : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] φ₀) = (ℓ : ℚ) • z
    rw [← hφ, ← Int.cast_natCast ℓ, Int.cast_smul_eq_zsmul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul])⟩

/-- **Deuring's Supersingular Endomorphism Order Theorem (core theorem-form, standard Lean
axioms)**: over an algebraically closed field `Ω` of prime characteristic `p`, for every
supersingular elliptic curve `E / Ω`, `E.endAlg` is a definite quaternion algebra over `ℚ`
ramified exclusively at `p` and `∞`, and `E.endOrder` is a maximal `ℤ`-order in `E.endAlg`. -/
theorem deuring_ratEnd_maximalOrder_of_isSupersingular {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hE : E.IsSupersingular p) :
    IsQuaternionDefiniteAtPrime p (endAlg E) ∧
      TauCeti.IntegralOrder.IsMaximalOrder ℚ (endOrder E) :=
  ⟨isQuaternionDefiniteAtPrime_endAlg_of_isSupersingular E hE,
   isMaximalOrder_endOrder_of_isSupersingular E hE⟩

/- Non-degenerate characteristic-`2` witness: over `AlgebraicClosure (ZMod 2)`, the Deuring curve
`y² + y = x³` has definite quaternion rational endomorphism algebra ramified at `2` and `∞`,
and maximal integral endomorphism order. -/
example :
    let E := deuringNormalForm (0 : AlgebraicClosure (ZMod 2))
    IsQuaternionDefiniteAtPrime 2 (endAlg E) ∧
      TauCeti.IntegralOrder.IsMaximalOrder ℚ (endOrder E) ∧
      Module.finrank ℚ (endAlg E) = 4 ∧
      TauCeti.Algebra.deg ℚ (endAlg E) = 2 := by
  let E := deuringNormalForm (0 : AlgebraicClosure (ZMod 2))
  have hss : E.IsSupersingular 2 :=
    isSupersingular_iff_j_eq_zero_of_char_two.mpr j_deuringNormalForm_zero_of_char_two
  have h := deuring_ratEnd_maximalOrder_of_isSupersingular E hss
  exact ⟨h.1, h.2, endAlg_finrank_eq_four_of_isSupersingular E hss,
    endAlg_deg_eq_two_of_isSupersingular E hss⟩

end

end PaperLib.WeierstrassCurve

end
