module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Positivity
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Finite Rank of Elliptic Curve Homomorphism Modules and Division Algebra Bounds

This module establishes the universal `ℤ`-module rank bound `≤ 4` for elliptic curve
homomorphism modules over algebraically closed fields and the low-dimensional division algebra
criterion for rank `= 4` under standard Lean axioms.

## Main results

- `PaperLib.WeierstrassCurve.exists_zsmul_eq_of_torsionLinearMap_eq_zero`: torsion divisibility
  of homomorphisms vanishing on `W₁[N]`.
- `PaperLib.WeierstrassCurve.isTorsionFree_hom_of_isElliptic`: torsion-freeness of `Hom(W₁, W₂)`
  over any field.
- `PaperLib.WeierstrassCurve.hom_finite_free_finrank_le_four`: `Hom(W₁, W₂)` is finitely
  generated, torsion-free, and free over `ℤ` of rank at most `4`.
- `PaperLib.WeierstrassCurve.divisionRing_comm_of_finrank_lt_four`: every `ℚ`-division algebra
  of dimension `< 4` is commutative.
- `PaperLib.WeierstrassCurve.exists_mul_eq_one_ratEnd_of_ne_zero`: every nonzero element of
  `ℚ ⊗[ℤ] End(W)` has a two-sided inverse via the dual isogeny.
- `PaperLib.WeierstrassCurve.finrank_end_eq_four_of_exists_mul_ne`: noncommutativity of `End(W)`
  implies `Module.finrank ℤ End(W) = 4`.

## References

- M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*,
  Abh. Math. Sem. Hansischen Univ. **14** (1941), 197–272.
- W. C. Waterhouse, *Abelian varieties over finite fields*,
  Ann. Sci. École Norm. Sup. (4) **2** (1969), 521–560.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 106, Springer, 2009.
- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics, vol. 288, Springer, 2021.
-/

public section

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

open TauCeti
open scoped TensorProduct

universe u

noncomputable section

/-! ### Section 1: Torsion divisibility and universal rank `≤ 4` -/

section RankBound

/-- Over an algebraically closed field `Ω`, if `(N : Ω) ≠ 0` and `f : Hom W₁.toAffine W₂.toAffine`
vanishes on `W₁[N]`, then `f = (N : ℤ) • g` for some `g`. -/
theorem exists_zsmul_eq_of_torsionLinearMap_eq_zero {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [DecidableEq Ω] {W₁ W₂ : WeierstrassCurve Ω} [W₁.IsElliptic] [W₂.IsElliptic]
    {N : ℕ} (hN : (N : Ω) ≠ 0) {f : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine}
    (hf : f.torsionLinearMap N = 0) :
    ∃ g : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine, f = (N : ℤ) • g := by
  rcases TauCeti.Isogeny.Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨ψ, rfl⟩
  · exact ⟨0, (smul_zero _).symm⟩
  let p := ringExpChar Ω
  have : ExpChar Ω p := ringExpChar.expChar Ω
  obtain ⟨r, χ, _, rfl⟩ :=
    TauCeti.Isogeny.exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p ψ
  let σ := iterateFrobenius Ω p r
  let W₁' : WeierstrassCurve Ω := W₁.map σ
  let Fr := TauCeti.Isogeny.iterateRelativeFrobeniusIsogeny p W₁.toAffine r
  have hN_int : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ hN (by simp [h0])
  let mulN := TauCeti.Isogeny.mulByIntIsogenyOfNeZero W₁'.toAffine hN_int
  have hcard : Nat.card mulN.ker = mulN.degree := by
    rw [TauCeti.Isogeny.ker_mulByIntIsogeny_eq_torsionBy,
      TauCeti.Isogeny.degree_mulByIntIsogenyOfNeZero W₁' hN_int]
    simpa using Affine.natCard_torsionBy W₁'.toAffine (n := (N : ℤ)) (by simpa using hN)
  have hker_le : mulN.ker ≤ χ.ker := fun Q hQ ↦ by
    rw [TauCeti.Isogeny.mem_ker_mulByIntIsogenyOfNeZero_iff] at hQ
    rw [← (Affine.Point.equivBaseChangeSelf W₁'.toAffine).apply_symm_apply Q,
      χ.mem_ker_iff_toPointHom_eq_zero]
    let Q' : AddSubgroup.torsionBy W₁'.toAffine.Point (N : ℤ) :=
      ⟨(Affine.Point.equivBaseChangeSelf W₁'.toAffine).symm Q,
        (Submodule.mem_torsionBy_iff (N : ℤ) _).mpr
          (by simpa [map_zsmul] using
            congrArg (Affine.Point.equivBaseChangeSelf W₁'.toAffine).symm hQ)⟩
    obtain ⟨P, hP⟩ := (W₁.torsionMapAlong_bijective (f := σ) (N := (N : ℤ))
      (by simpa using hN)).surjective Q'
    have hfP : ((TauCeti.Isogeny.Hom.ofIsogeny (χ.comp Fr)).torsionLinearMap N P :
        W₂.toAffine.Point) = 0 := by rw [hf]; rfl
    rw [TauCeti.Isogeny.Hom.torsionLinearMap_apply, ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
      TauCeti.Isogeny.Hom.comp_pointMap, TauCeti.Isogeny.pointMap_iterateRelativeFrobeniusIsogeny,
      TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      show (P : W₁.toAffine.Point).mapAlong σ σ.injective = Q'.1 by
        simpa [WeierstrassCurve.coe_torsionMapAlong_apply] using congrArg Subtype.val hP] at hfP
    simpa [Q'] using hfP
  obtain ⟨lam, hlam, -⟩ := (TauCeti.Isogeny.existsUnique_comp_eq_iff_ker_le hcard χ).mpr hker_le
  refine ⟨TauCeti.Isogeny.Hom.ofIsogeny (lam.comp Fr), ?_⟩
  change TauCeti.Isogeny.Hom.ofIsogeny (χ.comp Fr) = _
  rw [← hlam, TauCeti.Isogeny.comp_assoc, ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
    ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny]
  dsimp [mulN, TauCeti.Isogeny.mulByIntIsogenyOfNeZero]
  rw [TauCeti.Isogeny.ofIsogeny_mulByIntIsogeny, TauCeti.Isogeny.Hom.zsmul_comp,
    TauCeti.Isogeny.Hom.id_comp, TauCeti.Isogeny.Hom.comp_zsmul,
    TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny]

/-- For any elliptic curve `W₂` over a field `K` and any Weierstrass curve `W₁`,
`TauCeti.Isogeny.Hom W₁ W₂` is a torsion-free `ℤ`-module. -/
theorem isTorsionFree_hom_of_isElliptic {K : Type u} [Field K]
    (W₁ W₂ : WeierstrassCurve.Affine K) [W₂.IsElliptic] :
    Module.IsTorsionFree ℤ (TauCeti.Isogeny.Hom W₁ W₂) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]; intro n f hnf
  by_cases hn : n = 0
  · exact Or.inl hn
  · right; have hdeg := congrArg TauCeti.Isogeny.Hom.degree hnf
    rw [TauCeti.Isogeny.Hom.degree_zsmul, TauCeti.Isogeny.Hom.degree_zero, mul_eq_zero,
      sq_eq_zero_iff, Int.natAbs_eq_zero] at hdeg
    exact (TauCeti.Isogeny.Hom.degree_eq_zero_iff f).mp (hdeg.resolve_left hn)

private lemma degree_sum_eq_polar_sum {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve.Affine K} [W₁.IsElliptic] [W₂.IsElliptic]
    {m : ℕ} (v : Fin m → TauCeti.Isogeny.Hom W₁ W₂) (a : Fin m → ℤ) :
    2 * ((∑ i : Fin m, a i • v i).degree : ℤ) =
      ∑ i : Fin m, ∑ j : Fin m, a i * a j *
        QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom W₁ W₂ ↦ (h.degree : ℤ)) (v i) (v j) := by
  let Q := TauCeti.Isogeny.Hom.degreeForm W₁ W₂; let B := Q.polarBilin
  have h2 : 2 * (Q (∑ i : Fin m, a i • v i)) =
      B (∑ i : Fin m, a i • v i) (∑ j : Fin m, a j • v j) := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
  rw [TauCeti.Isogeny.Hom.degreeForm_apply] at h2
  have hB1 : B (∑ i : Fin m, a i • v i) = ∑ i : Fin m, a i • B (v i) := by
    simp only [map_sum, map_zsmul]
  rw [h2, hB1, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  change a i * (a j * Q.polarBilin (v i) (v j)) = _
  rw [QuadraticMap.polarBilin_apply_apply]; simp only [QuadraticMap.polar,
    TauCeti.Isogeny.Hom.degreeForm_apply, Q]; ring

private def satSubmodule {H : Type*} [AddCommGroup H] {m : ℕ} (v : Fin m → H) :
    Submodule ℤ H where
  carrier := {f : H | ∃ N : ℕ, 0 < N ∧ (N : ℤ) • f ∈ Submodule.span ℤ (Set.range v)}
  add_mem' := by
    rintro f g ⟨N₁, hN₁, hf⟩ ⟨N₂, hN₂, hg⟩; refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, ?_⟩
    rw [Nat.cast_mul, smul_add, show (N₁ : ℤ) * N₂ = N₂ * N₁ from mul_comm _ _, mul_smul,
      show (N₂ : ℤ) * N₁ = N₁ * N₂ from mul_comm _ _, mul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ hg)
  zero_mem' := ⟨1, Nat.one_pos, by rw [smul_zero]; exact Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨N, hN, hf⟩
    exact ⟨N, hN, by rw [smul_comm]; exact Submodule.smul_mem _ c hf⟩

private lemma saturated_finite_free_finrank_eq {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {W₁ W₂ : WeierstrassCurve Ω} [W₁.IsElliptic] [W₂.IsElliptic]
    {m : ℕ} (v : Fin m → TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine)
    (hv : LinearIndependent ℤ v) :
    let U := satSubmodule v
    Module.Finite ℤ U ∧ Module.Free ℤ U ∧ Module.finrank ℤ U = m ∧ m ≤ 4 := by
  intro U
  classical
  let H := TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine
  let _ : Module.IsTorsionFree ℤ H := isTorsionFree_hom_of_isElliptic W₁.toAffine W₂.toAffine
  have hv_mem : ∀ i : Fin m, v i ∈ U := fun i ↦
    ⟨1, Nat.one_pos, by rw [Nat.cast_one, one_smul]; exact Submodule.subset_span ⟨i, rfl⟩⟩
  have hrep : ∀ f : U, ∃ (N : ℕ) (a : Fin m → ℤ),
      0 < N ∧ (N : ℤ) • (f : H) = ∑ i : Fin m, a i • v i := by
    rintro ⟨f, N, hN, hf⟩; obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hf
    exact ⟨N, c, hN, hc.symm⟩
  choose Nf af hNf_pos hNf_eq using hrep
  let coordsFun : U → (Fin m → ℚ) := fun f i ↦ (af f i : ℚ) / (Nf f : ℚ)
  have hcoords_uniq : ∀ (f : U) (N : ℕ) (a : Fin m → ℤ),
      0 < N → (N : ℤ) • (f : H) = ∑ i : Fin m, a i • v i →
      coordsFun f = fun i ↦ (a i : ℚ) / (N : ℚ) := fun f N a hN ha ↦ by
    ext i; dsimp [coordsFun]
    have hzero : ∑ j : Fin m, ((N : ℤ) * af f j - (Nf f : ℤ) * a j) • v j = 0 := by
      simp_rw [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ← hNf_eq f, ← ha]
      rw [smul_comm]; exact sub_self _
    have hcoeff : (N : ℤ) * af f i = (Nf f : ℤ) * a i :=
      sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hzero i)
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (hNf_pos f).ne') (Nat.cast_ne_zero.mpr hN.ne')]
    exact_mod_cast (by linarith : af f i * (N : ℤ) = a i * (Nf f : ℤ))
  let coords : U →ₗ[ℤ] (Fin m → ℚ) :=
    { toFun := coordsFun
      map_add' := fun f g ↦ by
        have hsum : ((Nf f * Nf g : ℕ) : ℤ) • ((f + g : U) : H) =
            ∑ i : Fin m, ((Nf g : ℤ) * af f i + (Nf f : ℤ) * af g i) • v i := by
          rw [Submodule.coe_add, smul_add, Nat.cast_mul]
          have h1 : ((Nf f : ℤ) * Nf g) • (f : H) = ∑ i, ((Nf g : ℤ) * af f i) • v i := by
            rw [mul_comm (Nf f : ℤ), mul_smul, hNf_eq f, Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm
          have h2 : ((Nf f : ℤ) * Nf g) • (g : H) = ∑ i, ((Nf f : ℤ) * af g i) • v i := by
            rw [mul_smul, hNf_eq g, Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm
          rw [h1, h2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm
        rw [hcoords_uniq (f + g) (Nf f * Nf g) _ (Nat.mul_pos (hNf_pos f) (hNf_pos g)) hsum]
        ext i; dsimp [coordsFun]
        have h1 : (Nf f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hNf_pos f).ne'
        have h2 : (Nf g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hNf_pos g).ne'
        push_cast; field_simp
      map_smul' := fun c f ↦ by
        have hsm : (Nf f : ℤ) • ((c • f : U) : H) = ∑ i : Fin m, (c * af f i) • v i := by
          rw [Submodule.coe_smul, smul_comm, hNf_eq f, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm
        rw [hcoords_uniq (c • f) (Nf f) _ (hNf_pos f) hsm]
        ext i; dsimp [coordsFun]; simp only [zsmul_eq_mul, Int.cast_mul, mul_div_assoc] }
  have hcoords_v : ∀ i : Fin m, coords ⟨v i, hv_mem i⟩ = Pi.single i 1 := fun i ↦ by
    change coordsFun ⟨v i, hv_mem i⟩ = _
    rw [hcoords_uniq ⟨v i, hv_mem i⟩ 1 (Pi.single i 1) Nat.one_pos (by simp)]
    ext j; by_cases hj : j = i <;> simp [hj]
  have hcoords_sum : ∀ a : Fin m → ℤ,
      coords ⟨∑ i : Fin m, a i • v i, Submodule.sum_mem _ fun i _ ↦
        U.smul_mem (a i) (hv_mem i)⟩ = fun i ↦ (a i : ℚ) := fun a ↦ by
    have hsum_eq : (⟨∑ i : Fin m, a i • v i, Submodule.sum_mem _ fun i _ ↦
        U.smul_mem (a i) (hv_mem i)⟩ : U) = ∑ i : Fin m, a i • ⟨v i, hv_mem i⟩ := by ext; simp
    rw [hsum_eq, map_sum]; ext i; simp only [Finset.sum_apply, map_zsmul, hcoords_v, zsmul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne (Ne.symm hji)])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  have hdeg_formula : ∀ f : U, ((f : H).degree : ℚ) =
      (1 / 2 : ℚ) * ∑ i : Fin m, ∑ j : Fin m, coords f i * coords f j *
        ((QuadraticMap.polar (fun h : H ↦ (h.degree : ℤ)) (v i) (v j) : ℤ) : ℚ) := fun f ↦ by
    have hN0 : (Nf f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hNf_pos f).ne'
    have hdeg1 : ((Nf f : ℤ) • (f : H)).degree = (Nf f) ^ 2 * (f : H).degree := by
      rw [TauCeti.Isogeny.Hom.degree_zsmul, Int.natAbs_natCast]
    have hdeg2 := degree_sum_eq_polar_sum v (af f); rw [← hNf_eq f, hdeg1] at hdeg2
    have hq := congrArg (Int.cast (R := ℚ)) hdeg2; push_cast at hq
    change ((f : H).degree : ℚ) =
      (1 / 2 : ℚ) * ∑ i : Fin m, ∑ j : Fin m, coordsFun f i * coordsFun f j * _
    dsimp [coordsFun]
    have hsum_div : (∑ i : Fin m, ∑ j : Fin m, (af f i : ℚ) * (af f j : ℚ) *
        ((QuadraticMap.polar (fun h : H ↦ (h.degree : ℤ)) (v i) (v j) : ℤ) : ℚ)) /
        (2 * (Nf f : ℚ) ^ 2) = (1 / 2 : ℚ) * ∑ i : Fin m, ∑ j : Fin m,
        ((af f i : ℚ) / (Nf f : ℚ)) * ((af f j : ℚ) / (Nf f : ℚ)) *
          ((QuadraticMap.polar (fun h : H ↦ (h.degree : ℤ)) (v i) (v j) : ℤ) : ℚ) := by
      rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp
    rw [← hsum_div, ← hq]; field_simp
  have hcoords_inj : Function.Injective coords := fun f₁ f₂ h12 ↦ by
    have hdeg0 : ((f₁ - f₂ : U) : H).degree = 0 := by
      have hd := hdeg_formula (f₁ - f₂)
      simp only [map_sub, h12, sub_self, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
        Nat.cast_eq_zero] at hd; exact hd
    exact sub_eq_zero.mp (Subtype.ext ((TauCeti.Isogeny.Hom.degree_eq_zero_iff _).mp hdeg0))
  let C : ℚ := ∑ i : Fin m, ∑ j : Fin m,
    |((QuadraticMap.polar (fun h : H ↦ (h.degree : ℤ)) (v i) (v j) : ℤ) : ℚ)|
  let K : ℕ := Nat.ceil C + 1; have hKpos : 0 < K := Nat.succ_pos _
  have hKC : C < 2 * (K : ℚ) ^ 2 := by
    have h2 : (1 : ℚ) ≤ K := by exact_mod_cast hKpos
    have h3 : C < K := (Nat.le_ceil C).trans_lt (by push_cast [K]; exact lt_add_one _)
    nlinarith
  let box : U → (Fin m → Fin K) := fun f i ↦
    let r := Int.fract (coords f i)
    have hfl0 : 0 ≤ ⌊(K : ℚ) * r⌋ := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg K)
      (Int.fract_nonneg _))
    have hflK : ⌊(K : ℚ) * r⌋ < (K : ℤ) := Int.floor_lt.mpr (by
      calc (K : ℚ) * r < (K : ℚ) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _)
            (by exact_mod_cast hKpos)
        _ = (K : ℚ) := mul_one _)
    ⟨Int.toNat ⌊(K : ℚ) * r⌋, by omega⟩
  have hbox_sub : ∀ f g : U, box f = box g →
      (f : H) - (g : H) ∈ Submodule.span ℤ (Set.range v) := fun f g hfg ↦ by
    let k : Fin m → ℤ := fun i ↦ ⌊coords f i⌋ - ⌊coords g i⌋
    let vk : U := ⟨∑ i : Fin m, k i • v i,
      Submodule.sum_mem _ fun i _ ↦ U.smul_mem (k i) (hv_mem i)⟩
    let h : U := f - g - vk
    have hh_small : ∀ i : Fin m, |coords h i| < 1 / (K : ℚ) := fun i ↦ by
      have hi := congrArg (fun b : Fin m → Fin K ↦ (b i).1) hfg; dsimp [box] at hi
      set rf := Int.fract (coords f i); set rg := Int.fract (coords g i)
      have h1 : 0 ≤ ⌊(K : ℚ) * rf⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))
      have h2 : 0 ≤ ⌊(K : ℚ) * rg⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))
      have hfl_eq : ⌊(K : ℚ) * rf⌋ = ⌊(K : ℚ) * rg⌋ := by
        have hnat : ⌊(K : ℚ) * rf⌋.toNat = ⌊(K : ℚ) * rg⌋.toNat := hi; omega
      have hcoords_hi : coords h i = rf - rg := by
        rw [show h = f - g - vk from rfl, map_sub, map_sub, Pi.sub_apply, Pi.sub_apply,
          hcoords_sum k]
        dsimp [rf, rg, k]; rw [Int.fract, Int.fract]; push_cast; ring
      rw [hcoords_hi]; have hK_pos_q : (0 : ℚ) < K := by exact_mod_cast hKpos
      have hf_lo := Int.floor_le ((K : ℚ) * rf); have hf_hi := Int.lt_floor_add_one ((K : ℚ) * rf)
      have hg_lo := Int.floor_le ((K : ℚ) * rg); have hg_hi := Int.lt_floor_add_one ((K : ℚ) * rg)
      rw [hfl_eq] at hf_lo hf_hi
      have hKabs : |(K : ℚ) * (rf - rg)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos hK_pos_q] at hKabs; exact (lt_div_iff₀' hK_pos_q).mpr hKabs
    have hdeg_lt : ((h : H).degree : ℚ) < 1 := by
      rw [hdeg_formula h]
      have hle1 : ∑ i : Fin m, ∑ j : Fin m, coords h i * coords h j *
          ((QuadraticMap.polar (fun z : H ↦ (z.degree : ℤ)) (v i) (v j) : ℤ) : ℚ) ≤
          ∑ i : Fin m, ∑ j : Fin m, |coords h i * coords h j *
            ((QuadraticMap.polar (fun z : H ↦ (z.degree : ℤ)) (v i) (v j) : ℤ) : ℚ)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ le_abs_self _
      have hle2 : ∑ i : Fin m, ∑ j : Fin m, |coords h i * coords h j *
            ((QuadraticMap.polar (fun z : H ↦ (z.degree : ℤ)) (v i) (v j) : ℤ) : ℚ)| ≤
          (1 / (K : ℚ) ^ 2) * C := by
        dsimp only [C]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul (hh_small i).le (hh_small j).le
          (abs_nonneg _) (by positivity)).trans_eq (by ring)) (abs_nonneg _)
      exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (hle1.trans hle2)
        (by norm_num : (0 : ℚ) ≤ 1 / 2)).trans_eq (by ring :
          (1 / 2 : ℚ) * ((1 / (K : ℚ) ^ 2) * C) = C / (2 * (K : ℚ) ^ 2)))
        ((div_lt_one (by positivity)).mpr hKC)
    have hh0 : (h : H) = 0 :=
      (TauCeti.Isogeny.Hom.degree_eq_zero_iff _).mp (Nat.lt_one_iff.mp (by exact_mod_cast hdeg_lt))
    rw [show (f : H) - (g : H) = ∑ i : Fin m, k i • v i from
      sub_eq_zero.mp (by simpa [h, vk, Submodule.coe_sub] using hh0)]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let rep : (Fin m → Fin K) → U := fun b ↦
    if hb : ∃ f : U, box f = b then Classical.choose hb else 0
  have hrep_box : ∀ f : U, box (rep (box f)) = box f := fun f ↦ by
    have hb : ∃ g : U, box g = box f := ⟨f, rfl⟩
    have hchoose : rep (box f) = Classical.choose hb := by dsimp only [rep]; split_ifs; rfl
    rw [hchoose]; exact Classical.choose_spec hb
  let genSet : Finset U :=
    Finset.univ.image (fun i : Fin m ↦ (⟨v i, hv_mem i⟩ : U)) ∪ Finset.univ.image rep
  have hgen_span : Submodule.span ℤ (genSet : Set U) = ⊤ := by
    rw [eq_top_iff]; intro f _
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (hbox_sub f (rep (box f)) (hrep_box f).symm)
    rw [show f = rep (box f) + ∑ i : Fin m, c i • (⟨v i, hv_mem i⟩ : U) from Subtype.ext (by
      rw [Submodule.coe_add, Submodule.coe_sum]; simp only [SetLike.val_smul]
      exact sub_eq_iff_eq_add'.mp hc.symm)]
    exact Submodule.add_mem _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have hfinU : Module.Finite ℤ U := ⟨⟨genSet, hgen_span⟩⟩
  have htfU : Module.IsTorsionFree ℤ U := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]; intro n f hnf
    rcases (Module.isTorsionFree_iff_smul_eq_zero.mp ‹Module.IsTorsionFree ℤ H›) n f.1
      (congrArg Subtype.val hnf) with rfl | hf0
    · exact Or.inl rfl
    · exact Or.inr (Subtype.ext hf0)
  have hfreeU : Module.Free ℤ U :=
    Module.free_of_finite_type_torsion_free (s := fun x : genSet ↦ (x : U))
      (by simpa [Subtype.range_coe] using hgen_span)
  have hfinrank_le : Module.finrank ℤ U ≤ m := by
    let bU := Module.finBasis ℤ U
    have hli_Q : LinearIndependent ℚ (fun i ↦ coords (bU i)) := by
      rw [Fintype.linearIndependent_iff]; intro q hq i
      let N : ℕ := ∏ j, (q j).den; have hN : 0 < N := Finset.prod_pos fun j _ ↦ (q j).pos
      have ha : ∀ j, ∃ a : ℤ, q j = (a : ℚ) / (N : ℚ) := fun j ↦ by
        refine ⟨(q j).num * ∏ k ∈ Finset.univ.erase j, (q k).den, ?_⟩
        rw [show N = (q j).den * ∏ k ∈ Finset.univ.erase j, (q k).den from
            (Finset.mul_prod_erase Finset.univ (fun k ↦ (q k).den) (Finset.mem_univ j)).symm,
          Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_div_mul_right _ _
          (Nat.cast_ne_zero.mpr (Finset.prod_pos fun k _ ↦ (q k).pos).ne')]
        exact (Rat.num_div_den (q j)).symm
      choose a ha using ha
      have hsum0 : coords (∑ j, a j • bU j) = 0 := by
        rw [map_sum]; ext k; rw [Finset.sum_apply, Pi.zero_apply]
        simp_rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul]
        have hmul : ∑ j, (a j : ℚ) * coords (bU j) k =
            (N : ℚ) * ∑ j, q j * coords (bU j) k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ha j]; field_simp [(Nat.cast_ne_zero.mpr hN.ne')]
        have hqk := congr_fun hq k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hqk
        rw [hmul, hqk, mul_zero]
      have ha_zero : a i = 0 := Fintype.linearIndependent_iff.mp bU.linearIndependent _
        (hcoords_inj (hsum0.trans (map_zero coords).symm)) i
      rw [ha i, ha_zero, Int.cast_zero, zero_div]
    simpa [Module.finrank_fin_fun] using LinearIndependent.fintype_card_le_finrank hli_Q
  have hfinrank_eq : Module.finrank ℤ U = m := le_antisymm hfinrank_le (by
    simpa using LinearIndependent.fintype_card_le_finrank (by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      exact Fintype.linearIndependent_iff.mp hv _ (by simpa using congrArg Subtype.val hc) i :
      LinearIndependent ℤ (fun i : Fin m ↦ (⟨v i, hv_mem i⟩ : U))))
  let ℓ : ℕ := if (2 : Ω) ≠ 0 then 2 else 3
  have hℓ_prime : ℓ.Prime := by dsimp only [ℓ]; split_ifs; exacts [Nat.prime_two, Nat.prime_three]
  have : Fact ℓ.Prime := ⟨hℓ_prime⟩
  have hℓ_ne : (ℓ : Ω) ≠ 0 := by
    dsimp only [ℓ]; split_ifs with h2
    · exact h2
    · intro h3; exact one_ne_zero (α := Ω) (by linear_combination h3 - not_not.mp h2)
  let eU : U ≃ₗ[ℤ] (Fin m → ℤ) := ((Module.finBasis ℤ U).reindex (finCongr hfinrank_eq)).equivFun
  let eHom : U →+ (Fin m → ℤ) := eU.toAddEquiv.toAddMonoidHom
  let qMap : U →+ (Fin m → ZMod ℓ) :=
    { toFun := fun u i ↦ (eHom u i : ZMod ℓ)
      map_zero' := by ext i; simp [eHom.map_zero]
      map_add' := fun u₁ u₂ ↦ by ext i; simp [eHom.map_add] }
  have hq_surj : Function.Surjective qMap := fun w ↦ ⟨eU.symm fun i ↦ (w i).val, by
    ext i; change ((eU (eU.symm fun j ↦ (w j).val)) i : ZMod ℓ) = w i
    rw [eU.apply_symm_apply]; simp⟩
  let T₁ := AddSubgroup.torsionBy W₁.toAffine.Point (ℓ : ℤ)
  let T₂ := AddSubgroup.torsionBy W₂.toAffine.Point (ℓ : ℤ)
  let ψ : U →+ (T₁ →ₗ[ZMod ℓ] T₂) :=
    { toFun := fun u ↦ (u : H).torsionLinearMap ℓ
      map_zero' := TauCeti.Isogeny.Hom.torsionLinearMap_zero ℓ
      map_add' := fun u₁ u₂ ↦ by
        change ((u₁ : H) + (u₂ : H)).torsionLinearMap ℓ = _
        rw [TauCeti.Isogeny.Hom.torsionLinearMap_add] }
  have hker_eq : qMap.ker = ψ.ker := by
    ext u; simp only [AddMonoidHom.mem_ker]; constructor
    · intro hu
      choose c hc using fun i : Fin m ↦
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp (congr_fun hu i)
      let w : U := eU.symm c
      have hmul : u = (ℓ : ℤ) • w := eU.injective (funext fun i ↦ by
        change eHom u i = eHom ((ℓ : ℤ) • w) i; rw [eHom.map_zsmul]
        change _ = (ℓ : ℤ) * (eU (eU.symm c)) i; rw [eU.apply_symm_apply]; exact hc i)
      rw [hmul]; change ((ℓ : ℤ) • (w : H)).torsionLinearMap ℓ = 0
      rw [TauCeti.Isogeny.Hom.torsionLinearMap_zsmul]; ext P; simp
    · intro hu; obtain ⟨g, hg⟩ := exists_zsmul_eq_of_torsionLinearMap_eq_zero hℓ_ne hu
      have hg_mem : g ∈ U := by
        obtain ⟨N, hN, hNu⟩ := u.2; refine ⟨N * ℓ, Nat.mul_pos hN hℓ_prime.pos, ?_⟩
        rw [Nat.cast_mul, mul_smul, ← hg]; exact hNu
      rw [show u = (ℓ : ℤ) • (⟨g, hg_mem⟩ : U) from Subtype.ext hg]; ext i
      change (eHom ((ℓ : ℤ) • (⟨g, hg_mem⟩ : U)) i : ZMod ℓ) = 0
      rw [eHom.map_zsmul, Pi.smul_apply, zsmul_eq_mul]; simp
  let eQuot : U ⧸ ψ.ker ≃+ (Fin m → ZMod ℓ) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker_eq).symm.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective qMap hq_surj)
  have hcard_quot : Nat.card (U ⧸ ψ.ker) = ℓ ^ m := by
    rw [Nat.card_congr eQuot.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  obtain ⟨b₁⟩ := W₁.nonempty_basis_torsionBy ℓ hℓ_ne
  obtain ⟨b₂⟩ := W₂.nonempty_basis_torsionBy ℓ hℓ_ne
  have hcard_lin : Nat.card (T₁ →ₗ[ZMod ℓ] T₂) = ℓ ^ 4 := by
    rw [Nat.card_congr ((LinearMap.toMatrix b₁ b₂).toEquiv.trans Matrix.of.symm),
      Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; ring
  have hfin_lin : Finite (T₁ →ₗ[ZMod ℓ] T₂) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_lin]; exact pow_ne_zero 4 hℓ_prime.ne_zero)
  have hle_card : ℓ ^ m ≤ ℓ ^ 4 := by
    rw [← hcard_quot, ← hcard_lin]
    exact Nat.card_le_card_of_injective _ (QuotientAddGroup.kerLift_injective ψ)
  exact ⟨hfinU, hfreeU, hfinrank_eq, by
    by_contra hm_gt
    exact absurd hle_card (not_le_of_gt (Nat.pow_lt_pow_right hℓ_prime.one_lt (by omega : 4 < m)))⟩

/-- For any elliptic curves `W₁ W₂` over an algebraically closed field `Ω`,
`TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine` is finitely generated, torsion-free, and free of
`ℤ`-rank at most `4`. -/
theorem hom_finite_free_finrank_le_four {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (W₁ W₂ : WeierstrassCurve Ω) [W₁.IsElliptic] [W₂.IsElliptic] :
    Module.Finite ℤ (TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) ∧
      Module.IsTorsionFree ℤ (TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) ∧
      Module.Free ℤ (TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) ∧
      Module.finrank ℤ (TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) ≤ 4 := by
  classical
  let H := TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine
  let P : ℕ → Prop := fun m ↦ ∃ v : Fin m → H, LinearIndependent ℤ v
  have hex : ∃ k, ¬ P k := ⟨5, fun ⟨v, hv⟩ ↦ by
    have := (saturated_finite_free_finrank_eq v hv).2.2.2; omega⟩
  let k := Nat.find hex
  have hk_not : ¬ P k := Nat.find_spec hex
  have hk0 : k ≠ 0 := fun h0 ↦ hk_not (h0 ▸ ⟨Fin.elim0, linearIndependent_empty_type⟩)
  let m := k - 1
  have hPm : P m := not_not.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos))
  have hP_succ : ¬ P (m + 1) := (show m + 1 = k by omega) ▸ hk_not
  obtain ⟨v, hv⟩ := hPm
  let U := satSubmodule v
  have hU_top : U = ⊤ := by
    rw [eq_top_iff]; intro f _; by_contra hfU; apply hP_succ; refine ⟨Fin.snoc v f, ?_⟩
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc' : (∑ i : Fin m, c i.castSucc • v i) + c (Fin.last m) • f = 0 := by
      simpa [Fin.sum_univ_castSucc] using hc
    have hlast : c (Fin.last m) = 0 := by
      by_contra hc_ne
      let N := (c (Fin.last m)).natAbs
      have hsum_mem : -(c (Fin.last m) • f) ∈ Submodule.span ℤ (Set.range v) := by
        rw [(eq_neg_of_add_eq_zero_left hc').symm]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hf_mem : (N : ℤ) • f ∈ Submodule.span ℤ (Set.range v) := by
        rcases Int.natAbs_eq (c (Fin.last m)) with hpos | hneg
        · rw [show (N : ℤ) • f = -(-(c (Fin.last m) • f)) by rw [neg_neg, ← hpos]]
          exact Submodule.neg_mem _ hsum_mem
        · rw [show (N : ℤ) • f = -(c (Fin.last m) • f) by rw [← neg_smul, hneg, neg_neg]]
          exact hsum_mem
      exact hfU ⟨N, Int.natAbs_pos.mpr hc_ne, hf_mem⟩
    rw [hlast, zero_smul, add_zero] at hc'
    exact Fin.lastCases hlast (Fintype.linearIndependent_iff.mp hv _ hc')
  obtain ⟨hfinU, hfreeU, hrankU, hm4⟩ := saturated_finite_free_finrank_eq v hv
  let eU : U ≃ₗ[ℤ] H := (LinearEquiv.ofEq U ⊤ hU_top).trans Submodule.topEquiv
  exact ⟨Module.Finite.equiv eU, isTorsionFree_hom_of_isElliptic W₁.toAffine W₂.toAffine,
    Module.Free.of_equiv eU, by rw [← eU.finrank_eq, hrankU]; exact hm4⟩

end RankBound

/-! ### Section 2: Low-dimensional division algebras and rational endomorphisms -/

section DivisionAlgebraComm

/-- Any finite-dimensional division `ℚ`-algebra of dimension `< 4` is commutative. -/
theorem divisionRing_comm_of_finrank_lt_four {D : Type*} [DivisionRing D] [Algebra ℚ D]
    [FiniteDimensional ℚ D] (hdim : Module.finrank ℚ D < 4) (x y : D) :
    x * y = y * x := by
  let S : Subalgebra ℚ D := Algebra.adjoin ℚ ({x} : Set D)
  have hx_comm : ∀ a ∈ S, x * a = a * x := fun a ha ↦ by
    induction ha using Algebra.adjoin_induction with
    | mem _ hz => obtain rfl : _ = x := hz; rfl
    | algebraMap q => exact (Algebra.commutes q x).symm
    | add _ _ _ _ ha hb => rw [mul_add, add_mul, ha, hb]
    | mul _ _ _ _ ha hb => rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  have hcommS : ∀ a b : S, a * b = b * a := fun a b ↦ Subtype.ext <| by
    rcases b with ⟨b, hb⟩; suffices b * a.1 = a.1 * b from this.symm
    induction hb using Algebra.adjoin_induction with
    | mem _ hz => obtain rfl : _ = x := hz; exact hx_comm a.1 a.2
    | algebraMap q => exact Algebra.commutes q a.1
    | add _ _ _ _ hu hv => rw [mul_add, add_mul, hu, hv]
    | mul u v _ _ hu hv => rw [mul_assoc u v a.1, hv, ← mul_assoc, hu, mul_assoc]
  let _ : CommRing S := { toRing := S.toRing, mul_comm := hcommS }
  let _ : IsDomain S := NoZeroDivisors.to_isDomain _
  let _ : DivisionRing S := divisionRingOfFiniteDimensional ℚ S
  let _ : Field S := { (inferInstance : DivisionRing S), (inferInstance : CommRing S) with }
  let _ : Module S D :=
    { smul := fun s d ↦ (s : D) * d
      one_smul := fun d ↦ by change (1 : D) * d = d; exact one_mul d
      mul_smul := fun s₁ s₂ d ↦
        show ((s₁ * s₂ : S) : D) * d = (s₁ : D) * ((s₂ : D) * d) from by simp [mul_assoc]
      smul_zero := fun s ↦ by change (s : D) * 0 = 0; exact mul_zero _
      smul_add := fun s d₁ d₂ ↦ by change (s : D) * (d₁ + d₂) = _; exact mul_add _ _ _
      add_smul := fun s₁ s₂ d ↦
        show ((s₁ + s₂ : S) : D) * d = (s₁ : D) * d + (s₂ : D) * d from by simp [add_mul]
      zero_smul := fun d ↦ by change (0 : D) * d = 0; exact zero_mul d }
  let _ : IsScalarTower ℚ S D :=
    ⟨fun q s d ↦ by change ((q • s : S) : D) * d = q • ((s : D) * d); simp⟩
  have _ : Module.Finite S D := Module.Finite.of_restrictScalars_finite ℚ S D
  have _ : Module.Free S D := Module.Free.of_divisionRing S D
  have htower : Module.finrank ℚ S * Module.finrank S D = Module.finrank ℚ D :=
    Module.finrank_mul_finrank ℚ S D
  have hposS : 0 < Module.finrank ℚ S := Module.finrank_pos
  have hposSD : 0 < Module.finrank S D := Module.finrank_pos
  by_cases h1 : Module.finrank ℚ S = 1
  · have hbot_sub : (⊥ : Subalgebra ℚ D).toSubmodule = S.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq (fun _ ⟨q, hq⟩ ↦ hq ▸ S.algebraMap_mem q) (by simp [h1])
    obtain ⟨q, rfl⟩ := (hbot_sub ▸ Algebra.subset_adjoin rfl : x ∈ (⊥ : Subalgebra ℚ D).toSubmodule)
    exact Algebra.commutes q y
  · have hge2 : 2 ≤ Module.finrank ℚ S := by omega
    have hSD1 : Module.finrank S D = 1 := by nlinarith
    rw [hSD1, mul_one] at htower
    have hyS : y ∈ S := by
      change y ∈ S.toSubmodule
      rw [Submodule.eq_top_of_finrank_eq (S := S.toSubmodule) htower]
      exact Submodule.mem_top
    exact congrArg Subtype.val (hcommS ⟨x, Algebra.subset_adjoin rfl⟩ ⟨y, hyS⟩)

/-- Every nonzero element of `ℚ ⊗[ℤ] End(W)` has a two-sided inverse constructed via the dual
isogeny. -/
theorem exists_mul_eq_one_ratEnd_of_ne_zero {K : Type u} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    {x : ℚ ⊗[ℤ] TauCeti.Isogeny.Hom W.toAffine W.toAffine} (hx : x ≠ 0) :
    ∃ y : ℚ ⊗[ℤ] TauCeti.Isogeny.Hom W.toAffine W.toAffine, x * y = 1 ∧ y * x = 1 := by
  let H := TauCeti.Isogeny.Hom W.toAffine W.toAffine
  have hrepr : ∀ z : ℚ ⊗[ℤ] H, ∃ (N : ℕ) (φ : H), 0 < N ∧ (N : ℚ) • z = (1 : ℚ) ⊗ₜ[ℤ] φ := by
    intro z; induction z using TensorProduct.inductionOn with
    | tmul q f =>
      exact ⟨q.den, q.num • f, q.pos, by
        rw [TensorProduct.smul_tmul', smul_eq_mul, Rat.den_mul_eq_num, ← zsmul_one,
          TensorProduct.smul_tmul]⟩
    | add x₁ x₂ ih₁ ih₂ =>
      obtain ⟨N₁, φ₁, hN₁, hz₁⟩ := ih₁; obtain ⟨N₂, φ₂, hN₂, hz₂⟩ := ih₂
      refine ⟨N₁ * N₂, (N₂ : ℤ) • φ₁ + (N₁ : ℤ) • φ₂, Nat.mul_pos hN₁ hN₂, ?_⟩
      have hs1 : ((N₁ * N₂ : ℕ) : ℚ) • x₁ = (N₂ : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] φ₁) := by
        rw [Nat.cast_mul, mul_comm (N₁ : ℚ), mul_smul, hz₁]
      have hs2 : ((N₁ * N₂ : ℕ) : ℚ) • x₂ = (N₁ : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] φ₂) := by
        rw [Nat.cast_mul, mul_smul, hz₂]
      rw [smul_add, hs1, hs2, ← Int.cast_natCast N₂, ← Int.cast_natCast N₁,
        Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', TensorProduct.smul_tmul, TensorProduct.smul_tmul,
        TensorProduct.tmul_add]
  obtain ⟨N, φ, hN, hNφ⟩ := hrepr x
  have hφ0 : φ ≠ 0 := fun h0 ↦ hx (smul_right_injective _
    (Nat.cast_ne_zero.mpr hN.ne' : (N : ℚ) ≠ 0) (by subst h0; simpa using hNφ))
  have hd_ne : (φ.degree : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((TauCeti.Isogeny.Hom.degree_eq_zero_iff φ).not.mpr hφ0)
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let y : ℚ ⊗[ℤ] H := ((N : ℚ) / (φ.degree : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] φ.dual)
  have hd_eq : (1 : ℚ) ⊗ₜ[ℤ] ((φ.degree : ℕ) • (1 : H)) =
      (φ.degree : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (1 : H)) := by
    calc (1 : ℚ) ⊗ₜ[ℤ] ((φ.degree : ℕ) • (1 : H))
        = (1 : ℚ) ⊗ₜ[ℤ] (((φ.degree : ℕ) : ℤ) • (1 : H)) := by rw [← natCast_zsmul]
      _ = (((φ.degree : ℕ) : ℤ) • (1 : ℚ)) ⊗ₜ[ℤ] (1 : H) := by rw [← TensorProduct.smul_tmul]
      _ = ((φ.degree : ℚ) • (1 : ℚ)) ⊗ₜ[ℤ] (1 : H) := by
          rw [zsmul_one, Int.cast_natCast, smul_eq_mul, mul_one]
      _ = (φ.degree : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (1 : H)) := by rw [TensorProduct.smul_tmul']
  refine ⟨y, ?_, ?_⟩
  · rw [show x = (N : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] φ) by rw [← hNφ, inv_smul_smul₀ hN_ne]]
    dsimp [y]
    rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.comp_dual_self,
      ← TauCeti.Isogeny.Hom.one_def, hd_eq, smul_smul,
      show ((N : ℚ)⁻¹ * ((N : ℚ) / (φ.degree : ℚ))) * (φ.degree : ℚ) = 1 by field_simp,
      one_smul, ← Algebra.TensorProduct.one_def]
  · rw [show x = (N : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] φ) by rw [← hNφ, inv_smul_smul₀ hN_ne]]
    dsimp [y]
    rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.dual_comp_self,
      ← TauCeti.Isogeny.Hom.one_def, hd_eq, smul_smul,
      show (((N : ℚ) / (φ.degree : ℚ)) * (N : ℚ)⁻¹) * (φ.degree : ℚ) = 1 by field_simp,
      one_smul, ← Algebra.TensorProduct.one_def]

/-- If `End(W)` is noncommutative over an algebraically closed field `Ω`, then its `ℤ`-rank is
exactly `4`. -/
theorem finrank_end_eq_four_of_exists_mul_ne {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (W : WeierstrassCurve Ω) [W.IsElliptic]
    (hne : ∃ f g : TauCeti.Isogeny.Hom W.toAffine W.toAffine, f * g ≠ g * f) :
    Module.finrank ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 4 := by
  obtain ⟨_, _, _, hle4⟩ := hom_finite_free_finrank_le_four W W
  let H := TauCeti.Isogeny.Hom W.toAffine W.toAffine; let D := ℚ ⊗[ℤ] H
  let _ := isTorsionFree_hom_of_isElliptic W.toAffine W.toAffine
  have hinj : Function.Injective (fun φ : H ↦ ((1 : ℚ) ⊗ₜ[ℤ] φ : D)) := fun f g heq ↦
    (TensorProduct.lid ℤ _).symm.injective (Module.Flat.rTensor_preserves_injective_linearMap
      (M := H) (Algebra.linearMap ℤ ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))
      (by simpa using heq))
  have _ : Nontrivial D := ⟨⟨0, 1, fun h ↦ zero_ne_one (α := H) (hinj (by simp at h))⟩⟩
  have _ : IsDomain D := by
    let _ : NoZeroDivisors D := ⟨fun {a b} hab ↦ by
      by_contra hne0; push Not at hne0
      obtain ⟨ia, -, hia⟩ := exists_mul_eq_one_ratEnd_of_ne_zero W hne0.1
      obtain ⟨ib, hib, -⟩ := exists_mul_eq_one_ratEnd_of_ne_zero W hne0.2
      exact one_ne_zero (calc (1 : D) = (ia * a) * (b * ib) := by rw [hia, hib, one_mul]
        _ = ia * (a * b) * ib := by simp only [mul_assoc]
        _ = 0 := by rw [hab, mul_zero, zero_mul])⟩
    exact NoZeroDivisors.to_isDomain D
  let _ : DivisionRing D := divisionRingOfFiniteDimensional ℚ D
  have hrankD : Module.finrank ℚ D = Module.finrank ℤ H :=
    Module.finrank_baseChange (R := ℚ) (S := ℤ) (M' := H)
  have hnot_lt : ¬ Module.finrank ℚ D < 4 := fun hlt ↦ by
    obtain ⟨f, g, hfg⟩ := hne
    have hcomm := divisionRing_comm_of_finrank_lt_four hlt ((1 : ℚ) ⊗ₜ[ℤ] f) ((1 : ℚ) ⊗ₜ[ℤ] g)
    change ((1 : ℚ) ⊗ₜ[ℤ] f) * ((1 : ℚ) ⊗ₜ[ℤ] g) =
        ((1 : ℚ) ⊗ₜ[ℤ] g) * ((1 : ℚ) ⊗ₜ[ℤ] f) at hcomm
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hcomm
    exact hfg (hinj hcomm)
  dsimp only [H] at hrankD; omega

end DivisionAlgebraComm

end

end PaperLib.WeierstrassCurve

end
