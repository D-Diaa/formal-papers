/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import PaperLib.AlgebraicGeometry.AbelianVariety.HondaTate
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveFrobeniusTrace

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Algebraic Weight-`w` Purity, Tensor/Exterior Powers, and Anti-Intertwiners

This module develops the standalone linear-algebraic calculus of weight-`w` pure polynomials and
endomorphisms over characteristic-zero fields under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Polynomial purity & Weil numbers**: square-norm formulas (`norm_eq_sqrt_of_weight_one`),
  Weil `q`-number recognition (`isWeilNumber_of_isIntegralPurePolyOfWeight_one`), finite products
  (`isPurePolyOfWeight_finset_prod`), and power descent (`IsPurePolyOfWeight.comp_X_pow`,
  `IsIntegralPurePolyOfWeight.comp_X_pow`).
* **Endomorphism purity operations**: surjective intertwiners, restrictions, quotients,
  subquotients, finite direct sums (`IsEndPureOfWeight.pi`), power descent and ascent
  (`IsEndPureOfWeight.of_pow`, `IsEndPureOfWeight.pow`), commuting products
  (`IsEndPureOfWeight.mul_of_commute`), tensor products (`IsEndPureOfWeight.tensorProduct`),
  iterated tensor powers (`TensorPow`, `tensorPowerMap`, `IsEndPureOfWeight.tensorPower`), and
  exterior powers (`ExteriorPower`, `exteriorPowerMap`, `IsEndPureOfWeight.exteriorPower`).
* **Anti-intertwiners, polarizations & inverse sign reversal**: proves
  `IsEndPureOfWeight.of_injective_anti_intertwiner`, yielding both the arithmetic-Frobenius /
  inverse weight negation (`IsEndPureOfWeight.of_inv`: weight `w` → `-w`) and weight-`1`
  polarization transfer (`IsEndPureOfWeight.of_polarization_intertwiner`).

## References
* A. Weil, *Variétés abéliennes et courbes algébriques*, Hermann, Paris (1948).
* D. Mumford, *Abelian Varieties*, Oxford Univ. Press (1970), §21.
* J. S. Milne, *Abelian Varieties*, *Arithmetic Geometry*, Springer (1986), Ch. V, §19.
-/

public section
noncomputable section

open CategoryTheory Polynomial
open TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped BigOperators TensorProduct

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

universe v w

section LinearPurity

private lemma aeval_intCast {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (P : Polynomial ℤ) :
    Polynomial.aeval x (P.map (Int.castRingHom ℚ)) = Polynomial.aeval x P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1; exact RingHom.ext_int _ _

/-- Every complex root `z` of a weight-`1` pure polynomial satisfies `‖z‖ = √q ∧ ‖z‖ ^ 2 = q`. -/
theorem IsPurePolyOfWeight.norm_eq_sqrt_of_weight_one {q : ℕ} {P : Polynomial ℚ}
    (hP : IsPurePolyOfWeight q 1 P) {z : ℂ} (hz : Polynomial.aeval z P = 0) :
    ‖z‖ = Real.sqrt (q : ℝ) ∧ ‖z‖ ^ 2 = (q : ℝ) :=
  have h1 : ‖z‖ = Real.sqrt (q : ℝ) := by simpa [Real.sqrt_eq_rpow] using hP.2.2 z hz
  ⟨h1, by rw [h1, Real.sq_sqrt (Nat.cast_nonneg q)]⟩

/-- Every root `π : AlgebraicClosure ℚ` of an integral weight-`1` pure polynomial is a Weil
`q`-number (`AbelianVariety.IsWeilNumber q π`). -/
theorem isWeilNumber_of_isIntegralPurePolyOfWeight_one {q : ℕ} {P : Polynomial ℤ}
    (hP : IsIntegralPurePolyOfWeight q 1 P) {π : AlgebraicClosure ℚ}
    (hπ : Polynomial.aeval π P = 0) : IsWeilNumber q π := by
  rw [isWeilNumber_iff]; refine ⟨hP.1, ⟨P, hP.2.1, hπ⟩, fun z hz ↦ ?_⟩
  obtain ⟨g, hg⟩ := minpoly.dvd ℚ π (by rwa [aeval_intCast])
  exact (hP.map_rat.norm_eq_sqrt_of_weight_one (by rw [hg, map_mul, hz, zero_mul])).1

/-- A finite product of weight-`w` pure polynomials is pure of weight `w`. -/
theorem isPurePolyOfWeight_finset_prod {ι : Type*} {q : ℕ} (hq : 0 < q) (w : ℤ)
    (s : Finset ι) (P : ι → Polynomial ℚ) (hP : ∀ i ∈ s, IsPurePolyOfWeight q w (P i)) :
    IsPurePolyOfWeight q w (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hq, Polynomial.monic_one, fun z hz ↦ by simp at hz⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP := hP a (Finset.mem_insert_self a s)
    have hsP := ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    exact ⟨hq, haP.2.1.mul hsP.2.1, fun z hz ↦ by
      rw [map_mul, mul_eq_zero] at hz; exact hz.elim (haP.2.2 z) (hsP.2.2 z)⟩

/-- Power descent: if `P(X)` is pure of weight `w` for `q ^ m` (`0 < m`), `P(X ^ m)` is pure
for `q`. -/
theorem IsPurePolyOfWeight.comp_X_pow {q m : ℕ} (hq : 0 < q) (hm : 0 < m) {w : ℤ}
    {P : Polynomial ℚ} (hP : IsPurePolyOfWeight (q ^ m) w P) :
    IsPurePolyOfWeight q w (P.comp (Polynomial.X ^ m)) := by
  refine ⟨hq, hP.2.1.comp (Polynomial.monic_X_pow m) (by simp [hm.ne']), fun z hz ↦ ?_⟩
  rw [Polynomial.aeval_comp, Polynomial.aeval_X_pow] at hz; have hzm := hP.2.2 (z ^ m) hz
  rw [norm_pow, Nat.cast_pow, ← Real.rpow_natCast (q : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg q),
    mul_comm (m : ℝ), Real.rpow_mul (Nat.cast_nonneg q), Real.rpow_natCast] at hzm
  exact (pow_left_inj₀ (norm_nonneg z) (Real.rpow_nonneg (Nat.cast_nonneg q) _) hm.ne').mp hzm

/-- Integral power descent: if `P ∈ ℤ[X]` is pure of weight `w` for `q ^ m` (`0 < m`), then
`P(X ^ m)` is pure for `q`. -/
theorem IsIntegralPurePolyOfWeight.comp_X_pow {q m : ℕ} (hq : 0 < q) (hm : 0 < m) {w : ℤ}
    {P : Polynomial ℤ} (hP : IsIntegralPurePolyOfWeight (q ^ m) w P) :
    IsIntegralPurePolyOfWeight q w (P.comp (Polynomial.X ^ m)) :=
  ⟨hq, hP.2.1.comp (Polynomial.monic_X_pow m) (by simp [hm.ne']), fun z hz ↦
    (hP.map_rat.comp_X_pow hq hm).2.2 z (by simpa only [Polynomial.aeval_comp,
      Polynomial.aeval_X_pow, aeval_intCast] using hz)⟩

private lemma aeval_intertwine {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (F : Module.End K V) (G : Module.End K W) (φ : V →ₗ[K] W)
    (hφ : ∀ v, φ (F v) = G (φ v)) (Q : Polynomial K) (v : V) :
    φ (Polynomial.aeval F Q v) = Polynomial.aeval G Q (φ v) := by
  have hpow (n : ℕ) (v : V) : φ ((F ^ n) v) = (G ^ n) (φ v) := by
    induction n generalizing v with | zero => rfl | succ n ih => simp [pow_succ', hφ, ih]
  induction Q using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => simp [h₁, h₂] | monomial n c => simp [Algebra.algebraMap_eq_smul_one, hpow]

section LinearEnd
variable {q : ℕ} {w : ℤ} {K V W : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Purity transports forward along any surjective intertwining `K`-linear map. -/
theorem IsEndPureOfWeight.of_surjective_intertwiner {F : Module.End K V} {G : Module.End K W}
    (hF : IsEndPureOfWeight q w F) (φ : V →ₗ[K] W) (hsurj : Function.Surjective φ)
    (hcomm : ∀ v, φ (F v) = G (φ v)) : IsEndPureOfWeight q w G :=
  let ⟨P, hP, hFP⟩ := hF
  ⟨P, hP, LinearMap.ext fun y ↦ let ⟨v, hv⟩ := hsurj y; by
    rw [← hv, ← aeval_intertwine F G φ hcomm, hFP]; simp⟩

/-- Restriction to an `F`-stable submodule preserves weight-`w` purity. -/
theorem IsEndPureOfWeight.restrict {F : Module.End K V} (hF : IsEndPureOfWeight q w F)
    {S : Submodule K V} (hS : ∀ v ∈ S, F v ∈ S) : IsEndPureOfWeight q w (F.restrict hS) :=
  hF.of_injective_intertwiner S.subtype Subtype.val_injective fun _ ↦ rfl

/-- The quotient endomorphism modulo an `F`-stable submodule preserves weight-`w` purity. -/
theorem IsEndPureOfWeight.quotient {F : Module.End K V} (hF : IsEndPureOfWeight q w F)
    {S : Submodule K V} (hS : ∀ v ∈ S, F v ∈ S) :
    IsEndPureOfWeight q w (Submodule.mapQ S S F (fun v hv ↦ hS v hv)) :=
  hF.of_surjective_intertwiner S.mkQ (Submodule.mkQ_surjective S) fun _ ↦ rfl

/-- Any subquotient `S₂ / S₁` (`S₁ ≤ S₂` both `F`-stable) inherits weight-`w` purity. -/
theorem IsEndPureOfWeight.subquotient {F : Module.End K V} (hF : IsEndPureOfWeight q w F)
    {S₁ S₂ : Submodule K V} (hS₁ : ∀ v ∈ S₁, F v ∈ S₁) (hS₂ : ∀ v ∈ S₂, F v ∈ S₂) :
    let T : Submodule K S₂ := S₁.comap S₂.subtype
    IsEndPureOfWeight q w (Submodule.mapQ T T (F.restrict hS₂) (fun v hv ↦ hS₁ v.1 hv)) :=
  (hF.restrict hS₂).quotient (fun v hv ↦ hS₁ v.1 hv)

/-- Power descent: if `F ^ m` (`0 < m`) is pure of weight `w` for `q ^ m`, `F` is pure for `q`. -/
theorem IsEndPureOfWeight.of_pow {m : ℕ} (hq : 0 < q) (hm : 0 < m) {F : Module.End K V}
    (hFm : IsEndPureOfWeight (q ^ m) w (F ^ m)) : IsEndPureOfWeight q w F :=
  let ⟨P, hP, hFP⟩ := hFm
  ⟨P.comp (Polynomial.X ^ m), hP.comp_X_pow hq hm, by
    rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, Polynomial.aeval_comp,
      Polynomial.aeval_X_pow, hFP]⟩
end LinearEnd

/-- A finite product (direct sum) of weight-`w` pure endomorphisms is pure of weight `w`. -/
theorem IsEndPureOfWeight.pi {ι : Type*} [Finite ι] {q : ℕ} (hq : 0 < q) {w : ℤ} {K : Type*}
    [Field K] [CharZero K] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {F : ∀ i, Module.End K (V i)} (hF : ∀ i, IsEndPureOfWeight q w (F i)) :
    IsEndPureOfWeight q w (LinearMap.pi fun i ↦ (F i).comp (LinearMap.proj i)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι; choose P hP hPF using hF
  refine ⟨∏ i : ι, P i, isPurePolyOfWeight_finset_prod hq w Finset.univ P (fun i _ ↦ hP i), ?_⟩
  let G := LinearMap.pi fun i ↦ (F i).comp (LinearMap.proj i)
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change LinearMap.proj (R := K) (φ := V) i (Polynomial.aeval G _ v) = 0
  rw [aeval_intertwine G (F i) (LinearMap.proj i) (fun _ ↦ rfl), Polynomial.map_prod]
  obtain ⟨R, hR⟩ := Finset.dvd_prod_of_mem (fun j ↦ (P j).map (algebraMap ℚ K)) (Finset.mem_univ i)
  rw [hR, map_mul, mul_apply_eq_comp, hPF i, LinearMap.zero_apply]

private lemma aeval_lmul_eq_zero_and_roots {P₁ P₂ : Polynomial ℚ} (hP₁ : P₁.Monic)
    (hP₂ : P₂.Monic) :
    let B := AdjoinRoot P₁ ⊗[ℚ] AdjoinRoot P₂; let u := AdjoinRoot.root P₁ ⊗ₜ[ℚ] AdjoinRoot.root P₂
    let _ : Module.Finite ℚ (AdjoinRoot P₁) := (AdjoinRoot.powerBasis' hP₁).finite
    let _ : Module.Finite ℚ (AdjoinRoot P₂) := (AdjoinRoot.powerBasis' hP₂).finite
    let _ : Module.Free ℚ B := Module.Free.of_divisionRing ℚ B
    let Q := (Algebra.lmul ℚ B u).charpoly
    Q.Monic ∧ Polynomial.aeval u Q = 0 ∧ ∀ z : ℂ, Polynomial.aeval z Q = 0 →
      ∃ α β : ℂ, Polynomial.aeval α P₁ = 0 ∧ Polynomial.aeval β P₂ = 0 ∧ z = α * β := by
  classical
  let A₁ := AdjoinRoot P₁; let A₂ := AdjoinRoot P₂; let B := A₁ ⊗[ℚ] A₂
  let u : B := AdjoinRoot.root P₁ ⊗ₜ[ℚ] AdjoinRoot.root P₂
  have _ : Module.Finite ℚ A₁ := (AdjoinRoot.powerBasis' hP₁).finite
  have _ : Module.Finite ℚ A₂ := (AdjoinRoot.powerBasis' hP₂).finite
  have _ : Module.Free ℚ B := Module.Free.of_divisionRing ℚ B
  refine ⟨LinearMap.charpoly_monic _, ?_, fun z hz ↦ ?_⟩
  · have hpow (n : ℕ) : ((Algebra.lmul ℚ B u) ^ n) 1 = u ^ n := by induction n with
      | zero => rfl | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']; rfl
    have hmul (R : Polynomial ℚ) : (Polynomial.aeval (Algebra.lmul ℚ B u) R) 1 =
        Polynomial.aeval u R := by induction R using Polynomial.induction_on' with
      | add _ _ hp hq => rw [map_add, LinearMap.add_apply, hp, hq, map_add]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply, hpow,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [← hmul, LinearMap.aeval_self_charpoly]; rfl
  · let Bℂ := ℂ ⊗[ℚ] B; have _ : Module.Finite ℂ Bℂ := inferInstance
    let uℂ : Bℂ := 1 ⊗ₜ[ℚ] u; let Lℂ : Module.End ℂ Bℂ := (Algebra.lmul ℚ B u).baseChange ℂ
    have hLℂ : Lℂ = Algebra.lmul ℂ Bℂ uℂ := LinearMap.ext fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul c b => change c ⊗ₜ[ℚ] (u * b) = (1 : ℂ) ⊗ₜ[ℚ] u * (c ⊗ₜ[ℚ] b)
                    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | add _ _ hx hy => simp [map_add, hx, hy]
    obtain ⟨w, hw⟩ := (show Lℂ.HasEigenvalue z by rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
      Polynomial.IsRoot.def, LinearMap.charpoly_baseChange, Polynomial.eval_map]; exact hz)
      |>.exists_hasEigenvector
    have hnu : ¬ IsUnit (algebraMap ℂ Bℂ z - uℂ) := fun ⟨v, hv⟩ ↦ hw.2 <| by
      have h0 : (algebraMap ℂ Bℂ z - uℂ) * w = 0 := by
        rw [sub_mul, ← Algebra.smul_def, show uℂ * w = Lℂ w from by rw [hLℂ]; rfl,
          hw.apply_eq_smul, sub_self]
      simpa [← mul_assoc, ← hv] using congrArg (v⁻¹.1 * ·) h0
    obtain ⟨𝔪, _, hle⟩ := Ideal.exists_le_maximal _ (fun h ↦ hnu (Ideal.span_singleton_eq_top.mp h))
    let _ : Field (Bℂ ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have hsurjF : Function.Surjective (algebraMap ℂ (Bℂ ⧸ 𝔪)) := fun y ↦ by
      have hint := Algebra.IsIntegral.isIntegral (R := ℂ) y
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly ℂ y) (ne_of_gt (minpoly.degree_pos hint))
      obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.mp <| ((minpoly.irreducible hint)
        |>.isUnit_or_isUnit hg).resolve_left fun h ↦ by
          have := Polynomial.natDegree_eq_zero_of_isUnit h; simp at this
      have h0 := minpoly.aeval ℂ y; rw [hg, map_mul, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, Polynomial.aeval_C, mul_eq_zero] at h0
      exact ⟨c, (sub_eq_zero.mp (h0.resolve_right (by simpa using ha.ne_zero))).symm⟩
    let eF := AlgEquiv.ofBijective (Algebra.ofId ℂ (Bℂ ⧸ 𝔪))
      ⟨(algebraMap ℂ (Bℂ ⧸ 𝔪)).injective, hsurjF⟩
    let χ : Bℂ →ₐ[ℂ] ℂ := eF.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ 𝔪)
    let j₁ : A₁ →ₐ[ℚ] Bℂ := Algebra.TensorProduct.includeRight.comp
      Algebra.TensorProduct.includeLeft
    let j₂ : A₂ →ₐ[ℚ] Bℂ := Algebra.TensorProduct.includeRight.comp
      Algebra.TensorProduct.includeRight
    refine ⟨χ (j₁ (AdjoinRoot.root P₁)), χ (j₂ (AdjoinRoot.root P₂)), ?_, ?_, ?_⟩
    · have h1 := congrArg ((χ.restrictScalars ℚ).comp j₁) (AdjoinRoot.aeval_eq P₁)
      rwa [← Polynomial.aeval_algHom_apply, AdjoinRoot.mk_self, map_zero] at h1
    · have h1 := congrArg ((χ.restrictScalars ℚ).comp j₂) (AdjoinRoot.aeval_eq P₂)
      rwa [← Polynomial.aeval_algHom_apply, AdjoinRoot.mk_self, map_zero] at h1
    · have h0 : χ (algebraMap ℂ Bℂ z - uℂ) = 0 :=
        (congrArg eF.symm (Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span rfl)))).trans
          (map_zero _)
      have hu_eq : uℂ = j₁ (AdjoinRoot.root P₁) * j₂ (AdjoinRoot.root P₂) := by
        change (1 : ℂ) ⊗ₜ[ℚ] (AdjoinRoot.root P₁ ⊗ₜ[ℚ] AdjoinRoot.root P₂) =
          ((1 : ℂ) ⊗ₜ[ℚ] (AdjoinRoot.root P₁ ⊗ₜ[ℚ] (1 : A₂))) *
            ((1 : ℂ) ⊗ₜ[ℚ] ((1 : A₁) ⊗ₜ[ℚ] AdjoinRoot.root P₂))
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [map_sub, χ.commutes, hu_eq, map_mul] at h0; exact sub_eq_zero.mp h0

/-- **Commuting product purity**: if `F, G ∈ End_K(V)` commute and are pure of weights `w₁, w₂`
relative to `q`, then `F * G` is pure of weight `w₁ + w₂` relative to `q`. -/
theorem IsEndPureOfWeight.mul_of_commute {q : ℕ} {w₁ w₂ : ℤ} {K V : Type*} [Field K]
    [CharZero K] [AddCommGroup V] [Module K V] {F G : Module.End K V}
    (hcomm : Commute F G) (hF : IsEndPureOfWeight q w₁ F) (hG : IsEndPureOfWeight q w₂ G) :
    IsEndPureOfWeight q (w₁ + w₂) (F * G) := by
  obtain ⟨P₁, hP₁, hFP₁⟩ := hF; obtain ⟨P₂, hP₂, hGP₂⟩ := hG
  have hres := aeval_lmul_eq_zero_and_roots hP₁.2.1 hP₂.2.1
  let A₁ := AdjoinRoot P₁; let A₂ := AdjoinRoot P₂; let B := A₁ ⊗[ℚ] A₂
  let u : B := AdjoinRoot.root P₁ ⊗ₜ[ℚ] AdjoinRoot.root P₂
  have _ : Module.Finite ℚ A₁ := (AdjoinRoot.powerBasis' hP₁.2.1).finite
  have _ : Module.Finite ℚ A₂ := (AdjoinRoot.powerBasis' hP₂.2.1).finite
  have _ : Module.Free ℚ B := Module.Free.of_divisionRing ℚ B
  refine ⟨(Algebra.lmul ℚ B u).charpoly, ⟨hP₁.1, hres.1, fun z hz ↦ ?_⟩, ?_⟩
  · obtain ⟨α, β, hα, hβ, rfl⟩ := hres.2.2 z hz
    rw [norm_mul, hP₁.2.2 α hα, hP₂.2.2 β hβ, ← Real.rpow_add (Nat.cast_pos.mpr hP₁.1)]
    congr 1; push_cast; ring
  · let _ : Algebra ℚ (Module.End K V) := Algebra.compHom _ (algebraMap ℚ K)
    have _ : IsScalarTower ℚ K (Module.End K V) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hF_Q : Polynomial.aeval F P₁ = 0 := by rwa [← Polynomial.aeval_map_algebraMap K]
    have hG_Q : Polynomial.aeval G P₂ = 0 := by rwa [← Polynomial.aeval_map_algebraMap K]
    let S := Algebra.adjoin ℚ ({F, G} : Set (Module.End K V))
    have hcommS : ∀ a ∈ S, ∀ b ∈ S, Commute a b := fun a ha b hb ↦ by
      refine Algebra.adjoin_induction (fun x hx ↦ ?_) (fun r ↦ Algebra.commute_algebraMap_left r b)
        (fun _ _ _ _ hx hy ↦ hx.add_left hy) (fun _ _ _ _ hx hy ↦ hx.mul_left hy) ha
      refine Algebra.adjoin_induction (fun y hy ↦ ?_) (fun r ↦ Algebra.commute_algebraMap_right r x)
        (fun _ _ _ _ hx hy ↦ hx.add_right hy) (fun _ _ _ _ hx hy ↦ hx.mul_right hy) hb
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | rfl | exact hcomm | exact hcomm.symm
    let _ : CommRing S :=
      { (inferInstance : Ring S) with mul_comm := fun x y ↦ Subtype.ext (hcommS x.1 x.2 y.1 y.2) }
    let F' : S := ⟨F, Algebra.subset_adjoin (by simp)⟩
    let G' : S := ⟨G, Algebra.subset_adjoin (by simp)⟩
    have hF' : Polynomial.eval₂ (Algebra.ofId ℚ S) F' P₁ = 0 := Subtype.ext <| by
      change S.val (Polynomial.aeval F' P₁) = 0; rw [← Polynomial.aeval_algHom_apply]; exact hF_Q
    have hG' : Polynomial.eval₂ (Algebra.ofId ℚ S) G' P₂ = 0 := Subtype.ext <| by
      change S.val (Polynomial.aeval G' P₂) = 0; rw [← Polynomial.aeval_algHom_apply]; exact hG_Q
    let Ψ : B →ₐ[ℚ] S := Algebra.TensorProduct.lift
      (AdjoinRoot.liftAlgHom P₁ (Algebra.ofId ℚ S) F' hF')
      (AdjoinRoot.liftAlgHom P₂ (Algebra.ofId ℚ S) G' hG') fun _ _ ↦ Commute.all _ _
    have hΨu : S.val (Ψ u) = F * G := by
      rw [show Ψ u = F' * G' by
        rw [Algebra.TensorProduct.lift_tmul, AdjoinRoot.liftAlgHom_root,
          AdjoinRoot.liftAlgHom_root]]; rfl
    have h0 := congrArg (S.val.comp Ψ) hres.2.1
    rw [← Polynomial.aeval_algHom_apply, AlgHom.comp_apply, hΨu, map_zero] at h0
    simpa only [Polynomial.aeval_map_algebraMap] using h0

/-- **Power ascent**: if `F` is pure of weight `w` relative to `q`, then `F ^ m` is pure of
weight `w` relative to `q ^ m` (equivalently weight `m * w` relative to `q`). -/
theorem IsEndPureOfWeight.pow {q : ℕ} {w : ℤ} {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {F : Module.End K V} (hF : IsEndPureOfWeight q w F) (m : ℕ) :
    IsEndPureOfWeight (q ^ m) w (F ^ m) := by
  have hmul : ∀ n : ℕ, IsEndPureOfWeight q ((n : ℤ) * w) (F ^ n) := fun n ↦ by
    induction n with
    | zero =>
      obtain ⟨_, hP, -⟩ := hF
      refine ⟨Polynomial.X - 1, ⟨hP.1, Polynomial.monic_X_sub_C 1, fun z hz ↦ ?_⟩, ?_⟩
      · simp only [map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at hz; simp [hz]
      · simp
    | succ r ih =>
      have hw : (r : ℤ) * w + w = ((r + 1 : ℕ) : ℤ) * w := by push_cast; ring
      rw [pow_succ, ← hw]
      exact IsEndPureOfWeight.mul_of_commute (Commute.pow_left rfl r) ih hF
  obtain ⟨P, hP, hFP⟩ := hmul m
  refine ⟨P, ⟨pow_pos hP.1 m, hP.2.1, fun z hz ↦ ?_⟩, hFP⟩
  rw [hP.2.2 z hz, Nat.cast_pow, ← Real.rpow_natCast (q : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1; push_cast; ring

/-- **Tensor product purity**: `F ⊗ G` is pure of weight `w₁ + w₂` relative to `q`. -/
theorem IsEndPureOfWeight.tensorProduct {q : ℕ} {w₁ w₂ : ℤ} {K V W : Type*} [Field K]
    [CharZero K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {F : Module.End K V} {G : Module.End K W} (hF : IsEndPureOfWeight q w₁ F)
    (hG : IsEndPureOfWeight q w₂ G) : IsEndPureOfWeight q (w₁ + w₂) (TensorProduct.map F G) := by
  let φL : Module.End K V →ₐ[K] Module.End K (V ⊗[K] W) :=
    { toFun := (TensorProduct.map · LinearMap.id), map_one' := TensorProduct.ext' fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp
      map_zero' := TensorProduct.ext' fun _ _ ↦ by simp
      map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.add_tmul]
      commutes' := fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul'] }
  let φR : Module.End K W →ₐ[K] Module.End K (V ⊗[K] W) :=
    { toFun := (TensorProduct.map LinearMap.id ·), map_one' := TensorProduct.ext' fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp
      map_zero' := TensorProduct.ext' fun _ _ ↦ by simp
      map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.tmul_add]
      commutes' := fun _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [Algebra.algebraMap_eq_smul_one] }
  have hFL : IsEndPureOfWeight q w₁ (φL F) := let ⟨P, hP, hFP⟩ := hF; ⟨P, hP, by
    rw [Polynomial.aeval_algHom_apply, hFP, map_zero]⟩
  have hGR : IsEndPureOfWeight q w₂ (φR G) := let ⟨P, hP, hGP⟩ := hG; ⟨P, hP, by
    rw [Polynomial.aeval_algHom_apply, hGP, map_zero]⟩
  have hcomm : Commute (φL F) (φR G) :=
    TensorProduct.ext' fun _ _ ↦ by simp [φL, φR]
  have hprod : φL F * φR G = TensorProduct.map F G :=
    TensorProduct.ext' fun _ _ ↦ by simp [φL, φR]
  exact hprod ▸ IsEndPureOfWeight.mul_of_commute hcomm hFL hGR

section TensorExt
variable (K : Type v) [Field K] (V : Type w) [AddCommGroup V] [Module K V]

/-- Recursive `r`-fold tensor power object `V^{⊗ r}` in `ModuleCat K`. -/
@[expose] def tensorPowObj : ℕ → ModuleCat.{max v w} K
  | 0 => ModuleCat.of K (ULift.{w} K) | r + 1 => ModuleCat.of K (V ⊗[K] tensorPowObj r)

/-- The `r`-fold tensor power `V^{⊗ r}` over a field `K`. -/
abbrev TensorPow (r : ℕ) : Type (max v w) := tensorPowObj K V r

/-- The `r`-th exterior power `⋀^r V` inside `ExteriorAlgebra K V`. -/
@[expose] def ExteriorPower (r : ℕ) : Submodule K (ExteriorAlgebra K V) :=
  (LinearMap.range (ExteriorAlgebra.ι K (M := V))) ^ r

variable {K V}

/-- The induced `r`-fold tensor-power endomorphism `F^{⊗ r}` on `TensorPow K V r`. -/
@[expose] def tensorPowerMap : (r : ℕ) → Module.End K V → Module.End K (TensorPow K V r)
  | 0, _ => LinearMap.id | r + 1, F => TensorProduct.map F (tensorPowerMap r F)

/-- Base case of `tensorPowerMap` in degree `0`. -/
@[simp] theorem tensorPowerMap_zero (F : Module.End K V) :
    tensorPowerMap 0 F = LinearMap.id := rfl

/-- Recursive step of `tensorPowerMap` in degree `r + 1`. -/
@[simp] theorem tensorPowerMap_succ (r : ℕ) (F : Module.End K V) :
    tensorPowerMap (r + 1) F = TensorProduct.map F (tensorPowerMap r F) := rfl

/-- **`r`-fold tensor power purity**: `F^{⊗ r}` is pure of weight `r * w` relative to `q`. -/
theorem IsEndPureOfWeight.tensorPower {q : ℕ} {w : ℤ} [CharZero K] {F : Module.End K V}
    (hF : IsEndPureOfWeight q w F) (r : ℕ) :
    IsEndPureOfWeight q ((r : ℤ) * w) (tensorPowerMap r F) := by
  induction r with
  | zero =>
    obtain ⟨_, hP, -⟩ := hF
    refine ⟨Polynomial.X - 1, ⟨hP.1, Polynomial.monic_X_sub_C 1, fun z hz ↦ ?_⟩, ?_⟩
    · simp only [map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at hz; simp [hz]
    · simp [tensorPowerMap, Module.End.one_eq_id]
  | succ r ih =>
    have hw : w + (r : ℤ) * w = ((r + 1 : ℕ) : ℤ) * w := by push_cast; ring
    have hFG := by simpa only [hw] using hF.tensorProduct ih
    let φ : TensorPow K V (r + 1) →ₗ[K] V ⊗[K] TensorPow K V r :=
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact hFG.of_injective_intertwiner φ (fun _ _ h ↦ h) fun _ ↦ rfl

/-- `ExteriorAlgebra.map F` preserves `ExteriorPower K V r`. -/
theorem exteriorAlgebra_map_mem_exteriorPower (F : Module.End K V) (r : ℕ) {x : ExteriorAlgebra K V}
    (hx : x ∈ ExteriorPower K V r) : ExteriorAlgebra.map F x ∈ ExteriorPower K V r := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap c => rw [AlgHom.commutes]; exact Submodule.algebraMap_mem c
  | add _ _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | mem_mul _ ha _ _ _ hb =>
    obtain ⟨v, rfl⟩ := ha; rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorPower, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ (F v)) hb

/-- The induced `r`-th exterior power endomorphism `⋀^r F` on `ExteriorPower K V r`. -/
@[expose] def exteriorPowerMap (r : ℕ) (F : Module.End K V) : Module.End K (ExteriorPower K V r) :=
  (ExteriorAlgebra.map F).toLinearMap.restrict
    fun _ hx ↦ exteriorAlgebra_map_mem_exteriorPower F r hx

/-- Underlying action of `exteriorPowerMap r F` in `ExteriorAlgebra K V`. -/
@[simp] theorem coe_exteriorPowerMap_apply (r : ℕ) (F : Module.End K V)
    (x : ExteriorPower K V r) : (exteriorPowerMap r F x : ExteriorAlgebra K V) =
      ExteriorAlgebra.map F x.1 := rfl

private def tensorPowToExt : (r : ℕ) → TensorPow K V r →ₗ[K] ExteriorAlgebra K V
  | 0 => (Algebra.linearMap K (ExteriorAlgebra K V)).comp ULift.moduleEquiv.toLinearMap
  | r + 1 => TensorProduct.lift
      { toFun := fun v ↦ (LinearMap.mulLeft K (ExteriorAlgebra.ι K v)).comp (tensorPowToExt r)
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_mul]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] }

private lemma tensorPowToExt_mem : ∀ (r : ℕ) (x : TensorPow K V r),
    tensorPowToExt r x ∈ ExteriorPower K V r
  | 0, c => by rw [ExteriorPower, pow_zero]; exact Submodule.algebraMap_mem c.down
  | r + 1, x => by induction x using TensorProduct.inductionOn with
    | tmul v y =>
      change ExteriorAlgebra.ι K v * tensorPowToExt r y ∈ _; rw [ExteriorPower, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) (tensorPowToExt_mem r y)
    | add a b ha hb => exact (map_add (tensorPowToExt (r + 1)) (a : TensorPow K V (r + 1)) b) ▸
        Submodule.add_mem _ ha hb

private lemma tensorPowToExt_surj (r : ℕ) :
    ∀ x ∈ ExteriorPower K V r, ∃ t : TensorPow K V r, tensorPowToExt r t = x := by
  intro x hx; induction hx using Submodule.pow_induction_on_left' with
  | algebraMap c => exact ⟨ULift.up c, rfl⟩
  | add _ _ _ _ _ ha hb =>
    obtain ⟨ta, rfl⟩ := ha; obtain ⟨tb, rfl⟩ := hb; exact ⟨ta + tb, map_add _ _ _⟩
  | mem_mul _ ha _ _ _ hb => obtain ⟨v, rfl⟩ := ha; obtain ⟨tb, rfl⟩ := hb; exact ⟨v ⊗ₜ[K] tb, rfl⟩

private lemma tensorPowToExt_comm (F : Module.End K V) : ∀ (r : ℕ) (t : TensorPow K V r),
    tensorPowToExt r (tensorPowerMap r F t) = ExteriorAlgebra.map F (tensorPowToExt r t)
  | 0, c => (AlgHom.commutes (ExteriorAlgebra.map F) c.down).symm
  | r + 1, t => by induction t using TensorProduct.inductionOn with
    | tmul v y =>
      change ExteriorAlgebra.ι K (F v) * tensorPowToExt r (tensorPowerMap r F y) =
        ExteriorAlgebra.map F (ExteriorAlgebra.ι K v * tensorPowToExt r y)
      rw [map_mul, ExteriorAlgebra.map_apply_ι, tensorPowToExt_comm F r y]
    | add a b ha hb =>
      let a' : TensorPow K V (r + 1) := a; let b' : TensorPow K V (r + 1) := b
      change tensorPowToExt (r + 1) (tensorPowerMap (r + 1) F (a' + b')) =
        ExteriorAlgebra.map F (tensorPowToExt (r + 1) (a' + b'))
      rw [map_add, map_add, map_add, ha, hb, map_add]

/-- **`r`-th exterior power purity**: `⋀^r F` is pure of weight `r * w` relative to `q`. -/
theorem IsEndPureOfWeight.exteriorPower {q : ℕ} {w : ℤ} [CharZero K] {F : Module.End K V}
    (hF : IsEndPureOfWeight q w F) (r : ℕ) :
    IsEndPureOfWeight q ((r : ℤ) * w) (exteriorPowerMap r F) :=
  (hF.tensorPower r).of_surjective_intertwiner
    ((tensorPowToExt r).codRestrict (ExteriorPower K V r) (tensorPowToExt_mem r))
    (fun ⟨x, hx⟩ ↦ let ⟨t, ht⟩ := tensorPowToExt_surj r x hx; ⟨t, Subtype.ext ht⟩)
    (fun t ↦ Subtype.ext (tensorPowToExt_comm F r t))

end TensorExt

/-- **Anti-intertwining purity transfer** (covers both arithmetic-Frobenius inversion `s = 0` and
polarization pullback `s = 1`): if `F : Module.End K W` is pure of weight `w` relative to `q`,
`φ : V →ₗ[K] W` is injective, and `∀ v, F (φ (G v)) = ((q : K) ^ s) • φ v`, then `G` is pure of
weight `2 * s - w` relative to `q`. -/
theorem IsEndPureOfWeight.of_injective_anti_intertwiner {q : ℕ} {w : ℤ} {s : ℕ}
    {K V W : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {F : Module.End K W} {G : Module.End K V}
    (hF : IsEndPureOfWeight q w F) (φ : V →ₗ[K] W) (hinj : Function.Injective φ)
    (hcomm : ∀ v : V, F (φ (G v)) = ((q : K) ^ s) • φ v) :
    IsEndPureOfWeight q (2 * (s : ℤ) - w) G := by
  obtain ⟨P, hP, hFP⟩ := hF
  have hqpos : 0 < q := hP.1; have hq_pos_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
  have ha0_ne : P.coeff 0 ≠ 0 := fun h0 ↦ by
    have hnorm := hP.2.2 0 (by rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, h0, map_zero])
    rw [norm_zero] at hnorm; exact (Real.rpow_pos_of_pos hq_pos_real _).ne hnorm
  let d := P.natDegree
  let R : Polynomial ℚ := ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (P.coeff k * (q : ℚ) ^ (s * k)) * Polynomial.X ^ (d - k)
  let Q : Polynomial ℚ := Polynomial.C (P.coeff 0)⁻¹ * R
  have hR_coeff_d : R.coeff d = P.coeff 0 := by
    change Polynomial.lcoeff ℚ d R = P.coeff 0; dsimp only [R]
    rw [map_sum, Finset.sum_range_succ']
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Nat.sub_zero, ite_true, mul_one, mul_zero, pow_zero]
    rw [Finset.sum_eq_zero fun k hk ↦ by
      have hne : d ≠ d - (k + 1) := by have := Finset.mem_range.mp hk; omega
      simp [hne], zero_add]
  have hR_natDeg : R.natDegree = d := le_antisymm
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le (d - k)).trans (Nat.sub_le d k)))
    (Polynomial.le_natDegree_of_ne_zero (hR_coeff_d.symm ▸ ha0_ne))
  have hQ_mon : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff,
      Polynomial.natDegree_C_mul (inv_ne_zero ha0_ne), hR_natDeg, Polynomial.coeff_C_mul,
      hR_coeff_d, inv_mul_cancel₀ ha0_ne]
  have hQ_pure : IsPurePolyOfWeight q (2 * (s : ℤ) - w) Q := by
    refine ⟨hqpos, hQ_mon, fun z hz ↦ ?_⟩
    have hzR : Polynomial.aeval z R = 0 :=
      (mul_eq_zero.mp (by simpa [Q, map_mul, Polynomial.aeval_C] using hz)).resolve_left
        (inv_ne_zero ((map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr ha0_ne))
    have hz_ne : z ≠ 0 := fun hz0 ↦ by
      subst hz0; have hev0 : Polynomial.aeval (0 : ℂ) R = (q : ℂ) ^ (s * d) := by
        dsimp only [R]; rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
          have hpos : 0 < d - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
          rw [map_mul, map_pow, Polynomial.aeval_X, zero_pow hpos.ne', mul_zero],
          zero_add, Nat.sub_self, pow_zero, mul_one, Polynomial.aeval_C, P.coeff_natDegree,
          hP.2.1.leadingCoeff, one_mul, map_pow, map_natCast]
      rw [hev0] at hzR; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hqpos.ne') hzR
    have hPz : Polynomial.aeval ((q : ℂ) ^ s / z) P = 0 := by
      have hmul : z ^ d * Polynomial.aeval ((q : ℂ) ^ s / z) P = Polynomial.aeval z R := by
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.mul_sum]
        simp only [R, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          map_natCast]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [div_pow, ← pow_mul, Algebra.smul_def,
          show z ^ d = z ^ k * z ^ (d - k) by rw [← pow_add, Nat.add_sub_of_le hkd]]
        field_simp [pow_ne_zero k hz_ne]
      rw [hzR] at hmul; exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero d hz_ne)
    have hnorm := hP.2.2 ((q : ℂ) ^ s / z) hPz
    rw [norm_div, norm_pow, Complex.norm_natCast] at hnorm
    have hnz : ‖z‖ = (q : ℝ) ^ s / (q : ℝ) ^ ((w : ℝ) / 2) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hq_pos_real _).ne', mul_comm,
        ← eq_div_iff (norm_ne_zero_iff.mpr hz_ne)]
      exact hnorm.symm
    rw [hnz, ← Real.rpow_natCast (q : ℝ) s, ← Real.rpow_sub hq_pos_real]
    congr 1; push_cast; ring
  have hQ_ann : Polynomial.aeval G (Q.map (algebraMap ℚ K)) = 0 := by
    have hstep : ∀ k ≤ d, ∀ v : V,
        (F ^ k) (φ ((G ^ d) v)) = ((q : K) ^ (s * k)) • φ ((G ^ (d - k)) v) := fun k hk ↦ by
      induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v; have hkd : k ≤ d := Nat.le_of_succ_le hk
        have hsub : d - k = (d - (k + 1)) + 1 := by omega
        rw [pow_succ', mul_apply_eq_comp, ih hkd v, map_smul, hsub, pow_succ',
          mul_apply_eq_comp, hcomm, smul_smul, ← pow_add, Nat.mul_succ, add_comm]
    apply LinearMap.ext; intro v; apply hinj; change φ _ = φ 0; rw [map_zero]
    rw [show Q.map (algebraMap ℚ K) =
        Polynomial.C (algebraMap ℚ K (P.coeff 0))⁻¹ * R.map (algebraMap ℚ K) by simp [Q],
      map_mul, Polynomial.aeval_C, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, map_smul]
    suffices hR0 : φ ((Polynomial.aeval G (R.map (algebraMap ℚ K))) v) = 0 by rw [hR0, smul_zero]
    have hP_deg : (P.map (algebraMap ℚ K)).natDegree = d :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective P
    have hReq : φ ((Polynomial.aeval G (R.map (algebraMap ℚ K))) v) =
        (Polynomial.aeval F (P.map (algebraMap ℚ K))) (φ ((G ^ d) v)) := by
      have hR_map : R.map (algebraMap ℚ K) = ∑ k ∈ Finset.range (d + 1),
          Polynomial.C (algebraMap ℚ K (P.coeff k) * (q : K) ^ (s * k)) *
            Polynomial.X ^ (d - k) := by
        simp only [R, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, map_mul, map_pow, map_natCast, Polynomial.map_natCast]
      rw [hR_map, map_sum, LinearMap.sum_apply, map_sum,
        Polynomial.aeval_eq_sum_range' (hP_deg ▸ Nat.lt_succ_self d), LinearMap.sum_apply]
      refine Finset.sum_congr (by rw [hP_deg]) fun k hk ↦ ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (by rwa [hP_deg] at hk))
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_apply_eq_comp,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, map_smul,
        Polynomial.coeff_map, hstep k hkd v, smul_smul]
      rw [_root_.smul_pow, one_pow, LinearMap.smul_apply, one_apply_eq_self, map_smul, smul_smul]
    rw [hReq, hFP]; rfl
  exact ⟨Q, hQ_pure, hQ_ann⟩

/-- **Arithmetic-Frobenius / Inverse Purity**: if `F` is pure of weight `w` relative to `q` and
`F * G = 1`, then `G` is pure of weight `-w` relative to `q` (`‖z‖ = q ^ (-w / 2)`). -/
theorem IsEndPureOfWeight.of_inv {q : ℕ} {w : ℤ} {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {F G : Module.End K V}
    (hF : IsEndPureOfWeight q w F) (hFG : F * G = 1) : IsEndPureOfWeight q (-w) G := by
  have h := IsEndPureOfWeight.of_injective_anti_intertwiner (s := 0) hF LinearMap.id
    Function.injective_id fun v ↦ by
      change (F * G) v = ((q : K) ^ 0) • v; rw [hFG, pow_zero, one_smul]; rfl
  simpa using h

/-- **Polarization Weight-`1` Transfer**: if `F` is pure of weight `1` relative to `q`, `φ` is
injective, and `F (φ (G v)) = q • φ v`, then `G` is also pure of weight `1` relative to `q`. -/
theorem IsEndPureOfWeight.of_polarization_intertwiner {q : ℕ}
    {K V W : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {F : Module.End K W} {G : Module.End K V}
    (hF : IsEndPureOfWeight q 1 F) (φ : V →ₗ[K] W) (hinj : Function.Injective φ)
    (hcomm : ∀ v : V, F (φ (G v)) = (q : K) • φ v) : IsEndPureOfWeight q 1 G := by
  have h := IsEndPureOfWeight.of_injective_anti_intertwiner (s := 1) hF φ hinj
    (by simpa using hcomm)
  simpa using h

end LinearPurity

end PaperLib.AlgebraicGeometry.Cohomology.Etale
