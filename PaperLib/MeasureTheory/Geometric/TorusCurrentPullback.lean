/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.TorusCurrent

import PaperLib.MeasureTheory.Geometric.TorusCurrentHodge
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Scalar Covering Trace and Scalar Pullback on Torus Currents

Covering-map fiber trace on smooth differential forms and dual scalar pullback `[a]^*` on smooth
real `k`-currents on the unit `n`-torus `UnitAddTorus (Fin n) = (ℝ / ℤ)^n`, extending
`PaperLib.MeasureTheory.Geometric.TorusCurrent`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `MeasureTheory.TorusCurrent.scalarFormTrace`: the scaled fiber trace on smooth `m`-forms on
  `UnitAddTorus (Fin n)`, summing over all `a^n` preimages of multiplication by `a` with weight
  `a^(-m)`.
* `MeasureTheory.TorusCurrent.scalarPullback`: the dual scalar covering pullback `[a]^*` on smooth
  `k`-currents on `UnitAddTorus (Fin n)` (totalized to `0` for `k > n`).

## Main results

* `MeasureTheory.TorusCurrent.scalarFormTrace_apply_coe`: pointwise formula for
  `scalarFormTrace` at a lifted point.
* `MeasureTheory.TorusCurrent.scalarPullback_apply`,
  `MeasureTheory.TorusCurrent.scalarPullback_of_gt`: evaluation of `scalarPullback` in degrees
  `k ≤ n` and vanishing for `k > n`.
* `MeasureTheory.TorusCurrent.extDeriv_scalarPullback`: commutation of `[a]^*` with the exterior
  derivative on torus currents.
* `MeasureTheory.TorusCurrent.scalarPullback_diracCurrent_zero`: pullback of the Dirac current at
  `0` as the sum of Dirac currents over the `a`-torsion subgroup.
* `MeasureTheory.TorusCurrent.integrable_comp_nsmul`: integrability preservation under
  multiplication by a positive integer `a`.
* `MeasureTheory.TorusCurrent.scalarPullback_formCurrent_top`,
  `MeasureTheory.TorusCurrent.scalarPullback_fnCurrent`: action on the top volume current and on
  integrable function `0`-currents.
* `MeasureTheory.TorusCurrent.scalarPullback_comm_matrixPushforward`,
  `MeasureTheory.TorusCurrent.scalarPullback_comm_scalarPushforward_of_coprime`: commutation of
  `[a]^*` with coprime integer-matrix and scalar pushforwards.

## References

* G. de Rham, *Differentiable Manifolds: Forms, Currents, Harmonic Forms*, Grundlehren der
  mathematischen Wissenschaften 266, Springer-Verlag, 1984.
* H. Federer, *Geometric Measure Theory*, Springer-Verlag, 1996,
  `doi:10.1007/978-3-642-62010-2`.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1994,
  `doi:10.1002/9781118032527`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Matrix

namespace MeasureTheory

namespace TorusCurrent

private abbrev toTorus {n : ℕ} (x : Fin n → ℝ) : UnitAddTorus (Fin n) :=
  fun i ↦ (x i : UnitAddCircle)

private theorem contMDiff_toTorus {n : ℕ} :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) (torusModel n) ∞ (toTorus (n := n)) :=
  contMDiff_pi_iff.2 fun i ↦
    (AddCircle.contMDiff_coe 1 ∞).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contMDiff

private theorem sum_torusForm_apply {ι : Type*} {n m : ℕ} (s : Finset ι)
    (F : ι → TorusForm n m) (x : UnitAddTorus (Fin n))
    (v : Fin m → TangentSpace (torusModel n) x) :
    (∑ i ∈ s, F i).1 x v = ∑ i ∈ s, (F i).1 x v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((F a).1 x v + ·) ih

private theorem matrixMap_coe {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (t : Fin n → ℝ) :
    matrixMap A (toTorus t) = toTorus (A.map ((↑) : ℤ → ℝ) *ᵥ t) := by
  funext i
  simp only [matrixMap_apply, toTorus, Matrix.mulVec, dotProduct, Matrix.map_apply,
    ← zsmul_eq_mul, QuotientAddGroup.mk_sum, AddCircle.coe_zsmul]

private def finEquivZMod (a : ℕ) [NeZero a] : Fin a ≃ ZMod a where
  toFun j := (j : ZMod a)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.2)
  right_inv x := ZMod.natCast_zmod_val x

private def torShift {n a : ℕ} (j : Fin n → Fin a) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (x i + (j i : ℝ)) / (a : ℝ)

private theorem contDiff_torShift {n a : ℕ} (j : Fin n → Fin a) :
    ContDiff ℝ ∞ (torShift j) :=
  contDiff_pi.2 fun i ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff).add
      contDiff_const).div_const (a : ℝ)

private theorem torShift_eq_add_smul {n a : ℕ} (j : Fin n → Fin a) :
    torShift j =
      fun y ↦ (((a : ℝ)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) y +
        fun i ↦ (j i : ℝ) / (a : ℝ) :=
  funext fun y ↦ funext fun i ↦ by
    simp only [torShift, _root_.smul_apply, ContinuousLinearMap.id_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    ring

private theorem toTorus_div_eq_of_zmod_eq {n a : ℕ} (ha : 0 < a) (u : Fin n → ℝ)
    {z₁ z₂ : Fin n → ℤ} (hz : ∀ i, (z₁ i : ZMod a) = (z₂ i : ZMod a)) :
    toTorus (fun i ↦ (u i + (z₁ i : ℝ)) / (a : ℝ)) =
      toTorus (fun i ↦ (u i + (z₂ i : ℝ)) / (a : ℝ)) := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt ha)
  funext i
  have hdvd : (a : ℤ) ∣ z₁ i - z₂ i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hz i, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hdiff : (u i + (z₁ i : ℝ)) / (a : ℝ) = (u i + (z₂ i : ℝ)) / (a : ℝ) + (q : ℝ) := by
    have hq' : (z₁ i : ℝ) - (z₂ i : ℝ) = (a : ℝ) * (q : ℝ) := by exact_mod_cast hq
    field_simp [ha0]; linarith
  rw [toTorus, toTorus, hdiff, QuotientAddGroup.eq]
  exact ⟨-q, by simp [zsmul_eq_mul]⟩

private def avgPreimage {n : ℕ} (a : ℕ) (f : UnitAddTorus (Fin n) → ℝ)
    (x : UnitAddTorus (Fin n)) : ℝ :=
  ∑ j : Fin n → Fin a, f (toTorus (torShift j (TauCeti.UnitAddTorus.surjective_coe x).choose))

private theorem avgPreimage_coe {n : ℕ} (a : ℕ) (ha : 0 < a) (f : UnitAddTorus (Fin n) → ℝ)
    (u : Fin n → ℝ) :
    avgPreimage a f (toTorus u) = ∑ j : Fin n → Fin a, f (toTorus (torShift j u)) := by
  have : NeZero a := ⟨Nat.ne_of_gt ha⟩
  set v := (TauCeti.UnitAddTorus.surjective_coe (toTorus u)).choose
  have hv : toTorus v = toTorus u := (TauCeti.UnitAddTorus.surjective_coe (toTorus u)).choose_spec
  have hex : ∀ i : Fin n, ∃ k : ℤ, v i = u i + (k : ℝ) := fun i ↦ by
    have hi := congrFun hv i
    rw [toTorus, toTorus, QuotientAddGroup.eq] at hi
    obtain ⟨k, hk⟩ := hi
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk; push_cast; linarith
  choose k hk using hex
  let e : (Fin n → Fin a) ≃ (Fin n → Fin a) :=
    Equiv.piCongrRight fun i ↦
      (finEquivZMod a).trans ((Equiv.addRight (k i : ZMod a)).trans (finEquivZMod a).symm)
  refine Fintype.sum_equiv e _ _ fun j ↦ congrArg f ?_
  have heq : (fun i ↦ (v i + (j i : ℝ)) / (a : ℝ)) =
      fun i ↦ (u i + (((k i + (j i : ℤ) : ℤ) : ℝ))) / (a : ℝ) := by
    funext i; rw [hk i]; push_cast; ring
  change toTorus (fun i ↦ (v i + (j i : ℝ)) / (a : ℝ)) =
    toTorus (fun i ↦ (u i + (((e j i : ℕ) : ℤ) : ℝ)) / (a : ℝ))
  rw [heq]
  exact toTorus_div_eq_of_zmod_eq ha u fun i ↦ by
    simp [e, finEquivZMod, add_comm]

private theorem contMDiff_avgPreimage {n : ℕ} (a : ℕ) (ha : 0 < a) {f : UnitAddTorus (Fin n) → ℝ}
    (hf : ContMDiff (torusModel n) 𝓘(ℝ) ∞ f) :
    ContMDiff (torusModel n) 𝓘(ℝ) ∞ (avgPreimage a f) := by
  rw [contMDiff_iff_contDiff_lift]
  have heq : (fun u : Fin n → ℝ ↦ avgPreimage a f (toTorus u)) =
      fun u ↦ ∑ j : Fin n → Fin a, f (toTorus (torShift j u)) := funext (avgPreimage_coe a ha f)
  rw [heq]
  exact ContDiff.sum fun j _ ↦ (contMDiff_iff_contDiff_lift.1 hf).comp (contDiff_torShift j)

private theorem derivBound_avgPreimage {n N : ℕ} {M : ℝ} (a : ℕ) (ha : 0 < a)
    {f : UnitAddTorus (Fin n) → ℝ} (hf : ContMDiff (torusModel n) 𝓘(ℝ) ∞ f)
    (hM : TauCeti.UnitAddTorus.DerivBound N M (fun x ↦ (f x : ℂ))) :
    TauCeti.UnitAddTorus.DerivBound N ((a : ℝ) ^ n * M) (fun x ↦ (avgPreimage a f x : ℂ)) := by
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro k hk x
  let g : (Fin n → ℝ) → ℂ := fun y ↦ (f (toTorus y) : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff_lift.1 hf)
  have hfun : (fun y : Fin n → ℝ ↦ (avgPreimage a f (toTorus y) : ℂ)) =
      fun y ↦ ∑ j : Fin n → Fin a, g (torShift j y) := by
    funext y; simp [avgPreimage_coe a ha, g]
  change ‖iteratedFDeriv ℝ k (fun y : Fin n → ℝ ↦ (avgPreimage a f (toTorus y) : ℂ)) x‖ ≤ _
  rw [hfun]
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ((a : ℝ)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hcdj : ∀ j : Fin n → Fin a, ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦ g (torShift j y)) := fun j ↦
    hg.comp (contDiff_torShift j)
  have hsum : iteratedFDeriv ℝ k (fun y ↦ ∑ j : Fin n → Fin a, g (torShift j y)) x =
      ∑ j : Fin n → Fin a, iteratedFDeriv ℝ k (fun y ↦ g (torShift j y)) x := by
    have h := congrFun (iteratedFDeriv_sum (𝕜 := ℝ) (i := k) (u := Finset.univ)
      (f := fun j y ↦ g (torShift j y))
      (fun j _ ↦ (hcdj j).of_le (mod_cast le_top))) x
    simpa only [Finset.sum_apply] using h
  rw [hsum]
  have hL : ‖L‖ ≤ 1 := by
    have h1 : (a : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast ha)
    calc ‖L‖ ≤ |(a : ℝ)⁻¹| * ‖ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ := by rw [norm_smul]; rfl
      _ ≤ 1 * 1 := mul_le_mul (by rwa [abs_of_nonneg (by positivity)])
          (ContinuousLinearMap.norm_id_le) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc
    ‖∑ j : Fin n → Fin a, iteratedFDeriv ℝ k (fun y ↦ g (torShift j y)) x‖
      ≤ ∑ j : Fin n → Fin a, ‖iteratedFDeriv ℝ k (fun y ↦ g (torShift j y)) x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin n → Fin a, M := Finset.sum_le_sum fun j _ ↦ by
        let c : Fin n → ℝ := fun i ↦ (j i : ℝ) / (a : ℝ)
        have hts : (fun y : Fin n → ℝ ↦ g (torShift j y)) = (fun z ↦ g (z + c)) ∘ L := by
          rw [torShift_eq_add_smul]; rfl
        have hgc : ContDiff ℝ ∞ (fun z : Fin n → ℝ ↦ g (z + c)) :=
          hg.comp (contDiff_id.add contDiff_const)
        rw [hts, L.iteratedFDeriv_comp_right hgc x (mod_cast le_top),
          iteratedFDeriv_comp_add_right]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        have hprod : (∏ _i : Fin k, ‖L‖) ≤ 1 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_one₀ (norm_nonneg L) hL
        exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans
          (by simpa [g] using hM.norm_iteratedFDeriv_le hk (L x + c))
    _ = (a : ℝ) ^ n * M := by simp [Fintype.card_pi, Fintype.card_fin]

/-- The scaled fiber trace on smooth `m`-forms on `UnitAddTorus (Fin n)`, summing over all `a^n`
preimages of the multiplication-by-`a` covering map with weight `a^(-m)`. -/
def scalarFormTrace (n m a : ℕ) (ha : 0 < a) : TorusForm n m →ₗ[ℝ] TorusForm n m where
  toFun φ := ((a : ℝ) ^ (-(m : ℤ)) * (m.factorial : ℝ)⁻¹) • ∑ σ : Fin m → Fin n,
    smulForm (avgPreimage a (formComponent φ σ))
      (contMDiff_avgPreimage a ha (contMDiff_formComponent φ σ)) (basisForm σ)
  map_add' φ₁ φ₂ := by
    refine TauCeti.SmoothBundleForm.ext fun z v ↦ ?_
    obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    change ((a : ℝ) ^ (-(m : ℤ)) * (m.factorial : ℝ)⁻¹) *
        (∑ σ, smulForm (avgPreimage a (formComponent (φ₁ + φ₂) σ)) _ (basisForm σ)).1
          (toTorus u) v =
      ((a : ℝ) ^ (-(m : ℤ)) * (m.factorial : ℝ)⁻¹) *
        (∑ σ, smulForm (avgPreimage a (formComponent φ₁ σ)) _ (basisForm σ)).1 (toTorus u) v +
      ((a : ℝ) ^ (-(m : ℤ)) * (m.factorial : ℝ)⁻¹) *
        (∑ σ, smulForm (avgPreimage a (formComponent φ₂ σ)) _ (basisForm σ)).1 (toTorus u) v
    simp only [sum_torusForm_apply, smulForm_apply, avgPreimage_coe a ha, formComponent_add,
      Pi.add_apply, Finset.sum_add_distrib, add_mul, mul_add]
  map_smul' r φ := by
    refine TauCeti.SmoothBundleForm.ext fun z v ↦ ?_
    obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    change ((a : ℝ) ^ (-(m : ℤ)) * (m.factorial : ℝ)⁻¹) *
        (∑ σ, smulForm (avgPreimage a (formComponent (r • φ) σ)) _ (basisForm σ)).1
          (toTorus u) v =
      r * (((a : ℝ) ^ (-(m : ℤ)) * (m.factorial : ℝ)⁻¹) *
        (∑ σ, smulForm (avgPreimage a (formComponent φ σ)) _ (basisForm σ)).1 (toTorus u) v)
    simp only [sum_torusForm_apply, smulForm_apply, avgPreimage_coe a ha, formComponent_smul,
      Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_assoc]
    ring

/-- Pointwise evaluation of `scalarFormTrace` at a lifted point `fun i ↦ (u i : UnitAddCircle)`. -/
theorem scalarFormTrace_apply_coe {n m a : ℕ} (ha : 0 < a) (φ : TorusForm n m) (u : Fin n → ℝ)
    (v : Fin m → TangentSpace (torusModel n) (fun i ↦ (u i : UnitAddCircle))) :
    (scalarFormTrace n m a ha φ).1 (fun i ↦ (u i : UnitAddCircle)) v =
      (a : ℝ) ^ (-(m : ℤ)) * ∑ j : Fin n → Fin a,
        φ.1 (fun i ↦ (((u i + (j i : ℝ)) / (a : ℝ) : ℝ) : UnitAddCircle)) v := by
  change ((a : ℝ) ^ (-(m : ℤ)) * (m.factorial : ℝ)⁻¹) *
    (∑ σ : Fin m → Fin n, smulForm (avgPreimage a (formComponent φ σ)) _ (basisForm σ)).1
      (toTorus u) v = _
  rw [sum_torusForm_apply]
  simp_rw [smulForm_apply, avgPreimage_coe a ha, Finset.sum_mul]
  rw [Finset.sum_comm, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let y : UnitAddTorus (Fin n) := toTorus (torShift j u)
  let w : Fin m → TangentSpace (torusModel n) y := v
  have hsum := sum_torusForm_apply Finset.univ
    (fun σ : Fin m → Fin n ↦
      smulForm (formComponent φ σ) (contMDiff_formComponent φ σ) (basisForm σ)) y w
  have hexp : φ.1 y w = (m.factorial : ℝ)⁻¹ *
      (∑ σ : Fin m → Fin n,
        smulForm (formComponent φ σ) (contMDiff_formComponent φ σ) (basisForm σ)).1 y w := by
    conv_lhs => rw [form_eq_sum_smulForm_basisForm φ]
    rfl
  change (m.factorial : ℝ)⁻¹ * ∑ σ : Fin m → Fin n,
      formComponent φ σ y * (basisForm σ).1 (toTorus u) v = φ.1 y w
  rw [hexp, hsum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smulForm_apply, basisForm_apply, basisForm_apply]

private theorem formDerivBound_scalarFormTrace {n m a N : ℕ} {M : ℝ} (ha : 0 < a)
    {φ : TorusForm n m} (hφ : FormDerivBound N M φ) :
    FormDerivBound N ((a : ℝ) ^ (-(m : ℤ)) * ((a : ℝ) ^ n * M))
      (scalarFormTrace n m a ha φ) := by
  rw [formDerivBound_iff]
  intro σ
  have hcomp : formComponentℂ (scalarFormTrace n m a ha φ) σ =
      (((a : ℝ) ^ (-(m : ℤ)) : ℝ) : ℂ) • fun x ↦ (avgPreimage a (formComponent φ σ) x : ℂ) := by
    ext x
    obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
    rw [formComponentℂ_apply, formComponent_apply, Pi.smul_apply, smul_eq_mul,
      avgPreimage_coe a ha]
    have h := scalarFormTrace_apply_coe ha φ u
      (fun i ↦ (Pi.single (σ i) (1 : ℝ) : TangentSpace (torusModel n) (toTorus u)))
    change ((scalarFormTrace n m a ha φ).1 (toTorus u)
      (fun i ↦ (Pi.single (σ i) (1 : ℝ) : TangentSpace (torusModel n) (toTorus u))) : ℂ) = _
    rw [h, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [formComponent_apply]; rfl
  have hcd : ContDiff ℝ N
      (fun y : Fin n → ℝ ↦ (avgPreimage a (formComponent φ σ) (toTorus y) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff_lift.1
      (contMDiff_avgPreimage a ha (contMDiff_formComponent φ σ)))).of_le (mod_cast le_top)
  have hdb : TauCeti.UnitAddTorus.DerivBound N M (fun x ↦ (formComponent φ σ x : ℂ)) := by
    have hfun : formComponentℂ φ σ = fun x ↦ (formComponent φ σ x : ℂ) :=
      funext (formComponentℂ_apply φ σ)
    simpa [hfun] using (formDerivBound_iff.1 hφ) σ
  rw [hcomp]
  have hbd := (derivBound_avgPreimage a ha (contMDiff_formComponent φ σ) hdb).const_smul hcd
    (((a : ℝ) ^ (-(m : ℤ)) : ℝ) : ℂ)
  simpa [Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg a) _)] using hbd

private theorem mextDerivₗ_scalarFormTrace {n m a : ℕ} (ha : 0 < a) (φ : TorusForm n m) :
    TauCeti.mextDerivₗ (torusModel n) m (scalarFormTrace n m a ha φ) =
      scalarFormTrace n (m + 1) a ha (TauCeti.mextDerivₗ (torusModel n) m φ) := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt ha)
  have hbasis : ∀ (f : UnitAddTorus (Fin n) → ℝ) (hf : ContMDiff (torusModel n) 𝓘(ℝ) ∞ f)
      (σ : Fin m → Fin n),
      TauCeti.mextDerivₗ (torusModel n) m
          (scalarFormTrace n m a ha (smulForm f hf (basisForm σ))) =
        scalarFormTrace n (m + 1) a ha
          (TauCeti.mextDerivₗ (torusModel n) m (smulForm f hf (basisForm σ))) := fun f hf σ ↦ by
    have hs : scalarFormTrace n m a ha (smulForm f hf (basisForm σ)) =
        ((a : ℝ) ^ (-(m : ℤ))) •
          smulForm (avgPreimage a f) (contMDiff_avgPreimage a ha hf) (basisForm σ) := by
      refine TauCeti.SmoothBundleForm.ext fun z v ↦ ?_
      obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
      rw [scalarFormTrace_apply_coe]
      change _ = (a : ℝ) ^ (-(m : ℤ)) * (smulForm _ _ (basisForm σ)).1 (toTorus u) v
      rw [smulForm_apply, avgPreimage_coe a ha, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      let y : UnitAddTorus (Fin n) := toTorus (torShift j u)
      let w : Fin m → TangentSpace (torusModel n) y := v
      have h1 := smulForm_apply f hf (basisForm σ) y w
      have hb1 := basisForm_apply σ y w
      have hb2 := basisForm_apply σ (toTorus u) v
      exact h1.trans (by rw [hb1, hb2])
    rw [hs, map_smul]
    refine TauCeti.SmoothBundleForm.ext fun z v ↦ ?_
    obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    rw [scalarFormTrace_apply_coe]
    change (a : ℝ) ^ (-(m : ℤ)) * (TauCeti.mextDerivₗ (torusModel n) m
      (smulForm (avgPreimage a f) _ (basisForm σ))).1 (toTorus u) v = _
    rw [mextDerivₗ_smulForm_basisForm_apply]
    have hfd : ∀ r : Fin n,
        fderiv ℝ (fun y : Fin n → ℝ ↦ avgPreimage a f (toTorus y)) u (Pi.single r 1) =
          (a : ℝ)⁻¹ * ∑ j : Fin n → Fin a,
            fderiv ℝ (fun y : Fin n → ℝ ↦ f (toTorus y)) (torShift j u) (Pi.single r 1) :=
      fun r ↦ by
        have hfun : (fun y : Fin n → ℝ ↦ avgPreimage a f (toTorus y)) =
            fun y ↦ ∑ j : Fin n → Fin a, f (toTorus (torShift j y)) :=
          funext (avgPreimage_coe a ha f)
        rw [hfun]
        have hdiff_f : ∀ y, DifferentiableAt ℝ (fun t : Fin n → ℝ ↦ f (toTorus t)) y :=
          fun y ↦ (contMDiff_iff_contDiff_lift.1 hf).differentiable (by simp) y
        let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
          ((a : ℝ)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)
        have hdiff_j : ∀ j : Fin n → Fin a,
            HasFDerivAt (fun y : Fin n → ℝ ↦ f (toTorus (torShift j y)))
              ((fderiv ℝ (fun t ↦ f (toTorus t)) (torShift j u)).comp L) u := fun j ↦ by
          have h1 : HasFDerivAt (torShift j) L u := by
            rw [torShift_eq_add_smul]
            simpa [L] using L.hasFDerivAt.add_const (fun i ↦ (j i : ℝ) / (a : ℝ))
          exact (hdiff_f (torShift j u)).hasFDerivAt.comp u h1
        have hsum : HasFDerivAt
            (fun y : Fin n → ℝ ↦ ∑ j : Fin n → Fin a, f (toTorus (torShift j y)))
            (∑ j : Fin n → Fin a, (fderiv ℝ (fun t ↦ f (toTorus t)) (torShift j u)).comp L) u :=
          HasFDerivAt.fun_sum fun j _ ↦ hdiff_j j
        rw [hsum.fderiv, sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [L, smul_eq_mul]
    have hrhs_term : ∀ j : Fin n → Fin a,
        (TauCeti.mextDerivₗ (torusModel n) m (smulForm f hf (basisForm σ))).1
          (fun i ↦ (((u i + (j i : ℝ)) / (a : ℝ) : ℝ) : UnitAddCircle)) v =
        ∑ r : Fin n,
          fderiv ℝ (fun y : Fin n → ℝ ↦ f (toTorus y)) (torShift j u) (Pi.single r 1) *
            (basisForm (Fin.cons r σ)).1 (toTorus u) v := fun j ↦ by
      let y : UnitAddTorus (Fin n) := toTorus (torShift j u)
      let w : Fin (m + 1) → TangentSpace (torusModel n) y := v
      have hm := mextDerivₗ_smulForm_basisForm_apply f hf σ (torShift j u) w
      refine hm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
      have hb1 := basisForm_apply (Fin.cons r σ) y w
      have hb2 := basisForm_apply (Fin.cons r σ) (toTorus u) v
      rw [hb1, hb2]
    simp_rw [hfd, hrhs_term, mul_assoc, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
    have hpow : (a : ℝ) ^ (-(m : ℤ)) * (a : ℝ)⁻¹ = (a : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ ha0]; congr 1; omega
    rw [hpow, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  conv_lhs => rw [form_eq_sum_smulForm_basisForm φ]
  conv_rhs => rw [form_eq_sum_smulForm_basisForm φ]
  simp only [map_smul, map_sum, hbasis]

/-- The scalar covering pullback `[a]^*` on smooth `k`-currents on `UnitAddTorus (Fin n)` for
`0 < a`, defined by duality with `scalarFormTrace` in degrees `k ≤ n` and `0` for `k > n`. -/
def scalarPullback (n k a : ℕ) (ha : 0 < a) : TorusCurrent n k →ₗ[ℝ] TorusCurrent n k where
  toFun c :=
    if k ≤ n then
      { toLinearMap := c.toLinearMap.comp (scalarFormTrace n (n - k) a ha)
        exists_bound := by
          rcases c.exists_bound with ⟨N, C, hC, hc⟩
          refine ⟨N, C * ((a : ℝ) ^ (-((n - k : ℕ) : ℤ)) * (a : ℝ) ^ n), by positivity,
            fun φ M hM ↦ ?_⟩
          have h1 := hc _ _ (formDerivBound_scalarFormTrace ha hM)
          simpa [mul_assoc] using h1 }
    else 0
  map_add' c₁ c₂ := by
    split_ifs
    · ext φ
      change (c₁ + c₂) (scalarFormTrace n (n - k) a ha φ) =
        c₁ (scalarFormTrace n (n - k) a ha φ) + c₂ (scalarFormTrace n (n - k) a ha φ)
      exact add_apply c₁ c₂ _
    · simp
  map_smul' r c := by
    split_ifs
    · ext φ
      change (r • c) (scalarFormTrace n (n - k) a ha φ) =
        r * c (scalarFormTrace n (n - k) a ha φ)
      exact smul_apply r c _
    · simp

/-- Evaluation of `scalarPullback` on a test form in degrees `k ≤ n`. -/
@[simp]
theorem scalarPullback_apply {n k a : ℕ} (hk : k ≤ n) (ha : 0 < a) (c : TorusCurrent n k)
    (φ : TorusForm n (n - k)) :
    scalarPullback n k a ha c φ = c (scalarFormTrace n (n - k) a ha φ) := by
  change (if k ≤ n then _ else (0 : TorusCurrent n k)) φ = _
  rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim]; rfl

/-- `scalarPullback` vanishes identically in degrees `k > n`. -/
@[simp]
theorem scalarPullback_of_gt {n k a : ℕ} (hk : n < k) (ha : 0 < a) (c : TorusCurrent n k) :
    scalarPullback n k a ha c = 0 := by
  change (if k ≤ n then _ else (0 : TorusCurrent n k)) = 0
  rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_le.mpr hk h).elim]

/-- The scalar pullback commutes with the exterior derivative on torus currents. -/
theorem extDeriv_scalarPullback {n k a : ℕ} (ha : 0 < a) (c : TorusCurrent n k) :
    extDeriv n k (scalarPullback n k a ha c) =
      scalarPullback n (k + 1) a ha (extDeriv n k c) := by
  by_cases hk : k < n
  · ext φ
    rw [extDeriv_apply hk, scalarPullback_apply (by omega) ha,
      scalarPullback_apply (by omega) ha, extDeriv_apply hk, mextDerivₗ_scalarFormTrace ha]
    have hq : n - (k + 1) + 1 = n - k := by omega
    have hcast : scalarFormTrace n (n - k) a ha (LinearEquiv.cast (R := ℝ)
          (M := fun q ↦ TorusForm n q) hq (TauCeti.mextDerivₗ (torusModel n) (n - (k + 1)) φ)) =
        LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) hq
          (scalarFormTrace n (n - (k + 1) + 1) a ha
            (TauCeti.mextDerivₗ (torusModel n) (n - (k + 1)) φ)) := by
      refine TauCeti.SmoothBundleForm.ext fun z v ↦ ?_
      obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
      rw [scalarFormTrace_apply_coe]
      change _ = (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) hq _).1 (toTorus u) v
      rw [TauCeti.SmoothForm.cast_apply, scalarFormTrace_apply_coe]
      have hpow : (a : ℝ) ^ (-((n - k : ℕ) : ℤ)) = (a : ℝ) ^ (-((n - (k + 1) + 1 : ℕ) : ℤ)) := by
        rw [hq]
      rw [hpow]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      let y : UnitAddTorus (Fin n) := toTorus (torShift j u)
      let w : Fin (n - k) → TangentSpace (torusModel n) y := v
      exact TauCeti.SmoothForm.cast_apply (I := torusModel n) (M := UnitAddTorus (Fin n)) (F := ℝ)
        hq _ y w
    rw [hcast]
  · rw [extDeriv_of_ge (by omega), extDeriv_of_ge (by omega), map_zero]

private theorem sum_torusCurrent_apply {ι : Type*} {n k : ℕ} (s : Finset ι)
    (F : ι → TorusCurrent n k) (φ : TorusForm n (n - k)) :
    (∑ i ∈ s, F i) φ = ∑ i ∈ s, F i φ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Pulling back the Dirac current at `0` by `[a]` yields the sum of Dirac currents over the
`a`-torsion subgroup `T[a]`. -/
theorem scalarPullback_diracCurrent_zero {n a : ℕ} (ha : 0 < a) :
    scalarPullback n n a ha (diracCurrent n 0) =
      ∑ j : Fin n → Fin a,
        diracCurrent n (fun i ↦ ((j i : ℝ) / (a : ℝ) : UnitAddCircle)) := by
  ext φ
  rw [scalarPullback_apply le_rfl ha, sum_torusCurrent_apply, diracCurrent_apply]
  have h0 : (0 : UnitAddTorus (Fin n)) = toTorus 0 := funext fun i ↦ rfl
  rw [h0]
  have h := scalarFormTrace_apply_coe ha φ 0
    (0 : Fin (n - n) → TangentSpace (torusModel n) (toTorus 0))
  rw [h]
  simp only [Nat.sub_self, CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul, diracCurrent_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let F : UnitAddTorus (Fin n) → ℝ := fun p ↦ φ.1 p 0
  exact congrArg F (funext fun i ↦ by simp)

-- Multiplication by a positive integer `a` preserves the Haar probability measure `volume` on
-- `UnitAddTorus (Fin n)`.
private theorem measurePreserving_nsmul (n a : ℕ) (ha : 0 < a) :
    MeasurePreserving (fun y : UnitAddTorus (Fin n) ↦ a • y) volume volume := by
  refine AddMonoidHom.measurePreserving
    (f := (nsmulAddMonoidHom a : UnitAddTorus (Fin n) →+ UnitAddTorus (Fin n)))
    (continuous_nsmul a) (fun x ↦ ?_) rfl
  obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
  refine ⟨toTorus (fun i ↦ u i / (a : ℝ)), funext fun i ↦ ?_⟩
  change a • ((u i / (a : ℝ) : ℝ) : UnitAddCircle) = (u i : UnitAddCircle)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

/-- Precomposition with multiplication by a positive integer `a` preserves Haar integrability on
`UnitAddTorus (Fin n)`. -/
theorem integrable_comp_nsmul {n : ℕ} (a : ℕ) (ha : 0 < a) {f : UnitAddTorus (Fin n) → ℝ}
    (hf : Integrable f) :
    Integrable (fun x : UnitAddTorus (Fin n) ↦ f (a • x)) :=
  (measurePreserving_nsmul n a ha).integrable_comp_of_integrable hf

private theorem integral_mul_avgPreimage {n : ℕ} (a : ℕ) (ha : 0 < a)
    {f g : UnitAddTorus (Fin n) → ℝ} (hf : Integrable f) (hg : Continuous g) :
    ∫ x, f x * avgPreimage a g x = (a : ℝ) ^ n * ∫ y, f (a • y) * g y := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt ha)
  have hmp := measurePreserving_nsmul n a ha
  have hcont_avg : Continuous (avgPreimage a g) := by
    have hq : Continuous (fun u : Fin n → ℝ ↦ avgPreimage a g (toTorus u)) := by
      rw [show (fun u ↦ avgPreimage a g (toTorus u)) = fun u ↦ ∑ j : Fin n → Fin a,
          g (toTorus (torShift j u)) from funext (avgPreimage_coe a ha g)]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        hg.comp <| contMDiff_toTorus.continuous.comp <|
          continuous_pi fun i ↦ ((continuous_apply i).add continuous_const).div_const _
    exact (TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff).2 hq
  have hsm : AEStronglyMeasurable (fun x ↦ f x * avgPreimage a g x) volume :=
    hf.aestronglyMeasurable.mul hcont_avg.aestronglyMeasurable
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]
  have havg : ∀ y : UnitAddTorus (Fin n),
      avgPreimage a g (a • y) = ∑ j : Fin n → Fin a,
        g (y + fun i ↦ ((j i : ℝ) / (a : ℝ) : UnitAddCircle)) := fun y ↦ by
    obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe y
    rw [show a • toTorus u = toTorus (fun i ↦ (a : ℝ) * u i) by funext i; simp [toTorus],
      avgPreimage_coe a ha]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg g <| funext fun i ↦ ?_
    simp [torShift, toTorus, add_div, mul_div_cancel_left₀ _ ha0]
  simp_rw [havg, Finset.mul_sum]
  have hint_j : ∀ j : Fin n → Fin a,
      Integrable (fun y : UnitAddTorus (Fin n) ↦
        f (a • y) * g (y + fun i ↦ ((j i : ℝ) / (a : ℝ) : UnitAddCircle))) := fun j ↦ by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    let t : UnitAddTorus (Fin n) := fun i ↦ ((j i : ℝ) / (a : ℝ) : UnitAddCircle)
    exact ((integrable_comp_nsmul a ha hf).bdd_mul (c := C)
      (hg.comp (continuous_id.add (continuous_const (y := t)))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ hC _ (mem_univ _))).congr (ae_of_all _ fun y ↦ by simp [t, mul_comm])
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  have hterm : ∀ j : Fin n → Fin a,
      ∫ y, f (a • y) * g (y + fun i ↦ ((j i : ℝ) / (a : ℝ) : UnitAddCircle)) =
        ∫ y, f (a • y) * g y := fun j ↦ by
    let t : UnitAddTorus (Fin n) := fun i ↦ ((j i : ℝ) / (a : ℝ) : UnitAddCircle)
    have hat : a • t = 0 := funext fun i ↦ by
      change (a • ((j i : ℝ) / (a : ℝ) : UnitAddCircle)) = 0
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ ha0, QuotientAddGroup.eq_zero_iff]
      exact ⟨j i, by simp⟩
    have hcongr : (fun y : UnitAddTorus (Fin n) ↦ f (a • y) * g (y + t)) =
        fun y ↦ f (a • (y + t)) * g (y + t) := funext fun y ↦ by simp [smul_add, hat]
    rw [hcongr, integral_add_right_eq_self (fun y ↦ f (a • y) * g y) t]
  simp [hterm, Fintype.card_pi, Fintype.card_fin]

private theorem formCurrent_topCoordForm_apply {n : ℕ} (η : TorusForm n (n - n)) :
    formCurrent n n (topCoordForm n) η = ∫ x, η.1 x 0 := by
  rw [formCurrent_apply le_rfl, torusIntegral_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [topComponent_apply, formComponent_apply]
  have hq : n - n + n = n := by omega
  have hc := TauCeti.SmoothForm.cast_apply (I := torusModel n) (M := UnitAddTorus (Fin n))
    (F := ℝ) hq (TauCeti.SmoothForm.wedge η (topCoordForm n)) x
    (fun i ↦ (Pi.single i (1 : ℝ) : TangentSpace (torusModel n) x))
  change (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) hq
    (TauCeti.SmoothForm.wedge η (topCoordForm n))).1 x
      (fun i ↦ (Pi.single i (1 : ℝ) : TangentSpace (torusModel n) x)) = η.1 x 0
  rw [hc, TauCeti.SmoothForm.wedge_apply]
  let v₀ : Fin (n - n + n) → TangentSpace (torusModel n) x :=
    (fun r ↦ (Pi.single r (1 : ℝ) : TangentSpace (torusModel n) x)) ∘ Fin.cast hq
  have hterm : ∀ σ : Equiv.Perm (Fin (n - n + n)),
      Equiv.Perm.sign σ • ((η.1 x (fun i ↦ v₀ (σ (Fin.castAdd n i)))) *
        (topCoordForm n).1 x (fun j ↦ v₀ (σ (Fin.natAdd (n - n) j)))) = η.1 x 0 := fun σ ↦ by
    have hη : (fun i : Fin (n - n) ↦ v₀ (σ (Fin.castAdd n i))) = 0 :=
      funext fun i ↦ (Nat.sub_self n ▸ i).elim0
    rw [hη]
    let e : Fin (n - n + n) ≃ Fin n := finCongr hq
    have hdet : (topCoordForm n).1 x (fun j ↦ v₀ (σ (Fin.natAdd (n - n) j))) =
        (Equiv.Perm.sign σ : ℝ) := by
      rw [topCoordForm_apply]
      let ρ : Equiv.Perm (Fin n) := e.symm.trans (σ.trans e)
      have hM : (Matrix.of fun r j : Fin n ↦
            (v₀ (σ (Fin.natAdd (n - n) j)) : Fin n → ℝ) r) =
          (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id ρ := by
        ext r j
        have hna : e.symm j = Fin.natAdd (n - n) j := by ext; simp [e]
        change (Pi.single (Fin.cast hq (σ (Fin.natAdd (n - n) j))) (1 : ℝ) : Fin n → ℝ) r =
          (1 : Matrix (Fin n) (Fin n) ℝ) r (ρ j)
        rw [Pi.single_apply, Matrix.one_apply]
        have hρ : ρ j = Fin.cast hq (σ (Fin.natAdd (n - n) j)) := by
          change e (σ (e.symm j)) = _; rw [hna]; rfl
        rw [hρ, eq_comm]
      rw [hM, Matrix.det_permute', Matrix.det_one, mul_one]
      have hconj : Equiv.Perm.sign ρ = Equiv.Perm.sign σ := by simp [ρ]
      exact congrArg (fun u : ℤˣ ↦ (u : ℝ)) hconj
    rw [hdet, Units.smul_def, zsmul_eq_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  change (((n - n).factorial : ℝ) * (n.factorial : ℝ))⁻¹ *
      ∑ σ : Equiv.Perm (Fin (n - n + n)),
        Equiv.Perm.sign σ • ((η.1 x (fun i ↦ v₀ (σ (Fin.castAdd n i)))) *
          (topCoordForm n).1 x (fun j ↦ v₀ (σ (Fin.natAdd (n - n) j)))) = η.1 x 0
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)) _

/-- Pulling back the volume `n`-current `formCurrent n n (topCoordForm n)` by `[a]` scales it
by `a^n`. -/
theorem scalarPullback_formCurrent_top {n a : ℕ} (ha : 0 < a) :
    scalarPullback n n a ha (formCurrent n n (topCoordForm n)) =
      ((a : ℝ) ^ n) • formCurrent n n (topCoordForm n) := by
  ext η
  rw [scalarPullback_apply le_rfl ha, smul_apply, formCurrent_topCoordForm_apply,
    formCurrent_topCoordForm_apply]
  have hcont : Continuous (fun x : UnitAddTorus (Fin n) ↦ η.1 x 0) := by
    have heq : (fun x : UnitAddTorus (Fin n) ↦ η.1 x 0) =
        formComponent η (fun i ↦ (Nat.sub_self n ▸ i).elim0) :=
      funext fun x ↦ by
        rw [formComponent_apply]; congr 1; funext i; exact (Nat.sub_self n ▸ i).elim0
    rw [heq]; exact continuous_formComponent η _
  have htr : (fun x : UnitAddTorus (Fin n) ↦ (scalarFormTrace n (n - n) a ha η).1 x 0) =
      avgPreimage a (fun x ↦ η.1 x 0) := funext fun x ↦ by
    obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
    rw [scalarFormTrace_apply_coe, avgPreimage_coe a ha]
    simp only [Nat.sub_self, CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul]; rfl
  rw [htr]
  simpa using integral_mul_avgPreimage a ha (integrable_const (1 : ℝ)) hcont

/-- Pulling back the `0`-current associated to an integrable function `f` by `[a]` yields the
`0`-current associated to `x ↦ f (a • x)`. -/
theorem scalarPullback_fnCurrent {n a : ℕ} (ha : 0 < a) (f : UnitAddTorus (Fin n) → ℝ)
    (hf : Integrable f) :
    scalarPullback n 0 a ha (fnCurrent n f hf) =
      fnCurrent n (fun x ↦ f (a • x)) (integrable_comp_nsmul a ha hf) := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt ha)
  ext φ
  rw [scalarPullback_apply (Nat.zero_le n) ha, fnCurrent_apply, fnCurrent_apply]
  have htop : topComponent (scalarFormTrace n (n - 0) a ha φ) =
      fun x ↦ (a : ℝ) ^ (-(n : ℤ)) * avgPreimage a (topComponent φ) x := funext fun x ↦ by
    obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
    rw [topComponent_apply, formComponent_apply, avgPreimage_coe a ha]
    have h := scalarFormTrace_apply_coe ha φ u
      (fun i ↦ (Pi.single i (1 : ℝ) : TangentSpace (torusModel n) (toTorus u)))
    change (scalarFormTrace n (n - 0) a ha φ).1 (toTorus u)
      (fun i ↦ (Pi.single i (1 : ℝ) : TangentSpace (torusModel n) (toTorus u))) = _
    rw [h]
    simp only [Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [topComponent_apply, formComponent_apply]; rfl
  rw [htop]
  have hmul : (fun x ↦ f x * ((a : ℝ) ^ (-(n : ℤ)) * avgPreimage a (topComponent φ) x)) =
      fun x ↦ (a : ℝ) ^ (-(n : ℤ)) * (f x * avgPreimage a (topComponent φ) x) :=
    funext fun x ↦ by ring
  have hcont_top : Continuous (topComponent φ) := by
    have hfun : topComponent φ = formComponent φ id := funext (topComponent_apply φ)
    rw [hfun]; exact continuous_formComponent φ id
  rw [hmul, integral_const_mul,
    integral_mul_avgPreimage a ha hf hcont_top, ← mul_assoc,
    zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n ha0), one_mul]

private def matrixEquivFin {n a : ℕ} [NeZero a] (A : Matrix (Fin n) (Fin n) ℤ)
    (hcop : Nat.Coprime a A.det.natAbs) : (Fin n → Fin a) ≃ (Fin n → Fin a) :=
  let Az : Matrix (Fin n) (Fin n) (ZMod a) := A.map (Int.cast : ℤ → ZMod a)
  have hunit_det : IsUnit Az.det := by
    have hdet : Az.det = (A.det : ZMod a) := by
      simpa [Az] using (RingHom.map_det (Int.castRingHom (ZMod a)) A).symm
    rw [hdet]
    have hcop' : IsUnit (A.det.natAbs : ZMod a) := (ZMod.isUnit_iff_coprime _ _).2 hcop.symm
    rcases Int.natAbs_eq A.det with h | h
    · rw [h, Int.cast_natCast]; exact hcop'
    · have hneg : (A.det : ZMod a) = -((A.det.natAbs : ℕ) : ZMod a) := by
        rw [show A.det = -(A.det.natAbs : ℤ) by linarith]; simp
      rw [hneg]; exact hcop'.neg
  let U : (Matrix (Fin n) (Fin n) (ZMod a))ˣ :=
    ((Matrix.isUnit_iff_isUnit_det Az).2 hunit_det).choose
  have hU : (U : Matrix (Fin n) (Fin n) (ZMod a)) = Az :=
    ((Matrix.isUnit_iff_isUnit_det Az).2 hunit_det).choose_spec
  let eZ : (Fin n → ZMod a) ≃ (Fin n → ZMod a) :=
    { toFun := fun x ↦ Az *ᵥ x
      invFun := fun x ↦ ((U⁻¹ : (Matrix (Fin n) (Fin n) (ZMod a))ˣ) :
        Matrix (Fin n) (Fin n) (ZMod a)) *ᵥ x
      left_inv := fun x ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← hU, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← hU, Units.mul_inv, Matrix.one_mulVec] }
  (Equiv.piCongrRight fun _ ↦ finEquivZMod a).trans
    (eZ.trans (Equiv.piCongrRight fun _ ↦ (finEquivZMod a).symm))

private theorem matrixEquivFin_zmod {n a : ℕ} [NeZero a] (A : Matrix (Fin n) (Fin n) ℤ)
    (hcop : Nat.Coprime a A.det.natAbs) (j : Fin n → Fin a) (i : Fin n) :
    ((A *ᵥ fun r ↦ (j r : ℤ)) i : ZMod a) = ((matrixEquivFin A hcop j i : ℕ) : ZMod a) := by
  simp [matrixEquivFin, finEquivZMod, Matrix.mulVec, dotProduct]

/-- The scalar pullback `[a]^*` commutes with `matrixPushforward A` whenever `a` is coprime to
`|det A|` (in particular, for every `A ∈ SL(n, ℤ)`). -/
theorem scalarPullback_comm_matrixPushforward {n k a : ℕ} (ha : 0 < a)
    (A : Matrix (Fin n) (Fin n) ℤ) (hcop : Nat.Coprime a A.det.natAbs) (c : TorusCurrent n k) :
    matrixPushforward A (scalarPullback n k a ha c) =
      scalarPullback n k a ha (matrixPushforward A c) := by
  by_cases hk : k ≤ n
  · have : NeZero a := ⟨Nat.ne_of_gt ha⟩
    ext φ
    rw [matrixPushforward_apply, scalarPullback_apply hk ha, scalarPullback_apply hk ha,
      matrixPushforward_apply]
    congr 1
    refine TauCeti.SmoothBundleForm.ext fun z v ↦ ?_
    obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    rw [scalarFormTrace_apply_coe, TauCeti.SmoothForm.mpullback_apply, matrixMap_coe,
      scalarFormTrace_apply_coe]
    congr 1
    refine Fintype.sum_equiv (matrixEquivFin A hcop) _ _ fun j ↦ ?_
    let y : UnitAddTorus (Fin n) := toTorus (torShift j u)
    let w : Fin (n - k) → TangentSpace (torusModel n) y := v
    have hmp := TauCeti.SmoothForm.mpullback_apply (matrixMap A) (contMDiff_matrixMap A) φ y w
    change (TauCeti.SmoothForm.mpullback (matrixMap A) (contMDiff_matrixMap A) φ).1 y w = _
    rw [hmp]
    have hpt : matrixMap A y =
        toTorus (fun i ↦
          ((A.map ((↑) : ℤ → ℝ) *ᵥ u) i + (matrixEquivFin A hcop j i : ℝ)) / (a : ℝ)) := by
      rw [show y = toTorus (torShift j u) from rfl, matrixMap_coe]
      have h1 : (A.map ((↑) : ℤ → ℝ) *ᵥ torShift j u) =
          fun i ↦ ((A.map ((↑) : ℤ → ℝ) *ᵥ u) i +
            ((A *ᵥ fun r ↦ (j r : ℤ)) i : ℝ)) / (a : ℝ) := by
        funext i
        simp only [torShift, Matrix.mulVec, dotProduct, Matrix.map_apply, add_div, Finset.sum_div,
          mul_add, mul_div_assoc, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul,
          Int.cast_natCast]
      rw [h1]
      exact toTorus_div_eq_of_zmod_eq ha _ fun i ↦ by
        simpa using matrixEquivFin_zmod A hcop j i
    have hvec : (fun r : Fin (n - k) ↦
          (mfderiv (torusModel n) (torusModel n) (matrixMap A) y (w r) : Fin n → ℝ)) =
        fun r ↦ (mfderiv (torusModel n) (torusModel n) (matrixMap A) (toTorus u) (v r) :
          Fin n → ℝ) := funext fun r ↦
      (mfderiv_matrixMap_apply A y (w r)).trans (mfderiv_matrixMap_apply A (toTorus u) (v r)).symm
    let F : UnitAddTorus (Fin n) → (Fin (n - k) → Fin n → ℝ) → ℝ := fun p u' ↦ φ.1 p u'
    exact congrArg₂ F hpt hvec
  · rw [scalarPullback_of_gt (by omega), scalarPullback_of_gt (by omega), map_zero]

/-- The scalar pullback `[a]^*` commutes with the scalar pushforward `[b]_*` whenever `a` and `b`
are coprime. -/
theorem scalarPullback_comm_scalarPushforward_of_coprime {n k a b : ℕ} (ha : 0 < a)
    (hcop : Nat.Coprime a b) (c : TorusCurrent n k) :
    scalarPushforward b (scalarPullback n k a ha c) =
      scalarPullback n k a ha (scalarPushforward b c) := by
  rw [scalarPushforward_def]
  refine scalarPullback_comm_matrixPushforward ha ((b : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) ?_ c
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  simpa [Int.natAbs_pow, Int.natAbs_natCast] using hcop.pow_right n

end TorusCurrent

end MeasureTheory

end
