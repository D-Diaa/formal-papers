module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Kaehler.Basic
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCorrBridge
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferential

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Linear-Algebra Descent of `K_f`-Rational Kähler Differentials via `q`-Expansions

This module proves universal retraction-based descent lemmas for vector spaces, formal power
series, formal Laurent series, and constant extensions of algebraic function fields, and applies
them to descend the complex Kodaira–Spencer differential `ModularDifferential.cuspFormToKaehlerDiff`
of a weight-two newform `f : Newform N 2` to its coefficient field `K_f := CoefficientField f`
under standard Lean axioms:

1. **Universal linear-algebra descent** (`exists_linear_retraction_one`,
   `exists_descent_of_retraction`, `exists_descent_of_baseChange_mem_range`,
   `exists_descent_powerSeries_of_mem_range`, `exists_descent_laurentSeries_of_mem_range`,
   `exists_descent_fractionRing_laurentSeries`): for any field extension `E / K`, picking a
   `K`-linear retraction `π : E →ₗ[K] K` with `π 1 = 1` descends any `K`-rational target lying in
   the `E`-linear image back to `V`, and descends any function in `FractionRing (E ⊗[K] F)` whose
   Laurent `q`-expansion has coefficients in `K` back to `F`.
2. **Laurent `q`-expansion pullbacks of Kähler differentials** (`newformQExpansionDivQ`,
   `map_newformQExpansionDivQ_eq`, `kaehlerToLaurentDerivOver`, `kaehlerBaseChangeToLaurentDeriv`):
   identifies the `K_f`-rational series `f(q) / q = ∑_{k≥0} a_{k+1}(f) q^k` with the complex
   `q`-expansion of `cuspFormToKaehlerDiff M F` for any `F ∈ S₂(Γ₁(M))` with `q`-expansion `f(q)`.
3. **`K_f`-descent of `cuspFormToKaehlerDiff`** (`exists_kaehlerDiff_over_coeffField`,
   `exists_kaehlerDiff_of_smooth_model_iso`): descends `cuspFormToKaehlerDiff M F` both to a
   `K_f`-rational Kähler differential `ω_alg ∈ K_f ⊗[CoeffRingAtPrime f ℓ] Ω[A_mod⁄R]` with
   `q`-expansion `f(q) dq/q` and to `Ω[F_{K_f}⁄K_f]` on any `K_f`-model `F_{K_f}` of `X₁(M)` whose
   base change to `ℂ` matches `q`-expansions at `∞`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005),
  Chs. 2 and 6.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Ch. 6.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press (1987), Ch. 3.
-/

public section

open CongruenceSubgroup HeckeRing.GL2 Matrix.SpecialLinearGroup PowerSeries
open TauCeti TauCeti.UpperHalfPlane UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
open PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback
open scoped BigOperators IntermediateField KaehlerDifferential LaurentSeries MatrixGroups
  ModularForm NumberField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularDvrModel

/-! ### 1. Universal Retraction Descent for Vector Spaces, Power Series, and Laurent Series -/

section LinearAlgebraDescent

/-- Every field extension `K →+* E` admits a `K`-linear retraction `π : E →ₗ[K] K` with
`π 1 = 1`. -/
theorem exists_linear_retraction_one (K E : Type*) [Field K] [Field E] [Algebra K E] :
    ∃ π : E →ₗ[K] K, π 1 = 1 := by
  let S : Submodule K E := Submodule.span K {(1 : E)}
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let proj : E →ₗ[K] S := S.projectionOnto T hST
  let e1 : K ≃ₗ[K] S := LinearEquiv.toSpanNonzeroSingleton K E (1 : E) one_ne_zero
  refine ⟨e1.symm.toLinearMap.comp proj, ?_⟩
  have h1S : (1 : E) ∈ S := Submodule.subset_span (Set.mem_singleton _)
  have hproj1 : proj 1 = ⟨1, h1S⟩ := Submodule.projectionOnto_apply_of_mem_left hST h1S
  change e1.symm (proj 1) = 1
  rw [hproj1]
  apply e1.injective
  rw [LinearEquiv.apply_symm_apply]
  ext
  rw [LinearEquiv.toSpanNonzeroSingleton_apply]
  simp

/-- **Universal Retraction Descent Lemma**: for a field extension `E / K`, a `K`-linear map
`T : V →ₗ[K] W`, an `E`-linear extension `T_E : E ⊗[K] V →ₗ[E] W_E` compatible with
`j : W →ₗ[K] W_E`, and a `K`-linear retraction `ρ : W_E →ₗ[K] W` satisfying
`ρ (e • j w) = π e • w` for a retraction `π : E →ₗ[K] K` with `π 1 = 1`, if
`j w ∈ LinearMap.range T_E`, then `∃ v : V, T v = w`. -/
theorem exists_descent_of_retraction {K E V W W_E : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup W_E] [Module K W_E] [Module E W_E]
    (T : V →ₗ[K] W) (T_E : (E ⊗[K] V) →ₗ[E] W_E) (j : W →ₗ[K] W_E)
    (π : E →ₗ[K] K) (hπ1 : π 1 = 1) (ρ : W_E →ₗ[K] W)
    (hρ : ∀ (e : E) (w : W), ρ (e • j w) = π e • w)
    (hcompat : ∀ v : V, T_E (1 ⊗ₜ[K] v) = j (T v))
    {w : W} (hw : j w ∈ LinearMap.range T_E) :
    ∃ v : V, T v = w := by
  obtain ⟨z, hz⟩ := hw
  let r_V : (E ⊗[K] V) →ₗ[K] V := (TensorProduct.lid K V).toLinearMap.comp (π.rTensor V)
  refine ⟨r_V z, ?_⟩
  have hcomm : ∀ u : E ⊗[K] V, T (r_V u) = ρ (T_E u) := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul e v =>
      have h1 : T_E (e ⊗ₜ[K] v) = e • j (T v) := by
        rw [show e ⊗ₜ[K] v = e • ((1 : E) ⊗ₜ[K] v) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, hcompat v]
      rw [h1, hρ e (T v)]
      simp [r_V]
    | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  rw [hcomm z, hz]
  have h1 := hρ 1 w
  rwa [one_smul, hπ1, one_smul] at h1

/-- **Faithful-Flat / Base-Change Descent for Vector Spaces**: for ANY field extension `E / K`,
`K`-vector spaces `V, W`, `K`-linear map `T : V →ₗ[K] W`, and `w : W`, if `1 ⊗ₜ w` lies in the
image of `T.baseChange E : E ⊗[K] V →ₗ[E] E ⊗[K] W`, then `∃ v : V, T v = w`. -/
theorem exists_descent_of_baseChange_mem_range {K E V W : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : V →ₗ[K] W) {w : W} (hw : (1 : E) ⊗ₜ[K] w ∈ LinearMap.range (T.baseChange E)) :
    ∃ v : V, T v = w := by
  obtain ⟨π, hπ1⟩ := exists_linear_retraction_one K E
  let j : W →ₗ[K] (E ⊗[K] W) := TensorProduct.mk K E W 1
  let ρ : (E ⊗[K] W) →ₗ[K] W := (TensorProduct.lid K W).toLinearMap.comp (π.rTensor W)
  refine exists_descent_of_retraction T (T.baseChange E) j π hπ1 ρ ?_ ?_ hw
  · intro e w'
    change ρ (e • ((1 : E) ⊗ₜ[K] w')) = π e • w'
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  · intro v
    exact LinearMap.baseChange_tmul T 1 v

/-- `K`-linear coefficient inclusion `K⟦X⟧ →ₗ[K] E⟦X⟧` induced by `[Algebra K E]`. -/
@[expose]
noncomputable def powerSeriesMapLinear {K E : Type*} [CommRing K] [CommRing E] [Algebra K E] :
    K⟦X⟧ →ₗ[K] E⟦X⟧ where
  toFun := PowerSeries.map (algebraMap K E)
  map_add' := map_add _
  map_smul' r P := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, PowerSeries.algebraMap_apply,
      PowerSeries.algebraMap_apply, PowerSeries.map_C, Algebra.algebraMap_self, RingHom.id_apply]

/-- Coefficientwise `K`-linear map `E⟦X⟧ →ₗ[K] K⟦X⟧` induced by a `K`-linear map `π : E →ₗ[K] K`. -/
@[expose]
noncomputable def powerSeriesCoeffMapLinear {K E : Type*} [CommRing K] [CommRing E]
    [Algebra K E] (π : E →ₗ[K] K) : E⟦X⟧ →ₗ[K] K⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦ π (PowerSeries.coeff n f)
  map_add' f g := by ext n; simp
  map_smul' c f := by
    ext n
    simp only [PowerSeries.coeff_mk, RingHom.id_apply, Algebra.smul_def,
      PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, Algebra.algebraMap_self]
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- **Power-Series Descent Lemma**: for ANY field extension `E / K` and `K`-linear map
`T : V →ₗ[K] K⟦X⟧`, if `PowerSeries.map (algebraMap K E) w` lies in the range of the `E`-linear
extension of `T`, then `∃ v : V, T v = w`. -/
theorem exists_descent_powerSeries_of_mem_range {K E V : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] (T : V →ₗ[K] K⟦X⟧) {w : K⟦X⟧}
    (hw : PowerSeries.map (algebraMap K E) w ∈
      LinearMap.range (((powerSeriesMapLinear (K := K) (E := E)).comp T).liftBaseChange E)) :
    ∃ v : V, T v = w := by
  obtain ⟨π, hπ1⟩ := exists_linear_retraction_one K E
  refine exists_descent_of_retraction T
    (((powerSeriesMapLinear (K := K) (E := E)).comp T).liftBaseChange E)
    (powerSeriesMapLinear (K := K) (E := E)) π hπ1 (powerSeriesCoeffMapLinear π) ?_ ?_ hw
  · intro e g
    ext n
    simp only [powerSeriesCoeffMapLinear, powerSeriesMapLinear, LinearMap.coe_mk,
      AddHom.coe_mk, PowerSeries.coeff_mk, PowerSeries.coeff_smul, PowerSeries.coeff_map,
      smul_eq_mul]
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  · intro v
    simp [LinearMap.liftBaseChange_tmul]

/-- `K`-linear coefficient inclusion `LaurentSeries K →ₗ[K] LaurentSeries E` induced by
`[Algebra K E]`. -/
@[expose]
noncomputable def laurentSeriesMapLinearMap {K E : Type*} [CommRing K] [CommRing E] [Algebra K E] :
    LaurentSeries K →ₗ[K] LaurentSeries E where
  toFun := HahnSeries.mapRingHom (algebraMap K E)
  map_add' := map_add _
  map_smul' c f := by
    ext n
    simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, RingHom.id_apply,
      HahnSeries.coeff_smul, Algebra.smul_def, map_mul]
    rfl

/-- Coefficientwise `K`-linear map `LaurentSeries E →ₗ[K] LaurentSeries K` induced by a `K`-linear
map `π : E →ₗ[K] K`. -/
@[expose]
noncomputable def laurentSeriesCoeffMapLinear {K E : Type*} [CommRing K] [CommRing E]
    [Algebra K E] (π : E →ₗ[K] K) : LaurentSeries E →ₗ[K] LaurentSeries K where
  toFun f :=
    { coeff := fun n ↦ π (f.coeff n)
      isPWO_support' := f.isPWO_support.mono fun n hn ↦ by
        intro h0
        apply hn
        change π (f.coeff n) = 0
        rw [h0, map_zero] }
  map_add' f g := by ext n; exact map_add π (f.coeff n) (g.coeff n)
  map_smul' c f := by ext n; exact map_smul π c (f.coeff n)

@[simp]
theorem laurentSeriesCoeffMapLinear_coeff {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    (π : E →ₗ[K] K) (f : LaurentSeries E) (n : ℤ) :
    (laurentSeriesCoeffMapLinear π f).coeff n = π (f.coeff n) := rfl

theorem laurentSeriesCoeffMapLinear_mul_left {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    (π : E →ₗ[K] K) (γ : LaurentSeries K) (f : LaurentSeries E) :
    laurentSeriesCoeffMapLinear π (HahnSeries.mapRingHom (algebraMap K E) γ * f) =
      γ * laurentSeriesCoeffMapLinear π f := by
  ext n
  rw [laurentSeriesCoeffMapLinear_coeff,
    HahnSeries.coeff_mul_left' γ.isPWO_support (fun m hm h0 ↦
      hm (by rw [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, h0, map_zero])),
    HahnSeries.coeff_mul_right' f.isPWO_support (fun m hm h0 ↦
      hm (by rw [laurentSeriesCoeffMapLinear_coeff, h0, map_zero])),
    map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [laurentSeriesCoeffMapLinear_coeff, HahnSeries.mapRingHom_apply, HahnSeries.map_coeff,
    ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- **Laurent-Series Descent Lemma**: for ANY field extension `E / K` and `K`-linear map
`T : V →ₗ[K] LaurentSeries K`, if `HahnSeries.mapRingHom (algebraMap K E) w` lies in the range of
the `E`-linear extension of `T`, then `∃ v : V, T v = w`. -/
theorem exists_descent_laurentSeries_of_mem_range {K E V : Type*} [Field K] [Field E]
    [Algebra K E] [AddCommGroup V] [Module K V] (T : V →ₗ[K] LaurentSeries K)
    {w : LaurentSeries K}
    (hw : HahnSeries.mapRingHom (algebraMap K E) w ∈
      LinearMap.range (((laurentSeriesMapLinearMap (K := K) (E := E)).comp T).liftBaseChange E)) :
    ∃ v : V, T v = w := by
  obtain ⟨π, hπ1⟩ := exists_linear_retraction_one K E
  refine exists_descent_of_retraction T
    (((laurentSeriesMapLinearMap (K := K) (E := E)).comp T).liftBaseChange E)
    (laurentSeriesMapLinearMap (K := K) (E := E)) π hπ1 (laurentSeriesCoeffMapLinear π) ?_ ?_ hw
  · intro e g
    ext n
    simp only [laurentSeriesCoeffMapLinear_coeff, laurentSeriesMapLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk, HahnSeries.coeff_smul, HahnSeries.mapRingHom_apply, HahnSeries.map_coeff,
      smul_eq_mul]
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  · intro v
    simp [LinearMap.liftBaseChange_tmul]

/-- **Function-Field Constant-Extension `q`-Expansion Descent**: if a function `g` in the constant
extension `FractionRing (E ⊗[K] F)` has Laurent `q`-expansion with coefficients in `K`, then `g`
descends to a unique `K`-rational function `a ∈ F`. -/
theorem exists_descent_fractionRing_laurentSeries {K E F : Type*} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F]
    (qExp : F →ₐ[K] LaurentSeries K)
    (qExp_E : FractionRing (E ⊗[K] F) →ₐ[E] LaurentSeries E)
    (hqExp_inj : Function.Injective qExp_E)
    (hqExp_compat : ∀ a : F,
      qExp_E (algebraMap (E ⊗[K] F) (FractionRing (E ⊗[K] F)) ((1 : E) ⊗ₜ[K] a)) =
        HahnSeries.mapRingHom (algebraMap K E) (qExp a))
    {g : FractionRing (E ⊗[K] F)} {γ : LaurentSeries K}
    (hg : qExp_E g = HahnSeries.mapRingHom (algebraMap K E) γ) :
    ∃ a : F,
      algebraMap (E ⊗[K] F) (FractionRing (E ⊗[K] F)) ((1 : E) ⊗ₜ[K] a) = g ∧
      qExp a = γ := by
  classical
  obtain ⟨⟨N, D⟩, hND⟩ := IsLocalization.surj (nonZeroDivisors (E ⊗[K] F)) g
  have hD_ne : D.1 ≠ 0 := nonZeroDivisors.ne_zero D.2
  let b := Module.Basis.ofVectorSpace K E
  have hex_π : ∃ π : E →ₗ[K] K,
      ((TensorProduct.lid K F).toLinearMap.comp (π.rTensor F)) D.1 ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hD_ne
    let ι := Module.Basis.ofVectorSpaceIndex K E
    let eB : E ⊗[K] F ≃ₗ[K] (ι →₀ K ⊗[K] F) :=
      (b.repr.rTensor F).trans (TensorProduct.finsuppLeft K K K F ι)
    apply eB.injective
    rw [map_zero]
    ext i
    have hi : ((TensorProduct.lid K F).toLinearMap.comp ((b.coord i).rTensor F)) D.1 = 0 :=
      h_all (b.coord i)
    have hcoeff : ∀ u : E ⊗[K] F,
        eB u i = (b.coord i).rTensor F u := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul e a =>
        change (TensorProduct.finsuppLeft K K K F ι) (b.repr e ⊗ₜ[K] a) i = _
        rw [TensorProduct.finsuppLeft_apply_tmul_apply, LinearMap.rTensor_tmul,
          Module.Basis.coord_apply]
      | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    rw [hcoeff D.1, Finsupp.zero_apply]
    exact (TensorProduct.lid K F).injective (by rw [map_zero]; exact hi)
  obtain ⟨π, hπD⟩ := hex_π
  let r_F : (E ⊗[K] F) →ₗ[K] F := (TensorProduct.lid K F).toLinearMap.comp (π.rTensor F)
  have hr_comm : ∀ u : E ⊗[K] F,
      laurentSeriesCoeffMapLinear π (qExp_E (algebraMap (E ⊗[K] F) _ u)) = qExp (r_F u) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul e a =>
      have hu_mul : e ⊗ₜ[K] a = (e ⊗ₜ[K] (1 : F)) * ((1 : E) ⊗ₜ[K] a) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hmap_e : algebraMap (E ⊗[K] F) (FractionRing (E ⊗[K] F)) (e ⊗ₜ[K] (1 : F)) =
          algebraMap E (FractionRing (E ⊗[K] F)) e := by
        rw [IsScalarTower.algebraMap_apply E (E ⊗[K] F) (FractionRing (E ⊗[K] F))]
        rfl
      have hqE_val : qExp_E (algebraMap (E ⊗[K] F) _ (e ⊗ₜ[K] a)) =
          e • HahnSeries.mapRingHom (algebraMap K E) (qExp a) := by
        rw [hu_mul, map_mul, map_mul, hmap_e, qExp_E.commutes, hqExp_compat a,
          laurentSeries_algebraMap_mul_eq_smul]
      have hr_ea : r_F (e ⊗ₜ[K] a) = π e • a := by
        simp [r_F]
      rw [hqE_val, hr_ea, Algebra.smul_def, map_mul, qExp.commutes,
        laurentSeries_algebraMap_mul_eq_smul]
      ext n
      simp only [laurentSeriesCoeffMapLinear_coeff, HahnSeries.coeff_smul,
        HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, smul_eq_mul]
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  have hmul_E : qExp_E (algebraMap (E ⊗[K] F) _ N) =
      HahnSeries.mapRingHom (algebraMap K E) γ * qExp_E (algebraMap (E ⊗[K] F) _ D.1) := by
    have h1 := congrArg qExp_E hND
    rw [map_mul, hg] at h1
    exact h1.symm
  have hmul_K : qExp (r_F N) = γ * qExp (r_F D.1) := by
    rw [← hr_comm N, hmul_E, laurentSeriesCoeffMapLinear_mul_left, hr_comm D.1]
  have hD_q_ne : qExp (r_F D.1) ≠ 0 := fun h0 ↦
    hπD (qExp.toRingHom.injective (h0.trans (map_zero _).symm))
  let a : F := r_F N / r_F D.1
  have hqa : qExp a = γ := by
    rw [map_div₀, hmul_K, mul_div_cancel_right₀ _ hD_q_ne]
  refine ⟨a, ?_, hqa⟩
  apply hqExp_inj
  rw [hqExp_compat, hqa, hg]

end LinearAlgebraDescent

/-! ### 2. `K_f`-Descent of `cuspFormToKaehlerDiff` via `q`-Expansions -/

section ModularDifferentialDescent

/-- The `K_f`-rational formal power series `f(q) / q = ∑_{k≥0} a_{k+1}(f) q^k` as a Laurent series
in `LaurentSeries (TauCeti.CoefficientField f)`. -/
@[expose]
noncomputable def newformQExpansionDivQ {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2) :
    LaurentSeries (TauCeti.CoefficientField f) :=
  ((PowerSeries.mk fun k ↦
    (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1) :
      TauCeti.CoefficientField f)) : LaurentSeries (TauCeti.CoefficientField f))

/-- Under `TauCeti.CoefficientField f ↪ ℂ`, `newformQExpansionDivQ f` maps to
`q⁻¹ * qExpansion 1 F` for any weight-two cusp form `F ∈ S₂(Γ₁(M))` whose `q`-expansion agrees
with `f.toCuspForm`. -/
theorem map_newformQExpansionDivQ_eq {N M : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hFq : qExpansion 1 F = qExpansion 1 f.toCuspForm) :
    HahnSeries.mapRingHom (algebraMap (TauCeti.CoefficientField f) ℂ) (newformQExpansionDivQ f) =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) * (qExpansion 1 F : LaurentSeries ℂ) := by
  ext n
  rw [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, HahnSeries.coeff_single_mul, one_mul]
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, show (k : ℤ) - (-1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      HahnSeries.ofPowerSeries_apply_coeff, newformQExpansionDivQ,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, hFq]
    simp
  | negSucc k =>
    have hL : (newformQExpansionDivQ f).coeff (Int.negSucc k) = 0 :=
      (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩) _ (Int.negSucc_lt_zero k)
    rw [hL, map_zero]
    cases k with
    | zero =>
      have h0 : Int.negSucc 0 - (-1 : ℤ) = ((0 : ℕ) : ℤ) := by decide
      rw [h0, HahnSeries.ofPowerSeries_apply_coeff]
      simp [CuspFormClass.qExpansion_coeff_zero]
    | succ j =>
      have hneg : Int.negSucc (j + 1) - (-1 : ℤ) < 0 := by omega
      symm
      exact (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩) _ hneg

/-- The canonical level-raised cusp form `V₁(f) ∈ S₂(Γ₁(M))` has the same `q`-expansion as
`f.toCuspForm`. -/
theorem qExpansion_levelRaise_one_newform {N M : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (hNM : N ∣ M) :
    qExpansion 1 (TauCeti.CuspForm.levelRaise 1
      (Gamma1_map_le_conjAct_scaleGL_of_dvd (show 1 * N ∣ M by simpa only [one_mul] using hNM))
      f.toCuspForm) =
      qExpansion 1 f.toCuspForm := by
  ext n
  rw [TauCeti.CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map N)]
  simp

/-- Derivation `a ↦ (qExp a)'` associated with an `R`-algebra homomorphism
`qExp : A →ₐ[R] LaurentSeries K`. -/
noncomputable def laurentDerivOfAlgHom {R A K : Type*} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra R K] (qExp : A →ₐ[R] LaurentSeries K)
    [Algebra A (LaurentSeries K)] (hq : ∀ a : A, algebraMap A (LaurentSeries K) a = qExp a) :
    Derivation R A (LaurentSeries K) where
  toLinearMap :=
    { toFun := fun a ↦ LaurentSeries.derivative K (qExp a)
      map_add' := fun a b ↦ by rw [map_add, map_add]
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, qExp.commutes]
        ext n
        have hC : algebraMap R (LaurentSeries K) r * qExp a = r • qExp a := by
          ext m
          simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
            HahnSeries.ofPowerSeries_C, Algebra.smul_def]
        rw [hC]
        simp [Algebra.smul_def] }
  map_one_eq_zero' := by
    change LaurentSeries.derivative K (qExp 1) = 0
    rw [map_one, ← TauCeti.laurentSeriesDerivation_apply]
    exact (TauCeti.laurentSeriesDerivation K).map_one_eq_zero
  leibniz' a b := by
    change LaurentSeries.derivative K (qExp (a * b)) =
      a • LaurentSeries.derivative K (qExp b) + b • LaurentSeries.derivative K (qExp a)
    rw [map_mul, LaurentSeries.derivative_mul, Algebra.smul_def, Algebra.smul_def, hq a, hq b]
    ring

/-- Scalar tower `R → A → LaurentSeries K` induced by `qExp : A →ₐ[R] LaurentSeries K`. -/
lemma isScalarTower_laurentOfAlgHom {R A K : Type*} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra R K] (qExp : A →ₐ[R] LaurentSeries K) :
    let _ : Algebra A (LaurentSeries K) := qExp.toRingHom.toAlgebra
    IsScalarTower R A (LaurentSeries K) := by
  let _ : Algebra A (LaurentSeries K) := qExp.toRingHom.toAlgebra
  refine ⟨fun r a f ↦ ?_⟩
  rw [Algebra.smul_def (A := LaurentSeries K) (r • a), Algebra.smul_def (A := LaurentSeries K) a,
    RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Algebra.smul_def, map_mul, qExp.commutes, mul_assoc]
  ext n
  simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    Algebra.smul_def]

/-- Auxiliary pullback map from `Ω[A⁄R]` to `LaurentSeries K` given explicit scalar tower data. -/
noncomputable def kaehlerToLaurentDerivAux {R A K : Type*} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra R K] (qExp : A →ₐ[R] LaurentSeries K)
    [Algebra A (LaurentSeries K)] [IsScalarTower R A (LaurentSeries K)]
    (hq : ∀ a : A, algebraMap A (LaurentSeries K) a = qExp a) :
    Ω[A⁄R] →ₗ[R] LaurentSeries K :=
  (laurentDerivOfAlgHom qExp hq).liftKaehlerDifferential.restrictScalars R

/-- Pullback of a Kähler differential `ω ∈ Ω[A⁄R]` to a Laurent series along an `R`-algebra map
`qExp : A →ₐ[R] LaurentSeries K` (`a • D b ↦ qExp a * (qExp b)'`). -/
noncomputable def kaehlerToLaurentDerivOver {R A K : Type*} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra R K] (qExp : A →ₐ[R] LaurentSeries K) :
    Ω[A⁄R] →ₗ[R] LaurentSeries K :=
  let _ : Algebra A (LaurentSeries K) := qExp.toRingHom.toAlgebra
  let _ : IsScalarTower R A (LaurentSeries K) := isScalarTower_laurentOfAlgHom qExp
  kaehlerToLaurentDerivAux qExp fun _ ↦ rfl

@[simp]
theorem kaehlerToLaurentDerivOver_D {R A K : Type*} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra R K] (qExp : A →ₐ[R] LaurentSeries K) (a : A) :
    kaehlerToLaurentDerivOver qExp (KaehlerDifferential.D R A a) =
      LaurentSeries.derivative K (qExp a) :=
  let _ : Algebra A (LaurentSeries K) := qExp.toRingHom.toAlgebra
  let _ : IsScalarTower R A (LaurentSeries K) := isScalarTower_laurentOfAlgHom qExp
  Derivation.liftKaehlerDifferential_comp_D (laurentDerivOfAlgHom qExp fun _ ↦ rfl) a

@[simp]
theorem kaehlerToLaurentDerivOver_smul {R A K : Type*} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra R K] (qExp : A →ₐ[R] LaurentSeries K) (a : A) (ω₀ : Ω[A⁄R]) :
    kaehlerToLaurentDerivOver qExp (a • ω₀) = qExp a * kaehlerToLaurentDerivOver qExp ω₀ :=
  let _ : Algebra A (LaurentSeries K) := qExp.toRingHom.toAlgebra
  let _ : IsScalarTower R A (LaurentSeries K) := isScalarTower_laurentOfAlgHom qExp
  (laurentDerivOfAlgHom qExp fun _ ↦ rfl).liftKaehlerDifferential.map_smul a ω₀

/-- Base-changed `K`-linear Laurent `q`-expansion map `(K ⊗[R] Ω[A⁄R]) →ₗ[K] LaurentSeries K`
along `qExp : A →ₐ[R] LaurentSeries K`. -/
noncomputable def kaehlerBaseChangeToLaurentDeriv {R K A : Type*} [CommRing R] [Field K]
    [CommRing A] [Algebra R A] [Algebra R K] (qExp : A →ₐ[R] LaurentSeries K) :
    (K ⊗[R] Ω[A⁄R]) →ₗ[K] LaurentSeries K :=
  (kaehlerToLaurentDerivOver qExp).liftBaseChange K

@[simp]
theorem kaehlerBaseChangeToLaurentDeriv_tmul {R K A : Type*} [CommRing R] [Field K]
    [CommRing A] [Algebra R A] [Algebra R K] (qExp : A →ₐ[R] LaurentSeries K)
    (c : K) (ω₀ : Ω[A⁄R]) :
    kaehlerBaseChangeToLaurentDeriv qExp (c ⊗ₜ[R] ω₀) =
      c • kaehlerToLaurentDerivOver qExp ω₀ := by
  rw [kaehlerBaseChangeToLaurentDeriv, LinearMap.liftBaseChange_tmul]

/-- Canonical `E`-linear map `E ⊗[K] (K ⊗[R] Ω[A⁄R]) →ₗ[E] Ω[B⁄E]` induced by an `R`-algebra
homomorphism `ι : A →ₐ[R] B`. -/
noncomputable def kaehlerBaseChangeMap {R K E A B : Type*} [CommRing R] [Field K] [Field E]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R K] [Algebra K E] [Algebra R E]
    [IsScalarTower R K E] [Algebra E B] [Algebra R B] [IsScalarTower R E B] (ι : A →ₐ[R] B) :
    (E ⊗[K] (K ⊗[R] Ω[A⁄R])) →ₗ[E] Ω[B⁄E] :=
  let _ : Algebra A B := ι.toRingHom.toAlgebra
  have _ : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := B) fun r ↦ (ι.commutes r).symm
  let base : Ω[A⁄R] →ₗ[R] Ω[B⁄E] := (KaehlerDifferential.map R E A B).restrictScalars R
  (base.liftBaseChange E).comp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R K E E Ω[A⁄R]).toLinearMap

@[simp]
theorem kaehlerBaseChangeMap_tmul_D {R K E A B : Type*} [CommRing R] [Field K] [Field E]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R K] [Algebra K E] [Algebra R E]
    [IsScalarTower R K E] [Algebra E B] [Algebra R B] [IsScalarTower R E B] (ι : A →ₐ[R] B)
    (e : E) (k : K) (a : A) :
    kaehlerBaseChangeMap (K := K) (E := E) ι (e ⊗ₜ[K] (k ⊗ₜ[R] KaehlerDifferential.D R A a)) =
      (e * algebraMap K E k) • KaehlerDifferential.D E B (ι a) := by
  unfold kaehlerBaseChangeMap
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.liftBaseChange_tmul,
    LinearMap.coe_restrictScalars, KaehlerDifferential.map_D]
  rw [Algebra.smul_def, mul_comm]
  rfl

theorem kaehlerBaseChangeMap_tmul_smul {R K E A B : Type*} [CommRing R] [Field K] [Field E]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R K] [Algebra K E] [Algebra R E]
    [IsScalarTower R K E] [Algebra E B] [Algebra R B] [IsScalarTower R E B] (ι : A →ₐ[R] B)
    (e : E) (k : K) (a : A) (ω₀ : Ω[A⁄R]) :
    kaehlerBaseChangeMap (K := K) (E := E) ι (e ⊗ₜ[K] (k ⊗ₜ[R] (a • ω₀))) =
      ι a • kaehlerBaseChangeMap (K := K) (E := E) ι (e ⊗ₜ[K] (k ⊗ₜ[R] ω₀)) := by
  let _ : Algebra A B := ι.toRingHom.toAlgebra
  have _ : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := B) fun r ↦ (ι.commutes r).symm
  unfold kaehlerBaseChangeMap
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.liftBaseChange_tmul,
    LinearMap.coe_restrictScalars, map_smul]
  rw [← IsScalarTower.algebraMap_smul B a, smul_comm]
  rfl

/-- Evaluating `kaehlerToLaurentDerivOver (laurentQExpansion (cuspDatumInftyX1 M))` on
`cuspFormToKaehlerDiff M F` recovers `q⁻¹ * qExpansion 1 F`. -/
theorem kaehlerToLaurentDerivOver_cuspFormToKaehlerDiff {M : ℕ} [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    kaehlerToLaurentDerivOver
        (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M))
        (cuspFormToKaehlerDiff M F) =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) * (qExpansion 1 F : LaurentSeries ℂ) := by
  have hω : cuspFormToKaehlerDiff M F =
      ((kaehlerBasisOfSeparating (transcendental_jFuncX1 M)).coord ()
        (cuspFormToKaehlerDiff M F)) •
        KaehlerDifferential.D ℂ (RiemannSurface.MeromorphicFunction (X1 M)) (jFuncX1 M) := by
    have hsum :=
      ((kaehlerBasisOfSeparating (transcendental_jFuncX1 M)).sum_repr
        (cuspFormToKaehlerDiff M F)).symm
    simpa [Module.Basis.coord_apply] using hsum
  rw [hω, kaehlerToLaurentDerivOver_smul, kaehlerToLaurentDerivOver_D]
  exact qExpansion_cuspFormToRegularDiff_of_separating F (transcendental_jFuncX1 M)

/-- **`K_f`-Descent of `cuspFormToKaehlerDiff` to `K_f ⊗[R] Ω[A_mod⁄R]`**: given an
`R := CoeffRingAtPrime f ℓ`-algebra `A_mod` equipped with a `K_f`-rational `q`-expansion
`qExp_A : A_mod →ₐ[R] LaurentSeries K_f` and a compatible embedding `ι_ℂ : A_mod →ₐ[R] ℳ(X1 M)`
matching `laurentQExpansion (cuspDatumInftyX1 M)` at `∞`, if `cuspFormToKaehlerDiff M F` (for any
`F ∈ S₂(Γ₁(M))` with `qExpansion 1 F = qExpansion 1 f.toCuspForm`) lies in the image of
`kaehlerBaseChangeMap ι_ℂ`, then linear-algebra descent produces a `K_f`-rational Kähler
differential `ω_alg : K_f ⊗[R] Ω[A_mod⁄R]` with `q`-expansion `newformQExpansionDivQ f`
(`f(q) dq/q` in `K_f⟦q⟧`). -/
theorem exists_kaehlerDiff_over_coeffField {N M ℓ : ℕ} [NeZero N] [NeZero M] [Fact ℓ.Prime]
    (f : HeckeRing.GL2.Newform N 2)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hFq : qExpansion 1 F = qExpansion 1 f.toCuspForm)
    {A_mod : Type*} [CommRing A_mod] [Algebra (CoeffRingAtPrime f ℓ) A_mod] :
    let R := CoeffRingAtPrime f ℓ
    let K_f := TauCeti.CoefficientField f
    let _ : Algebra R K_f := (coeffRingAtPrimeHom f ℓ).toAlgebra
    let _ : Algebra R ℂ := ((algebraMap K_f ℂ).comp (coeffRingAtPrimeHom f ℓ)).toAlgebra
    have : IsScalarTower R K_f ℂ :=
      IsScalarTower.of_algebraMap_eq (R := R) (S := K_f) (A := ℂ) fun _ ↦ rfl
    let _ : Algebra R (RiemannSurface.MeromorphicFunction (X1 M)) :=
      ((algebraMap ℂ (RiemannSurface.MeromorphicFunction (X1 M))).comp (algebraMap R ℂ)).toAlgebra
    have : IsScalarTower R ℂ (RiemannSurface.MeromorphicFunction (X1 M)) :=
      IsScalarTower.of_algebraMap_eq (R := R) (S := ℂ)
        (A := RiemannSurface.MeromorphicFunction (X1 M)) fun _ ↦ rfl
    ∀ (qExp_A : A_mod →ₐ[R] LaurentSeries K_f)
      (ι_ℂ : A_mod →ₐ[R] RiemannSurface.MeromorphicFunction (X1 M)),
      (∀ a : A_mod,
        Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M) (ι_ℂ a) =
          HahnSeries.mapRingHom (algebraMap K_f ℂ) (qExp_A a)) →
      cuspFormToKaehlerDiff M F ∈
        LinearMap.range (kaehlerBaseChangeMap (K := K_f) (E := ℂ) ι_ℂ) →
      ∃ ω_alg : K_f ⊗[R] Ω[A_mod⁄R],
        kaehlerBaseChangeToLaurentDeriv qExp_A ω_alg = newformQExpansionDivQ f := by
  dsimp only
  let R := CoeffRingAtPrime f ℓ
  let K_f := TauCeti.CoefficientField f
  let _ : Algebra R K_f := (coeffRingAtPrimeHom f ℓ).toAlgebra
  let _ : Algebra R ℂ := ((algebraMap K_f ℂ).comp (coeffRingAtPrimeHom f ℓ)).toAlgebra
  have _ : IsScalarTower R K_f ℂ :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := K_f) (A := ℂ) fun _ ↦ rfl
  let _ : Algebra R (RiemannSurface.MeromorphicFunction (X1 M)) :=
    ((algebraMap ℂ (RiemannSurface.MeromorphicFunction (X1 M))).comp (algebraMap R ℂ)).toAlgebra
  have _ : IsScalarTower R ℂ (RiemannSurface.MeromorphicFunction (X1 M)) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := ℂ)
      (A := RiemannSurface.MeromorphicFunction (X1 M)) fun _ ↦ rfl
  intro qExp_A ι_ℂ hq_compat hreg
  let T : (K_f ⊗[R] Ω[A_mod⁄R]) →ₗ[K_f] LaurentSeries K_f :=
    kaehlerBaseChangeToLaurentDeriv qExp_A
  refine exists_descent_laurentSeries_of_mem_range (E := ℂ) T ?_
  obtain ⟨z, hz⟩ := hreg
  refine ⟨z, ?_⟩
  rw [map_newformQExpansionDivQ_eq f F hFq, ← kaehlerToLaurentDerivOver_cuspFormToKaehlerDiff F,
    ← hz]
  let qX1 : Ω[RiemannSurface.MeromorphicFunction (X1 M)⁄ℂ] →ₗ[ℂ] LaurentSeries ℂ :=
    kaehlerToLaurentDerivOver (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M))
  have hcomm : ∀ u : ℂ ⊗[K_f] (K_f ⊗[R] Ω[A_mod⁄R]),
      ((laurentSeriesMapLinearMap (K := K_f) (E := ℂ)).comp T).liftBaseChange ℂ u =
        qX1 (kaehlerBaseChangeMap (K := K_f) (E := ℂ) ι_ℂ u) := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | tmul c v =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ ih₁ ih₂ => simp [TensorProduct.tmul_add, map_add, ih₁, ih₂]
      | tmul k ω₀ =>
        have hω_mem : ω₀ ∈ Submodule.span A_mod (Set.range (KaehlerDifferential.D R A_mod)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hω_mem
        · rintro _ ⟨a, rfl⟩
          rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
            kaehlerBaseChangeToLaurentDeriv_tmul, kaehlerToLaurentDerivOver_D,
            kaehlerBaseChangeMap_tmul_D]
          dsimp only [qX1]
          rw [(kaehlerToLaurentDerivOver _).map_smul, kaehlerToLaurentDerivOver_D, hq_compat a]
          simp only [laurentSeriesMapLinearMap, LinearMap.coe_mk, AddHom.coe_mk, map_smul]
          ext n
          simp [HahnSeries.mapRingHom_apply, Algebra.smul_def]
          ring
        · simp
        · intro x y _ _ hx hy
          simp only [TensorProduct.tmul_add, map_add, hx, hy]
        · intro a x _ hx
          rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
            kaehlerBaseChangeToLaurentDeriv_tmul, kaehlerToLaurentDerivOver_smul,
            kaehlerBaseChangeMap_tmul_smul]
          dsimp only [qX1]
          rw [kaehlerToLaurentDerivOver_smul, ← hx, LinearMap.liftBaseChange_tmul,
            LinearMap.comp_apply, kaehlerBaseChangeToLaurentDeriv_tmul, hq_compat a]
          simp only [laurentSeriesMapLinearMap, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_mul,
            mul_smul_comm]
          rfl
  exact hcomm z

/-- **`K_f`-Model Descent of `cuspFormToKaehlerDiff` via `FractionRing (ℂ ⊗[K_f] F_{K_f}) ≃ₐ`**:
given any function field `F_{K_f}` over `K_f := TauCeti.CoefficientField f` equipped with a
`q`-expansion `qExp_F : F_{K_f} →ₐ[K_f] LaurentSeries K_f` and a `ℂ`-isomorphism
`e_ℂ : FractionRing (ℂ ⊗[K_f] F_{K_f}) ≃ₐ[ℂ] ℳ(X1 M)` matching `q`-expansions at `∞`, both
`jFuncX1 M` and `cuspFormQuotientJ M F` (for any `F ∈ S₂(Γ₁(M))` with
`qExpansion 1 F = qExpansion 1 f.toCuspForm`) descend to `F_{K_f}`, producing a canonical
`K_f`-rational Kähler differential `g_alg • d j_alg ∈ Ω[F_{K_f}⁄K_f]` mapping to
`cuspFormToKaehlerDiff M F` with `q`-expansion `newformQExpansionDivQ f`. -/
theorem exists_kaehlerDiff_of_smooth_model_iso {N M : ℕ} [NeZero N] [NeZero M]
    (f : HeckeRing.GL2.Newform N 2)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hFq : qExpansion 1 F = qExpansion 1 f.toCuspForm)
    {F_K : Type*} [Field F_K] [Algebra (TauCeti.CoefficientField f) F_K]
    (qExp_F : F_K →ₐ[TauCeti.CoefficientField f] LaurentSeries (TauCeti.CoefficientField f))
    (e_ℂ : FractionRing (ℂ ⊗[TauCeti.CoefficientField f] F_K) ≃ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1 M))
    (hq_compat : ∀ a : F_K,
      Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M)
          (e_ℂ (algebraMap (ℂ ⊗[TauCeti.CoefficientField f] F_K) _ ((1 : ℂ) ⊗ₜ a))) =
        HahnSeries.mapRingHom (algebraMap (TauCeti.CoefficientField f) ℂ) (qExp_F a)) :
    ∃ (g_alg j_alg : F_K),
      e_ℂ (algebraMap (ℂ ⊗[TauCeti.CoefficientField f] F_K) _ ((1 : ℂ) ⊗ₜ g_alg)) =
        cuspFormQuotientJ M F ∧
      e_ℂ (algebraMap (ℂ ⊗[TauCeti.CoefficientField f] F_K) _ ((1 : ℂ) ⊗ₜ j_alg)) =
        jFuncX1 M ∧
      kaehlerToLaurentDerivOver qExp_F
          (g_alg • KaehlerDifferential.D (TauCeti.CoefficientField f) F_K j_alg) =
        newformQExpansionDivQ f := by
  let K_f := TauCeti.CoefficientField f
  let qExp_E : FractionRing (ℂ ⊗[K_f] F_K) →ₐ[ℂ] LaurentSeries ℂ :=
    (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M)).comp e_ℂ.toAlgHom
  have hqExp_E_inj : Function.Injective qExp_E :=
    (Subgroup.CompactifiedQuotient.laurentQExpansion_injective (cuspDatumInftyX1 M)).comp
      e_ℂ.injective
  have hF_in_Kf : ∀ n : ℕ, (qExpansion 1 F).coeff n ∈ K_f.toSubfield := fun n ↦ by
    rw [hFq]
    exact (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) n : K_f).2
  have hg_mem := cuspFormQuotientJ_mem_coeffSubfield M K_f.toSubfield hF_in_Kf
  obtain ⟨γ_g0, hγ_g0⟩ :=
    (Subgroup.CompactifiedQuotient.mem_coeffSubfield_iff_exists_mapRingHom_eq
      (D := cuspDatumInftyX1 M) (K := K_f.toSubfield) (F := cuspFormQuotientJ M F)).mp hg_mem
  let γ_g : LaurentSeries K_f :=
    HahnSeries.mapRingHom
      { toFun := fun x : K_f.toSubfield ↦ (⟨x.1, x.2⟩ : K_f)
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      γ_g0
  have hγ_g : HahnSeries.mapRingHom (algebraMap K_f ℂ) γ_g =
      Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M)
        (cuspFormQuotientJ M F) := by
    rw [← hγ_g0]
    ext n
    simp [γ_g, HahnSeries.mapRingHom_apply]
    rfl
  obtain ⟨g_alg, hg_alg, -⟩ := exists_descent_fractionRing_laurentSeries qExp_F qExp_E
    hqExp_E_inj hq_compat (g := e_ℂ.symm (cuspFormQuotientJ M F))
    (γ := γ_g) (by simpa [qExp_E] using hγ_g.symm)
  have hj_mem : ∃ γ_j : LaurentSeries K_f,
      HahnSeries.mapRingHom (algebraMap K_f ℂ) γ_j =
        Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M) (jFuncX1 M) := by
    have hps_mem (p : PowerSeries ℂ) (hp : ∀ n : ℕ, p.coeff n ∈ K_f.toSubfield) :
        ∃ ψ : LaurentSeries K_f, HahnSeries.mapRingHom (algebraMap K_f ℂ) ψ =
          (p : LaurentSeries ℂ) := by
      refine ⟨((PowerSeries.mk fun n ↦ (⟨p.coeff n, hp n⟩ : K_f)) : LaurentSeries K_f), ?_⟩
      ext n; cases n with
      | ofNat k =>
        rw [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, Int.ofNat_eq_natCast,
          HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
          PowerSeries.coeff_mk]
        rfl
      | negSucc k =>
        rw [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff]
        have h0 (R : Type) [CommRing R] (q : PowerSeries R) :
            ((q : LaurentSeries R).coeff (Int.negSucc k)) = 0 :=
          (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨q, rfl⟩) _ (Int.negSucc_lt_zero k)
        rw [h0 K_f _, h0 ℂ p, map_zero]
    obtain ⟨ψΔ, hψΔ⟩ := hps_mem (qExpansion 1 ModularForm.discriminant) fun n ↦ by
      obtain ⟨m, hm⟩ := TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n
      exact hm ▸ intCast_mem K_f.toSubfield m
    obtain ⟨ψE4, hψE4⟩ := hps_mem (qExpansion 1 ModularForm.E₄) fun n ↦ by
      obtain ⟨m, hm⟩ := TauCeti.ModularForm.exists_E₄_qExpansion_coeff_eq_intCast n
      exact hm ▸ intCast_mem K_f.toSubfield m
    refine ⟨ψE4 ^ 3 / ψΔ, ?_⟩
    rw [laurentQExpansion_jFuncX1]
    have hj_def : TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j =
        (qExpansion 1 ModularForm.E₄ : LaurentSeries ℂ) ^ 3 /
          (qExpansion 1 ModularForm.discriminant : LaurentSeries ℂ) := by
      have hE4_an := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos
        one_mem_strictPeriods_SL
      have hΔ_an := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
        one_mem_strictPeriods_SL
      have hE4_3 : AnalyticAt ℂ (cuspFunction 1 (⇑ModularForm.E₄ ^ 3)) 0 := by
        rw [TauCeti.UpperHalfPlane.cuspFunction_pow hE4_an.continuousAt 3]; exact hE4_an.pow 3
      have hj_eq : TauCeti.ModularForm.j = (⇑ModularForm.E₄ ^ 3) / ⇑CuspForm.discriminant := by
        funext z
        simp only [Pi.div_apply, Pi.pow_apply, CuspForm.coe_discriminant]
        exact TauCeti.ModularForm.j_apply z
      rw [hj_eq,
        TauCeti.UpperHalfPlane.laurentQExpansion_div hE4_3.meromorphicAt hΔ_an.meromorphicAt,
        TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hE4_3,
        TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ_an,
        TauCeti.UpperHalfPlane.qExpansion_pow hE4_an 3, CuspForm.coe_discriminant]
      simp
    rw [hj_def, map_div₀, map_pow, hψE4, hψΔ]
  obtain ⟨γ_j, hγ_j⟩ := hj_mem
  obtain ⟨j_alg, hj_alg, -⟩ := exists_descent_fractionRing_laurentSeries qExp_F qExp_E
    hqExp_E_inj hq_compat (g := e_ℂ.symm (jFuncX1 M)) (γ := γ_j)
    (by simpa [qExp_E] using hγ_j.symm)
  refine ⟨g_alg, j_alg, ?_, ?_, ?_⟩
  · rw [hg_alg, AlgEquiv.apply_symm_apply]
  · rw [hj_alg, AlgEquiv.apply_symm_apply]
  · apply HahnSeries.mapRingHom_injective (algebraMap K_f ℂ).injective
    rw [kaehlerToLaurentDerivOver_smul, kaehlerToLaurentDerivOver_D, map_mul,
      map_newformQExpansionDivQ_eq f F hFq, ← qExpansion_cuspFormToRegularDiff F]
    have h1 : HahnSeries.mapRingHom (algebraMap K_f ℂ) (qExp_F g_alg) =
        Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M)
          (cuspFormQuotientJ M F) := by
      rw [← hq_compat g_alg, hg_alg, AlgEquiv.apply_symm_apply]
    have h2 : HahnSeries.mapRingHom (algebraMap K_f ℂ)
          (LaurentSeries.derivative K_f (qExp_F j_alg)) =
        LaurentSeries.derivative ℂ
          (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M) (jFuncX1 M)) := by
      have hcomm_d : HahnSeries.mapRingHom (algebraMap K_f ℂ)
            (LaurentSeries.derivative K_f (qExp_F j_alg)) =
          LaurentSeries.derivative ℂ (HahnSeries.mapRingHom (algebraMap K_f ℂ) (qExp_F j_alg)) := by
        ext n
        simp [HahnSeries.mapRingHom_apply]
      rw [hcomm_d, ← hq_compat j_alg, hj_alg, AlgEquiv.apply_symm_apply]
    rw [h1, h2]

end ModularDifferentialDescent

end PaperLib.GaloisRepresentation.ModularNewform.ModularDvrModel
