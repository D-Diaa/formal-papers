/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HermitianManifold.CohomologyPairing

import PaperLib.Geometry.Hodge.DdbarDecomposition
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Plane
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ZeroDim
import TauCeti.Geometry.Manifold.DifferentialForm.Plane.Complex

/-!
# Zero-Dimensional Complex Cohomology Duality and Noncompactness Sharpness

Let `M` be a smooth complex manifold without boundary modelled on a finite-dimensional complex
normed space `E` of complex dimension `n = Module.finrank ℂ E`. Building on the metric-independent
top-bidegree wedge-integration pairings of
`PaperLib.Geometry.HermitianManifold.CohomologyPairing`, this module establishes under standard
Lean axioms:

1. **Unconditional zero-dimensional duality**:
   complete proofs under standard Lean axioms of Dolbeault, Bott–Chern, and Aeppli finiteness and
   bijectivity of `dolbeaultSerrePairing` and `bottChernAeppliPairing` when `Module.finrank ℂ E = 0`
   (`HermitianManifold.finite_and_bijective_serrePairing_of_finrank_eq_zero`,
   `HermitianManifold.finite_and_bijective_bottChernAeppliPairing_of_finrank_eq_zero`,
   `HermitianManifold.compact_complex_cohomology_duality_of_finrank_eq_zero`).
2. **Noncompactness sharpness on `ℂ`**:
   infinite-dimensionality over `ℂ` of `H^{0, 0}_{∂̄}(ℂ; ℂ)`, `H^{0, 0}_A(ℂ; ℂ)`, and
   `H^{1, 0}_BC(ℂ; ℂ)` on the noncompact complex plane `ℂ`, showing that `CompactSpace M` cannot be
   dropped.

## Main declarations

- `HermitianManifold.finite_and_bijective_serrePairing_of_finrank_eq_zero`,
  `HermitianManifold.finite_and_bijective_bottChernAeppliPairing_of_finrank_eq_zero`,
  `HermitianManifold.compact_complex_cohomology_duality_of_finrank_eq_zero`
- `HermitianManifold.not_finite_dolbeaultCohomology_complex_zero_zero`,
  `HermitianManifold.not_finite_aeppliCohomology_complex_zero_zero`,
  `HermitianManifold.not_finite_bottChernCohomology_complex_one_zero`
-/

public section

noncomputable section

open Module Set TauCeti
open scoped ComplexConjugate ContDiff Manifold Topology TauCeti.ComplexManifold

namespace HermitianManifold

/-! ### 1. Unconditional zero-dimensional duality under standard Lean axioms -/

section ZeroDim

open SmoothAlmostComplexStructure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
private theorem subsingleton_of_finrank_complex_eq_zero (hn : finrank ℂ E = 0) :
    Subsingleton E :=
  subsingleton_of_forall_eq (0 : E) (finrank_zero_iff_forall_zero.mp hn)

omit [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem discreteTopology_of_finrank_eq_zero (hn : finrank ℂ E = 0) :
    DiscreteTopology M := by
  have : Subsingleton E := subsingleton_of_finrank_complex_eq_zero hn
  rw [discreteTopology_iff_forall_isOpen]; intro s
  have hs : s = ⋃ x ∈ s, ({x} : Set M) := by ext y; simp
  rw [hs]; refine isOpen_biUnion fun x _ ↦ ?_
  rw [← extChartAt_source_zeroDim (I := 𝓘(ℂ, E)) x]; exact isOpen_extChartAt_source x

omit [CompactSpace M] [T2Space M] in
private def zeroDimFunctionToTypeForm (hn : finrank ℂ E = 0) (f : M → ℂ) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 0 := by
  have : DiscreteTopology M := discreteTopology_of_finrank_eq_zero hn
  let fSmooth : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨f, contMDiff_of_discreteTopology⟩
  exact ⟨SmoothForm.ofFunction fSmooth,
    ((ofComplexManifold E M).mem_typeForms 0 0 _).mpr (SmoothForm.isOfType_zero_zero _ _)⟩

omit [CompactSpace M] [T2Space M] in
private theorem zeroDimFunctionToTypeForm_apply (hn : finrank ℂ E = 0) (f : M → ℂ) (z : M)
    (v : Fin 0 → TangentSpace 𝓘(ℝ, E) z) :
    (zeroDimFunctionToTypeForm (M := M) hn f).1.1 z v = f z := by
  have : DiscreteTopology M := discreteTopology_of_finrank_eq_zero hn
  let fSmooth : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨f, contMDiff_of_discreteTopology⟩
  change (SmoothForm.ofFunction fSmooth).1 z v = f z
  rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]; rfl

omit [CompactSpace M] [T2Space M] in
private theorem zeroDim_mextDerivₗ_eq_zero (hn : finrank ℂ E = 0)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ 0) : mextDerivₗ 𝓘(ℝ, E) 0 φ = 0 := by
  have h2 := finrank_real_of_complex (E := E)
  exact SmoothForm.eq_zero_of_finrank_lt (by omega) _

/-- **Unconditional zero-dimensional Kodaira–Serre theorem** (proved under standard Lean axioms):
when `finrank ℂ E = 0`, `dolbeaultCohomology E M ℂ p q` is finite-dimensional for all `p, q` and
`dolbeaultSerrePairing` is bijective. -/
theorem finite_and_bijective_serrePairing_of_finrank_eq_zero (hn : finrank ℂ E = 0) :
    (∀ p q : ℕ, Module.Finite ℂ (dolbeaultCohomology E M ℂ p q)) ∧
    (∀ (p q : ℕ) (hp : p ≤ 0) (hq : q ≤ 0),
      Function.Bijective (dolbeaultSerrePairing (E := E) (M := M) hn hp hq)) := by
  have hsubE : Subsingleton E := subsingleton_of_finrank_complex_eq_zero hn
  have hdisc : DiscreteTopology M := discreteTopology_of_finrank_eq_zero hn
  have hfinM : Finite M := finite_of_compact_of_discrete
  cases nonempty_fintype M
  let rawEval : Dolbeault.closedForms E M ℂ 0 0 →ₗ[ℂ] (M → ℂ) :=
    { toFun φ x := φ.1.1.1 x 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let toFun00 : dolbeaultCohomology E M ℂ 0 0 →ₗ[ℂ] (M → ℂ) :=
    LinearMap.liftOfSurjective (f := dolbeaultCohomology.mk (E := E) (M := M) (F := ℂ) 0 0)
      (dolbeaultCohomology.mk_surjective 0 0)
      ⟨rawEval, fun φ hφ ↦ by
        rw [LinearMap.mem_ker, dolbeaultCohomology.mk_eq_zero_iff, Dolbeault.exactForms_zero,
          Submodule.mem_bot] at hφ
        rw [LinearMap.mem_ker]; ext x; simp [rawEval, hφ]⟩
  have htoFun00_mk (φ : Dolbeault.closedForms E M ℂ 0 0) (z : M) :
      toFun00 (dolbeaultCohomology.mk 0 0 φ) z = φ.1.1.1 z 0 :=
    congrFun (LinearMap.equivOfSurjective_apply _ _) z
  have hbij00 : Function.Bijective toFun00 := by
    refine ⟨fun x y hxy ↦ ?_, fun f ↦ ?_⟩
    · obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective 0 0 x
      obtain ⟨ψ, rfl⟩ := dolbeaultCohomology.mk_surjective 0 0 y
      refine congrArg (dolbeaultCohomology.mk 0 0) (Subtype.ext (Subtype.ext (Subtype.ext ?_)))
      ext z v; have hv : v = 0 := funext fun i ↦ Fin.elim0 i
      rw [hv, ← htoFun00_mk φ z, ← htoFun00_mk ψ z]
      exact congrFun hxy z
    · let η₀ := zeroDimFunctionToTypeForm (M := M) hn f
      have hbar0 : (ofComplexManifold E M).delBar η₀.1 = 0 := by
        rw [(((ofComplexManifold E M).mem_typeForms 0 0 η₀.1).mp η₀.2).delBar_eq,
          zeroDim_mextDerivₗ_eq_zero hn η₀.1, LinearMap.map_zero]
      refine ⟨dolbeaultCohomology.mk 0 0 ⟨η₀, (Dolbeault.mem_closedForms 0 0 η₀).mpr hbar0⟩, ?_⟩
      ext z; rw [htoFun00_mk, zeroDimFunctionToTypeForm_apply]
  let equiv00 : dolbeaultCohomology E M ℂ 0 0 ≃ₗ[ℂ] (M → ℂ) :=
    LinearEquiv.ofBijective toFun00 hbij00
  have hfin_all : ∀ p q : ℕ, Module.Finite ℂ (dolbeaultCohomology E M ℂ p q) := fun p q ↦ by
    rcases eq_or_ne p 0 with rfl | hp
    · rcases eq_or_ne q 0 with rfl | hq
      · exact Module.Finite.equiv equiv00.symm
      · have : Subsingleton (dolbeaultCohomology E M ℂ 0 q) :=
          subsingleton_dolbeaultCohomology_of_finrank_lt (.inr (by omega))
        infer_instance
    · have : Subsingleton (dolbeaultCohomology E M ℂ p q) :=
        subsingleton_dolbeaultCohomology_of_finrank_lt (.inl (by omega))
      infer_instance
  refine ⟨hfin_all, fun p q hp hq ↦ ?_⟩
  obtain rfl : p = 0 := Nat.eq_zero_of_le_zero hp
  obtain rfl : q = 0 := Nat.eq_zero_of_le_zero hq
  have hinj : Function.Injective (dolbeaultSerrePairing (E := E) (M := M) hn hp hq) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; by_contra hx0
    have hfx : equiv00 x ≠ 0 := fun h0 ↦ hx0 (equiv00.injective (h0.trans equiv00.map_zero.symm))
    obtain ⟨x₀, hx₀⟩ : ∃ z : M, equiv00 x z ≠ 0 := Function.ne_iff.mp hfx
    classical
    let δ : M → ℂ := fun y ↦ if y = x₀ then conj (equiv00 x x₀) else 0
    let y := equiv00.symm δ
    have hpair0 : dolbeaultSerrePairing hn hp hq x y = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp hx) y
    obtain ⟨α, rfl⟩ := dolbeaultCohomology.mk_surjective 0 0 x
    have hx₀' : α.1.1.1 x₀ 0 ≠ 0 := by
      rwa [show equiv00 (dolbeaultCohomology.mk 0 0 α) x₀ =
        toFun00 (dolbeaultCohomology.mk 0 0 α) x₀ from rfl, htoFun00_mk α x₀] at hx₀
    let ηδ := zeroDimFunctionToTypeForm (M := M) hn δ
    have hbarδ : (ofComplexManifold E M).delBar ηδ.1 = 0 := by
      rw [(((ofComplexManifold E M).mem_typeForms 0 0 ηδ.1).mp ηδ.2).delBar_eq,
        zeroDim_mextDerivₗ_eq_zero hn ηδ.1, LinearMap.map_zero]
    have hy_eq : y =
        dolbeaultCohomology.mk 0 0 ⟨ηδ, (Dolbeault.mem_closedForms 0 0 ηδ).mpr hbarδ⟩ := by
      apply equiv00.injective; rw [LinearEquiv.apply_symm_apply]; ext z
      change δ z = toFun00 (dolbeaultCohomology.mk 0 0 ⟨ηδ, _⟩) z
      rw [htoFun00_mk, zeroDimFunctionToTypeForm_apply]
    rw [hy_eq, dolbeaultSerrePairing_mk, typeWedgeIntegral_apply] at hpair0
    have hre0 := congrArg Complex.re hpair0
    simp only [Complex.zero_re, re_integralComplexTopForm] at hre0
    let o0 : Manifold.Orientation 𝓘(ℝ, E) M (Fin 0) := complexTopOrientation E M hn
    let b0 : Module.Basis (Fin 0) ℝ E := Module.Basis.empty E
    let g : M → ℝ := fun z ↦ ((α.1.1.1 z 0) * δ z).re
    have hform_eq : (SmoothForm.mapCoeff Complex.reCLM
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (by omega : 0 + 0 = 2 * 0)
          (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
            α.1.1 ηδ.1))).1 = RoughForm.ofFunction 𝓘(ℝ, E) g := by
      ext z v; have hv : v = 0 := funext fun i ↦ Fin.elim0 i; subst hv
      simp [g, ηδ, zeroDimFunctionToTypeForm_apply, SmoothForm.coe_mapCoeff,
        RoughForm.mapCoeff_apply, RoughForm.ofFunction_apply]
    change integralTopForm o0 _ = 0 at hre0
    rw [hform_eq, integralTopForm_ofFunction_finite_zeroDim o0 b0 g] at hre0
    have hsum_eq : (∑ z : M, (Orientation.signBasis (o0.orientationAt z) b0 : ℝ) * g z) =
        (Orientation.signBasis (o0.orientationAt x₀) b0 : ℝ) *
          Complex.normSq (α.1.1.1 x₀ 0) := by
      rw [Finset.sum_eq_single x₀]
      · congr 1; simp only [g, δ, ↓reduceIte]
        rw [show equiv00 (dolbeaultCohomology.mk 0 0 α) x₀ = α.1.1.1 x₀ 0 from
          htoFun00_mk α x₀, Complex.mul_conj, Complex.ofReal_re]
      · exact fun z _ hz ↦ mul_eq_zero_of_right _ (by simp [g, δ, hz])
      · exact fun habs ↦ False.elim (habs (Finset.mem_univ x₀))
    rw [hsum_eq] at hre0
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _))
      (mt Complex.normSq_eq_zero.mp hx₀') hre0
  have : Module.Finite ℂ (dolbeaultCohomology E M ℂ 0 0) := hfin_all 0 0
  have hrank : finrank ℂ (dolbeaultCohomology E M ℂ 0 0) =
      finrank ℂ (Module.Dual ℂ (dolbeaultCohomology E M ℂ (0 - 0) (0 - 0))) := by
    simp only [Nat.sub_zero, Subspace.dual_finrank_eq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩

/-- **Unconditional zero-dimensional Bott–Chern/Aeppli duality theorem** (proved under standard
Lean axioms): when `finrank ℂ E = 0`, `bottChernCohomology E M ℂ p q` and
`aeppliCohomology E M ℂ p q` are finite-dimensional for all `p, q` and `bottChernAeppliPairing` is
bijective. -/
theorem finite_and_bijective_bottChernAeppliPairing_of_finrank_eq_zero (hn : finrank ℂ E = 0) :
    (∀ p q : ℕ, Module.Finite ℂ (bottChernCohomology E M ℂ p q) ∧
      Module.Finite ℂ (aeppliCohomology E M ℂ p q)) ∧
    (∀ (p q : ℕ) (hp : p ≤ 0) (hq : q ≤ 0),
      Function.Bijective (bottChernAeppliPairing (E := E) (M := M) hn hp hq)) := by
  have : Subsingleton E := subsingleton_of_finrank_complex_eq_zero hn
  have hddbar : IsDdbarManifold E M := isDdbarManifold_of_subsingleton (E := E) (M := M)
  have hserre := finite_and_bijective_serrePairing_of_finrank_eq_zero (E := E) (M := M) hn
  refine ⟨fun p q ↦ ?_, fun p q hp hq ↦ ?_⟩
  · have hD := hserre.1 p q
    exact ⟨Module.Finite.equiv (bottChernCohomology.equivDolbeault (E := E) (M := M) p q).symm,
      Module.Finite.equiv (dolbeaultCohomology.equivAeppli (E := E) (M := M) p q)⟩
  · obtain rfl : p = 0 := Nat.eq_zero_of_le_zero hp
    obtain rfl : q = 0 := Nat.eq_zero_of_le_zero hq
    let eBC := bottChernCohomology.equivDolbeault (E := E) (M := M) 0 0
    let eDA := dolbeaultCohomology.equivAeppli (E := E) (M := M) 0 0
    have hcomp : bottChernAeppliPairing (E := E) (M := M) hn hp hq =
        (LinearEquiv.dualMap eDA.symm).toLinearMap ∘ₗ
          dolbeaultSerrePairing (E := E) (M := M) hn hp hq ∘ₗ eBC.toLinearMap := by
      refine LinearMap.ext fun x ↦ LinearMap.ext fun z ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.dualMap_apply,
        eBC, bottChernCohomology.equivDolbeault_apply]
      rw [← bottChernAeppliPairing_toAeppli_eq_dolbeaultSerrePairing hn hp hq x (eDA.symm z),
        ← dolbeaultCohomology.equivAeppli_apply, eDA.apply_symm_apply]
    rw [hcomp]
    exact (LinearEquiv.dualMap eDA.symm).bijective.comp
      ((hserre.2 0 0 hp hq).comp eBC.bijective)

/-- **Unconditional zero-dimensional compact complex cohomology duality** (proved under standard
Lean axioms): when `finrank ℂ E = 0`, Dolbeault, Bott–Chern, and Aeppli cohomology are
finite-dimensional in all bidegrees and both wedge-integration pairings are bijective in bidegree
`(0, 0)`. -/
theorem compact_complex_cohomology_duality_of_finrank_eq_zero (hn : finrank ℂ E = 0) :
    (∀ p q : ℕ, Module.Finite ℂ (dolbeaultCohomology E M ℂ p q)) ∧
    (∀ p q : ℕ, Module.Finite ℂ (bottChernCohomology E M ℂ p q)) ∧
    (∀ p q : ℕ, Module.Finite ℂ (aeppliCohomology E M ℂ p q)) ∧
    (∀ (p q : ℕ) (hp : p ≤ 0) (hq : q ≤ 0),
      Function.Bijective (dolbeaultSerrePairing (E := E) (M := M) hn hp hq)) ∧
    (∀ (p q : ℕ) (hp : p ≤ 0) (hq : q ≤ 0),
      Function.Bijective (bottChernAeppliPairing (E := E) (M := M) hn hp hq)) := by
  have hS := finite_and_bijective_serrePairing_of_finrank_eq_zero (E := E) (M := M) hn
  have hBC := finite_and_bijective_bottChernAeppliPairing_of_finrank_eq_zero (E := E) (M := M) hn
  exact ⟨hS.1, fun p q ↦ (hBC.1 p q).1, fun p q ↦ (hBC.1 p q).2, hS.2, hBC.2⟩

end ZeroDim

/-! ### 2. Noncompactness sharpness on `ℂ` under standard Lean axioms -/

section ComplexPlaneSharpness

open SmoothAlmostComplexStructure

private def complexMonomialMap (k : ℕ) : C^∞⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯ :=
  ⟨fun z : ℂ ↦ z ^ k, (contDiff_id.pow k).contMDiff⟩

private theorem eval_sum_C_mul_X_pow (s : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) :
    (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i).eval z = ∑ i ∈ s, c i * z ^ i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ih, Finset.sum_insert hat]

private theorem complexMonomialMap_sum_apply (s : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) :
    ((∑ x ∈ s, c x • complexMonomialMap x : C^∞⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯) : ℂ → ℂ) z =
      ∑ x ∈ s, c x * z ^ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    change c a * z ^ a + ((∑ x ∈ t, c x • complexMonomialMap x :
      C^∞⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯) : ℂ → ℂ) z = _
    rw [ih]

private theorem linearIndependent_complexMonomialDolbeault :
    LinearIndependent ℂ fun k : ℕ ↦
      (dolbeaultCohomology.zeroZeroEquiv ℂ ℂ ℂ).symm (complexMonomialMap k) := by
  rw [linearIndependent_iff']; intro s c hsum k hk
  let P : Polynomial ℂ := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i
  have hP_eval : ∀ z : ℂ, P.eval z = (0 : Polynomial ℂ).eval z := fun z ↦ by
    rw [Polynomial.eval_zero]
    have hz := congrArg (fun f : C^∞⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯ ↦ (f : ℂ → ℂ) z)
      (congrArg (dolbeaultCohomology.zeroZeroEquiv ℂ ℂ ℂ) hsum)
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply, map_zero,
      ContMDiffMap.coe_zero, Pi.zero_apply] at hz
    rw [complexMonomialMap_sum_apply] at hz
    dsimp only [P]; rw [eval_sum_C_mul_X_pow]; exact hz
  have hcoeff := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff k) (Polynomial.funext hP_eval)
  simpa [P, Polynomial.coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk] using hcoeff

/-- **Sharpness of `CompactSpace M` for Dolbeault finiteness** (proved under standard Lean axioms):
on the noncompact complex plane `ℂ`, `H^{0, 0}_{∂̄}(ℂ; ℂ)` is infinite-dimensional over `ℂ`. -/
theorem not_finite_dolbeaultCohomology_complex_zero_zero :
    ¬ Module.Finite ℂ (dolbeaultCohomology ℂ ℂ ℂ 0 0) :=
  fun _ ↦ linearIndependent_complexMonomialDolbeault.finite.false

/-- **Sharpness of `CompactSpace M` for Aeppli finiteness** (proved under standard Lean axioms):
on the noncompact complex plane `ℂ`, `H^{0, 0}_A(ℂ; ℂ)` is infinite-dimensional over `ℂ`. -/
theorem not_finite_aeppliCohomology_complex_zero_zero :
    ¬ Module.Finite ℂ (aeppliCohomology ℂ ℂ ℂ 0 0) := by
  intro _
  have hinj : Function.Injective
      (dolbeaultCohomology.toAeppli (E := ℂ) (M := ℂ) (F := ℂ) 0 0) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective 0 0 x
    rw [LinearMap.mem_ker, dolbeaultCohomology.toAeppli_mk, aeppliCohomology.mk_eq_zero_iff,
      Aeppli.exactForms_def, Aeppli.delExactForms_zero, Aeppli.delBarExactForms_zero,
      bot_sup_eq, Submodule.mem_bot] at hx
    exact (dolbeaultCohomology.mk_eq_zero_iff 0 0 φ).mpr
      (by rw [Dolbeault.exactForms_zero, Submodule.mem_bot]; exact hx)
  exact (linearIndependent_complexMonomialDolbeault.map'
    (dolbeaultCohomology.toAeppli (E := ℂ) (M := ℂ) (F := ℂ) 0 0)
    (LinearMap.ker_eq_bot.mpr hinj)).finite.false

private def complexMonomialPrimMap (k : ℕ) : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun z : ℂ ↦ z ^ (k + 1), (((contDiff_id (𝕜 := ℂ)).pow (k + 1)).restrict_scalars ℝ).contMDiff⟩

private def complexMonomialPrimForm (k : ℕ) : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 0 :=
  SmoothForm.ofFunction (complexMonomialPrimMap k)

private theorem delBar_complexMonomialPrimForm (k : ℕ) :
    (ofComplexManifold ℂ ℂ).delBar (complexMonomialPrimForm k) = 0 := by
  rw [delBar_ofComplexManifold_eq_zero_iff, complexMonomialPrimForm,
    SmoothForm.ofFunction_apply_zero]
  exact (complexMonomialMap (k + 1)).contMDiff.mdifferentiable (by simp)

private def complexMonomialOneZeroForm (k : ℕ) : BottChern.closedForms ℂ ℂ ℂ 1 0 := by
  let J := ofComplexManifold ℂ ℂ
  let η : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 1 := ((k + 1 : ℂ)⁻¹) • J.del (complexMonomialPrimForm k)
  have hη_type : η.IsOfType J 1 0 :=
    ((SmoothForm.isOfType_zero_zero (complexMonomialPrimForm k) J).del).smul _
  have hdel0 : J.del η = 0 := by
    dsimp only [η]; rw [LinearMap.map_smul, del_del_ofComplexManifold, smul_zero]
  have hbar0 : J.delBar η = 0 := by
    dsimp only [η]
    rw [LinearMap.map_smul, delBar_del_ofComplexManifold, delBar_complexMonomialPrimForm,
      LinearMap.map_zero, neg_zero, smul_zero]
  exact ⟨⟨η, (J.mem_typeForms 1 0 η).mpr hη_type⟩,
    (BottChern.mem_closedForms 1 0 _).mpr ⟨hdel0, hbar0⟩⟩

private theorem complexMonomialOneZeroForm_eval (k : ℕ) (z : ℂ) :
    (complexMonomialOneZeroForm k).1.1.1 z ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1] =
      z ^ k := by
  let J := ofComplexManifold ℂ ℂ
  have hdel_eq_d : J.del (complexMonomialPrimForm k) =
      mextDerivₗ 𝓘(ℝ, ℂ) 0 (complexMonomialPrimForm k) := by
    rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, delBar_complexMonomialPrimForm, add_zero]
  change (((k + 1 : ℂ)⁻¹) • J.del (complexMonomialPrimForm k)).1 z
      ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1] = z ^ k
  rw [hdel_eq_d, SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    mextDerivₗ_apply, complexMonomialPrimForm, SmoothForm.coe_ofFunction,
    mextDeriv_ofFunction_apply]
  let val : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (complexMonomialPrimMap k) z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1)
  have hval : val = (k + 1 : ℂ) * z ^ k := by
    dsimp only [val]; rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun w : ℂ ↦ w ^ (k + 1)) z (1 : ℂ) = (k + 1 : ℂ) * z ^ k
    have hd := ((hasDerivAt_pow (k + 1) z).hasFDerivAt).restrictScalars ℝ
    rw [hd.fderiv]; simp
  change ((k + 1 : ℂ)⁻¹) * val = z ^ k
  rw [hval, inv_mul_cancel_left₀ (by exact_mod_cast Nat.succ_ne_zero k)]

private theorem complexMonomialOneZeroForm_sum_apply (s : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) :
    (∑ i ∈ s, c i • complexMonomialOneZeroForm i).1.1.1 z
      ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1] = ∑ i ∈ s, c i * z ^ i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    change c a * (complexMonomialOneZeroForm a).1.1.1 z
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1] +
      (∑ i ∈ t, c i • complexMonomialOneZeroForm i).1.1.1 z
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1] = _
    rw [complexMonomialOneZeroForm_eval a z, ih]

/-- **Sharpness of `CompactSpace M` for Bott–Chern finiteness** (proved under standard Lean
axioms): on the noncompact complex plane `ℂ`, `H^{1, 0}_BC(ℂ; ℂ)` is infinite-dimensional over
`ℂ`. -/
theorem not_finite_bottChernCohomology_complex_one_zero :
    ¬ Module.Finite ℂ (bottChernCohomology ℂ ℂ ℂ 1 0) := by
  intro _
  have hli : LinearIndependent ℂ fun k : ℕ ↦
      bottChernCohomology.mk 1 0 (complexMonomialOneZeroForm k) := by
    rw [linearIndependent_iff']; intro s c hsum k hk
    let e10 := (bottChernCohomology.mkZeroEquiv (E := ℂ) (M := ℂ) (F := ℂ) 1).toLinearMap
    have hmap : e10 (∑ i ∈ s, c i • complexMonomialOneZeroForm i) = e10 0 := by
      rw [map_sum, map_zero]
      have hterm (i : ℕ) : e10 (c i • complexMonomialOneZeroForm i) =
          c i • bottChernCohomology.mk 1 0 (complexMonomialOneZeroForm i) := by
        rw [LinearMap.map_smul, LinearEquiv.coe_coe, bottChernCohomology.mkZeroEquiv_apply]
      simp_rw [hterm]; exact hsum
    have hzero : ∑ i ∈ s, c i • complexMonomialOneZeroForm i = 0 :=
      (bottChernCohomology.mkZeroEquiv (E := ℂ) (M := ℂ) (F := ℂ) 1).injective hmap
    let P : Polynomial ℂ := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i
    have hP_eval : ∀ z : ℂ, P.eval z = (0 : Polynomial ℂ).eval z := fun z ↦ by
      rw [Polynomial.eval_zero]
      have hz := congrArg (fun η : BottChern.closedForms ℂ ℂ ℂ 1 0 ↦
        η.1.1.1 z ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1]) hzero
      have h0 : ((0 : BottChern.closedForms ℂ ℂ ℂ 1 0).1.1.1 z)
          ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1] = 0 := rfl
      rw [h0, complexMonomialOneZeroForm_sum_apply] at hz
      dsimp only [P]; rw [eval_sum_C_mul_X_pow]; exact hz
    have hcoeff := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff k) (Polynomial.funext hP_eval)
    simpa [P, Polynomial.coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk]
      using hcoeff
  exact hli.finite.false

end ComplexPlaneSharpness

end HermitianManifold

end
