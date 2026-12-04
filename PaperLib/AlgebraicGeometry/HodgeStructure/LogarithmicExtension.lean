/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.GriffithsLineBundle
public import PaperLib.AlgebraicGeometry.Modules.Connection.Chart
public import PaperLib.AlgebraicGeometry.Modules.Nakayama.LocallyFree
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fundamental Domains, Algebraic Sheaf Connections, and Logarithmic Extensions

Formalizes canonical algebraic-geometric infrastructure for flat vector bundles and Deligne
logarithmic extensions on punctured smooth projective complex curves under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Section 1**: Fundamental domains `D ⊆ ℂ` for `ℂ ↠ ℂ / ℤ`, upper and lower domains
  `D_+ = {0 ≤ Re z < 1}` and `D_- = {-1 < Re z ≤ 0}`, and logarithmic sections `log_{2πi D}`,
  `log_+`, and `log_-` on `ℂˣ`.
* **Section 2**: `ℂ`-points `ComplexPoint X`, complex fibers `ComplexFiber M s`, algebraic sheaf
  connections `SheafConnection`, filtration section submodules and fiber subspaces, Griffiths
  transversality `IsGriffithsTransverseFiltration`, and flatness `IsFlatFiltration`.
* **Section 3**: Punctured complex curves `PuncturedComplexCurve`, logarithmic derivations
  `IsLogDerivation`, logarithmic sheaf connections `LogarithmicSheafConnection`, flat bundles
  `FlatBundleOnPuncturedCurve`, and logarithmic extensions `LogarithmicExtension` with residues
  coupled to `logConn` and `T_x = exp(-2πi Res_x)`.

## References

* P. Deligne, *Équations différentielles à points singuliers réguliers*, Lecture Notes in
  Mathematics **163**, Springer-Verlag, Berlin, 1970, `doi:10.1007/bfb0061194`.
* C. A. M. Peters and J. H. M. Steenbrink, *Mixed Hodge Structures*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete **52**, Springer-Verlag, Berlin, 2008, `doi:10.1007/978-3-540-77017-6`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace PaperLib.AlgebraicGeometry.HodgeStructure

/-! ### Section 1: Fundamental Domains for `ℂ / ℤ` and Logarithmic Sections -/

section FundamentalDomains

/-- A subset `D ⊆ ℂ` is a fundamental domain for `ℂ ↠ ℂ / ℤ` when every complex number admits a
unique integer translate in `D`. -/
@[expose] def IsModIntFundDomain (D : Set ℂ) : Prop :=
  ∀ w : ℂ, ∃! k : ℤ, w + (k : ℂ) ∈ D

/-- Upper fundamental domain `D_+ := { z ∈ ℂ | 0 ≤ Re z < 1 }` for `ℂ / ℤ`. -/
@[expose] def upperFundDomain : Set ℂ := { z : ℂ | 0 ≤ z.re ∧ z.re < 1 }

theorem mem_upperFundDomain_iff (z : ℂ) : z ∈ upperFundDomain ↔ 0 ≤ z.re ∧ z.re < 1 := Iff.rfl

/-- Lower fundamental domain `D_- := { z ∈ ℂ | -1 < Re z ≤ 0 }` for `ℂ / ℤ`. -/
@[expose] def lowerFundDomain : Set ℂ := { z : ℂ | -1 < z.re ∧ z.re ≤ 0 }

theorem mem_lowerFundDomain_iff (z : ℂ) : z ∈ lowerFundDomain ↔ -1 < z.re ∧ z.re ≤ 0 := Iff.rfl

theorem zero_mem_upperFundDomain : (0 : ℂ) ∈ upperFundDomain := by
  rw [mem_upperFundDomain_iff]; norm_num

theorem zero_mem_lowerFundDomain : (0 : ℂ) ∈ lowerFundDomain := by
  rw [mem_lowerFundDomain_iff]; norm_num

/-- `D_+` is a fundamental domain for `ℂ / ℤ`. -/
theorem upperFundDomain_isModIntFundDomain : IsModIntFundDomain upperFundDomain := by
  intro w; refine ⟨-⌊w.re⌋, ⟨?_, ?_⟩, fun k hk ↦ ?_⟩
  · simp only [Complex.add_re, Complex.neg_re, Complex.intCast_re, Int.cast_neg]
    linarith [Int.floor_le w.re]
  · simp only [Complex.add_re, Complex.neg_re, Complex.intCast_re, Int.cast_neg]
    linarith [Int.lt_floor_add_one w.re]
  · simp only [mem_upperFundDomain_iff, Complex.add_re, Complex.intCast_re] at hk
    have h1 : ((k - (-⌊w.re⌋) : ℤ) : ℝ) < 1 := by push_cast; linarith [Int.floor_le w.re]
    have h2 : (-1 : ℝ) < ((k - (-⌊w.re⌋) : ℤ) : ℝ) := by
      push_cast; linarith [Int.lt_floor_add_one w.re]
    have : k - (-⌊w.re⌋) < 1 := by exact_mod_cast h1
    have : -1 < k - (-⌊w.re⌋) := by exact_mod_cast h2
    omega

/-- `D_-` is a fundamental domain for `ℂ / ℤ`. -/
theorem lowerFundDomain_isModIntFundDomain : IsModIntFundDomain lowerFundDomain := by
  intro w; refine ⟨-⌈w.re⌉, ⟨?_, ?_⟩, fun k hk ↦ ?_⟩
  · simp only [Complex.add_re, Complex.neg_re, Complex.intCast_re, Int.cast_neg]
    linarith [Int.ceil_lt_add_one w.re]
  · simp only [Complex.add_re, Complex.neg_re, Complex.intCast_re, Int.cast_neg]
    linarith [Int.le_ceil w.re]
  · simp only [mem_lowerFundDomain_iff, Complex.add_re, Complex.intCast_re] at hk
    have h1 : ((k - (-⌈w.re⌉) : ℤ) : ℝ) < 1 := by
      push_cast; linarith [Int.ceil_lt_add_one w.re]
    have h2 : (-1 : ℝ) < ((k - (-⌈w.re⌉) : ℤ) : ℝ) := by push_cast; linarith [Int.le_ceil w.re]
    have : k - (-⌈w.re⌉) < 1 := by exact_mod_cast h1
    have : -1 < k - (-⌈w.re⌉) := by exact_mod_cast h2
    omega

theorem mem_upperFundDomain_iff_neg_mem_lowerFundDomain (z : ℂ) :
    z ∈ upperFundDomain ↔ -z ∈ lowerFundDomain := by
  simp only [mem_upperFundDomain_iff, mem_lowerFundDomain_iff, Complex.neg_re]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem upperFundDomain_inter_lowerFundDomain :
    upperFundDomain ∩ lowerFundDomain = { z : ℂ | z.re = 0 } := by
  ext z; simp only [Set.mem_inter_iff, mem_upperFundDomain_iff, mem_lowerFundDomain_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ by linarith, fun hz ↦ by simp [hz]⟩

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

theorem injOn_exp_fundDomain {D : Set ℂ} (hD : IsModIntFundDomain D) :
    Set.InjOn Complex.exp ((fun z : ℂ ↦ 2 * Real.pi * Complex.I * z) '' D) := by
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hdiff : 2 * (Real.pi : ℂ) * Complex.I * (z₁ - (z₂ + n)) = 0 := by linear_combination hn
  have hz : z₁ = z₂ + n := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left two_pi_I_ne_zero)
  obtain ⟨k, _, hkuniq⟩ := hD z₂
  have hn0 : n = 0 := by
    rw [hkuniq n (by simpa [← hz] using hz₁), ← hkuniq 0 (by simpa using hz₂)]
  simp [hz, hn0]

theorem surjOn_exp_fundDomain {D : Set ℂ} (hD : IsModIntFundDomain D) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ∃ u ∈ (fun z : ℂ ↦ 2 * Real.pi * Complex.I * z) '' D, Complex.exp u = ζ := by
  let w : ℂ := Complex.log ζ / (2 * Real.pi * Complex.I)
  obtain ⟨k, hk, _⟩ := hD w
  refine ⟨2 * Real.pi * Complex.I * (w + k), ⟨w + k, hk, rfl⟩, ?_⟩
  have hu : 2 * (Real.pi : ℂ) * Complex.I * (w + k) =
      Complex.log ζ + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp [w]; have hpi := two_pi_I_ne_zero; field_simp [hpi]
  rw [hu]; exact ((Complex.exp_eq_exp_iff_exists_int).mpr ⟨k, rfl⟩).trans (Complex.exp_log hζ)

/-- Logarithmic section `log_{2 i π D} : ℂˣ → 2 i π D` induced by a fundamental domain `D` mod
`ℤ`, totalized to `0` at `ζ = 0`. -/
def logAlongFundDomain (D : Set ℂ) (hD : IsModIntFundDomain D) (ζ : ℂ) : ℂ :=
  if hζ : ζ = 0 then 0 else Classical.choose (surjOn_exp_fundDomain hD hζ)

@[simp] theorem logAlongFundDomain_zero {D : Set ℂ} (hD : IsModIntFundDomain D) :
    logAlongFundDomain D hD 0 = 0 := by unfold logAlongFundDomain; simp

theorem logAlongFundDomain_mem {D : Set ℂ} (hD : IsModIntFundDomain D) {ζ : ℂ} (hζ : ζ ≠ 0) :
    logAlongFundDomain D hD ζ ∈ (fun z : ℂ ↦ 2 * Real.pi * Complex.I * z) '' D := by
  unfold logAlongFundDomain; split_ifs with h0
  · exact absurd h0 hζ
  · exact (Classical.choose_spec (surjOn_exp_fundDomain hD hζ)).1

theorem exp_logAlongFundDomain {D : Set ℂ} (hD : IsModIntFundDomain D) {ζ : ℂ} (hζ : ζ ≠ 0) :
    Complex.exp (logAlongFundDomain D hD ζ) = ζ := by
  unfold logAlongFundDomain; split_ifs with h0
  · exact absurd h0 hζ
  · exact (Classical.choose_spec (surjOn_exp_fundDomain hD hζ)).2

theorem logAlongFundDomain_exp {D : Set ℂ} (hD : IsModIntFundDomain D) {z : ℂ} (hz : z ∈ D) :
    logAlongFundDomain D hD (Complex.exp (2 * Real.pi * Complex.I * z)) =
      2 * Real.pi * Complex.I * z :=
  injOn_exp_fundDomain hD (logAlongFundDomain_mem hD (Complex.exp_ne_zero _)) ⟨z, hz, rfl⟩
    (exp_logAlongFundDomain hD (Complex.exp_ne_zero _))

theorem logAlongFundDomain_one_of_zero_mem {D : Set ℂ} (hD : IsModIntFundDomain D)
    (h0 : (0 : ℂ) ∈ D) : logAlongFundDomain D hD 1 = 0 := by
  simpa using logAlongFundDomain_exp hD h0

/-- Upper logarithmic branch `log_+ := log_{2πi D_+}` on `ℂˣ` (totalized to `0` at `0`). -/
def logPlus (ζ : ℂ) : ℂ :=
  logAlongFundDomain upperFundDomain upperFundDomain_isModIntFundDomain ζ

/-- Lower logarithmic branch `log_- := log_{2πi D_-}` on `ℂˣ` (totalized to `0` at `0`). -/
def logMinus (ζ : ℂ) : ℂ :=
  logAlongFundDomain lowerFundDomain lowerFundDomain_isModIntFundDomain ζ

theorem logPlus_mem {ζ : ℂ} (hζ : ζ ≠ 0) :
    logPlus ζ ∈ (fun z : ℂ ↦ 2 * Real.pi * Complex.I * z) '' upperFundDomain :=
  logAlongFundDomain_mem upperFundDomain_isModIntFundDomain hζ

theorem logMinus_mem {ζ : ℂ} (hζ : ζ ≠ 0) :
    logMinus ζ ∈ (fun z : ℂ ↦ 2 * Real.pi * Complex.I * z) '' lowerFundDomain :=
  logAlongFundDomain_mem lowerFundDomain_isModIntFundDomain hζ

theorem exp_logPlus {ζ : ℂ} (hζ : ζ ≠ 0) : Complex.exp (logPlus ζ) = ζ :=
  exp_logAlongFundDomain upperFundDomain_isModIntFundDomain hζ

theorem exp_logMinus {ζ : ℂ} (hζ : ζ ≠ 0) : Complex.exp (logMinus ζ) = ζ :=
  exp_logAlongFundDomain lowerFundDomain_isModIntFundDomain hζ

@[simp] theorem logPlus_one : logPlus 1 = 0 :=
  logAlongFundDomain_one_of_zero_mem upperFundDomain_isModIntFundDomain zero_mem_upperFundDomain

@[simp] theorem logMinus_one : logMinus 1 = 0 :=
  logAlongFundDomain_one_of_zero_mem lowerFundDomain_isModIntFundDomain zero_mem_lowerFundDomain

end FundamentalDomains

/-! ### Section 2: `ℂ`-Points, Pointwise Complex Fibers, and Algebraic Sheaf Connections -/

section ComplexFibersAndConnections

/-- Every open subset `U ⊆ X` lies in `f ⁻¹ᵁ ⊤` for any `f : X ⟶ S`. -/
lemma le_preimage_top {X S : Scheme.{0}} (f : X ⟶ S) (U : X.Opens) : U ≤ f ⁻¹ᵁ ⊤ :=
  fun _ _ ↦ trivial

/-- Restriction naturality for a morphism of `𝒪_X`-modules. -/
theorem sheafHom_naturality {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N)
    {V U : X.Opens} (hVU : V ≤ U) (s : ↑Γ(M, U)) :
    φ.app V (M.presheaf.map (homOfLE hVU).op s) = N.presheaf.map (homOfLE hVU).op (φ.app U s) := by
  simp only [Scheme.Modules.Hom.app_apply]
  exact PresheafOfModules.naturality_apply φ.val (homOfLE hVU).op s

/-- A `ℂ`-rational point of a scheme `X` over `Spec ℂ`. -/
structure ComplexPoint (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] where
  /-- Structure morphism from `Spec ℂ` to `X`. -/
  hom : Spec (.of ℂ) ⟶ X
  isOver : hom.IsOver (Spec (.of ℂ))

attribute [scoped instance] ComplexPoint.isOver

/-- The unique point of `Spec ℂ`. -/
@[expose] def specComplexPt : Spec (.of ℂ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)

private lemma eq_specComplexPt (p : Spec (.of ℂ)) : p = specComplexPt :=
  have : p.asIdeal.IsPrime := p.isPrime
  PrimeSpectrum.ext (Ideal.eq_bot_of_prime p.asIdeal)

/-- Underlying topological point of a `ℂ`-rational point `s : ComplexPoint X`. -/
@[expose] def ComplexPoint.point {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (s : ComplexPoint X) : X :=
  s.hom.base specComplexPt

theorem ComplexPoint.preimage_eq_top {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (s : ComplexPoint X) {U : X.Opens} (hx : s.point ∈ U) : s.hom ⁻¹ᵁ U = ⊤ := by
  ext p; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  change s.hom.base p ∈ U; rw [eq_specComplexPt p]; exact hx

/-- Pointwise complex vector space fiber `M(s) := Γ(s^* M, ⊤)` at a `ℂ`-point `s`. -/
@[ext]
structure ComplexFiber {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (M : X.Modules) (s : ComplexPoint X) where
  /-- Global section of the pullback `s^* M` on `Spec ℂ`. -/
  val : ↑(AlgebraicGeometry.moduleSpecΓFunctor.obj ((Scheme.Modules.pullback s.hom).obj M))

/-- Canonical equivalence between `ComplexFiber M s` and `Γ(s^* M, ⊤)`. -/
@[expose] def complexFiberEquiv {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (M : X.Modules) (s : ComplexPoint X) :
    ComplexFiber M s ≃
      ↑(AlgebraicGeometry.moduleSpecΓFunctor.obj ((Scheme.Modules.pullback s.hom).obj M)) where
  toFun := ComplexFiber.val
  invFun := ComplexFiber.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroupComplexFiber {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (M : X.Modules) (s : ComplexPoint X) : AddCommGroup (ComplexFiber M s) :=
  (complexFiberEquiv M s).addCommGroup

/-- Canonical additive equivalence `ComplexFiber M s ≃+ Γ(s^* M, ⊤)`. -/
@[expose] def complexFiberAddEquiv {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (M : X.Modules) (s : ComplexPoint X) :
    ComplexFiber M s ≃+
      ↑(AlgebraicGeometry.moduleSpecΓFunctor.obj ((Scheme.Modules.pullback s.hom).obj M)) where
  toEquiv := complexFiberEquiv M s
  map_add' _ _ := rfl

instance instModuleComplexFiber {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (M : X.Modules) (s : ComplexPoint X) : Module ℂ (ComplexFiber M s) :=
  AddEquiv.module ℂ (complexFiberAddEquiv M s)

/-- Canonical `ℂ`-linear equivalence `ComplexFiber M s ≃ₗ[ℂ] Γ(s^* M, ⊤)`. -/
@[expose] def complexFiberLinearEquiv {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (M : X.Modules) (s : ComplexPoint X) :
    ComplexFiber M s ≃ₗ[ℂ]
      ↑(AlgebraicGeometry.moduleSpecΓFunctor.obj ((Scheme.Modules.pullback s.hom).obj M)) :=
  AddEquiv.linearEquiv ℂ (complexFiberAddEquiv M s)

/-- Induced `ℂ`-linear map `M(s) →ₗ[ℂ] N(s)` on complex fibers at `s`. -/
@[expose] def complexFiberMap {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {M N : X.Modules}
    (φ : M ⟶ N) (s : ComplexPoint X) : ComplexFiber M s →ₗ[ℂ] ComplexFiber N s :=
  (complexFiberLinearEquiv N s).symm.toLinearMap.comp
    ((AlgebraicGeometry.moduleSpecΓFunctor.map ((Scheme.Modules.pullback s.hom).map φ)).hom.comp
      (complexFiberLinearEquiv M s).toLinearMap)

@[simp] theorem complexFiberMap_id {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (M : X.Modules) (s : ComplexPoint X) :
    complexFiberMap (𝟙 M) s = LinearMap.id := by
  ext a; simp [complexFiberMap]

@[simp] theorem complexFiberMap_comp {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {L M N : X.Modules} (φ : L ⟶ M) (ψ : M ⟶ N) (s : ComplexPoint X) :
    complexFiberMap (φ ≫ ψ) s = (complexFiberMap ψ s).comp (complexFiberMap φ s) := by
  ext a; simp [complexFiberMap, Functor.map_comp]

@[simp] theorem complexFiberMap_zero {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {M N : X.Modules} (s : ComplexPoint X) :
    complexFiberMap (0 : M ⟶ N) s = 0 := by
  ext a
  change ((complexFiberLinearEquiv N s).symm
      ((AlgebraicGeometry.moduleSpecΓFunctor.map ((Scheme.Modules.pullback s.hom).map 0)).hom
        (complexFiberLinearEquiv M s a))).val = 0
  have hz1 : (Scheme.Modules.pullback s.hom).map (0 : M ⟶ N) = 0 :=
    (Scheme.Modules.pullback s.hom).map_zero M N
  have hz2 : AlgebraicGeometry.moduleSpecΓFunctor.map
      (0 : (Scheme.Modules.pullback s.hom).obj M ⟶ (Scheme.Modules.pullback s.hom).obj N) = 0 := by
    ext; rfl
  rw [hz1, hz2]; simp; rfl

/-- Induced `ℂ`-linear isomorphism `M(s) ≃ₗ[ℂ] N(s)` on complex fibers at `s`. -/
@[expose] def complexFiberEquivOfIso {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {M N : X.Modules} (e : M ≅ N) (s : ComplexPoint X) :
    ComplexFiber M s ≃ₗ[ℂ] ComplexFiber N s :=
  LinearEquiv.ofLinearMap (complexFiberMap e.hom s) (complexFiberMap e.inv s)
    (by rw [← complexFiberMap_comp, e.inv_hom_id, complexFiberMap_id])
    (by rw [← complexFiberMap_comp, e.hom_inv_id, complexFiberMap_id])

@[simp] theorem complexFiberEquivOfIso_toLinearMap {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {M N : X.Modules} (e : M ≅ N) (s : ComplexPoint X) :
    (complexFiberEquivOfIso e s).toLinearMap = complexFiberMap e.hom s := rfl

/-- Evaluation map `Γ(M, U) → M(s)` from local sections on `U ∋ s.point` to the fiber `M(s)`. -/
@[expose] def complexFiberEval {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {M : X.Modules}
    (s : ComplexPoint X) (U : X.Opens) (hx : s.point ∈ U) (m : ↑Γ(M, U)) : ComplexFiber M s :=
  let sec : ↑(((Scheme.Modules.pullback s.hom).obj M).val.obj (Opposite.op (s.hom ⁻¹ᵁ U))) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction s.hom).unit.app M).app U m
  ⟨(((Scheme.Modules.pullback s.hom).obj M).val.map (eqToHom (s.preimage_eq_top hx).symm).op) sec⟩

/-- Apply a `Scheme.Modules.ChartConnection` to a chart derivation and local section. -/
@[expose] def chartConnApply {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {U : X.Opens}
    {M : X.Modules}
    (c : Scheme.Modules.ChartConnection f ⊤ U (le_preimage_top f U) M)
    (D : Scheme.Modules.ChartDerivation f ⊤ U (le_preimage_top f U))
    (s : ↑Γ(M, U)) : ↑Γ(M, U) :=
  let c' : @AlgebraicGeometry.ModuleConnection ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) ↑Γ(M, U) _ _
      (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)) _
      (Scheme.Modules.chartBaseModule f ⊤ U (le_preimage_top f U) M) _ := c
  let d' : @_root_.Derivation ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) ↑Γ(X, U) _ _ _
      (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)) _
      (@Algebra.toModule ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) _ _
        (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U))) := D
  c' d' s

/-- Restriction compatibility between chart derivations `D_U` on `U` and `D_V` on `V ≤ U`. -/
@[expose] def IsRestrictionCompatibleDeriv {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))
    {V U : X.Opens} (hVU : V ≤ U)
    (D_U : Scheme.Modules.ChartDerivation f ⊤ U (le_preimage_top f U))
    (D_V : Scheme.Modules.ChartDerivation f ⊤ V (le_preimage_top f V)) : Prop :=
  ∀ a : ↑Γ(X, U),
    Scheme.Modules.chartDerivationApply D_V (X.presheaf.map (homOfLE hVU).op a) =
      X.presheaf.map (homOfLE hVU).op (Scheme.Modules.chartDerivationApply D_U a)

/-- An algebraic sheaf connection `∇` on an `𝒪_X`-module `M` relative to `f : X ⟶ Spec ℂ`. -/
structure SheafConnection {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (M : X.Modules) where
  /-- Chart connection assigned to each Zariski open `U ⊆ X`. -/
  onOpen : ∀ U : X.Opens, Scheme.Modules.ChartConnection f ⊤ U (le_preimage_top f U) M
  res_compat :
    ∀ {V U : X.Opens} (hVU : V ≤ U)
      (D_U : Scheme.Modules.ChartDerivation f ⊤ U (le_preimage_top f U))
      (D_V : Scheme.Modules.ChartDerivation f ⊤ V (le_preimage_top f V)),
      IsRestrictionCompatibleDeriv f hVU D_U D_V →
      ∀ s : ↑Γ(M, U),
        chartConnApply (onOpen V) D_V (M.presheaf.map (homOfLE hVU).op s) =
          M.presheaf.map (homOfLE hVU).op (chartConnApply (onOpen U) D_U s)

/-- Flatness (integrability on every open chart) of an algebraic sheaf connection. -/
@[expose] def SheafConnection.IsFlat {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {M : X.Modules}
    (conn : SheafConnection f M) : Prop :=
  ∀ U : X.Opens, (conn.onOpen U).IsIntegrable

/-- Horizontality of an `𝒪_X`-module morphism `φ : M ⟶ N` with respect to connections. -/
@[expose] def SheafConnection.IsHorizontal {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)}
    {M N : X.Modules} (connM : SheafConnection f M) (connN : SheafConnection f N)
    (φ : M ⟶ N) : Prop :=
  ∀ (U : X.Opens) (D : Scheme.Modules.ChartDerivation f ⊤ U (le_preimage_top f U))
    (s : ↑Γ(M, U)),
    φ.app U (chartConnApply (connM.onOpen U) D s) =
      chartConnApply (connN.onOpen U) D (φ.app U s)

private def sectionsLinearEquivOfIso {X : Scheme.{0}} {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) : ↑Γ(M, U) ≃ₗ[↑Γ(X, U)] ↑Γ(N, U) where
  toFun s := e.hom.app U s
  invFun t := e.inv.app U t
  map_add' s₁ s₂ := map_add _ s₁ s₂
  map_smul' a s := Scheme.Modules.Hom.app_smul e.hom a s
  left_inv s := by change (e.hom ≫ e.inv).app U s = s; rw [e.hom_inv_id]; rfl
  right_inv t := by change (e.inv ≫ e.hom).app U t = t; rw [e.inv_hom_id]; rfl

/-- Transport a `SheafConnection` along an isomorphism `e : M ≅ N` of `𝒪_X`-modules. -/
def SheafConnection.ofIso {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {M N : X.Modules}
    (conn : SheafConnection f M) (e : M ≅ N) : SheafConnection f N where
  onOpen U :=
    let fn {R A E E' : Type} [CommRing R] [CommRing A] [Algebra R A]
        [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
        [AddCommGroup E'] [Module R E'] [Module A E'] [IsScalarTower R A E']
        (c : AlgebraicGeometry.ModuleConnection R A E) (iso : E ≃ₗ[A] E') :
        AlgebraicGeometry.ModuleConnection R A E' := c.ofLinearEquiv iso
    @fn ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) ↑Γ(M, U) ↑Γ(N, U) _ _
      (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)) _
      (Scheme.Modules.chartBaseModule f ⊤ U (le_preimage_top f U) M) _
      (Scheme.Modules.chartScalarTower f ⊤ U (le_preimage_top f U) M) _
      (Scheme.Modules.chartBaseModule f ⊤ U (le_preimage_top f U) N) _
      (Scheme.Modules.chartScalarTower f ⊤ U (le_preimage_top f U) N)
      (conn.onOpen U) (sectionsLinearEquivOfIso e U)
  res_compat {V U} hVU D_U D_V hcompat s := by
    have hinv := sheafHom_naturality e.inv hVU s
    have hhom := sheafHom_naturality e.hom hVU (chartConnApply (conn.onOpen U) D_U (e.inv.app U s))
    change e.hom.app V (chartConnApply (conn.onOpen V) D_V
        (e.inv.app V (N.presheaf.map (homOfLE hVU).op s))) =
      N.presheaf.map (homOfLE hVU).op
        (e.hom.app U (chartConnApply (conn.onOpen U) D_U (e.inv.app U s)))
    rw [hinv, conn.res_compat hVU D_U D_V hcompat (e.inv.app U s), hhom]

theorem SheafConnection.isFlat_ofIso {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {M N : X.Modules}
    {conn : SheafConnection f M} (hflat : conn.IsFlat) (e : M ≅ N) :
    (conn.ofIso e).IsFlat := fun U ↦ by
  let fn {R A E E' : Type} [CommRing R] [CommRing A] [Algebra R A]
      [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
      [AddCommGroup E'] [Module R E'] [Module A E'] [IsScalarTower R A E']
      (c : AlgebraicGeometry.ModuleConnection R A E) (hc : c.IsIntegrable) (iso : E ≃ₗ[A] E') :
      (c.ofLinearEquiv iso).IsIntegrable := fun D₁ D₂ ↦ by
    ext x
    have h12 := congrArg (fun g : Module.End R E ↦ iso (g (iso.symm x))) (hc D₁ D₂)
    simpa [AlgebraicGeometry.ModuleConnection.ofLinearEquiv_apply, Ring.lie_def,
      LinearMap.sub_apply, mul_apply_eq_comp] using h12
  exact @fn ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) ↑Γ(M, U) ↑Γ(N, U) _ _
    (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)) _
    (Scheme.Modules.chartBaseModule f ⊤ U (le_preimage_top f U) M) _
    (Scheme.Modules.chartScalarTower f ⊤ U (le_preimage_top f U) M) _
    (Scheme.Modules.chartBaseModule f ⊤ U (le_preimage_top f U) N) _
    (Scheme.Modules.chartScalarTower f ⊤ U (le_preimage_top f U) N)
    (conn.onOpen U) (hflat U) (sectionsLinearEquivOfIso e U)

/-- Action of the trivial exact-`1`-form connection `d` on `𝟙_ X.Modules`. -/
theorem chartConnApply_trivialUnit {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (U : X.Opens)
    (D : Scheme.Modules.ChartDerivation f ⊤ U (le_preimage_top f U)) (s : ↑Γ(𝟙_ X.Modules, U)) :
    chartConnApply (Scheme.Modules.chartUnitExactOneFormConnection f ⊤ U (le_preimage_top f U) 0)
        D s =
      (Scheme.Modules.unitSectionsLinearEquiv X U)
        (Scheme.Modules.chartDerivationApply D
          ((Scheme.Modules.unitSectionsLinearEquiv X U).symm s)) := by
  let fn {R A E : Type} [CommRing R] [CommRing A] [Algebra R A]
      [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
      (d : _root_.Derivation R A A) (e : A ≃ₗ[A] E) (x : E) :
      ((AlgebraicGeometry.ModuleConnection.exactOneFormConnection R (0 : A)).ofLinearEquiv e) d x =
        e (d (e.symm x)) := by
    simp [AlgebraicGeometry.ModuleConnection.ofLinearEquiv_apply,
      AlgebraicGeometry.ModuleConnection.exactOneFormConnection_apply]
  exact @fn ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) ↑Γ(𝟙_ X.Modules, U) _ _
    (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)) _
    (Scheme.Modules.chartBaseModule f ⊤ U (le_preimage_top f U) _) _
    (Scheme.Modules.chartScalarTower f ⊤ U (le_preimage_top f U) _)
    D (Scheme.Modules.unitSectionsLinearEquiv X U) s

/-- The canonical trivial flat connection `d` on the structure sheaf `𝟙_ X.Modules`. -/
def SheafConnection.trivialUnit {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) :
    SheafConnection f (𝟙_ X.Modules) where
  onOpen U := Scheme.Modules.chartUnitExactOneFormConnection f ⊤ U (le_preimage_top f U) 0
  res_compat {V U} hVU D_U D_V hcompat s := by
    rw [chartConnApply_trivialUnit, chartConnApply_trivialUnit]
    have h := hcompat ((Scheme.Modules.unitSectionsLinearEquiv X U).symm s)
    change (Scheme.Modules.unitSectionsLinearEquiv X V)
        (Scheme.Modules.chartDerivationApply D_V
          (X.presheaf.map (homOfLE hVU).op
            ((Scheme.Modules.unitSectionsLinearEquiv X U).symm s))) =
      X.presheaf.map (homOfLE hVU).op
        ((Scheme.Modules.unitSectionsLinearEquiv X U)
          (Scheme.Modules.chartDerivationApply D_U
            ((Scheme.Modules.unitSectionsLinearEquiv X U).symm s)))
    rw [h]; rfl

@[simp] theorem chartConnApply_ofIso {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)}
    {M N : X.Modules} (conn : SheafConnection f M) (e : M ≅ N) (U : X.Opens)
    (D : Scheme.Modules.ChartDerivation f ⊤ U (le_preimage_top f U)) (s : ↑Γ(N, U)) :
    chartConnApply ((conn.ofIso e).onOpen U) D s =
      e.hom.app U (chartConnApply (conn.onOpen U) D (e.inv.app U s)) := by
  let fn {R A E E' : Type} [CommRing R] [CommRing A] [Algebra R A]
      [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
      [AddCommGroup E'] [Module R E'] [Module A E'] [IsScalarTower R A E']
      (c : AlgebraicGeometry.ModuleConnection R A E) (iso : E ≃ₗ[A] E')
      (d : _root_.Derivation R A A) (x : E') :
      (c.ofLinearEquiv iso) d x = iso (c d (iso.symm x)) :=
    AlgebraicGeometry.ModuleConnection.ofLinearEquiv_apply c iso d x
  exact @fn ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) ↑Γ(M, U) ↑Γ(N, U) _ _
    (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)) _
    (Scheme.Modules.chartBaseModule f ⊤ U (le_preimage_top f U) M) _
    (Scheme.Modules.chartScalarTower f ⊤ U (le_preimage_top f U) M) _
    (Scheme.Modules.chartBaseModule f ⊤ U (le_preimage_top f U) N) _
    (Scheme.Modules.chartScalarTower f ⊤ U (le_preimage_top f U) N)
    (conn.onOpen U) (sectionsLinearEquivOfIso e U) D s

@[simp] theorem chartConnApply_trivialUnit_sheaf {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))
    (U : X.Opens) (D : Scheme.Modules.ChartDerivation f ⊤ U (le_preimage_top f U))
    (s : ↑Γ(𝟙_ X.Modules, U)) :
    chartConnApply ((SheafConnection.trivialUnit f).onOpen U) D s =
      (Scheme.Modules.unitSectionsLinearEquiv X U)
        (Scheme.Modules.chartDerivationApply D
          ((Scheme.Modules.unitSectionsLinearEquiv X U).symm s)) :=
  chartConnApply_trivialUnit f U D s

theorem SheafConnection.isFlat_trivialUnit {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) :
    (SheafConnection.trivialUnit f).IsFlat :=
  fun U ↦ Scheme.Modules.isIntegrable_chartUnitExactOneFormConnection f ⊤ U (le_preimage_top f U) 0

private def filtrationInclOfLEAux {X : Scheme.{0}} {n : ℕ} (F : LocallySplitFiltration X n) :
    ∀ (d p : ℕ) (hp : p < n + 2) (hpd : p + d < n + 2),
      (F.step ⟨p + d, hpd⟩).obj.obj ⟶ (F.step ⟨p, hp⟩).obj.obj
  | 0, _, _, _ => 𝟙 _
  | d + 1, p, hp, hpd =>
    F.incl ⟨p + d, by omega⟩ ≫ filtrationInclOfLEAux F d p hp (by omega)

/-- Factorization `F^q ⟶ F^p` for `p ≤ q` in a `LocallySplitFiltration`. -/
def filtrationInclOfLE {X : Scheme.{0}} {n : ℕ} (F : LocallySplitFiltration X n)
    {p q : Fin (n + 2)} (hpq : p ≤ q) : (F.step q).obj.obj ⟶ (F.step p).obj.obj :=
  eqToHom (congrArg (fun i : Fin (n + 2) ↦ (F.step i).obj.obj)
      (Fin.ext (show q.1 = (⟨p.1 + (q.1 - p.1), by omega⟩ : Fin (n + 2)).1 from
        (Nat.add_sub_cancel' hpq).symm))) ≫
    filtrationInclOfLEAux F (q.1 - p.1) p.1 p.2 (by omega)

/-- Iterated inclusion `F^p ⟶ F^0` of the `p`-th step into the top step. -/
def filtrationInclToZero {X : Scheme.{0}} {n : ℕ} (F : LocallySplitFiltration X n)
    (p : Fin (n + 2)) : (F.step p).obj.obj ⟶ (F.step 0).obj.obj :=
  filtrationInclOfLE F (Fin.zero_le p)

private lemma filtrationInclOfLEAux_castSrc {X : Scheme.{0}} {n : ℕ}
    (F : LocallySplitFiltration X n) (d : ℕ) {a b : ℕ} (hab : a = b)
    (ha : a < n + 2) (hb : b < n + 2) (had : a + d < n + 2) (hbd : b + d < n + 2) :
    filtrationInclOfLEAux F d a ha had ≫
        eqToHom (congrArg (fun i : Fin (n + 2) ↦ (F.step i).obj.obj) (Fin.ext hab)) =
      eqToHom (congrArg (fun i : Fin (n + 2) ↦ (F.step i).obj.obj)
          (Fin.ext (congrArg (· + d) hab))) ≫
        filtrationInclOfLEAux F d b hb hbd := by
  subst hab; simp

private lemma filtrationInclOfLEAux_castD {X : Scheme.{0}} {n : ℕ}
    (F : LocallySplitFiltration X n) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (p : ℕ)
    (hp : p < n + 2) (h₁ : p + d₁ < n + 2) (h₂ : p + d₂ < n + 2) :
    filtrationInclOfLEAux F d₁ p hp h₁ =
      eqToHom (congrArg (fun i : Fin (n + 2) ↦ (F.step i).obj.obj)
          (Fin.ext (congrArg (p + ·) hd))) ≫
        filtrationInclOfLEAux F d₂ p hp h₂ := by
  subst hd; simp

private lemma filtrationInclOfLEAux_trans {X : Scheme.{0}} {n : ℕ}
    (F : LocallySplitFiltration X n) :
    ∀ (d₂ d₁ p : ℕ) (hp : p < n + 2) (h₁ : p + d₁ < n + 2) (h₂ : p + d₁ + d₂ < n + 2),
      filtrationInclOfLEAux F d₂ (p + d₁) h₁ h₂ ≫ filtrationInclOfLEAux F d₁ p hp h₁ =
        eqToHom (congrArg (fun i : Fin (n + 2) ↦ (F.step i).obj.obj)
          (Fin.ext (Nat.add_assoc p d₁ d₂))) ≫
          filtrationInclOfLEAux F (d₁ + d₂) p hp (by omega)
  | 0, d₁, p, hp, h₁, h₂ => by simp [filtrationInclOfLEAux]
  | d₂ + 1, d₁, p, hp, h₁, h₂ => by
    have ih := filtrationInclOfLEAux_trans F d₂ d₁ p hp h₁ (by omega)
    dsimp [filtrationInclOfLEAux]
    rw [Category.assoc, ih]
    have ha : (p + d₁) + d₂ = p + (d₁ + d₂) := Nat.add_assoc p d₁ d₂
    have hfn : ∀ {a b : ℕ} (hab : a = b) (ha' : a < n + 1) (hb' : b < n + 1),
        F.incl ⟨a, ha'⟩ ≫
          eqToHom (congrArg (fun i : Fin (n + 2) ↦ (F.step i).obj.obj)
            (congrArg Fin.castSucc (Fin.ext (show (⟨a, ha'⟩ : Fin (n + 1)).1 =
              (⟨b, hb'⟩ : Fin (n + 1)).1 from hab)))) =
        eqToHom (congrArg (fun i : Fin (n + 2) ↦ (F.step i).obj.obj)
            (congrArg Fin.succ (Fin.ext (show (⟨a, ha'⟩ : Fin (n + 1)).1 =
              (⟨b, hb'⟩ : Fin (n + 1)).1 from hab)))) ≫
          F.incl ⟨b, hb'⟩ := fun hab _ _ ↦ by subst hab; simp
    have hstep := hfn ha (by omega) (by omega)
    rw [← Category.assoc, hstep, Category.assoc]

theorem filtrationInclOfLE_comp {X : Scheme.{0}} {n : ℕ} (F : LocallySplitFiltration X n)
    {p q r : Fin (n + 2)} (hpq : p ≤ q) (hqr : q ≤ r) :
    filtrationInclOfLE F hqr ≫ filtrationInclOfLE F hpq =
      filtrationInclOfLE F (hpq.trans hqr) := by
  have hd : (q.1 - p.1) + (r.1 - q.1) = r.1 - p.1 := by omega
  have h1 : q.1 = p.1 + (q.1 - p.1) := (Nat.add_sub_cancel' hpq).symm
  dsimp [filtrationInclOfLE]
  have hcast := filtrationInclOfLEAux_castSrc F (r.1 - q.1) h1 q.2 (by omega) (by omega) (by omega)
  have htr := filtrationInclOfLEAux_trans F (r.1 - q.1) (q.1 - p.1) p.1 p.2 (by omega) (by omega)
  have hcd := filtrationInclOfLEAux_castD F hd p.1 p.2 (by omega) (by omega)
  rw [Category.assoc, ← Category.assoc _ (eqToHom _), hcast, Category.assoc, htr, hcd]
  simp only [← Category.assoc, eqToHom_trans]

theorem filtrationInclOfLE_comp_inclToZero {X : Scheme.{0}} {n : ℕ}
    (F : LocallySplitFiltration X n) {p q : Fin (n + 2)} (h : p ≤ q) :
    filtrationInclOfLE F h ≫ filtrationInclToZero F p = filtrationInclToZero F q :=
  filtrationInclOfLE_comp F (Fin.zero_le p) h

theorem filtrationInclOfLE_self {X : Scheme.{0}} {n : ℕ} (F : LocallySplitFiltration X n)
    (p : Fin (n + 2)) : filtrationInclOfLE F (le_refl p) = 𝟙 _ := by
  dsimp [filtrationInclOfLE]
  have hsub : p.1 - p.1 = 0 := Nat.sub_self _
  rw [filtrationInclOfLEAux_castD F hsub p.1 p.2 (by omega) (by omega)]
  dsimp [filtrationInclOfLEAux]; simp

@[simp] theorem filtrationInclToZero_zero {X : Scheme.{0}} {n : ℕ}
    (F : LocallySplitFiltration X n) : filtrationInclToZero F 0 = 𝟙 _ :=
  filtrationInclOfLE_self F 0

theorem filtrationInclToZero_succ {X : Scheme.{0}} {n : ℕ}
    (F : LocallySplitFiltration X n) (p : Fin (n + 1)) :
    filtrationInclToZero F p.succ = F.incl p ≫ filtrationInclToZero F p.castSucc := by
  have hstep : filtrationInclOfLE F (show p.castSucc ≤ p.succ from Fin.castSucc_le_succ p) =
      F.incl p := by
    dsimp [filtrationInclOfLE]
    have hsub : p.1 + 1 - p.1 = 1 := Nat.add_sub_cancel_left p.1 1
    rw [filtrationInclOfLEAux_castD F hsub p.1 (by omega) (by omega) (by omega)]
    simp only [filtrationInclOfLEAux, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact Category.comp_id _
  rw [← hstep]
  exact (filtrationInclOfLE_comp_inclToZero F (Fin.castSucc_le_succ p)).symm

/-- Image submodule of `F^p(U)` inside `Γ(M, U)` along `F^p ⟶ F^0 ≅ M`. -/
@[expose] def filtrationSectionSubmodule {X : Scheme.{0}} {n : ℕ} {M : X.Modules}
    (F : LocallySplitFiltration X n) (e₀ : (F.step 0).obj.obj ≅ M)
    (U : X.Opens) (p : Fin (n + 2)) : Set ↑Γ(M, U) :=
  Set.range (fun s : ↑Γ((F.step p).obj.obj, U) ↦ (filtrationInclToZero F p ≫ e₀.hom).app U s)

theorem filtrationSectionSubmodule_antitone {X : Scheme.{0}} {n : ℕ} {M : X.Modules}
    (F : LocallySplitFiltration X n) (e₀ : (F.step 0).obj.obj ≅ M)
    (U : X.Opens) {p q : Fin (n + 2)} (hpq : p ≤ q) :
    filtrationSectionSubmodule F e₀ U q ⊆ filtrationSectionSubmodule F e₀ U p := by
  rintro _ ⟨s, rfl⟩
  refine ⟨(filtrationInclOfLE F hpq).app U s, ?_⟩
  have hcomp : filtrationInclOfLE F hpq ≫ (filtrationInclToZero F p ≫ e₀.hom) =
      filtrationInclToZero F q ≫ e₀.hom := by
    rw [← Category.assoc, filtrationInclOfLE_comp_inclToZero F hpq]
  simpa [Scheme.Modules.Hom.comp_app] using
    congrArg (fun ψ : (F.step q).obj.obj ⟶ M ↦ ψ.app U s) hcomp

/-- Fiber subspace `F^p(s) ⊆ M(s)` induced at a `ℂ`-point `s` via `F^p ⟶ F^0 ≅ M`. -/
@[expose] def filtrationFiberSubspace {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {n : ℕ}
    {M : X.Modules} (F : LocallySplitFiltration X n) (e₀ : (F.step 0).obj.obj ≅ M)
    (s : ComplexPoint X) (p : Fin (n + 2)) : Submodule ℂ (ComplexFiber M s) :=
  LinearMap.range (complexFiberMap (filtrationInclToZero F p ≫ e₀.hom) s)

theorem filtrationFiberSubspace_zero {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {n : ℕ}
    {M : X.Modules} (F : LocallySplitFiltration X n) (e₀ : (F.step 0).obj.obj ≅ M)
    (s : ComplexPoint X) : filtrationFiberSubspace F e₀ s 0 = ⊤ := by
  rw [filtrationFiberSubspace, filtrationInclToZero_zero, Category.id_comp,
    ← complexFiberEquivOfIso_toLinearMap]
  exact LinearMap.range_eq_top.mpr (complexFiberEquivOfIso e₀ s).surjective

theorem filtrationFiberSubspace_antitone {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {n : ℕ}
    {M : X.Modules} (F : LocallySplitFiltration X n) (e₀ : (F.step 0).obj.obj ≅ M)
    (s : ComplexPoint X) {p q : Fin (n + 2)} (hpq : p ≤ q) :
    filtrationFiberSubspace F e₀ s q ≤ filtrationFiberSubspace F e₀ s p := by
  rw [filtrationFiberSubspace, filtrationFiberSubspace]
  have hcomp : filtrationInclOfLE F hpq ≫ (filtrationInclToZero F p ≫ e₀.hom) =
      filtrationInclToZero F q ≫ e₀.hom := by
    rw [← Category.assoc, filtrationInclOfLE_comp_inclToZero F hpq]
  rw [← hcomp, complexFiberMap_comp]
  exact LinearMap.range_comp_le_range _ _

/-- **Griffiths transversality**: `∇_D(F^{p+1}) ⊆ F^p` for every open `U` and derivation `D`. -/
@[expose] def IsGriffithsTransverseFiltration {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)}
    {n : ℕ} {M : X.Modules} (conn : SheafConnection f M)
    (F : LocallySplitFiltration X n) (e₀ : (F.step 0).obj.obj ≅ M) : Prop :=
  ∀ (U : X.Opens) (D : Scheme.Modules.ChartDerivation f ⊤ U (le_preimage_top f U))
    (p : Fin (n + 1)) (s : ↑Γ(M, U)),
    s ∈ filtrationSectionSubmodule F e₀ U p.succ →
      chartConnApply (conn.onOpen U) D s ∈ filtrationSectionSubmodule F e₀ U p.castSucc

/-- **Flatness of a filtration**: every subbundle `F^p` is `∇`-horizontal. -/
@[expose] def IsFlatFiltration {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)}
    {n : ℕ} {M : X.Modules} (conn : SheafConnection f M)
    (F : LocallySplitFiltration X n) (e₀ : (F.step 0).obj.obj ≅ M) : Prop :=
  ∀ (U : X.Opens) (D : Scheme.Modules.ChartDerivation f ⊤ U (le_preimage_top f U))
    (p : Fin (n + 2)) (s : ↑Γ(M, U)),
    s ∈ filtrationSectionSubmodule F e₀ U p →
      chartConnApply (conn.onOpen U) D s ∈ filtrationSectionSubmodule F e₀ U p

theorem IsFlatFiltration.isGriffithsTransverse {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)}
    {n : ℕ} {M : X.Modules} {conn : SheafConnection f M}
    {F : LocallySplitFiltration X n} {e₀ : (F.step 0).obj.obj ≅ M}
    (hflat : IsFlatFiltration conn F e₀) :
    IsGriffithsTransverseFiltration conn F e₀ := fun U D p s hs ↦
  filtrationSectionSubmodule_antitone F e₀ U (Fin.castSucc_le_succ p) (hflat U D p.succ s hs)

end ComplexFibersAndConnections

/-! ### Section 3: Punctured Complex Curves, Flat Bundles, and Logarithmic Extensions -/

section PuncturedCurveAndConnections

/-- A connected smooth projective complex curve `C` equipped with a finite closed puncture locus
`Δ ⊆ C` of `ℂ`-rational points and Zariski open complement `C° := C \ Δ`. -/
structure PuncturedComplexCurve where
  /-- Underlying smooth projective complex curve `C`. -/
  C : Scheme.{0}
  /-- Structure instance realizing `C` as a scheme over `Spec ℂ`. -/
  curveOver : C.Over (Spec (.of ℂ))
  C_curve : C.IsCurveOver ℂ
  C_smooth : SmoothOfRelativeDimension 1 (C ↘ Spec (.of ℂ))
  C_proj : C.IsProjectiveOver ℂ
  C_conn : ConnectedSpace C
  /-- Closed puncture locus `Δ ⊆ C`. -/
  delta : Set C
  delta_finite : delta.Finite
  delta_closed : IsClosed delta
  /-- `ℂ`-rational point realization of each puncture in `Δ`. -/
  deltaPoint : delta → ComplexPoint C
  deltaPoint_point : ∀ x : delta, (deltaPoint x).point = x.1

attribute [scoped instance] PuncturedComplexCurve.curveOver PuncturedComplexCurve.C_curve
  PuncturedComplexCurve.C_smooth PuncturedComplexCurve.C_proj PuncturedComplexCurve.C_conn

/-- Structure morphism `C ⟶ Spec ℂ` of a punctured complex curve. -/
@[expose] def PuncturedComplexCurve.structMor (P : PuncturedComplexCurve) :
    P.C ⟶ Spec (.of ℂ) := P.C ↘ Spec (.of ℂ)

/-- Zariski open complement `C° := C \ Δ` as an open subset of `C`. -/
@[expose] def PuncturedComplexCurve.complementOpens (P : PuncturedComplexCurve) : P.C.Opens :=
  ⟨P.deltaᶜ, P.delta_closed.isOpen_compl⟩

/-- Structure morphism `C° ⟶ Spec ℂ` of the punctured curve complement. -/
@[expose] def PuncturedComplexCurve.complementStructMor (P : PuncturedComplexCurve) :
    P.complementOpens.toScheme ⟶ Spec (.of ℂ) :=
  P.complementOpens.ι ≫ P.structMor

/-- Scoped `Spec ℂ`-scheme structure on the punctured curve complement `C°`. -/
scoped instance PuncturedComplexCurve.complementOver (P : PuncturedComplexCurve) :
    P.complementOpens.toScheme.Over (Spec (.of ℂ)) where
  hom := P.complementStructMor

/-- Punctured projective line `ℙ¹_ℂ \ Δ` for a finite closed set `Δ` of `ℂ`-points. -/
@[expose] def puncturedProjectiveLine (delta : Set (projectiveLine ℂ)) (hfin : delta.Finite)
    (hclos : IsClosed delta) (hpts : delta → ComplexPoint (projectiveLine ℂ))
    (hptEq : ∀ x : delta, (hpts x).point = x.1) : PuncturedComplexCurve where
  C := projectiveLine ℂ
  curveOver := inferInstance
  C_curve := inferInstance
  C_smooth := inferInstance
  C_proj := inferInstance
  C_conn := inferInstance
  delta := delta
  delta_finite := hfin
  delta_closed := hclos
  deltaPoint := hpts
  deltaPoint_point := hptEq

/-- The unpunctured complex projective line `ℙ¹_ℂ` (`Δ = ∅`). -/
@[expose] def puncturedProjectiveLineEmpty : PuncturedComplexCurve :=
  puncturedProjectiveLine ∅ Set.finite_empty isClosed_empty
    (fun x ↦ x.2.elim) (fun x ↦ x.2.elim)

/-- A chart derivation `D` on `U ⊆ C` is *logarithmic along `Δ`* when it preserves `𝔪_x` at every
puncture `x ∈ U ∩ Δ`. -/
@[expose] def IsLogDerivation (P : PuncturedComplexCurve) (U : P.C.Opens)
    (D : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U)) : Prop :=
  ∀ (x : P.delta) (hx : x.1 ∈ U) (a : ↑Γ(P.C, U)),
    P.C.presheaf.germ U x.1 hx a ∈ IsLocalRing.maximalIdeal ↑(P.C.presheaf.stalk x.1) →
      P.C.presheaf.germ U x.1 hx (Scheme.Modules.chartDerivationApply D a) ∈
        IsLocalRing.maximalIdeal ↑(P.C.presheaf.stalk x.1)

/-- Lie bracket `[D₁, D₂]` of relative chart derivations on `U ⊆ C`. -/
@[expose] def chartDerivBracket (P : PuncturedComplexCurve) (U : P.C.Opens)
    (D₁ D₂ : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U)) :
    Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U) :=
  let instAlg : Algebra ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(P.C, U) :=
    Scheme.Modules.chartAlgebra P.structMor ⊤ U (le_preimage_top P.structMor U)
  (@_root_.Derivation.instBracket _ _ _ _ instAlg).bracket D₁ D₂

theorem isLogDerivation_zero (P : PuncturedComplexCurve) (U : P.C.Opens) :
    IsLogDerivation P U 0 := fun x hx a _ ↦ by
  change P.C.presheaf.germ U x.1 hx (0 : ↑Γ(P.C, U)) ∈ _
  rw [map_zero]; exact Ideal.zero_mem _

theorem IsLogDerivation.add {P : PuncturedComplexCurve} {U : P.C.Opens}
    {D₁ D₂ : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U)}
    (h₁ : IsLogDerivation P U D₁) (h₂ : IsLogDerivation P U D₂) :
    IsLogDerivation P U (D₁ + D₂) := fun x hx a ha ↦ by
  rw [Scheme.Modules.chartDerivationApply_add, map_add]
  exact Ideal.add_mem _ (h₁ x hx a ha) (h₂ x hx a ha)

theorem IsLogDerivation.smul {P : PuncturedComplexCurve} {U : P.C.Opens}
    {D : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U)}
    (hD : IsLogDerivation P U D) (c : ↑Γ(P.C, U)) :
    IsLogDerivation P U (c • D) := fun x hx a ha ↦ by
  rw [Scheme.Modules.chartDerivationApply_smul, map_mul]
  exact Ideal.mul_mem_left _ _ (hD x hx a ha)

theorem IsLogDerivation.lie {P : PuncturedComplexCurve} {U : P.C.Opens}
    {D₁ D₂ : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U)}
    (h₁ : IsLogDerivation P U D₁) (h₂ : IsLogDerivation P U D₂) :
    IsLogDerivation P U (chartDerivBracket P U D₁ D₂) := fun x hx a ha ↦ by
  change P.C.presheaf.germ U x.1 hx
      (Scheme.Modules.chartDerivationApply D₁ (Scheme.Modules.chartDerivationApply D₂ a) -
        Scheme.Modules.chartDerivationApply D₂ (Scheme.Modules.chartDerivationApply D₁ a)) ∈ _
  rw [map_sub]
  exact Ideal.sub_mem _ (h₁ x hx _ (h₂ x hx a ha)) (h₂ x hx _ (h₁ x hx a ha))

theorem isLogDerivation_of_le_complement (P : PuncturedComplexCurve) {U : P.C.Opens}
    (hU : U ≤ P.complementOpens)
    (D : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U)) :
    IsLogDerivation P U D :=
  fun x hx _ _ ↦ absurd x.2 (hU hx)

/-- Cotangent weight `c ∈ ℂ` of a logarithmic derivation `D` at `x ∈ U ∩ Δ`:
`D(a) ≡ c · a (mod 𝔪_x²)` for all `a ∈ 𝔪_x`. -/
@[expose] def IsLogCotangentWeight (P : PuncturedComplexCurve) (x : P.delta)
    (U : P.C.Opens) (hx : x.1 ∈ U)
    (D : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U))
    (c : ℂ) : Prop :=
  ∀ a : ↑Γ(P.C, U),
    P.C.presheaf.germ U x.1 hx a ∈ IsLocalRing.maximalIdeal ↑(P.C.presheaf.stalk x.1) →
      P.C.presheaf.germ U x.1 hx (Scheme.Modules.chartDerivationApply D a) -
        P.C.presheaf.germ U x.1 hx
          (P.structMor.appLE ⊤ U (le_preimage_top P.structMor U)
            ((Scheme.ΓSpecIso (.of ℂ)).inv c)) *
          P.C.presheaf.germ U x.1 hx a ∈
        (IsLocalRing.maximalIdeal ↑(P.C.presheaf.stalk x.1)) ^ 2

/-- A flat algebraic logarithmic connection `∇̄` on an `𝒪_C`-module `M` along `Δ`. -/
structure LogarithmicSheafConnection (P : PuncturedComplexCurve) (M : P.C.Modules) where
  /-- Action of logarithmic chart derivations on local sections over `U`. -/
  onOpen : ∀ (U : P.C.Opens)
    (D : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U)),
    IsLogDerivation P U D → ↑Γ(M, U) → ↑Γ(M, U)
  map_add_sec : ∀ U D hD (s₁ s₂ : ↑Γ(M, U)),
    onOpen U D hD (s₁ + s₂) = onOpen U D hD s₁ + onOpen U D hD s₂
  map_smul_base : ∀ U D hD (r : ↑Γ(Spec (.of ℂ), ⊤)) (s : ↑Γ(M, U)),
    onOpen U D hD ((P.structMor.appLE ⊤ U (le_preimage_top P.structMor U) r) • s) =
      (P.structMor.appLE ⊤ U (le_preimage_top P.structMor U) r) • onOpen U D hD s
  map_add_deriv : ∀ U D₁ D₂ (h₁ : IsLogDerivation P U D₁) (h₂ : IsLogDerivation P U D₂)
    (s : ↑Γ(M, U)),
    onOpen U (D₁ + D₂) (h₁.add h₂) s = onOpen U D₁ h₁ s + onOpen U D₂ h₂ s
  map_smul_deriv : ∀ U (a : ↑Γ(P.C, U)) D (hD : IsLogDerivation P U D) (s : ↑Γ(M, U)),
    onOpen U (a • D) (hD.smul a) s = a • onOpen U D hD s
  leibniz : ∀ U D (hD : IsLogDerivation P U D) (a : ↑Γ(P.C, U)) (s : ↑Γ(M, U)),
    onOpen U D hD (a • s) = (Scheme.Modules.chartDerivationApply D a) • s + a • onOpen U D hD s
  isFlat : ∀ U D₁ D₂ (h₁ : IsLogDerivation P U D₁) (h₂ : IsLogDerivation P U D₂) (s : ↑Γ(M, U)),
    onOpen U D₁ h₁ (onOpen U D₂ h₂ s) - onOpen U D₂ h₂ (onOpen U D₁ h₁ s) =
      onOpen U (chartDerivBracket P U D₁ D₂) (h₁.lie h₂) s
  res_compat :
    ∀ {V U : P.C.Opens} (hVU : V ≤ U)
      (D_U : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U))
      (D_V : Scheme.Modules.ChartDerivation P.structMor ⊤ V (le_preimage_top P.structMor V))
      (hU : IsLogDerivation P U D_U) (hV : IsLogDerivation P V D_V),
      IsRestrictionCompatibleDeriv P.structMor hVU D_U D_V →
      ∀ s : ↑Γ(M, U),
        onOpen V D_V hV (M.presheaf.map (homOfLE hVU).op s) =
          M.presheaf.map (homOfLE hVU).op (onOpen U D_U hU s)

/-- Horizontality of an `𝒪_C`-module morphism `φ : M ⟶ N` for logarithmic connections. -/
@[expose] def LogarithmicSheafConnection.IsHorizontal {P : PuncturedComplexCurve}
    {M N : P.C.Modules} (connM : LogarithmicSheafConnection P M)
    (connN : LogarithmicSheafConnection P N) (φ : M ⟶ N) : Prop :=
  ∀ (U : P.C.Opens)
    (D : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U))
    (hD : IsLogDerivation P U D) (s : ↑Γ(M, U)),
    φ.app U (connM.onOpen U D hD s) = connN.onOpen U D hD (φ.app U s)

/-- Logarithmic Griffiths transversality `∇̄_D(F^{p+1}) ⊆ F^p` along logarithmic derivations. -/
@[expose] def IsLogGriffithsTransverseFiltration {P : PuncturedComplexCurve} {n : ℕ}
    {M : P.C.Modules} (logConn : LogarithmicSheafConnection P M)
    (F : LocallySplitFiltration P.C n) (e₀ : (F.step 0).obj.obj ≅ M) : Prop :=
  ∀ (U : P.C.Opens)
    (D : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U))
    (hD : IsLogDerivation P U D) (p : Fin (n + 1)) (s : ↑Γ(M, U)),
    s ∈ filtrationSectionSubmodule F e₀ U p.succ →
      logConn.onOpen U D hD s ∈ filtrationSectionSubmodule F e₀ U p.castSucc

private lemma chartDerivationApply_map_add {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))
    (U : X.Opens) (D : Scheme.Modules.ChartDerivation f ⊤ U (le_preimage_top f U))
    (a b : ↑Γ(X, U)) :
    Scheme.Modules.chartDerivationApply D (a + b) =
      Scheme.Modules.chartDerivationApply D a + Scheme.Modules.chartDerivationApply D b := by
  let fn {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
      (d : _root_.Derivation R A A) (x y : A) : d (x + y) = d x + d y := d.map_add x y
  exact @fn ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) _ _
    (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)) D a b

private lemma chartDerivationApply_map_smul_base {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))
    (U : X.Opens) (D : Scheme.Modules.ChartDerivation f ⊤ U (le_preimage_top f U))
    (r : ↑Γ(Spec (.of ℂ), ⊤)) (a : ↑Γ(X, U)) :
    Scheme.Modules.chartDerivationApply D (f.appLE ⊤ U (le_preimage_top f U) r * a) =
      f.appLE ⊤ U (le_preimage_top f U) r * Scheme.Modules.chartDerivationApply D a := by
  let fn {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
      (d : _root_.Derivation R A A) (c : R) (x : A) :
      d (algebraMap R A c * x) = algebraMap R A c * d x := by
    rw [← Algebra.smul_def, d.map_smul, Algebra.smul_def]
  exact @fn ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) _ _
    (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)) D r a

/-- Leibniz rule for `Scheme.Modules.chartDerivationApply` on open sections. -/
theorem chartDerivationApply_leibniz {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))
    (U : X.Opens) (D : Scheme.Modules.ChartDerivation f ⊤ U (le_preimage_top f U))
    (a b : ↑Γ(X, U)) :
    Scheme.Modules.chartDerivationApply D (a * b) =
      Scheme.Modules.chartDerivationApply D a * b +
        a * Scheme.Modules.chartDerivationApply D b := by
  let fn {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
      (d : _root_.Derivation R A A) (x y : A) : d (x * y) = d x * y + x * d y := by
    rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y (d x), add_comm]
  exact @fn ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) _ _
    (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)) D a b

/-- The canonical trivial flat logarithmic connection `d` on `𝟙_ P.C.Modules`. -/
def LogarithmicSheafConnection.trivialUnit (P : PuncturedComplexCurve) :
    LogarithmicSheafConnection P (𝟙_ P.C.Modules) where
  onOpen U D _ s :=
    (Scheme.Modules.unitSectionsLinearEquiv P.C U)
      (Scheme.Modules.chartDerivationApply D
        ((Scheme.Modules.unitSectionsLinearEquiv P.C U).symm s))
  map_add_sec U D _ s₁ s₂ := by
    rw [map_add, chartDerivationApply_map_add, map_add]
  map_smul_base U D _ r s := by
    change (Scheme.Modules.unitSectionsLinearEquiv P.C U)
        (Scheme.Modules.chartDerivationApply D
          (P.structMor.appLE ⊤ U (le_preimage_top P.structMor U) r *
            (Scheme.Modules.unitSectionsLinearEquiv P.C U).symm s)) =
      (P.structMor.appLE ⊤ U (le_preimage_top P.structMor U) r) •
        (Scheme.Modules.unitSectionsLinearEquiv P.C U)
          (Scheme.Modules.chartDerivationApply D
            ((Scheme.Modules.unitSectionsLinearEquiv P.C U).symm s))
    rw [chartDerivationApply_map_smul_base]; rfl
  map_add_deriv U D₁ D₂ _ _ s := by
    rw [Scheme.Modules.chartDerivationApply_add, map_add]
  map_smul_deriv U a D _ s := by
    rw [Scheme.Modules.chartDerivationApply_smul, ← smul_eq_mul]
    exact (Scheme.Modules.unitSectionsLinearEquiv P.C U).map_smul _ _
  leibniz U D _ a s := by
    change (Scheme.Modules.unitSectionsLinearEquiv P.C U)
        (Scheme.Modules.chartDerivationApply D
          (a * (Scheme.Modules.unitSectionsLinearEquiv P.C U).symm s)) =
      Scheme.Modules.chartDerivationApply D a • s +
        a • (Scheme.Modules.unitSectionsLinearEquiv P.C U)
          (Scheme.Modules.chartDerivationApply D
            ((Scheme.Modules.unitSectionsLinearEquiv P.C U).symm s))
    rw [chartDerivationApply_leibniz]; rfl
  isFlat U D₁ D₂ _ _ s := by
    change (Scheme.Modules.unitSectionsLinearEquiv P.C U)
        (Scheme.Modules.chartDerivationApply D₁
          (Scheme.Modules.chartDerivationApply D₂
            ((Scheme.Modules.unitSectionsLinearEquiv P.C U).symm s))) -
      (Scheme.Modules.unitSectionsLinearEquiv P.C U)
        (Scheme.Modules.chartDerivationApply D₂
          (Scheme.Modules.chartDerivationApply D₁
            ((Scheme.Modules.unitSectionsLinearEquiv P.C U).symm s))) = _
    rw [← map_sub]; rfl
  res_compat {V U} hVU D_U D_V _ _ hcompat s := by
    have h := hcompat ((Scheme.Modules.unitSectionsLinearEquiv P.C U).symm s)
    change Scheme.Modules.unitSectionsLinearEquiv P.C V
        (Scheme.Modules.chartDerivationApply D_V
          (P.C.presheaf.map (homOfLE hVU).op
            ((Scheme.Modules.unitSectionsLinearEquiv P.C U).symm s))) =
      P.C.presheaf.map (homOfLE hVU).op
        (Scheme.Modules.unitSectionsLinearEquiv P.C U
          (Scheme.Modules.chartDerivationApply D_U
            ((Scheme.Modules.unitSectionsLinearEquiv P.C U).symm s)))
    rw [h]; rfl

/-- Transport a `LogarithmicSheafConnection` along an `𝒪_C`-module isomorphism `M ≅ N`. -/
def LogarithmicSheafConnection.ofIso {P : PuncturedComplexCurve} {M N : P.C.Modules}
    (conn : LogarithmicSheafConnection P M) (e : M ≅ N) :
    LogarithmicSheafConnection P N where
  onOpen U D hD s := e.hom.app U (conn.onOpen U D hD (e.inv.app U s))
  map_add_sec U D hD s₁ s₂ := by simp [conn.map_add_sec]
  map_smul_base U D hD r s := by
    rw [Scheme.Modules.Hom.app_smul, conn.map_smul_base, Scheme.Modules.Hom.app_smul]
  map_add_deriv U D₁ D₂ h₁ h₂ s := by rw [conn.map_add_deriv, map_add]
  map_smul_deriv U a D hD s := by rw [conn.map_smul_deriv, Scheme.Modules.Hom.app_smul]
  leibniz U D hD a s := by
    rw [Scheme.Modules.Hom.app_smul, conn.leibniz, map_add,
      Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
    have hid : e.hom.app U (e.inv.app U s) = s := by
      change (e.inv ≫ e.hom).app U s = s; rw [e.inv_hom_id]; rfl
    rw [hid]
  isFlat U D₁ D₂ h₁ h₂ s := by
    have h1 : e.inv.app U (e.hom.app U (conn.onOpen U D₂ h₂ (e.inv.app U s))) =
        conn.onOpen U D₂ h₂ (e.inv.app U s) := by
      change (e.hom ≫ e.inv).app U _ = _; rw [e.hom_inv_id]; rfl
    have h2 : e.inv.app U (e.hom.app U (conn.onOpen U D₁ h₁ (e.inv.app U s))) =
        conn.onOpen U D₁ h₁ (e.inv.app U s) := by
      change (e.hom ≫ e.inv).app U _ = _; rw [e.hom_inv_id]; rfl
    rw [h1, h2, ← map_sub, conn.isFlat]
  res_compat {V U} hVU D_U D_V hU hV hcompat s := by
    have hinv := sheafHom_naturality e.inv hVU s
    have hhom := sheafHom_naturality e.hom hVU (conn.onOpen U D_U hU (e.inv.app U s))
    rw [hinv, conn.res_compat hVU D_U D_V hU hV hcompat (e.inv.app U s), hhom]

@[simp] theorem LogarithmicSheafConnection.trivialUnit_onOpen (P : PuncturedComplexCurve)
    (U : P.C.Opens)
    (D : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U))
    (hD : IsLogDerivation P U D) (s : ↑Γ(𝟙_ P.C.Modules, U)) :
    (LogarithmicSheafConnection.trivialUnit P).onOpen U D hD s =
      (Scheme.Modules.unitSectionsLinearEquiv P.C U)
        (Scheme.Modules.chartDerivationApply D
          ((Scheme.Modules.unitSectionsLinearEquiv P.C U).symm s)) := by
  unfold LogarithmicSheafConnection.trivialUnit; rfl

@[simp] theorem LogarithmicSheafConnection.ofIso_onOpen {P : PuncturedComplexCurve}
    {M N : P.C.Modules} (conn : LogarithmicSheafConnection P M) (e : M ≅ N)
    (U : P.C.Opens)
    (D : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U))
    (hD : IsLogDerivation P U D) (s : ↑Γ(N, U)) :
    (conn.ofIso e).onOpen U D hD s = e.hom.app U (conn.onOpen U D hD (e.inv.app U s)) := by
  unfold LogarithmicSheafConnection.ofIso; rfl

/-- A rank-`r` flat vector bundle `(𝒱, ∇)` on `C° = C \ Δ` with flat connection `conn`, basepoint
`s₀ ∈ C°(ℂ)`, and local monodromies `T_x ∈ GL(𝒱(s₀))`. -/
structure FlatBundleOnPuncturedCurve (P : PuncturedComplexCurve) (r : ℕ) where
  /-- Underlying rank-`r` vector bundle `𝒱` on the punctured curve `C°`. -/
  bundle : FiniteLocallyFreeSheaf.FixedRank P.complementOpens r
  /-- Algebraic connection `∇` on `𝒱` over `C°`. -/
  conn : SheafConnection P.complementStructMor bundle.obj.obj
  conn_flat : conn.IsFlat
  /-- Chosen `ℂ`-valued basepoint `s₀ ∈ C°(ℂ)`. -/
  basepoint : ComplexPoint P.complementOpens
  /-- Local monodromy automorphism `T_x ∈ GL(𝒱(s₀))` around each puncture `x ∈ Δ`. -/
  monodromy : P.delta →
    ComplexFiber bundle.obj.obj basepoint ≃ₗ[ℂ] ComplexFiber bundle.obj.obj basepoint

/-- Unipotent local monodromy around every puncture `x ∈ Δ`: `(T_x - I)` is nilpotent. -/
@[expose] def FlatBundleOnPuncturedCurve.HasUnipotentMonodromy {P : PuncturedComplexCurve} {r : ℕ}
    (V : FlatBundleOnPuncturedCurve P r) : Prop :=
  ∀ x : P.delta,
    IsNilpotent (((V.monodromy x : ComplexFiber V.bundle.obj.obj V.basepoint →ₗ[ℂ]
      ComplexFiber V.bundle.obj.obj V.basepoint) :
      Module.End ℂ (ComplexFiber V.bundle.obj.obj V.basepoint)) - 1)

/-- Quasi-unipotent local monodromy around every puncture `x ∈ Δ`: `(T_x^m - I)` is nilpotent. -/
@[expose] def FlatBundleOnPuncturedCurve.HasQuasiUnipotentMonodromy
    {P : PuncturedComplexCurve} {r : ℕ} (V : FlatBundleOnPuncturedCurve P r) : Prop :=
  ∀ x : P.delta, ∃ m : ℕ, 1 ≤ m ∧
    IsNilpotent ((((V.monodromy x : ComplexFiber V.bundle.obj.obj V.basepoint →ₗ[ℂ]
      ComplexFiber V.bundle.obj.obj V.basepoint) :
      Module.End ℂ (ComplexFiber V.bundle.obj.obj V.basepoint)) ^ m) - 1)

theorem FlatBundleOnPuncturedCurve.HasUnipotentMonodromy.hasQuasiUnipotentMonodromy
    {P : PuncturedComplexCurve} {r : ℕ} {V : FlatBundleOnPuncturedCurve P r}
    (h : V.HasUnipotentMonodromy) : V.HasQuasiUnipotentMonodromy :=
  fun x ↦ ⟨1, le_rfl, by simpa using h x⟩

/-- Image in `C.Opens` of an open subset `U ⊆ C°`. -/
@[expose] def PuncturedComplexCurve.openToCurve (P : PuncturedComplexCurve)
    (U : P.complementOpens.toScheme.Opens) : P.C.Opens := P.complementOpens.ι ''ᵁ U

theorem PuncturedComplexCurve.openToCurve_le_complement (P : PuncturedComplexCurve)
    (U : P.complementOpens.toScheme.Opens) : P.openToCurve U ≤ P.complementOpens := by
  rintro _ ⟨u, _, rfl⟩; exact u.2

/-- Compatibility of relative derivations `D_C` on `ι(U) ⊆ C` and `D_U` on `U ⊆ C°`. -/
@[expose] def IsOpenImmersionCompatibleDeriv (P : PuncturedComplexCurve)
    (U : P.complementOpens.toScheme.Opens)
    (D_C : Scheme.Modules.ChartDerivation P.structMor ⊤ (P.openToCurve U)
      (le_preimage_top P.structMor (P.openToCurve U)))
    (D_U : Scheme.Modules.ChartDerivation P.complementStructMor ⊤ U
      (le_preimage_top P.complementStructMor U)) : Prop :=
  ∀ a : ↑Γ(P.C, P.openToCurve U),
    Scheme.Modules.chartDerivationApply D_U
        (P.complementOpens.ι.appLE (P.openToCurve U) U (fun x hx ↦ ⟨x, hx, rfl⟩) a) =
      P.complementOpens.ι.appLE (P.openToCurve U) U (fun x hx ↦ ⟨x, hx, rfl⟩)
        (Scheme.Modules.chartDerivationApply D_C a)

/-- Canonical restriction of sections `Γ(M, ι(U)) → Γ(ι^* M, U)`. -/
@[expose] def restrictSectionsToComplement (P : PuncturedComplexCurve) (M : P.C.Modules)
    (U : P.complementOpens.toScheme.Opens) (s : ↑Γ(M, P.openToCurve U)) :
    ↑Γ((Scheme.Modules.pullback P.complementOpens.ι).obj M, U) :=
  ((Scheme.Modules.restrictFunctorIsoPullback P.complementOpens.ι).hom.app M).app U s

/-- Underlying `𝒪_X`-module isomorphism induced by an isomorphism of `FixedRank X r` bundles. -/
@[expose] def fixedRankObjIso {X : Scheme.{0}} {r : ℕ}
    {E₁ E₂ : FixedRank X r} (e : E₁ ≅ E₂) : E₁.obj.obj ≅ E₂.obj.obj :=
  ((FiniteLocallyFreeSheaf.isConstantRank X r).ι ⋙
    (Scheme.Modules.isFiniteLocallyFree X).ι).mapIso e

/-- An extension `(𝒱̄, ∇̄)` of `(𝒱, ∇)` on `C°` to a rank-`r` vector bundle on `C` with flat
logarithmic connection `logConn`, restriction compatibility to `∇` on `C°`, puncture fiber
residues coupled via `IsLogCotangentWeight`, and `T_x = exp(-2πi Res_x)` in every fiber basis. -/
structure LogarithmicExtension (P : PuncturedComplexCurve) {r : ℕ}
    (V : FlatBundleOnPuncturedCurve P r) where
  /-- Extended rank-`r` vector bundle `𝒱̄` over the projective curve `C`. -/
  extBundle : FixedRank P.C r
  /-- Flat logarithmic connection `∇̄` on `𝒱̄` with poles along `Δ`. -/
  logConn : LogarithmicSheafConnection P extBundle.obj.obj
  /-- Bundle isomorphism `ι^* 𝒱̄ ≅ 𝒱` identifying the restriction to `C°`. -/
  restrictIso : (FixedRank.pullback P.complementOpens.ι).obj extBundle ≅ V.bundle
  conn_restrict_compat :
    ∀ (U : P.complementOpens.toScheme.Opens)
      (D_C : Scheme.Modules.ChartDerivation P.structMor ⊤ (P.openToCurve U)
        (le_preimage_top P.structMor (P.openToCurve U)))
      (D_U : Scheme.Modules.ChartDerivation P.complementStructMor ⊤ U
        (le_preimage_top P.complementStructMor U)),
      IsOpenImmersionCompatibleDeriv P U D_C D_U →
      ∀ s : ↑Γ(extBundle.obj.obj, P.openToCurve U),
        let ePull : (Scheme.Modules.pullback P.complementOpens.ι).obj extBundle.obj.obj ⟶
            V.bundle.obj.obj :=
          eqToHom ((congrArg (·.obj)
            (FixedRank.pullback_obj_obj P.complementOpens.ι extBundle)).trans
            (FiniteLocallyFreeSheaf.pullback_obj_obj P.complementOpens.ι extBundle.obj)).symm ≫
            (fixedRankObjIso restrictIso).hom
        chartConnApply (V.conn.onOpen U) D_U
            (ePull.app U (restrictSectionsToComplement P extBundle.obj.obj U s)) =
          ePull.app U (restrictSectionsToComplement P extBundle.obj.obj U
            (logConn.onOpen (P.openToCurve U) D_C
              (isLogDerivation_of_le_complement P (P.openToCurve_le_complement U) D_C) s))
  /-- Residue endomorphism `Res_x(∇̄) ∈ End_ℂ(𝒱̄(x))` at each puncture `x ∈ Δ`. -/
  residue : ∀ x : P.delta, Module.End ℂ (ComplexFiber extBundle.obj.obj (P.deltaPoint x))
  residue_compat :
    ∀ (x : P.delta) (U : P.C.Opens) (hx : x.1 ∈ U)
      (D : Scheme.Modules.ChartDerivation P.structMor ⊤ U (le_preimage_top P.structMor U))
      (hD : IsLogDerivation P U D) (c : ℂ),
      IsLogCotangentWeight P x U hx D c →
      ∀ s : ↑Γ(extBundle.obj.obj, U),
        complexFiberEval (P.deltaPoint x) U (by rw [P.deltaPoint_point]; exact hx)
            (logConn.onOpen U D hD s) =
          c • residue x
            (complexFiberEval (P.deltaPoint x) U (by rw [P.deltaPoint_point]; exact hx) s)
  /-- Nearby-fiber parallel transport identification `𝒱̄(x) ≃ₗ[ℂ] 𝒱(s₀)` for each `x ∈ Δ`. -/
  nearbyIso : ∀ x : P.delta,
    ComplexFiber extBundle.obj.obj (P.deltaPoint x) ≃ₗ[ℂ] ComplexFiber V.bundle.obj.obj V.basepoint
  monodromy_eq_exp_residue :
    ∀ (x : P.delta)
      (b : Module.Basis (Fin r) ℂ (ComplexFiber extBundle.obj.obj (P.deltaPoint x))),
      LinearMap.toMatrix b b
          ((((nearbyIso x).trans (V.monodromy x)).trans (nearbyIso x).symm :
              ComplexFiber extBundle.obj.obj (P.deltaPoint x) →ₗ[ℂ]
                ComplexFiber extBundle.obj.obj (P.deltaPoint x)) :
            Module.End ℂ (ComplexFiber extBundle.obj.obj (P.deltaPoint x))) =
        NormedSpace.exp (-(2 * Real.pi * Complex.I) • LinearMap.toMatrix b b (residue x))

/-- Basis independence of `T = exp(-2πi R)`: checking one `Fin r`-basis suffices for all bases. -/
theorem monodromy_eq_exp_residue_of_basis {W : Type*} [AddCommGroup W] [Module ℂ W] {r : ℕ}
    {T R : Module.End ℂ W} (b₀ : Module.Basis (Fin r) ℂ W)
    (h₀ : LinearMap.toMatrix b₀ b₀ T =
      NormedSpace.exp (-(2 * Real.pi * Complex.I) • LinearMap.toMatrix b₀ b₀ R))
    (b : Module.Basis (Fin r) ℂ W) :
    LinearMap.toMatrix b b T =
      NormedSpace.exp (-(2 * Real.pi * Complex.I) • LinearMap.toMatrix b b R) := by
  let u : (Matrix (Fin r) (Fin r) ℂ)ˣ :=
    { val := b.toMatrix b₀, inv := b₀.toMatrix b,
      val_inv := b.toMatrix_mul_toMatrix_flip b₀,
      inv_val := b₀.toMatrix_mul_toMatrix_flip b }
  have hconj : ∀ A : Module.End ℂ W,
      LinearMap.toMatrix b b A = (u : Matrix (Fin r) (Fin r) ℂ) *
        LinearMap.toMatrix b₀ b₀ A * (↑u⁻¹ : Matrix (Fin r) (Fin r) ℂ) := fun A ↦ by
    change LinearMap.toMatrix b b A = b.toMatrix b₀ * LinearMap.toMatrix b₀ b₀ A * b₀.toMatrix b
    rw [← LinearMap.toMatrix_id_eq_basis_toMatrix b₀ b,
      ← LinearMap.toMatrix_id_eq_basis_toMatrix b b₀,
      ← LinearMap.toMatrix_comp b₀ b₀ b LinearMap.id A,
      ← LinearMap.toMatrix_comp b b₀ b (LinearMap.id ∘ₗ A) LinearMap.id]
    simp
  rw [hconj T, h₀, hconj R, ← Matrix.exp_units_conj]
  congr 1
  simp [mul_assoc]

/-- Predicate that every eigenvalue of `Res_x` lies in `-D`. -/
@[expose] def LogarithmicExtension.HasResiduesIn {P : PuncturedComplexCurve} {r : ℕ}
    {V : FlatBundleOnPuncturedCurve P r} (E : LogarithmicExtension P V) (D : Set ℂ) : Prop :=
  ∀ (x : P.delta) (μ : ℂ), Module.End.HasEigenvalue (E.residue x) μ → μ ∈ Neg.neg '' D

private lemma eigenvalue_eq_zero_of_isNilpotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : Module.End ℂ V} (hf : IsNilpotent f) {μ : ℂ} (hμ : Module.End.HasEigenvalue f μ) :
    μ = 0 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector; obtain ⟨k, hk⟩ := hf
  have hpow : (f ^ k) v = μ ^ k • v := hv.pow_apply k
  rw [hk, LinearMap.zero_apply] at hpow
  exact (pow_eq_zero_iff'.mp ((smul_eq_zero.mp hpow.symm).resolve_right hv.2)).1

theorem LogarithmicExtension.hasResiduesIn_upperFundDomain_of_nilpotent
    {P : PuncturedComplexCurve} {r : ℕ} {V : FlatBundleOnPuncturedCurve P r}
    (E : LogarithmicExtension P V) (hnil : ∀ x : P.delta, IsNilpotent (E.residue x)) :
    E.HasResiduesIn upperFundDomain := fun x μ hμ ↦ by
  rw [eigenvalue_eq_zero_of_isNilpotent (hnil x) hμ]
  exact ⟨0, zero_mem_upperFundDomain, neg_zero⟩

theorem LogarithmicExtension.hasResiduesIn_lowerFundDomain_of_nilpotent
    {P : PuncturedComplexCurve} {r : ℕ} {V : FlatBundleOnPuncturedCurve P r}
    (E : LogarithmicExtension P V) (hnil : ∀ x : P.delta, IsNilpotent (E.residue x)) :
    E.HasResiduesIn lowerFundDomain := fun x μ hμ ↦ by
  rw [eigenvalue_eq_zero_of_isNilpotent (hnil x) hμ]
  exact ⟨0, zero_mem_lowerFundDomain, neg_zero⟩

private lemma isNilpotent_matrix_exp_sub_one_of_isNilpotent {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℂ} (ha : IsNilpotent A) :
    IsNilpotent (NormedSpace.exp A - 1) := by
  obtain ⟨m, hm⟩ := ha; refine ⟨m, ?_⟩
  have hexp : NormedSpace.exp A = ∑' n : ℕ, (Nat.factorial n : ℚ)⁻¹ • A ^ n :=
    congr_fun (NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix (Fin r) (Fin r) ℂ)) A
  have hsum : (∑' n : ℕ, (Nat.factorial n : ℚ)⁻¹ • A ^ n) =
      ∑ n ∈ Finset.range (m + 1), (Nat.factorial n : ℚ)⁻¹ • A ^ n := by
    refine tsum_eq_sum fun n hn ↦ ?_
    obtain ⟨d, rfl⟩ :=
      Nat.exists_eq_add_of_le (by simp only [Finset.mem_range, not_lt] at hn; omega)
    rw [add_assoc, pow_add, hm, zero_mul, smul_zero]
  rw [hexp, hsum, Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_smul, add_sub_cancel_right]
  have hfac : (∑ x ∈ Finset.range m, ((x + 1).factorial : ℚ)⁻¹ • A ^ (x + 1)) =
      A * ∑ x ∈ Finset.range m, ((x + 1).factorial : ℚ)⁻¹ • A ^ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ', Algebra.mul_smul_comm]
  have hcomm : Commute A (∑ x ∈ Finset.range m, ((x + 1).factorial : ℚ)⁻¹ • A ^ x) :=
    Commute.sum_right _ _ _ fun x _ ↦ (Commute.pow_right rfl x).smul_right _
  rw [hfac, hcomm.mul_pow, hm, zero_mul]

/-- Every rank-`r` locally free sheaf on a `Spec ℂ`-scheme has an `r`-dimensional `ℂ`-fiber at
every `ℂ`-point. -/
theorem nonempty_basis_complexFiber {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {r : ℕ}
    (E : FixedRank X r) (s : ComplexPoint X) :
    Nonempty (Module.Basis (Fin r) ℂ (ComplexFiber E.obj.obj s)) := by
  let E_s : FixedRank (Spec (.of ℂ)) r := (FixedRank.pullback s.hom).obj E
  have hobj : E_s.obj.obj = (Scheme.Modules.pullback s.hom).obj E.obj.obj := by
    rw [FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]
  let M : Type := ↑(AlgebraicGeometry.moduleSpecΓFunctor.obj E_s.obj.obj)
  have hfp := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ (R := CommRingCat.of ℂ) E_s.obj
  have : Module.Finite ℂ M := hfp.1
  have : Module.Flat ℂ M := @Module.Flat.of_projective ℂ M _ _ _ hfp.2
  have : specComplexPt.asIdeal.IsPrime := specComplexPt.isPrime
  have hrk : Module.finrank ℂ M = r := by
    have hrk1 : E_s.obj.rank specComplexPt = r := E_s.rank_apply specComplexPt
    have hrk2 : E_s.obj.rank specComplexPt = Module.rankAtStalk M specComplexPt :=
      FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk E_s.obj specComplexPt
    have hrk3 : Module.rankAtStalk M specComplexPt =
        Module.finrank (specComplexPt.asIdeal.ResidueField) (specComplexPt.asIdeal.Fiber M) :=
      Module.rankAtStalk_eq specComplexPt
    have hrk4 : Module.finrank (specComplexPt.asIdeal.ResidueField)
        (specComplexPt.asIdeal.Fiber M) = Module.finrank ℂ M := Module.finrank_baseChange
    omega
  let eM : M ≃ₗ[ℂ] ComplexFiber E.obj.obj s :=
    (AlgebraicGeometry.moduleSpecΓFunctor.mapIso (eqToIso hobj)).toLinearEquiv.trans
      (complexFiberLinearEquiv E.obj.obj s).symm
  exact ⟨(Module.finBasisOfFinrankEq ℂ M hrk).map eM⟩

theorem LogarithmicExtension.hasUnipotentMonodromy_of_nilpotent
    {P : PuncturedComplexCurve} {r : ℕ} {V : FlatBundleOnPuncturedCurve P r}
    (E : LogarithmicExtension P V) (hnil : ∀ x : P.delta, IsNilpotent (E.residue x)) :
    V.HasUnipotentMonodromy := by
  intro x
  obtain ⟨b⟩ := nonempty_basis_complexFiber E.extBundle (P.deltaPoint x)
  have hmatNil : IsNilpotent (LinearMap.toMatrix b b (E.residue x)) :=
    (hnil x).map (LinearMap.toMatrixAlgEquiv b).toRingHom
  let Tconj : Module.End ℂ (ComplexFiber E.extBundle.obj.obj (P.deltaPoint x)) :=
    (((E.nearbyIso x).trans (V.monodromy x)).trans (E.nearbyIso x).symm :
      ComplexFiber E.extBundle.obj.obj (P.deltaPoint x) →ₗ[ℂ]
        ComplexFiber E.extBundle.obj.obj (P.deltaPoint x))
  have hsubNil : IsNilpotent (LinearMap.toMatrix b b Tconj - 1) := by
    rw [E.monodromy_eq_exp_residue x b]
    exact isNilpotent_matrix_exp_sub_one_of_isNilpotent (hmatNil.smul _)
  obtain ⟨m, hm⟩ := hsubNil
  have hconjNil : (Tconj - 1) ^ m = 0 := by
    apply (LinearMap.toMatrixAlgEquiv b).injective
    rw [map_pow, map_zero, map_sub, map_one]; exact hm
  refine ⟨m, ?_⟩; ext v
  have hpow : ∀ k : ℕ,
      ((((V.monodromy x : ComplexFiber V.bundle.obj.obj V.basepoint →ₗ[ℂ]
          ComplexFiber V.bundle.obj.obj V.basepoint) :
          Module.End ℂ (ComplexFiber V.bundle.obj.obj V.basepoint)) - 1) ^ k) v =
        (E.nearbyIso x) (((Tconj - 1) ^ k) ((E.nearbyIso x).symm v)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      simp [Tconj, LinearMap.sub_apply]
  rw [hpow m, hconjNil, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end PuncturedCurveAndConnections

end PaperLib.AlgebraicGeometry.HodgeStructure

end
