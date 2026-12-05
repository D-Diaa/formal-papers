module

public import PaperLib.NumberTheory.Selmer.SingularSelmerPairing
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Localization.Rat
public import TauCeti.Algebra.Module.Torsion.Localization
public import TauCeti.RingTheory.DiscreteValuationRing.Basic

import PaperLib.RingTheory.DiscreteValuationRing.TorsionLength
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Kato's Explicit Reciprocity Law and Bloch–Kato Selmer Vanishing When `L(f, 1) ≠ 0`

This module formalizes Kato's explicit period–cotangent reciprocity law and deduces both the
vanishing of the rational Bloch–Kato Selmer space `H¹_f(ℚ, V_f) = 0` (together with the vanishing
of the rationalized integral Selmer module `K ⊗[𝒪] H¹_f(ℚ, T_f) = 0`) and the finiteness and
explicit uniformizer-power annihilation of the `p`-primary discrete Bloch–Kato Selmer module
`Sel(ℚ, W_f)` whenever the central or critical complex `L`-value `L(f, 1)` is nonzero, following
K. Kato (*p-adic Hodge theory and values of zeta functions of modular forms*, *Astérisque*,
vol. 295, Société Mathématique de France, 2004, Theorem 14.2) and K. Rubin (*Euler Systems*,
Annals of Mathematics Studies, vol. 147, Princeton University Press, 2000, Theorem 3.5.4).

## Main declarations

* `NumberTheory.Selmer.cotangentEvalMap`, `NumberTheory.Selmer.cotangentEvalEquiv`,
  `NumberTheory.Selmer.algebraicLValue`,
  `NumberTheory.Selmer.period_and_algebraicLValue_ne_zero_of_lValue_ne_zero`,
  `NumberTheory.Selmer.expDual_ne_zero_of_lValue_ne_zero`,
  `NumberTheory.Selmer.span_expDual_eq_top_of_lValue_ne_zero`: de Rham cotangent evaluation,
  algebraic `L`-ratio, period transfer from `L(f, 1) ≠ 0`, and spanning of the one-dimensional
  `p`-adic tangent space by `exp*(∂_p(loc_p(z_{f,1})))`.
* `NumberTheory.Selmer.restrictScalarsSelmerStructure`,
  `NumberTheory.Selmer.integralBlochKatoStructure`,
  `NumberTheory.Selmer.discreteBlochKatoStructure`,
  `NumberTheory.Selmer.integralToRationalSelmerMap`,
  `NumberTheory.Selmer.rationalToDiscreteSelmerMap`,
  `NumberTheory.Selmer.eq_bot_of_subspace_le_noetherian_submodule_dvr`,
  `NumberTheory.Selmer.isTorsion_integralSelmer_of_rationalSelmer_eq_bot`,
  `NumberTheory.Selmer.subsingleton_tensorProduct_integralSelmer_of_rationalSelmer_eq_bot`:
  Bloch–Kato lattice propagation across `0 → T_f → V_f → W_f → 0`, Noetherian DVR divisibility
  vanishing of `K`-subspaces inside finitely generated `𝒪`-submodules, and `K ⊗[𝒪] H¹_f(T_f) = 0`.
* `NumberTheory.Selmer.locDual_at_p_eq_zero_of_lValue_ne_zero`,
  `NumberTheory.Selmer.rational_selmer_eq_strictify_at_p_of_lValue_ne_zero`,
  `NumberTheory.Selmer.blochKato_rational_selmer_eq_bot_of_lValue_ne_zero`,
  `NumberTheory.Selmer.blochKato_rational_selmer_subsingleton_of_lValue_ne_zero`: Kato's rational
  Bloch–Kato Selmer vanishing theorem `H¹_f(ℚ, V_f) = 0` when `L(f, 1) ≠ 0`.
* `NumberTheory.Selmer.discrete_selmer_annihilated_by_pow_of_lValue_ne_zero`,
  `NumberTheory.Selmer.discrete_selmer_finite_and_card_dvd_of_lValue_ne_zero`,
  `NumberTheory.Selmer.discrete_selmer_eq_bot_of_isUnit_lValue`,
  `NumberTheory.Selmer.kato_bloch_kato_tower_vanishing_of_lValue_ne_zero`: `p`-primary discrete
  Selmer finiteness, `ϖ^(v_p(L^alg) + c)`-annihilation, unit-valuation integral Selmer triviality,
  and unified `T_f → V_f → W_f` tower vanishing.
* `NumberTheory.Selmer.threeLocalDvr`, `NumberTheory.Selmer.fiveLocalDvr`,
  `NumberTheory.Selmer.exists_threeLocal_dvr_nontrivial_selmer_and_rational_vanishing`,
  `NumberTheory.Selmer.exists_fiveLocal_dvr_unit_lValue_integral_and_rational_vanishing`,
  `NumberTheory.Selmer.exists_rank_one_blochKato_selmer_when_lValue_eq_zero`: two concrete
  non-degenerate DVR realizations over `ℤ_{(3)}` and `ℤ_{(5)}` with nonzero complex periods in `ℂ`,
  and a rank-one sharpness counterexample when `L(f, 1) = 0`.
-/

@[expose] public section

open NumberTheory TensorProduct

namespace NumberTheory.Selmer

/-! ### 1. Abstract Cotangent Pairing, Period Factorization, and Non-Vanishing -/

section CotangentEvaluation

variable {K Vtan Dcot : Type*} [Field K]
  [AddCommGroup Vtan] [Module K Vtan]
  [AddCommGroup Dcot] [Module K Dcot]

/-- Evaluation functional `Vtan →ₗ[K] K` sending `v : Vtan` to the bilinear pairing `BdR v ωf`
against a fixed element `ωf : Dcot`. -/
def cotangentEvalMap (BdR : Vtan →ₗ[K] Dcot →ₗ[K] K) (ωf : Dcot) : Vtan →ₗ[K] K :=
  BdR.flip ωf

/-- Evaluating `cotangentEvalMap BdR ωf` on `v : Vtan` returns `BdR v ωf`. -/
@[scoped simp, scoped grind =]
theorem cotangentEvalMap_apply (BdR : Vtan →ₗ[K] Dcot →ₗ[K] K) (ωf : Dcot) (v : Vtan) :
    cotangentEvalMap BdR ωf v = BdR v ωf :=
  rfl

/-- If `BdR` is left-separating and `Dcot` is spanned over `K` by `ωf`, then
`cotangentEvalMap BdR ωf` is injective. -/
theorem cotangentEvalMap_injective {BdR : Vtan →ₗ[K] Dcot →ₗ[K] K} {ωf : Dcot}
    (hsep : BdR.SeparatingLeft) (hspan : Submodule.span K {ωf} = ⊤) :
    Function.Injective (cotangentEvalMap BdR ωf) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, cotangentEvalMap_apply] at hv
  refine hsep v fun u ↦ ?_
  have hu : u ∈ Submodule.span K {ωf} := hspan ▸ Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  rw [map_smul, hv, smul_zero]

/-- Linear isomorphism `Vtan ≃ₗ[K] K` induced by a left-separating pairing `BdR`, a spanning
element `ωf : Dcot`, and a vector `v₀ : Vtan` with `BdR v₀ ωf ≠ 0`. -/
noncomputable def cotangentEvalEquiv {BdR : Vtan →ₗ[K] Dcot →ₗ[K] K} {ωf : Dcot}
    (hsep : BdR.SeparatingLeft) (hspan : Submodule.span K {ωf} = ⊤)
    {v₀ : Vtan} (hv₀ : BdR v₀ ωf ≠ 0) : Vtan ≃ₗ[K] K :=
  LinearEquiv.ofBijective (cotangentEvalMap BdR ωf)
    ⟨cotangentEvalMap_injective hsep hspan, fun a ↦
      ⟨(a * (BdR v₀ ωf)⁻¹) • v₀, by
        rw [map_smul, cotangentEvalMap_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀,
          mul_one]⟩⟩

/-- Evaluating `cotangentEvalEquiv` on `v : Vtan` returns `BdR v ωf`. -/
@[scoped simp, scoped grind =]
theorem cotangentEvalEquiv_apply {BdR : Vtan →ₗ[K] Dcot →ₗ[K] K} {ωf : Dcot}
    (hsep : BdR.SeparatingLeft) (hspan : Submodule.span K {ωf} = ⊤)
    {v₀ : Vtan} (hv₀ : BdR v₀ ωf ≠ 0) (v : Vtan) :
    cotangentEvalEquiv hsep hspan hv₀ v = BdR v ωf :=
  rfl

end CotangentEvaluation

section AlgebraicLValueAndPeriodTransfer

variable {K V HglobV Vtan Dcot : Type*} {HlocV : V → Type*} [Field K]
  [AddCommGroup HglobV] [Module K HglobV]
  [AddCommGroup Vtan] [Module K Vtan]
  [AddCommGroup Dcot] [Module K Dcot]
  [∀ v, AddCommGroup (HlocV v)] [∀ v, Module K (HlocV v)]

/-- The scalar `BdR (expDualK (singularResidueProj FV p (locV p z))) ωf ∈ K` attached to
`z : HglobV` via an abstract quotient map `expDualK` at `p` and bilinear pairing `BdR`. -/
def algebraicLValue (locV : ∀ v : V, HglobV →ₗ[K] HlocV v)
    (FV : LinearSelmerStructure K HlocV) (p : V)
    (expDualK : (HlocV p ⧸ FV.localCond p) →ₗ[K] Vtan)
    (BdR : Vtan →ₗ[K] Dcot →ₗ[K] K) (ωf : Dcot) (z : HglobV) : K :=
  BdR (expDualK (singularResidueProj FV p (locV p z))) ωf

/-- Expressing `algebraicLValue` via `cotangentEvalMap BdR ωf`. -/
theorem algebraicLValue_def (locV : ∀ v : V, HglobV →ₗ[K] HlocV v)
    (FV : LinearSelmerStructure K HlocV) (p : V)
    (expDualK : (HlocV p ⧸ FV.localCond p) →ₗ[K] Vtan)
    (BdR : Vtan →ₗ[K] Dcot →ₗ[K] K) (ωf : Dcot) (z : HglobV) :
    algebraicLValue locV FV p expDualK BdR ωf z =
      cotangentEvalMap BdR ωf (expDualK (singularResidueProj FV p (locV p z))) :=
  rfl

/-- If `Lf = Ωf * algebraMap K C (algebraicLValue locV FV p expDualK BdR ωf zf)` in a field
`K`-algebra `C` and `Lf ≠ 0`, then both `Ωf ≠ 0` and `algebraicLValue ... zf ≠ 0`. -/
theorem period_and_algebraicLValue_ne_zero_of_lValue_ne_zero
    {C : Type*} [Field C] [Algebra K C]
    {locV : ∀ v : V, HglobV →ₗ[K] HlocV v}
    {FV : LinearSelmerStructure K HlocV} {p : V}
    {expDualK : (HlocV p ⧸ FV.localCond p) →ₗ[K] Vtan}
    {BdR : Vtan →ₗ[K] Dcot →ₗ[K] K} {ωf : Dcot} {zf : HglobV}
    {Lf Ωf : C}
    (hlf : Lf = Ωf * algebraMap K C (algebraicLValue locV FV p expDualK BdR ωf zf))
    (hne : Lf ≠ 0) :
    Ωf ≠ 0 ∧ algebraicLValue locV FV p expDualK BdR ωf zf ≠ 0 := by
  refine ⟨fun hΩ ↦ hne ?_, fun halg ↦ hne ?_⟩
  · rw [hlf, hΩ, zero_mul]
  · rw [hlf, halg, map_zero, mul_zero]

/-- Under the assumed factorization `hlf` with `Lf ≠ 0`, the image
`expDualK (singularResidueProj FV p (locV p zf))` is nonzero in `Vtan`. -/
theorem expDual_ne_zero_of_lValue_ne_zero
    {C : Type*} [Field C] [Algebra K C]
    {locV : ∀ v : V, HglobV →ₗ[K] HlocV v}
    {FV : LinearSelmerStructure K HlocV} {p : V}
    {expDualK : (HlocV p ⧸ FV.localCond p) →ₗ[K] Vtan}
    {BdR : Vtan →ₗ[K] Dcot →ₗ[K] K} {ωf : Dcot} {zf : HglobV}
    {Lf Ωf : C}
    (hlf : Lf = Ωf * algebraMap K C (algebraicLValue locV FV p expDualK BdR ωf zf))
    (hne : Lf ≠ 0) :
    expDualK (singularResidueProj FV p (locV p zf)) ≠ 0 := by
  intro hexp0
  have halg := (period_and_algebraicLValue_ne_zero_of_lValue_ne_zero hlf hne).2
  apply halg
  rw [algebraicLValue_def, hexp0, map_zero]

/-- Under the assumed factorization `hlf` with `Lf ≠ 0`, the singular residue
`singularResidueProj FV p (locV p zf)` is nonzero (so `locV p zf ∉ FV.localCond p`). -/
theorem singularResidue_ne_zero_of_lValue_ne_zero
    {C : Type*} [Field C] [Algebra K C]
    {locV : ∀ v : V, HglobV →ₗ[K] HlocV v}
    {FV : LinearSelmerStructure K HlocV} {p : V}
    {expDualK : (HlocV p ⧸ FV.localCond p) →ₗ[K] Vtan}
    {BdR : Vtan →ₗ[K] Dcot →ₗ[K] K} {ωf : Dcot} {zf : HglobV}
    {Lf Ωf : C}
    (hlf : Lf = Ωf * algebraMap K C (algebraicLValue locV FV p expDualK BdR ωf zf))
    (hne : Lf ≠ 0) :
    singularResidueProj FV p (locV p zf) ≠ 0 := by
  intro hres0
  apply expDual_ne_zero_of_lValue_ne_zero hlf hne
  rw [hres0, map_zero]

/-- When `BdR` is left-separating, `Dcot` is spanned by `ωf`, and `hlf` holds with `Lf ≠ 0`, the
image `expDualK (singularResidueProj FV p (locV p zf))` spans `Vtan` over `K`. -/
theorem span_expDual_eq_top_of_lValue_ne_zero
    {C : Type*} [Field C] [Algebra K C]
    {locV : ∀ v : V, HglobV →ₗ[K] HlocV v}
    {FV : LinearSelmerStructure K HlocV} {p : V}
    {expDualK : (HlocV p ⧸ FV.localCond p) →ₗ[K] Vtan}
    {BdR : Vtan →ₗ[K] Dcot →ₗ[K] K} {ωf : Dcot}
    (hsep : BdR.SeparatingLeft) (hspan : Submodule.span K {ωf} = ⊤)
    {zf : HglobV} {Lf Ωf : C}
    (hlf : Lf = Ωf * algebraMap K C (algebraicLValue locV FV p expDualK BdR ωf zf))
    (hne : Lf ≠ 0) :
    Submodule.span K {expDualK (singularResidueProj FV p (locV p zf))} = ⊤ := by
  rw [eq_top_iff]
  intro v _
  let w₀ := expDualK (singularResidueProj FV p (locV p zf))
  have hc₀ : cotangentEvalMap BdR ωf w₀ ≠ 0 :=
    (period_and_algebraicLValue_ne_zero_of_lValue_ne_zero hlf hne).2
  have hinj := cotangentEvalMap_injective hsep hspan
  have hv_eq : v = (cotangentEvalMap BdR ωf v * (cotangentEvalMap BdR ωf w₀)⁻¹) • w₀ := by
    apply hinj
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc₀, mul_one]
  rw [hv_eq, Submodule.mem_span_singleton]
  exact ⟨_, rfl⟩

end AlgebraicLValueAndPeriodTransfer

/-! ### 2. Lattice Propagation Along `HglobT → HglobV → HglobW` and DVR Vanishing -/

section BlochKatoLatticePropagation

section StructuresAndMaps

variable {𝒪 K V : Type*} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  {HlocT HlocV HlocW : V → Type*}
  [∀ v, AddCommGroup (HlocT v)] [∀ v, Module 𝒪 (HlocT v)]
  [∀ v, AddCommGroup (HlocV v)] [∀ v, Module K (HlocV v)] [∀ v, Module 𝒪 (HlocV v)]
  [∀ v, IsScalarTower 𝒪 K (HlocV v)]
  [∀ v, AddCommGroup (HlocW v)] [∀ v, Module 𝒪 (HlocW v)]

variable (𝒪) in
/-- Restriction of scalars of a `K`-linear Selmer structure `FV` to an `𝒪`-linear Selmer structure
on the same family of local cohomology spaces. -/
def restrictScalarsSelmerStructure (FV : LinearSelmerStructure K HlocV) :
    LinearSelmerStructure 𝒪 HlocV where
  localCond v := (FV.localCond v).restrictScalars 𝒪

/-- Local condition of `restrictScalarsSelmerStructure 𝒪 FV` at `v`. -/
@[scoped simp, scoped grind =]
theorem restrictScalarsSelmerStructure_localCond (FV : LinearSelmerStructure K HlocV) (v : V) :
    (restrictScalarsSelmerStructure 𝒪 FV).localCond v = (FV.localCond v).restrictScalars 𝒪 :=
  rfl

/-- Membership in the `𝒪`-restricted global Selmer module coincides with membership in the
`K`-linear Selmer space `selmerModule locV FV`. -/
theorem mem_selmerModule_restrictScalars_iff {HglobV : Type*} [AddCommGroup HglobV]
    [Module K HglobV] [Module 𝒪 HglobV] [IsScalarTower 𝒪 K HglobV]
    (locV : ∀ v : V, HglobV →ₗ[K] HlocV v) (FV : LinearSelmerStructure K HlocV) (x : HglobV) :
    x ∈ selmerModule (fun v ↦ (locV v).restrictScalars 𝒪) (restrictScalarsSelmerStructure 𝒪 FV) ↔
      x ∈ selmerModule locV FV := by
  simp [mem_selmerModule_iff]

/-- The integral Bloch–Kato Selmer structure `F_T(v) := ι_{loc,v}⁻¹(F_V(v))` pulled back from a
rational Bloch–Kato Selmer structure `FV` along `ιLoc`. -/
def integralBlochKatoStructure (ιLoc : ∀ v : V, HlocT v →ₗ[𝒪] HlocV v)
    (FV : LinearSelmerStructure K HlocV) : LinearSelmerStructure 𝒪 HlocT where
  localCond v := ((FV.localCond v).restrictScalars 𝒪).comap (ιLoc v)

/-- Membership in the local integral Bloch–Kato condition at `v`. -/
@[scoped simp, scoped grind =]
theorem mem_integralBlochKatoStructure_localCond_iff (ιLoc : ∀ v : V, HlocT v →ₗ[𝒪] HlocV v)
    (FV : LinearSelmerStructure K HlocV) (v : V) (x : HlocT v) :
    x ∈ (integralBlochKatoStructure ιLoc FV).localCond v ↔ ιLoc v x ∈ FV.localCond v :=
  Iff.rfl

/-- The discrete Bloch–Kato Selmer structure `F_W(v) := π_{loc,v}(F_V(v))` pushed forward from a
rational Bloch–Kato Selmer structure `FV` along `πLoc`. -/
def discreteBlochKatoStructure (πLoc : ∀ v : V, HlocV v →ₗ[𝒪] HlocW v)
    (FV : LinearSelmerStructure K HlocV) : LinearSelmerStructure 𝒪 HlocW where
  localCond v := ((FV.localCond v).restrictScalars 𝒪).map (πLoc v)

/-- Membership in the local discrete Bloch–Kato condition at `v`. -/
@[scoped simp, scoped grind =]
theorem mem_discreteBlochKatoStructure_localCond_iff (πLoc : ∀ v : V, HlocV v →ₗ[𝒪] HlocW v)
    (FV : LinearSelmerStructure K HlocV) (v : V) (y : HlocW v) :
    y ∈ (discreteBlochKatoStructure πLoc FV).localCond v ↔
      ∃ x ∈ FV.localCond v, πLoc v x = y :=
  Submodule.mem_map

/-- Canonical `𝒪`-linear map from the pullback Selmer module on `HglobT` to the `𝒪`-restricted
Selmer module on `HglobV`, induced by `ιGlob` intertwining `locT` and `locV`. -/
def integralToRationalSelmerMap {HglobT HglobV : Type*}
    [AddCommGroup HglobT] [Module 𝒪 HglobT]
    [AddCommGroup HglobV] [Module K HglobV] [Module 𝒪 HglobV] [IsScalarTower 𝒪 K HglobV]
    (locT : ∀ v : V, HglobT →ₗ[𝒪] HlocT v) (locV : ∀ v : V, HglobV →ₗ[K] HlocV v)
    (ιLoc : ∀ v : V, HlocT v →ₗ[𝒪] HlocV v) (ιGlob : HglobT →ₗ[𝒪] HglobV)
    (hcomm : ∀ (v : V) (t : HglobT), ιLoc v (locT v t) = locV v (ιGlob t))
    (FV : LinearSelmerStructure K HlocV) :
    selmerModule locT (integralBlochKatoStructure ιLoc FV) →ₗ[𝒪]
      selmerModule (fun v ↦ (locV v).restrictScalars 𝒪) (restrictScalarsSelmerStructure 𝒪 FV) :=
  (ιGlob.comp (selmerModule locT (integralBlochKatoStructure ιLoc FV)).subtype).codRestrict
    (selmerModule (fun v ↦ (locV v).restrictScalars 𝒪) (restrictScalarsSelmerStructure 𝒪 FV))
    (fun t ↦ by
      rw [mem_selmerModule_restrictScalars_iff, mem_selmerModule_iff]
      intro v
      have ht := mem_selmerModule_iff.mp t.2 v
      rw [mem_integralBlochKatoStructure_localCond_iff] at ht
      change locV v (ιGlob t.1) ∈ FV.localCond v
      rwa [← hcomm v t.1])

/-- Underlying value of `integralToRationalSelmerMap` in `HglobV`. -/
@[scoped simp, scoped grind =]
theorem coe_integralToRationalSelmerMap_apply {HglobT HglobV : Type*}
    [AddCommGroup HglobT] [Module 𝒪 HglobT]
    [AddCommGroup HglobV] [Module K HglobV] [Module 𝒪 HglobV] [IsScalarTower 𝒪 K HglobV]
    (locT : ∀ v : V, HglobT →ₗ[𝒪] HlocT v) (locV : ∀ v : V, HglobV →ₗ[K] HlocV v)
    (ιLoc : ∀ v : V, HlocT v →ₗ[𝒪] HlocV v) (ιGlob : HglobT →ₗ[𝒪] HglobV)
    (hcomm : ∀ (v : V) (t : HglobT), ιLoc v (locT v t) = locV v (ιGlob t))
    (FV : LinearSelmerStructure K HlocV)
    (t : selmerModule locT (integralBlochKatoStructure ιLoc FV)) :
    (integralToRationalSelmerMap locT locV ιLoc ιGlob hcomm FV t : HglobV) = ιGlob t.1 :=
  rfl

/-- Canonical `𝒪`-linear map from the `𝒪`-restricted Selmer module on `HglobV` to the pushforward
Selmer module on `HglobW`, induced by `πGlob` intertwining `locV` and `locW`. -/
def rationalToDiscreteSelmerMap {HglobV HglobW : Type*}
    [AddCommGroup HglobV] [Module K HglobV] [Module 𝒪 HglobV] [IsScalarTower 𝒪 K HglobV]
    [AddCommGroup HglobW] [Module 𝒪 HglobW]
    (locV : ∀ v : V, HglobV →ₗ[K] HlocV v) (locW : ∀ v : V, HglobW →ₗ[𝒪] HlocW v)
    (πLoc : ∀ v : V, HlocV v →ₗ[𝒪] HlocW v) (πGlob : HglobV →ₗ[𝒪] HglobW)
    (hcomm : ∀ (v : V) (x : HglobV), πLoc v (locV v x) = locW v (πGlob x))
    (FV : LinearSelmerStructure K HlocV) :
    selmerModule (fun v ↦ (locV v).restrictScalars 𝒪) (restrictScalarsSelmerStructure 𝒪 FV) →ₗ[𝒪]
      selmerModule locW (discreteBlochKatoStructure πLoc FV) :=
  (πGlob.comp (selmerModule (fun v ↦ (locV v).restrictScalars 𝒪)
    (restrictScalarsSelmerStructure 𝒪 FV)).subtype).codRestrict
    (selmerModule locW (discreteBlochKatoStructure πLoc FV))
    (fun x ↦ by
      rw [mem_selmerModule_iff]
      intro v
      rw [mem_discreteBlochKatoStructure_localCond_iff]
      exact ⟨locV v x.1,
        mem_selmerModule_iff.mp ((mem_selmerModule_restrictScalars_iff locV FV x.1).mp x.2) v,
        hcomm v x.1⟩)

/-- Underlying value of `rationalToDiscreteSelmerMap` in `HglobW`. -/
@[scoped simp, scoped grind =]
theorem coe_rationalToDiscreteSelmerMap_apply {HglobV HglobW : Type*}
    [AddCommGroup HglobV] [Module K HglobV] [Module 𝒪 HglobV] [IsScalarTower 𝒪 K HglobV]
    [AddCommGroup HglobW] [Module 𝒪 HglobW]
    (locV : ∀ v : V, HglobV →ₗ[K] HlocV v) (locW : ∀ v : V, HglobW →ₗ[𝒪] HlocW v)
    (πLoc : ∀ v : V, HlocV v →ₗ[𝒪] HlocW v) (πGlob : HglobV →ₗ[𝒪] HglobW)
    (hcomm : ∀ (v : V) (x : HglobV), πLoc v (locV v x) = locW v (πGlob x))
    (FV : LinearSelmerStructure K HlocV)
    (x : selmerModule (fun v ↦ (locV v).restrictScalars 𝒪)
      (restrictScalarsSelmerStructure 𝒪 FV)) :
    (rationalToDiscreteSelmerMap locV locW πLoc πGlob hcomm FV x : HglobW) = πGlob x.1 :=
  rfl

/-- **Annihilation of divisible rational Selmer images**: if `K = Frac(𝒪)` and a nonzero element
`a ∈ 𝒪` annihilates `selmerModule locW (discreteBlochKatoStructure πLoc FV)`, then
`rationalToDiscreteSelmerMap` vanishes (`πGlob x = 0` for all `x ∈ selmerModule locV FV`). -/
theorem rationalToDiscreteSelmerMap_eq_zero_of_annihilated [IsFractionRing 𝒪 K]
    {HglobV HglobW : Type*}
    [AddCommGroup HglobV] [Module K HglobV] [Module 𝒪 HglobV] [IsScalarTower 𝒪 K HglobV]
    [AddCommGroup HglobW] [Module 𝒪 HglobW]
    {locV : ∀ v : V, HglobV →ₗ[K] HlocV v} {locW : ∀ v : V, HglobW →ₗ[𝒪] HlocW v}
    {πLoc : ∀ v : V, HlocV v →ₗ[𝒪] HlocW v} {πGlob : HglobV →ₗ[𝒪] HglobW}
    (hcomm : ∀ (v : V) (x : HglobV), πLoc v (locV v x) = locW v (πGlob x))
    {FV : LinearSelmerStructure K HlocV}
    {a : 𝒪} (ha : a ≠ 0)
    (hann : ∀ w ∈ selmerModule locW (discreteBlochKatoStructure πLoc FV), a • w = 0)
    {x : HglobV} (hx : x ∈ selmerModule locV FV) :
    πGlob x = 0 := by
  have haK : algebraMap 𝒪 K a ≠ 0 := fun h0 ↦
    ha (IsFractionRing.injective 𝒪 K (h0.trans (map_zero _).symm))
  let y : HglobV := (algebraMap 𝒪 K a)⁻¹ • x
  have hy_mem : y ∈ selmerModule (fun v ↦ (locV v).restrictScalars 𝒪)
      (restrictScalarsSelmerStructure 𝒪 FV) := by
    rw [mem_selmerModule_restrictScalars_iff]
    exact (selmerModule locV FV).smul_mem _ hx
  have hxy : a • y = x := by
    rw [← algebraMap_smul K a y, smul_smul, mul_inv_cancel₀ haK, one_smul]
  let img := rationalToDiscreteSelmerMap locV locW πLoc πGlob hcomm FV ⟨y, hy_mem⟩
  have himg := hann img.1 img.2
  rw [coe_rationalToDiscreteSelmerMap_apply, ← map_smul, hxy] at himg
  exact himg

end StructuresAndMaps

/-- **Noetherian DVR divisibility vanishing**: over a discrete valuation ring `𝒪` with fraction
field `K`, any `K`-subspace `U ≤ M` contained in a finitely generated `𝒪`-submodule `N ≤ M` is
trivial (`U = ⊥`). -/
theorem eq_bot_of_subspace_le_noetherian_submodule_dvr
    {𝒪 K M : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    [AddCommGroup M] [Module K M] [Module 𝒪 M] [IsScalarTower 𝒪 K M]
    (U : Submodule K M) {N : Submodule 𝒪 M} (hN : N.FG)
    (hUN : U.restrictScalars 𝒪 ≤ N) :
    U = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have hϖK : algebraMap 𝒪 K ϖ ≠ 0 := fun h0 ↦
    hϖ.ne_zero (IsFractionRing.injective 𝒪 K (h0.trans (map_zero _).symm))
  let y : ℕ → N := fun n ↦
    ⟨((algebraMap 𝒪 K ϖ)⁻¹ ^ n) • x, hUN (U.smul_mem _ hx)⟩
  have hy_step : ∀ n : ℕ, ϖ • y (n + 1) = y n := by
    intro n
    apply Subtype.ext
    change ϖ • (((algebraMap 𝒪 K ϖ)⁻¹ ^ (n + 1)) • x) = ((algebraMap 𝒪 K ϖ)⁻¹ ^ n) • x
    rw [← algebraMap_smul K ϖ, smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hϖK, one_mul]
  let chain : ℕ →o Submodule 𝒪 N :=
    { toFun := fun n ↦ Submodule.span 𝒪 {y n}
      monotone' := monotone_nat_of_le_succ fun n ↦ by
        rw [Submodule.span_singleton_le_iff_mem, ← hy_step n]
        exact Submodule.smul_mem _ ϖ (Submodule.mem_span_singleton_self _) }
  have hnoeth : IsNoetherian 𝒪 N := isNoetherian_of_fg_of_noetherian N hN
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr hnoeth) chain
  have hmem : y (n + 1) ∈ Submodule.span 𝒪 {y n} := by
    change y (n + 1) ∈ chain n
    rw [hn (n + 1) (Nat.le_succ n)]
    exact Submodule.mem_span_singleton_self (y (n + 1))
  rcases Submodule.mem_span_singleton.mp hmem with ⟨r, hr⟩
  have hrM : r • (y n).1 = (y (n + 1)).1 := congrArg Subtype.val hr
  have hy_val : ϖ • (y (n + 1)).1 = (y n).1 := congrArg Subtype.val (hy_step n)
  have hfix : (r * ϖ) • (y (n + 1)).1 = (y (n + 1)).1 := by
    rw [mul_smul, hy_val, hrM]
  have hy_ne : (y (n + 1)).1 ≠ 0 := by
    intro hy0
    apply hx0
    have hpow : ((algebraMap 𝒪 K ϖ) ^ (n + 1)) • (y (n + 1)).1 = x := by
      change ((algebraMap 𝒪 K ϖ) ^ (n + 1)) • (((algebraMap 𝒪 K ϖ)⁻¹ ^ (n + 1)) • x) = x
      rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hϖK, one_pow, one_smul]
    rw [hy0, smul_zero] at hpow
    exact hpow.symm
  have hkill : algebraMap 𝒪 K (1 - r * ϖ) • (y (n + 1)).1 = 0 := by
    rw [algebraMap_smul, sub_smul, one_smul, hfix, sub_self]
  have hscalar0 : algebraMap 𝒪 K (1 - r * ϖ) = 0 :=
    (smul_eq_zero.mp hkill).resolve_right hy_ne
  have hr1 : 1 - r * ϖ = 0 :=
    IsFractionRing.injective 𝒪 K (hscalar0.trans (map_zero _).symm)
  have hmul1 : ϖ * r = 1 := by
    rw [mul_comm]
    exact (sub_eq_zero.mp hr1).symm
  exact hϖ.not_isUnit ⟨⟨ϖ, r, hmul1, mul_comm ϖ r ▸ hmul1⟩, rfl⟩

/-- When `selmerModule locV FV = ⊥` and `ker ιGlob` is `𝒪`-torsion, the integral Bloch–Kato Selmer
module `selmerModule locT (integralBlochKatoStructure ιLoc FV)` is `𝒪`-torsion. -/
theorem isTorsion_integralSelmer_of_rationalSelmer_eq_bot
    {𝒪 K V HglobT HglobV : Type*} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
    {HlocT HlocV : V → Type*}
    [AddCommGroup HglobT] [Module 𝒪 HglobT]
    [AddCommGroup HglobV] [Module K HglobV] [Module 𝒪 HglobV] [IsScalarTower 𝒪 K HglobV]
    [∀ v, AddCommGroup (HlocT v)] [∀ v, Module 𝒪 (HlocT v)]
    [∀ v, AddCommGroup (HlocV v)] [∀ v, Module K (HlocV v)] [∀ v, Module 𝒪 (HlocV v)]
    [∀ v, IsScalarTower 𝒪 K (HlocV v)]
    {locT : ∀ v : V, HglobT →ₗ[𝒪] HlocT v} {locV : ∀ v : V, HglobV →ₗ[K] HlocV v}
    {ιLoc : ∀ v : V, HlocT v →ₗ[𝒪] HlocV v} {ιGlob : HglobT →ₗ[𝒪] HglobV}
    (hcomm : ∀ (v : V) (t : HglobT), ιLoc v (locT v t) = locV v (ιGlob t))
    {FV : LinearSelmerStructure K HlocV}
    (hker : Module.IsTorsion 𝒪 (LinearMap.ker ιGlob))
    (hbot : selmerModule locV FV = ⊥) :
    Module.IsTorsion 𝒪 (selmerModule locT (integralBlochKatoStructure ιLoc FV)) := by
  intro t
  have hmemV : ιGlob t.1 ∈ selmerModule locV FV := by
    rw [← mem_selmerModule_restrictScalars_iff (𝒪 := 𝒪)]
    exact (integralToRationalSelmerMap locT locV ιLoc ιGlob hcomm FV t).2
  rw [hbot, Submodule.mem_bot] at hmemV
  obtain ⟨c, hc⟩ := @hker ⟨t.1, hmemV⟩
  exact ⟨c, Subtype.ext (by simpa [Submonoid.smul_def] using congrArg Subtype.val hc)⟩

/-- Tensoring the pullback Selmer module on `HglobT` with `K = Frac(𝒪)` yields a `Subsingleton`
whenever `selmerModule locV FV = ⊥` and `LinearMap.ker ιGlob` is `𝒪`-torsion. -/
theorem subsingleton_tensorProduct_integralSelmer_of_rationalSelmer_eq_bot
    {𝒪 K V HglobT HglobV : Type*} [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {HlocT HlocV : V → Type*}
    [AddCommGroup HglobT] [Module 𝒪 HglobT]
    [AddCommGroup HglobV] [Module K HglobV] [Module 𝒪 HglobV] [IsScalarTower 𝒪 K HglobV]
    [∀ v, AddCommGroup (HlocT v)] [∀ v, Module 𝒪 (HlocT v)]
    [∀ v, AddCommGroup (HlocV v)] [∀ v, Module K (HlocV v)] [∀ v, Module 𝒪 (HlocV v)]
    [∀ v, IsScalarTower 𝒪 K (HlocV v)]
    {locT : ∀ v : V, HglobT →ₗ[𝒪] HlocT v} {locV : ∀ v : V, HglobV →ₗ[K] HlocV v}
    {ιLoc : ∀ v : V, HlocT v →ₗ[𝒪] HlocV v} {ιGlob : HglobT →ₗ[𝒪] HglobV}
    (hcomm : ∀ (v : V) (t : HglobT), ιLoc v (locT v t) = locV v (ιGlob t))
    {FV : LinearSelmerStructure K HlocV}
    (hker : Module.IsTorsion 𝒪 (LinearMap.ker ιGlob))
    (hbot : selmerModule locV FV = ⊥) :
    Subsingleton (K ⊗[𝒪] selmerModule locT (integralBlochKatoStructure ιLoc FV)) :=
  (TauCeti.Module.isTorsion_iff_subsingleton_tensorProduct K).mp
    (isTorsion_integralSelmer_of_rationalSelmer_eq_bot hcomm hker hbot)

end BlochKatoLatticePropagation

/-! ### 3. Abstract Rational Selmer Vanishing Under Non-Vanishing Factorization -/

section RationalBlochKatoVanishing

variable {K C V HglobV HglobDualV Vtan Dcot : Type*} {HlocV HlocDualV : V → Type*}
  [Field K] [Field C] [Algebra K C]
  [AddCommGroup HglobV] [Module K HglobV]
  [AddCommGroup HglobDualV] [Module K HglobDualV]
  [AddCommGroup Vtan] [Module K Vtan]
  [AddCommGroup Dcot] [Module K Dcot]
  [∀ v, AddCommGroup (HlocV v)] [∀ v, Module K (HlocV v)]
  [∀ v, AddCommGroup (HlocDualV v)] [∀ v, Module K (HlocDualV v)]

/-- Under global reciprocity, mutual orthogonality, and the assumed factorization `hlf` with
`Lf ≠ 0`, every `s ∈ selmerModule locDualV GV` satisfies `locDualV p s = 0`. -/
theorem locDual_at_p_eq_zero_of_lValue_ne_zero
    {BK : ∀ v : V, HlocV v →ₗ[K] HlocDualV v →ₗ[K] K}
    {locV : ∀ v : V, HglobV →ₗ[K] HlocV v}
    {locDualV : ∀ v : V, HglobDualV →ₗ[K] HlocDualV v}
    (hrec : SatisfiesGlobalReciprocity BK locV locDualV)
    {FV : LinearSelmerStructure K HlocV} {GV : LinearSelmerStructure K HlocDualV}
    (horth : AreMutuallyOrthogonalSelmer BK FV GV)
    {p : V} {expDualK : (HlocV p ⧸ FV.localCond p) →ₗ[K] Vtan}
    {BdR : Vtan →ₗ[K] Dcot →ₗ[K] K} {ωf : Dcot}
    (hsep_dR : BdR.SeparatingLeft) (hspan_cot : Submodule.span K {ωf} = ⊤)
    {Ptan : Vtan →ₗ[K] GV.localCond p →ₗ[K] K}
    (hPtan_sep : Ptan.SeparatingRight)
    (hfactor : ∀ (q : HlocV p ⧸ FV.localCond p) (w : GV.localCond p),
      inducedSingularPairing horth p q w = Ptan (expDualK q) w)
    {zf : HglobV} (hzf : zf ∈ selmerModule locV (FV.relax {p}))
    {Lf Ωf : C}
    (hlf : Lf = Ωf * algebraMap K C (algebraicLValue locV FV p expDualK BdR ωf zf))
    (hne : Lf ≠ 0)
    {s : HglobDualV} (hs : s ∈ selmerModule locDualV GV) :
    locDualV p s = 0 := by
  let w : GV.localCond p := ⟨locDualV p s, mem_selmerModule_iff.mp hs p⟩
  have hpair0 := zeta_base_class_local_orthogonality_at_p hrec horth p hzf ⟨s, hs⟩
  rw [hfactor] at hpair0
  have hspan_tan := span_expDual_eq_top_of_lValue_ne_zero hsep_dR hspan_cot hlf hne
  have hw0 : w = 0 := by
    refine hPtan_sep w fun v ↦ ?_
    have hv : v ∈ Submodule.span K {expDualK (singularResidueProj FV p (locV p zf))} :=
      hspan_tan ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [map_smul, LinearMap.smul_apply, hpair0, smul_zero]
  exact congrArg Subtype.val hw0

/-- Under global reciprocity, mutual orthogonality, and the assumed factorization `hlf` with
`Lf ≠ 0`, `selmerModule locDualV GV` equals its `p`-strictification `GV.strictify {p}`. -/
theorem rational_selmer_eq_strictify_at_p_of_lValue_ne_zero
    {BK : ∀ v : V, HlocV v →ₗ[K] HlocDualV v →ₗ[K] K}
    {locV : ∀ v : V, HglobV →ₗ[K] HlocV v}
    {locDualV : ∀ v : V, HglobDualV →ₗ[K] HlocDualV v}
    (hrec : SatisfiesGlobalReciprocity BK locV locDualV)
    {FV : LinearSelmerStructure K HlocV} {GV : LinearSelmerStructure K HlocDualV}
    (horth : AreMutuallyOrthogonalSelmer BK FV GV)
    {p : V} {expDualK : (HlocV p ⧸ FV.localCond p) →ₗ[K] Vtan}
    {BdR : Vtan →ₗ[K] Dcot →ₗ[K] K} {ωf : Dcot}
    (hsep_dR : BdR.SeparatingLeft) (hspan_cot : Submodule.span K {ωf} = ⊤)
    {Ptan : Vtan →ₗ[K] GV.localCond p →ₗ[K] K}
    (hPtan_sep : Ptan.SeparatingRight)
    (hfactor : ∀ (q : HlocV p ⧸ FV.localCond p) (w : GV.localCond p),
      inducedSingularPairing horth p q w = Ptan (expDualK q) w)
    {zf : HglobV} (hzf : zf ∈ selmerModule locV (FV.relax {p}))
    {Lf Ωf : C}
    (hlf : Lf = Ωf * algebraMap K C (algebraicLValue locV FV p expDualK BdR ωf zf))
    (hne : Lf ≠ 0) :
    selmerModule locDualV GV = selmerModule locDualV (GV.strictify {p}) := by
  refine le_antisymm (fun s hs ↦ ?_) (selmerModule_strictify_le locDualV GV {p})
  rw [mem_selmerModule_strictify_iff]
  refine ⟨hs, fun v hv ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hv]
  exact locDual_at_p_eq_zero_of_lValue_ne_zero hrec horth hsep_dR hspan_cot hPtan_sep hfactor
    hzf hlf hne hs

/-- **Abstract rational Selmer vanishing**: under global reciprocity, mutual orthogonality, an
assumed factorization `hlf` with `Lf ≠ 0`, and a detection hypothesis on `p`-strict classes,
the dual rational Selmer module vanishes (`selmerModule locDualV GV = ⊥`). -/
theorem blochKato_rational_selmer_eq_bot_of_lValue_ne_zero
    {BK : ∀ v : V, HlocV v →ₗ[K] HlocDualV v →ₗ[K] K}
    {locV : ∀ v : V, HglobV →ₗ[K] HlocV v}
    {locDualV : ∀ v : V, HglobDualV →ₗ[K] HlocDualV v}
    (hrec : SatisfiesGlobalReciprocity BK locV locDualV)
    {FV : LinearSelmerStructure K HlocV} {GV : LinearSelmerStructure K HlocDualV}
    (horth : AreMutuallyOrthogonalSelmer BK FV GV)
    {p : V} {expDualK : (HlocV p ⧸ FV.localCond p) →ₗ[K] Vtan}
    {BdR : Vtan →ₗ[K] Dcot →ₗ[K] K} {ωf : Dcot}
    (hsep_dR : BdR.SeparatingLeft) (hspan_cot : Submodule.span K {ωf} = ⊤)
    {Ptan : Vtan →ₗ[K] GV.localCond p →ₗ[K] K}
    (hPtan_sep : Ptan.SeparatingRight)
    (hfactor : ∀ (q : HlocV p ⧸ FV.localCond p) (w : GV.localCond p),
      inducedSingularPairing horth p q w = Ptan (expDualK q) w)
    {zf : HglobV} (hzf : zf ∈ selmerModule locV (FV.relax {p}))
    {Lf Ωf : C}
    (hlf : Lf = Ωf * algebraMap K C (algebraicLValue locV FV p expDualK BdR ωf zf))
    (hne : Lf ≠ 0)
    (hdetect : ∀ s ∈ selmerModule locDualV (GV.strictify {p}), s ≠ 0 →
      ∃ ℓ : V, p ≠ ℓ ∧ ∃ κ ∈ selmerModule locV (FV.relax ({p, ℓ} : Set V)),
        BK ℓ (locV ℓ κ) (locDualV ℓ s) ≠ 0) :
    selmerModule locDualV GV = ⊥ := by
  rw [rational_selmer_eq_strictify_at_p_of_lValue_ne_zero hrec horth hsep_dR hspan_cot hPtan_sep
      hfactor hzf hlf hne,
    strict_at_p_selmer_eq_bot_of_kolyvagin_detection hrec horth p hdetect]

/-- `Subsingleton` formulation of `blochKato_rational_selmer_eq_bot_of_lValue_ne_zero` for
`selmerModule locDualV GV`. -/
theorem blochKato_rational_selmer_subsingleton_of_lValue_ne_zero
    {BK : ∀ v : V, HlocV v →ₗ[K] HlocDualV v →ₗ[K] K}
    {locV : ∀ v : V, HglobV →ₗ[K] HlocV v}
    {locDualV : ∀ v : V, HglobDualV →ₗ[K] HlocDualV v}
    (hrec : SatisfiesGlobalReciprocity BK locV locDualV)
    {FV : LinearSelmerStructure K HlocV} {GV : LinearSelmerStructure K HlocDualV}
    (horth : AreMutuallyOrthogonalSelmer BK FV GV)
    {p : V} {expDualK : (HlocV p ⧸ FV.localCond p) →ₗ[K] Vtan}
    {BdR : Vtan →ₗ[K] Dcot →ₗ[K] K} {ωf : Dcot}
    (hsep_dR : BdR.SeparatingLeft) (hspan_cot : Submodule.span K {ωf} = ⊤)
    {Ptan : Vtan →ₗ[K] GV.localCond p →ₗ[K] K}
    (hPtan_sep : Ptan.SeparatingRight)
    (hfactor : ∀ (q : HlocV p ⧸ FV.localCond p) (w : GV.localCond p),
      inducedSingularPairing horth p q w = Ptan (expDualK q) w)
    {zf : HglobV} (hzf : zf ∈ selmerModule locV (FV.relax {p}))
    {Lf Ωf : C}
    (hlf : Lf = Ωf * algebraMap K C (algebraicLValue locV FV p expDualK BdR ωf zf))
    (hne : Lf ≠ 0)
    (hdetect : ∀ s ∈ selmerModule locDualV (GV.strictify {p}), s ≠ 0 →
      ∃ ℓ : V, p ≠ ℓ ∧ ∃ κ ∈ selmerModule locV (FV.relax ({p, ℓ} : Set V)),
        BK ℓ (locV ℓ κ) (locDualV ℓ s) ≠ 0) :
    Subsingleton (selmerModule locDualV GV) := by
  rw [blochKato_rational_selmer_eq_bot_of_lValue_ne_zero hrec horth hsep_dR hspan_cot hPtan_sep
    hfactor hzf hlf hne hdetect]
  infer_instance

end RationalBlochKatoVanishing

/-! ### 4. `p`-Primary Discrete Selmer Finiteness, Valuation Annihilation, and Tower Vanishing -/

section DvrDiscreteSelmerAndTower

variable {𝒪 K C V Hglob HglobW : Type*} {Hloc HlocW : V → Type*}
  [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
  [Field C] [Algebra K C]
  [AddCommGroup Hglob] [Module 𝒪 Hglob]
  [AddCommGroup HglobW] [Module 𝒪 HglobW]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module 𝒪 (Hloc v)]
  [∀ v, AddCommGroup (HlocW v)] [∀ v, Module 𝒪 (HlocW v)]

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsFractionRing 𝒪 K] in
private lemma dualExpElement_ne_zero_of_period_lValue_ne_zero
    {loc : ∀ v : V, Hglob →ₗ[𝒪] Hloc v} {F : LinearSelmerStructure 𝒪 Hloc} {p : V}
    {eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[𝒪] 𝒪} {zf : Hglob} {Lf Ωf : C}
    (hlf : Lf = Ωf * algebraMap K C (algebraMap 𝒪 K (dualExpElement loc F p eExp.toLinearMap zf)))
    (hne : Lf ≠ 0) :
    dualExpElement loc F p eExp.toLinearMap zf ≠ 0 := by
  intro h0
  apply hne
  rw [hlf, h0, map_zero, map_zero, mul_zero]

omit [IsFractionRing 𝒪 K] in
/-- **Explicit `ϖ^(n_alg + c)` annihilation of the discrete Selmer module**: under the assumed
factorization `hlf` with `Lf ≠ 0`, there exists `n_alg : ℕ` equal to the DVR valuation of
`dualExpElement loc F p eExp.toLinearMap zf` such that `ϖ ^ (n_alg + c)` annihilates
`selmerModule locW GW` whenever `ϖ ^ c` annihilates `selmerModule locW (GW.strictify {p})`. -/
theorem discrete_selmer_annihilated_by_pow_of_lValue_ne_zero
    {B : ∀ v : V, Hloc v →ₗ[𝒪] HlocW v →ₗ[𝒪] fractionQuotient 𝒪 K}
    {loc : ∀ v : V, Hglob →ₗ[𝒪] Hloc v}
    {locW : ∀ v : V, HglobW →ₗ[𝒪] HlocW v}
    (hrec : SatisfiesGlobalReciprocity B loc locW)
    {F : LinearSelmerStructure 𝒪 Hloc} {GW : LinearSelmerStructure 𝒪 HlocW}
    (horth : AreMutuallyOrthogonalSelmer B F GW) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[𝒪] 𝒪)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {zf : Hglob} (hzf : zf ∈ selmerModule loc (F.relax {p}))
    {Lf Ωf : C}
    (hlf : Lf = Ωf * algebraMap K C (algebraMap 𝒪 K (dualExpElement loc F p eExp.toLinearMap zf)))
    (hne : Lf ≠ 0)
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {c : ℕ}
    (hc : ∀ y ∈ selmerModule locW (GW.strictify {p}), (ϖ ^ c) • y = 0) :
    ∃ n_alg : ℕ,
      IsDiscreteValuationRing.addVal 𝒪 (dualExpElement loc F p eExp.toLinearMap zf) = n_alg ∧
        ∀ s ∈ selmerModule locW GW, (ϖ ^ (n_alg + c)) • s = 0 := by
  have hη := dualExpElement_ne_zero_of_period_lValue_ne_zero hlf hne
  obtain ⟨n_alg, u, hη_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hη hϖ
  refine ⟨n_alg, IsDiscreteValuationRing.addVal_def _ u hϖ n_alg hη_eq, fun s hs ↦ ?_⟩
  have hmem := dualExpElement_smul_mem_strictify_singleton hrec horth p eExp hsep hzf hs
  have hpow_mem : (ϖ ^ n_alg) • s ∈ selmerModule locW (GW.strictify {p}) := by
    have hpow_eq : ϖ ^ n_alg = (↑u⁻¹ : 𝒪) * dualExpElement loc F p eExp.toLinearMap zf := by
      rw [hη_eq, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hpow_eq, mul_smul]
    exact (selmerModule locW (GW.strictify {p})).smul_mem _ hmem
  rw [pow_add, mul_comm, mul_smul]
  exact hc _ hpow_mem

/-- **Finiteness and residue-cardinality index bound for `selmerModule locW GW`**: under the
assumed factorization `hlf` with `Lf ≠ 0`, finite residue field of `𝒪`, and finiteness of the
`p`-strict Selmer module `selmerModule locW (GW.strictify {p})`, `selmerModule locW GW` is finite
with explicit cardinality divisibility bound. -/
theorem discrete_selmer_finite_and_card_dvd_of_lValue_ne_zero
    {B : ∀ v : V, Hloc v →ₗ[𝒪] HlocW v →ₗ[𝒪] fractionQuotient 𝒪 K}
    {loc : ∀ v : V, Hglob →ₗ[𝒪] Hloc v}
    {locW : ∀ v : V, HglobW →ₗ[𝒪] HlocW v}
    (hrec : SatisfiesGlobalReciprocity B loc locW)
    {F : LinearSelmerStructure 𝒪 Hloc} {GW : LinearSelmerStructure 𝒪 HlocW}
    (horth : AreMutuallyOrthogonalSelmer B F GW) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[𝒪] 𝒪)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {zf : Hglob} (hzf : zf ∈ selmerModule loc (F.relax {p}))
    {Lf Ωf : C}
    (hlf : Lf = Ωf * algebraMap K C (algebraMap 𝒪 K (dualExpElement loc F p eExp.toLinearMap zf)))
    (hne : Lf ≠ 0)
    (hfinRes : Finite (IsLocalRing.ResidueField 𝒪))
    (hfinS : Finite (selmerModule locW (GW.strictify {p}))) :
    Finite (selmerModule locW GW) ∧
      ∃ n_alg : ℕ,
        IsDiscreteValuationRing.addVal 𝒪 (dualExpElement loc F p eExp.toLinearMap zf) = n_alg ∧
          Nat.card (selmerModule locW GW) ∣
            (Nat.card (IsLocalRing.ResidueField 𝒪)) ^ n_alg *
              Nat.card (selmerModule locW (GW.strictify {p})) := by
  have hη := dualExpElement_ne_zero_of_period_lValue_ne_zero hlf hne
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨n_alg, u, hη_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hη hϖ
  have hispan : Ideal.span {dualExpElement loc F p eExp.toLinearMap zf} =
      IsLocalRing.maximalIdeal 𝒪 ^ n_alg := by
    rw [hη_eq, Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
      ← hϖ.maximalIdeal_eq]
  have hcardQ :
      Nat.card (𝒪 ⧸ Ideal.span {dualExpElement loc F p eExp.toLinearMap zf}) =
        (Nat.card (IsLocalRing.ResidueField 𝒪)) ^ n_alg := by
    rw [hispan, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
  have hres_pos : 0 < Nat.card (IsLocalRing.ResidueField 𝒪) := @Nat.card_pos _ _ hfinRes
  have hfinQ : Finite (𝒪 ⧸ Ideal.span {dualExpElement loc F p eExp.toLinearMap zf}) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcardQ]
    exact pow_ne_zero n_alg (Nat.ne_of_gt hres_pos)
  refine ⟨finite_selmer_of_expDual_ne_zero hrec horth p eExp hsep hzf hη hfinQ hfinS,
    n_alg, IsDiscreteValuationRing.addVal_def _ u hϖ n_alg hη_eq, ?_⟩
  have hdvd := natCard_selmer_dvd_index_mul_strict hrec horth p eExp hsep hzf hη
  rwa [hcardQ] at hdvd

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsFractionRing 𝒪 K] in
/-- **Unit-valuation discrete Selmer triviality**: if `dualExpElement loc F p eExp.toLinearMap zf`
is a unit in `𝒪` and `selmerModule locW (GW.strictify {p}) = ⊥`, `selmerModule locW GW = ⊥`. -/
theorem discrete_selmer_eq_bot_of_isUnit_lValue
    {B : ∀ v : V, Hloc v →ₗ[𝒪] HlocW v →ₗ[𝒪] fractionQuotient 𝒪 K}
    {loc : ∀ v : V, Hglob →ₗ[𝒪] Hloc v}
    {locW : ∀ v : V, HglobW →ₗ[𝒪] HlocW v}
    (hrec : SatisfiesGlobalReciprocity B loc locW)
    {F : LinearSelmerStructure 𝒪 Hloc} {GW : LinearSelmerStructure 𝒪 HlocW}
    (horth : AreMutuallyOrthogonalSelmer B F GW) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[𝒪] 𝒪)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {zf : Hglob} (hzf : zf ∈ selmerModule loc (F.relax {p}))
    (hunit : IsUnit (dualExpElement loc F p eExp.toLinearMap zf))
    (hstrict : selmerModule locW (GW.strictify {p}) = ⊥) :
    selmerModule locW GW = ⊥ :=
  selmer_eq_bot_of_isUnit_expDual hrec horth p eExp hsep hzf hunit hstrict

/-- **Abstract DVR Selmer tower vanishing**: across an exact sequence of `𝒪`-modules
`HglobT →[ιGlob] HglobV →[πGlob] HglobW` with finitely generated `LinearMap.range ιGlob` and
`𝒪`-torsion `LinearMap.ker ιGlob`, an assumed factorization `hlf` with `Lf ≠ 0` and a `ϖ^c`
annihilation bound on the `p`-strict discrete Selmer module imply `selmerModule locV FV = ⊥`,
`𝒪`-torsion of the pullback Selmer module on `HglobT`, and `Subsingleton` `K`-tensor product. -/
theorem kato_bloch_kato_tower_vanishing_of_lValue_ne_zero
    {HglobT HglobV : Type*} {HlocT HlocV : V → Type*}
    [AddCommGroup HglobT] [Module 𝒪 HglobT]
    [AddCommGroup HglobV] [Module K HglobV] [Module 𝒪 HglobV] [IsScalarTower 𝒪 K HglobV]
    [∀ v, AddCommGroup (HlocT v)] [∀ v, Module 𝒪 (HlocT v)]
    [∀ v, AddCommGroup (HlocV v)] [∀ v, Module K (HlocV v)] [∀ v, Module 𝒪 (HlocV v)]
    [∀ v, IsScalarTower 𝒪 K (HlocV v)]
    {B : ∀ v : V, Hloc v →ₗ[𝒪] HlocW v →ₗ[𝒪] fractionQuotient 𝒪 K}
    {loc : ∀ v : V, Hglob →ₗ[𝒪] Hloc v}
    {locT : ∀ v : V, HglobT →ₗ[𝒪] HlocT v}
    {locV : ∀ v : V, HglobV →ₗ[K] HlocV v}
    {locW : ∀ v : V, HglobW →ₗ[𝒪] HlocW v}
    (hrec : SatisfiesGlobalReciprocity B loc locW)
    {F : LinearSelmerStructure 𝒪 Hloc} {FV : LinearSelmerStructure K HlocV}
    {ιLoc : ∀ v : V, HlocT v →ₗ[𝒪] HlocV v}
    {πLoc : ∀ v : V, HlocV v →ₗ[𝒪] HlocW v}
    {ιGlob : HglobT →ₗ[𝒪] HglobV} {πGlob : HglobV →ₗ[𝒪] HglobW}
    (hcommT : ∀ (v : V) (t : HglobT), ιLoc v (locT v t) = locV v (ιGlob t))
    (hcommW : ∀ (v : V) (x : HglobV), πLoc v (locV v x) = locW v (πGlob x))
    (hexact : Function.Exact ιGlob πGlob)
    (hfg : (LinearMap.range ιGlob).FG)
    (hker : Module.IsTorsion 𝒪 (LinearMap.ker ιGlob))
    (horth : AreMutuallyOrthogonalSelmer B F (discreteBlochKatoStructure πLoc FV))
    (p : V) (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[𝒪] 𝒪)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {zf : Hglob} (hzf : zf ∈ selmerModule loc (F.relax {p}))
    {Lf Ωf : C}
    (hlf : Lf = Ωf * algebraMap K C (algebraMap 𝒪 K (dualExpElement loc F p eExp.toLinearMap zf)))
    (hne : Lf ≠ 0)
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {c : ℕ}
    (hc : ∀ y ∈ selmerModule locW ((discreteBlochKatoStructure πLoc FV).strictify {p}),
      (ϖ ^ c) • y = 0) :
    selmerModule locV FV = ⊥ ∧
      Module.IsTorsion 𝒪 (selmerModule locT (integralBlochKatoStructure ιLoc FV)) ∧
      Subsingleton (K ⊗[𝒪] selmerModule locT (integralBlochKatoStructure ιLoc FV)) := by
  obtain ⟨n_alg, _, hann⟩ :=
    discrete_selmer_annihilated_by_pow_of_lValue_ne_zero hrec horth p eExp hsep hzf hlf hne hϖ hc
  have hpow_ne : ϖ ^ (n_alg + c) ≠ 0 := pow_ne_zero (n_alg + c) hϖ.ne_zero
  have hle_range : (selmerModule locV FV).restrictScalars 𝒪 ≤ LinearMap.range ιGlob := by
    intro x hx
    rw [Submodule.restrictScalars_mem] at hx
    have hπ0 := rationalToDiscreteSelmerMap_eq_zero_of_annihilated hcommW hpow_ne hann hx
    exact hexact.linearMap_ker_eq ▸ hπ0
  have hbotV : selmerModule locV FV = ⊥ :=
    eq_bot_of_subspace_le_noetherian_submodule_dvr (selmerModule locV FV) hfg hle_range
  exact ⟨hbotV,
    isTorsion_integralSelmer_of_rationalSelmer_eq_bot hcommT hker hbotV,
    subsingleton_tensorProduct_integralSelmer_of_rationalSelmer_eq_bot hcommT hker hbotV⟩

end DvrDiscreteSelmerAndTower

/-! ### 5. Concrete `p`-Local DVR Realizations over `ℤ_{(3)}` and `ℤ_{(5)}` and Sharpness -/

section ConcreteDvrAndSharpness

/-- Multiplicative complement `ℤ \ (3)` of the prime ideal `(3) ⊆ ℤ`. -/
def threePrimeCompl : Submonoid ℤ :=
  @Ideal.primeCompl ℤ _ (Ideal.span {(3 : ℤ)})
    ((Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide)))

/-- The `3`-local discrete valuation ring `ℤ_{(3)}`, realized as the localization of `ℤ` at
`threePrimeCompl`. -/
def threeLocalDvr : Type :=
  Localization threePrimeCompl

/-- Commutative ring structure on `threeLocalDvr`. -/
noncomputable instance instCommRingThreeLocalDvr : CommRing threeLocalDvr :=
  inferInstanceAs (CommRing (Localization threePrimeCompl))

/-- Integral domain structure on `threeLocalDvr`. -/
instance instIsDomainThreeLocalDvr : IsDomain threeLocalDvr :=
  @IsLocalization.isDomain_of_local_atPrime ℤ _ _ (Ideal.span {(3 : ℤ)})
    ((Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide)))

/-- `ℤ`-algebra structure on `threeLocalDvr`. -/
noncomputable instance instAlgebraIntThreeLocalDvr : Algebra ℤ threeLocalDvr :=
  inferInstanceAs (Algebra ℤ (Localization threePrimeCompl))

/-- Localization characteristic predicate for `threeLocalDvr` at `threePrimeCompl`. -/
instance instIsLocalizationThreeLocalDvr : IsLocalization threePrimeCompl threeLocalDvr :=
  inferInstanceAs (IsLocalization threePrimeCompl (Localization threePrimeCompl))

/-- Discrete valuation ring structure on `threeLocalDvr`. -/
instance instIsDiscreteValuationRingThreeLocalDvr : IsDiscreteValuationRing threeLocalDvr :=
  @IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ _ _
    (Ideal.span {(3 : ℤ)})
    (by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      decide)
    ((Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide)))
    threeLocalDvr instCommRingThreeLocalDvr instIsDomainThreeLocalDvr instAlgebraIntThreeLocalDvr
    instIsLocalizationThreeLocalDvr

/-- Canonical `threeLocalDvr`-algebra structure on `ℚ` induced by submonoid inclusion. -/
noncomputable instance instAlgebraThreeLocalDvrRat : Algebra threeLocalDvr ℚ :=
  IsLocalization.localizationAlgebraOfSubmonoidLe threeLocalDvr ℚ threePrimeCompl
    (nonZeroDivisors ℤ)
    (@Ideal.primeCompl_le_nonZeroDivisors ℤ _ _ (Ideal.span {(3 : ℤ)})
      ((Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr
        (Int.prime_iff_natAbs_prime.mpr (by decide))))

/-- Scalar tower `ℤ → threeLocalDvr → ℚ` compatible with `instAlgebraIntThreeLocalDvr`. -/
instance instIsScalarTowerIntThreeLocalDvrRat :
    @IsScalarTower ℤ threeLocalDvr ℚ instAlgebraIntThreeLocalDvr.toSMul
      instAlgebraThreeLocalDvrRat.toSMul _ :=
  IsLocalization.localization_isScalarTower_of_submonoid_le threeLocalDvr ℚ threePrimeCompl
    (nonZeroDivisors ℤ)
    (@Ideal.primeCompl_le_nonZeroDivisors ℤ _ _ (Ideal.span {(3 : ℤ)})
      ((Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr
        (Int.prime_iff_natAbs_prime.mpr (by decide))))

/-- Identification of `ℚ` as a fraction field of `threeLocalDvr`. -/
instance instIsFractionRingThreeLocalDvrRat : IsFractionRing threeLocalDvr ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization threePrimeCompl threeLocalDvr ℚ

/-- Multiplicative complement `ℤ \ (5)` of the prime ideal `(5) ⊆ ℤ`. -/
def fivePrimeCompl : Submonoid ℤ :=
  @Ideal.primeCompl ℤ _ (Ideal.span {(5 : ℤ)})
    ((Ideal.span_singleton_prime (by decide : (5 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide)))

/-- The `5`-local discrete valuation ring `ℤ_{(5)}`, realized as the localization of `ℤ` at
`fivePrimeCompl`. -/
def fiveLocalDvr : Type :=
  Localization fivePrimeCompl

/-- Commutative ring structure on `fiveLocalDvr`. -/
noncomputable instance instCommRingFiveLocalDvr : CommRing fiveLocalDvr :=
  inferInstanceAs (CommRing (Localization fivePrimeCompl))

/-- Integral domain structure on `fiveLocalDvr`. -/
instance instIsDomainFiveLocalDvr : IsDomain fiveLocalDvr :=
  @IsLocalization.isDomain_of_local_atPrime ℤ _ _ (Ideal.span {(5 : ℤ)})
    ((Ideal.span_singleton_prime (by decide : (5 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide)))

/-- `ℤ`-algebra structure on `fiveLocalDvr`. -/
noncomputable instance instAlgebraIntFiveLocalDvr : Algebra ℤ fiveLocalDvr :=
  inferInstanceAs (Algebra ℤ (Localization fivePrimeCompl))

/-- Localization characteristic predicate for `fiveLocalDvr` at `fivePrimeCompl`. -/
instance instIsLocalizationFiveLocalDvr : IsLocalization fivePrimeCompl fiveLocalDvr :=
  inferInstanceAs (IsLocalization fivePrimeCompl (Localization fivePrimeCompl))

/-- Discrete valuation ring structure on `fiveLocalDvr`. -/
instance instIsDiscreteValuationRingFiveLocalDvr : IsDiscreteValuationRing fiveLocalDvr :=
  @IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ _ _
    (Ideal.span {(5 : ℤ)})
    (by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      decide)
    ((Ideal.span_singleton_prime (by decide : (5 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide)))
    fiveLocalDvr instCommRingFiveLocalDvr instIsDomainFiveLocalDvr instAlgebraIntFiveLocalDvr
    instIsLocalizationFiveLocalDvr

/-- Canonical `fiveLocalDvr`-algebra structure on `ℚ` induced by submonoid inclusion. -/
noncomputable instance instAlgebraFiveLocalDvrRat : Algebra fiveLocalDvr ℚ :=
  IsLocalization.localizationAlgebraOfSubmonoidLe fiveLocalDvr ℚ fivePrimeCompl
    (nonZeroDivisors ℤ)
    (@Ideal.primeCompl_le_nonZeroDivisors ℤ _ _ (Ideal.span {(5 : ℤ)})
      ((Ideal.span_singleton_prime (by decide : (5 : ℤ) ≠ 0)).mpr
        (Int.prime_iff_natAbs_prime.mpr (by decide))))

/-- Scalar tower `ℤ → fiveLocalDvr → ℚ` compatible with `instAlgebraIntFiveLocalDvr`. -/
instance instIsScalarTowerIntFiveLocalDvrRat :
    @IsScalarTower ℤ fiveLocalDvr ℚ instAlgebraIntFiveLocalDvr.toSMul
      instAlgebraFiveLocalDvrRat.toSMul _ :=
  IsLocalization.localization_isScalarTower_of_submonoid_le fiveLocalDvr ℚ fivePrimeCompl
    (nonZeroDivisors ℤ)
    (@Ideal.primeCompl_le_nonZeroDivisors ℤ _ _ (Ideal.span {(5 : ℤ)})
      ((Ideal.span_singleton_prime (by decide : (5 : ℤ) ≠ 0)).mpr
        (Int.prime_iff_natAbs_prime.mpr (by decide))))

/-- Identification of `ℚ` as a fraction field of `fiveLocalDvr`. -/
instance instIsFractionRingFiveLocalDvrRat : IsFractionRing fiveLocalDvr ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization fivePrimeCompl fiveLocalDvr ℚ

private def towerHyperbolicPairing (R D : Type*) [CommRing R] [AddCommGroup D] [Module R D] :
    (R × R) →ₗ[R] (D × D) →ₗ[R] D where
  toFun x :=
    { toFun := fun y ↦ x.1 • y.2 + x.2 • y.1
      map_add' := fun y₁ y₂ ↦ by
        dsimp
        rw [smul_add, smul_add]
        abel
      map_smul' := fun c y ↦ by
        dsimp
        rw [smul_comm x.1 c y.2, smul_comm x.2 c y.1, smul_add] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    dsimp
    rw [add_smul, add_smul]
    abel
  map_smul' c x := LinearMap.ext fun y ↦ by
    dsimp
    rw [mul_smul, mul_smul, smul_add]

private def towerFstStructure (R V M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    LinearSelmerStructure R (fun _ : V ↦ M × M) where
  localCond _ := LinearMap.ker (LinearMap.snd R M M)

private noncomputable def towerSndQuotEquiv (R : Type*) [CommRing R] :
    ((R × R) ⧸ LinearMap.ker (LinearMap.snd R R R)) ≃ₗ[R] R :=
  LinearMap.quotKerEquivOfSurjective (LinearMap.snd R R R) Prod.snd_surjective

private lemma natCard_threeLocalDvr_quot_three :
    Nat.card (threeLocalDvr ⧸ Ideal.span {(3 : threeLocalDvr)}) = 3 := by
  have hunitZMod : ∀ y : threePrimeCompl, IsUnit (Int.castRingHom (ZMod 3) y.1) := by
    intro y
    have hnotdvd : ¬ ((3 : ℤ) ∣ y.1) := fun hdvd ↦
      y.2 (Ideal.mem_span_singleton.mpr hdvd)
    have hne0 : (y.1 : ZMod 3) ≠ 0 := by
      intro h0
      exact hnotdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd y.1 3).mp h0)
    change IsUnit (y.1 : ZMod 3)
    generalize (y.1 : ZMod 3) = c at hne0
    fin_cases c
    · exact absurd rfl hne0
    · exact isUnit_one
    · exact isUnit_iff_exists_inv.mpr ⟨2, by decide⟩
  let φ : threeLocalDvr →+* ZMod 3 :=
    IsLocalization.lift (M := threePrimeCompl) (g := Int.castRingHom (ZMod 3)) hunitZMod
  have hφ_int : ∀ m : ℤ, φ (algebraMap ℤ threeLocalDvr m) = (m : ZMod 3) := fun m ↦
    IsLocalization.lift_eq (M := threePrimeCompl) hunitZMod m
  have hφ_surj : Function.Surjective φ := fun c ↦
    ⟨algebraMap ℤ threeLocalDvr c.val, by
      rw [hφ_int]
      simp⟩
  have hker_eq : RingHom.ker φ = Ideal.span {(3 : threeLocalDvr)} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨⟨m, s⟩, hms⟩ := IsLocalization.surj threePrimeCompl x
      dsimp only at hms
      have hφm : (m : ZMod 3) = 0 := by
        have h1 := congrArg φ hms
        rw [map_mul, hx, zero_mul, hφ_int] at h1
        exact h1.symm
      obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mp hφm
      rcases IsLocalization.map_units threeLocalDvr s with ⟨us, hus_eq⟩
      refine ⟨algebraMap ℤ threeLocalDvr q * (↑us⁻¹ : threeLocalDvr), ?_⟩
      calc
        x = (x * (us : threeLocalDvr)) * (↑us⁻¹ : threeLocalDvr) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
        _ = (x * algebraMap ℤ threeLocalDvr s.1) * (↑us⁻¹ : threeLocalDvr) := by rw [hus_eq]
        _ = algebraMap ℤ threeLocalDvr (3 * q) * (↑us⁻¹ : threeLocalDvr) := by
          simpa using congrArg (· * (↑us⁻¹ : threeLocalDvr)) hms
        _ = 3 * (algebraMap ℤ threeLocalDvr q * (↑us⁻¹ : threeLocalDvr)) := by
          rw [map_mul, map_ofNat, mul_assoc]
    · rintro ⟨y, rfl⟩
      have hφ3 : φ 3 = 0 := by
        have h3 : (3 : threeLocalDvr) = algebraMap ℤ threeLocalDvr 3 := by simp
        rw [h3, hφ_int]
        decide
      rw [map_mul, hφ3, zero_mul]
  let eRing : (threeLocalDvr ⧸ Ideal.span {(3 : threeLocalDvr)}) ≃+* ZMod 3 :=
    (Ideal.quotEquivOfEq hker_eq.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
  rw [Nat.card_congr eRing.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

/-- **Concrete DVR model over `ℤ_{(3)}`** (`K = ℚ`, `C = ℂ`, `Lf = 3 + 3i ≠ 0`): an explicit
`Bool`-indexed `R × R` realization of the abstract tower `ℤ_{(3)} ↪ ℚ ↠ ℚ ⧸ ℤ_{(3)}` with
`Ωf = 1 + i ≠ 0` and dual-exponential image `3`, where the discrete Selmer module has cardinality
`3`, the rational Selmer space vanishes, and `ℚ ⊗[threeLocalDvr]` of the pullback Selmer module
is a `Subsingleton`. -/
theorem exists_threeLocal_dvr_nontrivial_selmer_and_rational_vanishing :
    ∃ (B : ∀ _ : Bool, (threeLocalDvr × threeLocalDvr) →ₗ[threeLocalDvr]
        (fractionQuotient threeLocalDvr ℚ × fractionQuotient threeLocalDvr ℚ) →ₗ[threeLocalDvr]
        fractionQuotient threeLocalDvr ℚ)
      (loc : ∀ _ : Bool, threeLocalDvr →ₗ[threeLocalDvr] (threeLocalDvr × threeLocalDvr))
      (locT : ∀ _ : Bool, threeLocalDvr →ₗ[threeLocalDvr] (threeLocalDvr × threeLocalDvr))
      (locV : ∀ _ : Bool, ℚ →ₗ[ℚ] (ℚ × ℚ))
      (locW : ∀ _ : Bool, fractionQuotient threeLocalDvr ℚ →ₗ[threeLocalDvr]
        (fractionQuotient threeLocalDvr ℚ × fractionQuotient threeLocalDvr ℚ))
      (F : LinearSelmerStructure threeLocalDvr (fun _ : Bool ↦ threeLocalDvr × threeLocalDvr))
      (FV : LinearSelmerStructure ℚ (fun _ : Bool ↦ ℚ × ℚ))
      (ιLoc : ∀ _ : Bool, (threeLocalDvr × threeLocalDvr) →ₗ[threeLocalDvr] (ℚ × ℚ))
      (πLoc : ∀ _ : Bool, (ℚ × ℚ) →ₗ[threeLocalDvr]
        (fractionQuotient threeLocalDvr ℚ × fractionQuotient threeLocalDvr ℚ))
      (eExp : ((threeLocalDvr × threeLocalDvr) ⧸ F.localCond true) ≃ₗ[threeLocalDvr]
        threeLocalDvr)
      (zf : threeLocalDvr) (Lf Ωf : ℂ),
      SatisfiesGlobalReciprocity B loc locW ∧
        Lf = Ωf * algebraMap ℚ ℂ (algebraMap threeLocalDvr ℚ
          (dualExpElement loc F true eExp.toLinearMap zf)) ∧
        Lf ≠ 0 ∧
        Nat.card (selmerModule locW (discreteBlochKatoStructure πLoc FV)) = 3 ∧
        selmerModule locV FV = ⊥ ∧
        Subsingleton (ℚ ⊗[threeLocalDvr]
          selmerModule locT (integralBlochKatoStructure ιLoc FV)) := by
  let D := fractionQuotient threeLocalDvr ℚ
  let B : ∀ _ : Bool, (threeLocalDvr × threeLocalDvr) →ₗ[threeLocalDvr] (D × D) →ₗ[threeLocalDvr]
      D := fun _ ↦ towerHyperbolicPairing threeLocalDvr D
  let F := towerFstStructure threeLocalDvr Bool threeLocalDvr
  let FV := towerFstStructure ℚ Bool ℚ
  let algMap := Algebra.linearMap threeLocalDvr ℚ
  let quotMap := (LinearMap.range algMap).mkQ
  let ιLoc : ∀ _ : Bool, (threeLocalDvr × threeLocalDvr) →ₗ[threeLocalDvr] (ℚ × ℚ) :=
    fun _ ↦ algMap.prodMap algMap
  let πLoc : ∀ _ : Bool, (ℚ × ℚ) →ₗ[threeLocalDvr] (D × D) :=
    fun _ ↦ quotMap.prodMap quotMap
  let loc : ∀ _ : Bool, threeLocalDvr →ₗ[threeLocalDvr] (threeLocalDvr × threeLocalDvr) :=
    fun b ↦ if b then (0 : threeLocalDvr →ₗ[threeLocalDvr] threeLocalDvr).prod
        ((3 : threeLocalDvr) • LinearMap.id)
      else (-LinearMap.id).prod 0
  let locT : ∀ _ : Bool, threeLocalDvr →ₗ[threeLocalDvr] (threeLocalDvr × threeLocalDvr) :=
    fun b ↦ if b then LinearMap.id.prod 0
      else LinearMap.id.prod ((3 : threeLocalDvr) • LinearMap.id)
  let locV : ∀ _ : Bool, ℚ →ₗ[ℚ] (ℚ × ℚ) :=
    fun b ↦ if b then LinearMap.id.prod 0 else LinearMap.id.prod ((3 : ℚ) • LinearMap.id)
  let locW : ∀ _ : Bool, D →ₗ[threeLocalDvr] (D × D) :=
    fun b ↦ if b then LinearMap.id.prod 0
      else LinearMap.id.prod ((3 : threeLocalDvr) • LinearMap.id)
  let eExp : ((threeLocalDvr × threeLocalDvr) ⧸ F.localCond true) ≃ₗ[threeLocalDvr]
      threeLocalDvr := towerSndQuotEquiv threeLocalDvr
  let Ωf : ℂ := 1 + Complex.I
  let Lf : ℂ := Ωf * (3 : ℂ)
  have hrec : SatisfiesGlobalReciprocity B loc locW := by
    intro r u
    refine ⟨Set.toFinite _, ?_⟩
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
    change ((0 : threeLocalDvr) • (0 : D) + (3 * r) • u) +
      ((-r) • ((3 : threeLocalDvr) • u) + (0 : threeLocalDvr) • u) = 0
    rw [smul_zero, zero_smul, zero_add, add_zero, smul_smul, neg_mul, mul_comm r 3, neg_smul,
      add_neg_cancel]
  have hexp : dualExpElement loc F true eExp.toLinearMap 1 = 3 := by
    change (LinearMap.snd threeLocalDvr threeLocalDvr threeLocalDvr) (0, (3 : threeLocalDvr) * 1) =
      3
    simp
  have hlf : Lf = Ωf * algebraMap ℚ ℂ (algebraMap threeLocalDvr ℚ
      (dualExpElement loc F true eExp.toLinearMap 1)) := by
    rw [hexp, map_ofNat, map_ofNat]
  have hLf_ne : Lf ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [Lf, Ωf] at him
  have hGW_eq : discreteBlochKatoStructure πLoc FV = towerFstStructure threeLocalDvr Bool D := by
    ext b ⟨u, w⟩
    simp only [discreteBlochKatoStructure, towerFstStructure, FV, Submodule.mem_map,
      Submodule.restrictScalars_mem, LinearMap.mem_ker, LinearMap.snd_apply]
    constructor
    · rintro ⟨⟨q₁, q₂⟩, hq₂, hprod⟩
      change q₂ = 0 at hq₂
      have hw : quotMap q₂ = w := congrArg Prod.snd hprod
      rw [← hw, hq₂, map_zero]
    · intro hw
      obtain ⟨q₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      exact ⟨(q₁, 0), rfl, Prod.ext rfl hw.symm⟩
  have hselW : selmerModule locW (discreteBlochKatoStructure πLoc FV) =
      Submodule.torsionBy threeLocalDvr D 3 := by
    rw [hGW_eq]
    ext u
    rw [mem_selmerModule_iff, Submodule.mem_torsionBy_iff]
    refine ⟨fun h ↦ h false, fun h3 b ↦ ?_⟩
    cases b
    · exact h3
    · rfl
  have h3_ne : (3 : threeLocalDvr) ≠ 0 := by
    intro h0
    have hq0 : algebraMap threeLocalDvr ℚ 3 = 0 := by rw [h0, map_zero]
    rw [map_ofNat] at hq0
    norm_num at hq0
  have hcardW : Nat.card (selmerModule locW (discreteBlochKatoStructure πLoc FV)) = 3 := by
    rw [hselW, natCard_fractionTorsion_eq_quotient_span ℚ h3_ne,
      natCard_threeLocalDvr_quot_three]
  have hbotV : selmerModule locV FV = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    have hq_false : (3 : ℚ) * q = 0 := mem_selmerModule_iff.mp hq false
    exact (mul_eq_zero.mp hq_false).resolve_left (by norm_num)
  have hcommT : ∀ (b : Bool) (t : threeLocalDvr), ιLoc b (locT b t) = locV b (algMap t) := by
    intro b t
    cases b
    · ext
      · rfl
      · change algebraMap threeLocalDvr ℚ (3 * t) = 3 * algebraMap threeLocalDvr ℚ t
        rw [map_mul, map_ofNat]
    · ext
      · rfl
      · exact map_zero algMap
  have hker_tor : Module.IsTorsion threeLocalDvr (LinearMap.ker algMap) := by
    intro ⟨t, ht⟩
    have ht0 : t = 0 := IsFractionRing.injective threeLocalDvr ℚ (ht.trans (map_zero _).symm)
    exact ⟨1, Subtype.ext (by simp [ht0])⟩
  have hsubT : Subsingleton (ℚ ⊗[threeLocalDvr]
      selmerModule locT (integralBlochKatoStructure ιLoc FV)) :=
    subsingleton_tensorProduct_integralSelmer_of_rationalSelmer_eq_bot hcommT hker_tor hbotV
  exact ⟨B, loc, locT, locV, locW, F, FV, ιLoc, πLoc, eExp, 1, Lf, Ωf,
    hrec, hlf, hLf_ne, hcardW, hbotV, hsubT⟩

/-- **Concrete DVR model over `ℤ_{(5)}`** (`K = ℚ`, `C = ℂ`, `Lf = 4i ≠ 0`): an explicit
`Bool`-indexed `R × R` realization with `Ωf = 2i ≠ 0` and unit dual-exponential image
`2 ∈ ℤ_{(5)}ˣ`, where both the rational Selmer space and the discrete Selmer module vanish
identically inside the nontrivial ambient modules `ℚ` and `ℚ ⧸ ℤ_{(5)}`. -/
theorem exists_fiveLocal_dvr_unit_lValue_integral_and_rational_vanishing :
    ∃ (B : ∀ _ : Bool, (fiveLocalDvr × fiveLocalDvr) →ₗ[fiveLocalDvr]
        (fractionQuotient fiveLocalDvr ℚ × fractionQuotient fiveLocalDvr ℚ) →ₗ[fiveLocalDvr]
        fractionQuotient fiveLocalDvr ℚ)
      (loc : ∀ _ : Bool, fiveLocalDvr →ₗ[fiveLocalDvr] (fiveLocalDvr × fiveLocalDvr))
      (locV : ∀ _ : Bool, ℚ →ₗ[ℚ] (ℚ × ℚ))
      (locW : ∀ _ : Bool, fractionQuotient fiveLocalDvr ℚ →ₗ[fiveLocalDvr]
        (fractionQuotient fiveLocalDvr ℚ × fractionQuotient fiveLocalDvr ℚ))
      (F : LinearSelmerStructure fiveLocalDvr (fun _ : Bool ↦ fiveLocalDvr × fiveLocalDvr))
      (FV : LinearSelmerStructure ℚ (fun _ : Bool ↦ ℚ × ℚ))
      (πLoc : ∀ _ : Bool, (ℚ × ℚ) →ₗ[fiveLocalDvr]
        (fractionQuotient fiveLocalDvr ℚ × fractionQuotient fiveLocalDvr ℚ))
      (eExp : ((fiveLocalDvr × fiveLocalDvr) ⧸ F.localCond true) ≃ₗ[fiveLocalDvr] fiveLocalDvr)
      (zf : fiveLocalDvr) (Lf Ωf : ℂ),
      SatisfiesGlobalReciprocity B loc locW ∧
        IsUnit (dualExpElement loc F true eExp.toLinearMap zf) ∧
        Lf = Ωf * algebraMap ℚ ℂ (algebraMap fiveLocalDvr ℚ
          (dualExpElement loc F true eExp.toLinearMap zf)) ∧
        Lf ≠ 0 ∧
        selmerModule locV FV = ⊥ ∧
        selmerModule locW (discreteBlochKatoStructure πLoc FV) = ⊥ := by
  let D := fractionQuotient fiveLocalDvr ℚ
  let B : ∀ _ : Bool, (fiveLocalDvr × fiveLocalDvr) →ₗ[fiveLocalDvr] (D × D) →ₗ[fiveLocalDvr]
      D := fun _ ↦ towerHyperbolicPairing fiveLocalDvr D
  let F := towerFstStructure fiveLocalDvr Bool fiveLocalDvr
  let FV := towerFstStructure ℚ Bool ℚ
  let quotMap := (LinearMap.range (Algebra.linearMap fiveLocalDvr ℚ)).mkQ
  let πLoc : ∀ _ : Bool, (ℚ × ℚ) →ₗ[fiveLocalDvr] (D × D) := fun _ ↦ quotMap.prodMap quotMap
  let loc : ∀ _ : Bool, fiveLocalDvr →ₗ[fiveLocalDvr] (fiveLocalDvr × fiveLocalDvr) :=
    fun b ↦ if b then (0 : fiveLocalDvr →ₗ[fiveLocalDvr] fiveLocalDvr).prod
        ((2 : fiveLocalDvr) • LinearMap.id)
      else (-LinearMap.id).prod 0
  let locV : ∀ _ : Bool, ℚ →ₗ[ℚ] (ℚ × ℚ) :=
    fun b ↦ if b then LinearMap.id.prod 0 else LinearMap.id.prod ((2 : ℚ) • LinearMap.id)
  let locW : ∀ _ : Bool, D →ₗ[fiveLocalDvr] (D × D) :=
    fun b ↦ if b then LinearMap.id.prod 0
      else LinearMap.id.prod ((2 : fiveLocalDvr) • LinearMap.id)
  let eExp : ((fiveLocalDvr × fiveLocalDvr) ⧸ F.localCond true) ≃ₗ[fiveLocalDvr] fiveLocalDvr :=
    towerSndQuotEquiv fiveLocalDvr
  let Ωf : ℂ := 2 * Complex.I
  let Lf : ℂ := Ωf * (2 : ℂ)
  have hrec : SatisfiesGlobalReciprocity B loc locW := by
    intro r u
    refine ⟨Set.toFinite _, ?_⟩
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
    change ((0 : fiveLocalDvr) • (0 : D) + (2 * r) • u) +
      ((-r) • ((2 : fiveLocalDvr) • u) + (0 : fiveLocalDvr) • u) = 0
    rw [smul_zero, zero_smul, zero_add, add_zero, smul_smul, neg_mul, mul_comm r 2, neg_smul,
      add_neg_cancel]
  have hexp : dualExpElement loc F true eExp.toLinearMap 1 = 2 := by
    change (LinearMap.snd fiveLocalDvr fiveLocalDvr fiveLocalDvr) (0, (2 : fiveLocalDvr) * 1) = 2
    simp
  have hunit2 : IsUnit (dualExpElement loc F true eExp.toLinearMap 1) := by
    rw [hexp]
    have h2_mem : (2 : ℤ) ∈ fivePrimeCompl := by
      intro hmem
      rcases Ideal.mem_span_singleton.mp hmem with ⟨k, hk⟩
      omega
    have hu := IsLocalization.map_units fiveLocalDvr ⟨2, h2_mem⟩
    simpa using hu
  have hlf : Lf = Ωf * algebraMap ℚ ℂ (algebraMap fiveLocalDvr ℚ
      (dualExpElement loc F true eExp.toLinearMap 1)) := by
    rw [hexp, map_ofNat, map_ofNat]
  have hLf_ne : Lf ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [Lf, Ωf] at him
  have hbotV : selmerModule locV FV = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    have hq_false : (2 : ℚ) * q = 0 := mem_selmerModule_iff.mp hq false
    exact (mul_eq_zero.mp hq_false).resolve_left (by norm_num)
  have hGW_eq : discreteBlochKatoStructure πLoc FV = towerFstStructure fiveLocalDvr Bool D := by
    ext b ⟨u, w⟩
    simp only [discreteBlochKatoStructure, towerFstStructure, FV, Submodule.mem_map,
      Submodule.restrictScalars_mem, LinearMap.mem_ker, LinearMap.snd_apply]
    constructor
    · rintro ⟨⟨q₁, q₂⟩, hq₂, hprod⟩
      change q₂ = 0 at hq₂
      have hw : quotMap q₂ = w := congrArg Prod.snd hprod
      rw [← hw, hq₂, map_zero]
    · intro hw
      obtain ⟨q₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      exact ⟨(q₁, 0), rfl, Prod.ext rfl hw.symm⟩
  have horth : AreMutuallyOrthogonalSelmer B F (discreteBlochKatoStructure πLoc FV) := by
    rw [hGW_eq, areMutuallyOrthogonalSelmer_iff]
    intro b x hx y hy
    change x.1 • y.2 + x.2 • y.1 = 0
    have hx2 : x.2 = 0 := hx
    have hy2 : y.2 = 0 := hy
    rw [hx2, hy2, smul_zero, zero_smul, add_zero]
  have hsep : (inducedSingularPairing horth true).SeparatingRight := by
    intro w hw
    have h01 := hw (Submodule.Quotient.mk (0, 1))
    rw [inducedSingularPairing_apply_mk] at h01
    change (0 : fiveLocalDvr) • w.1.2 + (1 : fiveLocalDvr) • w.1.1 = 0 at h01
    rw [zero_smul, one_smul, zero_add] at h01
    have hw2 : w.1.2 = 0 := by
      let w_val : D × D := w.1
      have hmem : w_val ∈ (discreteBlochKatoStructure πLoc FV).localCond true := w.2
      rw [hGW_eq] at hmem
      exact hmem
    exact Subtype.ext (Prod.ext h01 hw2)
  have hstrW : selmerModule locW ((discreteBlochKatoStructure πLoc FV).strictify {true}) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    exact congrArg Prod.fst ((mem_selmerModule_strictify_iff.mp hu).2 true (Set.mem_singleton true))
  have hz₁ : (1 : fiveLocalDvr) ∈ selmerModule loc (F.relax {true}) := by
    rw [mem_selmerModule_relax_iff]
    intro b hb
    cases b
    · rfl
    · exact absurd (Set.mem_singleton true) hb
  have hbotW : selmerModule locW (discreteBlochKatoStructure πLoc FV) = ⊥ :=
    discrete_selmer_eq_bot_of_isUnit_lValue hrec horth true eExp hsep hz₁ hunit2 hstrW
  exact ⟨B, loc, locV, locW, F, FV, πLoc, eExp, 1, Lf, Ωf,
    hrec, hunit2, hlf, hLf_ne, hbotV, hbotW⟩

/-- **Rank-one sharpness model when `Lf = 0`**: an explicit `Bool`-indexed `ℚ × ℚ` realization
over `K = ℚ` and `C = ℂ` with `Ωf = 1 + i ≠ 0`, dual Selmer structures `AreDualSelmer BK FV GV`,
left-separating pairing `BdR`, and trivial `true`-strict Selmer space, where `Lf = 0` allows a
rational Selmer space `selmerModule locDualV GV` of `ℚ`-rank `1`. -/
theorem exists_rank_one_blochKato_selmer_when_lValue_eq_zero :
    ∃ (BK : ∀ _ : Bool, (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ)
      (locV locDualV : ∀ _ : Bool, ℚ →ₗ[ℚ] (ℚ × ℚ))
      (FV GV : LinearSelmerStructure ℚ (fun _ : Bool ↦ ℚ × ℚ))
      (expDualK : ((ℚ × ℚ) ⧸ FV.localCond true) →ₗ[ℚ] ℚ)
      (BdR : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ)
      (zf : ℚ) (Lf Ωf : ℂ),
      SatisfiesGlobalReciprocity BK locV locDualV ∧
        AreDualSelmer BK FV GV ∧
        Ωf ≠ 0 ∧
        Lf = Ωf * algebraMap ℚ ℂ (algebraicLValue locV FV true expDualK BdR 1 zf) ∧
        Lf = 0 ∧
        selmerModule locDualV GV ≠ ⊥ ∧
        Module.rank ℚ (selmerModule locDualV GV) = 1 := by
  let BK : ∀ _ : Bool, (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ := fun _ ↦ towerHyperbolicPairing ℚ ℚ
  let FV := towerFstStructure ℚ Bool ℚ
  let GV := towerFstStructure ℚ Bool ℚ
  let locV : ∀ _ : Bool, ℚ →ₗ[ℚ] (ℚ × ℚ) := fun b ↦
    if b then LinearMap.id.prod 0 else (-LinearMap.id).prod 0
  let locDualV : ∀ _ : Bool, ℚ →ₗ[ℚ] (ℚ × ℚ) := fun _ ↦ LinearMap.id.prod 0
  let expDualK : ((ℚ × ℚ) ⧸ FV.localCond true) →ₗ[ℚ] ℚ := (towerSndQuotEquiv ℚ).toLinearMap
  let BdR : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ := LinearMap.mul ℚ ℚ
  let Ωf : ℂ := 1 + Complex.I
  have hrec : SatisfiesGlobalReciprocity BK locV locDualV := by
    intro q s
    refine ⟨Set.toFinite _, ?_⟩
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
    change (q * 0 + 0 * s) + ((-q) * 0 + 0 * s) = 0
    ring
  have hdual : AreDualSelmer BK FV GV := by
    ext b ⟨u, w⟩
    simp only [GV, FV, towerFstStructure, dualSelmerStructure_localCond,
      Submodule.mem_orthogonalBilin, LinearMap.mem_ker, LinearMap.snd_apply]
    constructor
    · intro hw x hx
      change x.1 * w + x.2 * u = 0
      rw [hw, hx, mul_zero, zero_mul, add_zero]
    · intro h
      have h1 := h (1, 0) rfl
      change (1 : ℚ) * w + (0 : ℚ) * u = 0 at h1
      simpa using h1
  have hΩ_ne : Ωf ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [Ωf] at him
  have halg0 : algebraicLValue locV FV true expDualK BdR 1 1 = 0 := by
    change ((LinearMap.snd ℚ ℚ ℚ) (1, 0)) * (1 : ℚ) = 0
    simp
  have hlf : (0 : ℂ) = Ωf * algebraMap ℚ ℂ (algebraicLValue locV FV true expDualK BdR 1 1) := by
    rw [halg0, map_zero, mul_zero]
  have hsel_top : selmerModule locDualV GV = ⊤ := by
    ext s
    simp only [mem_selmerModule_iff, Submodule.mem_top, iff_true]
    intro b
    rfl
  have hne_bot : selmerModule locDualV GV ≠ ⊥ := by
    rw [hsel_top]
    exact top_ne_bot
  have hrank : Module.rank ℚ (selmerModule locDualV GV) = 1 :=
    (LinearEquiv.ofTop (selmerModule locDualV GV) hsel_top).rank_eq.trans (Module.rank_self ℚ)
  exact ⟨BK, locV, locDualV, FV, GV, expDualK, BdR, 1, 0, Ωf,
    hrec, hdual, hΩ_ne, hlf, rfl, hne_bot, hrank⟩

end ConcreteDvrAndSharpness

end NumberTheory.Selmer
